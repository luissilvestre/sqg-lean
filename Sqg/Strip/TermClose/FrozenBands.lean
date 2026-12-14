/-
`sqg.tex`, Section 10.2 (`p:terminal`, lines 2004–2035):
Frozen band decomposition (`𝒯`, `𝒪`, `ℋ`), exact Hilbert-space isometries between cylinder
Fourier modes (`L2E × L2E`) and the even/odd pair spaces (`(L2Eplus × L2Eplus)²`), per-mode
spectral projections `(𝒫_+, 𝒫_-, 𝒫_c)` and two-point BVP Duhamel solvers, and uniform-in-`N`
band-`𝒯` (`≤ K L^{24.5}`) and band-`𝒪` (`≤ K L^{18.5}`) frozen solution operators on weighted
`L^∞(𝒥, ModeVec)` with continuous mild-ODE upgrades and uniqueness.

Strictly upstream of `Sqg/Strip/Terminal.lean`; 100% unconditional.
-/
import Sqg.Strip.TermClose.OpClosure
import Sqg.Strip.Terminal.SpectralBounds
import Sqg.Strip.Terminal.FrozenModes
import Sqg.Strip.Passage.TerminalPassage
import Sqg.Strip.Passage.GraphModeOp
import Sqg.Strip.Passage.ModeODE
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.Normed.Lp.ProdLp

set_option maxSynthPendingDepth 3

open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal RealInnerProductSpace BigOperators Classical

noncomputable section

namespace SQG.TermClose

open SQG SQG.Cyl SQG.PassageAux SQG.Terminal

/-! ### Part 1: Frequency band finsets `𝒯`, `𝒪`, `ℋ` and `Ap ⊆ 𝒯 ∪ 𝒪` -/

/-- Near-resonant integer mode finset `𝒯_N(μ) = {n ≥ 1 : |n/N - 1| ≤ μ}`. -/
def bandTFinset (N : ℕ) (μ : ℝ) : Finset ℕ :=
  (Finset.range (2 * N + 1)).filter fun n => 1 ≤ n ∧ Terminal.inBandT μ ((n : ℝ) / (N : ℝ))

/-- Remaining bounded-frequency integer mode finset `𝒪_N(μ) = {0 ≤ n ≤ 3N/2} \ 𝒯_N(μ)`. -/
def bandOFinset (N : ℕ) (μ : ℝ) : Finset ℕ :=
  (Finset.range (2 * N + 1)).filter fun n => 2 * n ≤ 3 * N ∧ ¬ Terminal.inBandT μ ((n : ℝ) / (N : ℝ))

/-- Truncated high-frequency integer mode finset `ℋ_{N,K} = {n ∈ [1, K] : 2n > 3N}`. -/
def bandHFinset (N K : ℕ) : Finset ℕ :=
  (Finset.Icc 1 K).filter fun n => 3 * N < 2 * n

lemma mem_bandTFinset_iff {N : ℕ} (hN : 1 ≤ N) {μ : ℝ} (hμ : μ < 1 / 4) (n : ℕ) :
    n ∈ bandTFinset N μ ↔ Terminal.inBandT μ ((n : ℝ) / (N : ℝ)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (by omega)
  simp only [bandTFinset, Finset.mem_filter, Finset.mem_range]
  refine ⟨fun h => h.2.2, fun hT => ?_⟩
  have h1 := abs_le.1 hT
  rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) / (N : ℝ))] at h1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : (3 / 4 : ℝ) < (n : ℝ) / (N : ℝ) := by linarith
    have := (lt_div_iff₀ hNpos).1 this
    linarith
  have hn_lt : (n : ℝ) < 2 * (N : ℝ) := by
    have : (n : ℝ) / (N : ℝ) < 2 := by linarith
    rwa [div_lt_iff₀ hNpos] at this
  refine ⟨?_, ?_, hT⟩
  · have : n < 2 * N := by exact_mod_cast hn_lt
    omega
  · have : 0 < n := by exact_mod_cast hn_pos
    omega

lemma bandTFinset_le_three_halves {N : ℕ} (hN : 1 ≤ N) {μ : ℝ} (hμ : μ < 1 / 4) {n : ℕ}
    (hn : n ∈ bandTFinset N μ) : 2 * n ≤ 3 * N := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (by omega)
  have hT := (mem_bandTFinset_iff hN hμ n).1 hn
  have h1 := (abs_le.1 hT).2
  rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) / (N : ℝ))] at h1
  have hle : (n : ℝ) / (N : ℝ) ≤ 3 / 2 := by linarith
  have hle' : 2 * (n : ℝ) ≤ 3 * (N : ℝ) := by
    have := (div_le_iff₀ hNpos).1 hle; linarith
  exact_mod_cast hle'

lemma zero_notMem_bandTFinset (N : ℕ) (μ : ℝ) : 0 ∉ bandTFinset N μ := by
  simp [bandTFinset]

lemma mem_bandOFinset_iff {N : ℕ} (_hN : 1 ≤ N) {μ : ℝ} (n : ℕ) :
    n ∈ bandOFinset N μ ↔ 2 * n ≤ 3 * N ∧ ¬ Terminal.inBandT μ ((n : ℝ) / (N : ℝ)) := by
  simp only [bandOFinset, Finset.mem_filter, Finset.mem_range]
  refine ⟨fun h => h.2, fun ⟨hle, hnot⟩ => ⟨by omega, hle, hnot⟩⟩

lemma zero_mem_bandOFinset {N : ℕ} (hN : 1 ≤ N) {μ : ℝ} (hμ : μ < 1 / 4) :
    0 ∈ bandOFinset N μ := by
  rw [mem_bandOFinset_iff hN]
  refine ⟨by omega, fun hT => ?_⟩
  dsimp only [Terminal.inBandT] at hT
  rw [Nat.cast_zero, zero_div, abs_zero] at hT
  norm_num at hT; linarith

lemma bandOFinset_inBandO {N : ℕ} (hN : 1 ≤ N) {μ : ℝ} {n : ℕ} (hn : n ∈ bandOFinset N μ) :
    Terminal.inBandO μ ((n : ℝ) / (N : ℝ)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (by omega)
  obtain ⟨hle, hnot⟩ := (mem_bandOFinset_iff hN n).1 hn
  refine ⟨?_, hnot⟩
  rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) / (N : ℝ)), div_le_iff₀ hNpos]
  have hle' : (2 : ℝ) * (n : ℝ) ≤ 3 * (N : ℝ) := by exact_mod_cast hle
  linarith

lemma disjoint_bandT_bandO (N : ℕ) (μ : ℝ) : Disjoint (bandTFinset N μ) (bandOFinset N μ) := by
  rw [Finset.disjoint_left]
  intro n hnT hnO
  simp only [bandTFinset, bandOFinset, Finset.mem_filter] at hnT hnO
  exact hnO.2.2 hnT.2.2

lemma mem_bandT_union_bandO_iff {N : ℕ} (hN : 1 ≤ N) {μ : ℝ} (hμ : μ < 1 / 4) (n : ℕ) :
    n ∈ bandTFinset N μ ∪ bandOFinset N μ ↔ 2 * n ≤ 3 * N := by
  rw [Finset.mem_union, mem_bandTFinset_iff hN hμ, mem_bandOFinset_iff hN]
  constructor
  · rintro (hT | ⟨hle, _⟩)
    · exact bandTFinset_le_three_halves hN hμ ((mem_bandTFinset_iff hN hμ n).2 hT)
    · exact hle
  · intro hle
    by_cases hT : Terminal.inBandT μ ((n : ℝ) / (N : ℝ))
    · exact Or.inl hT
    · exact Or.inr ⟨hle, hT⟩

/-- Every strictly unstable mode `n ∈ Ap` lies in the low-frequency band `𝒯 ∪ 𝒪` (`2n ≤ 3N`),
and `0 ∉ Ap`. -/
theorem apStrict_subset_bandT_union_bandO {S : Shear} {c C : ℝ} (hS : GoodShear S c C) :
    ∃ L₀ : ℝ, 1 ≤ L₀ ∧
      ∀ (lv : Level) (lamf : ℝ) (q Pv : ℝ → ℝ) (N : ℕ) (Ap : Finset ℕ) (μ : ℝ),
        L₀ ≤ lv.L → Tuned S lv.L lamf q Pv → 1 ≤ N → ApStrict S lv lamf N Ap →
        0 < μ → μ < 1 / 4 →
        Ap ⊆ bandTFinset N μ ∪ bandOFinset N μ ∧ 0 ∉ Ap := by
  obtain ⟨_, _, L₁, _, _, hL₁, hgap⟩ := Terminal.tuned_gap hS
  have hlc : 0 < S.lamC := (blocks_crossing hS 0 le_rfl).1
  refine ⟨L₁, hL₁, fun lv lamf q Pv N Ap μ hL hT hN hAp _ hμ_lt => ?_⟩
  have hLpos : 0 < lv.L := lt_of_lt_of_le (by linarith) hL
  have hlamf_pos : 0 < lamf := by linarith [hT.near]
  have hh_pos : 0 < lv.h lamf := div_pos hlamf_pos (pow_pos hLpos 12)
  have h54 : (5 / 4 : ℝ) * S.lamC ≤ (3 / 2 : ℝ) * lamf := (hgap lv.L lamf q Pv hL hT).2.2.2
  have h0_not : 0 ∉ Ap := fun h0 => by linarith [((hAp 0).1 h0).1]
  refine ⟨fun n hn => ?_, h0_not⟩
  rw [mem_bandT_union_bandO_iff hN hμ_lt]
  by_contra hgt
  push Not at hgt
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (by omega)
  have h32 : (3 / 2 : ℝ) < (n : ℝ) / (N : ℝ) := by
    rw [lt_div_iff₀ hNpos]
    have : (3 : ℝ) * (N : ℝ) < 2 * (n : ℝ) := by exact_mod_cast hgt
    linarith
  set κ : ℝ := lamf * (n : ℝ) / (N : ℝ)
  have hκ_gt : S.lamC < κ := by
    have h1 : (3 / 2 : ℝ) * lamf < κ := by
      dsimp only [κ]; rw [mul_div_assoc, mul_comm (3 / 2 : ℝ) lamf]; exact mul_lt_mul_of_pos_left h32 hlamf_pos
    linarith
  have hκ_pos : 0 < κ := hlc.trans hκ_gt
  have hDelta_nn : ¬ S.Delta κ 0 < 0 :=
    not_lt.2 ((blocks_crossing hS 0 le_rfl).2.2.2.2.2 κ (show S.kappaC 0 < κ from hκ_gt)).le
  have hnot_crit : ¬ ∃ z q' P', S.IsCritical κ 0 z q' P' := by
    rwa [critical_iff hS κ 0 hκ_pos le_rfl]
  have hz0 : S.zOf κ 0 = 0 := by unfold Shear.zOf; exact dite_eq_right fun h => absurd h hnot_crit
  have hsig0 : S.sigma κ 0 = 0 := by rw [Shear.sigma, hz0, mul_zero]
  have hsig_gt : lv.h lamf < S.sigma κ 0 := ((hAp n).1 hn).2
  linarith

/-! ### Part 2: Exact Hilbert spaces (`PairH`, `ModeH`, `ModeVec`) and even/odd isometries -/

/-- Convenience lemma: `‖p‖² = ‖p.ofLp.1‖² + ‖p.ofLp.2‖²` for `WithLp 2 (α × β)`. -/
private lemma withLp_prod_norm_sq {α β : Type*} [SeminormedAddCommGroup α] [SeminormedAddCommGroup β]
    (p : WithLp 2 (α × β)) : ‖p‖ ^ 2 = ‖p.ofLp.1‖ ^ 2 + ‖p.ofLp.2‖ ^ 2 :=
  WithLp.prod_norm_sq_eq_of_L2 p

private lemma measurePreserving_neg_symE' {lo hi : ℝ} :
    MeasurePreserving (fun y : ℝ => -y) (volume.restrict (symE lo hi)) (volume.restrict (symE lo hi)) := by
  have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' symE lo hi = symE lo hi := by ext y; simp [symE]
  have h := (Measure.measurePreserving_neg volume).restrict_preimage_emb
    (Homeomorph.neg ℝ).measurableEmbedding (symE lo hi)
  rwa [hpre] at h

private lemma measurePreserving_neg_Icc' {lo hi : ℝ} :
    MeasurePreserving (fun y : ℝ => -y) (volume.restrict (Icc (-hi) (-lo))) (volume.restrict (Icc lo hi)) := by
  have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' Icc lo hi = Icc (-hi) (-lo) := by
    ext y; simp only [mem_preimage, mem_Icc]; constructor <;> intro ⟨a, b⟩ <;> constructor <;> linarith
  have h := (Measure.measurePreserving_neg volume).restrict_preimage_emb
    (Homeomorph.neg ℝ).measurableEmbedding (Icc lo hi)
  rwa [hpre] at h

private lemma setIntegral_symE_eq_add' {lo hi : ℝ} (hlo : 0 < lo) (_hle : lo ≤ hi) {g : ℝ → ℝ}
    (hg : IntegrableOn g (symE lo hi) volume) :
    (∫ y in symE lo hi, g y) = (∫ y in Icc lo hi, g y) + (∫ y in Icc lo hi, g (-y)) := by
  rw [symE_eq_union hlo,
    setIntegral_union (Set.disjoint_left.2 fun y h1 h2 => by linarith [h1.2, h2.1, hlo])
      measurableSet_Icc
      (hg.mono_set (by rw [symE_eq_union hlo]; exact subset_union_left))
      (hg.mono_set (by rw [symE_eq_union hlo]; exact subset_union_right)),
    add_comm]
  congr 1
  simpa [neg_neg] using measurePreserving_neg_Icc'.integral_comp
    (Homeomorph.neg ℝ).measurableEmbedding (fun y => g (-y))

private lemma ip_congr_ae_Eplus'' {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    {f₁ f₂ g₁ g₂ : ℝ → ℝ}
    (hf : f₁ =ᵐ[volume.restrict S.P.Eplus] f₂)
    (hg : g₁ =ᵐ[volume.restrict S.P.Eplus] g₂) :
    S.ip f₁ g₁ = S.ip f₂ g₂ := by
  unfold Shear.ip; congr 1
  rw [intervalIntegral.integral_of_le hS.strip.lo_lt_hi.le, intervalIntegral.integral_of_le hS.strip.lo_lt_hi.le,
    MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← MeasureTheory.integral_Icc_eq_integral_Ioo, ← MeasureTheory.integral_Icc_eq_integral_Ioo]
  refine integral_congr_ae ?_
  filter_upwards [hf, hg] with y h1 h2; rw [h1, h2]

private lemma opD_congr_ae_Eplus' {S : Shear} {c C : ℝ} (hS : GoodShear S c C) {κ B : ℝ}
    {f₁ f₂ : ℝ → ℝ} (hf : f₁ =ᵐ[volume.restrict S.P.Eplus] f₂) :
    S.opD κ B f₁ =ᵐ[volume.restrict S.P.Eplus] S.opD κ B f₂ := by
  have hle := hS.strip.lo_lt_hi.le
  have hG : ∀ y, S.Gev κ (fun t => S.P.φ t * f₁ t) y = S.Gev κ (fun t => S.P.φ t * f₂ t) y := fun y => by
    unfold Shear.Gev
    rw [intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle,
      MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← MeasureTheory.integral_Icc_eq_integral_Ioo, ← MeasureTheory.integral_Icc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [hf] with t ht; rw [ht]
  filter_upwards [hf] with y hy
  unfold Shear.opD; rw [hy, hG y]

private lemma opK_congr_ae_Eplus' {S : Shear} {c C : ℝ} (hS : GoodShear S c C) {κ B : ℝ}
    {f₁ f₂ : ℝ → ℝ} (hf : f₁ =ᵐ[volume.restrict S.P.Eplus] f₂) :
    S.opK κ B f₁ =ᵐ[volume.restrict S.P.Eplus] S.opK κ B f₂ := by
  have hle := hS.strip.lo_lt_hi.le
  have hG : ∀ y, S.God κ (fun t => S.P.φ t * f₁ t) y = S.God κ (fun t => S.P.φ t * f₂ t) y := fun y => by
    unfold Shear.God
    rw [intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle,
      MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← MeasureTheory.integral_Icc_eq_integral_Ioo, ← MeasureTheory.integral_Icc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [hf] with t ht; rw [ht]
  filter_upwards [hf] with y hy
  unfold Shear.opK; rw [hy, hG y]

private lemma continuous_exp_smul_clm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (A : E →L[ℝ] E) : Continuous (fun t : ℝ => NormedSpace.exp (t • A)) :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_exp_smul_const' A t).continuousAt

private lemma clm_cont_apply_aestronglyMeasurable {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μ : Measure ℝ} {T : ℝ → E →L[ℝ] F} {g : ℝ → E}
    (hT : Continuous T) (hg : AEStronglyMeasurable g μ) :
    AEStronglyMeasurable (fun x => T x (g x)) μ := by
  have : SecondCountableTopologyEither ℝ (E →L[ℝ] F) := ⟨Or.inl inferInstance⟩
  exact (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := E) (F := F)).continuous.comp_aestronglyMeasurable
    (hT.aestronglyMeasurable.prodMk hg)

private lemma continuous_withLp_toLp_prod {α β : Type*} [NormedAddCommGroup α] [NormedSpace ℝ α]
    [NormedAddCommGroup β] [NormedSpace ℝ β] :
    Continuous (WithLp.toLp 2 : α × β → WithLp 2 (α × β)) := by
  let e : (α × β) →L[ℝ] WithLp 2 (α × β) :=
    (WithLp.linearEquiv 2 ℝ (α × β)).symm.toLinearMap.mkContinuous (√2) fun p => by
      have hsq : ‖WithLp.toLp 2 p‖ ^ 2 = ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 := withLp_prod_norm_sq (WithLp.toLp 2 p)
      have h1 : ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 ≤ (√2 * ‖p‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt two_pos.le]
        have ha : ‖p.1‖ ^ 2 ≤ ‖p‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_fst_le p) 2
        have hb : ‖p.2‖ ^ 2 ≤ ‖p‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_snd_le p) 2
        linarith
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 (hsq.trans_le h1)
  exact e.continuous

/-- Hilbert pair space `L2Eplus × L2Eplus` with exact Euclidean norm `‖(e, f)‖ = √(‖e‖² + ‖f‖²)`. -/
abbrev PairH (P : Profile) := WithLp 2 (L2Eplus P.lo P.hi × L2Eplus P.lo P.hi)

/-- Hilbert mode space `L2E × L2E` with exact Euclidean norm `‖(c, s)‖ = √(‖c‖² + ‖s‖²)`. -/
abbrev ModeH (P : Profile) := WithLp 2 (L2E P.lo P.hi × L2E P.lo P.hi)

/-- Hilbert space of finite-band Fourier mode sequences `B → ModeH P` with exact `ℓ²` norm. -/
abbrev ModeVec (P : Profile) (B : Finset ℕ) := PiLp 2 (fun _ : B => ModeH P)

lemma pairH_norm_eq_pairNorm {S : Shear} {c C : ℝ} (hS : GoodShear S c C) (p : PairH S.P) :
    ‖p‖ = S.pairNorm (p.ofLp.1 : ℝ → ℝ) (p.ofLp.2 : ℝ → ℝ) := by
  have hsq : ‖p‖ ^ 2 = ‖p.ofLp.1‖ ^ 2 + ‖p.ofLp.2‖ ^ 2 := withLp_prod_norm_sq p
  unfold Shear.pairNorm
  rw [← L2Eplus_inner_eq_ip hS, ← L2Eplus_inner_eq_ip hS,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, ← hsq, Real.sqrt_sq (norm_nonneg _)]

lemma L2E_norm_sq_eq_symE {lo hi : ℝ} (hlo : 0 < lo) (u : L2E lo hi) :
    ‖u‖ ^ 2 = ∫ y in symE lo hi, (u : ℝ → ℝ) y ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine setIntegral_congr_fun (measurableSet_symE hlo) fun y _ => ?_
  simp only [RCLike.inner_apply, conj_trivial, sq]

lemma L2E_norm_sq_eq_add {lo hi : ℝ} (hlo : 0 < lo) (hle : lo ≤ hi) (u : L2E lo hi) :
    ‖u‖ ^ 2 = (∫ y in Icc lo hi, (u : ℝ → ℝ) y ^ 2) +
      ∫ y in Icc lo hi, (u : ℝ → ℝ) (-y) ^ 2 := by
  rw [L2E_norm_sq_eq_symE hlo u]
  exact setIntegral_symE_eq_add' hlo hle (Lp.memLp u).integrable_sq

private lemma l2E_pos_memLp' {lo hi : ℝ} (hlo : 0 < lo) (u : L2E lo hi) :
    MemLp (u : ℝ → ℝ) 2 (volume.restrict (Icc lo hi)) := by
  refine (Lp.memLp u).mono_measure (Measure.restrict_mono ?_ le_rfl)
  rw [symE_eq_union hlo]; exact subset_union_right

private lemma l2E_neg_memLp' {lo hi : ℝ} (hlo : 0 < lo) (u : L2E lo hi) :
    MemLp (fun y => (u : ℝ → ℝ) (-y)) 2 (volume.restrict (Icc lo hi)) := by
  have h1 : MemLp (fun y => (u : ℝ → ℝ) (-y)) 2 (volume.restrict (symE lo hi)) :=
    (Lp.memLp u).comp_measurePreserving measurePreserving_neg_symE'
  refine h1.mono_measure (Measure.restrict_mono ?_ le_rfl)
  rw [symE_eq_union hlo]; exact subset_union_right

/-- Pure even/odd part CLM `u ↦ (1/2) (u(y) + sgn * u(-y))` from `L2E` to `L2Eplus` (`|sgn| = 1`). -/
def parityPartCLM {lo hi : ℝ} (hlo : 0 < lo) (hle : lo ≤ hi) (sgn : ℝ) (hsgn : sgn ^ 2 = 1) :
    L2E lo hi →L[ℝ] L2Eplus lo hi :=
  have hmem : ∀ u : L2E lo hi,
      MemLp (fun y => (1 / 2 : ℝ) * ((u : ℝ → ℝ) y + sgn * (u : ℝ → ℝ) (-y))) 2 (μEplus lo hi) := fun u => by
    rw [memLp_μEplus_iff]
    exact ((l2E_pos_memLp' hlo u).add ((l2E_neg_memLp' hlo u).const_mul sgn)).const_mul (1 / 2)
  LinearMap.mkContinuous
    { toFun := fun u => (hmem u).toLp _
      map_add' := fun u v => by
        refine L2Eplus.ext ?_
        have hsub : Icc lo hi ⊆ symE lo hi := by rw [symE_eq_union hlo]; exact subset_union_right
        have hp := ae_mono (Measure.restrict_mono hsub le_rfl) (Lp.coeFn_add u v)
        have hn := ae_mono (Measure.restrict_mono hsub le_rfl)
          (measurePreserving_neg_symE'.quasiMeasurePreserving.ae (Lp.coeFn_add u v))
        filter_upwards [ae_μEplus_iff.1 (MemLp.coeFn_toLp (hmem (u + v))),
          ae_μEplus_iff.1 (Lp.coeFn_add ((hmem u).toLp _) ((hmem v).toLp _)),
          ae_μEplus_iff.1 (MemLp.coeFn_toLp (hmem u)),
          ae_μEplus_iff.1 (MemLp.coeFn_toLp (hmem v)), hp, hn] with y h1 h2 h3 h4 hpa hna
        simp only [Pi.add_apply] at hpa hna
        rw [h1, h2, Pi.add_apply, h3, h4, hpa, hna]; ring
      map_smul' := fun r u => by
        refine L2Eplus.ext ?_
        have hsub : Icc lo hi ⊆ symE lo hi := by rw [symE_eq_union hlo]; exact subset_union_right
        have hp := ae_mono (Measure.restrict_mono hsub le_rfl) (Lp.coeFn_smul r u)
        have hn := ae_mono (Measure.restrict_mono hsub le_rfl)
          (measurePreserving_neg_symE'.quasiMeasurePreserving.ae (Lp.coeFn_smul r u))
        filter_upwards [ae_μEplus_iff.1 (MemLp.coeFn_toLp (hmem (r • u))),
          ae_μEplus_iff.1 (Lp.coeFn_smul r ((hmem u).toLp _)),
          ae_μEplus_iff.1 (MemLp.coeFn_toLp (hmem u)), hp, hn] with y h1 h2 h3 hps hns
        rw [h1, RingHom.id_apply, h2, Pi.smul_apply, smul_eq_mul, h3]
        simp only [Pi.smul_apply, smul_eq_mul] at hps hns
        rw [hps, hns]; ring }
    1
    (fun u => by
      have hsq_lhs : ‖(hmem u).toLp _‖ ^ 2 =
          2 * ∫ y in Icc lo hi, ((1 / 2 : ℝ) * ((u : ℝ → ℝ) y + sgn * (u : ℝ → ℝ) (-y))) ^ 2 := by
        rw [L2Eplus_norm_sq_eq hle, intervalIntegral.integral_of_le hle,
          MeasureTheory.integral_Ioc_eq_integral_Ioo, ← MeasureTheory.integral_Icc_eq_integral_Ioo]
        congr 1; refine integral_congr_ae ?_
        filter_upwards [ae_μEplus_iff.1 (MemLp.coeFn_toLp (hmem u))] with y hy; rw [hy]
      have hbd_sq : ‖(hmem u).toLp _‖ ^ 2 ≤ (1 * ‖u‖) ^ 2 := by
        rw [one_mul, hsq_lhs, L2E_norm_sq_eq_add hlo hle u]
        have hint_lhs : IntegrableOn (fun y => ((1 / 2 : ℝ) * ((u : ℝ → ℝ) y + sgn * (u : ℝ → ℝ) (-y))) ^ 2)
            (Icc lo hi) volume := (memLp_μEplus_iff.1 (hmem u)).integrable_sq
        have hint_p := (l2E_pos_memLp' hlo u).integrable_sq
        have hint_n := (l2E_neg_memLp' hlo u).integrable_sq
        rw [← integral_const_mul, ← integral_add hint_p hint_n]
        refine setIntegral_mono_on (hint_lhs.const_mul 2) (hint_p.add hint_n) measurableSet_Icc fun y _ => ?_
        have h1 : ((u : ℝ → ℝ) y + sgn * (u : ℝ → ℝ) (-y)) ^ 2 ≤
            2 * ((u : ℝ → ℝ) y ^ 2 + (u : ℝ → ℝ) (-y) ^ 2) := by
          have hsq : 0 ≤ ((u : ℝ → ℝ) y - sgn * (u : ℝ → ℝ) (-y)) ^ 2 := sq_nonneg _
          have h2 : (sgn * (u : ℝ → ℝ) (-y)) ^ 2 = (u : ℝ → ℝ) (-y) ^ 2 := by rw [mul_pow, hsgn, one_mul]
          nlinarith
        linarith
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 hbd_sq)

lemma parityPartCLM_coeFn {lo hi : ℝ} (hlo : 0 < lo) (hle : lo ≤ hi) (sgn : ℝ) (hsgn : sgn ^ 2 = 1)
    (u : L2E lo hi) :
    ((parityPartCLM hlo hle sgn hsgn u : L2Eplus lo hi) : ℝ → ℝ) =ᵐ[volume.restrict (Icc lo hi)]
      fun y => (1 / 2 : ℝ) * ((u : ℝ → ℝ) y + sgn * (u : ℝ → ℝ) (-y)) := by
  dsimp only [parityPartCLM, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  exact ae_μEplus_iff.1 (MemLp.coeFn_toLp _)

/-- Even part `u ↦ (u(y) + u(-y)) / 2` from `L2E` to `L2Eplus`. -/
def evenPartCLM {lo hi : ℝ} (hlo : 0 < lo) (hle : lo ≤ hi) : L2E lo hi →L[ℝ] L2Eplus lo hi :=
  parityPartCLM hlo hle 1 (by norm_num)

/-- Odd part `u ↦ (u(y) - u(-y)) / 2` from `L2E` to `L2Eplus`. -/
def oddPartCLM {lo hi : ℝ} (hlo : 0 < lo) (hle : lo ≤ hi) : L2E lo hi →L[ℝ] L2Eplus lo hi :=
  parityPartCLM hlo hle (-1) (by norm_num)

lemma evenPartCLM_coeFn {lo hi : ℝ} (hlo : 0 < lo) (hle : lo ≤ hi) (u : L2E lo hi) :
    ((evenPartCLM hlo hle u : L2Eplus lo hi) : ℝ → ℝ) =ᵐ[volume.restrict (Icc lo hi)]
      fun y => (1 / 2 : ℝ) * ((u : ℝ → ℝ) y + (u : ℝ → ℝ) (-y)) := by
  unfold evenPartCLM
  filter_upwards [parityPartCLM_coeFn hlo hle 1 (by norm_num) u] with y hy; rw [hy]; ring

lemma oddPartCLM_coeFn {lo hi : ℝ} (hlo : 0 < lo) (hle : lo ≤ hi) (u : L2E lo hi) :
    ((oddPartCLM hlo hle u : L2Eplus lo hi) : ℝ → ℝ) =ᵐ[volume.restrict (Icc lo hi)]
      fun y => (1 / 2 : ℝ) * ((u : ℝ → ℝ) y - (u : ℝ → ℝ) (-y)) := by
  unfold oddPartCLM
  filter_upwards [parityPartCLM_coeFn hlo hle (-1) (by norm_num) u] with y hy; rw [hy]; ring

/-- Exact Pythagoras identity `‖evenPart u‖² + ‖oddPart u‖² = ‖u‖²`. -/
lemma evenPart_oddPart_norm_sq_add {lo hi : ℝ} (hlo : 0 < lo) (hle : lo ≤ hi) (u : L2E lo hi) :
    ‖evenPartCLM hlo hle u‖ ^ 2 + ‖oddPartCLM hlo hle u‖ ^ 2 = ‖u‖ ^ 2 := by
  have he : ‖evenPartCLM hlo hle u‖ ^ 2 =
      2 * ∫ y in Icc lo hi, ((1 / 2 : ℝ) * ((u : ℝ → ℝ) y + (u : ℝ → ℝ) (-y))) ^ 2 := by
    rw [L2Eplus_norm_sq_eq hle, intervalIntegral.integral_of_le hle,
      MeasureTheory.integral_Ioc_eq_integral_Ioo, ← MeasureTheory.integral_Icc_eq_integral_Ioo]
    congr 1; refine integral_congr_ae ?_
    filter_upwards [evenPartCLM_coeFn hlo hle u] with y hy; rw [hy]
  have ho : ‖oddPartCLM hlo hle u‖ ^ 2 =
      2 * ∫ y in Icc lo hi, ((1 / 2 : ℝ) * ((u : ℝ → ℝ) y - (u : ℝ → ℝ) (-y))) ^ 2 := by
    rw [L2Eplus_norm_sq_eq hle, intervalIntegral.integral_of_le hle,
      MeasureTheory.integral_Ioc_eq_integral_Ioo, ← MeasureTheory.integral_Icc_eq_integral_Ioo]
    congr 1; refine integral_congr_ae ?_
    filter_upwards [oddPartCLM_coeFn hlo hle u] with y hy; rw [hy]
  have hint_e : IntegrableOn (fun y => ((1 / 2 : ℝ) * ((u : ℝ → ℝ) y + (u : ℝ → ℝ) (-y))) ^ 2)
      (Icc lo hi) volume := (((l2E_pos_memLp' hlo u).add (l2E_neg_memLp' hlo u)).const_mul (1 / 2)).integrable_sq
  have hint_o : IntegrableOn (fun y => ((1 / 2 : ℝ) * ((u : ℝ → ℝ) y - (u : ℝ → ℝ) (-y))) ^ 2)
      (Icc lo hi) volume := (((l2E_pos_memLp' hlo u).sub (l2E_neg_memLp' hlo u)).const_mul (1 / 2)).integrable_sq
  have hint_p := (l2E_pos_memLp' hlo u).integrable_sq
  have hint_n := (l2E_neg_memLp' hlo u).integrable_sq
  rw [he, ho, L2E_norm_sq_eq_add hlo hle u, ← mul_add, ← integral_add hint_e hint_o,
    ← integral_const_mul, ← integral_add hint_p hint_n]
  refine setIntegral_congr_fun measurableSet_Icc fun y _ => by ring

/-- Inverse synthesis `(e, o) ↦ (if 0 ≤ y then e y + o y else e (-y) - o (-y))` from `PairH` to `L2E`. -/
def fromEvenOddCLM {lo hi : ℝ} (hlo : 0 < lo) (hle : lo ≤ hi) :
    WithLp 2 (L2Eplus lo hi × L2Eplus lo hi) →L[ℝ] L2E lo hi :=
  have hmem : ∀ p : WithLp 2 (L2Eplus lo hi × L2Eplus lo hi),
      MemLp (fun y : ℝ => if 0 ≤ y then (p.ofLp.1 : ℝ → ℝ) y + (p.ofLp.2 : ℝ → ℝ) y
        else (p.ofLp.1 : ℝ → ℝ) (-y) - (p.ofLp.2 : ℝ → ℝ) (-y)) 2 (volume.restrict (symE lo hi)) := fun p => by
    have h1 : MemLp (p.ofLp.1 : ℝ → ℝ) 2 (volume.restrict (Icc lo hi)) := memLp_μEplus_iff.1 (Lp.memLp p.ofLp.1)
    have h2 : MemLp (p.ofLp.2 : ℝ → ℝ) 2 (volume.restrict (Icc lo hi)) := memLp_μEplus_iff.1 (Lp.memLp p.ofLp.2)
    have hpos : MemLp (fun y : ℝ => if 0 ≤ y then (p.ofLp.1 : ℝ → ℝ) y + (p.ofLp.2 : ℝ → ℝ) y
        else (p.ofLp.1 : ℝ → ℝ) (-y) - (p.ofLp.2 : ℝ → ℝ) (-y)) 2 (volume.restrict (Icc lo hi)) := by
      refine (h1.add h2).ae_eq ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
      change (p.ofLp.1 : ℝ → ℝ) y + (p.ofLp.2 : ℝ → ℝ) y = _
      rw [ite_eq_left_iff.2 fun h => (h (hlo.le.trans hy.1)).elim]
    have hneg : MemLp (fun y : ℝ => if 0 ≤ y then (p.ofLp.1 : ℝ → ℝ) y + (p.ofLp.2 : ℝ → ℝ) y
        else (p.ofLp.1 : ℝ → ℝ) (-y) - (p.ofLp.2 : ℝ → ℝ) (-y)) 2 (volume.restrict (Icc (-hi) (-lo))) := by
      have hsub := (h1.sub h2).comp_measurePreserving measurePreserving_neg_Icc'
      refine hsub.ae_eq ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
      change (p.ofLp.1 : ℝ → ℝ) (-y) - (p.ofLp.2 : ℝ → ℝ) (-y) = _
      rw [ite_eq_right_iff.2 fun h => by linarith [hy.2]]
    rw [symE_eq_union hlo]
    have hm_u : AEStronglyMeasurable (fun y : ℝ => if 0 ≤ y then (p.ofLp.1 : ℝ → ℝ) y + (p.ofLp.2 : ℝ → ℝ) y
        else (p.ofLp.1 : ℝ → ℝ) (-y) - (p.ofLp.2 : ℝ → ℝ) (-y)) (volume.restrict (Icc (-hi) (-lo) ∪ Icc lo hi)) := by
      rw [Measure.restrict_union (Set.disjoint_left.2 fun y h1 h2 => by linarith [h1.2, h2.1, hlo]) measurableSet_Icc]
      exact AEStronglyMeasurable.add_measure hneg.aestronglyMeasurable hpos.aestronglyMeasurable
    exact (memLp_two_iff_integrable_sq hm_u).2 (integrableOn_union.2 ⟨hneg.integrable_sq, hpos.integrable_sq⟩)
  LinearMap.mkContinuous
    { toFun := fun p => (hmem p).toLp _
      map_add' := fun p q => by
        refine Lp.ext ?_
        have h1 := MemLp.coeFn_toLp (hmem (p + q))
        have h2 := Lp.coeFn_add ((hmem p).toLp _) ((hmem q).toLp _)
        have h3 := MemLp.coeFn_toLp (hmem p)
        have h4 := MemLp.coeFn_toLp (hmem q)
        have hadd1 := ae_μEplus_iff.1 (Lp.coeFn_add p.ofLp.1 q.ofLp.1)
        have hadd2 := ae_μEplus_iff.1 (Lp.coeFn_add p.ofLp.2 q.ofLp.2)
        have hboth : ∀ᵐ y ∂(volume.restrict (symE lo hi)),
            (if 0 ≤ y then ((p + q).ofLp.1 : ℝ → ℝ) y + ((p + q).ofLp.2 : ℝ → ℝ) y
              else ((p + q).ofLp.1 : ℝ → ℝ) (-y) - ((p + q).ofLp.2 : ℝ → ℝ) (-y)) =
            (if 0 ≤ y then (p.ofLp.1 : ℝ → ℝ) y + (p.ofLp.2 : ℝ → ℝ) y
              else (p.ofLp.1 : ℝ → ℝ) (-y) - (p.ofLp.2 : ℝ → ℝ) (-y)) +
            (if 0 ≤ y then (q.ofLp.1 : ℝ → ℝ) y + (q.ofLp.2 : ℝ → ℝ) y
              else (q.ofLp.1 : ℝ → ℝ) (-y) - (q.ofLp.2 : ℝ → ℝ) (-y)) := by
          rw [symE_eq_union hlo, ae_restrict_union_iff]
          constructor
          · filter_upwards [ae_restrict_mem measurableSet_Icc, measurePreserving_neg_Icc'.quasiMeasurePreserving.ae hadd1,
              measurePreserving_neg_Icc'.quasiMeasurePreserving.ae hadd2] with y hy ha1 ha2
            have hny : ¬ 0 ≤ y := by linarith [hy.2]
            simp only [hny, ite_false]
            change ((p.ofLp.1 + q.ofLp.1 : L2Eplus lo hi) : ℝ → ℝ) (-y) -
              ((p.ofLp.2 + q.ofLp.2 : L2Eplus lo hi) : ℝ → ℝ) (-y) = _
            rw [ha1, ha2, Pi.add_apply, Pi.add_apply]; ring
          · filter_upwards [ae_restrict_mem measurableSet_Icc, hadd1, hadd2] with y hy ha1 ha2
            have hpy : 0 ≤ y := hlo.le.trans hy.1
            simp only [hpy, ite_true]
            change ((p.ofLp.1 + q.ofLp.1 : L2Eplus lo hi) : ℝ → ℝ) y +
              ((p.ofLp.2 + q.ofLp.2 : L2Eplus lo hi) : ℝ → ℝ) y = _
            rw [ha1, ha2, Pi.add_apply, Pi.add_apply]; ring
        filter_upwards [h1, h2, h3, h4, hboth] with y e1 e2 e3 e4 eb
        rw [e1, e2, Pi.add_apply, e3, e4, eb]
      map_smul' := fun r p => by
        refine Lp.ext ?_
        have h1 := MemLp.coeFn_toLp (hmem (r • p))
        have h2 := Lp.coeFn_smul r ((hmem p).toLp _)
        have h3 := MemLp.coeFn_toLp (hmem p)
        have hsm1 := ae_μEplus_iff.1 (Lp.coeFn_smul r p.ofLp.1)
        have hsm2 := ae_μEplus_iff.1 (Lp.coeFn_smul r p.ofLp.2)
        have hboth : ∀ᵐ y ∂(volume.restrict (symE lo hi)),
            (if 0 ≤ y then ((r • p).ofLp.1 : ℝ → ℝ) y + ((r • p).ofLp.2 : ℝ → ℝ) y
              else ((r • p).ofLp.1 : ℝ → ℝ) (-y) - ((r • p).ofLp.2 : ℝ → ℝ) (-y)) =
            r * (if 0 ≤ y then (p.ofLp.1 : ℝ → ℝ) y + (p.ofLp.2 : ℝ → ℝ) y
              else (p.ofLp.1 : ℝ → ℝ) (-y) - (p.ofLp.2 : ℝ → ℝ) (-y)) := by
          rw [symE_eq_union hlo, ae_restrict_union_iff]
          constructor
          · filter_upwards [ae_restrict_mem measurableSet_Icc, measurePreserving_neg_Icc'.quasiMeasurePreserving.ae hsm1,
              measurePreserving_neg_Icc'.quasiMeasurePreserving.ae hsm2] with y hy hs1 hs2
            have hny : ¬ 0 ≤ y := by linarith [hy.2]
            simp only [hny, ite_false]
            change ((r • p.ofLp.1 : L2Eplus lo hi) : ℝ → ℝ) (-y) -
              ((r • p.ofLp.2 : L2Eplus lo hi) : ℝ → ℝ) (-y) = _
            rw [hs1, hs2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]; ring
          · filter_upwards [ae_restrict_mem measurableSet_Icc, hsm1, hsm2] with y hy hs1 hs2
            have hpy : 0 ≤ y := hlo.le.trans hy.1
            simp only [hpy, ite_true]
            change ((r • p.ofLp.1 : L2Eplus lo hi) : ℝ → ℝ) y +
              ((r • p.ofLp.2 : L2Eplus lo hi) : ℝ → ℝ) y = _
            rw [hs1, hs2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]; ring
        filter_upwards [h1, h2, h3, hboth] with y e1 e2 e3 eb
        rw [e1, RingHom.id_apply, e2, Pi.smul_apply, smul_eq_mul, e3, eb] }
    1
    (fun p => by
      have hsq : ‖(hmem p).toLp _‖ ^ 2 = ‖p‖ ^ 2 := by
        rw [L2E_norm_sq_eq_add hlo hle, withLp_prod_norm_sq]
        have h1_int : IntegrableOn (fun y => (p.ofLp.1 : ℝ → ℝ) y ^ 2) (Icc lo hi) volume :=
          (memLp_μEplus_iff.1 (Lp.memLp p.ofLp.1)).integrable_sq
        have h2_int : IntegrableOn (fun y => (p.ofLp.2 : ℝ → ℝ) y ^ 2) (Icc lo hi) volume :=
          (memLp_μEplus_iff.1 (Lp.memLp p.ofLp.2)).integrable_sq
        have hsub : Icc lo hi ⊆ symE lo hi := by rw [symE_eq_union hlo]; exact subset_union_right
        have hp_ae : ∀ᵐ y ∂(volume.restrict (Icc lo hi)),
            (((hmem p).toLp _ : L2E lo hi) : ℝ → ℝ) y = (p.ofLp.1 : ℝ → ℝ) y + (p.ofLp.2 : ℝ → ℝ) y := by
          filter_upwards [ae_mono (Measure.restrict_mono hsub le_rfl) (MemLp.coeFn_toLp (hmem p)),
            ae_restrict_mem measurableSet_Icc] with y hy hm
          rw [hy, ite_eq_left_iff.2 fun h => (h (hlo.le.trans hm.1)).elim]
        have hn_ae : ∀ᵐ y ∂(volume.restrict (Icc lo hi)),
            (((hmem p).toLp _ : L2E lo hi) : ℝ → ℝ) (-y) = (p.ofLp.1 : ℝ → ℝ) y - (p.ofLp.2 : ℝ → ℝ) y := by
          filter_upwards [ae_mono (Measure.restrict_mono hsub le_rfl)
            (measurePreserving_neg_symE'.quasiMeasurePreserving.ae (MemLp.coeFn_toLp (hmem p))),
            ae_restrict_mem measurableSet_Icc] with y hy hm
          rw [hy, ite_eq_right_iff.2 fun h => by linarith [hm.1], neg_neg]
        have hadd_sq : (∫ y in Icc lo hi, (((hmem p).toLp _ : L2E lo hi) : ℝ → ℝ) y ^ 2) +
            (∫ y in Icc lo hi, (((hmem p).toLp _ : L2E lo hi) : ℝ → ℝ) (-y) ^ 2) =
            2 * (∫ y in Icc lo hi, (p.ofLp.1 : ℝ → ℝ) y ^ 2) +
            2 * (∫ y in Icc lo hi, (p.ofLp.2 : ℝ → ℝ) y ^ 2) := by
          have hI1 : (∫ y in Icc lo hi, (((hmem p).toLp _ : L2E lo hi) : ℝ → ℝ) y ^ 2) =
              ∫ y in Icc lo hi, ((p.ofLp.1 : ℝ → ℝ) y + (p.ofLp.2 : ℝ → ℝ) y) ^ 2 :=
            integral_congr_ae (hp_ae.mono fun y hy => by dsimp only; rw [hy])
          have hI2 : (∫ y in Icc lo hi, (((hmem p).toLp _ : L2E lo hi) : ℝ → ℝ) (-y) ^ 2) =
              ∫ y in Icc lo hi, ((p.ofLp.1 : ℝ → ℝ) y - (p.ofLp.2 : ℝ → ℝ) y) ^ 2 :=
            integral_congr_ae (hn_ae.mono fun y hy => by dsimp only; rw [hy])
          rw [hI1, hI2]
          have hint1 : IntegrableOn (fun y => ((p.ofLp.1 : ℝ → ℝ) y + (p.ofLp.2 : ℝ → ℝ) y) ^ 2) (Icc lo hi) volume :=
            ((memLp_μEplus_iff.1 (Lp.memLp p.ofLp.1)).add (memLp_μEplus_iff.1 (Lp.memLp p.ofLp.2))).integrable_sq
          have hint2 : IntegrableOn (fun y => ((p.ofLp.1 : ℝ → ℝ) y - (p.ofLp.2 : ℝ → ℝ) y) ^ 2) (Icc lo hi) volume :=
            ((memLp_μEplus_iff.1 (Lp.memLp p.ofLp.1)).sub (memLp_μEplus_iff.1 (Lp.memLp p.ofLp.2))).integrable_sq
          rw [← integral_add hint1 hint2, ← integral_const_mul, ← integral_const_mul,
            ← integral_add (h1_int.const_mul 2) (h2_int.const_mul 2)]
          refine setIntegral_congr_fun measurableSet_Icc fun y _ => by ring
        rw [hadd_sq, L2Eplus_norm_sq_eq hle p.ofLp.1, L2Eplus_norm_sq_eq hle p.ofLp.2,
          intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle,
          MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo,
          ← MeasureTheory.integral_Icc_eq_integral_Ioo, ← MeasureTheory.integral_Icc_eq_integral_Ioo]
      rw [one_mul]
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq.le)

lemma fromEvenOddCLM_coeFn {lo hi : ℝ} (hlo : 0 < lo) (hle : lo ≤ hi)
    (p : WithLp 2 (L2Eplus lo hi × L2Eplus lo hi)) :
    ((fromEvenOddCLM hlo hle p : L2E lo hi) : ℝ → ℝ) =ᵐ[volume.restrict (symE lo hi)]
      fun y => if 0 ≤ y then (p.ofLp.1 : ℝ → ℝ) y + (p.ofLp.2 : ℝ → ℝ) y
        else (p.ofLp.1 : ℝ → ℝ) (-y) - (p.ofLp.2 : ℝ → ℝ) (-y) := by
  dsimp only [fromEvenOddCLM, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  exact MemLp.coeFn_toLp _

lemma fromEvenOdd_even_odd {lo hi : ℝ} (hlo : 0 < lo) (hle : lo ≤ hi) (u : L2E lo hi) :
    fromEvenOddCLM hlo hle (WithLp.toLp 2 (evenPartCLM hlo hle u, oddPartCLM hlo hle u)) = u := by
  refine Lp.ext ?_
  have h1 := fromEvenOddCLM_coeFn hlo hle (WithLp.toLp 2 (evenPartCLM hlo hle u, oddPartCLM hlo hle u))
  have he := evenPartCLM_coeFn hlo hle u
  have ho := oddPartCLM_coeFn hlo hle u
  refine h1.trans ?_
  let P : ℝ → Prop := fun y =>
    (if 0 ≤ y then ((evenPartCLM hlo hle u : L2Eplus lo hi) : ℝ → ℝ) y + ((oddPartCLM hlo hle u : L2Eplus lo hi) : ℝ → ℝ) y
      else ((evenPartCLM hlo hle u : L2Eplus lo hi) : ℝ → ℝ) (-y) - ((oddPartCLM hlo hle u : L2Eplus lo hi) : ℝ → ℝ) (-y)) =
    (u : ℝ → ℝ) y
  have hgoal : ∀ᵐ y ∂(volume.restrict (symE lo hi)), P y := by
    rw [symE_eq_union hlo, ae_restrict_union_iff]
    constructor
    · filter_upwards [ae_restrict_mem measurableSet_Icc, measurePreserving_neg_Icc'.quasiMeasurePreserving.ae he,
        measurePreserving_neg_Icc'.quasiMeasurePreserving.ae ho] with y hy hey hoy
      dsimp only [P]
      have hny : ¬ 0 ≤ y := by linarith [hy.2]
      simp only [hny, ite_false]
      rw [hey, hoy, neg_neg]; ring
    · filter_upwards [ae_restrict_mem measurableSet_Icc, he, ho] with y hy hey hoy
      dsimp only [P]
      have hpy : 0 ≤ y := hlo.le.trans hy.1
      simp only [hpy, ite_true]
      rw [hey, hoy]; ring
  exact hgoal

lemma even_odd_fromEvenOdd {lo hi : ℝ} (hlo : 0 < lo) (hle : lo ≤ hi)
    (p : WithLp 2 (L2Eplus lo hi × L2Eplus lo hi)) :
    evenPartCLM hlo hle (fromEvenOddCLM hlo hle p) = p.ofLp.1 ∧
    oddPartCLM hlo hle (fromEvenOddCLM hlo hle p) = p.ofLp.2 := by
  have hsub : Icc lo hi ⊆ symE lo hi := by rw [symE_eq_union hlo]; exact subset_union_right
  have hp := ae_mono (Measure.restrict_mono hsub le_rfl) (fromEvenOddCLM_coeFn hlo hle p)
  have hn := ae_mono (Measure.restrict_mono hsub le_rfl)
    (measurePreserving_neg_symE'.quasiMeasurePreserving.ae (fromEvenOddCLM_coeFn hlo hle p))
  constructor
  · refine L2Eplus.ext ?_
    filter_upwards [evenPartCLM_coeFn hlo hle (fromEvenOddCLM hlo hle p), hp, hn,
      ae_restrict_mem measurableSet_Icc] with y h1 h2 h3 hy
    have hpy : 0 ≤ y := hlo.le.trans hy.1
    have hny : ¬ 0 ≤ -y := by linarith [hy.1]
    rw [h1, h2, h3]; simp only [hpy, hny, ite_true, ite_false, neg_neg]; ring
  · refine L2Eplus.ext ?_
    filter_upwards [oddPartCLM_coeFn hlo hle (fromEvenOddCLM hlo hle p), hp, hn,
      ae_restrict_mem measurableSet_Icc] with y h1 h2 h3 hy
    have hpy : 0 ≤ y := hlo.le.trans hy.1
    have hny : ¬ 0 ≤ -y := by linarith [hy.1]
    rw [h1, h2, h3]; simp only [hpy, hny, ite_true, ite_false, neg_neg]; ring

lemma fromEvenOddCLM_norm_eq {lo hi : ℝ} (hlo : 0 < lo) (hle : lo ≤ hi)
    (p : WithLp 2 (L2Eplus lo hi × L2Eplus lo hi)) :
    ‖fromEvenOddCLM hlo hle p‖ = ‖p‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  have h1 := evenPart_oddPart_norm_sq_add hlo hle (fromEvenOddCLM hlo hle p)
  have h2 := even_odd_fromEvenOdd hlo hle p
  rw [h2.1, h2.2] at h1
  rw [withLp_prod_norm_sq p, ← h1]

/-- Exact Hilbert isomorphism `toPair12CLM : ModeH P → WithLp 2 (PairH P × PairH P)`:
`(c, s) ↦ ((evenPart s, oddPart c), (evenPart c, -oddPart s))`. -/
def toPair12CLM {P : Profile} (hP : P.IsStrip) :
    ModeH P →L[ℝ] WithLp 2 (PairH P × PairH P) :=
  let hlo := hP.lo_pos
  let hle := hP.lo_lt_hi.le
  LinearMap.mkContinuous
    { toFun := fun cs => WithLp.toLp 2
        (WithLp.toLp 2 (evenPartCLM hlo hle cs.ofLp.2, oddPartCLM hlo hle cs.ofLp.1),
         WithLp.toLp 2 (evenPartCLM hlo hle cs.ofLp.1, -(oddPartCLM hlo hle cs.ofLp.2)))
      map_add' := fun x y => by
        apply WithLp.ofLp_injective; apply Prod.ext
        · apply WithLp.ofLp_injective; apply Prod.ext <;> simp [WithLp.ofLp_add, map_add]
        · apply WithLp.ofLp_injective; apply Prod.ext
          · simp [WithLp.ofLp_add, map_add]
          · simp [WithLp.ofLp_add, map_add]; abel
      map_smul' := fun r x => by
        apply WithLp.ofLp_injective; apply Prod.ext
        · apply WithLp.ofLp_injective; apply Prod.ext <;> simp [WithLp.ofLp_smul, map_smul]
        · apply WithLp.ofLp_injective; apply Prod.ext <;> simp [WithLp.ofLp_smul, map_smul, smul_neg] }
    1
    (fun cs => by
      have hsq : ‖WithLp.toLp 2
          (WithLp.toLp 2 (evenPartCLM hlo hle cs.ofLp.2, oddPartCLM hlo hle cs.ofLp.1),
           WithLp.toLp 2 (evenPartCLM hlo hle cs.ofLp.1, -(oddPartCLM hlo hle cs.ofLp.2)))‖ ^ 2 =
          ‖cs‖ ^ 2 := by
        rw [withLp_prod_norm_sq, withLp_prod_norm_sq, withLp_prod_norm_sq, withLp_prod_norm_sq]
        dsimp only [WithLp.ofLp_toLp]
        rw [norm_neg]
        have h1 := evenPart_oddPart_norm_sq_add hlo hle cs.ofLp.1
        have h2 := evenPart_oddPart_norm_sq_add hlo hle cs.ofLp.2
        linarith
      rw [one_mul]; exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq.le)

/-- Exact inverse Hilbert isomorphism `ofPair12CLM : WithLp 2 (PairH P × PairH P) → ModeH P`:
`((e₁, f₁), (e₂, f₂)) ↦ (fromEvenOdd (e₂, f₁), fromEvenOdd (e₁, -f₂))`. -/
def ofPair12CLM {P : Profile} (hP : P.IsStrip) :
    WithLp 2 (PairH P × PairH P) →L[ℝ] ModeH P :=
  let hlo := hP.lo_pos
  let hle := hP.lo_lt_hi.le
  LinearMap.mkContinuous
    { toFun := fun pp => WithLp.toLp 2
        (fromEvenOddCLM hlo hle (WithLp.toLp 2 (pp.ofLp.2.ofLp.1, pp.ofLp.1.ofLp.2)),
         fromEvenOddCLM hlo hle (WithLp.toLp 2 (pp.ofLp.1.ofLp.1, -pp.ofLp.2.ofLp.2)))
      map_add' := fun x y => by
        have h1 : WithLp.toLp 2 ((x + y).ofLp.2.ofLp.1, (x + y).ofLp.1.ofLp.2) =
            WithLp.toLp 2 (x.ofLp.2.ofLp.1, x.ofLp.1.ofLp.2) +
              WithLp.toLp 2 (y.ofLp.2.ofLp.1, y.ofLp.1.ofLp.2) := rfl
        have h2 : WithLp.toLp 2 ((x + y).ofLp.1.ofLp.1, -(x + y).ofLp.2.ofLp.2) =
            WithLp.toLp 2 (x.ofLp.1.ofLp.1, -x.ofLp.2.ofLp.2) +
              WithLp.toLp 2 (y.ofLp.1.ofLp.1, -y.ofLp.2.ofLp.2) := by
          apply WithLp.ofLp_injective; apply Prod.ext
          · rfl
          · simp [WithLp.ofLp_add]; abel
        show WithLp.toLp 2 _ = WithLp.toLp 2 _ + WithLp.toLp 2 _
        rw [h1, h2, map_add, map_add]; rfl
      map_smul' := fun r x => by
        have h1 : WithLp.toLp 2 ((r • x).ofLp.2.ofLp.1, (r • x).ofLp.1.ofLp.2) =
            r • WithLp.toLp 2 (x.ofLp.2.ofLp.1, x.ofLp.1.ofLp.2) := rfl
        have h2 : WithLp.toLp 2 ((r • x).ofLp.1.ofLp.1, -(r • x).ofLp.2.ofLp.2) =
            r • WithLp.toLp 2 (x.ofLp.1.ofLp.1, -x.ofLp.2.ofLp.2) := by
          apply WithLp.ofLp_injective; apply Prod.ext <;> simp [smul_neg]
        show WithLp.toLp 2 _ = r • WithLp.toLp 2 _
        rw [h1, h2, map_smul, map_smul]; rfl }
    1
    (fun pp => by
      have hsq : ‖WithLp.toLp 2
          (fromEvenOddCLM hlo hle (WithLp.toLp 2 (pp.ofLp.2.ofLp.1, pp.ofLp.1.ofLp.2)),
           fromEvenOddCLM hlo hle (WithLp.toLp 2 (pp.ofLp.1.ofLp.1, -pp.ofLp.2.ofLp.2)))‖ ^ 2 ≤
          ‖pp‖ ^ 2 := by
        rw [withLp_prod_norm_sq, withLp_prod_norm_sq, withLp_prod_norm_sq, withLp_prod_norm_sq]
        dsimp only [WithLp.ofLp_toLp]
        have ha : ‖fromEvenOddCLM hlo hle (WithLp.toLp 2 (pp.ofLp.2.ofLp.1, pp.ofLp.1.ofLp.2))‖ ≤
            ‖WithLp.toLp 2 (pp.ofLp.2.ofLp.1, pp.ofLp.1.ofLp.2)‖ :=
          (fromEvenOddCLM_norm_eq hlo hle _).le
        have hb : ‖fromEvenOddCLM hlo hle (WithLp.toLp 2 (pp.ofLp.1.ofLp.1, -pp.ofLp.2.ofLp.2))‖ ≤
            ‖WithLp.toLp 2 (pp.ofLp.1.ofLp.1, -pp.ofLp.2.ofLp.2)‖ :=
          (fromEvenOddCLM_norm_eq hlo hle _).le
        have ha2 : ‖fromEvenOddCLM hlo hle (WithLp.toLp 2 (pp.ofLp.2.ofLp.1, pp.ofLp.1.ofLp.2))‖ ^ 2 ≤
            ‖pp.ofLp.2.ofLp.1‖ ^ 2 + ‖pp.ofLp.1.ofLp.2‖ ^ 2 := by
          calc _ ≤ ‖WithLp.toLp 2 (pp.ofLp.2.ofLp.1, pp.ofLp.1.ofLp.2)‖ ^ 2 :=
                pow_le_pow_left₀ (norm_nonneg _) ha 2
            _ = _ := withLp_prod_norm_sq _
        have hb2 : ‖fromEvenOddCLM hlo hle (WithLp.toLp 2 (pp.ofLp.1.ofLp.1, -pp.ofLp.2.ofLp.2))‖ ^ 2 ≤
            ‖pp.ofLp.1.ofLp.1‖ ^ 2 + ‖pp.ofLp.2.ofLp.2‖ ^ 2 := by
          calc _ ≤ ‖WithLp.toLp 2 (pp.ofLp.1.ofLp.1, -pp.ofLp.2.ofLp.2)‖ ^ 2 :=
                pow_le_pow_left₀ (norm_nonneg _) hb 2
            _ = ‖pp.ofLp.1.ofLp.1‖ ^ 2 + ‖-pp.ofLp.2.ofLp.2‖ ^ 2 := withLp_prod_norm_sq _
            _ = _ := by rw [norm_neg]
        linarith
      rw [one_mul]; exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq)

lemma ofPair12_toPair12 {P : Profile} (hP : P.IsStrip) (cs : ModeH P) :
    ofPair12CLM hP (toPair12CLM hP cs) = cs := by
  apply WithLp.ofLp_injective; apply Prod.ext
  · dsimp only [ofPair12CLM, toPair12CLM, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
      WithLp.ofLp_toLp]
    exact fromEvenOdd_even_odd hP.lo_pos hP.lo_lt_hi.le cs.ofLp.1
  · dsimp only [ofPair12CLM, toPair12CLM, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
      WithLp.ofLp_toLp]
    rw [neg_neg]
    exact fromEvenOdd_even_odd hP.lo_pos hP.lo_lt_hi.le cs.ofLp.2

lemma toPair12_ofPair12 {P : Profile} (hP : P.IsStrip) (pp : WithLp 2 (PairH P × PairH P)) :
    toPair12CLM hP (ofPair12CLM hP pp) = pp := by
  have h1 := even_odd_fromEvenOdd hP.lo_pos hP.lo_lt_hi.le (WithLp.toLp 2 (pp.ofLp.2.ofLp.1, pp.ofLp.1.ofLp.2))
  have h2 := even_odd_fromEvenOdd hP.lo_pos hP.lo_lt_hi.le (WithLp.toLp 2 (pp.ofLp.1.ofLp.1, -pp.ofLp.2.ofLp.2))
  dsimp only [WithLp.ofLp_toLp] at h1 h2
  apply WithLp.ofLp_injective; apply Prod.ext
  · apply WithLp.ofLp_injective; apply Prod.ext
    · dsimp only [ofPair12CLM, toPair12CLM, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
        WithLp.ofLp_toLp]
      exact h2.1
    · dsimp only [ofPair12CLM, toPair12CLM, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
        WithLp.ofLp_toLp]
      exact h1.2
  · apply WithLp.ofLp_injective; apply Prod.ext
    · dsimp only [ofPair12CLM, toPair12CLM, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
        WithLp.ofLp_toLp]
      exact h1.1
    · dsimp only [ofPair12CLM, toPair12CLM, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
        WithLp.ofLp_toLp]
      rw [h2.2, neg_neg]

lemma toPair12_norm_eq {P : Profile} (hP : P.IsStrip) (cs : ModeH P) :
    ‖toPair12CLM hP cs‖ = ‖cs‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  dsimp only [toPair12CLM, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  rw [withLp_prod_norm_sq, withLp_prod_norm_sq, withLp_prod_norm_sq, withLp_prod_norm_sq]
  dsimp only [WithLp.ofLp_toLp]
  rw [norm_neg]
  have h1 := evenPart_oddPart_norm_sq_add hP.lo_pos hP.lo_lt_hi.le cs.ofLp.1
  have h2 := evenPart_oddPart_norm_sq_add hP.lo_pos hP.lo_lt_hi.le cs.ofLp.2
  linarith

lemma ofPair12_norm_eq {P : Profile} (hP : P.IsStrip) (pp : WithLp 2 (PairH P × PairH P)) :
    ‖ofPair12CLM hP pp‖ = ‖pp‖ := by
  rw [← toPair12_norm_eq hP (ofPair12CLM hP pp), toPair12_ofPair12 hP pp]

/-! ### Part 3: Frozen pair operator `pairOpW`, spectral projections, and per-mode BVP solvers -/

/-- Frozen pair operator `(e, f) ↦ (κ K f, -κ D e)` on `PairH S.P` (`B = 0`). -/
def pairOpW {S : Shear} {c C : ℝ} (hS : GoodShear S c C) {κ : ℝ} (hκ : 0 < κ) :
    PairH S.P →L[ℝ] PairH S.P :=
  let A := pairOp κ (opDCLM hS hκ le_rfl) (opKCLM hS hκ le_rfl)
  let e1 : PairH S.P →L[ℝ] (L2Eplus S.P.lo S.P.hi × L2Eplus S.P.lo S.P.hi) :=
    (WithLp.linearEquiv 2 ℝ (L2Eplus S.P.lo S.P.hi × L2Eplus S.P.lo S.P.hi)).toLinearMap.mkContinuous 1
      fun p => by
        rw [one_mul, Prod.norm_def]
        have hsq : ‖p‖ ^ 2 = ‖p.ofLp.1‖ ^ 2 + ‖p.ofLp.2‖ ^ 2 := withLp_prod_norm_sq p
        refine max_le ?_ ?_
        · change ‖p.ofLp.1‖ ≤ ‖p‖
          exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by nlinarith [sq_nonneg ‖p.ofLp.2‖])
        · change ‖p.ofLp.2‖ ≤ ‖p‖
          exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by nlinarith [sq_nonneg ‖p.ofLp.1‖])
  let e2 : (L2Eplus S.P.lo S.P.hi × L2Eplus S.P.lo S.P.hi) →L[ℝ] PairH S.P :=
    (WithLp.linearEquiv 2 ℝ (L2Eplus S.P.lo S.P.hi × L2Eplus S.P.lo S.P.hi)).symm.toLinearMap.mkContinuous (√2)
      fun p => by
        have hsq : ‖WithLp.toLp 2 p‖ ^ 2 = ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 := withLp_prod_norm_sq (WithLp.toLp 2 p)
        have h1 : ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 ≤ (√2 * ‖p‖) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt two_pos.le]
          have ha : ‖p.1‖ ^ 2 ≤ ‖p‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_fst_le p) 2
          have hb : ‖p.2‖ ^ 2 ≤ ‖p‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_snd_le p) 2
          linarith
        exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 (hsq.trans_le h1)
  e2.comp (A.comp e1)

@[simp]
lemma pairOpW_apply {S : Shear} {c C : ℝ} (hS : GoodShear S c C) {κ : ℝ} (hκ : 0 < κ) (p : PairH S.P) :
    pairOpW hS hκ p = WithLp.toLp 2 (κ • opKCLM hS hκ le_rfl p.ofLp.2, -(κ • opDCLM hS hκ le_rfl p.ofLp.1)) := by
  dsimp only [pairOpW, ContinuousLinearMap.comp_apply, LinearMap.mkContinuous_apply,
    LinearEquiv.coe_toLinearMap, WithLp.linearEquiv_apply, WithLp.linearEquiv_symm_apply]
  simp [pairOp_apply]

/-- Derivative of `t ↦ NormedSpace.exp (t • A)` for any CLM `A`. -/
lemma hasDerivAt_exp_clm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (A : E →L[ℝ] E) (t : ℝ) :
    HasDerivAt (fun τ : ℝ => NormedSpace.exp (τ • A))
      (A.comp (NormedSpace.exp (t • A))) t := by
  have h1 := hasDerivAt_exp_smul_const' A t
  simpa [ContinuousLinearMap.mul_def] using h1

/-- `NormedSpace.exp (t • pairOpW hS hκ)` generates an exact `S.IsPairSol κ 0`! -/
lemma pairOpW_exp_isPairSol {S : Shear} {c C : ℝ} (hS : GoodShear S c C) {κ : ℝ} (hκ : 0 < κ)
    (v₀ : PairH S.P) :
    S.IsPairSol κ 0
      (fun τ => (((NormedSpace.exp (τ • pairOpW hS hκ)) v₀).ofLp.1 : ℝ → ℝ))
      (fun τ => (((NormedSpace.exp (τ • pairOpW hS hκ)) v₀).ofLp.2 : ℝ → ℝ)) := by
  let A := pairOpW hS hκ
  let v : ℝ → PairH S.P := fun τ => (NormedSpace.exp (τ • A)) v₀
  have hv_deriv : ∀ τ : ℝ, HasDerivAt v (A (v τ)) τ := fun τ =>
    (ContinuousLinearMap.apply ℝ (PairH S.P) v₀).hasFDerivAt.comp_hasDerivAt τ (hasDerivAt_exp_clm A τ)
  refine ⟨fun τ => ⟨L2Eplus_is_L2 (v τ).ofLp.1, L2Eplus_is_L2 (v τ).ofLp.2⟩, fun g hg τ => ?_⟩
  set x : L2Eplus S.P.lo S.P.hi := (memLp_μEplus_iff.2 hg).toLp g
  have hx_ae : (x : ℝ → ℝ) =ᵐ[volume.restrict S.P.Eplus] g := ae_μEplus_iff.1 (MemLp.coeFn_toLp _)
  have h1_eq : (fun s => S.ip g ((v s).ofLp.1 : ℝ → ℝ)) = fun s => ⟪x, (v s).ofLp.1⟫ := by
    ext s; rw [L2Eplus_inner_eq_ip hS]; exact (ip_congr_ae_Eplus'' hS hx_ae EventuallyEq.rfl).symm
  have h2_eq : (fun s => S.ip g ((v s).ofLp.2 : ℝ → ℝ)) = fun s => ⟪x, (v s).ofLp.2⟫ := by
    ext s; rw [L2Eplus_inner_eq_ip hS]; exact (ip_congr_ae_Eplus'' hS hx_ae EventuallyEq.rfl).symm
  let p1 : PairH S.P →L[ℝ] L2Eplus S.P.lo S.P.hi :=
    LinearMap.mkContinuous { toFun := fun p => p.ofLp.1, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } 1
      fun p => by
        rw [one_mul]; change ‖p.ofLp.1‖ ≤ ‖p‖; have hsq := withLp_prod_norm_sq p
        exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by nlinarith [sq_nonneg ‖p.ofLp.2‖])
  let p2 : PairH S.P →L[ℝ] L2Eplus S.P.lo S.P.hi :=
    LinearMap.mkContinuous { toFun := fun p => p.ofLp.2, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } 1
      fun p => by
        rw [one_mul]; change ‖p.ofLp.2‖ ≤ ‖p‖; have hsq := withLp_prod_norm_sq p
        exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by nlinarith [sq_nonneg ‖p.ofLp.1‖])
  have hv1 : HasDerivAt (fun s => (v s).ofLp.1) (κ • opKCLM hS hκ le_rfl (v τ).ofLp.2) τ :=
    (p1.hasFDerivAt.comp_hasDerivAt τ (hv_deriv τ)).congr_deriv (by simp [p1, A])
  have hv2 : HasDerivAt (fun s => (v s).ofLp.2) (-(κ • opDCLM hS hκ le_rfl (v τ).ofLp.1)) τ :=
    (p2.hasFDerivAt.comp_hasDerivAt τ (hv_deriv τ)).congr_deriv (by simp [p2, A])
  constructor
  · rw [h1_eq]
    have hd := (hasDerivAt_const τ x).inner ℝ hv1
    refine hd.congr_deriv ?_
    rw [inner_zero_left, add_zero, inner_smul_right, opKCLM_inner]
    congr 1; exact ip_congr_ae_Eplus'' hS hx_ae EventuallyEq.rfl
  · rw [h2_eq]
    have hd := (hasDerivAt_const τ x).inner ℝ hv2
    refine hd.congr_deriv ?_
    rw [inner_zero_left, add_zero, inner_neg_right, inner_smul_right, opDCLM_inner]
    have := ip_congr_ae_Eplus'' hS hx_ae (EventuallyEq.rfl (f := S.opD κ 0 ((v τ).ofLp.1 : ℝ → ℝ)))
    rw [this]

/-- Sharp zero-loss transfer of a `S.pairNorm` bound on `S.IsPairSol κ 0` to `‖exp (t • pairOpW) v₀‖`. -/
lemma pairOpW_exp_norm_le_of_pairSol {S : Shear} {c C : ℝ} (hS : GoodShear S c C) {κ : ℝ} (hκ : 0 < κ)
    {M : ℝ} {t : ℝ} (v₀ : PairH S.P)
    (hbd : ∀ e f, S.IsPairSol κ 0 e f →
      e 0 = (v₀.ofLp.1 : ℝ → ℝ) → f 0 = (v₀.ofLp.2 : ℝ → ℝ) →
      S.pairNorm (e t) (f t) ≤ M * S.pairNorm (e 0) (f 0)) :
    ‖(NormedSpace.exp (t • pairOpW hS hκ)) v₀‖ ≤ M * ‖v₀‖ := by
  have his := pairOpW_exp_isPairSol hS hκ v₀
  have hv0 : (NormedSpace.exp ((0 : ℝ) • pairOpW hS hκ)) v₀ = v₀ := by
    rw [zero_smul, NormedSpace.exp_zero]; rfl
  have h1 := hbd _ _ his (by rw [hv0]) (by rw [hv0])
  rwa [← pairH_norm_eq_pairNorm hS, hv0, ← pairH_norm_eq_pairNorm hS] at h1

/-- Exact frozen mode operator on `ModeH S.P` (`n ≥ 1`, `κ > 0`):
conjugation of `pairOpW × pairOpW` by `toPair12CLM` / `ofPair12CLM`. -/
def flatModeOpCLM {S : Shear} {c C : ℝ} (hS : GoodShear S c C) {κ : ℝ} (hκ : 0 < κ) :
    ModeH S.P →L[ℝ] ModeH S.P :=
  let A := pairOpW hS hκ
  let diagA : WithLp 2 (PairH S.P × PairH S.P) →L[ℝ] WithLp 2 (PairH S.P × PairH S.P) :=
    LinearMap.mkContinuous
      { toFun := fun pp => WithLp.toLp 2 (A pp.ofLp.1, A pp.ofLp.2)
        map_add' := fun x y => by apply WithLp.ofLp_injective; apply Prod.ext <;> simp [map_add]
        map_smul' := fun r x => by apply WithLp.ofLp_injective; apply Prod.ext <;> simp [map_smul] }
      ‖A‖
      (fun pp => by
        have hsq : ‖WithLp.toLp 2 (A pp.ofLp.1, A pp.ofLp.2)‖ ^ 2 ≤ (‖A‖ * ‖pp‖) ^ 2 := by
          rw [withLp_prod_norm_sq (WithLp.toLp 2 (A pp.ofLp.1, A pp.ofLp.2)), mul_pow, withLp_prod_norm_sq pp]
          dsimp only [WithLp.ofLp_toLp]
          have h1 : ‖A pp.ofLp.1‖ ^ 2 ≤ (‖A‖ * ‖pp.ofLp.1‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (A.le_opNorm _) 2
          have h2 : ‖A pp.ofLp.2‖ ^ 2 ≤ (‖A‖ * ‖pp.ofLp.2‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (A.le_opNorm _) 2
          rw [mul_pow] at h1 h2; rw [mul_add]; linarith
        exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 hsq)
  (ofPair12CLM hS.strip).comp (diagA.comp (toPair12CLM hS.strip))

lemma toPair12_flatModeOpCLM {S : Shear} {c C : ℝ} (hS : GoodShear S c C) {κ : ℝ} (hκ : 0 < κ)
    (cs : ModeH S.P) :
    toPair12CLM hS.strip (flatModeOpCLM hS hκ cs) =
      WithLp.toLp 2 (pairOpW hS hκ (toPair12CLM hS.strip cs).ofLp.1,
        pairOpW hS hκ (toPair12CLM hS.strip cs).ofLp.2) := by
  dsimp only [flatModeOpCLM, ContinuousLinearMap.comp_apply]
  rw [toPair12_ofPair12]
  rfl

/-! ### Part 3b: Rank-1 spectral projections `(P_+, P_-, P_c)` for a growing mode `IsCritical` -/

/-- Critical eigenvector `qH ∈ L2Eplus` from `S.IsCritical κ 0 z qk Pk`. -/
def critQ {S : Shear} {κ z : ℝ} {qk Pk : ℝ → ℝ} (hcr : S.IsCritical κ 0 z qk Pk) :
    L2Eplus S.P.lo S.P.hi :=
  L2Eplus.ofL2 hcr.q_L2

/-- Critical eigenvector `PH ∈ L2Eplus` from `S.IsCritical κ 0 z qk Pk`. -/
def critP {S : Shear} {κ z : ℝ} {qk Pk : ℝ → ℝ} (hcr : S.IsCritical κ 0 z qk Pk) :
    L2Eplus S.P.lo S.P.hi :=
  L2Eplus.ofL2 hcr.P_L2

/-- Growing eigenvector `(qH, PH) ∈ PairH S.P`. -/
def critVecPlus {S : Shear} {κ z : ℝ} {qk Pk : ℝ → ℝ} (hcr : S.IsCritical κ 0 z qk Pk) :
    PairH S.P :=
  WithLp.toLp 2 (critQ hcr, critP hcr)

/-- Decaying eigenvector `(qH, -PH) ∈ PairH S.P`. -/
def critVecMinus {S : Shear} {κ z : ℝ} {qk Pk : ℝ → ℝ} (hcr : S.IsCritical κ 0 z qk Pk) :
    PairH S.P :=
  WithLp.toLp 2 (critQ hcr, -(critP hcr))

lemma crit_opD_opK {S : Shear} {c C : ℝ} (hS : GoodShear S c C) {κ z : ℝ} {qk Pk : ℝ → ℝ}
    (hκ : 0 < κ) (hcr : S.IsCritical κ 0 z qk Pk) :
    opDCLM hS hκ le_rfl (critQ hcr) = (-z) • critP hcr ∧
    opKCLM hS hκ le_rfl (critP hcr) = z • critQ hcr := by
  constructor
  · refine L2Eplus.ext ?_
    have hq_ae : ((critQ hcr : L2Eplus S.P.lo S.P.hi) : ℝ → ℝ) =ᵐ[volume.restrict S.P.Eplus] qk :=
      L2Eplus.coeFn_ofL2 hcr.q_L2
    have hP_ae : ((critP hcr : L2Eplus S.P.lo S.P.hi) : ℝ → ℝ) =ᵐ[volume.restrict S.P.Eplus] Pk :=
      L2Eplus.coeFn_ofL2 hcr.P_L2
    have hD_congr : S.opD κ 0 ((critQ hcr : L2Eplus S.P.lo S.P.hi) : ℝ → ℝ) =ᵐ[volume.restrict S.P.Eplus]
        S.opD κ 0 qk := opD_congr_ae_Eplus' hS hq_ae
    filter_upwards [opDCLM_coeFn hS hκ le_rfl (critQ hcr), hD_congr, hcr.eqD,
      ae_μEplus_iff.1 (Lp.coeFn_smul (-z) (critP hcr)), hP_ae] with y h1 h2 h3 h4 h5
    rw [h1, h2, h3, h4, Pi.smul_apply, smul_eq_mul, h5]
  · refine L2Eplus.ext ?_
    have hq_ae : ((critQ hcr : L2Eplus S.P.lo S.P.hi) : ℝ → ℝ) =ᵐ[volume.restrict S.P.Eplus] qk :=
      L2Eplus.coeFn_ofL2 hcr.q_L2
    have hP_ae : ((critP hcr : L2Eplus S.P.lo S.P.hi) : ℝ → ℝ) =ᵐ[volume.restrict S.P.Eplus] Pk :=
      L2Eplus.coeFn_ofL2 hcr.P_L2
    have hK_congr : S.opK κ 0 ((critP hcr : L2Eplus S.P.lo S.P.hi) : ℝ → ℝ) =ᵐ[volume.restrict S.P.Eplus]
        S.opK κ 0 Pk := opK_congr_ae_Eplus' hS hP_ae
    filter_upwards [opKCLM_coeFn hS hκ le_rfl (critP hcr), hK_congr, hcr.eqK,
      ae_μEplus_iff.1 (Lp.coeFn_smul z (critQ hcr)), hq_ae] with y h1 h2 h3 h4 h5
    rw [h1, h2, h3, h4, Pi.smul_apply, smul_eq_mul, h5]

lemma crit_inner_q_P {S : Shear} {c C : ℝ} (hS : GoodShear S c C) {κ z : ℝ} {qk Pk : ℝ → ℝ}
    (hκ : 0 < κ) (hcr : S.IsCritical κ 0 z qk Pk) :
    ⟪critQ hcr, critP hcr⟫ = z⁻¹ := by
  have h1 : ⟪critQ hcr, opDCLM hS hκ le_rfl (critQ hcr)⟫ = -1 := by
    rw [opDCLM_inner]
    have hq_ae : ((critQ hcr : L2Eplus S.P.lo S.P.hi) : ℝ → ℝ) =ᵐ[volume.restrict S.P.Eplus] qk :=
      L2Eplus.coeFn_ofL2 hcr.q_L2
    rw [ip_congr_ae_Eplus'' hS hq_ae (opD_congr_ae_Eplus' hS hq_ae)]
    exact hcr.norm
  rw [(crit_opD_opK hS hκ hcr).1, inner_smul_right] at h1
  have hz : z ≠ 0 := hcr.z_pos.ne'
  field_simp [hz]; linarith

lemma crit_pairOpW_eigen {S : Shear} {c C : ℝ} (hS : GoodShear S c C) {κ z : ℝ} {qk Pk : ℝ → ℝ}
    (hκ : 0 < κ) (hcr : S.IsCritical κ 0 z qk Pk) :
    pairOpW hS hκ (critVecPlus hcr) = (κ * z) • critVecPlus hcr ∧
    pairOpW hS hκ (critVecMinus hcr) = (-(κ * z)) • critVecMinus hcr := by
  obtain ⟨hD, hK⟩ := crit_opD_opK hS hκ hcr
  constructor
  · rw [pairOpW_apply]; dsimp only [critVecPlus, WithLp.ofLp_toLp]
    rw [hK, hD, smul_smul, smul_smul, mul_neg, neg_smul, neg_neg]
    rfl
  · rw [pairOpW_apply]; dsimp only [critVecMinus, WithLp.ofLp_toLp]
    rw [map_neg, hK, hD, smul_neg, smul_smul, smul_smul, mul_neg, neg_smul, neg_neg]
    apply WithLp.ofLp_injective; apply Prod.ext
    · simp [neg_smul]
    · simp [neg_smul]

/-- Exact eigenvector exponential: if `A v = λ • v`, then `NormedSpace.exp (t • A) v = exp (λ * t) • v`. -/
lemma exp_clm_eigen {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (A : E →L[ℝ] E) {v : E} {lam : ℝ} (hev : A v = lam • v) (t : ℝ) :
    (NormedSpace.exp (t • A)) v = exp (lam * t) • v := by
  let a : ℝ := min 0 t
  let b : ℝ := max 0 t
  have hab : a ≤ b := le_trans (min_le_left _ _) (le_max_left _ _)
  have h0 : (0 : ℝ) ∈ Icc a b := ⟨min_le_left _ _, le_max_left _ _⟩
  have ht : t ∈ Icc a b := ⟨min_le_right _ _, le_max_right _ _⟩
  obtain ⟨y₀, _, huniq⟩ := linear_banach_ode_exists_unique hab h0 (norm_nonneg A) le_rfl
    (fun _ => A) (fun _ => (0 : E)) aestronglyMeasurable_const aestronglyMeasurable_const
    (fun _ _ => le_rfl) (fun _ _ => by simp) v
  let y₁ : C(Icc a b, E) := ⟨fun s => (NormedSpace.exp ((s : ℝ) • A)) v,
    ((ContinuousLinearMap.apply ℝ E v).continuous.comp (continuous_exp_smul_clm A)).comp continuous_subtypeVal⟩
  let y₂ : C(Icc a b, E) := ⟨fun s => exp (lam * (s : ℝ)) • v,
    ((continuous_exp.comp (continuous_const.mul continuous_id)).smul continuous_const).comp
      continuous_subtypeVal⟩
  have hy₁ : ∀ s : Icc a b, y₁ s = v + ∫ τ in (0 : ℝ)..(s : ℝ), (A (y₁ (Set.projIcc a b hab τ)) + 0) := fun s => by
    have hder : ∀ τ ∈ uIcc (0 : ℝ) (s : ℝ),
        HasDerivAt (fun r => (NormedSpace.exp (r • A)) v) (A ((NormedSpace.exp (τ • A)) v)) τ := fun τ _ =>
      (ContinuousLinearMap.apply ℝ E v).hasFDerivAt.comp_hasDerivAt τ (hasDerivAt_exp_clm A τ)
    have hint : IntervalIntegrable (fun τ => A ((NormedSpace.exp (τ • A)) v)) volume 0 (s : ℝ) :=
      (A.continuous.comp ((ContinuousLinearMap.apply ℝ E v).continuous.comp (continuous_exp_smul_clm A))).intervalIntegrable _ _
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hder hint
    have hcongr : ∫ τ in (0 : ℝ)..(s : ℝ), (A (y₁ (Set.projIcc a b hab τ)) + 0) =
        ∫ τ in (0 : ℝ)..(s : ℝ), A ((NormedSpace.exp (τ • A)) v) := by
      refine intervalIntegral.integral_congr fun τ hτ => ?_
      have hτm : τ ∈ Icc a b := uIcc_subset_Icc h0 s.2 hτ
      dsimp only [y₁, ContinuousMap.coe_mk]
      rw [add_zero, Set.projIcc_of_mem hab hτm]; rfl
    rw [hcongr, hftc, zero_smul, NormedSpace.exp_zero]
    change (NormedSpace.exp ((s : ℝ) • A)) v = v + ((NormedSpace.exp ((s : ℝ) • A)) v - v)
    abel
  have hy₂ : ∀ s : Icc a b, y₂ s = v + ∫ τ in (0 : ℝ)..(s : ℝ), (A (y₂ (Set.projIcc a b hab τ)) + 0) := fun s => by
    have hder : ∀ τ ∈ uIcc (0 : ℝ) (s : ℝ),
        HasDerivAt (fun r => exp (lam * r) • v) (A (exp (lam * τ) • v)) τ := fun τ _ => by
      have hd1 : HasDerivAt (fun r => exp (lam * r)) (lam * exp (lam * τ)) τ := by
        have h := ((hasDerivAt_id τ).const_mul lam).exp
        simpa [mul_comm, mul_one] using h
      have hd2 := hd1.smul_const v
      rw [map_smul, hev, smul_smul, mul_comm (exp (lam * τ)) lam]
      exact hd2
    have hint : IntervalIntegrable (fun τ => A (exp (lam * τ) • v)) volume 0 (s : ℝ) :=
      (A.continuous.comp ((continuous_exp.comp (continuous_const.mul continuous_id)).smul continuous_const)).intervalIntegrable _ _
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hder hint
    have hcongr : ∫ τ in (0 : ℝ)..(s : ℝ), (A (y₂ (Set.projIcc a b hab τ)) + 0) =
        ∫ τ in (0 : ℝ)..(s : ℝ), A (exp (lam * τ) • v) := by
      refine intervalIntegral.integral_congr fun τ hτ => ?_
      have hτm : τ ∈ Icc a b := uIcc_subset_Icc h0 s.2 hτ
      dsimp only [y₂, ContinuousMap.coe_mk]
      rw [add_zero, Set.projIcc_of_mem hab hτm]
    rw [hcongr, hftc, mul_zero, exp_zero, one_smul]
    change exp (lam * (s : ℝ)) • v = v + (exp (lam * (s : ℝ)) • v - v)
    abel
  have heq : y₁ = y₂ := (huniq y₁ hy₁).trans (huniq y₂ hy₂).symm
  exact congrArg (fun f : C(Icc a b, E) => f ⟨t, ht⟩) heq

/-- Growing coordinate functional `(z/2)(⟪P, e⟫ + ⟪q, f⟫)` on `PairH S.P`. -/
def growCoordCLM {S : Shear} {κ z : ℝ} {qk Pk : ℝ → ℝ} (hcr : S.IsCritical κ 0 z qk Pk) :
    PairH S.P →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun p => (z / 2) * (⟪critP hcr, p.ofLp.1⟫ + ⟪critQ hcr, p.ofLp.2⟫)
      map_add' := fun x y => by
        change (z / 2) * (⟪critP hcr, x.ofLp.1 + y.ofLp.1⟫ + ⟪critQ hcr, x.ofLp.2 + y.ofLp.2⟫) = _
        rw [inner_add_right, inner_add_right]; ring
      map_smul' := fun r x => by
        change (z / 2) * (⟪critP hcr, r • x.ofLp.1⟫ + ⟪critQ hcr, r • x.ofLp.2⟫) = _
        rw [inner_smul_right, inner_smul_right, RingHom.id_apply, smul_eq_mul]; ring }
    ((z / 2) * ‖critVecPlus hcr‖)
    (fun p => by
      have hz0 : 0 < z := hcr.z_pos
      have hcs : |⟪critP hcr, p.ofLp.1⟫ + ⟪critQ hcr, p.ofLp.2⟫| ≤ ‖critVecPlus hcr‖ * ‖p‖ := by
        have h1 : |⟪critP hcr, p.ofLp.1⟫| ≤ ‖critP hcr‖ * ‖p.ofLp.1‖ := abs_real_inner_le_norm _ _
        have h2 : |⟪critQ hcr, p.ofLp.2⟫| ≤ ‖critQ hcr‖ * ‖p.ofLp.2‖ := abs_real_inner_le_norm _ _
        have hsq : (‖critP hcr‖ * ‖p.ofLp.1‖ + ‖critQ hcr‖ * ‖p.ofLp.2‖) ^ 2 ≤
            (‖critVecPlus hcr‖ * ‖p‖) ^ 2 := by
          rw [mul_pow, withLp_prod_norm_sq (critVecPlus hcr), withLp_prod_norm_sq p]
          dsimp only [critVecPlus, WithLp.ofLp_toLp]
          nlinarith [sq_nonneg (‖critP hcr‖ * ‖p.ofLp.2‖ - ‖critQ hcr‖ * ‖p.ofLp.1‖)]
        have hle := (sq_le_sq₀ (by positivity) (by positivity)).1 hsq
        exact (abs_add_le _ _).trans ((add_le_add h1 h2).trans hle)
      change |(z / 2) * (⟪critP hcr, p.ofLp.1⟫ + ⟪critQ hcr, p.ofLp.2⟫)| ≤ _
      rw [abs_mul, abs_of_pos (half_pos hz0), mul_assoc]
      exact mul_le_mul_of_nonneg_left hcs (half_pos hz0).le)

/-- Decaying coordinate functional `(z/2)(⟪P, e⟫ - ⟪q, f⟫)` on `PairH S.P`. -/
def decCoordCLM {S : Shear} {κ z : ℝ} {qk Pk : ℝ → ℝ} (hcr : S.IsCritical κ 0 z qk Pk) :
    PairH S.P →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun p => (z / 2) * (⟪critP hcr, p.ofLp.1⟫ - ⟪critQ hcr, p.ofLp.2⟫)
      map_add' := fun x y => by
        change (z / 2) * (⟪critP hcr, x.ofLp.1 + y.ofLp.1⟫ - ⟪critQ hcr, x.ofLp.2 + y.ofLp.2⟫) = _
        rw [inner_add_right, inner_add_right]; ring
      map_smul' := fun r x => by
        change (z / 2) * (⟪critP hcr, r • x.ofLp.1⟫ - ⟪critQ hcr, r • x.ofLp.2⟫) = _
        rw [inner_smul_right, inner_smul_right, RingHom.id_apply, smul_eq_mul]; ring }
    ((z / 2) * ‖critVecPlus hcr‖)
    (fun p => by
      have hz0 : 0 < z := hcr.z_pos
      have hcs : |⟪critP hcr, p.ofLp.1⟫ - ⟪critQ hcr, p.ofLp.2⟫| ≤ ‖critVecPlus hcr‖ * ‖p‖ := by
        have h1 : |⟪critP hcr, p.ofLp.1⟫| ≤ ‖critP hcr‖ * ‖p.ofLp.1‖ := abs_real_inner_le_norm _ _
        have h2 : |⟪critQ hcr, p.ofLp.2⟫| ≤ ‖critQ hcr‖ * ‖p.ofLp.2‖ := abs_real_inner_le_norm _ _
        have hsq : (‖critP hcr‖ * ‖p.ofLp.1‖ + ‖critQ hcr‖ * ‖p.ofLp.2‖) ^ 2 ≤
            (‖critVecPlus hcr‖ * ‖p‖) ^ 2 := by
          rw [mul_pow, withLp_prod_norm_sq (critVecPlus hcr), withLp_prod_norm_sq p]
          dsimp only [critVecPlus, WithLp.ofLp_toLp]
          nlinarith [sq_nonneg (‖critP hcr‖ * ‖p.ofLp.2‖ - ‖critQ hcr‖ * ‖p.ofLp.1‖)]
        have hle := (sq_le_sq₀ (by positivity) (by positivity)).1 hsq
        exact (abs_sub _ _).trans ((add_le_add h1 h2).trans hle)
      change |(z / 2) * (⟪critP hcr, p.ofLp.1⟫ - ⟪critQ hcr, p.ofLp.2⟫)| ≤ _
      rw [abs_mul, abs_of_pos (half_pos hz0), mul_assoc]
      exact mul_le_mul_of_nonneg_left hcs (half_pos hz0).le)

/-- Growing rank-1 projection `𝒫_+ p = growCoordCLM p • (qH, PH)`. -/
def projPlusCLM {S : Shear} {κ z : ℝ} {qk Pk : ℝ → ℝ} (hcr : S.IsCritical κ 0 z qk Pk) :
    PairH S.P →L[ℝ] PairH S.P :=
  (growCoordCLM hcr).smulRight (critVecPlus hcr)

/-- Decaying rank-1 projection `𝒫_- p = decCoordCLM p • (qH, -PH)`. -/
def projMinusCLM {S : Shear} {κ z : ℝ} {qk Pk : ℝ → ℝ} (hcr : S.IsCritical κ 0 z qk Pk) :
    PairH S.P →L[ℝ] PairH S.P :=
  (decCoordCLM hcr).smulRight (critVecMinus hcr)

/-- Complementary spectral projection `𝒫_c = I - 𝒫_+ - 𝒫_-`. -/
def projCompCLM {S : Shear} {κ z : ℝ} {qk Pk : ℝ → ℝ} (hcr : S.IsCritical κ 0 z qk Pk) :
    PairH S.P →L[ℝ] PairH S.P :=
  ContinuousLinearMap.id ℝ (PairH S.P) - projPlusCLM hcr - projMinusCLM hcr

lemma critVec_norm_sq_eq {S : Shear} {c C : ℝ} (hS : GoodShear S c C) {κ z : ℝ} {qk Pk : ℝ → ℝ}
    (hcr : S.IsCritical κ 0 z qk Pk) :
    ‖critVecPlus hcr‖ ^ 2 = S.ip qk qk + S.ip Pk Pk ∧
    ‖critVecMinus hcr‖ = ‖critVecPlus hcr‖ := by
  have h1 : ‖critQ hcr‖ ^ 2 = S.ip qk qk := by
    rw [← real_inner_self_eq_norm_sq, L2Eplus_inner_eq_ip hS]
    exact ip_congr_ae_Eplus'' hS (L2Eplus.coeFn_ofL2 hcr.q_L2) (L2Eplus.coeFn_ofL2 hcr.q_L2)
  have h2 : ‖critP hcr‖ ^ 2 = S.ip Pk Pk := by
    rw [← real_inner_self_eq_norm_sq, L2Eplus_inner_eq_ip hS]
    exact ip_congr_ae_Eplus'' hS (L2Eplus.coeFn_ofL2 hcr.P_L2) (L2Eplus.coeFn_ofL2 hcr.P_L2)
  constructor
  · rw [withLp_prod_norm_sq]; dsimp only [critVecPlus, WithLp.ofLp_toLp]; rw [h1, h2]
  · refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [withLp_prod_norm_sq, withLp_prod_norm_sq]
    dsimp only [critVecMinus, critVecPlus, WithLp.ofLp_toLp]; rw [norm_neg]

lemma projPlus_projMinus_projComp_opNorm_le {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    {κ z : ℝ} {qk Pk : ℝ → ℝ} (hcr : S.IsCritical κ 0 z qk Pk) :
    ‖projPlusCLM hcr‖ ≤ S.projNorm z qk Pk ∧
    ‖projMinusCLM hcr‖ ≤ S.projNorm z qk Pk ∧
    ‖projCompCLM hcr‖ ≤ 1 + 2 * S.projNorm z qk Pk := by
  have hpn_eq : (z / 2) * ‖critVecPlus hcr‖ ^ 2 = S.projNorm z qk Pk := by
    rw [(critVec_norm_sq_eq hS hcr).1]; rfl
  have hgc : ‖growCoordCLM hcr‖ ≤ (z / 2) * ‖critVecPlus hcr‖ :=
    LinearMap.mkContinuous_norm_le _ (by have := hcr.z_pos; positivity) _
  have hdc : ‖decCoordCLM hcr‖ ≤ (z / 2) * ‖critVecPlus hcr‖ :=
    LinearMap.mkContinuous_norm_le _ (by have := hcr.z_pos; positivity) _
  have hp : ‖projPlusCLM hcr‖ ≤ S.projNorm z qk Pk := by
    rw [projPlusCLM, ContinuousLinearMap.norm_smulRight_apply]
    calc ‖growCoordCLM hcr‖ * ‖critVecPlus hcr‖
        ≤ ((z / 2) * ‖critVecPlus hcr‖) * ‖critVecPlus hcr‖ :=
          mul_le_mul_of_nonneg_right hgc (norm_nonneg _)
      _ = (z / 2) * ‖critVecPlus hcr‖ ^ 2 := by ring
      _ = S.projNorm z qk Pk := hpn_eq
  have hm : ‖projMinusCLM hcr‖ ≤ S.projNorm z qk Pk := by
    rw [projMinusCLM, ContinuousLinearMap.norm_smulRight_apply, (critVec_norm_sq_eq hS hcr).2]
    calc ‖decCoordCLM hcr‖ * ‖critVecPlus hcr‖
        ≤ ((z / 2) * ‖critVecPlus hcr‖) * ‖critVecPlus hcr‖ :=
          mul_le_mul_of_nonneg_right hdc (norm_nonneg _)
      _ = (z / 2) * ‖critVecPlus hcr‖ ^ 2 := by ring
      _ = S.projNorm z qk Pk := hpn_eq
  have hc : ‖projCompCLM hcr‖ ≤ 1 + 2 * S.projNorm z qk Pk := by
    dsimp only [projCompCLM]
    calc ‖ContinuousLinearMap.id ℝ (PairH S.P) - projPlusCLM hcr - projMinusCLM hcr‖
        ≤ ‖ContinuousLinearMap.id ℝ (PairH S.P) - projPlusCLM hcr‖ + ‖projMinusCLM hcr‖ := norm_sub_le _ _
      _ ≤ (‖ContinuousLinearMap.id ℝ (PairH S.P)‖ + ‖projPlusCLM hcr‖) + ‖projMinusCLM hcr‖ :=
          add_le_add (norm_sub_le _ _) le_rfl
      _ ≤ (1 + S.projNorm z qk Pk) + S.projNorm z qk Pk :=
          add_le_add (add_le_add ContinuousLinearMap.norm_id_le hp) hm
      _ = 1 + 2 * S.projNorm z qk Pk := by ring
  exact ⟨hp, hm, hc⟩

lemma proj_identities {S : Shear} {c C : ℝ} (hS : GoodShear S c C) {κ z : ℝ} {qk Pk : ℝ → ℝ}
    (hκ : 0 < κ) (hcr : S.IsCritical κ 0 z qk Pk) :
    growCoordCLM hcr (critVecPlus hcr) = 1 ∧
    growCoordCLM hcr (critVecMinus hcr) = 0 ∧
    decCoordCLM hcr (critVecPlus hcr) = 0 ∧
    decCoordCLM hcr (critVecMinus hcr) = 1 ∧
    (∀ p : PairH S.P, ⟪critP hcr, (projCompCLM hcr p).ofLp.1⟫ = 0 ∧
      ⟪critQ hcr, (projCompCLM hcr p).ofLp.2⟫ = 0) ∧
    (∀ p : PairH S.P, growCoordCLM hcr (projCompCLM hcr p) = 0 ∧
      decCoordCLM hcr (projCompCLM hcr p) = 0) ∧
    (∀ p : PairH S.P, projPlusCLM hcr p + projMinusCLM hcr p + projCompCLM hcr p = p) := by
  have hip : ⟪critQ hcr, critP hcr⟫ = z⁻¹ := crit_inner_q_P hS hκ hcr
  have hip' : ⟪critP hcr, critQ hcr⟫ = z⁻¹ := by rw [real_inner_comm]; exact hip
  have hz : z ≠ 0 := hcr.z_pos.ne'
  have hgp : growCoordCLM hcr (critVecPlus hcr) = 1 := by
    change (z / 2) * (⟪critP hcr, critQ hcr⟫ + ⟪critQ hcr, critP hcr⟫) = 1
    rw [hip, hip']; field_simp [hz]; ring
  have hgm : growCoordCLM hcr (critVecMinus hcr) = 0 := by
    change (z / 2) * (⟪critP hcr, critQ hcr⟫ + ⟪critQ hcr, -critP hcr⟫) = 0
    rw [inner_neg_right, hip, hip']; ring
  have hdp : decCoordCLM hcr (critVecPlus hcr) = 0 := by
    change (z / 2) * (⟪critP hcr, critQ hcr⟫ - ⟪critQ hcr, critP hcr⟫) = 0
    rw [hip, hip']; ring
  have hdm : decCoordCLM hcr (critVecMinus hcr) = 1 := by
    change (z / 2) * (⟪critP hcr, critQ hcr⟫ - ⟪critQ hcr, -critP hcr⟫) = 1
    rw [inner_neg_right, hip, hip']; field_simp [hz]; ring
  have hcomp_orth : ∀ p : PairH S.P, ⟪critP hcr, (projCompCLM hcr p).ofLp.1⟫ = 0 ∧
      ⟪critQ hcr, (projCompCLM hcr p).ofLp.2⟫ = 0 := fun p => by
    have h1 : (projCompCLM hcr p).ofLp.1 =
        p.ofLp.1 - growCoordCLM hcr p • critQ hcr - decCoordCLM hcr p • critQ hcr := rfl
    have h2 : (projCompCLM hcr p).ofLp.2 =
        p.ofLp.2 - growCoordCLM hcr p • critP hcr - decCoordCLM hcr p • (-critP hcr) := rfl
    constructor
    · rw [h1, inner_sub_right, inner_sub_right, inner_smul_right, inner_smul_right, hip']
      change ⟪critP hcr, p.ofLp.1⟫ -
          (z / 2) * (⟪critP hcr, p.ofLp.1⟫ + ⟪critQ hcr, p.ofLp.2⟫) * z⁻¹ -
          (z / 2) * (⟪critP hcr, p.ofLp.1⟫ - ⟪critQ hcr, p.ofLp.2⟫) * z⁻¹ = 0
      field_simp [hz]; ring
    · rw [h2, inner_sub_right, inner_sub_right, inner_smul_right, inner_smul_right, inner_neg_right, hip]
      change ⟪critQ hcr, p.ofLp.2⟫ -
          (z / 2) * (⟪critP hcr, p.ofLp.1⟫ + ⟪critQ hcr, p.ofLp.2⟫) * z⁻¹ -
          (z / 2) * (⟪critP hcr, p.ofLp.1⟫ - ⟪critQ hcr, p.ofLp.2⟫) * -z⁻¹ = 0
      field_simp [hz]; ring
  have hcomp_coords : ∀ p : PairH S.P, growCoordCLM hcr (projCompCLM hcr p) = 0 ∧
      decCoordCLM hcr (projCompCLM hcr p) = 0 := fun p => by
    obtain ⟨h1, h2⟩ := hcomp_orth p
    constructor
    · change (z / 2) * (⟪critP hcr, (projCompCLM hcr p).ofLp.1⟫ + ⟪critQ hcr, (projCompCLM hcr p).ofLp.2⟫) = 0
      rw [h1, h2]; ring
    · change (z / 2) * (⟪critP hcr, (projCompCLM hcr p).ofLp.1⟫ - ⟪critQ hcr, (projCompCLM hcr p).ofLp.2⟫) = 0
      rw [h1, h2]; ring
  have hsum : ∀ p : PairH S.P, projPlusCLM hcr p + projMinusCLM hcr p + projCompCLM hcr p = p := fun p => by
    simp only [projCompCLM, sub_apply, ContinuousLinearMap.id_apply]; abel
  exact ⟨hgp, hgm, hdp, hdm, hcomp_orth, hcomp_coords, hsum⟩

/-- `pairOpW hS hκ` preserves the complementary subspace `ker(P_+) ∩ ker(P_-)`, so `exp (t • pairOpW)`
commutes with `projCompCLM` and stays in `ker(growCoordCLM)`. -/
lemma pairOpW_comm_projComp {S : Shear} {c C : ℝ} (hS : GoodShear S c C) {κ z : ℝ} {qk Pk : ℝ → ℝ}
    (hκ : 0 < κ) (hcr : S.IsCritical κ 0 z qk Pk) :
    (∀ p : PairH S.P, growCoordCLM hcr (pairOpW hS hκ p) = (κ * z) * growCoordCLM hcr p) ∧
    (∀ p : PairH S.P, decCoordCLM hcr (pairOpW hS hκ p) = -(κ * z) * decCoordCLM hcr p) ∧
    (∀ p : PairH S.P, pairOpW hS hκ (projCompCLM hcr p) = projCompCLM hcr (pairOpW hS hκ p)) ∧
    (∀ t : ℝ, ∀ p : PairH S.P, growCoordCLM hcr ((NormedSpace.exp (t • pairOpW hS hκ)) (projCompCLM hcr p)) = 0) := by
  obtain ⟨hD, hK⟩ := crit_opD_opK hS hκ hcr
  have hsymD := opDCLM_isSymmetric hS hκ le_rfl
  have hsymK := opKCLM_isSymmetric hS hκ le_rfl
  have h1 : ∀ p : PairH S.P, ⟪critP hcr, (pairOpW hS hκ p).ofLp.1⟫ = (κ * z) * ⟪critQ hcr, p.ofLp.2⟫ := fun p => by
    rw [pairOpW_apply]; dsimp only [WithLp.ofLp_toLp]
    have hs := (hsymK (critP hcr) p.ofLp.2).symm
    dsimp only [ContinuousLinearMap.coe_coe] at hs
    rw [inner_smul_right, hs, hK, inner_smul_left]
    simp [mul_assoc]
  have h2 : ∀ p : PairH S.P, ⟪critQ hcr, (pairOpW hS hκ p).ofLp.2⟫ = (κ * z) * ⟪critP hcr, p.ofLp.1⟫ := fun p => by
    rw [pairOpW_apply]; dsimp only [WithLp.ofLp_toLp]
    have hs := (hsymD (critQ hcr) p.ofLp.1).symm
    dsimp only [ContinuousLinearMap.coe_coe] at hs
    rw [inner_neg_right, inner_smul_right, hs, hD, inner_smul_left]
    simp [mul_assoc]
  have hgc : ∀ p : PairH S.P, growCoordCLM hcr (pairOpW hS hκ p) = (κ * z) * growCoordCLM hcr p := fun p => by
    change (z / 2) * (⟪critP hcr, (pairOpW hS hκ p).ofLp.1⟫ + ⟪critQ hcr, (pairOpW hS hκ p).ofLp.2⟫) =
      (κ * z) * ((z / 2) * (⟪critP hcr, p.ofLp.1⟫ + ⟪critQ hcr, p.ofLp.2⟫))
    rw [h1 p, h2 p]; ring
  have hdc : ∀ p : PairH S.P, decCoordCLM hcr (pairOpW hS hκ p) = -(κ * z) * decCoordCLM hcr p := fun p => by
    change (z / 2) * (⟪critP hcr, (pairOpW hS hκ p).ofLp.1⟫ - ⟪critQ hcr, (pairOpW hS hκ p).ofLp.2⟫) =
      -(κ * z) * ((z / 2) * (⟪critP hcr, p.ofLp.1⟫ - ⟪critQ hcr, p.ofLp.2⟫))
    rw [h1 p, h2 p]; ring
  obtain ⟨hevP, hevM⟩ := crit_pairOpW_eigen hS hκ hcr
  have hcomm : ∀ p : PairH S.P, pairOpW hS hκ (projCompCLM hcr p) = projCompCLM hcr (pairOpW hS hκ p) := fun p => by
    simp only [projCompCLM, sub_apply, ContinuousLinearMap.id_apply,
      projPlusCLM, projMinusCLM, ContinuousLinearMap.smulRight_apply]
    rw [map_sub, map_sub, map_smul, map_smul, hevP, hevM, hgc p, hdc p, smul_smul, smul_smul]
    congr 1; congr 1
    · rw [mul_comm]
    · rw [mul_comm]
  -- For `t ↦ growCoord (exp (t • A) (P_c p))`: satisfies `y' = (κ z) y` with `y 0 = 0`, hence `y = 0`!
  have hzero_exp : ∀ t : ℝ, ∀ p : PairH S.P,
      growCoordCLM hcr ((NormedSpace.exp (t • pairOpW hS hκ)) (projCompCLM hcr p)) = 0 := fun t p => by
    let φ : ℝ → ℝ := fun τ => exp (-(κ * z * τ)) *
      growCoordCLM hcr ((NormedSpace.exp (τ • pairOpW hS hκ)) (projCompCLM hcr p))
    have hφ_der : ∀ τ : ℝ, HasDerivAt φ 0 τ := fun τ => by
      have hd1 : HasDerivAt (fun r => exp (-(κ * z * r))) (-(κ * z) * exp (-(κ * z * τ))) τ := by
        have h := (((hasDerivAt_id τ).const_mul (κ * z)).neg).exp
        simpa [mul_comm, mul_one, neg_mul] using h
      have hd2 : HasDerivAt (fun r => growCoordCLM hcr ((NormedSpace.exp (r • pairOpW hS hκ)) (projCompCLM hcr p)))
          ((κ * z) * growCoordCLM hcr ((NormedSpace.exp (τ • pairOpW hS hκ)) (projCompCLM hcr p))) τ := by
        have hv := (ContinuousLinearMap.apply ℝ (PairH S.P) (projCompCLM hcr p)).hasFDerivAt.comp_hasDerivAt τ
          (hasDerivAt_exp_clm (pairOpW hS hκ) τ)
        have hcomp := (growCoordCLM hcr).hasFDerivAt.comp_hasDerivAt τ hv
        refine hcomp.congr_deriv ?_
        exact hgc _
      have hprod := hd1.mul hd2
      refine hprod.congr_deriv ?_; ring
    have hconst := is_const_of_deriv_eq_zero (fun τ => (hφ_der τ).differentiableAt) (fun τ => (hφ_der τ).deriv) t 0
    dsimp only [φ] at hconst
    rw [mul_zero, neg_zero, exp_zero, one_mul, zero_smul, NormedSpace.exp_zero] at hconst
    change exp (-(κ * z * t)) * growCoordCLM hcr ((NormedSpace.exp (t • pairOpW hS hκ)) (projCompCLM hcr p)) =
      growCoordCLM hcr (projCompCLM hcr p) at hconst
    rw [(proj_identities hS hκ hcr).2.2.2.2.2.1 p |>.1] at hconst
    exact (mul_eq_zero.1 hconst).resolve_left (exp_pos _).ne'
  exact ⟨hgc, hdc, hcomm, hzero_exp⟩

/-- On the complementary subspace `projCompCLM hcr p`, `‖exp (t • pairOpW hS hκ) (projCompCLM hcr p)‖ ≤ C_c * ‖projCompCLM hcr p‖`
with the `κ`-independent constant `C_c` from `frozen_complement`! -/
lemma pairOpW_exp_comp_bound {S : Shear} {c C : ℝ} (hS : GoodShear S c C) :
    ∃ C_c : ℝ, 0 < C_c ∧
      ∀ {κ z : ℝ} {qk Pk : ℝ → ℝ} (hκ : 0 < κ) (hcr : S.IsCritical κ 0 z qk Pk) (t : ℝ) (p : PairH S.P),
        ‖(NormedSpace.exp (t • pairOpW hS hκ)) (projCompCLM hcr p)‖ ≤ C_c * ‖projCompCLM hcr p‖ := by
  obtain ⟨C_c, hcomp⟩ := frozen_complement hS
  refine ⟨max C_c 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun {κ z qk Pk} hκ hcr t p => ?_⟩
  refine pairOpW_exp_norm_le_of_pairSol hS hκ (projCompCLM hcr p) fun e f his he0 hf0 => ?_
  have h1 : S.ip (e 0) Pk = 0 := by
    rw [he0, ip_congr_ae_Eplus'' hS EventuallyEq.rfl (L2Eplus.coeFn_ofL2 hcr.P_L2).symm,
      ← L2Eplus_inner_eq_ip hS, real_inner_comm]
    exact ((proj_identities hS hκ hcr).2.2.2.2.1 p).1
  have h2 : S.ip (f 0) qk = 0 := by
    rw [hf0, ip_congr_ae_Eplus'' hS EventuallyEq.rfl (L2Eplus.coeFn_ofL2 hcr.q_L2).symm,
      ← L2Eplus_inner_eq_ip hS, real_inner_comm]
    exact ((proj_identities hS hκ hcr).2.2.2.2.1 p).2
  exact ((hcomp _ _ _ _ hκ hcr).2 e f his h1 h2 t).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (sqrt_nonneg _))

/-! ### Part 3c: Abstract Duhamel integral helper for any CLM `A` on a Banach space `E` -/

/-- Exact Duhamel formula for any constant CLM `A : E →L[ℝ] E` and bounded measurable forcing
`g : ℝ → E` on `[a, b]` (`a ≤ b`): `v(s) = exp((s - t₀) • A) v₀ + ∫_{t₀}^s exp((s - τ) • A) (g τ) dτ`
is continuous on `[a, b]` and satisfies the mild integral equation
`v(s) = v₀ + ∫_{t₀}^s (A (v τ) + g τ) dτ` for all `s ∈ [a, b]`! -/
theorem duhamel_clm_mild_sol {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (A : E →L[ℝ] E) {a b t₀ M_g : ℝ} (hab : a ≤ b) (ht₀ : t₀ ∈ Icc a b) (hMg : 0 ≤ M_g)
    (g : ℝ → E) (hg_meas : AEStronglyMeasurable g (volume.restrict (Icc a b)))
    (hg_bd : ∀ᵐ τ ∂(volume.restrict (Icc a b)), ‖g τ‖ ≤ M_g) (v₀ : E) :
    let v : ℝ → E := fun s => (NormedSpace.exp ((s - t₀) • A)) v₀ +
      ∫ τ in t₀..s, (NormedSpace.exp ((s - τ) • A)) (g τ)
    ContinuousOn v (Icc a b) ∧
    (∀ s ∈ Icc a b, IntervalIntegrable (fun τ => A (v τ) + g τ) volume t₀ s ∧
      v s = v₀ + ∫ τ in t₀..s, (A (v τ) + g τ)) := by
  intro v
  -- `g` equals `g_bdd` a.e. on `Icc a b` where `‖g_bdd τ‖ ≤ M_g` everywhere
  let gB : ℝ → E := fun τ => if ‖g τ‖ ≤ M_g then g τ else 0
  have hgB_ae : g =ᵐ[volume.restrict (Icc a b)] gB := by
    filter_upwards [hg_bd] with τ hτ
    dsimp only [gB]; rw [ite_eq_left_iff.2 fun h => (h hτ).elim]
  have hgB_meas : AEStronglyMeasurable gB (volume.restrict (Icc a b)) := hg_meas.congr hgB_ae
  have hgB_bd : ∀ τ ∈ Icc a b, ‖gB τ‖ ≤ M_g := fun τ _ => by
    dsimp only [gB]; split_ifs with h
    · exact h
    · simp [hMg]
  -- By `linear_banach_ode_exists_unique`, there is a unique continuous mild solution `y : C(Icc a b, E)` for `gB`!
  obtain ⟨y, hy_eq, _⟩ := linear_banach_ode_exists_unique hab ht₀ (norm_nonneg A) hMg
    (fun _ => A) gB aestronglyMeasurable_const hgB_meas (fun _ _ => le_rfl) hgB_bd v₀
  -- Show `y ⟨s, hs⟩ = v s` for every `s ∈ Icc a b` by differentiating `τ ↦ exp((s - τ) • A) (y τ)` via Fubini / FTC!
  -- Actually even simpler: define `z(s) := exp((-s) • A) (y s)`, show `z(s) - z(t₀) = ∫_{t₀}^s exp((-τ) • A) (gB τ) dτ`
  -- by `integral_eq_sub`? Wait: `y` is only mild (not `C¹`), so use Fubini on `∫_{t₀}^s A(y τ) dτ` directly!
  -- Better: directly verify `v` solves `v s = v₀ + ∫_{t₀}^s (A (v τ) + gB τ) dτ` via Fubini on the triangle!
  -- Even simpler: compute `∫_{t₀}^s (exp((-τ) • A) (gB τ)) dτ` = `z(s)`, set `w(s) = exp(s • A) (exp((-t₀) • A) v₀ + z(s))`!
  -- CHECK: `w(s) = exp((s - t₀) • A) v₀ + ∫_{t₀}^s exp((s - τ) • A) (gB τ) dτ = v(s)`!
  -- AND `w'(s)`? `z(s)` is an integral of `L^∞` function `τ ↦ exp((-τ) • A) (gB τ)`, so `w(s) = exp(s • A) (w₀ + z(s))`
  -- satisfies `w(s) - w(t₀) = ∫_{t₀}^s (A (w τ) + gB τ) dτ` by integration by parts for Bochner integrals!
  have hIcc_int_exp_gB : ∀ s ∈ Icc a b,
      IntervalIntegrable (fun τ => (NormedSpace.exp ((-τ) • A)) (gB τ)) volume t₀ s := fun s hs => by
    have hcont : Continuous (fun τ : ℝ => NormedSpace.exp ((-τ) • A)) :=
      (continuous_exp_smul_clm A).comp continuous_neg
    obtain ⟨M_e, hMe⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc a b) hcont.continuousOn
    have hmeas : AEStronglyMeasurable (fun τ => (NormedSpace.exp ((-τ) • A)) (gB τ)) (volume.restrict (Icc a b)) :=
      clm_cont_apply_aestronglyMeasurable hcont hgB_meas
    have hint_Icc : IntegrableOn (fun τ => (NormedSpace.exp ((-τ) • A)) (gB τ)) (Icc a b) volume := by
      refine (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne) (C := max M_e 0 * M_g)).mono' hmeas ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
      calc ‖(NormedSpace.exp ((-τ) • A)) (gB τ)‖
          ≤ ‖NormedSpace.exp ((-τ) • A)‖ * ‖gB τ‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ max M_e 0 * M_g := mul_le_mul ((hMe τ hτ).trans (le_max_left _ _)) (hgB_bd τ hτ) (norm_nonneg _) (le_max_right _ _)
    exact (hint_Icc.mono_set (uIcc_subset_Icc ht₀ hs)).intervalIntegrable
  -- Helper: `exp((s - τ) • A) = exp(s • A).comp (exp((-τ) • A))` (proved via ODE uniqueness, avoiding `NormedAlgebra ℚ`)!
  have hexp_sub : ∀ s τ : ℝ, NormedSpace.exp ((s - τ) • A) =
      (NormedSpace.exp (s • A)).comp (NormedSpace.exp ((-τ) • A)) := fun s τ => by
    ext x
    let p : ℝ := min 0 s
    let q : ℝ := max 0 s
    have hpq : p ≤ q := le_trans (min_le_left _ _) (le_max_left _ _)
    have h0 : (0 : ℝ) ∈ Icc p q := ⟨min_le_left _ _, le_max_left _ _⟩
    have hs : s ∈ Icc p q := ⟨min_le_right _ _, le_max_right _ _⟩
    obtain ⟨_, _, huniq⟩ := linear_banach_ode_exists_unique hpq h0 (norm_nonneg A) le_rfl
      (fun _ => A) (fun _ => (0 : E)) aestronglyMeasurable_const aestronglyMeasurable_const
      (fun _ _ => le_rfl) (fun _ _ => by simp) ((NormedSpace.exp ((-τ) • A)) x)
    let y₁ : C(Icc p q, E) := ⟨fun r => (NormedSpace.exp (((r : ℝ) - τ) • A)) x,
      ((ContinuousLinearMap.apply ℝ E x).continuous.comp
        ((continuous_exp_smul_clm A).comp (continuous_id.sub continuous_const))).comp continuous_subtypeVal⟩
    let y₂ : C(Icc p q, E) := ⟨fun r => (NormedSpace.exp ((r : ℝ) • A)) ((NormedSpace.exp ((-τ) • A)) x),
      ((ContinuousLinearMap.apply ℝ E ((NormedSpace.exp ((-τ) • A)) x)).continuous.comp
        (continuous_exp_smul_clm A)).comp continuous_subtypeVal⟩
    have hy₁ : ∀ r : Icc p q, y₁ r = (NormedSpace.exp ((-τ) • A)) x +
        ∫ u in (0 : ℝ)..(r : ℝ), (A (y₁ (Set.projIcc p q hpq u)) + 0) := fun r => by
      have hder : ∀ u ∈ uIcc (0 : ℝ) (r : ℝ),
          HasDerivAt (fun t => (NormedSpace.exp ((t - τ) • A)) x) (A ((NormedSpace.exp ((u - τ) • A)) x)) u := fun u _ => by
        have h1 := (hasDerivAt_exp_clm A (u - τ)).scomp u ((hasDerivAt_id u).sub_const τ)
        rw [one_smul] at h1
        exact (ContinuousLinearMap.apply ℝ E x).hasFDerivAt.comp_hasDerivAt u h1
      have hint : IntervalIntegrable (fun u => A ((NormedSpace.exp ((u - τ) • A)) x)) volume 0 (r : ℝ) :=
        (A.continuous.comp ((ContinuousLinearMap.apply ℝ E x).continuous.comp
          ((continuous_exp_smul_clm A).comp (continuous_id.sub continuous_const)))).intervalIntegrable _ _
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hder hint
      have hcongr : ∫ u in (0 : ℝ)..(r : ℝ), (A (y₁ (Set.projIcc p q hpq u)) + 0) =
          ∫ u in (0 : ℝ)..(r : ℝ), A ((NormedSpace.exp ((u - τ) • A)) x) := by
        refine intervalIntegral.integral_congr fun u hu => ?_
        have hum : u ∈ Icc p q := uIcc_subset_Icc h0 r.2 hu
        dsimp only [y₁, ContinuousMap.coe_mk]; rw [add_zero, Set.projIcc_of_mem hpq hum]; rfl
      rw [hcongr, hftc, zero_sub]
      change (NormedSpace.exp (((r : ℝ) - τ) • A)) x =
        (NormedSpace.exp ((-τ) • A)) x + ((NormedSpace.exp (((r : ℝ) - τ) • A)) x - (NormedSpace.exp ((-τ) • A)) x)
      abel
    have hy₂ : ∀ r : Icc p q, y₂ r = (NormedSpace.exp ((-τ) • A)) x +
        ∫ u in (0 : ℝ)..(r : ℝ), (A (y₂ (Set.projIcc p q hpq u)) + 0) := fun r => by
      have hder : ∀ u ∈ uIcc (0 : ℝ) (r : ℝ),
          HasDerivAt (fun t => (NormedSpace.exp (t • A)) ((NormedSpace.exp ((-τ) • A)) x))
            (A ((NormedSpace.exp (u • A)) ((NormedSpace.exp ((-τ) • A)) x))) u := fun u _ =>
        (ContinuousLinearMap.apply ℝ E ((NormedSpace.exp ((-τ) • A)) x)).hasFDerivAt.comp_hasDerivAt u (hasDerivAt_exp_clm A u)
      have hint : IntervalIntegrable (fun u => A ((NormedSpace.exp (u • A)) ((NormedSpace.exp ((-τ) • A)) x))) volume 0 (r : ℝ) :=
        (A.continuous.comp ((ContinuousLinearMap.apply ℝ E ((NormedSpace.exp ((-τ) • A)) x)).continuous.comp
          (continuous_exp_smul_clm A))).intervalIntegrable _ _
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hder hint
      have hcongr : ∫ u in (0 : ℝ)..(r : ℝ), (A (y₂ (Set.projIcc p q hpq u)) + 0) =
          ∫ u in (0 : ℝ)..(r : ℝ), A ((NormedSpace.exp (u • A)) ((NormedSpace.exp ((-τ) • A)) x)) := by
        refine intervalIntegral.integral_congr fun u hu => ?_
        have hum : u ∈ Icc p q := uIcc_subset_Icc h0 r.2 hu
        dsimp only [y₂, ContinuousMap.coe_mk]; rw [add_zero, Set.projIcc_of_mem hpq hum]; rfl
      rw [hcongr, hftc, zero_smul, NormedSpace.exp_zero]
      change (NormedSpace.exp ((r : ℝ) • A)) ((NormedSpace.exp ((-τ) • A)) x) =
        (NormedSpace.exp ((-τ) • A)) x +
          ((NormedSpace.exp ((r : ℝ) • A)) ((NormedSpace.exp ((-τ) • A)) x) - (NormedSpace.exp ((-τ) • A)) x)
      abel
    exact congrArg (fun f : C(Icc p q, E) => f ⟨s, hs⟩) ((huniq y₁ hy₁).trans (huniq y₂ hy₂).symm)
  -- Hence `v s = exp(s • A) (exp((-t₀) • A) v₀ + ∫_{t₀}^s exp((-τ) • A) (gB τ) dτ)` for `s ∈ Icc a b`!
  let z : ℝ → E := fun s => (NormedSpace.exp ((-t₀) • A)) v₀ +
    ∫ τ in t₀..s, (NormedSpace.exp ((-τ) • A)) (gB τ)
  have hv_eq_z : ∀ s ∈ Icc a b, v s = (NormedSpace.exp (s • A)) (z s) := fun s hs => by
    dsimp only [v, z]
    rw [map_add, hexp_sub s t₀, ContinuousLinearMap.comp_apply]
    congr 1
    rw [← ContinuousLinearMap.intervalIntegral_comp_comm (NormedSpace.exp (s • A)) (hIcc_int_exp_gB s hs)]
    have hcongr : ∀ᵐ τ ∂volume, τ ∈ uIoc t₀ s →
        (NormedSpace.exp ((s - τ) • A)) (g τ) = (NormedSpace.exp (s • A)) ((NormedSpace.exp ((-τ) • A)) (gB τ)) := by
      have hsub : uIoc t₀ s ⊆ Icc a b := uIoc_subset_uIcc.trans (uIcc_subset_Icc ht₀ hs)
      have hae := (ae_restrict_iff' measurableSet_uIoc).1 (ae_mono (Measure.restrict_mono hsub le_rfl) hgB_ae)
      filter_upwards [hae] with τ hτ hm
      rw [hτ hm, hexp_sub s τ, ContinuousLinearMap.comp_apply]
    exact intervalIntegral.integral_congr_ae hcongr
  -- Continuity of `z` on `Icc a b` (indefinite Bochner integral of integrable function!)
  have hz_cont : ContinuousOn z (Icc a b) := by
    have hcont_int : ContinuousOn (fun s => ∫ τ in t₀..s, (NormedSpace.exp ((-τ) • A)) (gB τ)) (Icc a b) := by
      have hprim := intervalIntegral.continuousOn_primitive_interval'
        (f := fun τ => (NormedSpace.exp ((-τ) • A)) (gB τ)) (a := t₀) (b₁ := a) (b₂ := b)
        ((hIcc_int_exp_gB a ⟨le_rfl, hab⟩).symm.trans (hIcc_int_exp_gB b ⟨hab, le_rfl⟩))
        (by rwa [uIcc_of_le hab])
      rwa [uIcc_of_le hab] at hprim
    exact continuousOn_const.add hcont_int
  have hv_cont : ContinuousOn v (Icc a b) := by
    have hce : Continuous (fun s : ℝ => NormedSpace.exp (s • A)) := continuous_exp_smul_clm A
    have hcz : ContinuousOn (fun s => (NormedSpace.exp (s • A)) (z s)) (Icc a b) :=
      (isBoundedBilinearMap_apply.continuous).comp_continuousOn (hce.continuousOn.prodMk hz_cont)
    exact hcz.congr hv_eq_z
  have hmild : ∀ s ∈ Icc a b, IntervalIntegrable (fun τ => A (v τ) + g τ) volume t₀ s ∧
      v s = v₀ + ∫ τ in t₀..s, (A (v τ) + g τ) := fun s hs => by
    have hAv_int : IntervalIntegrable (fun τ => A (v τ)) volume t₀ s := by
      have hc : ContinuousOn (fun τ => A (v τ)) (uIcc t₀ s) :=
        (A.continuous.comp_continuousOn hv_cont).mono (uIcc_subset_Icc ht₀ hs)
      exact hc.intervalIntegrable
    have hgB_int : IntervalIntegrable gB volume t₀ s := by
      have hint_Icc : IntegrableOn gB (Icc a b) volume :=
        (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne) (C := M_g)).mono' hgB_meas
          (ae_restrict_of_forall_mem measurableSet_Icc hgB_bd)
      exact (hint_Icc.mono_set (uIcc_subset_Icc ht₀ hs)).intervalIntegrable
    have hg_int : IntervalIntegrable g volume t₀ s := by
      refine hgB_int.congr_ae ?_
      have hsub : uIoc t₀ s ⊆ Icc a b := uIoc_subset_uIcc.trans (uIcc_subset_Icc ht₀ hs)
      exact Filter.EventuallyEq.symm (ae_mono (Measure.restrict_mono hsub le_rfl) hgB_ae)
    refine ⟨hAv_int.add hg_int, ?_⟩
    -- Replace `g` by `gB` in the integral
    have hcongr_g : ∫ τ in t₀..s, (A (v τ) + g τ) = (∫ τ in t₀..s, A (v τ)) + ∫ τ in t₀..s, gB τ := by
      rw [intervalIntegral.integral_add hAv_int hg_int]
      congr 1
      have hsub : uIoc t₀ s ⊆ Icc a b := uIoc_subset_uIcc.trans (uIcc_subset_Icc ht₀ hs)
      exact intervalIntegral.integral_congr_ae
        ((ae_restrict_iff' measurableSet_uIoc).1 (ae_mono (Measure.restrict_mono hsub le_rfl) hgB_ae))
    rw [hcongr_g]
    -- Split `v u = exp((u - t₀) • A) v₀ + ∫_{t₀}^u exp((u - τ) • A) (gB τ) dτ`
    have hhom_int : ∫ u in t₀..s, A ((NormedSpace.exp ((u - t₀) • A)) v₀) =
        (NormedSpace.exp ((s - t₀) • A)) v₀ - v₀ := by
      have hder : ∀ u ∈ uIcc t₀ s, HasDerivAt (fun r => (NormedSpace.exp ((r - t₀) • A)) v₀)
          (A ((NormedSpace.exp ((u - t₀) • A)) v₀)) u := fun u _ => by
        have h1 : HasDerivAt (fun r : ℝ => r - t₀) 1 u := (hasDerivAt_id u).sub_const t₀
        have h2 := (hasDerivAt_exp_clm A (u - t₀)).scomp u h1
        rw [one_smul] at h2
        exact (ContinuousLinearMap.apply ℝ E v₀).hasFDerivAt.comp_hasDerivAt u h2
      have hc : IntervalIntegrable (fun u => A ((NormedSpace.exp ((u - t₀) • A)) v₀)) volume t₀ s :=
        (A.continuous.comp ((ContinuousLinearMap.apply ℝ E v₀).continuous.comp
          ((continuous_exp_smul_clm A).comp (continuous_id.sub continuous_const)))).intervalIntegrable _ _
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder hc, sub_self, zero_smul, NormedSpace.exp_zero]; rfl
    -- Inhomogeneous part via Fubini on `Ioc t₀ s × Ioc t₀ s` (for `t₀ ≤ s`) or `Ioc s t₀ × Ioc s t₀` (for `s ≤ t₀`)!
    have hinhom_int : ∫ u in t₀..s, A (∫ τ in t₀..u, (NormedSpace.exp ((u - τ) • A)) (gB τ)) =
        (∫ τ in t₀..s, (NormedSpace.exp ((s - τ) • A)) (gB τ)) - ∫ τ in t₀..s, gB τ := by
      have hinner_eq : ∀ u ∈ uIcc t₀ s,
          A (∫ τ in t₀..u, (NormedSpace.exp ((u - τ) • A)) (gB τ)) =
            ∫ τ in t₀..u, A ((NormedSpace.exp ((u - τ) • A)) (gB τ)) := fun u hu => by
        have huI : u ∈ Icc a b := uIcc_subset_Icc ht₀ hs hu
        have hint_u : IntervalIntegrable (fun τ => (NormedSpace.exp ((u - τ) • A)) (gB τ)) volume t₀ u := by
          have h1 : IntervalIntegrable (fun τ => (NormedSpace.exp (u • A)) ((NormedSpace.exp ((-τ) • A)) (gB τ))) volume t₀ u :=
            ⟨(NormedSpace.exp (u • A)).integrable_comp (hIcc_int_exp_gB u huI).1,
             (NormedSpace.exp (u • A)).integrable_comp (hIcc_int_exp_gB u huI).2⟩
          refine h1.congr fun τ _ => ?_
          rw [hexp_sub u τ, ContinuousLinearMap.comp_apply]
        exact (ContinuousLinearMap.intervalIntegral_comp_comm A hint_u).symm
      rw [intervalIntegral.integral_congr hinner_eq]
      -- Case split `t₀ ≤ s` vs `s ≤ t₀` so both integrals are `setIntegral` over `Ioc`!
      have hcont_K : Continuous (fun p : ℝ × ℝ => A.comp (NormedSpace.exp ((p.1 - p.2) • A))) :=
        (ContinuousLinearMap.compL ℝ E E E A).continuous.comp
          ((continuous_exp_smul_clm A).comp (continuous_fst.sub continuous_snd))
      have hF_ftc : ∀ (p q τ : ℝ), ∫ u in p..q, A ((NormedSpace.exp ((u - τ) • A)) (gB τ)) =
          (NormedSpace.exp ((q - τ) • A)) (gB τ) - (NormedSpace.exp ((p - τ) • A)) (gB τ) := fun p q τ => by
        have hder : ∀ u ∈ uIcc p q, HasDerivAt (fun r => (NormedSpace.exp ((r - τ) • A)) (gB τ))
            (A ((NormedSpace.exp ((u - τ) • A)) (gB τ))) u := fun u _ => by
          have h1 := (hasDerivAt_exp_clm A (u - τ)).scomp u ((hasDerivAt_id u).sub_const τ)
          rw [one_smul] at h1
          exact (ContinuousLinearMap.apply ℝ E (gB τ)).hasFDerivAt.comp_hasDerivAt u h1
        have hc : IntervalIntegrable (fun u => A ((NormedSpace.exp ((u - τ) • A)) (gB τ))) volume p q :=
          (A.continuous.comp ((ContinuousLinearMap.apply ℝ E (gB τ)).continuous.comp
            ((continuous_exp_smul_clm A).comp (continuous_id.sub continuous_const)))).intervalIntegrable _ _
        exact intervalIntegral.integral_eq_sub_of_hasDerivAt hder hc
      rcases le_total t₀ s with hle | hle
      · -- Forward `t₀ ≤ s`: domain `{(u, τ) ∈ Ioc t₀ s × Ioc t₀ s | τ ≤ u}`
        let S_tri : Set (ℝ × ℝ) := {p | p.2 ≤ p.1}
        have hS_meas : MeasurableSet S_tri := measurableSet_le continuous_snd.measurable continuous_fst.measurable
        let F : ℝ → ℝ → E := fun u τ => S_tri.indicator (fun p => A ((NormedSpace.exp ((p.1 - p.2) • A)) (gB p.2))) (u, τ)
        have hIoc_sub : Ioc t₀ s ⊆ Icc a b := Ioc_subset_Icc_self.trans (Icc_subset_Icc ht₀.1 hs.2)
        obtain ⟨MK, hMK⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
          (s := Icc a b ×ˢ Icc a b) hcont_K.continuousOn
        have hF_int : Integrable (Function.uncurry F) ((volume.restrict (Ioc t₀ s)).prod (volume.restrict (Ioc t₀ s))) := by
          have hfin : IsFiniteMeasure ((volume.restrict (Ioc t₀ s)).prod (volume.restrict (Ioc t₀ s))) := by
            have : IsFiniteMeasure (volume.restrict (Ioc t₀ s)) := ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
            infer_instance
          have hgB_m2 : AEStronglyMeasurable (fun p : ℝ × ℝ => gB p.2)
              ((volume.restrict (Ioc t₀ s)).prod (volume.restrict (Ioc t₀ s))) :=
            (hgB_meas.mono_measure (Measure.restrict_mono hIoc_sub le_rfl)).comp_quasiMeasurePreserving
              Measure.quasiMeasurePreserving_snd
          have hF_m : AEStronglyMeasurable (Function.uncurry F) ((volume.restrict (Ioc t₀ s)).prod (volume.restrict (Ioc t₀ s))) := by
            have : SecondCountableTopologyEither (ℝ × ℝ) (E →L[ℝ] E) := ⟨Or.inl inferInstance⟩
            exact ((isBoundedBilinearMap_apply (𝕜 := ℝ) (E := E) (F := E)).continuous.comp_aestronglyMeasurable
              (hcont_K.aestronglyMeasurable.prodMk hgB_m2)).indicator hS_meas
          refine (integrable_const (max MK 0 * M_g)).mono' hF_m ?_
          filter_upwards [(Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)).and
            (Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc))] with p ⟨hp1, hp2⟩
          change ‖S_tri.indicator (fun q => A ((NormedSpace.exp ((q.1 - q.2) • A)) (gB q.2))) p‖ ≤ _
          by_cases hmem : p ∈ S_tri
          · rw [Set.indicator_of_mem hmem]
            calc ‖A ((NormedSpace.exp ((p.1 - p.2) • A)) (gB p.2))‖
                = ‖(A.comp (NormedSpace.exp ((p.1 - p.2) • A))) (gB p.2)‖ := rfl
              _ ≤ ‖A.comp (NormedSpace.exp ((p.1 - p.2) • A))‖ * ‖gB p.2‖ := ContinuousLinearMap.le_opNorm _ _
              _ ≤ max MK 0 * M_g := mul_le_mul ((hMK p ⟨hIoc_sub hp1, hIoc_sub hp2⟩).trans (le_max_left _ _))
                  (hgB_bd p.2 (hIoc_sub hp2)) (norm_nonneg _) (le_max_right _ _)
          · rw [Set.indicator_of_notMem hmem, norm_zero]; positivity
        have hswap := integral_integral_swap hF_int
        have hlhs : (∫ u in t₀..s, ∫ τ in t₀..u, A ((NormedSpace.exp ((u - τ) • A)) (gB τ))) =
            ∫ u in Ioc t₀ s, ∫ τ in Ioc t₀ s, F u τ := by
          rw [intervalIntegral.integral_of_le hle]
          refine setIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
          rw [intervalIntegral.integral_of_le hu.1.le, ← integral_indicator measurableSet_Ioc,
            ← integral_indicator measurableSet_Ioc]
          have hEq : Ioc t₀ u = Ioc t₀ s ∩ {τ | τ ≤ u} := by
            ext τ; simp only [mem_Ioc, mem_inter_iff, mem_ofPred_eq]
            exact ⟨fun ⟨h1, h2⟩ => ⟨⟨h1, h2.trans hu.2⟩, h2⟩, fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩⟩
          congr 1; funext τ; dsimp only [F, S_tri]
          by_cases h1 : τ ∈ Ioc t₀ s <;> by_cases h2 : τ ≤ u <;> simp [hEq, h1, h2]
        have hrhs : (∫ τ in Ioc t₀ s, ∫ u in Ioc t₀ s, F u τ) =
            (∫ τ in t₀..s, (NormedSpace.exp ((s - τ) • A)) (gB τ)) - ∫ τ in t₀..s, gB τ := by
          have hint_s : IntervalIntegrable (fun τ => (NormedSpace.exp ((s - τ) • A)) (gB τ)) volume t₀ s := by
            have h1 : IntervalIntegrable (fun τ => (NormedSpace.exp (s • A)) ((NormedSpace.exp ((-τ) • A)) (gB τ))) volume t₀ s :=
              ⟨(NormedSpace.exp (s • A)).integrable_comp (hIcc_int_exp_gB s hs).1,
               (NormedSpace.exp (s • A)).integrable_comp (hIcc_int_exp_gB s hs).2⟩
            refine h1.congr fun τ _ => ?_
            rw [hexp_sub s τ, ContinuousLinearMap.comp_apply]
          rw [← intervalIntegral.integral_sub hint_s hgB_int, intervalIntegral.integral_of_le hle]
          refine setIntegral_congr_fun measurableSet_Ioc fun τ hτ => ?_
          have h1 : (∫ u in Ioc t₀ s, F u τ) = ∫ u in τ..s, A ((NormedSpace.exp ((u - τ) • A)) (gB τ)) := by
            rw [intervalIntegral.integral_of_le hτ.2, ← integral_indicator measurableSet_Ioc,
              ← integral_indicator measurableSet_Ioc]
            have hEq : Ioc τ s = Ioc t₀ s ∩ {u | τ < u} := by
              ext u; simp only [mem_Ioc, mem_inter_iff, mem_ofPred_eq]
              exact ⟨fun ⟨h1, h2⟩ => ⟨⟨hτ.1.trans h1, h2⟩, h1⟩, fun ⟨⟨_, h2⟩, h1⟩ => ⟨h1, h2⟩⟩
            have hae_eq : (Ioc t₀ s).indicator (fun u => F u τ) =ᵐ[volume]
                (Ioc τ s).indicator (fun u => A ((NormedSpace.exp ((u - τ) • A)) (gB τ))) := by
              have hne : ∀ᵐ u : ℝ ∂volume, u ≠ τ := ae_iff.2 (by simp)
              filter_upwards [hne] with u hu
              dsimp only [F, S_tri]
              by_cases hmem : u ∈ Ioc t₀ s
              · by_cases hlt : τ < u
                · simp [hEq, hmem, hlt, hlt.le]
                · have hge : ¬ τ ≤ u := fun h => hlt (lt_of_le_of_ne h hu.symm)
                  simp [hEq, hmem, hlt, hge]
              · simp [hEq, hmem]
            exact integral_congr_ae hae_eq
          rw [h1, hF_ftc τ s τ, sub_self, zero_smul, NormedSpace.exp_zero]; rfl
        rw [hlhs, hswap, hrhs]
      · -- Backward `s ≤ t₀`: domain `{(u, τ) ∈ Ioc s t₀ × Ioc s t₀ | u ≤ τ}`
        let S_tri : Set (ℝ × ℝ) := {p | p.1 ≤ p.2}
        have hS_meas : MeasurableSet S_tri := measurableSet_le continuous_fst.measurable continuous_snd.measurable
        let F : ℝ → ℝ → E := fun u τ => S_tri.indicator (fun p => A ((NormedSpace.exp ((p.1 - p.2) • A)) (gB p.2))) (u, τ)
        have hIoc_sub : Ioc s t₀ ⊆ Icc a b := Ioc_subset_Icc_self.trans (Icc_subset_Icc hs.1 ht₀.2)
        obtain ⟨MK, hMK⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
          (s := Icc a b ×ˢ Icc a b) hcont_K.continuousOn
        have hF_int : Integrable (Function.uncurry F) ((volume.restrict (Ioc s t₀)).prod (volume.restrict (Ioc s t₀))) := by
          have hfin : IsFiniteMeasure ((volume.restrict (Ioc s t₀)).prod (volume.restrict (Ioc s t₀))) := by
            have : IsFiniteMeasure (volume.restrict (Ioc s t₀)) := ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
            infer_instance
          have hgB_m2 : AEStronglyMeasurable (fun p : ℝ × ℝ => gB p.2)
              ((volume.restrict (Ioc s t₀)).prod (volume.restrict (Ioc s t₀))) :=
            (hgB_meas.mono_measure (Measure.restrict_mono hIoc_sub le_rfl)).comp_quasiMeasurePreserving
              Measure.quasiMeasurePreserving_snd
          have hF_m : AEStronglyMeasurable (Function.uncurry F) ((volume.restrict (Ioc s t₀)).prod (volume.restrict (Ioc s t₀))) := by
            have : SecondCountableTopologyEither (ℝ × ℝ) (E →L[ℝ] E) := ⟨Or.inl inferInstance⟩
            exact ((isBoundedBilinearMap_apply (𝕜 := ℝ) (E := E) (F := E)).continuous.comp_aestronglyMeasurable
              (hcont_K.aestronglyMeasurable.prodMk hgB_m2)).indicator hS_meas
          refine (integrable_const (max MK 0 * M_g)).mono' hF_m ?_
          filter_upwards [(Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)).and
            (Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc))] with p ⟨hp1, hp2⟩
          change ‖S_tri.indicator (fun q => A ((NormedSpace.exp ((q.1 - q.2) • A)) (gB q.2))) p‖ ≤ _
          by_cases hmem : p ∈ S_tri
          · rw [Set.indicator_of_mem hmem]
            calc ‖A ((NormedSpace.exp ((p.1 - p.2) • A)) (gB p.2))‖
                = ‖(A.comp (NormedSpace.exp ((p.1 - p.2) • A))) (gB p.2)‖ := rfl
              _ ≤ ‖A.comp (NormedSpace.exp ((p.1 - p.2) • A))‖ * ‖gB p.2‖ := ContinuousLinearMap.le_opNorm _ _
              _ ≤ max MK 0 * M_g := mul_le_mul ((hMK p ⟨hIoc_sub hp1, hIoc_sub hp2⟩).trans (le_max_left _ _))
                  (hgB_bd p.2 (hIoc_sub hp2)) (norm_nonneg _) (le_max_right _ _)
          · rw [Set.indicator_of_notMem hmem, norm_zero]; positivity
        have hswap := integral_integral_swap hF_int
        have hlhs : (∫ u in t₀..s, ∫ τ in t₀..u, A ((NormedSpace.exp ((u - τ) • A)) (gB τ))) =
            ∫ u in Ioc s t₀, ∫ τ in Ioc s t₀, F u τ := by
          rw [intervalIntegral.integral_symm s t₀, intervalIntegral.integral_of_le hle, ← integral_neg]
          refine setIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
          rw [intervalIntegral.integral_symm u t₀, neg_neg, intervalIntegral.integral_of_le hu.2,
            ← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
          have hEq : Ioc u t₀ = Ioc s t₀ ∩ {τ | u < τ} := by
            ext τ; simp only [mem_Ioc, mem_inter_iff, mem_ofPred_eq]
            exact ⟨fun ⟨h1, h2⟩ => ⟨⟨hu.1.trans h1, h2⟩, h1⟩, fun ⟨⟨_, h2⟩, h1⟩ => ⟨h1, h2⟩⟩
          have hae_eq : (Ioc u t₀).indicator (fun τ => A ((NormedSpace.exp ((u - τ) • A)) (gB τ))) =ᵐ[volume]
              (Ioc s t₀).indicator (fun τ => F u τ) := by
            have hne : ∀ᵐ τ : ℝ ∂volume, τ ≠ u := ae_iff.2 (by simp)
            filter_upwards [hne] with τ hτ
            dsimp only [F, S_tri]
            by_cases hmem : τ ∈ Ioc s t₀
            · by_cases hlt : u < τ
              · simp [hEq, hmem, hlt, hlt.le]
              · have hge : ¬ u ≤ τ := fun h => hlt (lt_of_le_of_ne h hτ.symm)
                simp [hEq, hmem, hlt, hge]
            · simp [hEq, hmem]
          exact integral_congr_ae hae_eq
        have hrhs : (∫ τ in Ioc s t₀, ∫ u in Ioc s t₀, F u τ) =
            (∫ τ in t₀..s, (NormedSpace.exp ((s - τ) • A)) (gB τ)) - ∫ τ in t₀..s, gB τ := by
          have hint_s : IntervalIntegrable (fun τ => (NormedSpace.exp ((s - τ) • A)) (gB τ)) volume t₀ s := by
            have h1 : IntervalIntegrable (fun τ => (NormedSpace.exp (s • A)) ((NormedSpace.exp ((-τ) • A)) (gB τ))) volume t₀ s :=
              ⟨(NormedSpace.exp (s • A)).integrable_comp (hIcc_int_exp_gB s hs).1,
               (NormedSpace.exp (s • A)).integrable_comp (hIcc_int_exp_gB s hs).2⟩
            refine h1.congr fun τ _ => ?_
            rw [hexp_sub s τ, ContinuousLinearMap.comp_apply]
          rw [← intervalIntegral.integral_sub hint_s hgB_int, intervalIntegral.integral_symm s t₀,
            intervalIntegral.integral_of_le hle, ← integral_neg]
          refine setIntegral_congr_fun measurableSet_Ioc fun τ hτ => ?_
          have h1 : (∫ u in Ioc s t₀, F u τ) = ∫ u in s..τ, A ((NormedSpace.exp ((u - τ) • A)) (gB τ)) := by
            rw [intervalIntegral.integral_of_le hτ.1.le, ← integral_indicator measurableSet_Ioc,
              ← integral_indicator measurableSet_Ioc]
            have hEq : Ioc s τ = Ioc s t₀ ∩ {u | u ≤ τ} := by
              ext u; simp only [mem_Ioc, mem_inter_iff, mem_ofPred_eq]
              exact ⟨fun ⟨h1, h2⟩ => ⟨⟨h1, h2.trans hτ.2⟩, h2⟩, fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩⟩
            congr 1; funext u; dsimp only [F, S_tri]
            by_cases h1 : u ∈ Ioc s t₀ <;> by_cases h2 : u ≤ τ <;> simp [hEq, h1, h2]
          rw [h1, hF_ftc s τ τ, sub_self, zero_smul, NormedSpace.exp_zero]
          change gB τ - (NormedSpace.exp ((s - τ) • A)) (gB τ) = -((NormedSpace.exp ((s - τ) • A)) (gB τ) - gB τ)
          abel
        rw [hlhs, hswap, hrhs]
    -- Combine homogeneous and inhomogeneous integrals!
    have hv_split : ∀ u ∈ uIcc t₀ s,
        A (v u) = A ((NormedSpace.exp ((u - t₀) • A)) v₀) +
          A (∫ τ in t₀..u, (NormedSpace.exp ((u - τ) • A)) (gB τ)) := fun u hu => by
      have huI : u ∈ Icc a b := uIcc_subset_Icc ht₀ hs hu
      dsimp only [v]
      rw [map_add]
      congr 2
      have hsub : uIoc t₀ u ⊆ Icc a b := uIoc_subset_uIcc.trans (uIcc_subset_Icc ht₀ huI)
      exact intervalIntegral.integral_congr_ae
        ((ae_restrict_iff' measurableSet_uIoc).1 (ae_mono (Measure.restrict_mono hsub le_rfl) hgB_ae)
          |>.mono fun τ hτ hm => by rw [hτ hm])
    have hc_hom : IntervalIntegrable (fun u => A ((NormedSpace.exp ((u - t₀) • A)) v₀)) volume t₀ s :=
      (A.continuous.comp ((ContinuousLinearMap.apply ℝ E v₀).continuous.comp
        ((continuous_exp_smul_clm A).comp (continuous_id.sub continuous_const)))).intervalIntegrable _ _
    have hc_inhom : IntervalIntegrable (fun u => A (∫ τ in t₀..u, (NormedSpace.exp ((u - τ) • A)) (gB τ))) volume t₀ s := by
      refine (hAv_int.sub hc_hom).congr fun u hu => ?_
      rw [hv_split u (uIoc_subset_uIcc hu)]; abel
    rw [intervalIntegral.integral_congr hv_split, intervalIntegral.integral_add hc_hom hc_inhom,
      hhom_int, hinhom_int]
    have hcongr_v : ∫ τ in t₀..s, (NormedSpace.exp ((s - τ) • A)) (g τ) =
        ∫ τ in t₀..s, (NormedSpace.exp ((s - τ) • A)) (gB τ) := by
      have hsub : uIoc t₀ s ⊆ Icc a b := uIoc_subset_uIcc.trans (uIcc_subset_Icc ht₀ hs)
      exact intervalIntegral.integral_congr_ae
        ((ae_restrict_iff' measurableSet_uIoc).1 (ae_mono (Measure.restrict_mono hsub le_rfl) hgB_ae)
          |>.mono fun τ hτ hm => by rw [hτ hm])
    dsimp only [v]; rw [hcongr_v]; abel
  exact ⟨hv_cont, hmild⟩

/-! ### Part 4: Per-mode & finite-band frozen solvers on weighted `L^∞(𝒥, ModeVec)` -/

/-- Convenience helper: `∀ᵐ s ∂μ, ‖f s‖ ≤ ‖f‖` for any `f : Lp E ∞ μ`. -/
lemma Lp_top_ae_norm_le {α E : Type*} [MeasurableSpace α] {μ : Measure α} [NormedAddCommGroup E]
    (f : Lp E ∞ μ) : ∀ᵐ x ∂μ, ‖(f : α → E) x‖ ≤ ‖f‖ := by
  have hfin : eLpNormEssSup (f : α → E) μ ≠ ⊤ := by
    have hlt := (Lp.memLp f).eLpNorm_lt_top
    rw [eLpNorm_exponent_top (Lp.aestronglyMeasurable f)] at hlt
    exact hlt.ne
  filter_upwards [ae_le_eLpNormEssSup (f := (f : α → E)) (μ := μ)] with x hx
  have h1 : ‖(f : α → E) x‖ = (‖(f : α → E) x‖ₑ).toReal := by simp
  have h2 : ‖f‖ = (eLpNormEssSup (f : α → E) μ).toReal := by
    rw [Lp.norm_def, eLpNorm_exponent_top (Lp.aestronglyMeasurable f)]
  rw [h1, h2]
  exact ENNReal.toReal_mono hfin hx

/-- Convenience helper: for `f : Lp E ∞ μ` and `C ≥ 0`, if `∀ᵐ x ∂μ, ‖f x‖ ≤ C` then `‖f‖ ≤ C`. -/
lemma Lp_top_norm_le_of_ae {α E : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    [NormedAddCommGroup E] {f : Lp E ∞ μ} {C : ℝ} (hC : 0 ≤ C) (hf : ∀ᵐ x ∂μ, ‖(f : α → E) x‖ ≤ C) :
    ‖f‖ ≤ C := by
  have h := Lp.norm_le_of_ae_bound hC hf
  simpa using h

/-- Exact single-mode frozen kernel operator `modeKernel` on `PairH S.P`:
given `κ > 0`, `h > 0`, `t_dir : Bool` (`true` = forward `τ ≤ s`, `false` = backward `s ≤ τ`),
- If `h < S.sigma κ 0` (growing mode with critical triple `hcr`):
  - forward kernel: `(exp(-σ(s-τ)) • P_- + exp((s-τ) A_f) ∘ P_c)` (with `s_e ≤ τ ≤ s`),
  - backward kernel: `-exp(σ(s-τ)) • P_+` (with `s ≤ τ ≤ 0`).
- If `S.sigma κ 0 ≤ h` (subcritical mode):
  - forward kernel: `exp((s-τ) A_f)`,
  - backward kernel: `0`. -/
def pairKernelFwd {S : Shear} {c C : ℝ} (hS : GoodShear S c C) {κ : ℝ} (hκ : 0 < κ) (h : ℝ)
    (dt : ℝ) : PairH S.P →L[ℝ] PairH S.P :=
  if hgt : h < S.sigma κ 0 ∧ ∃ z qk Pk, S.IsCritical κ 0 z qk Pk then
    let z := hgt.2.choose
    let hcr := hgt.2.choose_spec.choose_spec.choose_spec
    exp (-(κ * z) * dt) • projMinusCLM hcr + (NormedSpace.exp (dt • pairOpW hS hκ)).comp (projCompCLM hcr)
  else
    NormedSpace.exp (dt • pairOpW hS hκ)

def pairKernelBwd {S : Shear} {c C : ℝ} (_hS : GoodShear S c C) {κ : ℝ} (_hκ : 0 < κ) (h : ℝ)
    (dt : ℝ) : PairH S.P →L[ℝ] PairH S.P :=
  if hgt : h < S.sigma κ 0 ∧ ∃ z qk Pk, S.IsCritical κ 0 z qk Pk then
    let z := hgt.2.choose
    let hcr := hgt.2.choose_spec.choose_spec.choose_spec
    (-(exp ((κ * z) * dt))) • projPlusCLM hcr
  else
    0

/-- Continuity of `dt ↦ pairKernelFwd` and `dt ↦ pairKernelBwd` in operator norm. -/
lemma continuous_pairKernel {S : Shear} {c C : ℝ} (hS : GoodShear S c C) {κ : ℝ} (hκ : 0 < κ) (h : ℝ) :
    Continuous (pairKernelFwd hS hκ h) ∧ Continuous (pairKernelBwd hS hκ h) := by
  constructor
  · unfold pairKernelFwd
    split_ifs with hgt
    · refine ((continuous_exp.comp (continuous_const.mul continuous_id)).smul continuous_const).add ?_
      have h1 : Continuous (fun dt : ℝ => NormedSpace.exp (dt • pairOpW hS hκ)) :=
        continuous_exp_smul_clm (pairOpW hS hκ)
      exact ((ContinuousLinearMap.compL ℝ (PairH S.P) (PairH S.P) (PairH S.P)).flip
        (projCompCLM hgt.2.choose_spec.choose_spec.choose_spec)).continuous.comp h1
    · exact continuous_exp_smul_clm (pairOpW hS hκ)
  · unfold pairKernelBwd
    split_ifs with hgt
    · exact ((continuous_exp.comp (continuous_const.mul continuous_id)).neg).smul continuous_const
    · exact continuous_const

/-- Weighted operator norm bound on `pairKernelFwd` and `pairKernelBwd` for a single mode `κ > 0`:
if the mode satisfies the growing or non-growing hypothesis with cost `M_cost` (so `(projNorm + 1) ≤ M_cost`
or `M ≤ M_cost`), then:
- for `0 ≤ dt ≤ S_len`: `exp (-h * dt) * ‖pairKernelFwd dt‖ ≤ (2 * C_c + 2) * M_cost`,
- for `-S_len ≤ dt ≤ 0`: `exp (-h * dt) * ‖pairKernelBwd dt‖ ≤ M_cost`! -/
lemma pairKernel_weighted_norm_le {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    {C_c : ℝ} (hCc_pos : 0 < C_c)
    (hCc : ∀ {κ z : ℝ} {qk Pk : ℝ → ℝ} (hκ : 0 < κ) (hcr : S.IsCritical κ 0 z qk Pk) (t : ℝ) (p : PairH S.P),
      ‖(NormedSpace.exp (t • pairOpW hS hκ)) (projCompCLM hcr p)‖ ≤ C_c * ‖projCompCLM hcr p‖)
    {κ h S_len M_cost : ℝ} (hκ : 0 < κ) (hh : 0 < h) (_hS_pos : 0 < S_len) (hM_nn : 0 ≤ M_cost)
    (hgrow : h < S.sigma κ 0 →
      ∃ z qk Pk, S.IsCritical κ 0 z qk Pk ∧ S.projNorm z qk Pk + 1 ≤ M_cost)
    (hnongrow : S.sigma κ 0 ≤ h →
      ∃ M : ℝ, 0 ≤ M ∧ M ≤ M_cost ∧
        ∀ e f, S.IsPairSol κ 0 e f → ∀ t, |t| ≤ S_len →
          S.pairNorm (e t) (f t) ≤ M * exp (|t| * S.sigma κ 0) * S.pairNorm (e 0) (f 0)) :
    (∀ dt : ℝ, 0 ≤ dt → dt ≤ S_len →
      exp (-h * dt) * ‖pairKernelFwd hS hκ h dt‖ ≤ (2 * C_c + 2) * M_cost) ∧
    (∀ dt : ℝ, -S_len ≤ dt → dt ≤ 0 →
      exp (-h * dt) * ‖pairKernelBwd hS hκ h dt‖ ≤ M_cost) := by
  by_cases hgt : h < S.sigma κ 0
  · obtain ⟨z₀, qk₀, Pk₀, hcr₀, hpn₀⟩ := hgrow hgt
    have hex : ∃ z qk Pk, S.IsCritical κ 0 z qk Pk := ⟨z₀, qk₀, Pk₀, hcr₀⟩
    have hcond : h < S.sigma κ 0 ∧ ∃ z qk Pk, S.IsCritical κ 0 z qk Pk := ⟨hgt, hex⟩
    set z := hex.choose
    set qk := hex.choose_spec.choose
    set Pk := hex.choose_spec.choose_spec.choose
    have hcr : S.IsCritical κ 0 z qk Pk := hex.choose_spec.choose_spec.choose_spec
    -- By `critical_unique`, `z = z₀`, `qk = qk₀` a.e., `Pk = Pk₀` a.e., so `projNorm z qk Pk = projNorm z₀ qk₀ Pk₀`!
    have huniq := critical_unique hS κ 0 hκ le_rfl hcr hcr₀
    have hpn_eq : S.projNorm z qk Pk = S.projNorm z₀ qk₀ Pk₀ := by
      unfold Shear.projNorm
      rw [huniq.1, ip_congr_ae_Eplus'' hS huniq.2.1 huniq.2.1, ip_congr_ae_Eplus'' hS huniq.2.2 huniq.2.2]
    have hpn : S.projNorm z qk Pk + 1 ≤ M_cost := hpn_eq ▸ hpn₀
    have hσ_eq : κ * z = S.sigma κ 0 := by
      unfold Shear.sigma Shear.zOf
      rw [dite_eq_left_of_eq_true (eq_true hex)]
    obtain ⟨hp_n, hm_n, hc_n⟩ := projPlus_projMinus_projComp_opNorm_le hS hcr
    have hpn_nn : 0 ≤ S.projNorm z qk Pk := (norm_nonneg _).trans hp_n
    have hcomp_n : ∀ dt : ℝ, ‖(NormedSpace.exp (dt • pairOpW hS hκ)).comp (projCompCLM hcr)‖ ≤
        C_c * (1 + 2 * S.projNorm z qk Pk) := fun dt => by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun p => ?_
      calc ‖(NormedSpace.exp (dt • pairOpW hS hκ)) (projCompCLM hcr p)‖
          ≤ C_c * ‖projCompCLM hcr p‖ := hCc hκ hcr dt p
        _ ≤ C_c * (‖projCompCLM hcr‖ * ‖p‖) := mul_le_mul_of_nonneg_left ((projCompCLM hcr).le_opNorm p) hCc_pos.le
        _ ≤ C_c * ((1 + 2 * S.projNorm z qk Pk) * ‖p‖) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc_n (norm_nonneg p)) hCc_pos.le
        _ = C_c * (1 + 2 * S.projNorm z qk Pk) * ‖p‖ := by ring
    constructor
    · intro dt hdt0 _
      unfold pairKernelFwd; rw [dite_eq_left hcond]
      have hexp1 : exp (-h * dt) ≤ 1 := by rw [← exp_zero]; exact exp_le_exp.2 (by nlinarith)
      have hexp2 : exp (-(κ * z) * dt) ≤ 1 := by
        rw [← exp_zero]; exact exp_le_exp.2 (by rw [hσ_eq]; nlinarith)
      have hnorm : ‖exp (-(κ * z) * dt) • projMinusCLM hcr +
          (NormedSpace.exp (dt • pairOpW hS hκ)).comp (projCompCLM hcr)‖ ≤
          (2 * C_c + 2) * M_cost := by
        calc _ ≤ ‖exp (-(κ * z) * dt) • projMinusCLM hcr‖ +
              ‖(NormedSpace.exp (dt • pairOpW hS hκ)).comp (projCompCLM hcr)‖ := norm_add_le _ _
          _ ≤ 1 * S.projNorm z qk Pk + C_c * (1 + 2 * S.projNorm z qk Pk) := by
              rw [norm_smul, Real.norm_eq_abs, abs_of_pos (exp_pos _)]
              exact add_le_add (mul_le_mul hexp2 hm_n (norm_nonneg _) zero_le_one) (hcomp_n dt)
          _ ≤ (2 * C_c + 2) * (S.projNorm z qk Pk + 1) := by nlinarith
          _ ≤ (2 * C_c + 2) * M_cost := mul_le_mul_of_nonneg_left hpn (by positivity)
      calc exp (-h * dt) * ‖_‖ ≤ 1 * ((2 * C_c + 2) * M_cost) :=
            mul_le_mul hexp1 hnorm (norm_nonneg _) zero_le_one
        _ = (2 * C_c + 2) * M_cost := one_mul _
    · intro dt _ hdt0
      unfold pairKernelBwd; rw [dite_eq_left hcond]
      rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (exp_pos _), ← mul_assoc, ← exp_add]
      have hexp_le : exp (-h * dt + κ * z * dt) ≤ 1 := by
        rw [← exp_zero]; exact exp_le_exp.2 (by rw [hσ_eq]; nlinarith)
      calc exp (-h * dt + κ * z * dt) * ‖projPlusCLM hcr‖
          ≤ 1 * S.projNorm z qk Pk := mul_le_mul hexp_le hp_n (norm_nonneg _) zero_le_one
        _ ≤ M_cost := by linarith
  · -- Non-growing case `S.sigma κ 0 ≤ h`
    have hle : S.sigma κ 0 ≤ h := not_lt.1 hgt
    obtain ⟨M, hM0, hM_le, hevol⟩ := hnongrow hle
    have hnot : ¬ (h < S.sigma κ 0 ∧ ∃ z qk Pk, S.IsCritical κ 0 z qk Pk) := fun h1 => hgt h1.1
    constructor
    · intro dt hdt0 hdtS
      unfold pairKernelFwd; rw [dite_eq_right hnot]
      have hop : ‖NormedSpace.exp (dt • pairOpW hS hκ)‖ ≤ M * exp (dt * S.sigma κ 0) := by
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v₀ => ?_
        refine pairOpW_exp_norm_le_of_pairSol hS hκ v₀ fun e f his _ _ => ?_
        have h1 := hevol e f his dt (by rwa [abs_of_nonneg hdt0])
        rwa [abs_of_nonneg hdt0] at h1
      have hexp_le : exp (-h * dt) * exp (dt * S.sigma κ 0) ≤ 1 := by
        rw [← exp_add, ← exp_zero]; exact exp_le_exp.2 (by nlinarith)
      calc exp (-h * dt) * ‖NormedSpace.exp (dt • pairOpW hS hκ)‖
          ≤ exp (-h * dt) * (M * exp (dt * S.sigma κ 0)) :=
            mul_le_mul_of_nonneg_left hop (exp_pos _).le
        _ = M * (exp (-h * dt) * exp (dt * S.sigma κ 0)) := by ring
        _ ≤ M * 1 := mul_le_mul_of_nonneg_left hexp_le hM0
        _ ≤ (2 * C_c + 2) * M_cost := by nlinarith
    · intro dt _ _
      unfold pairKernelBwd; rw [dite_eq_right hnot, norm_zero, mul_zero]; exact hM_nn

/-- **Single-mode two-point BVP solver on `PairH S.P`:**
given `κ > 0`, `h > 0`, `s_e = -S_len < 0`, `v₀ : PairH S.P` (with `growCoord v₀ = 0` when `h < σ`),
and weighted `L^∞` forcing `gw : Lp (PairH S.P) ∞ (volume.restrict (Icc s_e 0))` (representing `g(τ) = Ω(τ) • gw(τ)`),
returns the continuous weighted solution `vw(s) = Ω(s)⁻¹ • v(s)` and the growing initial adjustment
`a : PairH S.P` (`0` if `σ ≤ h`, `c_+ • (qH, PH)` if `h < σ`)! -/
def pairSolveWeighted {S : Shear} {c C : ℝ} (hS : GoodShear S c C) {κ : ℝ} (hκ : 0 < κ)
    (h se : ℝ) (v₀ : PairH S.P) (gw : ℝ → PairH S.P) (s : ℝ) : PairH S.P :=
  exp (-h * (s - se)) • pairKernelFwd hS hκ h (s - se) v₀ +
    (∫ τ in se..s, (exp (-h * (s - τ)) • pairKernelFwd hS hκ h (s - τ)) (gw τ)) +
    (∫ τ in s..0, (exp (-h * (s - τ)) • pairKernelBwd hS hκ h (s - τ)) (gw τ))

/-- Growing initial adjustment `a ∈ PairH S.P` at `s = s_e` produced by `pairSolveWeighted`. -/
def pairSolveAdj {S : Shear} {c C : ℝ} (hS : GoodShear S c C) {κ : ℝ} (hκ : 0 < κ)
    (h se : ℝ) (gw : ℝ → PairH S.P) : PairH S.P :=
  ∫ τ in se..0, (exp (-h * (se - τ)) • pairKernelBwd hS hκ h (se - τ)) (gw τ)

/-- Unweighted solution `v(s) = exp(h*(s - se)) • pairSolveWeighted ... s` satisfies the exact mild ODE
`v(s) = (v₀ + a) + ∫_{se}^s (pairOpW v(τ) + exp(h*(τ - se)) • gw(τ)) dτ`, has `v(se) = v₀ + a`,
and satisfies `growCoord (v 0) = 0` whenever `h < σ` and `growCoord v₀ = 0`! -/
theorem pairSolveWeighted_props {S : Shear} {c C : ℝ} (hS : GoodShear S c C) {κ : ℝ} (hκ : 0 < κ)
    {h se M_g : ℝ} (hse : se ≤ 0) (hMg : 0 ≤ M_g)
    (v₀ : PairH S.P) (gw : ℝ → PairH S.P)
    (hgw_meas : AEStronglyMeasurable gw (volume.restrict (Icc se 0)))
    (hgw_bd : ∀ᵐ τ ∂(volume.restrict (Icc se 0)), ‖gw τ‖ ≤ M_g)
    (hv₀_orth : ∀ {z qk Pk} (hcr : S.IsCritical κ 0 z qk Pk), h < S.sigma κ 0 → growCoordCLM hcr v₀ = 0) :
    let v : ℝ → PairH S.P := fun s => exp (h * (s - se)) • pairSolveWeighted hS hκ h se v₀ gw s
    let g : ℝ → PairH S.P := fun τ => exp (h * (τ - se)) • gw τ
    let a : PairH S.P := pairSolveAdj hS hκ h se gw
    ContinuousOn (pairSolveWeighted hS hκ h se v₀ gw) (Icc se 0) ∧
    (∀ s ∈ Icc se 0, IntervalIntegrable (fun τ => pairOpW hS hκ (v τ) + g τ) volume se s ∧
      v s = (v₀ + a) + ∫ τ in se..s, (pairOpW hS hκ (v τ) + g τ)) ∧
    v se = v₀ + a ∧
    (∀ {z qk Pk} (hcr : S.IsCritical κ 0 z qk Pk), h < S.sigma κ 0 →
      growCoordCLM hcr (v 0) = 0 ∧ projPlusCLM hcr a = a) := by
  intro v g a
  have hse_mem : se ∈ Icc se 0 := ⟨le_rfl, hse⟩
  have h0_mem : (0 : ℝ) ∈ Icc se 0 := ⟨hse, le_rfl⟩
  -- Boundedness and measurability of `g(τ) = exp(h*(τ - se)) • gw τ` on `Icc se 0`
  have hexp_cont : Continuous (fun τ : ℝ => exp (h * (τ - se))) :=
    continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const))
  obtain ⟨M_Ω, hMΩ⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc se 0) hexp_cont.continuousOn
  have hg_meas : AEStronglyMeasurable g (volume.restrict (Icc se 0)) :=
    hexp_cont.aestronglyMeasurable.smul hgw_meas
  have hg_bd : ∀ᵐ τ ∂(volume.restrict (Icc se 0)), ‖g τ‖ ≤ max M_Ω 0 * M_g := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hgw_bd] with τ hτ hbd
    dsimp only [g]
    rw [norm_smul]
    exact mul_le_mul ((hMΩ τ hτ).trans (le_max_left _ _)) hbd (norm_nonneg _) (le_max_right _ _)
  -- Helper identity: `exp(h*(s-se)) * exp(-h*(s-τ)) = exp(h*(τ-se))`
  have hΩ_id : ∀ s τ : ℝ, exp (h * (s - se)) * exp (-h * (s - τ)) = exp (h * (τ - se)) := fun s τ => by
    rw [← exp_add]; congr 1; ring
  have hΩ_id0 : ∀ s : ℝ, exp (h * (s - se)) * exp (-h * (s - se)) = 1 := fun s => by
    rw [← exp_add]; simp
  by_cases hcond : h < S.sigma κ 0 ∧ ∃ z qk Pk, S.IsCritical κ 0 z qk Pk
  · -- Growing case: split `v = v_plus + v_minus + v_comp` and apply `duhamel_clm_mild_sol`!
    set z := hcond.2.choose
    set qk := hcond.2.choose_spec.choose
    set Pk := hcond.2.choose_spec.choose_spec.choose
    have hcr : S.IsCritical κ 0 z qk Pk := hcond.2.choose_spec.choose_spec.choose_spec
    obtain ⟨hevP, hevM⟩ := crit_pairOpW_eigen hS hκ hcr
    have hexpP : ∀ dt : ℝ, (NormedSpace.exp (dt • pairOpW hS hκ)).comp (projPlusCLM hcr) =
        exp ((κ * z) * dt) • projPlusCLM hcr := fun dt => by
      ext p; simp only [ContinuousLinearMap.comp_apply, smul_apply,
        projPlusCLM, ContinuousLinearMap.smulRight_apply, map_smul, exp_clm_eigen _ hevP, smul_smul]
      rw [mul_comm]
    have hexpM : ∀ dt : ℝ, (NormedSpace.exp (dt • pairOpW hS hκ)).comp (projMinusCLM hcr) =
        exp (-(κ * z) * dt) • projMinusCLM hcr := fun dt => by
      ext p; simp only [ContinuousLinearMap.comp_apply, smul_apply,
        projMinusCLM, ContinuousLinearMap.smulRight_apply, map_smul, exp_clm_eigen _ hevM, smul_smul]
      rw [mul_comm]
    -- Apply `duhamel_clm_mild_sol` to:
    -- 1. `v₁(s)` backward from `t₀ = 0` with `v₀ = 0` and forcing `projPlusCLM hcr (g τ)`
    -- 2. `v₂(s)` forward from `t₀ = se` with `v₀ = projMinusCLM hcr v₀ + projCompCLM hcr v₀` and forcing `(P_- + P_c)(g τ)`
    let P1 := projPlusCLM hcr
    let P2 := projMinusCLM hcr + projCompCLM hcr
    have hP12_sum : ∀ x : PairH S.P, P1 x + P2 x = x := fun x => by
      simp only [P1, P2, add_apply]
      have := (proj_identities hS hκ hcr).2.2.2.2.2.2 x
      rw [← add_assoc]; exact this
    have hP2_v₀ : P2 v₀ = v₀ := by
      have h1 : P1 v₀ = 0 := by
        dsimp only [P1, projPlusCLM, ContinuousLinearMap.smulRight_apply]
        rw [hv₀_orth hcr hcond.1, zero_smul]
      have := hP12_sum v₀; rw [h1, zero_add] at this; exact this
    have h1_du := duhamel_clm_mild_sol (pairOpW hS hκ) hse h0_mem (by positivity : 0 ≤ ‖P1‖ * (max M_Ω 0 * M_g))
      (fun τ => P1 (g τ)) (P1.continuous.comp_aestronglyMeasurable hg_meas)
      (hg_bd.mono fun τ hτ => (P1.le_opNorm _).trans (mul_le_mul_of_nonneg_left hτ (norm_nonneg _))) 0
    have h2_du := duhamel_clm_mild_sol (pairOpW hS hκ) hse hse_mem (by positivity : 0 ≤ ‖P2‖ * (max M_Ω 0 * M_g))
      (fun τ => P2 (g τ)) (P2.continuous.comp_aestronglyMeasurable hg_meas)
      (hg_bd.mono fun τ hτ => (P2.le_opNorm _).trans (mul_le_mul_of_nonneg_left hτ (norm_nonneg _))) (P2 v₀)
    let v₁ : ℝ → PairH S.P := fun s => (NormedSpace.exp ((s - 0) • pairOpW hS hκ)) 0 +
      ∫ τ in (0 : ℝ)..s, (NormedSpace.exp ((s - τ) • pairOpW hS hκ)) (P1 (g τ))
    let v₂ : ℝ → PairH S.P := fun s => (NormedSpace.exp ((s - se) • pairOpW hS hκ)) (P2 v₀) +
      ∫ τ in se..s, (NormedSpace.exp ((s - τ) • pairOpW hS hκ)) (P2 (g τ))
    -- Identify `v s = v₁ s + v₂ s` and `a = v₁ se`!
    have hfwd_eq : ∀ dt x, pairKernelFwd hS hκ h dt x = (NormedSpace.exp (dt • pairOpW hS hκ)) (P2 x) := fun dt x => by
      unfold pairKernelFwd; rw [dite_eq_left hcond]
      simp only [P2, add_apply, ContinuousLinearMap.comp_apply, smul_apply]
      rw [map_add]
      have hm := congrArg (fun T : PairH S.P →L[ℝ] PairH S.P => T x) (hexpM dt)
      simp only [ContinuousLinearMap.comp_apply, smul_apply] at hm
      rw [← hm]
    have hbwd_eq : ∀ dt x, pairKernelBwd hS hκ h dt x = -((NormedSpace.exp (dt • pairOpW hS hκ)) (P1 x)) := fun dt x => by
      unfold pairKernelBwd; rw [dite_eq_left hcond]
      simp only [P1, smul_apply]
      have hp := congrArg (fun T : PairH S.P →L[ℝ] PairH S.P => T x) (hexpP dt)
      simp only [ContinuousLinearMap.comp_apply, smul_apply] at hp
      rw [hp, neg_smul]
    have hv_eq_12 : ∀ s : ℝ, v s = v₁ s + v₂ s := fun s => by
      dsimp only [v, pairSolveWeighted, v₁, v₂]
      rw [map_zero, zero_add, smul_add, smul_add, smul_smul, hΩ_id0 s, one_smul, hfwd_eq (s - se) v₀,
        ← intervalIntegral.integral_smul, ← intervalIntegral.integral_smul]
      have hI1 : (∫ τ in se..s, exp (h * (s - se)) • (exp (-h * (s - τ)) • pairKernelFwd hS hκ h (s - τ)) (gw τ)) =
          ∫ τ in se..s, (NormedSpace.exp ((s - τ) • pairOpW hS hκ)) (P2 (g τ)) := by
        refine intervalIntegral.integral_congr fun τ _ => ?_
        simp only [smul_apply]
        rw [smul_smul, hΩ_id s τ, hfwd_eq (s - τ) (gw τ), ← map_smul, ← map_smul]
      have hI2 : (∫ τ in s..0, exp (h * (s - se)) • (exp (-h * (s - τ)) • pairKernelBwd hS hκ h (s - τ)) (gw τ)) =
          ∫ τ in (0 : ℝ)..s, (NormedSpace.exp ((s - τ) • pairOpW hS hκ)) (P1 (g τ)) := by
        rw [intervalIntegral.integral_symm s 0, ← intervalIntegral.integral_neg]
        refine intervalIntegral.integral_congr fun τ _ => ?_
        simp only [smul_apply]
        rw [smul_smul, hΩ_id s τ, hbwd_eq (s - τ) (gw τ),
          smul_neg, ← map_smul, ← map_smul]
      rw [hI1, hI2]; abel
    have ha_eq : a = v₁ se := by
      dsimp only [a, pairSolveAdj, v₁]
      rw [map_zero, zero_add, intervalIntegral.integral_symm se 0, ← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun τ _ => ?_
      simp only [smul_apply]
      rw [hbwd_eq (se - τ) (gw τ), smul_neg, ← map_smul, ← map_smul]
      have : -h * (se - τ) = h * (τ - se) := by ring
      rw [this]
    have hv_cont : ContinuousOn v (Icc se 0) :=
      (h1_du.1.add h2_du.1).congr fun s _ => hv_eq_12 s
    have hvw_cont : ContinuousOn (pairSolveWeighted hS hκ h se v₀ gw) (Icc se 0) := by
      have hinv : Continuous (fun s : ℝ => exp (-h * (s - se))) :=
        continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const))
      refine (hinv.continuousOn.smul hv_cont).congr fun s _ => ?_
      change pairSolveWeighted hS hκ h se v₀ gw s = exp (-h * (s - se)) • (exp (h * (s - se)) • pairSolveWeighted hS hκ h se v₀ gw s)
      rw [smul_smul, ← exp_add, show -h * (s - se) + h * (s - se) = 0 by ring, exp_zero, one_smul]
    have hmild : ∀ s ∈ Icc se 0, IntervalIntegrable (fun τ => pairOpW hS hκ (v τ) + g τ) volume se s ∧
        v s = (v₀ + a) + ∫ τ in se..s, (pairOpW hS hκ (v τ) + g τ) := fun s hs => by
      have h1s : IntervalIntegrable (fun τ => pairOpW hS hκ (v₁ τ) + P1 (g τ)) volume 0 s ∧
          v₁ s = 0 + ∫ τ in (0 : ℝ)..s, (pairOpW hS hκ (v₁ τ) + P1 (g τ)) := h1_du.2 s hs
      have h1e : IntervalIntegrable (fun τ => pairOpW hS hκ (v₁ τ) + P1 (g τ)) volume 0 se ∧
          v₁ se = 0 + ∫ τ in (0 : ℝ)..se, (pairOpW hS hκ (v₁ τ) + P1 (g τ)) := h1_du.2 se hse_mem
      have h2s : IntervalIntegrable (fun τ => pairOpW hS hκ (v₂ τ) + P2 (g τ)) volume se s ∧
          v₂ s = P2 v₀ + ∫ τ in se..s, (pairOpW hS hκ (v₂ τ) + P2 (g τ)) := h2_du.2 s hs
      have h1_se_s : IntervalIntegrable (fun τ => pairOpW hS hκ (v₁ τ) + P1 (g τ)) volume se s :=
        h1e.1.symm.trans h1s.1
      have hpt_eq : ∀ τ, pairOpW hS hκ (v τ) + g τ =
          (pairOpW hS hκ (v₁ τ) + P1 (g τ)) + (pairOpW hS hκ (v₂ τ) + P2 (g τ)) := fun τ => by
        rw [hv_eq_12 τ, map_add]; nth_rw 1 [← hP12_sum (g τ)]; abel
      have hsum_int : IntervalIntegrable (fun τ => pairOpW hS hκ (v τ) + g τ) volume se s :=
        (h1_se_s.add h2s.1).congr fun τ _ => (hpt_eq τ).symm
      refine ⟨hsum_int, ?_⟩
      have hv1_diff : v₁ s = v₁ se + ∫ τ in se..s, (pairOpW hS hκ (v₁ τ) + P1 (g τ)) := by
        rw [h1s.2, h1e.2, zero_add, zero_add]
        exact (intervalIntegral.integral_add_adjacent_intervals h1e.1 h1_se_s).symm
      have hadd_eq : ∫ τ in se..s, (pairOpW hS hκ (v τ) + g τ) =
          (∫ τ in se..s, (pairOpW hS hκ (v₁ τ) + P1 (g τ))) +
          (∫ τ in se..s, (pairOpW hS hκ (v₂ τ) + P2 (g τ))) := by
        rw [← intervalIntegral.integral_add h1_se_s h2s.1]
        exact intervalIntegral.integral_congr fun τ _ => hpt_eq τ
      rw [hv_eq_12 s, hv1_diff, h2s.2, hP2_v₀, ha_eq, hadd_eq]; abel
    have hv_se : v se = v₀ + a := by
      have h := (hmild se hse_mem).2; rw [intervalIntegral.integral_same, add_zero] at h; exact h
    refine ⟨hvw_cont, hmild, hv_se, fun {z' qk' Pk'} hcr' _ => ?_⟩
    -- Transfer `hcr'` to `hcr` via `critical_unique`!
    have huniq := critical_unique hS κ 0 hκ le_rfl hcr' hcr
    have hq_eq : critQ hcr' = critQ hcr := L2Eplus.ext <| by
      filter_upwards [L2Eplus.coeFn_ofL2 hcr'.q_L2, huniq.2.1, L2Eplus.coeFn_ofL2 hcr.q_L2] with y h1 h2 h3
      dsimp only [critQ]; rw [h1, h2, ← h3]
    have hP_eq : critP hcr' = critP hcr := L2Eplus.ext <| by
      filter_upwards [L2Eplus.coeFn_ofL2 hcr'.P_L2, huniq.2.2, L2Eplus.coeFn_ofL2 hcr.P_L2] with y h1 h2 h3
      dsimp only [critP]; rw [h1, h2, ← h3]
    have hgc_eq : ∀ x, growCoordCLM hcr' x = growCoordCLM hcr x := fun x => by
      change (z' / 2) * (⟪critP hcr', x.ofLp.1⟫ + ⟪critQ hcr', x.ofLp.2⟫) =
        (z / 2) * (⟪critP hcr, x.ofLp.1⟫ + ⟪critQ hcr, x.ofLp.2⟫)
      rw [hq_eq, hP_eq, huniq.1]
    have hvp_eq : critVecPlus hcr' = critVecPlus hcr := by
      dsimp only [critVecPlus]; rw [hq_eq, hP_eq]
    constructor
    · rw [hgc_eq, hv_eq_12 0]
      have hv1_0 : v₁ 0 = 0 := by dsimp only [v₁]; rw [map_zero, intervalIntegral.integral_same, add_zero]
      rw [hv1_0, zero_add]
      -- `growCoord (v₂ 0) = 0` because `exp(dt • A) (P₂ x) = exp(-σ dt) P_- x + exp(dt • A) (P_c x)` is in `ker growCoord`!
      have hker : ∀ dt x, growCoordCLM hcr ((NormedSpace.exp (dt • pairOpW hS hκ)) (P2 x)) = 0 := fun dt x => by
        rw [← hfwd_eq dt x]
        unfold pairKernelFwd; rw [dite_eq_left hcond]
        simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
          projMinusCLM, ContinuousLinearMap.smulRight_apply]
        rw [map_add, map_smul, map_smul, (proj_identities hS hκ hcr).2.1,
          (pairOpW_comm_projComp hS hκ hcr).2.2.2 dt x]; simp
      dsimp only [v₂]
      have hint2 : IntervalIntegrable (fun τ => (NormedSpace.exp ((0 - τ) • pairOpW hS hκ)) (P2 (g τ))) volume se 0 := by
        have hce : Continuous (fun τ : ℝ => (NormedSpace.exp ((0 - τ) • pairOpW hS hκ)).comp P2) :=
          ((ContinuousLinearMap.compL ℝ (PairH S.P) (PairH S.P) (PairH S.P)).flip P2).continuous.comp
            ((continuous_exp_smul_clm (pairOpW hS hκ)).comp (continuous_const.sub continuous_id))
        obtain ⟨Me, hMe⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc se 0) hce.continuousOn
        have hm : AEStronglyMeasurable (fun τ => ((NormedSpace.exp ((0 - τ) • pairOpW hS hκ)).comp P2) (g τ))
            (volume.restrict (Icc se 0)) :=
          clm_cont_apply_aestronglyMeasurable hce hg_meas
        have hint : IntegrableOn (fun τ => (NormedSpace.exp ((0 - τ) • pairOpW hS hκ)) (P2 (g τ))) (Icc se 0) volume := by
          refine (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne) (C := max Me 0 * (max M_Ω 0 * M_g))).mono' hm ?_
          filter_upwards [ae_restrict_mem measurableSet_Icc, hg_bd] with τ hτ hbd
          calc ‖((NormedSpace.exp ((0 - τ) • pairOpW hS hκ)).comp P2) (g τ)‖
              ≤ ‖(NormedSpace.exp ((0 - τ) • pairOpW hS hκ)).comp P2‖ * ‖g τ‖ := ContinuousLinearMap.le_opNorm _ _
            _ ≤ max Me 0 * (max M_Ω 0 * M_g) := mul_le_mul ((hMe τ hτ).trans (le_max_left _ _)) hbd (norm_nonneg _) (le_max_right _ _)
        exact (hint.mono_set (by rw [uIcc_of_le hse])).intervalIntegrable
      rw [map_add, hker (0 - se) v₀, zero_add, ← ContinuousLinearMap.intervalIntegral_comp_comm (growCoordCLM hcr) hint2]
      simp_rw [hker]
      exact intervalIntegral.integral_zero
    · -- `projPlusCLM hcr' a = a`: `a = ∫_{se}^0 (-exp(σ(se-τ)) • P1 (g τ)) dτ` lies in `Ran P1`!
      have ha_in : ∀ τ, (exp (-h * (se - τ)) • pairKernelBwd hS hκ h (se - τ)) (gw τ) =
          (-(exp (-h * (se - τ)) * exp ((κ * z) * (se - τ))) * growCoordCLM hcr (gw τ)) • critVecPlus hcr := fun τ => by
        unfold pairKernelBwd; rw [dite_eq_left hcond]
        simp only [smul_apply, projPlusCLM, ContinuousLinearMap.smulRight_apply]
        rw [smul_smul, smul_smul]; congr 1; ring
      have ha_sc : a = (∫ τ in se..0, -(exp (-h * (se - τ)) * exp ((κ * z) * (se - τ))) * growCoordCLM hcr (gw τ)) •
          critVecPlus hcr := by
        dsimp only [a, pairSolveAdj]
        simp_rw [ha_in]
        exact intervalIntegral.integral_smul_const _ _
      rw [ha_sc]
      dsimp only [projPlusCLM, ContinuousLinearMap.smulRight_apply]
      rw [map_smul, hgc_eq, (proj_identities hS hκ hcr).1, hvp_eq, smul_eq_mul, mul_one]
  · -- Non-growing case `¬ (h < σ ∧ ∃ crit)`: purely forward Duhamel!
    have hdu := duhamel_clm_mild_sol (pairOpW hS hκ) hse hse_mem (by positivity : 0 ≤ max M_Ω 0 * M_g)
      g hg_meas hg_bd v₀
    have hv_eq : ∀ s : ℝ, v s = (NormedSpace.exp ((s - se) • pairOpW hS hκ)) v₀ +
        ∫ τ in se..s, (NormedSpace.exp ((s - τ) • pairOpW hS hκ)) (g τ) := fun s => by
      dsimp only [v, pairSolveWeighted]
      unfold pairKernelFwd pairKernelBwd
      simp_rw [dite_eq_right hcond]
      simp only [zero_apply, smul_zero, intervalIntegral.integral_zero, add_zero]
      rw [smul_add, smul_smul, hΩ_id0 s, one_smul, ← intervalIntegral.integral_smul]
      congr 1
      refine intervalIntegral.integral_congr fun τ _ => ?_
      simp only [smul_apply]
      rw [smul_smul, hΩ_id s τ, ← map_smul]
    have ha_zero : a = 0 := by
      dsimp only [a, pairSolveAdj]; unfold pairKernelBwd
      simp_rw [dite_eq_right hcond]
      simp only [zero_apply, smul_zero, intervalIntegral.integral_zero]
    have hv_cont : ContinuousOn v (Icc se 0) := hdu.1.congr fun s _ => hv_eq s
    have hvw_cont : ContinuousOn (pairSolveWeighted hS hκ h se v₀ gw) (Icc se 0) := by
      have hinv : Continuous (fun s : ℝ => exp (-h * (s - se))) :=
        continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const))
      refine (hinv.continuousOn.smul hv_cont).congr fun s _ => ?_
      change pairSolveWeighted hS hκ h se v₀ gw s = exp (-h * (s - se)) • (exp (h * (s - se)) • pairSolveWeighted hS hκ h se v₀ gw s)
      rw [smul_smul, ← exp_add, show -h * (s - se) + h * (s - se) = 0 by ring, exp_zero, one_smul]
    refine ⟨hvw_cont, fun s hs => ?_, ?_, fun {z' qk' Pk'} hcr' hgt' => absurd ⟨hgt', z', qk', Pk', hcr'⟩ hcond⟩
    · have h1 := hdu.2 s hs
      have hcongr : ∀ τ, pairOpW hS hκ (v τ) + g τ =
          pairOpW hS hκ ((NormedSpace.exp ((τ - se) • pairOpW hS hκ)) v₀ +
            ∫ u in se..τ, (NormedSpace.exp ((τ - u) • pairOpW hS hκ)) (g u)) + g τ := fun τ => by rw [hv_eq τ]
      simp_rw [hcongr, ha_zero, add_zero]
      exact ⟨h1.1, (hv_eq s).trans h1.2⟩
    · rw [hv_eq se, ha_zero, add_zero, sub_self, zero_smul, NormedSpace.exp_zero,
        intervalIntegral.integral_same, add_zero]; rfl

/-- **Single-mode two-point BVP uniqueness on `PairH S.P`:**
if a continuous `v : ℝ → PairH S.P` solves the mild ODE `v(s) = (v₀ + a) + ∫_{se}^s (pairOpW v + g)`
with `a = 0` when `σ ≤ h` and `P_+ a = a ∧ growCoord (v 0) = 0` when `h < σ`, then `v` and `a`
are UNIQUELY determined by `(v₀, g)` (and in particular vanish when `v₀ = 0, g = 0`)! -/
theorem pairSolveWeighted_unique {S : Shear} {c C : ℝ} (hS : GoodShear S c C) {κ : ℝ} (hκ : 0 < κ)
    {h se : ℝ} (hh : 0 ≤ h) (hse : se ≤ 0) (u : ℝ → PairH S.P) (a : PairH S.P)
    (hu_cont : ContinuousOn u (Icc se 0))
    (hu_ode : ∀ s ∈ Icc se 0, u s = a + ∫ τ in se..s, pairOpW hS hκ (u τ))
    (ha_sub : S.sigma κ 0 ≤ h → a = 0)
    (ha_grow : ∀ {z qk Pk} (hcr : S.IsCritical κ 0 z qk Pk), h < S.sigma κ 0 →
      projPlusCLM hcr a = a ∧ growCoordCLM hcr (u 0) = 0) :
    a = 0 ∧ ∀ s ∈ Icc se 0, u s = 0 := by
  have hse_mem : se ∈ Icc se 0 := ⟨le_rfl, hse⟩
  have h0_mem : (0 : ℝ) ∈ Icc se 0 := ⟨hse, le_rfl⟩
  -- By `linear_banach_ode_exists_unique`, `u s = exp((s - se) • pairOpW) a` on `Icc se 0`!
  have hdu := duhamel_clm_mild_sol (pairOpW hS hκ) hse hse_mem le_rfl (fun _ => (0 : PairH S.P))
    aestronglyMeasurable_const (Eventually.of_forall fun _ => by simp) a
  obtain ⟨y₀, _, huniq⟩ := linear_banach_ode_exists_unique hse hse_mem (norm_nonneg (pairOpW hS hκ)) le_rfl
    (fun _ => pairOpW hS hκ) (fun _ => 0) aestronglyMeasurable_const aestronglyMeasurable_const
    (fun _ _ => le_rfl) (fun _ _ => by simp) a
  let y₁ : C(Icc se 0, PairH S.P) := ⟨fun s => u s, hu_cont.domRestrict⟩
  let y₂ : C(Icc se 0, PairH S.P) := ⟨fun s => (NormedSpace.exp (((s : ℝ) - se) • pairOpW hS hκ)) a,
    ((ContinuousLinearMap.apply ℝ (PairH S.P) a).continuous.comp
      ((continuous_exp_smul_clm (pairOpW hS hκ)).comp (continuous_id.sub continuous_const))).comp continuous_subtypeVal⟩
  have hy₁ : ∀ s : Icc se 0, y₁ s = a + ∫ τ in se..(s : ℝ), (pairOpW hS hκ (y₁ (Set.projIcc se 0 hse τ)) + 0) := fun s => by
    have hcongr : ∫ τ in se..(s : ℝ), (pairOpW hS hκ (y₁ (Set.projIcc se 0 hse τ)) + 0) =
        ∫ τ in se..(s : ℝ), pairOpW hS hκ (u τ) := by
      refine intervalIntegral.integral_congr fun τ hτ => ?_
      have hτm : τ ∈ Icc se 0 := uIcc_subset_Icc hse_mem s.2 hτ
      dsimp only [y₁, ContinuousMap.coe_mk]
      rw [add_zero, Set.projIcc_of_mem hse hτm]; rfl
    rw [hcongr]; exact hu_ode s s.2
  have hy₂ : ∀ s : Icc se 0, y₂ s = a + ∫ τ in se..(s : ℝ), (pairOpW hS hκ (y₂ (Set.projIcc se 0 hse τ)) + 0) := fun s => by
    have hcongr : ∫ τ in se..(s : ℝ), (pairOpW hS hκ (y₂ (Set.projIcc se 0 hse τ)) + 0) =
        ∫ τ in se..(s : ℝ), (pairOpW hS hκ ((NormedSpace.exp ((τ - se) • pairOpW hS hκ)) a +
          ∫ r in se..τ, (NormedSpace.exp ((τ - r) • pairOpW hS hκ)) 0) + 0) := by
      refine intervalIntegral.integral_congr fun τ hτ => ?_
      have hτm : τ ∈ Icc se 0 := uIcc_subset_Icc hse_mem s.2 hτ
      dsimp only [y₂, ContinuousMap.coe_mk]
      rw [add_zero, Set.projIcc_of_mem hse hτm]
      simp only [map_zero, intervalIntegral.integral_zero, add_zero]; rfl
    rw [hcongr]
    have h := (hdu.2 s s.2).2
    change (NormedSpace.exp (((s : ℝ) - se) • pairOpW hS hκ)) a = _
    simpa [map_zero, intervalIntegral.integral_zero, add_zero] using h
  have hu_eq : ∀ s ∈ Icc se 0, u s = (NormedSpace.exp ((s - se) • pairOpW hS hκ)) a := fun s hs =>
    congrArg (fun f : C(Icc se 0, PairH S.P) => f ⟨s, hs⟩) ((huniq y₁ hy₁).trans (huniq y₂ hy₂).symm)
  have ha0 : a = 0 := by
    by_cases hgt : h < S.sigma κ 0
    · by_cases hex : ∃ z qk Pk, S.IsCritical κ 0 z qk Pk
      · obtain ⟨z, qk, Pk, hcr⟩ := hex
        obtain ⟨haP, hu0⟩ := ha_grow hcr hgt
        rw [hu_eq 0 h0_mem, ← haP] at hu0
        dsimp only [projPlusCLM, ContinuousLinearMap.smulRight_apply] at hu0
        rw [map_smul, exp_clm_eigen _ (crit_pairOpW_eigen hS hκ hcr).1, map_smul, map_smul,
          (proj_identities hS hκ hcr).1, smul_eq_mul, smul_eq_mul, mul_one] at hu0
        have hgc0 : growCoordCLM hcr a = 0 := (mul_eq_zero.1 hu0).resolve_right (exp_pos _).ne'
        rw [← haP]; dsimp only [projPlusCLM, ContinuousLinearMap.smulRight_apply]; rw [hgc0, zero_smul]
      · exact absurd hgt (by unfold Shear.sigma Shear.zOf; rw [dite_eq_right hex, mul_zero]; linarith)
    · exact ha_sub (not_lt.1 hgt)
  exact ⟨ha0, fun s hs => by rw [hu_eq s hs, ha0, map_zero]⟩

/-! ### Part 5: Band-level frozen solver `bandFrozenSolver` on `ModeVec S.P B` (uniform in `N`) -/

/-- Exact frozen mode kernel on `ModeH S.P` for mode `n : ℕ` (`n = 0` gives identity forward / zero backward;
`n ≥ 1` conjugates `pairKernelFwd/Bwd` at `κ = lamf * n / N` via `toPair12CLM` / `ofPair12CLM`). -/
def modeKernelFwd {S : Shear} {c C : ℝ} (hS : GoodShear S c C) {lamf : ℝ} (hlamf : 0 < lamf)
    {N : ℕ} (hN : 1 ≤ N) (h : ℝ) (n : ℕ) (dt : ℝ) : ModeH S.P →L[ℝ] ModeH S.P :=
  if hn : n = 0 then
    ContinuousLinearMap.id ℝ (ModeH S.P)
  else
    have hκ : 0 < lamf * (n : ℝ) / (N : ℝ) := by
      have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
      have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (by omega)
      positivity
    let K := pairKernelFwd hS hκ h dt
    let diagK : WithLp 2 (PairH S.P × PairH S.P) →L[ℝ] WithLp 2 (PairH S.P × PairH S.P) :=
      LinearMap.mkContinuous
        { toFun := fun pp => WithLp.toLp 2 (K pp.ofLp.1, K pp.ofLp.2)
          map_add' := fun x y => by apply WithLp.ofLp_injective; apply Prod.ext <;> simp [map_add]
          map_smul' := fun r x => by apply WithLp.ofLp_injective; apply Prod.ext <;> simp [map_smul] }
        ‖K‖
        (fun pp => by
          have hsq : ‖WithLp.toLp 2 (K pp.ofLp.1, K pp.ofLp.2)‖ ^ 2 ≤ (‖K‖ * ‖pp‖) ^ 2 := by
            rw [withLp_prod_norm_sq (WithLp.toLp 2 (K pp.ofLp.1, K pp.ofLp.2)), mul_pow, withLp_prod_norm_sq pp]
            dsimp only [WithLp.ofLp_toLp]
            have h1 := pow_le_pow_left₀ (norm_nonneg _) (K.le_opNorm pp.ofLp.1) 2
            have h2 := pow_le_pow_left₀ (norm_nonneg _) (K.le_opNorm pp.ofLp.2) 2
            rw [mul_pow] at h1 h2; rw [mul_add]; linarith
          exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 hsq)
    (ofPair12CLM hS.strip).comp (diagK.comp (toPair12CLM hS.strip))

def modeKernelBwd {S : Shear} {c C : ℝ} (hS : GoodShear S c C) {lamf : ℝ} (hlamf : 0 < lamf)
    {N : ℕ} (hN : 1 ≤ N) (h : ℝ) (n : ℕ) (dt : ℝ) : ModeH S.P →L[ℝ] ModeH S.P :=
  if hn : n = 0 then
    0
  else
    have hκ : 0 < lamf * (n : ℝ) / (N : ℝ) := by
      have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
      have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (by omega)
      positivity
    let K := pairKernelBwd hS hκ h dt
    let diagK : WithLp 2 (PairH S.P × PairH S.P) →L[ℝ] WithLp 2 (PairH S.P × PairH S.P) :=
      LinearMap.mkContinuous
        { toFun := fun pp => WithLp.toLp 2 (K pp.ofLp.1, K pp.ofLp.2)
          map_add' := fun x y => by apply WithLp.ofLp_injective; apply Prod.ext <;> simp [map_add]
          map_smul' := fun r x => by apply WithLp.ofLp_injective; apply Prod.ext <;> simp [map_smul] }
        ‖K‖
        (fun pp => by
          have hsq : ‖WithLp.toLp 2 (K pp.ofLp.1, K pp.ofLp.2)‖ ^ 2 ≤ (‖K‖ * ‖pp‖) ^ 2 := by
            rw [withLp_prod_norm_sq (WithLp.toLp 2 (K pp.ofLp.1, K pp.ofLp.2)), mul_pow, withLp_prod_norm_sq pp]
            dsimp only [WithLp.ofLp_toLp]
            have h1 := pow_le_pow_left₀ (norm_nonneg _) (K.le_opNorm pp.ofLp.1) 2
            have h2 := pow_le_pow_left₀ (norm_nonneg _) (K.le_opNorm pp.ofLp.2) 2
            rw [mul_pow] at h1 h2; rw [mul_add]; linarith
          exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 hsq)
    (ofPair12CLM hS.strip).comp (diagK.comp (toPair12CLM hS.strip))

lemma modeKernel_opNorm_le {S : Shear} {c C : ℝ} (hS : GoodShear S c C) {lamf : ℝ} (hlamf : 0 < lamf)
    {N : ℕ} (hN : 1 ≤ N) (h : ℝ) (n : ℕ) (dt : ℝ) :
    (∀ (hn : n ≠ 0),
      let hκ : 0 < lamf * (n : ℝ) / (N : ℝ) := by
        have : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
        have : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (by omega)
        positivity
      ‖modeKernelFwd hS hlamf hN h n dt‖ ≤ ‖pairKernelFwd hS hκ h dt‖ ∧
      ‖modeKernelBwd hS hlamf hN h n dt‖ ≤ ‖pairKernelBwd hS hκ h dt‖) ∧
    (n = 0 → ‖modeKernelFwd hS hlamf hN h n dt‖ ≤ 1 ∧ ‖modeKernelBwd hS hlamf hN h n dt‖ = 0) := by
  constructor
  · intro hn
    have hκ : 0 < lamf * (n : ℝ) / (N : ℝ) := by
      have : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
      have : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (by omega)
      positivity
    constructor
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun cs => ?_
      unfold modeKernelFwd; rw [dite_eq_right hn]
      dsimp only [ContinuousLinearMap.comp_apply]
      rw [ofPair12_norm_eq]
      dsimp only [LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
      have hsq : ‖WithLp.toLp 2 (pairKernelFwd hS hκ h dt (toPair12CLM hS.strip cs).ofLp.1,
          pairKernelFwd hS hκ h dt (toPair12CLM hS.strip cs).ofLp.2)‖ ^ 2 ≤
          (‖pairKernelFwd hS hκ h dt‖ * ‖cs‖) ^ 2 := by
        rw [withLp_prod_norm_sq (WithLp.toLp 2 _), mul_pow, ← toPair12_norm_eq hS.strip cs,
          withLp_prod_norm_sq (toPair12CLM hS.strip cs)]
        dsimp only [WithLp.ofLp_toLp]
        have h1 := pow_le_pow_left₀ (norm_nonneg _) ((pairKernelFwd hS hκ h dt).le_opNorm (toPair12CLM hS.strip cs).ofLp.1) 2
        have h2 := pow_le_pow_left₀ (norm_nonneg _) ((pairKernelFwd hS hκ h dt).le_opNorm (toPair12CLM hS.strip cs).ofLp.2) 2
        rw [mul_pow] at h1 h2; rw [mul_add]; linarith
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 hsq
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun cs => ?_
      unfold modeKernelBwd; rw [dite_eq_right hn]
      dsimp only [ContinuousLinearMap.comp_apply]
      rw [ofPair12_norm_eq]
      dsimp only [LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
      have hsq : ‖WithLp.toLp 2 (pairKernelBwd hS hκ h dt (toPair12CLM hS.strip cs).ofLp.1,
          pairKernelBwd hS hκ h dt (toPair12CLM hS.strip cs).ofLp.2)‖ ^ 2 ≤
          (‖pairKernelBwd hS hκ h dt‖ * ‖cs‖) ^ 2 := by
        rw [withLp_prod_norm_sq (WithLp.toLp 2 _), mul_pow, ← toPair12_norm_eq hS.strip cs,
          withLp_prod_norm_sq (toPair12CLM hS.strip cs)]
        dsimp only [WithLp.ofLp_toLp]
        have h1 := pow_le_pow_left₀ (norm_nonneg _) ((pairKernelBwd hS hκ h dt).le_opNorm (toPair12CLM hS.strip cs).ofLp.1) 2
        have h2 := pow_le_pow_left₀ (norm_nonneg _) ((pairKernelBwd hS hκ h dt).le_opNorm (toPair12CLM hS.strip cs).ofLp.2) 2
        rw [mul_pow] at h1 h2; rw [mul_add]; linarith
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 hsq
  · intro hn0
    subst hn0
    unfold modeKernelFwd modeKernelBwd
    rw [dite_eq_left rfl, dite_eq_left rfl, norm_zero]
    exact ⟨ContinuousLinearMap.norm_id_le, rfl⟩

/-- Diagonal band kernel on `ModeVec S.P B` (forward and backward).
Its operator norm is `max_{n ∈ B} ‖modeKernel n dt‖` — **100% independent of `#B` and `N`**! -/
def bandKernelFwd {S : Shear} {c C : ℝ} (hS : GoodShear S c C) {lamf : ℝ} (hlamf : 0 < lamf)
    {N : ℕ} (hN : 1 ≤ N) (h : ℝ) (B : Finset ℕ) (dt : ℝ) : ModeVec S.P B →L[ℝ] ModeVec S.P B :=
  let M : ℝ := ∑ n : B, ‖modeKernelFwd hS hlamf hN h n.1 dt‖
  LinearMap.mkContinuous
    { toFun := fun v => WithLp.toLp 2 fun n : B => modeKernelFwd hS hlamf hN h n.1 dt (v.ofLp n)
      map_add' := fun x y => by ext n; simp [map_add]
      map_smul' := fun r x => by ext n; simp [map_smul] }
    M
    (fun v => by
      have hsq : ‖WithLp.toLp 2 fun n : B => modeKernelFwd hS hlamf hN h n.1 dt (v.ofLp n)‖ ^ 2 ≤ (M * ‖v‖) ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
        refine Finset.sum_le_sum fun n _ => ?_
        dsimp only [WithLp.ofLp_toLp]
        have hle : ‖modeKernelFwd hS hlamf hN h n.1 dt‖ ≤ M :=
          Finset.single_le_sum (fun m _ => norm_nonneg _) (Finset.mem_univ n)
        have h1 := (modeKernelFwd hS hlamf hN h n.1 dt).le_opNorm (v.ofLp n)
        have h2 : ‖modeKernelFwd hS hlamf hN h n.1 dt (v.ofLp n)‖ ≤ M * ‖v.ofLp n‖ :=
          h1.trans (mul_le_mul_of_nonneg_right hle (norm_nonneg _))
        calc ‖modeKernelFwd hS hlamf hN h n.1 dt (v.ofLp n)‖ ^ 2
            ≤ (M * ‖v.ofLp n‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
          _ = M ^ 2 * ‖v.ofLp n‖ ^ 2 := mul_pow _ _ _
      exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _) (norm_nonneg _))).1 hsq)

def bandKernelBwd {S : Shear} {c C : ℝ} (hS : GoodShear S c C) {lamf : ℝ} (hlamf : 0 < lamf)
    {N : ℕ} (hN : 1 ≤ N) (h : ℝ) (B : Finset ℕ) (dt : ℝ) : ModeVec S.P B →L[ℝ] ModeVec S.P B :=
  let M : ℝ := ∑ n : B, ‖modeKernelBwd hS hlamf hN h n.1 dt‖
  LinearMap.mkContinuous
    { toFun := fun v => WithLp.toLp 2 fun n : B => modeKernelBwd hS hlamf hN h n.1 dt (v.ofLp n)
      map_add' := fun x y => by ext n; simp [map_add]
      map_smul' := fun r x => by ext n; simp [map_smul] }
    M
    (fun v => by
      have hsq : ‖WithLp.toLp 2 fun n : B => modeKernelBwd hS hlamf hN h n.1 dt (v.ofLp n)‖ ^ 2 ≤ (M * ‖v‖) ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
        refine Finset.sum_le_sum fun n _ => ?_
        dsimp only [WithLp.ofLp_toLp]
        have hle : ‖modeKernelBwd hS hlamf hN h n.1 dt‖ ≤ M :=
          Finset.single_le_sum (fun m _ => norm_nonneg _) (Finset.mem_univ n)
        have h1 := (modeKernelBwd hS hlamf hN h n.1 dt).le_opNorm (v.ofLp n)
        have h2 : ‖modeKernelBwd hS hlamf hN h n.1 dt (v.ofLp n)‖ ≤ M * ‖v.ofLp n‖ :=
          h1.trans (mul_le_mul_of_nonneg_right hle (norm_nonneg _))
        calc ‖modeKernelBwd hS hlamf hN h n.1 dt (v.ofLp n)‖ ^ 2
            ≤ (M * ‖v.ofLp n‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
          _ = M ^ 2 * ‖v.ofLp n‖ ^ 2 := mul_pow _ _ _
      exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _) (norm_nonneg _))).1 hsq)

/-- Sharp diagonal operator norm bound (NO `#B` factor!): if `‖modeKernel n dt‖ ≤ K` for all `n ∈ B`,
then `‖bandKernel B dt‖ ≤ K`! -/
lemma bandKernel_opNorm_le {S : Shear} {c C : ℝ} (hS : GoodShear S c C) {lamf : ℝ} (hlamf : 0 < lamf)
    {N : ℕ} (hN : 1 ≤ N) (h : ℝ) (B : Finset ℕ) (dt K : ℝ) (hK : 0 ≤ K) :
    ((∀ n ∈ B, ‖modeKernelFwd hS hlamf hN h n dt‖ ≤ K) → ‖bandKernelFwd hS hlamf hN h B dt‖ ≤ K) ∧
    ((∀ n ∈ B, ‖modeKernelBwd hS hlamf hN h n dt‖ ≤ K) → ‖bandKernelBwd hS hlamf hN h B dt‖ ≤ K) := by
  constructor
  · intro hbd
    refine ContinuousLinearMap.opNorm_le_bound _ hK fun v => ?_
    have hsq : ‖bandKernelFwd hS hlamf hN h B dt v‖ ^ 2 ≤ (K * ‖v‖) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
      refine Finset.sum_le_sum fun n _ => ?_
      change ‖modeKernelFwd hS hlamf hN h n.1 dt (v.ofLp n)‖ ^ 2 ≤ K ^ 2 * ‖v.ofLp n‖ ^ 2
      have h1 : ‖modeKernelFwd hS hlamf hN h n.1 dt (v.ofLp n)‖ ≤ K * ‖v.ofLp n‖ :=
        ((modeKernelFwd hS hlamf hN h n.1 dt).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right (hbd n.1 n.2) (norm_nonneg _))
      calc _ ≤ (K * ‖v.ofLp n‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
        _ = K ^ 2 * ‖v.ofLp n‖ ^ 2 := mul_pow _ _ _
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 hsq
  · intro hbd
    refine ContinuousLinearMap.opNorm_le_bound _ hK fun v => ?_
    have hsq : ‖bandKernelBwd hS hlamf hN h B dt v‖ ^ 2 ≤ (K * ‖v‖) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
      refine Finset.sum_le_sum fun n _ => ?_
      change ‖modeKernelBwd hS hlamf hN h n.1 dt (v.ofLp n)‖ ^ 2 ≤ K ^ 2 * ‖v.ofLp n‖ ^ 2
      have h1 : ‖modeKernelBwd hS hlamf hN h n.1 dt (v.ofLp n)‖ ≤ K * ‖v.ofLp n‖ :=
        ((modeKernelBwd hS hlamf hN h n.1 dt).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right (hbd n.1 n.2) (norm_nonneg _))
      calc _ ≤ (K * ‖v.ofLp n‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
        _ = K ^ 2 * ‖v.ofLp n‖ ^ 2 := mul_pow _ _ _
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 hsq

/-- Continuity of `dt ↦ bandKernelFwd` and `dt ↦ bandKernelBwd` in operator norm (finite `B`). -/
lemma continuous_bandKernel {S : Shear} {c C : ℝ} (hS : GoodShear S c C) {lamf : ℝ} (hlamf : 0 < lamf)
    {N : ℕ} (hN : 1 ≤ N) (h : ℝ) (B : Finset ℕ) :
    Continuous (bandKernelFwd hS hlamf hN h B) ∧ Continuous (bandKernelBwd hS hlamf hN h B) := by
  have hmode_cont : ∀ n : ℕ, Continuous (modeKernelFwd hS hlamf hN h n) ∧
      Continuous (modeKernelBwd hS hlamf hN h n) := fun n => by
    by_cases hn : n = 0
    · subst hn; unfold modeKernelFwd modeKernelBwd; simp [continuous_const]
    · have hκ : 0 < lamf * (n : ℝ) / (N : ℝ) := by
        have : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
        have : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (by omega)
        positivity
      obtain ⟨hcF, hcB⟩ := continuous_pairKernel hS hκ h
      -- Prove via `continuous_iff_continuousAt` using `modeKernel_opNorm_le` on the difference!
      have hdiff_le : ∀ (K₁ K₂ : PairH S.P →L[ℝ] PairH S.P) (T₁ T₂ : ModeH S.P →L[ℝ] ModeH S.P),
          (∀ cs, toPair12CLM hS.strip (T₁ cs) = WithLp.toLp 2 (K₁ (toPair12CLM hS.strip cs).ofLp.1, K₁ (toPair12CLM hS.strip cs).ofLp.2)) →
          (∀ cs, toPair12CLM hS.strip (T₂ cs) = WithLp.toLp 2 (K₂ (toPair12CLM hS.strip cs).ofLp.1, K₂ (toPair12CLM hS.strip cs).ofLp.2)) →
          ‖T₁ - T₂‖ ≤ ‖K₁ - K₂‖ := fun K₁ K₂ T₁ T₂ hT₁ hT₂ => by
        refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun cs => ?_
        rw [← toPair12_norm_eq hS.strip, sub_apply, map_sub, hT₁ cs, hT₂ cs]
        have hsq : ‖WithLp.toLp 2 (K₁ (toPair12CLM hS.strip cs).ofLp.1, K₁ (toPair12CLM hS.strip cs).ofLp.2) -
            WithLp.toLp 2 (K₂ (toPair12CLM hS.strip cs).ofLp.1, K₂ (toPair12CLM hS.strip cs).ofLp.2)‖ ^ 2 ≤
            (‖K₁ - K₂‖ * ‖cs‖) ^ 2 := by
          rw [withLp_prod_norm_sq (WithLp.toLp 2 _ - WithLp.toLp 2 _), mul_pow, ← toPair12_norm_eq hS.strip cs,
            withLp_prod_norm_sq (toPair12CLM hS.strip cs)]
          change ‖(K₁ - K₂) (toPair12CLM hS.strip cs).ofLp.1‖ ^ 2 +
            ‖(K₁ - K₂) (toPair12CLM hS.strip cs).ofLp.2‖ ^ 2 ≤ _
          have h1 := pow_le_pow_left₀ (norm_nonneg _) ((K₁ - K₂).le_opNorm (toPair12CLM hS.strip cs).ofLp.1) 2
          have h2 := pow_le_pow_left₀ (norm_nonneg _) ((K₁ - K₂).le_opNorm (toPair12CLM hS.strip cs).ofLp.2) 2
          rw [mul_pow] at h1 h2; rw [mul_add]; linarith
        exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 hsq
      constructor
      · rw [Metric.continuous_iff]; intro t ε hε
        obtain ⟨δ, hδ, hball⟩ := Metric.continuous_iff.1 hcF t ε hε
        refine ⟨δ, hδ, fun s hs => ?_⟩
        rw [dist_eq_norm]
        refine (hdiff_le (pairKernelFwd hS hκ h s) (pairKernelFwd hS hκ h t) _ _ ?_ ?_).trans_lt ?_
        · intro cs; unfold modeKernelFwd; simp only [hn, ↓reduceDIte]; dsimp only [ContinuousLinearMap.comp_apply]
          rw [toPair12_ofPair12]; rfl
        · intro cs; unfold modeKernelFwd; simp only [hn, ↓reduceDIte]; dsimp only [ContinuousLinearMap.comp_apply]
          rw [toPair12_ofPair12]; rfl
        · simpa [dist_eq_norm] using hball s hs
      · rw [Metric.continuous_iff]; intro t ε hε
        obtain ⟨δ, hδ, hball⟩ := Metric.continuous_iff.1 hcB t ε hε
        refine ⟨δ, hδ, fun s hs => ?_⟩
        rw [dist_eq_norm]
        refine (hdiff_le (pairKernelBwd hS hκ h s) (pairKernelBwd hS hκ h t) _ _ ?_ ?_).trans_lt ?_
        · intro cs; unfold modeKernelBwd; simp only [hn, ↓reduceDIte]; dsimp only [ContinuousLinearMap.comp_apply]
          rw [toPair12_ofPair12]; rfl
        · intro cs; unfold modeKernelBwd; simp only [hn, ↓reduceDIte]; dsimp only [ContinuousLinearMap.comp_apply]
          rw [toPair12_ofPair12]; rfl
        · simpa [dist_eq_norm] using hball s hs
  -- Lift continuity from modes `n ∈ B` to `bandKernel` via `‖bandKernel s - bandKernel t‖ ≤ ∑_{n ∈ B} ‖modeKernel n s - modeKernel n t‖`!
  have hlift : ∀ (F : ℕ → ℝ → (ModeH S.P →L[ℝ] ModeH S.P)) (G : ℝ → (ModeVec S.P B →L[ℝ] ModeVec S.P B)),
      (∀ n ∈ B, Continuous (F n)) →
      (∀ t v (n : B), (G t v).ofLp n = F n.1 t (v.ofLp n)) →
      Continuous G := fun F G hFc hG => by
    rw [Metric.continuous_iff]; intro t ε hε
    have hsum_c : Continuous (fun s => ∑ n : B, ‖F n.1 s - F n.1 t‖) := by
      have h1 : ∀ n : B, Continuous (fun s => ‖F n.1 s - F n.1 t‖) :=
        fun n => ((hFc n.1 n.2).sub continuous_const).norm
      fun_prop
    have h0 : (∑ n : B, ‖F n.1 t - F n.1 t‖) = 0 := by simp
    obtain ⟨δ, hδ, hball⟩ := Metric.continuous_iff.1 hsum_c t ε hε
    refine ⟨δ, hδ, fun s hs => ?_⟩
    rw [dist_eq_norm]
    have hle : ‖G s - G t‖ ≤ ∑ n : B, ‖F n.1 s - F n.1 t‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun _ _ => norm_nonneg _) fun v => ?_
      have hsq : ‖(G s - G t) v‖ ^ 2 ≤ ((∑ n : B, ‖F n.1 s - F n.1 t‖) * ‖v‖) ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
        refine Finset.sum_le_sum fun n _ => ?_
        have hn_eq : ((G s - G t) v).ofLp n = (F n.1 s - F n.1 t) (v.ofLp n) := by
          change (G s v).ofLp n - (G t v).ofLp n = F n.1 s (v.ofLp n) - F n.1 t (v.ofLp n)
          rw [hG s v n, hG t v n]
        rw [hn_eq]
        have h1 : ‖(F n.1 s - F n.1 t) (v.ofLp n)‖ ≤ (∑ m : B, ‖F m.1 s - F m.1 t‖) * ‖v.ofLp n‖ :=
          ((F n.1 s - F n.1 t).le_opNorm _).trans
            (mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ n)) (norm_nonneg _))
        calc _ ≤ ((∑ m : B, ‖F m.1 s - F m.1 t‖) * ‖v.ofLp n‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
          _ = (∑ m : B, ‖F m.1 s - F m.1 t‖) ^ 2 * ‖v.ofLp n‖ ^ 2 := mul_pow _ _ _
      exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _) (norm_nonneg _))).1 hsq
    have hlt := hball s hs
    rw [h0, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)] at hlt
    exact hle.trans_lt hlt
  exact ⟨hlift (modeKernelFwd hS hlamf hN h) (bandKernelFwd hS hlamf hN h B)
      (fun n _ => (hmode_cont n).1) (fun _ _ _ => rfl),
    hlift (modeKernelBwd hS hlamf hN h) (bandKernelBwd hS hlamf hN h B)
      (fun n _ => (hmode_cont n).2) (fun _ _ _ => rfl)⟩

/-- **Band-level weighted frozen solver (homogeneous + inhomogeneous) on `ModeVec S.P B`:**
given `v₀ : ModeVec S.P B` and weighted forcing `gw : ℝ → ModeVec S.P B` on `Icc se 0`:
`bandSolveWeighted s = exp(-h*(s-se)) • bandKernelFwd (s-se) v₀ + ∫_{se}^s exp(-h*(s-τ)) • bandKernelFwd (s-τ) (gw τ) dτ + ∫_s^0 exp(-h*(s-τ)) • bandKernelBwd (s-τ) (gw τ) dτ`. -/
def bandSolveWeighted {S : Shear} {c C : ℝ} (hS : GoodShear S c C) {lamf : ℝ} (hlamf : 0 < lamf)
    {N : ℕ} (hN : 1 ≤ N) (h se : ℝ) (B : Finset ℕ) (v₀ : ModeVec S.P B)
    (gw : ℝ → ModeVec S.P B) (s : ℝ) : ModeVec S.P B :=
  exp (-h * (s - se)) • bandKernelFwd hS hlamf hN h B (s - se) v₀ +
    (∫ τ in se..s, (exp (-h * (s - τ)) • bandKernelFwd hS hlamf hN h B (s - τ)) (gw τ)) +
    (∫ τ in s..0, (exp (-h * (s - τ)) • bandKernelBwd hS hlamf hN h B (s - τ)) (gw τ))

/-- Growing initial adjustment `a_B ∈ ModeVec S.P B` at `s = se`. -/
def bandSolveAdj {S : Shear} {c C : ℝ} (hS : GoodShear S c C) {lamf : ℝ} (hlamf : 0 < lamf)
    {N : ℕ} (hN : 1 ≤ N) (h se : ℝ) (B : Finset ℕ) (gw : ℝ → ModeVec S.P B) : ModeVec S.P B :=
  ∫ τ in se..0, (exp (-h * (se - τ)) • bandKernelBwd hS hlamf hN h B (se - τ)) (gw τ)

/-- Componentwise identification: `(bandSolveWeighted ... s).ofLp n` matches `pairSolveWeighted` on
each pair component for `n ≠ 0` and pure integration for `n = 0`! -/
lemma bandSolveWeighted_coord {S : Shear} {c C : ℝ} (hS : GoodShear S c C) {lamf : ℝ} (hlamf : 0 < lamf)
    {N : ℕ} (hN : 1 ≤ N) {h se M_g : ℝ} (hse : se ≤ 0) (_hMg : 0 ≤ M_g) (B : Finset ℕ)
    (v₀ : ModeVec S.P B) (gw : ℝ → ModeVec S.P B)
    (hgw_meas : AEStronglyMeasurable gw (volume.restrict (Icc se 0)))
    (hgw_bd : ∀ᵐ τ ∂(volume.restrict (Icc se 0)), ‖gw τ‖ ≤ M_g)
    (s : ℝ) (hs : s ∈ Icc se 0) (n : B) :
    (∀ (hn : n.1 ≠ 0),
      have hκ : 0 < lamf * (n.1 : ℝ) / (N : ℝ) := by
        have : (0 : ℝ) < (n.1 : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
        have : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (by omega)
        positivity
      (toPair12CLM hS.strip ((bandSolveWeighted hS hlamf hN h se B v₀ gw s).ofLp n)).ofLp.1 =
        pairSolveWeighted hS hκ h se (toPair12CLM hS.strip (v₀.ofLp n)).ofLp.1
          (fun τ => (toPair12CLM hS.strip ((gw τ).ofLp n)).ofLp.1) s ∧
      (toPair12CLM hS.strip ((bandSolveWeighted hS hlamf hN h se B v₀ gw s).ofLp n)).ofLp.2 =
        pairSolveWeighted hS hκ h se (toPair12CLM hS.strip (v₀.ofLp n)).ofLp.2
          (fun τ => (toPair12CLM hS.strip ((gw τ).ofLp n)).ofLp.2) s ∧
      (toPair12CLM hS.strip ((bandSolveAdj hS hlamf hN h se B gw).ofLp n)).ofLp.1 =
        pairSolveAdj hS hκ h se (fun τ => (toPair12CLM hS.strip ((gw τ).ofLp n)).ofLp.1) ∧
      (toPair12CLM hS.strip ((bandSolveAdj hS hlamf hN h se B gw).ofLp n)).ofLp.2 =
        pairSolveAdj hS hκ h se (fun τ => (toPair12CLM hS.strip ((gw τ).ofLp n)).ofLp.2)) ∧
    (n.1 = 0 →
      (bandSolveWeighted hS hlamf hN h se B v₀ gw s).ofLp n =
        exp (-h * (s - se)) • v₀.ofLp n + ∫ τ in se..s, exp (-h * (s - τ)) • (gw τ).ofLp n ∧
      (bandSolveAdj hS hlamf hN h se B gw).ofLp n = 0) := by
  have hse_mem : se ∈ Icc se 0 := ⟨le_rfl, hse⟩
  have h0_mem : (0 : ℝ) ∈ Icc se 0 := ⟨hse, le_rfl⟩
  -- Boundedness / interval integrability of the two integrands in `bandSolveWeighted`
  have hint_ker : ∀ (K : ℝ → ModeVec S.P B →L[ℝ] ModeVec S.P B) (p q : ℝ),
      Continuous K → p ∈ Icc se 0 → q ∈ Icc se 0 →
      IntervalIntegrable (fun τ => (exp (-h * (s - τ)) • K (s - τ)) (gw τ)) volume p q := fun K p q hKc hp hq => by
    have hc : Continuous (fun τ : ℝ => exp (-h * (s - τ)) • K (s - τ)) :=
      (continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))).smul
        (hKc.comp (continuous_const.sub continuous_id))
    obtain ⟨MK, hMK⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc se 0) hc.continuousOn
    have hm : AEStronglyMeasurable (fun τ => (exp (-h * (s - τ)) • K (s - τ)) (gw τ)) (volume.restrict (Icc se 0)) :=
      clm_cont_apply_aestronglyMeasurable hc hgw_meas
    have hint : IntegrableOn (fun τ => (exp (-h * (s - τ)) • K (s - τ)) (gw τ)) (Icc se 0) volume := by
      refine (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne) (C := max MK 0 * M_g)).mono' hm ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc, hgw_bd] with τ hτ hbd
      calc ‖(exp (-h * (s - τ)) • K (s - τ)) (gw τ)‖
          ≤ ‖exp (-h * (s - τ)) • K (s - τ)‖ * ‖gw τ‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ max MK 0 * M_g := mul_le_mul ((hMK τ hτ).trans (le_max_left _ _)) hbd (norm_nonneg _) (le_max_right _ _)
    exact (hint.mono_set (uIcc_subset_Icc hp hq)).intervalIntegrable
  obtain ⟨hcF, hcB⟩ := continuous_bandKernel hS hlamf hN h B
  have hint_F := hint_ker (bandKernelFwd hS hlamf hN h B) se s hcF hse_mem hs
  have hint_B := hint_ker (bandKernelBwd hS hlamf hN h B) s 0 hcB hs h0_mem
  have hint_A : IntervalIntegrable (fun τ => (exp (-h * (se - τ)) • bandKernelBwd hS hlamf hN h B (se - τ)) (gw τ))
      volume se 0 := by
    have hc : Continuous (fun τ : ℝ => exp (-h * (se - τ)) • bandKernelBwd hS hlamf hN h B (se - τ)) :=
      (continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))).smul
        (hcB.comp (continuous_const.sub continuous_id))
    obtain ⟨MK, hMK⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc se 0) hc.continuousOn
    have hm : AEStronglyMeasurable (fun τ => (exp (-h * (se - τ)) • bandKernelBwd hS hlamf hN h B (se - τ)) (gw τ))
        (volume.restrict (Icc se 0)) :=
      clm_cont_apply_aestronglyMeasurable hc hgw_meas
    have hint : IntegrableOn (fun τ => (exp (-h * (se - τ)) • bandKernelBwd hS hlamf hN h B (se - τ)) (gw τ))
        (Icc se 0) volume := by
      refine (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne) (C := max MK 0 * M_g)).mono' hm ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc, hgw_bd] with τ hτ hbd
      calc ‖(exp (-h * (se - τ)) • bandKernelBwd hS hlamf hN h B (se - τ)) (gw τ)‖
          ≤ ‖exp (-h * (se - τ)) • bandKernelBwd hS hlamf hN h B (se - τ)‖ * ‖gw τ‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ max MK 0 * M_g := mul_le_mul ((hMK τ hτ).trans (le_max_left _ _)) hbd (norm_nonneg _) (le_max_right _ _)
    exact (hint.mono_set (uIcc_subset_Icc hse_mem h0_mem)).intervalIntegrable
  -- Coordinate evaluation CLM `eval_n : ModeVec S.P B →L[ℝ] ModeH S.P`
  let evalN : ModeVec S.P B →L[ℝ] ModeH S.P := PiLp.proj 2 (fun _ : B => ModeH S.P) n
  have heval_w : evalN (bandSolveWeighted hS hlamf hN h se B v₀ gw s) =
      exp (-h * (s - se)) • modeKernelFwd hS hlamf hN h n.1 (s - se) (v₀.ofLp n) +
        (∫ τ in se..s, (exp (-h * (s - τ)) • modeKernelFwd hS hlamf hN h n.1 (s - τ)) ((gw τ).ofLp n)) +
        (∫ τ in s..0, (exp (-h * (s - τ)) • modeKernelBwd hS hlamf hN h n.1 (s - τ)) ((gw τ).ofLp n)) := by
    dsimp only [bandSolveWeighted]
    rw [map_add, map_add, map_smul, ← ContinuousLinearMap.intervalIntegral_comp_comm evalN hint_F,
      ← ContinuousLinearMap.intervalIntegral_comp_comm evalN hint_B]
    rfl
  have heval_a : evalN (bandSolveAdj hS hlamf hN h se B gw) =
      ∫ τ in se..0, (exp (-h * (se - τ)) • modeKernelBwd hS hlamf hN h n.1 (se - τ)) ((gw τ).ofLp n) := by
    dsimp only [bandSolveAdj]
    rw [← ContinuousLinearMap.intervalIntegral_comp_comm evalN hint_A]
    rfl
  constructor
  · intro hn
    have hκ : 0 < lamf * (n.1 : ℝ) / (N : ℝ) := by
      have : (0 : ℝ) < (n.1 : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
      have : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (by omega)
      positivity
    -- Compose `evalN` with `p1 ∘ toPair12CLM` and `p2 ∘ toPair12CLM`!
    let proj1 : WithLp 2 (PairH S.P × PairH S.P) →L[ℝ] PairH S.P :=
      LinearMap.mkContinuous { toFun := fun pp => pp.ofLp.1, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } 1
        fun pp => by
          rw [one_mul]; change ‖pp.ofLp.1‖ ≤ ‖pp‖; have hsq := withLp_prod_norm_sq pp
          exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by nlinarith [sq_nonneg ‖pp.ofLp.2‖])
    let proj2 : WithLp 2 (PairH S.P × PairH S.P) →L[ℝ] PairH S.P :=
      LinearMap.mkContinuous { toFun := fun pp => pp.ofLp.2, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } 1
        fun pp => by
          rw [one_mul]; change ‖pp.ofLp.2‖ ≤ ‖pp‖; have hsq := withLp_prod_norm_sq pp
          exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by nlinarith [sq_nonneg ‖pp.ofLp.1‖])
    let L1 : ModeVec S.P B →L[ℝ] PairH S.P := proj1.comp ((toPair12CLM hS.strip).comp evalN)
    let L2 : ModeVec S.P B →L[ℝ] PairH S.P := proj2.comp ((toPair12CLM hS.strip).comp evalN)
    have hL1_F : ∀ dt v, L1 (bandKernelFwd hS hlamf hN h B dt v) = pairKernelFwd hS hκ h dt (L1 v) := fun dt v => by
      dsimp only [L1, proj1, ContinuousLinearMap.comp_apply, LinearMap.mkContinuous_apply,
        LinearMap.coe_mk, AddHom.coe_mk, evalN, PiLp.proj_apply]
      change (toPair12CLM hS.strip (modeKernelFwd hS hlamf hN h n.1 dt (v.ofLp n))).ofLp.1 = _
      unfold modeKernelFwd; simp only [hn, ↓reduceDIte]; dsimp only [ContinuousLinearMap.comp_apply]
      rw [toPair12_ofPair12]; rfl
    have hL1_B : ∀ dt v, L1 (bandKernelBwd hS hlamf hN h B dt v) = pairKernelBwd hS hκ h dt (L1 v) := fun dt v => by
      dsimp only [L1, proj1, ContinuousLinearMap.comp_apply, LinearMap.mkContinuous_apply,
        LinearMap.coe_mk, AddHom.coe_mk, evalN, PiLp.proj_apply]
      change (toPair12CLM hS.strip (modeKernelBwd hS hlamf hN h n.1 dt (v.ofLp n))).ofLp.1 = _
      unfold modeKernelBwd; simp only [hn, ↓reduceDIte]; dsimp only [ContinuousLinearMap.comp_apply]
      rw [toPair12_ofPair12]; rfl
    have hL2_F : ∀ dt v, L2 (bandKernelFwd hS hlamf hN h B dt v) = pairKernelFwd hS hκ h dt (L2 v) := fun dt v => by
      dsimp only [L2, proj2, ContinuousLinearMap.comp_apply, LinearMap.mkContinuous_apply,
        LinearMap.coe_mk, AddHom.coe_mk, evalN, PiLp.proj_apply]
      change (toPair12CLM hS.strip (modeKernelFwd hS hlamf hN h n.1 dt (v.ofLp n))).ofLp.2 = _
      unfold modeKernelFwd; simp only [hn, ↓reduceDIte]; dsimp only [ContinuousLinearMap.comp_apply]
      rw [toPair12_ofPair12]; rfl
    have hL2_B : ∀ dt v, L2 (bandKernelBwd hS hlamf hN h B dt v) = pairKernelBwd hS hκ h dt (L2 v) := fun dt v => by
      dsimp only [L2, proj2, ContinuousLinearMap.comp_apply, LinearMap.mkContinuous_apply,
        LinearMap.coe_mk, AddHom.coe_mk, evalN, PiLp.proj_apply]
      change (toPair12CLM hS.strip (modeKernelBwd hS hlamf hN h n.1 dt (v.ofLp n))).ofLp.2 = _
      unfold modeKernelBwd; simp only [hn, ↓reduceDIte]; dsimp only [ContinuousLinearMap.comp_apply]
      rw [toPair12_ofPair12]; rfl
    refine ⟨?_, ?_, ?_, ?_⟩
    · change L1 (bandSolveWeighted hS hlamf hN h se B v₀ gw s) = _
      dsimp only [bandSolveWeighted, pairSolveWeighted]
      rw [map_add, map_add, map_smul, ← ContinuousLinearMap.intervalIntegral_comp_comm L1 hint_F,
        ← ContinuousLinearMap.intervalIntegral_comp_comm L1 hint_B]
      simp only [smul_apply, map_smul, hL1_F, hL1_B]; rfl
    · change L2 (bandSolveWeighted hS hlamf hN h se B v₀ gw s) = _
      dsimp only [bandSolveWeighted, pairSolveWeighted]
      rw [map_add, map_add, map_smul, ← ContinuousLinearMap.intervalIntegral_comp_comm L2 hint_F,
        ← ContinuousLinearMap.intervalIntegral_comp_comm L2 hint_B]
      simp only [smul_apply, map_smul, hL2_F, hL2_B]; rfl
    · change L1 (bandSolveAdj hS hlamf hN h se B gw) = _
      dsimp only [bandSolveAdj, pairSolveAdj]
      rw [← ContinuousLinearMap.intervalIntegral_comp_comm L1 hint_A]
      simp only [smul_apply, map_smul, hL1_B]; rfl
    · change L2 (bandSolveAdj hS hlamf hN h se B gw) = _
      dsimp only [bandSolveAdj, pairSolveAdj]
      rw [← ContinuousLinearMap.intervalIntegral_comp_comm L2 hint_A]
      simp only [smul_apply, map_smul, hL2_B]; rfl
  · intro hn0
    constructor
    · change evalN (bandSolveWeighted hS hlamf hN h se B v₀ gw s) = _
      rw [heval_w]
      unfold modeKernelFwd modeKernelBwd
      simp [hn0]
    · change evalN (bandSolveAdj hS hlamf hN h se B gw) = _
      rw [heval_a]
      unfold modeKernelBwd
      simp [hn0]

/-- **Sharp uniform-in-`N` weighted norm bound for `bandSolveWeighted` and `bandSolveAdj`:**
if EVERY mode `n ∈ B` has weighted kernel cost `≤ K_F` (forward) and `≤ K_B` (backward), then
for every `s ∈ Icc se 0` (`S_len = -se > 0`):
- `‖bandSolveWeighted ... s‖ ≤ K_F * ‖v₀‖ + (K_F + K_B) * S_len * M_g`,
- `‖bandSolveAdj ...‖ ≤ K_B * S_len * M_g`!
Proved directly via Minkowski's integral inequality (`norm_integral_le_integral_norm`) in `ModeVec S.P B`! -/
theorem bandSolveWeighted_norm_le {S : Shear} {c C : ℝ} (hS : GoodShear S c C) {lamf : ℝ} (hlamf : 0 < lamf)
    {N : ℕ} (hN : 1 ≤ N) {h se K_F K_B M_g : ℝ} (hse : se ≤ 0) (hKF : 0 ≤ K_F) (hKB : 0 ≤ K_B)
    (hMg : 0 ≤ M_g) (B : Finset ℕ) (v₀ : ModeVec S.P B) (gw : ℝ → ModeVec S.P B)
    (_hgw_meas : AEStronglyMeasurable gw (volume.restrict (Icc se 0)))
    (hgw_bd : ∀ᵐ τ ∂(volume.restrict (Icc se 0)), ‖gw τ‖ ≤ M_g)
    (hF_bd : ∀ n ∈ B, ∀ dt : ℝ, 0 ≤ dt → dt ≤ -se →
      exp (-h * dt) * ‖modeKernelFwd hS hlamf hN h n dt‖ ≤ K_F)
    (hB_bd : ∀ n ∈ B, ∀ dt : ℝ, se ≤ dt → dt ≤ 0 →
      exp (-h * dt) * ‖modeKernelBwd hS hlamf hN h n dt‖ ≤ K_B) :
    (∀ s ∈ Icc se 0, ‖bandSolveWeighted hS hlamf hN h se B v₀ gw s‖ ≤
      K_F * ‖v₀‖ + (K_F + K_B) * (-se) * M_g) ∧
    ‖bandSolveAdj hS hlamf hN h se B gw‖ ≤ K_B * (-se) * M_g := by
  have hse_mem : se ∈ Icc se 0 := ⟨le_rfl, hse⟩
  have h0_mem : (0 : ℝ) ∈ Icc se 0 := ⟨hse, le_rfl⟩
  have hKF_op : ∀ dt : ℝ, 0 ≤ dt → dt ≤ -se →
      ‖exp (-h * dt) • bandKernelFwd hS hlamf hN h B dt‖ ≤ K_F := fun dt h0 hSlen => by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (exp_pos _)]
    have hK_le := (bandKernel_opNorm_le hS hlamf hN h B dt (exp (h * dt) * K_F) (by positivity)).1
      fun n hn => by
        have h1 := hF_bd n hn dt h0 hSlen
        have h2 := mul_le_mul_of_nonneg_left h1 (exp_pos (h * dt)).le
        rwa [← mul_assoc, ← exp_add, neg_mul, add_neg_cancel, exp_zero, one_mul] at h2
    calc exp (-h * dt) * ‖bandKernelFwd hS hlamf hN h B dt‖
        ≤ exp (-h * dt) * (exp (h * dt) * K_F) := mul_le_mul_of_nonneg_left hK_le (exp_pos _).le
      _ = (exp (-h * dt) * exp (h * dt)) * K_F := by ring
      _ = K_F := by rw [← exp_add, neg_mul, neg_add_cancel, exp_zero, one_mul]
  have hKB_op : ∀ dt : ℝ, se ≤ dt → dt ≤ 0 →
      ‖exp (-h * dt) • bandKernelBwd hS hlamf hN h B dt‖ ≤ K_B := fun dt hSlen h0 => by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (exp_pos _)]
    have hK_le := (bandKernel_opNorm_le hS hlamf hN h B dt (exp (h * dt) * K_B) (by positivity)).2
      fun n hn => by
        have h1 := hB_bd n hn dt hSlen h0
        have h2 := mul_le_mul_of_nonneg_left h1 (exp_pos (h * dt)).le
        rwa [← mul_assoc, ← exp_add, neg_mul, add_neg_cancel, exp_zero, one_mul] at h2
    calc exp (-h * dt) * ‖bandKernelBwd hS hlamf hN h B dt‖
        ≤ exp (-h * dt) * (exp (h * dt) * K_B) := mul_le_mul_of_nonneg_left hK_le (exp_pos _).le
      _ = (exp (-h * dt) * exp (h * dt)) * K_B := by ring
      _ = K_B := by rw [← exp_add, neg_mul, neg_add_cancel, exp_zero, one_mul]
  -- Helper: norm of `∫ τ in p..q, (exp(-h*(s-τ)) • K (s-τ)) (gw τ)` bounded by `K_bd * (q - p) * M_g`
  have hint_norm : ∀ (K : ℝ → ModeVec S.P B →L[ℝ] ModeVec S.P B) (s p q K_bd : ℝ),
      p ≤ q → p ∈ Icc se 0 → q ∈ Icc se 0 → 0 ≤ K_bd →
      (∀ τ ∈ Ioc p q, ‖exp (-h * (s - τ)) • K (s - τ)‖ ≤ K_bd) →
      ‖∫ τ in p..q, (exp (-h * (s - τ)) • K (s - τ)) (gw τ)‖ ≤ K_bd * (q - p) * M_g := fun K s p q K_bd hpq hp hq hKbd hKop => by
    have hsub : Ioc p q ⊆ Icc se 0 := Ioc_subset_Icc_self.trans (Icc_subset_Icc hp.1 hq.2)
    have hae : ∀ᵐ τ ∂volume, τ ∈ Ioc p q → ‖(exp (-h * (s - τ)) • K (s - τ)) (gw τ)‖ ≤ K_bd * M_g := by
      have h1 := (ae_restrict_iff' measurableSet_Ioc).1 (ae_mono (Measure.restrict_mono hsub le_rfl) hgw_bd)
      filter_upwards [h1] with τ hτ hm
      calc ‖(exp (-h * (s - τ)) • K (s - τ)) (gw τ)‖
          ≤ ‖exp (-h * (s - τ)) • K (s - τ)‖ * ‖gw τ‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ K_bd * M_g := mul_le_mul (hKop τ hm) (hτ hm) (norm_nonneg _) hKbd
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const_ae (a := p) (b := q) (C := K_bd * M_g)
      (by rwa [uIoc_of_le hpq])
    rw [abs_of_nonneg (sub_nonneg.2 hpq)] at hle
    exact hle.trans_eq (by ring)
  constructor
  · intro s hs
    have h0 : ‖exp (-h * (s - se)) • bandKernelFwd hS hlamf hN h B (s - se) v₀‖ ≤ K_F * ‖v₀‖ := by
      have h1 : ‖(exp (-h * (s - se)) • bandKernelFwd hS hlamf hN h B (s - se)) v₀‖ ≤
          ‖exp (-h * (s - se)) • bandKernelFwd hS hlamf hN h B (s - se)‖ * ‖v₀‖ :=
        ContinuousLinearMap.le_opNorm _ _
      exact h1.trans (mul_le_mul_of_nonneg_right (hKF_op (s - se) (by linarith [hs.1]) (by linarith [hs.2])) (norm_nonneg _))
    have h1 : ‖∫ τ in se..s, (exp (-h * (s - τ)) • bandKernelFwd hS hlamf hN h B (s - τ)) (gw τ)‖ ≤
        K_F * (s - se) * M_g :=
      hint_norm (bandKernelFwd hS hlamf hN h B) s se s K_F hs.1 hse_mem hs hKF
        fun τ hτ => hKF_op (s - τ) (by linarith [hτ.2]) (by linarith [hτ.1, hs.2])
    have h2 : ‖∫ τ in s..0, (exp (-h * (s - τ)) • bandKernelBwd hS hlamf hN h B (s - τ)) (gw τ)‖ ≤
        K_B * (0 - s) * M_g :=
      hint_norm (bandKernelBwd hS hlamf hN h B) s s 0 K_B hs.2 hs h0_mem hKB
        fun τ hτ => hKB_op (s - τ) (by linarith [hs.1, hτ.2]) (by linarith [hτ.1])
    have h1' : K_F * (s - se) * M_g ≤ K_F * (-se) * M_g := by
      have : s - se ≤ -se := by linarith [hs.2]
      gcongr
    have h2' : K_B * (0 - s) * M_g ≤ K_B * (-se) * M_g := by
      have : 0 - s ≤ -se := by linarith [hs.1]
      gcongr
    dsimp only [bandSolveWeighted]
    calc _ ≤ ‖exp (-h * (s - se)) • bandKernelFwd hS hlamf hN h B (s - se) v₀‖ +
          ‖∫ τ in se..s, (exp (-h * (s - τ)) • bandKernelFwd hS hlamf hN h B (s - τ)) (gw τ)‖ +
          ‖∫ τ in s..0, (exp (-h * (s - τ)) • bandKernelBwd hS hlamf hN h B (s - τ)) (gw τ)‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ K_F * ‖v₀‖ + K_F * (-se) * M_g + K_B * (-se) * M_g := by linarith
      _ = K_F * ‖v₀‖ + (K_F + K_B) * (-se) * M_g := by ring
  · dsimp only [bandSolveAdj]
    have h := hint_norm (bandKernelBwd hS hlamf hN h B) se se 0 K_B hse hse_mem h0_mem hKB
      fun τ hτ => hKB_op (se - τ) (by linarith [hτ.2]) (by linarith [hτ.1])
    simpa [zero_sub] using h

/-- Continuity of `bandSolveWeighted ... 0 gw` on `Icc se 0` for any `L^∞` forcing `gw`. -/
lemma bandSolveWeighted_continuousOn {S : Shear} {c C : ℝ} (hS : GoodShear S c C) {lamf : ℝ} (hlamf : 0 < lamf)
    {N : ℕ} (hN : 1 ≤ N) {h se : ℝ} (hse : se ≤ 0) (B : Finset ℕ)
    (gw : Lp (ModeVec S.P B) ∞ (volume.restrict (Icc se 0))) :
    ContinuousOn (bandSolveWeighted hS hlamf hN h se B 0 (gw : ℝ → ModeVec S.P B)) (Icc se 0) := by
  let μ := volume.restrict (Icc se 0)
  rw [continuousOn_iff_continuous_domRestrict]
  refine (PiLp.continuous_toLp 2 (fun _ : B => ModeH S.P)).comp (continuous_pi fun n => ?_)
  have h0n : ((0 : ModeVec S.P B).ofLp n) = 0 := rfl
  by_cases hn : n.1 = 0
  · -- Mode `0`: `s ↦ ∫_{se}^s exp(-h*(s-τ)) • (gw τ).ofLp n`
    have heq : (fun s : Icc se 0 => (bandSolveWeighted hS hlamf hN h se B 0 (gw : ℝ → ModeVec S.P B) s).ofLp n) =
        fun s : Icc se 0 => exp (-h * (s : ℝ)) • ∫ τ in se..(s : ℝ), exp (h * τ) • ((gw : ℝ → ModeVec S.P B) τ).ofLp n := by
      ext ⟨s, hs⟩
      have hc := ((bandSolveWeighted_coord hS hlamf hN (h := h) hse (norm_nonneg gw) B 0 (gw : ℝ → ModeVec S.P B)
        (Lp.aestronglyMeasurable gw) (Lp_top_ae_norm_le gw) s hs n).2 hn).1
      rw [hc, h0n, smul_zero, zero_add, ← intervalIntegral.integral_smul]
      refine intervalIntegral.integral_congr fun τ _ => ?_
      rw [smul_smul, ← exp_add]; congr 2; ring
    change Continuous (fun s : Icc se 0 => (bandSolveWeighted hS hlamf hN h se B 0 (gw : ℝ → ModeVec S.P B) s).ofLp n)
    rw [heq]
    have hint_0 : IntervalIntegrable (fun τ => exp (h * τ) • ((gw : ℝ → ModeVec S.P B) τ).ofLp n) volume se 0 := by
      have hce : Continuous (fun τ : ℝ => exp (h * τ)) := continuous_exp.comp (continuous_const.mul continuous_id)
      obtain ⟨Me, hMe⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc se 0) hce.continuousOn
      let evalN : ModeVec S.P B →L[ℝ] ModeH S.P := PiLp.proj 2 (fun _ : B => ModeH S.P) n
      have hm : AEStronglyMeasurable (fun τ => exp (h * τ) • ((gw : ℝ → ModeVec S.P B) τ).ofLp n) μ :=
        hce.aestronglyMeasurable.smul (evalN.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable gw))
      have hint : IntegrableOn (fun τ => exp (h * τ) • ((gw : ℝ → ModeVec S.P B) τ).ofLp n) (Icc se 0) volume := by
        refine (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne) (C := max Me 0 * ‖gw‖)).mono' hm ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc, Lp_top_ae_norm_le gw] with τ hτ hbd
        rw [norm_smul]
        have hpn : ‖((gw : ℝ → ModeVec S.P B) τ).ofLp n‖ ≤ ‖(gw : ℝ → ModeVec S.P B) τ‖ :=
          PiLp.norm_apply_le _ n
        exact mul_le_mul ((hMe τ hτ).trans (le_max_left _ _)) (hpn.trans hbd) (norm_nonneg _) (le_max_right _ _)
      exact (hint.mono_set (by rw [uIcc_of_le hse])).intervalIntegrable
    have hprim := intervalIntegral.continuousOn_primitive_interval'
      (f := fun τ => exp (h * τ) • ((gw : ℝ → ModeVec S.P B) τ).ofLp n) (a := se) (b₁ := se) (b₂ := 0)
      hint_0 (by rw [uIcc_of_le hse]; exact ⟨le_rfl, hse⟩)
    rw [uIcc_of_le hse] at hprim
    exact ((continuous_exp.comp (continuous_const.mul continuous_subtypeVal)).smul hprim.domRestrict)
  · -- Mode `n ≠ 0`: continuous via `ofPair12CLM` + `pairSolveWeighted_props`!
    have hκ : 0 < lamf * (n.1 : ℝ) / (N : ℝ) := by
      have : (0 : ℝ) < (n.1 : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
      have : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (by omega)
      positivity
    let evalN : ModeVec S.P B →L[ℝ] ModeH S.P := PiLp.proj 2 (fun _ : B => ModeH S.P) n
    let p1 : WithLp 2 (PairH S.P × PairH S.P) →L[ℝ] PairH S.P :=
      LinearMap.mkContinuous { toFun := fun pp => pp.ofLp.1, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } 1
        fun pp => by
          rw [one_mul]; change ‖pp.ofLp.1‖ ≤ ‖pp‖; have hsq := withLp_prod_norm_sq pp
          exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by nlinarith [sq_nonneg ‖pp.ofLp.2‖])
    let p2 : WithLp 2 (PairH S.P × PairH S.P) →L[ℝ] PairH S.P :=
      LinearMap.mkContinuous { toFun := fun pp => pp.ofLp.2, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } 1
        fun pp => by
          rw [one_mul]; change ‖pp.ofLp.2‖ ≤ ‖pp‖; have hsq := withLp_prod_norm_sq pp
          exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by nlinarith [sq_nonneg ‖pp.ofLp.1‖])
    have hc1 := (pairSolveWeighted_props hS hκ (h := h) hse (norm_nonneg gw) 0
      (fun τ => (toPair12CLM hS.strip (((gw : ℝ → ModeVec S.P B) τ).ofLp n)).ofLp.1)
      ((p1.comp ((toPair12CLM hS.strip).comp evalN)).continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable gw))
      ((Lp_top_ae_norm_le gw).mono fun τ hτ => by
        have h1 : ‖(toPair12CLM hS.strip (((gw : ℝ → ModeVec S.P B) τ).ofLp n)).ofLp.1‖ ≤
            ‖toPair12CLM hS.strip (((gw : ℝ → ModeVec S.P B) τ).ofLp n)‖ := by
          have hsq := withLp_prod_norm_sq (toPair12CLM hS.strip (((gw : ℝ → ModeVec S.P B) τ).ofLp n))
          exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by nlinarith [sq_nonneg ‖(toPair12CLM hS.strip (((gw : ℝ → ModeVec S.P B) τ).ofLp n)).ofLp.2‖])
        rw [toPair12_norm_eq] at h1
        exact h1.trans ((PiLp.norm_apply_le _ n).trans hτ))
      (fun _ _ => map_zero _)).1
    have hc2 := (pairSolveWeighted_props hS hκ (h := h) hse (norm_nonneg gw) 0
      (fun τ => (toPair12CLM hS.strip (((gw : ℝ → ModeVec S.P B) τ).ofLp n)).ofLp.2)
      ((p2.comp ((toPair12CLM hS.strip).comp evalN)).continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable gw))
      ((Lp_top_ae_norm_le gw).mono fun τ hτ => by
        have h1 : ‖(toPair12CLM hS.strip (((gw : ℝ → ModeVec S.P B) τ).ofLp n)).ofLp.2‖ ≤
            ‖toPair12CLM hS.strip (((gw : ℝ → ModeVec S.P B) τ).ofLp n)‖ := by
          have hsq := withLp_prod_norm_sq (toPair12CLM hS.strip (((gw : ℝ → ModeVec S.P B) τ).ofLp n))
          exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by nlinarith [sq_nonneg ‖(toPair12CLM hS.strip (((gw : ℝ → ModeVec S.P B) τ).ofLp n)).ofLp.1‖])
        rw [toPair12_norm_eq] at h1
        exact h1.trans ((PiLp.norm_apply_le _ n).trans hτ))
      (fun _ _ => map_zero _)).1
    have heq : (fun s : Icc se 0 => (bandSolveWeighted hS hlamf hN h se B 0 (gw : ℝ → ModeVec S.P B) s).ofLp n) =
        fun s : Icc se 0 => ofPair12CLM hS.strip (WithLp.toLp 2
          (pairSolveWeighted hS hκ h se 0 (fun τ => (toPair12CLM hS.strip (((gw : ℝ → ModeVec S.P B) τ).ofLp n)).ofLp.1) s,
           pairSolveWeighted hS hκ h se 0 (fun τ => (toPair12CLM hS.strip (((gw : ℝ → ModeVec S.P B) τ).ofLp n)).ofLp.2) s)) := by
      ext ⟨s, hs⟩
      have hco := (bandSolveWeighted_coord hS hlamf hN (h := h) hse (norm_nonneg gw) B 0 (gw : ℝ → ModeVec S.P B)
        (Lp.aestronglyMeasurable gw) (Lp_top_ae_norm_le gw) s hs n).1 hn
      rw [h0n, map_zero] at hco
      rw [← ofPair12_toPair12 hS.strip ((bandSolveWeighted hS hlamf hN h se B 0 (gw : ℝ → ModeVec S.P B) s).ofLp n)]
      congr 1; apply WithLp.ofLp_injective; apply Prod.ext
      · exact hco.1
      · exact hco.2.1
    change Continuous (fun s : Icc se 0 => (bandSolveWeighted hS hlamf hN h se B 0 (gw : ℝ → ModeVec S.P B) s).ofLp n)
    rw [heq]
    exact (ofPair12CLM hS.strip).continuous.comp
      (continuous_withLp_toLp_prod.comp (hc1.domRestrict.prodMk hc2.domRestrict))

/-- **CLM version of the inhomogeneous band solver on `Lp (ModeVec S.P B) ∞ (volume.restrict (Icc se 0))`:**
maps `gw ∈ L^∞(Icc se 0, ModeVec S.P B)` to the continuous solution `bandSolveWeighted ... 0 gw`
embedded into `L^∞(Icc se 0, ModeVec S.P B)`, with sharp uniform-in-`N` operator norm
`‖bandSolveCLM‖ ≤ (K_F + K_B) * (-se)`! -/
def bandSolveCLM {S : Shear} {c C : ℝ} (hS : GoodShear S c C) {lamf : ℝ} (hlamf : 0 < lamf)
    {N : ℕ} (hN : 1 ≤ N) {h se K_F K_B : ℝ} (hse : se ≤ 0) (hKF : 0 ≤ K_F) (hKB : 0 ≤ K_B)
    (B : Finset ℕ)
    (hF_bd : ∀ n ∈ B, ∀ dt : ℝ, 0 ≤ dt → dt ≤ -se →
      exp (-h * dt) * ‖modeKernelFwd hS hlamf hN h n dt‖ ≤ K_F)
    (hB_bd : ∀ n ∈ B, ∀ dt : ℝ, se ≤ dt → dt ≤ 0 →
      exp (-h * dt) * ‖modeKernelBwd hS hlamf hN h n dt‖ ≤ K_B) :
    Lp (ModeVec S.P B) ∞ (volume.restrict (Icc se 0)) →L[ℝ]
      Lp (ModeVec S.P B) ∞ (volume.restrict (Icc se 0)) :=
  haveI : IsFiniteMeasure (volume.restrict (Icc se 0)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact isCompact_Icc.measure_lt_top⟩
  have hmem : ∀ gw : Lp (ModeVec S.P B) ∞ (volume.restrict (Icc se 0)),
      MemLp (bandSolveWeighted hS hlamf hN h se B 0 (gw : ℝ → ModeVec S.P B)) ∞ (volume.restrict (Icc se 0)) := fun gw =>
    memLp_top_of_bound ((bandSolveWeighted_continuousOn hS hlamf hN hse B gw).aestronglyMeasurable measurableSet_Icc)
      ((K_F + K_B) * (-se) * ‖gw‖)
      (by
        filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
        have h1 := (bandSolveWeighted_norm_le hS hlamf hN hse hKF hKB (norm_nonneg gw) B 0
          (gw : ℝ → ModeVec S.P B) (Lp.aestronglyMeasurable gw) (Lp_top_ae_norm_le gw) hF_bd hB_bd).1 s hs
        simpa [norm_zero, mul_zero, zero_add] using h1)
  have hint_ker' : ∀ (gw : Lp (ModeVec S.P B) ∞ (volume.restrict (Icc se 0)))
      (K : ℝ → ModeVec S.P B →L[ℝ] ModeVec S.P B) (s p q : ℝ),
      Continuous K → p ∈ Icc se 0 → q ∈ Icc se 0 →
      IntervalIntegrable (fun τ => (exp (-h * (s - τ)) • K (s - τ)) ((gw : ℝ → ModeVec S.P B) τ)) volume p q :=
    fun gw K s p q hKc hp hq => by
      have hc : Continuous (fun τ : ℝ => exp (-h * (s - τ)) • K (s - τ)) :=
        (continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))).smul
          (hKc.comp (continuous_const.sub continuous_id))
      obtain ⟨MK, hMK⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc se 0) hc.continuousOn
      have hm : AEStronglyMeasurable (fun τ => (exp (-h * (s - τ)) • K (s - τ)) ((gw : ℝ → ModeVec S.P B) τ))
          (volume.restrict (Icc se 0)) :=
        clm_cont_apply_aestronglyMeasurable hc (Lp.aestronglyMeasurable gw)
      have hint : IntegrableOn (fun τ => (exp (-h * (s - τ)) • K (s - τ)) ((gw : ℝ → ModeVec S.P B) τ)) (Icc se 0) volume := by
        refine (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne) (C := max MK 0 * ‖gw‖)).mono' hm ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc, Lp_top_ae_norm_le gw] with τ hτ hbd
        calc ‖(exp (-h * (s - τ)) • K (s - τ)) ((gw : ℝ → ModeVec S.P B) τ)‖
            ≤ ‖exp (-h * (s - τ)) • K (s - τ)‖ * ‖(gw : ℝ → ModeVec S.P B) τ‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ max MK 0 * ‖gw‖ := mul_le_mul ((hMK τ hτ).trans (le_max_left _ _)) hbd (norm_nonneg _) (le_max_right _ _)
      exact (hint.mono_set (uIcc_subset_Icc hp hq)).intervalIntegrable
  LinearMap.mkContinuous
    { toFun := fun gw => (hmem gw).toLp _
      map_add' := fun g₁ g₂ => by
        refine Lp.ext ?_
        obtain ⟨hcF, hcB⟩ := continuous_bandKernel hS hlamf hN h B
        filter_upwards [MemLp.coeFn_toLp (hmem (g₁ + g₂)),
          Lp.coeFn_add ((hmem g₁).toLp _) ((hmem g₂).toLp _),
          MemLp.coeFn_toLp (hmem g₁), MemLp.coeFn_toLp (hmem g₂),
          ae_restrict_mem measurableSet_Icc] with s h1 h2 h3 h4 hs
        rw [h1, h2, Pi.add_apply, h3, h4]
        dsimp only [bandSolveWeighted]
        simp only [map_zero, smul_zero, zero_add]
        have hae := Lp.coeFn_add g₁ g₂
        have hF_congr : (∫ τ in se..s, (exp (-h * (s - τ)) • bandKernelFwd hS hlamf hN h B (s - τ))
              ((g₁ + g₂ : Lp (ModeVec S.P B) ∞ (volume.restrict (Icc se 0))) τ)) =
            (∫ τ in se..s, (exp (-h * (s - τ)) • bandKernelFwd hS hlamf hN h B (s - τ)) ((g₁ : ℝ → ModeVec S.P B) τ)) +
            (∫ τ in se..s, (exp (-h * (s - τ)) • bandKernelFwd hS hlamf hN h B (s - τ)) ((g₂ : ℝ → ModeVec S.P B) τ)) := by
          rw [← intervalIntegral.integral_add (hint_ker' g₁ _ s se s hcF ⟨le_rfl, hse⟩ hs)
            (hint_ker' g₂ _ s se s hcF ⟨le_rfl, hse⟩ hs)]
          have hsub : uIoc se s ⊆ Icc se 0 := uIoc_subset_uIcc.trans (uIcc_subset_Icc ⟨le_rfl, hse⟩ hs)
          exact intervalIntegral.integral_congr_ae
            (((ae_restrict_iff' measurableSet_uIoc).1 (ae_mono (Measure.restrict_mono hsub le_rfl) hae)).mono
              fun τ hτ hm => by rw [hτ hm, Pi.add_apply, map_add])
        have hB_congr : (∫ τ in s..0, (exp (-h * (s - τ)) • bandKernelBwd hS hlamf hN h B (s - τ))
              ((g₁ + g₂ : Lp (ModeVec S.P B) ∞ (volume.restrict (Icc se 0))) τ)) =
            (∫ τ in s..0, (exp (-h * (s - τ)) • bandKernelBwd hS hlamf hN h B (s - τ)) ((g₁ : ℝ → ModeVec S.P B) τ)) +
            (∫ τ in s..0, (exp (-h * (s - τ)) • bandKernelBwd hS hlamf hN h B (s - τ)) ((g₂ : ℝ → ModeVec S.P B) τ)) := by
          rw [← intervalIntegral.integral_add (hint_ker' g₁ _ s s 0 hcB hs ⟨hse, le_rfl⟩)
            (hint_ker' g₂ _ s s 0 hcB hs ⟨hse, le_rfl⟩)]
          have hsub : uIoc s 0 ⊆ Icc se 0 := uIoc_subset_uIcc.trans (uIcc_subset_Icc hs ⟨hse, le_rfl⟩)
          exact intervalIntegral.integral_congr_ae
            (((ae_restrict_iff' measurableSet_uIoc).1 (ae_mono (Measure.restrict_mono hsub le_rfl) hae)).mono
              fun τ hτ hm => by rw [hτ hm, Pi.add_apply, map_add])
        rw [hF_congr, hB_congr]; abel
      map_smul' := fun r g₁ => by
        refine Lp.ext ?_
        filter_upwards [MemLp.coeFn_toLp (hmem (r • g₁)),
          Lp.coeFn_smul r ((hmem g₁).toLp _), MemLp.coeFn_toLp (hmem g₁),
          ae_restrict_mem measurableSet_Icc] with s h1 h2 h3 hs
        rw [h1, RingHom.id_apply, h2, Pi.smul_apply, h3]
        dsimp only [bandSolveWeighted]
        simp only [map_zero, smul_zero, zero_add]
        have hae := Lp.coeFn_smul r g₁
        have hF_congr : (∫ τ in se..s, (exp (-h * (s - τ)) • bandKernelFwd hS hlamf hN h B (s - τ))
              ((r • g₁ : Lp (ModeVec S.P B) ∞ (volume.restrict (Icc se 0))) τ)) =
            r • ∫ τ in se..s, (exp (-h * (s - τ)) • bandKernelFwd hS hlamf hN h B (s - τ)) ((g₁ : ℝ → ModeVec S.P B) τ) := by
          rw [← intervalIntegral.integral_smul]
          have hsub : uIoc se s ⊆ Icc se 0 := uIoc_subset_uIcc.trans (uIcc_subset_Icc ⟨le_rfl, hse⟩ hs)
          exact intervalIntegral.integral_congr_ae
            (((ae_restrict_iff' measurableSet_uIoc).1 (ae_mono (Measure.restrict_mono hsub le_rfl) hae)).mono
              fun τ hτ hm => by rw [hτ hm, Pi.smul_apply, map_smul])
        have hB_congr : (∫ τ in s..0, (exp (-h * (s - τ)) • bandKernelBwd hS hlamf hN h B (s - τ))
              ((r • g₁ : Lp (ModeVec S.P B) ∞ (volume.restrict (Icc se 0))) τ)) =
            r • ∫ τ in s..0, (exp (-h * (s - τ)) • bandKernelBwd hS hlamf hN h B (s - τ)) ((g₁ : ℝ → ModeVec S.P B) τ) := by
          rw [← intervalIntegral.integral_smul]
          have hsub : uIoc s 0 ⊆ Icc se 0 := uIoc_subset_uIcc.trans (uIcc_subset_Icc hs ⟨hse, le_rfl⟩)
          exact intervalIntegral.integral_congr_ae
            (((ae_restrict_iff' measurableSet_uIoc).1 (ae_mono (Measure.restrict_mono hsub le_rfl) hae)).mono
              fun τ hτ hm => by rw [hτ hm, Pi.smul_apply, map_smul])
        rw [hF_congr, hB_congr, smul_add] }
    ((K_F + K_B) * (-se))
    (fun gw => by
      have hC_nn : 0 ≤ (K_F + K_B) * (-se) * ‖gw‖ :=
        mul_nonneg (mul_nonneg (add_nonneg hKF hKB) (by linarith)) (norm_nonneg gw)
      refine Lp_top_norm_le_of_ae hC_nn ?_
      filter_upwards [MemLp.coeFn_toLp (hmem gw), ae_restrict_mem measurableSet_Icc] with s hs_eq hs
      change ‖((hmem gw).toLp _ : ℝ → ModeVec S.P B) s‖ ≤ _
      rw [hs_eq]
      have h1 := (bandSolveWeighted_norm_le hS hlamf hN hse hKF hKB (norm_nonneg gw) B 0
        (gw : ℝ → ModeVec S.P B) (Lp.aestronglyMeasurable gw) (Lp_top_ae_norm_le gw) hF_bd hB_bd).1 s hs
      simpa [norm_zero, mul_zero, zero_add] using h1)

/-! ### Part 6: Master `𝒯`-band (`≤ K L^{24.5}`) and `𝒪`-band (`≤ K L^{18.5}`) frozen theorems -/

/-- **Master band-`𝒯` and band-`𝒪` frozen solver theorem (`sqg.tex` eq. `(e:twocosts)`):**
there exist `K_flat ≥ 1` and `L₀ ≥ 1` (depending only on `S`) such that for every `L ≥ L₀`,
`LevelOK lv`, `Tuned S lv.L lamf q Pv`, `N ≥ 1`, `μ = (lv.L ^ 12)⁻¹`, `h = lv.h lamf`, `se = lv.se lamf`:
1. On `T = bandTFinset N μ`:
   - `∀ n ∈ T`, forward weighted kernel `≤ K_flat * lv.L ^ 24.5 / (1 + lv.S lamf)` and backward `≤ lv.L ^ 24.5 / (1 + lv.S lamf)`,
   - Hence `bandSolveCLM` on `T` has operator norm `≤ K_flat * lv.L ^ 24.5` (uniformly in `N`),
   - And `‖bandSolveWeighted ... s‖ ≤ K_flat * lv.L ^ 24.5 * (‖v₀‖ + M_g)` and `‖bandSolveAdj‖ ≤ lv.L ^ 24.5 * M_g`!
2. On `O = bandOFinset N μ`:
   - `∀ n ∈ O`, forward weighted kernel `≤ K_flat * lv.L ^ 18.5 / (1 + lv.S lamf)` and backward `≤ lv.L ^ 18.5 / (1 + lv.S lamf)`,
   - Hence `bandSolveCLM` on `O` has operator norm `≤ K_flat * lv.L ^ 18.5` (uniformly in `N`),
   - And `‖bandSolveWeighted ... s‖ ≤ K_flat * lv.L ^ 18.5 * (‖v₀‖ + M_g)` and `‖bandSolveAdj‖ ≤ lv.L ^ 18.5 * M_g`! -/
theorem bandT_bandO_frozen_bounds {S : Shear} {c C : ℝ} (hS : GoodShear S c C) :
    ∃ K_flat L₀ : ℝ, 1 ≤ K_flat ∧ 2 ≤ L₀ ∧
      ∀ (lv : Level) (lamf : ℝ) (q Pv : ℝ → ℝ) (N : ℕ),
        L₀ ≤ lv.L → LevelOK lv → (hT : Tuned S lv.L lamf q Pv) → (hN : 1 ≤ N) →
        let μ : ℝ := (lv.L ^ 12)⁻¹
        let h : ℝ := lv.h lamf
        let se : ℝ := lv.se lamf
        let T : Finset ℕ := bandTFinset N μ
        let O : Finset ℕ := bandOFinset N μ
        0 < lamf ∧ 0 < h ∧ se < 0 ∧ 0 < μ ∧ μ < 1 / 4 ∧
        (∀ n ∈ T, ∀ dt : ℝ, 0 ≤ dt → dt ≤ -se →
          exp (-h * dt) * ‖modeKernelFwd hS (by have hlc : 0 < S.lamC := (blocks_crossing hS 0 le_rfl).1; linarith [hT.near] : 0 < lamf)
            hN h n dt‖ ≤ K_flat * lv.L ^ (24.5 : ℝ) / (1 + lv.S lamf)) ∧
        (∀ n ∈ T, ∀ dt : ℝ, se ≤ dt → dt ≤ 0 →
          exp (-h * dt) * ‖modeKernelBwd hS (by have hlc : 0 < S.lamC := (blocks_crossing hS 0 le_rfl).1; linarith [hT.near] : 0 < lamf)
            hN h n dt‖ ≤ lv.L ^ (24.5 : ℝ) / (1 + lv.S lamf)) ∧
        (∀ n ∈ O, ∀ dt : ℝ, 0 ≤ dt → dt ≤ -se →
          exp (-h * dt) * ‖modeKernelFwd hS (by have hlc : 0 < S.lamC := (blocks_crossing hS 0 le_rfl).1; linarith [hT.near] : 0 < lamf)
            hN h n dt‖ ≤ K_flat * lv.L ^ (18.5 : ℝ) / (1 + lv.S lamf)) ∧
        (∀ n ∈ O, ∀ dt : ℝ, se ≤ dt → dt ≤ 0 →
          exp (-h * dt) * ‖modeKernelBwd hS (by have hlc : 0 < S.lamC := (blocks_crossing hS 0 le_rfl).1; linarith [hT.near] : 0 < lamf)
            hN h n dt‖ ≤ lv.L ^ (18.5 : ℝ) / (1 + lv.S lamf)) := by
  have hlc : 0 < S.lamC := (blocks_crossing hS 0 le_rfl).1
  obtain ⟨C_c, hCc_pos, hCc⟩ := pairOpW_exp_comp_bound hS
  obtain ⟨_, C₁, L_gap, _, hC₁_pos, hL_gap, hgap⟩ := Terminal.tuned_gap hS
  obtain ⟨L_T, hLT, hBT⟩ := Terminal.bandT_frozen_mode_bound hS C₁ hC₁_pos
  obtain ⟨L_O, hLO, hBO⟩ := Terminal.bandO_frozen_mode_bound hS C₁ hC₁_pos
  obtain ⟨L_S, hLS, hSbd⟩ := Terminal.level_S_bound hS (0.5 : ℝ) (by norm_num)
  let K_flat : ℝ := 2 * C_c + 2
  let L₀ : ℝ := max 2 (max (max L_gap L_S) (max L_T L_O))
  refine ⟨K_flat, L₀, by dsimp only [K_flat]; linarith, le_max_left _ _, ?_⟩
  intro lv lamf q Pv N hL hLv hT hN μ h se T O
  have hL2 : 2 ≤ lv.L := (le_max_left _ _).trans hL
  have hL_gap_le : L_gap ≤ lv.L := ((le_max_left _ _).trans (le_max_left _ _) |>.trans (le_max_right _ _)).trans hL
  have hL_S_le : L_S ≤ lv.L := ((le_max_right _ _).trans (le_max_left _ _) |>.trans (le_max_right _ _)).trans hL
  have hL_T_le : L_T ≤ lv.L := ((le_max_left _ _).trans (le_max_right _ _) |>.trans (le_max_right _ _)).trans hL
  have hL_O_le : L_O ≤ lv.L := ((le_max_right _ _).trans (le_max_right _ _) |>.trans (le_max_right _ _)).trans hL
  have hLpos : 0 < lv.L := by linarith
  have hlamf_pos : 0 < lamf := by linarith [hT.near]
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (by omega)
  obtain ⟨hh_pos, hS_pos, _, _, hS_le_rpow⟩ := hSbd lv lamf q Pv hL_S_le hLv.Q_eq hT
  have hse_neg : se < 0 := by dsimp only [se, Level.se]; linarith
  have hneg_se : -se = lv.S lamf := by dsimp only [se, Level.se]; ring
  have hμ_pos : 0 < μ := by dsimp only [μ]; positivity
  have hμ_lt : μ < 1 / 4 := by
    dsimp only [μ]
    have h212 : (4 : ℝ) < lv.L ^ 12 := by
      have : (2 : ℝ) ^ 12 ≤ lv.L ^ 12 := pow_le_pow_left₀ (by norm_num) hL2 12
      norm_num at this; linarith
    rw [inv_eq_one_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have h1S_pos : 0 < 1 + lv.S lamf := by linarith
  have hgap_le : S.lamC - lamf ≤ C₁ * ((lv.L ^ 12)⁻¹) ^ 2 := (hgap lv.L lamf q Pv hL_gap_le hT).2.1
  -- Mode-by-mode proof helper for `n ≠ 0`
  have hmode_bound : ∀ (n : ℕ) (hn : n ≠ 0) (M_tot : ℝ), 0 ≤ M_tot →
      (h < S.sigma (lamf * (n : ℝ) / (N : ℝ)) 0 →
        ∃ z qk Pk, S.IsCritical (lamf * (n : ℝ) / (N : ℝ)) 0 z qk Pk ∧
          (S.projNorm z qk Pk + 1) * (1 + lv.S lamf) ≤ M_tot) →
      (S.sigma (lamf * (n : ℝ) / (N : ℝ)) 0 ≤ h →
        ∃ M : ℝ, 0 ≤ M ∧ M * (1 + lv.S lamf) ≤ M_tot ∧
          ∀ e f, S.IsPairSol (lamf * (n : ℝ) / (N : ℝ)) 0 e f → ∀ t, |t| ≤ lv.S lamf →
            S.pairNorm (e t) (f t) ≤ M * exp (|t| * S.sigma (lamf * (n : ℝ) / (N : ℝ)) 0) * S.pairNorm (e 0) (f 0)) →
      (∀ dt : ℝ, 0 ≤ dt → dt ≤ -se →
        exp (-h * dt) * ‖modeKernelFwd hS hlamf_pos hN h n dt‖ ≤ K_flat * M_tot / (1 + lv.S lamf)) ∧
      (∀ dt : ℝ, se ≤ dt → dt ≤ 0 →
        exp (-h * dt) * ‖modeKernelBwd hS hlamf_pos hN h n dt‖ ≤ M_tot / (1 + lv.S lamf)) := by
    intro n hn M_tot hMtot_nn hg hng
    have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
    have hκ : 0 < lamf * (n : ℝ) / (N : ℝ) := by positivity
    have hpk := pairKernel_weighted_norm_le hS hCc_pos hCc hκ hh_pos hS_pos (div_nonneg hMtot_nn h1S_pos.le)
      (fun hgt => by
        obtain ⟨z, qk, Pk, hcr, hbd⟩ := hg hgt
        exact ⟨z, qk, Pk, hcr, (le_div_iff₀ h1S_pos).2 hbd⟩)
      (fun hle => by
        obtain ⟨M, hM0, hMle, hev⟩ := hng hle
        exact ⟨M, hM0, (le_div_iff₀ h1S_pos).2 hMle, hev⟩)
    constructor
    · intro dt h0 hle
      have h1 := (modeKernel_opNorm_le hS hlamf_pos hN h n dt).1 hn |>.1
      have h2 := hpk.1 dt h0 (hneg_se ▸ hle)
      calc exp (-h * dt) * ‖modeKernelFwd hS hlamf_pos hN h n dt‖
          ≤ exp (-h * dt) * ‖pairKernelFwd hS hκ h dt‖ := mul_le_mul_of_nonneg_left h1 (exp_pos _).le
        _ ≤ (2 * C_c + 2) * (M_tot / (1 + lv.S lamf)) := h2
        _ = K_flat * M_tot / (1 + lv.S lamf) := by dsimp only [K_flat]; ring
    · intro dt hle h0
      have h1 := (modeKernel_opNorm_le hS hlamf_pos hN h n dt).1 hn |>.2
      have h2 := hpk.2 dt (by linarith [hneg_se]) h0
      exact (mul_le_mul_of_nonneg_left h1 (exp_pos _).le).trans h2
  refine ⟨hlamf_pos, hh_pos, hse_neg, hμ_pos, hμ_lt, ?_, ?_, ?_, ?_⟩
  · -- Band `𝒯` forward
    intro n hn dt h0 hle
    have hn0 : n ≠ 0 := fun h0' => zero_notMem_bandTFinset N μ (h0' ▸ hn)
    have hinT : Terminal.inBandT μ ((n : ℝ) / (N : ℝ)) := (mem_bandTFinset_iff hN hμ_lt n).1 hn
    have hbt := hBT lv lamf q Pv ((n : ℝ) / (N : ℝ)) hL_T_le hLv.Q_eq hT hgap_le hinT
    have hκ_eq : lamf * |(n : ℝ) / (N : ℝ)| = lamf * (n : ℝ) / (N : ℝ) := by
      rw [abs_of_nonneg (by positivity), mul_div_assoc]
    rw [hκ_eq] at hbt
    exact (hmode_bound n hn0 (lv.L ^ (24.5 : ℝ)) (by positivity)
      (fun hgt => by obtain ⟨z, qk, Pk, hcr, hbd, _⟩ := hbt.1 hgt; exact ⟨z, qk, Pk, hcr, hbd⟩)
      hbt.2).1 dt h0 hle
  · -- Band `𝒯` backward
    intro n hn dt hle h0
    have hn0 : n ≠ 0 := fun h0' => zero_notMem_bandTFinset N μ (h0' ▸ hn)
    have hinT : Terminal.inBandT μ ((n : ℝ) / (N : ℝ)) := (mem_bandTFinset_iff hN hμ_lt n).1 hn
    have hbt := hBT lv lamf q Pv ((n : ℝ) / (N : ℝ)) hL_T_le hLv.Q_eq hT hgap_le hinT
    have hκ_eq : lamf * |(n : ℝ) / (N : ℝ)| = lamf * (n : ℝ) / (N : ℝ) := by
      rw [abs_of_nonneg (by positivity), mul_div_assoc]
    rw [hκ_eq] at hbt
    exact (hmode_bound n hn0 (lv.L ^ (24.5 : ℝ)) (by positivity)
      (fun hgt => by obtain ⟨z, qk, Pk, hcr, hbd, _⟩ := hbt.1 hgt; exact ⟨z, qk, Pk, hcr, hbd⟩)
      hbt.2).2 dt hle h0
  · -- Band `𝒪` forward (handles both `n = 0` and `n ≠ 0`!)
    intro n hn dt h0 hle
    by_cases hn0 : n = 0
    · have h1 := ((modeKernel_opNorm_le hS hlamf_pos hN h n dt).2 hn0).1
      have hexp1 : exp (-h * dt) ≤ 1 := by rw [← exp_zero]; exact exp_le_exp.2 (by nlinarith)
      have h1S_le : 1 + lv.S lamf ≤ K_flat * lv.L ^ (18.5 : ℝ) := by
        have hL125 : lv.L ^ (12.5 : ℝ) ≤ lv.L ^ (18.5 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        have hL1 : 1 ≤ lv.L ^ (18.5 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
        have hS18 : lv.S lamf ≤ lv.L ^ (18.5 : ℝ) := (by convert hS_le_rpow using 2; norm_num : lv.S lamf ≤ lv.L ^ (12.5 : ℝ)).trans hL125
        dsimp only [K_flat]; nlinarith [hCc_pos]
      calc exp (-h * dt) * ‖modeKernelFwd hS hlamf_pos hN h n dt‖
          ≤ 1 * 1 := mul_le_mul hexp1 h1 (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
        _ ≤ K_flat * lv.L ^ (18.5 : ℝ) / (1 + lv.S lamf) := (one_le_div h1S_pos).2 h1S_le
    · have hinO : Terminal.inBandO μ ((n : ℝ) / (N : ℝ)) := bandOFinset_inBandO hN hn
      have hkne : (n : ℝ) / (N : ℝ) ≠ 0 := div_ne_zero (Nat.cast_ne_zero.2 hn0) hNpos.ne'
      have hbo := hBO lv lamf q Pv ((n : ℝ) / (N : ℝ)) hL_O_le hLv.Q_eq hT hgap_le hinO hkne
      have hκ_eq : lamf * |(n : ℝ) / (N : ℝ)| = lamf * (n : ℝ) / (N : ℝ) := by
        rw [abs_of_nonneg (by positivity), mul_div_assoc]
      rw [hκ_eq] at hbo
      exact (hmode_bound n hn0 (lv.L ^ (18.5 : ℝ)) (by positivity)
        (fun hgt => by obtain ⟨z, qk, Pk, hcr, hbd, _⟩ := hbo.1 hgt; exact ⟨z, qk, Pk, hcr, hbd⟩)
        hbo.2).1 dt h0 hle
  · -- Band `𝒪` backward
    intro n hn dt hle h0
    by_cases hn0 : n = 0
    · rw [((modeKernel_opNorm_le hS hlamf_pos hN h n dt).2 hn0).2, mul_zero]; positivity
    · have hinO : Terminal.inBandO μ ((n : ℝ) / (N : ℝ)) := bandOFinset_inBandO hN hn
      have hkne : (n : ℝ) / (N : ℝ) ≠ 0 := div_ne_zero (Nat.cast_ne_zero.2 hn0) hNpos.ne'
      have hbo := hBO lv lamf q Pv ((n : ℝ) / (N : ℝ)) hL_O_le hLv.Q_eq hT hgap_le hinO hkne
      have hκ_eq : lamf * |(n : ℝ) / (N : ℝ)| = lamf * (n : ℝ) / (N : ℝ) := by
        rw [abs_of_nonneg (by positivity), mul_div_assoc]
      rw [hκ_eq] at hbo
      exact (hmode_bound n hn0 (lv.L ^ (18.5 : ℝ)) (by positivity)
        (fun hgt => by obtain ⟨z, qk, Pk, hcr, hbd, _⟩ := hbo.1 hgt; exact ⟨z, qk, Pk, hcr, hbd⟩)
        hbo.2).2 dt hle h0

/-! ### Part 7: Exact algebraic bridge between `ProjEq` / `ranP` and `growCoordCLM` / `critVecPlus` -/

/-- For any `f` with cosine/sine coefficients `a, b ∈ L2E S.P.lo S.P.hi` and weighted mode
`cs = (sg φ a, sg φ b) ∈ ModeH S.P`:
`S.growRe κ a b = growCoordCLM hcr (toPair12 cs).2` and
`S.growIm κ a b = -(growCoordCLM hcr (toPair12 cs).1)`! -/
lemma growRe_growIm_eq_growCoord {S : Shear} {c C : ℝ} (hS : GoodShear S c C) {κ z : ℝ} {qk Pk : ℝ → ℝ}
    (hκ : 0 < κ) (hcr : S.IsCritical κ 0 z qk Pk) (a b : L2E S.P.lo S.P.hi)
    (ca sb : L2E S.P.lo S.P.hi)
    (hca : (ca : ℝ → ℝ) =ᵐ[volume.restrict S.P.E] fun y => Real.sign y * S.P.φ y * (a : ℝ → ℝ) y)
    (hsb : (sb : ℝ → ℝ) =ᵐ[volume.restrict S.P.E] fun y => Real.sign y * S.P.φ y * (b : ℝ → ℝ) y) :
    S.growRe κ (a : ℝ → ℝ) (b : ℝ → ℝ) =
      growCoordCLM hcr (toPair12CLM hS.strip (WithLp.toLp 2 (ca, sb))).ofLp.2 ∧
    S.growIm κ (a : ℝ → ℝ) (b : ℝ → ℝ) =
      -(growCoordCLM hcr (toPair12CLM hS.strip (WithLp.toLp 2 (ca, sb))).ofLp.1) := by
  have hlo := hS.strip.lo_pos
  have hle := hS.strip.lo_lt_hi.le
  have hsub : Icc S.P.lo S.P.hi ⊆ symE S.P.lo S.P.hi := by rw [symE_eq_union hlo]; exact subset_union_right
  -- Identify `evenPartCLM ca = evenSignL2CLM a`, `oddPartCLM ca = oddSignL2CLM a`, and similarly for `sb, b`!
  have hev_eq : ∀ (u w : L2E S.P.lo S.P.hi),
      ((w : ℝ → ℝ) =ᵐ[volume.restrict S.P.E] fun y => Real.sign y * S.P.φ y * (u : ℝ → ℝ) y) →
      evenPartCLM hlo hle w = evenSignL2CLM hS u ∧ oddPartCLM hlo hle w = oddSignL2CLM hS u := fun u w hw => by
    have hp := ae_mono (Measure.restrict_mono hsub le_rfl) hw
    have hn := ae_mono (Measure.restrict_mono hsub le_rfl) (measurePreserving_neg_symE'.quasiMeasurePreserving.ae hw)
    constructor
    · refine L2Eplus.ext ?_
      filter_upwards [evenPartCLM_coeFn hlo hle w, evenSignL2CLM_coeFn hS u, hp, hn,
        ae_restrict_mem measurableSet_Icc] with y h1 h2 h3 h4 hy
      rw [h1, h2, h3, h4, Real.sign_of_pos (lt_of_lt_of_le hlo hy.1),
        Real.sign_of_neg (by linarith [hy.1]), hS.strip.φ_even y]; ring
    · refine L2Eplus.ext ?_
      filter_upwards [oddPartCLM_coeFn hlo hle w, oddSignL2CLM_coeFn hS u, hp, hn,
        ae_restrict_mem measurableSet_Icc] with y h1 h2 h3 h4 hy
      rw [h1, h2, h3, h4, Real.sign_of_pos (lt_of_lt_of_le hlo hy.1),
        Real.sign_of_neg (by linarith [hy.1]), hS.strip.φ_even y]; ring
  obtain ⟨hev_a, hod_a⟩ := hev_eq a ca hca
  obtain ⟨hev_b, hod_b⟩ := hev_eq b sb hsb
  -- Transfer `S.zOf κ 0`, `S.qOf κ 0`, `S.pOf κ 0` to `z, qk, Pk` via `critical_unique`!
  have hex : ∃ z' q' P', S.IsCritical κ 0 z' q' P' := ⟨z, qk, Pk, hcr⟩
  have hcr_of : S.IsCritical κ 0 (S.zOf κ 0) (S.qOf κ 0) (S.pOf κ 0) := by
    unfold Shear.zOf Shear.qOf Shear.pOf
    simp only [hex, ↓reduceDIte]
    exact hex.choose_spec.choose_spec.choose_spec
  have huniq := critical_unique hS κ 0 hκ le_rfl hcr_of hcr
  have hae_abs : ∀ (f₁ f₂ : ℝ → ℝ), f₁ =ᵐ[volume.restrict S.P.Eplus] f₂ →
      ∀ᵐ y ∂(volume.restrict S.P.E), f₁ |y| = f₂ |y| := fun f₁ f₂ hf => by
    have hE_eq : S.P.E = Icc (-S.P.hi) (-S.P.lo) ∪ Icc S.P.lo S.P.hi := profile_E_eq_union hS.strip
    rw [hE_eq, ae_restrict_union_iff]
    constructor
    · filter_upwards [ae_restrict_mem measurableSet_Icc, measurePreserving_neg_Icc'.quasiMeasurePreserving.ae hf] with y hy hfy
      rw [abs_of_neg (by linarith [hy.2, hlo])]; exact hfy
    · filter_upwards [ae_restrict_mem measurableSet_Icc, hf] with y hy hfy
      rw [abs_of_pos (lt_of_lt_of_le hlo hy.1)]; exact hfy
  have hP_pair : ∀ u : L2E S.P.lo S.P.hi, S.pairP (S.pOf κ 0) (u : ℝ → ℝ) = ⟪critP hcr, evenSignL2CLM hS u⟫ := fun u => by
    have h1 := (pairP_pairQ_eq_inner hS (critP hcr) u).1
    rw [← h1]; unfold Shear.pairP
    refine integral_congr_ae ?_
    have hPae : S.pOf κ 0 =ᵐ[volume.restrict S.P.Eplus] ((critP hcr : L2Eplus S.P.lo S.P.hi) : ℝ → ℝ) := by
      filter_upwards [huniq.2.2, L2Eplus.coeFn_ofL2 hcr.P_L2] with y h1 h2; rw [h1, ← h2]; rfl
    filter_upwards [hae_abs _ _ hPae] with y hy
    rw [hy]
  have hQ_pair : ∀ u : L2E S.P.lo S.P.hi, S.pairQ (S.qOf κ 0) (u : ℝ → ℝ) = ⟪critQ hcr, oddSignL2CLM hS u⟫ := fun u => by
    have h1 := (pairP_pairQ_eq_inner hS (critQ hcr) u).2
    rw [← h1]; unfold Shear.pairQ
    refine integral_congr_ae ?_
    have hqae : S.qOf κ 0 =ᵐ[volume.restrict S.P.Eplus] ((critQ hcr : L2Eplus S.P.lo S.P.hi) : ℝ → ℝ) := by
      filter_upwards [huniq.2.1, L2Eplus.coeFn_ofL2 hcr.q_L2] with y h1 h2; rw [h1, ← h2]; rfl
    filter_upwards [hae_abs _ _ hqae] with y hy
    rw [hy]
  constructor
  · unfold Shear.growRe
    rw [huniq.1, hP_pair a, hQ_pair b]
    change (z / 2) * (⟪critP hcr, evenSignL2CLM hS a⟫ - ⟪critQ hcr, oddSignL2CLM hS b⟫) =
      (z / 2) * (⟪critP hcr, evenPartCLM hlo hle ca⟫ + ⟪critQ hcr, -(oddPartCLM hlo hle sb)⟫)
    rw [hev_a, hod_b, inner_neg_right]; ring
  · unfold Shear.growIm
    rw [huniq.1, hP_pair b, hQ_pair a]
    change -(z / 2) * (⟪critP hcr, evenSignL2CLM hS b⟫ + ⟪critQ hcr, oddSignL2CLM hS a⟫) =
      -((z / 2) * (⟪critP hcr, evenPartCLM hlo hle sb⟫ + ⟪critQ hcr, oddPartCLM hlo hle ca⟫))
    rw [hev_b, hod_a]; ring

end SQG.TermClose
