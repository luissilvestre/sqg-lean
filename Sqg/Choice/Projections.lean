/-
Hilbert-space `L²` projections onto the compact convex sets of Section 5.3:
* `exists_projM_proof` (`SQG.exists_projM`, `sqg.tex` line 876): 3-step continuous retraction
  onto `ErrHyp τ ρ lv`.
* `exists_projV_proof` (`SQG.exists_projV`, `sqg.tex` line 889): `L²(sqr ρ)` projection onto
  `GevreyAt ρ size CV d`, uniformly continuous from `C⁰(sqr ρ)` to every `Cᵏ(sqr ρ)`.
-/
import Sqg.Choice.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Function.L2Space

set_option maxSynthPendingDepth 3

open Real Set MeasureTheory Filter Topology
open scoped ContDiff

noncomputable section

namespace ChoiceAux

open SQG

/-! ### 1. General Hilbert-space nearest-point projection on a compact convex subset -/

/-- The nearest-point projection onto a nonempty complete convex subset of a real Hilbert space
exists, is the identity on the subset, and is `1`-Lipschitz. -/
private lemma exists_hilbert_proj {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {K : Set H} (hne : K.Nonempty) (hcomp : IsComplete K) (hconv : Convex ℝ K) :
    ∃ P : H → H,
      (∀ u, P u ∈ K) ∧
      (∀ u ∈ K, P u = u) ∧
      (∀ u v, ‖P u - P v‖ ≤ ‖u - v‖) := by
  have hex : ∀ u : H, ∃ v ∈ K, ‖u - v‖ = ⨅ w : K, ‖u - (w : H)‖ :=
    exists_norm_eq_iInf_of_complete_convex hne hcomp hconv
  choose P hPK hPinf using hex
  have hinner : ∀ u, ∀ w ∈ K, inner ℝ (u - P u) (w - P u) ≤ 0 := fun u =>
    (norm_eq_iInf_iff_real_inner_le_zero hconv (hPK u)).1 (hPinf u)
  have hlip : ∀ u v, ‖P u - P v‖ ≤ ‖u - v‖ := by
    intro u v
    have h1 : inner ℝ (u - P u) (P v - P u) ≤ 0 := hinner u (P v) (hPK v)
    have h2 : inner ℝ (v - P v) (P u - P v) ≤ 0 := hinner v (P u) (hPK u)
    have h3 : inner ℝ (P u - P v) (P u - P v) ≤ inner ℝ (u - v) (P u - P v) := by
      have hsub1 : inner ℝ (u - P u) (P u - P v) ≥ 0 := by
        have : P v - P u = -(P u - P v) := by abel
        rw [this, inner_neg_right] at h1; linarith
      have heq : inner ℝ (u - v) (P u - P v) - inner ℝ (P u - P v) (P u - P v) =
          inner ℝ (u - P u) (P u - P v) - inner ℝ (v - P v) (P u - P v) := by
        rw [← inner_sub_left, ← inner_sub_left]
        congr 1; abel
      linarith
    rw [real_inner_self_eq_norm_sq] at h3
    have hcs : inner ℝ (u - v) (P u - P v) ≤ ‖u - v‖ * ‖P u - P v‖ :=
      real_inner_le_norm (u - v) (P u - P v)
    have hle : ‖P u - P v‖ ^ 2 ≤ ‖u - v‖ * ‖P u - P v‖ := h3.trans hcs
    rcases eq_or_lt_of_le (norm_nonneg (P u - P v)) with h0 | hpos
    · rw [← h0]; exact norm_nonneg _
    · nlinarith
  have hid : ∀ u ∈ K, P u = u := by
    intro u hu
    have h1 : inner ℝ (u - P u) (u - P u) ≤ 0 := hinner u u hu
    rw [real_inner_self_eq_norm_sq] at h1
    have h0 : ‖u - P u‖ = 0 := by nlinarith [norm_nonneg (u - P u)]
    exact (sub_eq_zero.1 (norm_eq_zero.1 h0)).symm
  exact ⟨P, hPK, hid, hlip⟩

/-- `L²` norm squared of `toLp f - toLp g` equals the set integral of `‖f - g‖²`. -/
private lemma L2_norm_sub_sq {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {μ : Measure α} {f g : α → E}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ‖hf.toLp f - hg.toLp g‖ ^ 2 = ∫ x, ‖f x - g x‖ ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub (hf.toLp f) (hg.toLp g), hf.coeFn_toLp, hg.coeFn_toLp] with x hs h1 h2
  rw [hs, Pi.sub_apply, h1, h2, real_inner_self_eq_norm_sq]

/-- `MemLp` of a continuous function on a compact measurable set for `volume.restrict S`. -/
private lemma memLp_of_continuousOn_compact {α E : Type*} [MeasurableSpace α] [TopologicalSpace α]
    [OpensMeasurableSpace α] [NormedAddCommGroup E] [SecondCountableTopologyEither α E]
    {μ : Measure α} [IsFiniteMeasureOnCompacts μ]
    {S : Set α} (hS_comp : IsCompact S) (hS_meas : MeasurableSet S)
    {f : α → E} (hf : ContinuousOn f S) :
    MemLp f 2 (μ.restrict S) := by
  have : IsFiniteMeasure (μ.restrict S) := ⟨by simp [hS_comp.measure_lt_top]⟩
  obtain ⟨M, hM⟩ := hS_comp.exists_bound_of_continuousOn hf
  exact MemLp.of_bound (hf.aestronglyMeasurable hS_meas) M
    (by filter_upwards [ae_restrict_mem hS_meas] with x hx; exact hM x hx)

/-- Pointwise convergence along an ultrafilter of uniformly equicontinuous functions on a compact
metric space implies uniform convergence along the ultrafilter. -/
private lemma tendstoUniformly_of_ultrafilter_equicont {α E : Type*}
    [PseudoMetricSpace α] [NormedAddCommGroup E]
    {S : Set α} (hS : IsCompact S) {ι : Type*} {𝒰 : Filter ι}
    {f : ι → α → E} {g : α → E} {L : ℝ} (hL : 0 ≤ L)
    (hfL : ∀ᶠ n in 𝒰, ∀ x ∈ S, ∀ y ∈ S, ‖f n x - f n y‖ ≤ L * dist x y)
    (hgL : ∀ x ∈ S, ∀ y ∈ S, ‖g x - g y‖ ≤ L * dist x y)
    (hpt : ∀ x ∈ S, Tendsto (fun n => f n x) 𝒰 (𝓝 (g x))) :
    ∀ ε > 0, ∀ᶠ n in 𝒰, ∀ x ∈ S, ‖f n x - g x‖ ≤ ε := by
  intro ε hε
  set K : ℝ := L + 1
  have hK : 0 < K := by linarith
  set δ : ℝ := ε / (3 * K)
  have hδ : 0 < δ := by positivity
  obtain ⟨F, hFS, hcov⟩ := hS.elim_nhds_subcover (fun x => Metric.ball x δ)
    (fun x _ => Metric.ball_mem_nhds x hδ)
  have hfin : ∀ᶠ n in 𝒰, ∀ y ∈ F, ‖f n y - g y‖ < ε / 3 := by
    rw [eventually_all_finset]
    intro y hy
    have ht := (Metric.tendsto_nhds.1 (hpt y (hFS y hy))) (ε / 3) (by positivity)
    filter_upwards [ht] with n hn
    rwa [dist_eq_norm] at hn
  filter_upwards [hfL, hfin] with n hnL hnF x hx
  have hx_cov := hcov hx
  simp only [mem_iUnion, Metric.mem_ball] at hx_cov
  obtain ⟨y, hyF, hxy⟩ := hx_cov
  have hyS : y ∈ S := hFS y hyF
  have h1 : ‖f n x - f n y‖ ≤ ε / 3 := by
    calc ‖f n x - f n y‖ ≤ L * dist x y := hnL x hx y hyS
      _ ≤ K * δ := mul_le_mul (by linarith) hxy.le dist_nonneg hK.le
      _ = ε / 3 := by simp only [δ]; field_simp
  have h2 : ‖f n y - g y‖ ≤ ε / 3 := (hnF y hyF).le
  have h3 : ‖g y - g x‖ ≤ ε / 3 := by
    calc ‖g y - g x‖ ≤ L * dist y x := hgL y hyS x hx
      _ = L * dist x y := by rw [dist_comm]
      _ ≤ K * δ := mul_le_mul (by linarith) hxy.le dist_nonneg hK.le
      _ = ε / 3 := by simp only [δ]; field_simp
  have htri : f n x - g x = (f n x - f n y) + (f n y - g y) + (g y - g x) := by abel
  rw [htri]
  calc ‖(f n x - f n y) + (f n y - g y) + (g y - g x)‖
      ≤ ‖(f n x - f n y) + (f n y - g y)‖ + ‖g y - g x‖ := norm_add_le _ _
    _ ≤ ‖f n x - f n y‖ + ‖f n y - g y‖ + ‖g y - g x‖ := add_le_add (norm_add_le _ _) le_rfl
    _ ≤ ε := by linarith

/-! ### 2. `exists_projM` (`sqg.tex` line 876) -/

/-- Isometric identification `Mat2 ≃ₗᵢ EuclideanSpace ℝ (Fin 4)` matching `frob`. -/
private def matToE4 (A : Mat2) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![A 0 0, A 0 1, A 1 0, A 1 1]

private def e4ToMat (v : EuclideanSpace ℝ (Fin 4)) : Mat2 :=
  !![v 0, v 1; v 2, v 3]

private lemma e4ToMat_matToE4 (A : Mat2) : e4ToMat (matToE4 A) = A := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

private lemma matToE4_e4ToMat (v : EuclideanSpace ℝ (Fin 4)) : matToE4 (e4ToMat v) = v := by
  ext i; fin_cases i <;> rfl

private lemma matToE4_add (A B : Mat2) : matToE4 (A + B) = matToE4 A + matToE4 B := by
  ext i; fin_cases i <;> rfl

private lemma matToE4_sub (A B : Mat2) : matToE4 (A - B) = matToE4 A - matToE4 B := by
  ext i; fin_cases i <;> rfl

private lemma matToE4_smul (c : ℝ) (A : Mat2) : matToE4 (c • A) = c • matToE4 A := by
  ext i; fin_cases i <;> rfl

private lemma norm_matToE4 (A : Mat2) : ‖matToE4 A‖ = frob A := by
  rw [EuclideanSpace.norm_eq]
  simp only [Fin.sum_univ_four, matToE4, WithLp.ofLp_toLp, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Real.norm_eq_abs, sq_abs, frob]

private lemma frob_e4ToMat (v : EuclideanSpace ℝ (Fin 4)) : frob (e4ToMat v) = ‖v‖ := by
  rw [← norm_matToE4, matToE4_e4ToMat]

private lemma trace_e4ToMat (v : EuclideanSpace ℝ (Fin 4)) :
    (e4ToMat v).trace = v 0 + v 3 := by
  simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two, e4ToMat]

private lemma trace_matToE4 (A : Mat2) : matToE4 A 0 + matToE4 A 3 = A.trace := by
  rw [← trace_e4ToMat, e4ToMat_matToE4]

private lemma continuous_matToE4 : Continuous matToE4 := by
  have hc : ∀ i : Fin 4, Continuous (fun A : Mat2 => (matToE4 A).ofLp i) := by
    intro i; fin_cases i <;> dsimp [matToE4] <;> fun_prop
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 4 => ℝ)).comp (continuous_pi hc)

private lemma continuous_e4ToMat : Continuous e4ToMat := by
  refine continuous_matrix fun i j => ?_
  fin_cases i <;> fin_cases j <;>
    simpa [e4ToMat] using (EuclideanSpace.proj (𝕜 := ℝ) _).continuous

/-- Radial projection onto the closed ball of radius `ρ` in a real inner product space. -/
private def radialProj {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ρ : ℝ) (x : E) : E :=
  if ‖x‖ ≤ ρ then x else (ρ / ‖x‖) • x

private lemma norm_radialProj_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ρ : ℝ} (hρ : 0 ≤ ρ) (x : E) : ‖radialProj ρ x‖ ≤ ρ := by
  unfold radialProj
  split_ifs with h
  · exact h
  · have hpos : 0 < ‖x‖ := lt_of_le_of_lt hρ (lt_of_not_ge h)
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hρ hpos.le), div_mul_cancel₀ ρ hpos.ne']

private lemma radialProj_eq_self {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ρ : ℝ} {x : E} (hx : ‖x‖ ≤ ρ) : radialProj ρ x = x := by
  unfold radialProj; simp [hx]

private lemma radialProj_lipschitz {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ρ : ℝ} (hρ : 0 ≤ ρ) (x y : E) :
    ‖radialProj ρ x - radialProj ρ y‖ ≤ ‖x - y‖ := by
  -- `radialProj ρ x` is the Hilbert projection onto `Metric.closedBall 0 ρ`
  have hchar : ∀ u w : E, ‖w‖ ≤ ρ → inner ℝ (u - radialProj ρ u) (w - radialProj ρ u) ≤ 0 := by
    intro u w hw
    unfold radialProj
    split_ifs with h
    · simp
    · have hpos : 0 < ‖u‖ := lt_of_le_of_lt hρ (lt_of_not_ge h)
      have hgt : ρ < ‖u‖ := lt_of_not_ge h
      have hcoef : 0 < 1 - ρ / ‖u‖ := sub_pos.2 ((div_lt_one hpos).2 hgt)
      have hu_eq : u - (ρ / ‖u‖) • u = (1 - ρ / ‖u‖) • u := by
        rw [sub_smul, one_smul]
      rw [hu_eq, inner_smul_left]
      simp only [conj_trivial]
      refine mul_nonpos_of_nonneg_of_nonpos hcoef.le ?_
      rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
      have hcs : inner ℝ u w ≤ ‖u‖ * ‖w‖ := real_inner_le_norm u w
      have hmw : ‖u‖ * ‖w‖ ≤ ‖u‖ * ρ := mul_le_mul_of_nonneg_left hw hpos.le
      have hdiv : ρ / ‖u‖ * ‖u‖ ^ 2 = ‖u‖ * ρ := by field_simp
      linarith
  have h1 := hchar x (radialProj ρ y) (norm_radialProj_le hρ y)
  have h2 := hchar y (radialProj ρ x) (norm_radialProj_le hρ x)
  have h3 : inner ℝ (radialProj ρ x - radialProj ρ y) (radialProj ρ x - radialProj ρ y) ≤
      inner ℝ (x - y) (radialProj ρ x - radialProj ρ y) := by
    have hsub1 : inner ℝ (x - radialProj ρ x) (radialProj ρ x - radialProj ρ y) ≥ 0 := by
      have : radialProj ρ y - radialProj ρ x = -(radialProj ρ x - radialProj ρ y) := by abel
      rw [this, inner_neg_right] at h1; linarith
    have heq : inner ℝ (x - y) (radialProj ρ x - radialProj ρ y) -
        inner ℝ (radialProj ρ x - radialProj ρ y) (radialProj ρ x - radialProj ρ y) =
        inner ℝ (x - radialProj ρ x) (radialProj ρ x - radialProj ρ y) -
        inner ℝ (y - radialProj ρ y) (radialProj ρ x - radialProj ρ y) := by
      rw [← inner_sub_left, ← inner_sub_left]; congr 1; abel
    linarith
  rw [real_inner_self_eq_norm_sq] at h3
  have hcs := real_inner_le_norm (x - y) (radialProj ρ x - radialProj ρ y)
  rcases eq_or_lt_of_le (norm_nonneg (radialProj ρ x - radialProj ρ y)) with h0 | hpos
  · rw [← h0]; exact norm_nonneg _
  · nlinarith

private lemma radialProj_trace_zero {ρ : ℝ} (v : EuclideanSpace ℝ (Fin 4))
    (htr : v 0 + v 3 = 0) : radialProj ρ v 0 + radialProj ρ v 3 = 0 := by
  unfold radialProj
  split_ifs
  · exact htr
  · simp only [PiLp.smul_apply, smul_eq_mul, ← mul_add, htr, mul_zero]

/-- Two continuous functions on `Icc a b` (`a < b`) with equal `L²` images agree on `Icc a b`. -/
private lemma eqOn_Icc_of_L2_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [SecondCountableTopology E] {a b : ℝ} (hab : a < b) {f g : ℝ → E}
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hL2 : (memLp_of_continuousOn_compact (μ := volume) isCompact_Icc measurableSet_Icc hf).toLp f =
      (memLp_of_continuousOn_compact (μ := volume) isCompact_Icc measurableSet_Icc hg).toLp g) :
    ∀ t ∈ Icc a b, f t = g t := by
  have hint0 : ∫ t in Icc a b, ‖f t - g t‖ ^ 2 = 0 := by
    rw [← L2_norm_sub_sq (memLp_of_continuousOn_compact (μ := volume) isCompact_Icc measurableSet_Icc hf)
      (memLp_of_continuousOn_compact (μ := volume) isCompact_Icc measurableSet_Icc hg), hL2, sub_self, norm_zero,
      zero_pow (by norm_num)]
  intro t ht
  by_contra hne
  set r : ℝ := ‖f t - g t‖
  have hr : 0 < r := norm_pos_iff.2 (sub_ne_zero.2 hne)
  have hc : ContinuousOn (fun s => ‖f s - g s‖) (Icc a b) := (hf.sub hg).norm
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.1 (hc t ht) (r / 2) (by positivity)
  set u : ℝ := max a (t - δ / 2)
  set v : ℝ := min b (t + δ / 2)
  have huv : u < v := by
    simp only [u, v, max_lt_iff, lt_min_iff]
    exact ⟨⟨by linarith [ht.1, ht.2, hδ, hab], by linarith [ht.1, ht.2, hδ, hab]⟩,
      ⟨by linarith [ht.1, ht.2, hδ, hab], by linarith [ht.1, ht.2, hδ, hab]⟩⟩
  have hsub : Icc u v ⊆ Icc a b := fun s hs => ⟨le_trans (le_max_left _ _) hs.1, le_trans hs.2 (min_le_left _ _)⟩
  have hge : ∀ s ∈ Icc u v, (r / 2) ^ 2 ≤ ‖f s - g s‖ ^ 2 := by
    intro s hs
    have hst : dist s t < δ := by
      rw [Real.dist_eq, abs_lt]
      have h1 : t - δ / 2 ≤ s := le_trans (le_max_right _ _) hs.1
      have h2 : s ≤ t + δ / 2 := le_trans hs.2 (min_le_right _ _)
      exact ⟨by linarith, by linarith⟩
    have hdiff := hball (hsub hs) hst
    rw [Real.dist_eq] at hdiff
    have hge1 : r / 2 ≤ ‖f s - g s‖ := by linarith [(abs_lt.1 hdiff).1]
    exact pow_le_pow_left₀ (by positivity) hge1 2
  have hmono1 : ∫ s in Icc u v, (r / 2) ^ 2 ≤ ∫ s in Icc u v, ‖f s - g s‖ ^ 2 :=
    setIntegral_mono_on (continuousOn_const.integrableOn_compact isCompact_Icc)
      (((hc.pow 2).mono hsub).integrableOn_compact isCompact_Icc) measurableSet_Icc hge
  have hmono2 : ∫ s in Icc u v, ‖f s - g s‖ ^ 2 ≤ ∫ s in Icc a b, ‖f s - g s‖ ^ 2 :=
    setIntegral_mono_set ((hc.pow 2).integrableOn_compact isCompact_Icc)
      (ae_of_all _ fun _ => sq_nonneg _) (Eventually.of_forall hsub)
  rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc,
    ENNReal.toReal_ofReal (by linarith)] at hmono1
  have hpos : 0 < (v - u) * (r / 2) ^ 2 := by positivity
  linarith

/-- Uniform norm controlled by `L²` norm for `K`-Lipschitz functions on `[a, b]` (`a < b`). -/
private lemma sup_le_of_lip_L2 {E : Type*} [NormedAddCommGroup E]
    {a b K : ℝ} (hab : a < b) (hK : 0 ≤ K) {f g : ℝ → E}
    (hf : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, ‖f s - f t‖ ≤ K * |s - t|)
    (hg : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, ‖g s - g t‖ ≤ K * |s - t|)
    {ε : ℝ} (hε : 0 < ε)
    (hL2 : ∫ t in Icc a b, ‖f t - g t‖ ^ 2 ≤ min (b - a) (ε / (4 * (K + 1))) * (ε / 2) ^ 2 / 2) :
    ∀ t ∈ Icc a b, ‖f t - g t‖ ≤ ε := by
  intro t ht
  by_contra hgt
  push Not at hgt
  set δ : ℝ := min (b - a) (ε / (4 * (K + 1)))
  have hδ_pos : 0 < δ := lt_min (by linarith) (by positivity)
  -- Pick a subinterval `Icc u v ⊆ Icc a b` of length `δ` containing `t`
  obtain ⟨u, v, huv_sub, huv_len, ht_in⟩ :
      ∃ u v : ℝ, Icc u v ⊆ Icc a b ∧ v - u = δ ∧ t ∈ Icc u v := by
    by_cases hright : t + δ ≤ b
    · exact ⟨t, t + δ, fun s hs => ⟨le_trans ht.1 hs.1, le_trans hs.2 hright⟩, by ring,
        ⟨le_rfl, by linarith⟩⟩
    · refine ⟨b - δ, b, fun s hs => ⟨?_, hs.2⟩, by ring, ⟨?_, ht.2⟩⟩
      · have : δ ≤ b - a := min_le_left _ _
        linarith [hs.1]
      · linarith
  have hfg_cont : ContinuousOn (fun s => ‖f s - g s‖ ^ 2) (Icc a b) := by
    have hfc : ContinuousOn f (Icc a b) := by
      intro x hx; rw [Metric.continuousWithinAt_iff]; intro η hη
      refine ⟨η / (K + 1), by positivity, fun y hy hxy => ?_⟩
      rw [dist_eq_norm] at hxy ⊢
      calc ‖f y - f x‖ ≤ K * |y - x| := hf y hy x hx
        _ ≤ (K + 1) * |y - x| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
        _ < (K + 1) * (η / (K + 1)) := mul_lt_mul_of_pos_left hxy (by linarith)
        _ = η := mul_div_cancel₀ η (by linarith)
    have hgc : ContinuousOn g (Icc a b) := by
      intro x hx; rw [Metric.continuousWithinAt_iff]; intro η hη
      refine ⟨η / (K + 1), by positivity, fun y hy hxy => ?_⟩
      rw [dist_eq_norm] at hxy ⊢
      calc ‖g y - g x‖ ≤ K * |y - x| := hg y hy x hx
        _ ≤ (K + 1) * |y - x| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
        _ < (K + 1) * (η / (K + 1)) := mul_lt_mul_of_pos_left hxy (by linarith)
        _ = η := mul_div_cancel₀ η (by linarith)
    exact (hfc.sub hgc).norm.pow 2
  have hge : ∀ s ∈ Icc u v, (ε / 2) ^ 2 ≤ ‖f s - g s‖ ^ 2 := by
    intro s hs
    have hst : |s - t| ≤ δ := by
      rw [abs_le]; constructor <;> linarith [hs.1, hs.2, ht_in.1, ht_in.2, huv_len]
    have hlip_fg : ‖(f t - g t) - (f s - g s)‖ ≤ 2 * K * |s - t| := by
      have heq : (f t - g t) - (f s - g s) = (f t - f s) - (g t - g s) := by abel
      rw [heq]
      have h1 := hf t ht s (huv_sub hs)
      have h2 := hg t ht s (huv_sub hs)
      rw [abs_sub_comm] at h1 h2
      calc ‖(f t - f s) - (g t - g s)‖ ≤ ‖f t - f s‖ + ‖g t - g s‖ := norm_sub_le _ _
        _ ≤ K * |s - t| + K * |s - t| := add_le_add h1 h2
        _ = 2 * K * |s - t| := by ring
    have h2K : 2 * K * |s - t| ≤ ε / 2 := by
      have hδ2 : δ ≤ ε / (4 * (K + 1)) := min_le_right _ _
      calc 2 * K * |s - t| ≤ 2 * (K + 1) * δ :=
            mul_le_mul (by linarith) hst (abs_nonneg _) (by linarith)
        _ ≤ 2 * (K + 1) * (ε / (4 * (K + 1))) :=
            mul_le_mul_of_nonneg_left hδ2 (by linarith)
        _ = ε / 2 := by field_simp; ring
    have hnorm_ge : ε / 2 ≤ ‖f s - g s‖ := by
      have htri := norm_sub_norm_le (f t - g t) (f s - g s)
      linarith
    exact pow_le_pow_left₀ (by positivity) hnorm_ge 2
  have hmono1 : ∫ s in Icc u v, (ε / 2) ^ 2 ≤ ∫ s in Icc u v, ‖f s - g s‖ ^ 2 :=
    setIntegral_mono_on (continuousOn_const.integrableOn_compact isCompact_Icc)
      ((hfg_cont.mono huv_sub).integrableOn_compact isCompact_Icc) measurableSet_Icc hge
  have hmono2 : ∫ s in Icc u v, ‖f s - g s‖ ^ 2 ≤ ∫ s in Icc a b, ‖f s - g s‖ ^ 2 :=
    setIntegral_mono_set (hfg_cont.integrableOn_compact isCompact_Icc)
      (ae_of_all _ fun _ => sq_nonneg _) (Eventually.of_forall huv_sub)
  rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc, huv_len,
    ENNReal.toReal_ofReal hδ_pos.le] at hmono1
  have hpos : 0 < δ * (ε / 2) ^ 2 := by positivity
  linarith

/-- Proof of `SQG.exists_projM` (`sqg.tex` line 876): continuous retraction onto `ErrHyp τ ρ lv`. -/
theorem exists_projM_proof (τ ρ : ℝ) (lv : Level) (hρ : 0 ≤ ρ) :
    ∃ pm : (ℝ → Mat2) → (ℝ → Mat2),
      (∀ E : ℝ → Mat2, ContinuousOn E (Icc 0 lv.T) → (∀ t ∈ Icc 0 lv.T, (E t).trace = 0) →
        ErrHyp τ ρ lv (pm E)) ∧
      (∀ E : ℝ → Mat2, ErrHyp τ ρ lv E → ∀ t ∈ Icc 0 lv.T, pm E t = E t) ∧
      (∀ ε > 0, ∃ η > 0, ∀ E E' : ℝ → Mat2,
        ContinuousOn E (Icc 0 lv.T) → (∀ t ∈ Icc 0 lv.T, (E t).trace = 0) →
        ContinuousOn E' (Icc 0 lv.T) → (∀ t ∈ Icc 0 lv.T, (E' t).trace = 0) →
        (∀ t ∈ Icc 0 lv.T, frob (E t - E' t) ≤ η) →
        ∀ t ∈ Icc 0 lv.T, frob (pm E t - pm E' t) ≤ ε) := by
  set T : ℝ := lv.T
  set a : ℝ := lv.T - τ * lv.L ^ 12 / lv.H
  set K : ℝ := lv.H ^ 2 * lv.L ^ 4
  have hK_nn : 0 ≤ K := by positivity
  -- Degenerate case 1: `T < 0` (`Icc 0 T = ∅`)
  by_cases hT : T < 0
  · refine ⟨fun _ _ => 0, fun E _ _ => ⟨?_, ?_, ?_, ?_⟩, fun E _ t ht => by linarith [ht.1, ht.2],
      fun ε hε => ⟨1, zero_lt_one, fun _ _ _ _ _ _ _ t ht => by linarith [ht.1, ht.2]⟩⟩
    · exact continuousOn_const
    · intro t ht; linarith [ht.1, ht.2]
    · intro t ht; linarith [ht.1, ht.2]
    · intro t₁ _ t₂ _; simp [frob]; positivity
  push Not at hT
  -- Degenerate case 2: `T ≤ a` (`Icc a T` has at most 1 point, so radial ball projection suffices)
  by_cases haT : T ≤ a
  · let pm : (ℝ → Mat2) → (ℝ → Mat2) := fun E t => e4ToMat (radialProj ρ (matToE4 (E t)))
    have hpm_lip : ∀ A B : Mat2, frob (e4ToMat (radialProj ρ (matToE4 A)) -
        e4ToMat (radialProj ρ (matToE4 B))) ≤ frob (A - B) := fun A B => by
      rw [← norm_matToE4, matToE4_sub, matToE4_e4ToMat, matToE4_e4ToMat, ← norm_matToE4, matToE4_sub]
      exact radialProj_lipschitz hρ _ _
    refine ⟨pm, fun E hEc hEtr => ⟨?_, ?_, ?_, ?_⟩, fun E hE t ht => ?_, fun ε hε => ⟨ε, hε, ?_⟩⟩
    · have hrc : Continuous (fun v : EuclideanSpace ℝ (Fin 4) => radialProj ρ v) :=
        Metric.continuous_iff.2 fun v η hη => ⟨η, hη, fun w hw => by
          rw [dist_eq_norm] at hw ⊢; exact (radialProj_lipschitz hρ w v).trans_lt hw⟩
      exact continuous_e4ToMat.comp_continuousOn (hrc.comp_continuousOn (continuous_matToE4.comp_continuousOn hEc))
    · intro t ht
      rw [show (pm E t).trace = radialProj ρ (matToE4 (E t)) 0 + radialProj ρ (matToE4 (E t)) 3 from
        trace_e4ToMat _]
      exact radialProj_trace_zero _ (by rw [trace_matToE4]; exact hEtr t ht)
    · intro t _
      show frob (e4ToMat (radialProj ρ (matToE4 (E t)))) ≤ ρ
      rw [frob_e4ToMat]; exact norm_radialProj_le hρ _
    · intro t₁ h1 t₂ h2
      have heq : t₁ = t₂ := by linarith [h1.1, h1.2, h2.1, h2.2]
      rw [heq, sub_self]; simp [frob]
    · show e4ToMat (radialProj ρ (matToE4 (E t))) = E t
      rw [radialProj_eq_self (by rw [norm_matToE4]; exact hE.bound t ht), e4ToMat_matToE4]
    · intro E E' _ _ _ _ hEE' t ht
      exact (hpm_lip (E t) (E' t)).trans (hEE' t ht)
  push Not at haT
  -- Degenerate case 3: `T = 0` (`Icc 0 0 = {0}`, extend constantly for `t < 0`)
  rcases hT.eq_or_lt with hT0 | hTpos
  · let pm : (ℝ → Mat2) → (ℝ → Mat2) := fun E _ => e4ToMat (radialProj ρ (matToE4 (E 0)))
    refine ⟨pm, fun E _ hEtr => ⟨continuousOn_const, ?_, ?_, ?_⟩, fun E hE t ht => ?_,
      fun ε hε => ⟨ε, hε, fun E E' _ _ _ _ hEE' t _ => ?_⟩⟩
    · intro t _
      show (e4ToMat (radialProj ρ (matToE4 (E 0)))).trace = 0
      rw [trace_e4ToMat]
      exact radialProj_trace_zero _ (by rw [trace_matToE4]; exact hEtr 0 ⟨le_rfl, by linarith⟩)
    · intro t _
      show frob (e4ToMat (radialProj ρ (matToE4 (E 0)))) ≤ ρ
      rw [frob_e4ToMat]; exact norm_radialProj_le hρ _
    · intro t₁ _ t₂ _; simp [pm, frob]; positivity
    · have ht0 : t = 0 := le_antisymm (by linarith [ht.2]) ht.1
      subst ht0
      show e4ToMat (radialProj ρ (matToE4 (E 0))) = E 0
      rw [radialProj_eq_self (by rw [norm_matToE4]; exact hE.bound 0 ⟨le_rfl, by linarith⟩),
        e4ToMat_matToE4]
    · show frob (e4ToMat (radialProj ρ (matToE4 (E 0))) - e4ToMat (radialProj ρ (matToE4 (E' 0)))) ≤ ε
      rw [← norm_matToE4, matToE4_sub, matToE4_e4ToMat, matToE4_e4ToMat]
      exact (radialProj_lipschitz hρ _ _).trans (by
        rw [← matToE4_sub, norm_matToE4]; exact hEE' 0 ⟨le_rfl, by linarith⟩)
  -- Main case: `0 < T` and `a < T`, so `t₀ := max 0 a` satisfies `0 ≤ t₀ < T`!
  set t₀ : ℝ := max 0 a
  have ht₀_nn : 0 ≤ t₀ := le_max_left 0 a
  have ht₀_lt : t₀ < T := max_lt hTpos haT
  set I := Icc t₀ T
  let μ : Measure ℝ := volume.restrict I
  -- Compact convex set of `K`-Lipschitz trace-free `ρ`-bounded `E4`-valued functions on `I = Icc t₀ T`
  let GoodM (g : ℝ → EuclideanSpace ℝ (Fin 4)) : Prop :=
    (∀ t ∈ I, g t 0 + g t 3 = 0 ∧ ‖g t‖ ≤ ρ) ∧
    (∀ s ∈ I, ∀ t ∈ I, ‖g s - g t‖ ≤ K * |s - t|)
  have hGoodM_cont : ∀ g, GoodM g → ContinuousOn g I := by
    intro g hg x hx; rw [Metric.continuousWithinAt_iff]; intro η hη
    refine ⟨η / (K + 1), by positivity, fun y hy hxy => ?_⟩
    rw [dist_eq_norm] at hxy ⊢
    calc ‖g y - g x‖ ≤ K * |y - x| := hg.2 y hy x hx
      _ ≤ (K + 1) * |y - x| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      _ < (K + 1) * (η / (K + 1)) := mul_lt_mul_of_pos_left hxy (by linarith)
      _ = η := mul_div_cancel₀ η (by linarith)
  let toL2 : ∀ (g : ℝ → EuclideanSpace ℝ (Fin 4)), ContinuousOn g I →
      Lp (EuclideanSpace ℝ (Fin 4)) 2 μ := fun g hg =>
    (memLp_of_continuousOn_compact isCompact_Icc measurableSet_Icc hg).toLp g
  let C_M : Set (Lp (EuclideanSpace ℝ (Fin 4)) 2 μ) :=
    {u | ∃ g, ∃ hg : GoodM g, toL2 g (hGoodM_cont g hg) = u}
  have hCM_ne : C_M.Nonempty := by
    have h0 : GoodM (fun _ => 0) :=
      ⟨fun _ _ => ⟨by simp, by simpa using hρ⟩, fun _ _ _ _ => by simp; positivity⟩
    exact ⟨toL2 _ (hGoodM_cont _ h0), _, h0, rfl⟩
  have hCM_conv : Convex ℝ C_M := by
    rintro u₁ ⟨g₁, hg₁, rfl⟩ u₂ ⟨g₂, hg₂, rfl⟩ c₁ c₂ hc₁ hc₂ hsum
    let g := fun t => c₁ • g₁ t + c₂ • g₂ t
    have hg : GoodM g := by
      refine ⟨fun t ht => ⟨?_, ?_⟩, fun s hs t ht => ?_⟩
      · simp only [g, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        linear_combination c₁ * (hg₁.1 t ht).1 + c₂ * (hg₂.1 t ht).1
      · calc ‖c₁ • g₁ t + c₂ • g₂ t‖ ≤ ‖c₁ • g₁ t‖ + ‖c₂ • g₂ t‖ := norm_add_le _ _
          _ = c₁ * ‖g₁ t‖ + c₂ * ‖g₂ t‖ := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg hc₁, Real.norm_of_nonneg hc₂]
          _ ≤ c₁ * ρ + c₂ * ρ := add_le_add (mul_le_mul_of_nonneg_left (hg₁.1 t ht).2 hc₁)
              (mul_le_mul_of_nonneg_left (hg₂.1 t ht).2 hc₂)
          _ = ρ := by linear_combination ρ * hsum
      · have heq : g s - g t = c₁ • (g₁ s - g₁ t) + c₂ • (g₂ s - g₂ t) := by
          simp only [g, smul_sub]; abel
        rw [heq]
        calc ‖c₁ • (g₁ s - g₁ t) + c₂ • (g₂ s - g₂ t)‖
            ≤ c₁ * ‖g₁ s - g₁ t‖ + c₂ * ‖g₂ s - g₂ t‖ := by
              refine (norm_add_le _ _).trans ?_
              rw [norm_smul, norm_smul, Real.norm_of_nonneg hc₁, Real.norm_of_nonneg hc₂]
          _ ≤ c₁ * (K * |s - t|) + c₂ * (K * |s - t|) :=
              add_le_add (mul_le_mul_of_nonneg_left (hg₁.2 s hs t ht) hc₁)
                (mul_le_mul_of_nonneg_left (hg₂.2 s hs t ht) hc₂)
          _ = K * |s - t| := by linear_combination (K * |s - t|) * hsum
    refine ⟨g, hg, ?_⟩
    apply Lp.ext
    simp only [toL2]
    filter_upwards [(memLp_of_continuousOn_compact isCompact_Icc measurableSet_Icc (hGoodM_cont g hg)).coeFn_toLp,
      Lp.coeFn_add (c₁ • (memLp_of_continuousOn_compact isCompact_Icc measurableSet_Icc (hGoodM_cont g₁ hg₁)).toLp g₁)
        (c₂ • (memLp_of_continuousOn_compact isCompact_Icc measurableSet_Icc (hGoodM_cont g₂ hg₂)).toLp g₂),
      Lp.coeFn_smul c₁ ((memLp_of_continuousOn_compact isCompact_Icc measurableSet_Icc (hGoodM_cont g₁ hg₁)).toLp g₁),
      Lp.coeFn_smul c₂ ((memLp_of_continuousOn_compact isCompact_Icc measurableSet_Icc (hGoodM_cont g₂ hg₂)).toLp g₂),
      (memLp_of_continuousOn_compact isCompact_Icc measurableSet_Icc (hGoodM_cont g₁ hg₁)).coeFn_toLp,
      (memLp_of_continuousOn_compact isCompact_Icc measurableSet_Icc (hGoodM_cont g₂ hg₂)).coeFn_toLp] with
      t h1 h2 h3 h4 h5 h6
    simp only [h1, h2, Pi.add_apply, h3, h4, Pi.smul_apply, h5, h6, g]
  have hCM_compact : IsCompact C_M := by
    rw [isCompact_iff_ultrafilter_le_nhds]
    intro 𝒰 h𝒰
    -- Choose a representative `rep u` for each `u ∈ C_M`
    classical
    let rep : Lp (EuclideanSpace ℝ (Fin 4)) 2 μ → ℝ → EuclideanSpace ℝ (Fin 4) := fun u =>
      if h : u ∈ C_M then h.choose else fun _ => 0
    have hrep_good : ∀ u ∈ C_M, GoodM (rep u) := fun u hu => by
      simp only [rep, hu, ↓reduceDIte]; exact hu.choose_spec.choose
    have hrep_eq : ∀ u (hu : u ∈ C_M), toL2 (rep u) (hGoodM_cont (rep u) (hrep_good u hu)) = u := fun u hu => by
      simp only [rep, hu, ↓reduceDIte]; exact hu.choose_spec.choose_spec
    have hCM_mem : C_M ∈ (𝒰 : Filter _) := le_principal_iff.1 h𝒰
    -- Pointwise limit along `𝒰` on `I`
    have hex_pt : ∀ t ∈ I, ∃ v : EuclideanSpace ℝ (Fin 4),
        Tendsto (fun u => rep u t) 𝒰 (𝓝 v) := by
      intro t ht
      obtain ⟨v, _, hv⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 4)) ρ).ultrafilter_le_nhds'
        (𝒰.map fun u => rep u t) (by
          rw [Ultrafilter.mem_map]
          refine mem_of_superset hCM_mem fun u hu => ?_
          simpa using (hrep_good u hu).1 t ht |>.2)
      exact ⟨v, hv⟩
    let g : ℝ → EuclideanSpace ℝ (Fin 4) := fun t =>
      if ht : t ∈ I then (hex_pt t ht).choose else 0
    have hpt : ∀ t ∈ I, Tendsto (fun u => rep u t) 𝒰 (𝓝 (g t)) := fun t ht => by
      simp only [g, ht, ↓reduceDIte]; exact (hex_pt t ht).choose_spec
    have hg : GoodM g := by
      refine ⟨fun t ht => ⟨?_, ?_⟩, fun s hs t ht => ?_⟩
      · have h0 : Tendsto (fun u => rep u t 0 + rep u t 3) 𝒰 (𝓝 (g t 0 + g t 3)) :=
          (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous.tendsto _).comp (hpt t ht)).add
            (((EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).continuous.tendsto _).comp (hpt t ht))
        have hev : ∀ᶠ u in 𝒰, rep u t 0 + rep u t 3 = 0 :=
          mem_of_superset hCM_mem fun u hu => (hrep_good u hu).1 t ht |>.1
        exact tendsto_nhds_unique h0 (tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm))
      · exact le_of_tendsto (hpt t ht).norm
          (mem_of_superset hCM_mem fun u hu => (hrep_good u hu).1 t ht |>.2)
      · exact le_of_tendsto ((hpt s hs).sub (hpt t ht)).norm
          (mem_of_superset hCM_mem fun u hu => (hrep_good u hu).2 s hs t ht)
    have hunif : ∀ ε > 0, ∀ᶠ u in 𝒰, ∀ t ∈ I, ‖rep u t - g t‖ ≤ ε :=
      tendstoUniformly_of_ultrafilter_equicont isCompact_Icc hK_nn
        (mem_of_superset hCM_mem fun u hu s hs t ht => by
          simpa [Real.dist_eq] using (hrep_good u hu).2 s hs t ht)
        (fun s hs t ht => by simpa [Real.dist_eq] using hg.2 s hs t ht) hpt
    refine ⟨toL2 g (hGoodM_cont g hg), ⟨g, hg, rfl⟩, ?_⟩
    change Tendsto id (𝒰 : Filter _) (𝓝 (toL2 g (hGoodM_cont g hg)))
    rw [Metric.tendsto_nhds]
    intro ε hε
    set δ : ℝ := ε / (2 * √(T - t₀))
    have hδ : 0 < δ := by positivity
    filter_upwards [hCM_mem, hunif δ hδ] with u hu hu_unif
    rw [dist_eq_norm, ← hrep_eq u hu]
    have hsq : ‖toL2 (rep u) (hGoodM_cont _ (hrep_good u hu)) - toL2 g (hGoodM_cont g hg)‖ ^ 2 ≤
        (ε / 2) ^ 2 := by
      rw [L2_norm_sub_sq]
      have hmono := setIntegral_mono_on
        (((hGoodM_cont _ (hrep_good u hu)).sub (hGoodM_cont g hg)).norm.pow 2 |>.integrableOn_compact
          (μ := volume) isCompact_Icc)
        (continuousOn_const.integrableOn_compact (μ := volume) isCompact_Icc) measurableSet_Icc
        (fun t ht => pow_le_pow_left₀ (norm_nonneg _) (hu_unif t ht) 2)
      rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc,
        ENNReal.toReal_ofReal (by linarith)] at hmono
      refine hmono.trans_eq ?_
      have hsq_r : √(T - t₀) ^ 2 = T - t₀ := Real.sq_sqrt (by linarith)
      simp only [δ]; field_simp; nlinarith
    have hnn := norm_nonneg (toL2 (rep u) (hGoodM_cont _ (hrep_good u hu)) - toL2 g (hGoodM_cont g hg))
    have hle2 : ‖toL2 (rep u) (hGoodM_cont _ (hrep_good u hu)) - toL2 g (hGoodM_cont g hg)‖ ≤ ε / 2 := by
      nlinarith
    dsimp only [id]; linarith
  -- Apply Hilbert projection on `C_M`
  obtain ⟨P_H, hP_mem, hP_id, hP_lip⟩ := exists_hilbert_proj hCM_ne hCM_compact.isComplete hCM_conv
  -- Step 1: pointwise radial projection `E₁`
  let E1 : (ℝ → Mat2) → ℝ → EuclideanSpace ℝ (Fin 4) := fun E t => radialProj ρ (matToE4 (E t))
  have hE1_cont : ∀ E, ContinuousOn E (Icc 0 T) → ContinuousOn (E1 E) (Icc 0 T) := by
    intro E hEc
    have hrc : Continuous (fun v : EuclideanSpace ℝ (Fin 4) => radialProj ρ v) :=
      Metric.continuous_iff.2 fun v η hη => ⟨η, hη, fun w hw => by
        rw [dist_eq_norm] at hw ⊢; exact (radialProj_lipschitz hρ w v).trans_lt hw⟩
    exact hrc.comp_continuousOn (continuous_matToE4.comp_continuousOn hEc)
  -- Step 2: `L²(I)` projection representative `projI E ∈ GoodM`
  classical
  let projI : (ℝ → Mat2) → ℝ → EuclideanSpace ℝ (Fin 4) := fun E =>
    if hEc : ContinuousOn E (Icc 0 T) then
      (hP_mem (toL2 (E1 E) ((hE1_cont E hEc).mono (Icc_subset_Icc ht₀_nn le_rfl)))).choose
    else fun _ => 0
  have hprojI_good : ∀ E (hEc : ContinuousOn E (Icc 0 T)), GoodM (projI E) := fun E hEc => by
    simp only [projI, hEc, ↓reduceDIte]
    exact (hP_mem (toL2 (E1 E) ((hE1_cont E hEc).mono (Icc_subset_Icc ht₀_nn le_rfl)))).choose_spec.choose
  have hprojI_L2 : ∀ E (hEc : ContinuousOn E (Icc 0 T)),
      toL2 (projI E) (hGoodM_cont _ (hprojI_good E hEc)) =
        P_H (toL2 (E1 E) ((hE1_cont E hEc).mono (Icc_subset_Icc ht₀_nn le_rfl))) := fun E hEc => by
    simp only [projI, hEc, ↓reduceDIte]
    exact (hP_mem (toL2 (E1 E) ((hE1_cont E hEc).mono (Icc_subset_Icc ht₀_nn le_rfl)))).choose_spec.choose_spec
  -- Step 3: glue on `[0, t₀]` and extend constantly for `t < 0`
  let pmE4 : (ℝ → Mat2) → ℝ → EuclideanSpace ℝ (Fin 4) := fun E t =>
    if t < 0 then
      (if t₀ = 0 then projI E 0 else radialProj ρ (E1 E 0 + (projI E t₀ - E1 E t₀)))
    else if t < t₀ then
      radialProj ρ (E1 E t + (projI E t₀ - E1 E t₀))
    else
      projI E t
  let pm : (ℝ → Mat2) → ℝ → Mat2 := fun E t => e4ToMat (pmE4 E t)
  have hpmE4_at_t0 : ∀ E (hEc : ContinuousOn E (Icc 0 T)),
      radialProj ρ (E1 E t₀ + (projI E t₀ - E1 E t₀)) = projI E t₀ := fun E hEc => by
    have : E1 E t₀ + (projI E t₀ - E1 E t₀) = projI E t₀ := by abel
    rw [this]
    exact radialProj_eq_self ((hprojI_good E hEc).1 t₀ ⟨le_rfl, ht₀_lt.le⟩).2
  have hpmE4_eq_on_Icc0 : ∀ E (hEc : ContinuousOn E (Icc 0 T)), ∀ t ∈ Icc 0 T,
      pmE4 E t = if t ≤ t₀ then radialProj ρ (E1 E t + (projI E t₀ - E1 E t₀)) else projI E t := by
    intro E hEc t ht
    have hnotneg : ¬ t < 0 := not_lt.2 ht.1
    simp only [pmE4, hnotneg, ↓reduceIte]
    rcases lt_trichotomy t t₀ with hlt | rfl | hgt
    · simp [hlt, hlt.le]
    · simp only [lt_irrefl, ↓reduceIte, le_rfl]; exact (hpmE4_at_t0 E hEc).symm
    · simp [not_lt.2 hgt.le, not_le.2 hgt]
  -- Uniform continuity of `projI` on `I = Icc t₀ T`
  have hprojI_unif : ∀ ε > 0, ∃ η > 0, ∀ E E' : ℝ → Mat2,
      ContinuousOn E (Icc 0 T) → ContinuousOn E' (Icc 0 T) →
      (∀ t ∈ Icc 0 T, frob (E t - E' t) ≤ η) →
      ∀ t ∈ I, ‖projI E t - projI E' t‖ ≤ ε := by
    intro ε hε
    set c : ℝ := min (T - t₀) (ε / (4 * (K + 1))) * (ε / 2) ^ 2 / 2
    have hc_pos : 0 < c := by
      have : 0 < min (T - t₀) (ε / (4 * (K + 1))) := lt_min (by linarith) (by positivity)
      positivity
    set η : ℝ := √(c / (T - t₀))
    have hη_pos : 0 < η := Real.sqrt_pos.2 (div_pos hc_pos (by linarith))
    refine ⟨η, hη_pos, fun E E' hEc hE'c hEE' => ?_⟩
    have hL2_bd : ∫ t in I, ‖projI E t - projI E' t‖ ^ 2 ≤ c := by
      rw [← L2_norm_sub_sq (memLp_of_continuousOn_compact isCompact_Icc measurableSet_Icc
          (hGoodM_cont _ (hprojI_good E hEc)))
        (memLp_of_continuousOn_compact isCompact_Icc measurableSet_Icc
          (hGoodM_cont _ (hprojI_good E' hE'c)))]
      change ‖toL2 (projI E) (hGoodM_cont _ (hprojI_good E hEc)) -
          toL2 (projI E') (hGoodM_cont _ (hprojI_good E' hE'c))‖ ^ 2 ≤ c
      rw [hprojI_L2 E hEc, hprojI_L2 E' hE'c]
      calc ‖P_H (toL2 (E1 E) ((hE1_cont E hEc).mono (Icc_subset_Icc ht₀_nn le_rfl))) -
              P_H (toL2 (E1 E') ((hE1_cont E' hE'c).mono (Icc_subset_Icc ht₀_nn le_rfl)))‖ ^ 2
          ≤ ‖toL2 (E1 E) ((hE1_cont E hEc).mono (Icc_subset_Icc ht₀_nn le_rfl)) -
              toL2 (E1 E') ((hE1_cont E' hE'c).mono (Icc_subset_Icc ht₀_nn le_rfl))‖ ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (hP_lip _ _) 2
        _ = ∫ t in I, ‖E1 E t - E1 E' t‖ ^ 2 := L2_norm_sub_sq _ _
        _ ≤ ∫ t in I, η ^ 2 := setIntegral_mono_on
            ((((hE1_cont E hEc).mono (Icc_subset_Icc ht₀_nn le_rfl)).sub
              ((hE1_cont E' hE'c).mono (Icc_subset_Icc ht₀_nn le_rfl))).norm.pow 2
              |>.integrableOn_compact isCompact_Icc)
            (continuousOn_const.integrableOn_compact isCompact_Icc) measurableSet_Icc fun t ht => by
              have ht0T : t ∈ Icc 0 T := ⟨le_trans ht₀_nn ht.1, ht.2⟩
              have h1 : ‖E1 E t - E1 E' t‖ ≤ η :=
                (radialProj_lipschitz hρ _ _).trans (by
                  rw [← matToE4_sub, norm_matToE4]; exact hEE' t ht0T)
              exact pow_le_pow_left₀ (norm_nonneg _) h1 2
        _ = (T - t₀) * η ^ 2 := by
            rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc,
              ENNReal.toReal_ofReal (by linarith)]
        _ = c := by
            rw [Real.sq_sqrt (div_nonneg hc_pos.le (by linarith)), mul_div_cancel₀ c (by linarith)]
    exact sup_le_of_lip_L2 ht₀_lt hK_nn (hprojI_good E hEc).2 (hprojI_good E' hE'c).2 hε hL2_bd
  -- Verify all 3 conclusions of `exists_projM`
  refine ⟨pm, fun E hEc hEtr => ⟨?_, ?_, ?_, ?_⟩, fun E hE t ht => ?_, fun ε hε => ?_⟩
  · -- (1a) `ContinuousOn (pm E) (Icc 0 T)`
    refine continuous_e4ToMat.comp_continuousOn ?_
    have hrc : Continuous (fun v : EuclideanSpace ℝ (Fin 4) => radialProj ρ v) :=
      Metric.continuous_iff.2 fun v η hη => ⟨η, hη, fun w hw => by
        rw [dist_eq_norm] at hw ⊢; exact (radialProj_lipschitz hρ w v).trans_lt hw⟩
    have hc_left : ContinuousOn (fun t => radialProj ρ (E1 E t + (projI E t₀ - E1 E t₀))) (Icc 0 t₀) :=
      hrc.comp_continuousOn (((hE1_cont E hEc).mono (Icc_subset_Icc le_rfl ht₀_lt.le)).add continuousOn_const)
    have hc_right : ContinuousOn (projI E) (Icc t₀ T) := hGoodM_cont _ (hprojI_good E hEc)
    have hpiece : ContinuousOn (fun t => if t ≤ t₀ then
        radialProj ρ (E1 E t + (projI E t₀ - E1 E t₀)) else projI E t) (Icc 0 T) := by
      have hunion : Icc 0 T = Icc 0 t₀ ∪ Icc t₀ T := (Icc_union_Icc_eq_Icc ht₀_nn ht₀_lt.le).symm
      rw [hunion]
      refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
      · exact hc_left.congr fun t ht => by simp [ht.2]
      · refine hc_right.congr fun t ht => ?_
        by_cases hle : t ≤ t₀
        · have ht_eq : t = t₀ := le_antisymm hle ht.1
          subst ht_eq; simp only [le_rfl, ↓reduceIte]; exact hpmE4_at_t0 E hEc
        · simp [hle]
    exact hpiece.congr (hpmE4_eq_on_Icc0 E hEc)
  · -- (1b) `trace = 0` on `Icc 0 T`
    intro t ht
    show (e4ToMat (pmE4 E t)).trace = 0
    rw [trace_e4ToMat, hpmE4_eq_on_Icc0 E hEc t ht]
    split_ifs with hle
    · refine radialProj_trace_zero _ ?_
      have h1 : E1 E t 0 + E1 E t 3 = 0 :=
        radialProj_trace_zero _ (by rw [trace_matToE4]; exact hEtr t ht)
      have h2 : projI E t₀ 0 + projI E t₀ 3 = 0 :=
        ((hprojI_good E hEc).1 t₀ ⟨le_rfl, ht₀_lt.le⟩).1
      have h3 : E1 E t₀ 0 + E1 E t₀ 3 = 0 :=
        radialProj_trace_zero _ (by rw [trace_matToE4]; exact hEtr t₀ ⟨ht₀_nn, ht₀_lt.le⟩)
      simp only [PiLp.add_apply, PiLp.sub_apply]
      linarith
    · exact ((hprojI_good E hEc).1 t ⟨le_of_not_ge hle, ht.2⟩).1
  · -- (1c) `frob (pm E t) ≤ ρ` on `Icc 0 T`
    intro t ht
    show frob (e4ToMat (pmE4 E t)) ≤ ρ
    rw [frob_e4ToMat, hpmE4_eq_on_Icc0 E hEc t ht]
    split_ifs with hle
    · exact norm_radialProj_le hρ _
    · exact ((hprojI_good E hEc).1 t ⟨le_of_not_ge hle, ht.2⟩).2
  · -- (1d) `MatLipOn (pm E) K a T`
    intro t₁ h1 t₂ h2
    show frob (e4ToMat (pmE4 E t₁) - e4ToMat (pmE4 E t₂)) ≤ K * |t₁ - t₂|
    rw [← norm_matToE4, matToE4_sub, matToE4_e4ToMat, matToE4_e4ToMat]
    have hval : ∀ t ∈ Icc a T, pmE4 E t = projI E (max 0 t) := by
      intro t ht
      by_cases hneg : t < 0
      · have ha_neg : a < 0 := lt_of_le_of_lt ht.1 hneg
        have ht0_zero : t₀ = 0 := max_eq_left ha_neg.le
        simp only [pmE4, hneg, ↓reduceIte, ht0_zero, max_eq_left hneg.le]
      · push Not at hneg
        have ht_ge_t0 : t₀ ≤ t := max_le hneg ht.1
        have hnotlt : ¬ t < t₀ := not_lt.2 ht_ge_t0
        simp only [pmE4, not_lt.2 hneg, ↓reduceIte, hnotlt, max_eq_right hneg]
    rw [hval t₁ h1, hval t₂ h2]
    have hm1 : max 0 t₁ ∈ I := ⟨max_le_max le_rfl h1.1, max_le hTpos.le h1.2⟩
    have hm2 : max 0 t₂ ∈ I := ⟨max_le_max le_rfl h2.1, max_le hTpos.le h2.2⟩
    have hdist : |max 0 t₁ - max 0 t₂| ≤ |t₁ - t₂| := by
      rw [max_comm 0 t₁, max_comm 0 t₂]
      exact abs_max_sub_max_le_abs t₁ t₂ 0
    exact ((hprojI_good E hEc).2 _ hm1 _ hm2).trans (mul_le_mul_of_nonneg_left hdist hK_nn)
  · -- (2) Retraction: `ErrHyp τ ρ lv E → pm E t = E t` on `Icc 0 T`
    have hE1_eq : ∀ s ∈ Icc 0 T, E1 E s = matToE4 (E s) := fun s hs =>
      radialProj_eq_self (by rw [norm_matToE4]; exact hE.bound s hs)
    have hE_good : GoodM (fun s => matToE4 (E s)) := by
      refine ⟨fun s hs => ⟨by rw [trace_matToE4]; exact hE.trace s ⟨le_trans ht₀_nn hs.1, hs.2⟩,
        by rw [norm_matToE4]; exact hE.bound s ⟨le_trans ht₀_nn hs.1, hs.2⟩⟩, fun s hs r hr => ?_⟩
      rw [← matToE4_sub, norm_matToE4]
      exact hE.lip s ⟨le_trans (le_max_right 0 a) hs.1, hs.2⟩ r ⟨le_trans (le_max_right 0 a) hr.1, hr.2⟩
    have hE1_toL2 : toL2 (E1 E) ((hE1_cont E hE.cont).mono (Icc_subset_Icc ht₀_nn le_rfl)) =
        toL2 (fun s => matToE4 (E s)) (hGoodM_cont _ hE_good) := by
      apply Lp.ext
      simp only [toL2]
      filter_upwards [(memLp_of_continuousOn_compact isCompact_Icc measurableSet_Icc
          ((hE1_cont E hE.cont).mono (Icc_subset_Icc ht₀_nn le_rfl))).coeFn_toLp,
        (memLp_of_continuousOn_compact isCompact_Icc measurableSet_Icc
          (hGoodM_cont _ hE_good)).coeFn_toLp,
        ae_restrict_mem measurableSet_Icc] with s h1 h2 hs
      rw [h1, h2, hE1_eq s ⟨le_trans ht₀_nn hs.1, hs.2⟩]
    have hproj_eq_L2 : toL2 (projI E) (hGoodM_cont _ (hprojI_good E hE.cont)) =
        toL2 (fun s => matToE4 (E s)) (hGoodM_cont _ hE_good) := by
      rw [hprojI_L2 E hE.cont, hE1_toL2]
      exact hP_id _ ⟨_, hE_good, rfl⟩
    have hproj_eq : ∀ s ∈ I, projI E s = matToE4 (E s) :=
      eqOn_Icc_of_L2_eq ht₀_lt (hGoodM_cont _ (hprojI_good E hE.cont)) (hGoodM_cont _ hE_good)
        hproj_eq_L2
    show e4ToMat (pmE4 E t) = E t
    rw [hpmE4_eq_on_Icc0 E hE.cont t ht]
    split_ifs with hle
    · rw [hproj_eq t₀ ⟨le_rfl, ht₀_lt.le⟩, hE1_eq t₀ ⟨ht₀_nn, ht₀_lt.le⟩, sub_self, add_zero,
        hE1_eq t ht, radialProj_eq_self (by rw [norm_matToE4]; exact hE.bound t ht), e4ToMat_matToE4]
    · rw [hproj_eq t ⟨le_of_not_ge hle, ht.2⟩, e4ToMat_matToE4]
  · -- (3) Uniform continuity modulus
    obtain ⟨η₁, hη₁, hproj_η⟩ := hprojI_unif (ε / 3) (by positivity)
    refine ⟨min η₁ (ε / 3), lt_min hη₁ (by positivity), fun E E' hEc _ hE'c _ hEE' t ht => ?_⟩
    have hEE'_1 : ∀ s ∈ Icc 0 T, frob (E s - E' s) ≤ η₁ := fun s hs => (hEE' s hs).trans (min_le_left _ _)
    have hEE'_2 : ∀ s ∈ Icc 0 T, frob (E s - E' s) ≤ ε / 3 := fun s hs => (hEE' s hs).trans (min_le_right _ _)
    have hE1_diff : ∀ s ∈ Icc 0 T, ‖E1 E s - E1 E' s‖ ≤ ε / 3 := fun s hs =>
      (radialProj_lipschitz hρ _ _).trans (by rw [← matToE4_sub, norm_matToE4]; exact hEE'_2 s hs)
    have hproj_diff : ∀ s ∈ I, ‖projI E s - projI E' s‖ ≤ ε / 3 := hproj_η E E' hEc hE'c hEE'_1
    show frob (e4ToMat (pmE4 E t) - e4ToMat (pmE4 E' t)) ≤ ε
    rw [← norm_matToE4, matToE4_sub, matToE4_e4ToMat, matToE4_e4ToMat,
      hpmE4_eq_on_Icc0 E hEc t ht, hpmE4_eq_on_Icc0 E' hE'c t ht]
    split_ifs with hle
    · refine (radialProj_lipschitz hρ _ _).trans ?_
      have heq : (E1 E t + (projI E t₀ - E1 E t₀)) - (E1 E' t + (projI E' t₀ - E1 E' t₀)) =
          (E1 E t - E1 E' t) + (projI E t₀ - projI E' t₀) - (E1 E t₀ - E1 E' t₀) := by abel
      rw [heq]
      calc ‖(E1 E t - E1 E' t) + (projI E t₀ - projI E' t₀) - (E1 E t₀ - E1 E' t₀)‖
          ≤ ‖(E1 E t - E1 E' t) + (projI E t₀ - projI E' t₀)‖ + ‖E1 E t₀ - E1 E' t₀‖ := norm_sub_le _ _
        _ ≤ ‖E1 E t - E1 E' t‖ + ‖projI E t₀ - projI E' t₀‖ + ‖E1 E t₀ - E1 E' t₀‖ :=
            add_le_add (norm_add_le _ _) le_rfl
        _ ≤ ε / 3 + ε / 3 + ε / 3 :=
            add_le_add (add_le_add (hE1_diff t ht) (hproj_diff t₀ ⟨le_rfl, ht₀_lt.le⟩))
              (hE1_diff t₀ ⟨ht₀_nn, ht₀_lt.le⟩)
        _ = ε := by ring
    · exact (hproj_diff t ⟨le_of_not_ge hle, ht.2⟩).trans (by linarith)

/-! ### 3. `exists_projV` (`sqg.tex` line 889) -/

/-- Identification `ℝ × ℝ ≃ₗᵢ EuclideanSpace ℝ (Fin 2)` for `L²(sqr ρ)`. -/
private def pToE2 (v : ℝ × ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![v.1, v.2]

private lemma norm_pToE2_le (v : ℝ × ℝ) : ‖pToE2 v‖ ≤ √2 * ‖v‖ := by
  rw [EuclideanSpace.norm_eq]
  simp only [Fin.sum_univ_two, pToE2, WithLp.ofLp_toLp, Matrix.cons_val_zero,
    Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
  have h1 : v.1 ^ 2 ≤ ‖v‖ ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (norm_fst_le v) 2
  have h2 : v.2 ^ 2 ≤ ‖v‖ ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (norm_snd_le v) 2
  calc √(v.1 ^ 2 + v.2 ^ 2) ≤ √(2 * ‖v‖ ^ 2) := Real.sqrt_le_sqrt (by linarith)
    _ = √2 * ‖v‖ := by rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (norm_nonneg v)]

private lemma norm_le_pToE2 (v : ℝ × ℝ) : ‖v‖ ≤ ‖pToE2 v‖ := by
  rw [EuclideanSpace.norm_eq, Prod.norm_def]
  simp only [Fin.sum_univ_two, pToE2, WithLp.ofLp_toLp, Matrix.cons_val_zero,
    Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
  exact max_le (by rw [← Real.sqrt_sq (abs_nonneg v.1), sq_abs]; exact Real.sqrt_le_sqrt (by nlinarith))
    (by rw [← Real.sqrt_sq (abs_nonneg v.2), sq_abs]; exact Real.sqrt_le_sqrt (by nlinarith))

private lemma pToE2_add (u v : ℝ × ℝ) : pToE2 (u + v) = pToE2 u + pToE2 v := by
  ext i; fin_cases i <;> rfl

private lemma pToE2_sub (u v : ℝ × ℝ) : pToE2 (u - v) = pToE2 u - pToE2 v := by
  ext i; fin_cases i <;> rfl

private lemma pToE2_smul (c : ℝ) (v : ℝ × ℝ) : pToE2 (c • v) = c • pToE2 v := by
  ext i; fin_cases i <;> rfl

private lemma continuous_pToE2 : Continuous pToE2 :=
  (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
    (continuous_pi fun i => by fin_cases i <;> [exact continuous_fst; exact continuous_snd])

private lemma sqr_eq_prod (ρ : ℝ) : sqr ρ = Icc (-ρ) ρ ×ˢ Icc (-ρ) ρ := by
  ext ⟨x, y⟩; simp only [sqr, mem_ofPred_eq, abs_le, mem_prod, mem_Icc]

private lemma isCompact_sqr (ρ : ℝ) : IsCompact (sqr ρ) := by
  rw [sqr_eq_prod]; exact isCompact_Icc.prod isCompact_Icc

private lemma measurableSet_sqr (ρ : ℝ) : MeasurableSet (sqr ρ) := by
  rw [sqr_eq_prod]; exact measurableSet_Icc.prod measurableSet_Icc

private lemma convex_sqr (ρ : ℝ) : Convex ℝ (sqr ρ) := by
  rw [sqr_eq_prod]; exact (convex_Icc (-ρ) ρ).prod (convex_Icc (-ρ) ρ)

private lemma uniqueDiffOn_sqr' {ρ : ℝ} (hρ : 0 < ρ) : UniqueDiffOn ℝ (sqr ρ) := by
  rw [sqr_eq_prod]
  exact (uniqueDiffOn_Icc (by linarith : -ρ < ρ)).prod (uniqueDiffOn_Icc (by linarith : -ρ < ρ))

private lemma volume_real_sqr {ρ : ℝ} (hρ : 0 < ρ) : volume.real (sqr ρ) = (2 * ρ) ^ 2 := by
  rw [sqr_eq_prod, Measure.real, Measure.volume_eq_prod, Measure.prod_prod, ENNReal.toReal_mul,
    Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
  ring

/-- Two continuous functions on `sqr ρ` (`0 < ρ`) with equal `L²(sqr ρ)` images agree on `sqr ρ`. -/
private lemma eqOn_sqr_of_L2_eq {ρ : ℝ} (hρ : 0 < ρ) {f g : ℝ × ℝ → ℝ × ℝ}
    (hf : ContinuousOn f (sqr ρ)) (hg : ContinuousOn g (sqr ρ))
    (hL2 : (memLp_of_continuousOn_compact (μ := volume) (isCompact_sqr ρ) (measurableSet_sqr ρ)
        (continuous_pToE2.comp_continuousOn hf)).toLp (pToE2 ∘ f) =
      (memLp_of_continuousOn_compact (μ := volume) (isCompact_sqr ρ) (measurableSet_sqr ρ)
        (continuous_pToE2.comp_continuousOn hg)).toLp (pToE2 ∘ g)) :
    ∀ p ∈ sqr ρ, f p = g p := by
  have hint0 : ∫ p in sqr ρ, ‖pToE2 (f p) - pToE2 (g p)‖ ^ 2 = 0 := by
    change ∫ p in sqr ρ, ‖(pToE2 ∘ f) p - (pToE2 ∘ g) p‖ ^ 2 = 0
    rw [← L2_norm_sub_sq
      (memLp_of_continuousOn_compact (μ := volume) (isCompact_sqr ρ) (measurableSet_sqr ρ)
        (continuous_pToE2.comp_continuousOn hf))
      (memLp_of_continuousOn_compact (μ := volume) (isCompact_sqr ρ) (measurableSet_sqr ρ)
        (continuous_pToE2.comp_continuousOn hg)), hL2, sub_self, norm_zero, zero_pow (by norm_num)]
  intro p hp
  by_contra hne
  set r : ℝ := ‖pToE2 (f p) - pToE2 (g p)‖
  have hr : 0 < r := lt_of_lt_of_le (norm_pos_iff.2 (sub_ne_zero.2 hne))
    (by show ‖f p - g p‖ ≤ ‖pToE2 (f p) - pToE2 (g p)‖; rw [← pToE2_sub]; exact norm_le_pToE2 _)
  have hc : ContinuousOn (fun q => ‖pToE2 (f q) - pToE2 (g q)‖) (sqr ρ) :=
    ((continuous_pToE2.comp_continuousOn hf).sub (continuous_pToE2.comp_continuousOn hg)).norm
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.1 (hc p hp) (r / 2) (by positivity)
  set u₁ := max (-ρ) (p.1 - δ / 2); set v₁ := min ρ (p.1 + δ / 2)
  set u₂ := max (-ρ) (p.2 - δ / 2); set v₂ := min ρ (p.2 + δ / 2)
  rw [sqr_eq_prod] at hp
  have huv1 : u₁ < v₁ := by
    simp only [u₁, v₁, max_lt_iff, lt_min_iff]
    exact ⟨⟨by linarith [hp.1.1, hp.1.2, hδ, hρ], by linarith [hp.1.1, hp.1.2, hδ, hρ]⟩,
      ⟨by linarith [hp.1.1, hp.1.2, hδ, hρ], by linarith [hp.1.1, hp.1.2, hδ, hρ]⟩⟩
  have huv2 : u₂ < v₂ := by
    simp only [u₂, v₂, max_lt_iff, lt_min_iff]
    exact ⟨⟨by linarith [hp.2.1, hp.2.2, hδ, hρ], by linarith [hp.2.1, hp.2.2, hδ, hρ]⟩,
      ⟨by linarith [hp.2.1, hp.2.2, hδ, hρ], by linarith [hp.2.1, hp.2.2, hδ, hρ]⟩⟩
  set R : Set (ℝ × ℝ) := Icc u₁ v₁ ×ˢ Icc u₂ v₂
  have hR_sub : R ⊆ sqr ρ := fun q hq => by
    rw [sqr_eq_prod]
    exact ⟨⟨le_trans (le_max_left _ _) hq.1.1, le_trans hq.1.2 (min_le_left _ _)⟩,
      ⟨le_trans (le_max_left _ _) hq.2.1, le_trans hq.2.2 (min_le_left _ _)⟩⟩
  have hge : ∀ q ∈ R, (r / 2) ^ 2 ≤ ‖pToE2 (f q) - pToE2 (g q)‖ ^ 2 := by
    intro q hq
    have hqp : dist q p < δ := by
      rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, abs_lt, abs_lt]
      have h1a : p.1 - δ / 2 ≤ q.1 := le_trans (le_max_right _ _) hq.1.1
      have h1b : q.1 ≤ p.1 + δ / 2 := le_trans hq.1.2 (min_le_right _ _)
      have h2a : p.2 - δ / 2 ≤ q.2 := le_trans (le_max_right _ _) hq.2.1
      have h2b : q.2 ≤ p.2 + δ / 2 := le_trans hq.2.2 (min_le_right _ _)
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    have hdiff := hball (hR_sub hq) hqp
    rw [Real.dist_eq] at hdiff
    exact pow_le_pow_left₀ (by positivity) (by linarith [(abs_lt.1 hdiff).1]) 2
  have hR_comp : IsCompact R := isCompact_Icc.prod isCompact_Icc
  have hR_meas : MeasurableSet R := measurableSet_Icc.prod measurableSet_Icc
  have hmono1 : ∫ q in R, (r / 2) ^ 2 ≤ ∫ q in R, ‖pToE2 (f q) - pToE2 (g q)‖ ^ 2 :=
    setIntegral_mono_on (continuousOn_const.integrableOn_compact hR_comp)
      (((hc.pow 2).mono hR_sub).integrableOn_compact hR_comp) hR_meas hge
  have hmono2 : ∫ q in R, ‖pToE2 (f q) - pToE2 (g q)‖ ^ 2 ≤ ∫ q in sqr ρ, ‖pToE2 (f q) - pToE2 (g q)‖ ^ 2 :=
    setIntegral_mono_set ((hc.pow 2).integrableOn_compact (isCompact_sqr ρ))
      (ae_of_all _ fun _ => sq_nonneg _) (Eventually.of_forall hR_sub)
  have hvolR : volume.real R = (v₁ - u₁) * (v₂ - u₂) := by
    rw [Measure.real, Measure.volume_eq_prod, Measure.prod_prod, ENNReal.toReal_mul,
      Real.volume_Icc, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith),
      ENNReal.toReal_ofReal (by linarith)]
  rw [setIntegral_const, smul_eq_mul, hvolR] at hmono1
  have hpos : 0 < (v₁ - u₁) * (v₂ - u₂) * (r / 2) ^ 2 := by positivity
  linarith

/-- Passing `HasFDerivWithinAt` to a pointwise filter limit on a convex set `S`, under uniform
Lipschitz bounds on the derivatives. -/
private lemma hasFDerivWithinAt_of_tendsto_of_lipschitz_on
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {S : Set E} (hS : Convex ℝ S) {ι : Type*} {l : Filter ι} [l.NeBot]
    {f : ι → E → F} {f' : ι → E → E →L[ℝ] F} {g : E → F} {g' : E → E →L[ℝ] F} {L : ℝ}
    (hL_nn : 0 ≤ L)
    (hf : ∀ᶠ n in l, ∀ y ∈ S, HasFDerivWithinAt (f n) (f' n y) S y)
    (hL : ∀ᶠ n in l, ∀ y ∈ S, ∀ z ∈ S, ‖f' n y - f' n z‖ ≤ L * ‖y - z‖)
    (hfg : ∀ y ∈ S, Tendsto (fun n => f n y) l (𝓝 (g y)))
    (hfg' : ∀ y ∈ S, Tendsto (fun n => f' n y) l (𝓝 (g' y)))
    {x : E} (hx : x ∈ S) :
    HasFDerivWithinAt g (g' x) S x := by
  have hquad : ∀ y ∈ S, ‖g y - g x - g' x (y - x)‖ ≤ L * ‖y - x‖ * ‖y - x‖ := by
    intro y hy
    have htend : Tendsto (fun n => ‖f n y - f n x - f' n x (y - x)‖) l
        (𝓝 ‖g y - g x - g' x (y - x)‖) := by
      have h1 := ((hfg y hy).sub (hfg x hx)).sub
        (((ContinuousLinearMap.apply ℝ F (y - x)).continuous.tendsto _).comp (hfg' x hx))
      exact h1.norm
    refine le_of_tendsto htend ?_
    filter_upwards [hf, hL] with n hfn hnL
    set seg := segment ℝ x y
    have hseg_sub : seg ⊆ S := hS.segment_subset hx hy
    have hdiff : ∀ z ∈ seg, HasFDerivWithinAt (fun w => f n w - f' n x w) (f' n z - f' n x) seg z := by
      intro z hz
      exact ((hfn z (hseg_sub hz)).sub (f' n x).hasFDerivWithinAt).mono hseg_sub
    have hbd : ∀ z ∈ seg, ‖f' n z - f' n x‖ ≤ L * ‖y - x‖ := by
      intro z hz
      obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
      have hsub : a • x + b • y - x = b • (y - x) := by
        have ha_eq : a = 1 - b := by linarith
        rw [ha_eq, sub_smul, one_smul, smul_sub]; abel
      calc ‖f' n (a • x + b • y) - f' n x‖
          ≤ L * ‖a • x + b • y - x‖ := hnL _ (hseg_sub ⟨a, b, ha, hb, hab, rfl⟩) x hx
        _ = L * (b * ‖y - x‖) := by rw [hsub, norm_smul, Real.norm_of_nonneg hb]
        _ ≤ L * (1 * ‖y - x‖) := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)) hL_nn
        _ = L * ‖y - x‖ := by ring
    have hmv := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le hdiff hbd (convex_segment x y)
      (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)
    have hrew : (f n y - f' n x y) - (f n x - f' n x x) = f n y - f n x - f' n x (y - x) := by
      rw [map_sub]; abel
    rwa [hrew] at hmv
  rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  set δ : ℝ := c / (L + 1)
  have hδ : 0 < δ := by positivity
  filter_upwards [inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Metric.ball_mem_nhds x hδ))]
    with y ⟨hyS, hyb⟩
  rw [Metric.mem_ball, dist_eq_norm] at hyb
  calc ‖g y - g x - g' x (y - x)‖ ≤ L * ‖y - x‖ * ‖y - x‖ := hquad y hyS
    _ ≤ (L + 1) * δ * ‖y - x‖ := mul_le_mul_of_nonneg_right
        (mul_le_mul (by linarith) hyb.le (norm_nonneg _) (by linarith)) (norm_nonneg _)
    _ = c * ‖y - x‖ := by simp only [δ]; field_simp

/-- A chain of `HasFDerivWithinAt` on a `UniqueDiffOn` set `S` produces a `ContDiffOn ℝ ∞`
function with the chain as its `iteratedFDerivWithin`. -/
private lemma contDiffOn_of_hasFDerivWithinAt_chain
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {S : Set E} (hS : UniqueDiffOn ℝ S) {f : E → F} {G : ∀ i : ℕ, E → E [×i]→L[ℝ] F}
    (h0 : ∀ z ∈ S, (G 0 z).curry0 = f z)
    (hG : ∀ i, ∀ z ∈ S, HasFDerivWithinAt (G i) (G (i + 1) z).curryLeft S z) :
    ContDiffOn ℝ ∞ f S ∧ ∀ i, ∀ z ∈ S, iteratedFDerivWithin ℝ i f S z = G i z := by
  have H : HasFTaylorSeriesUpToOn ∞ f (fun z i => G i z) S :=
    ⟨h0, fun m _ z hz => hG m z hz,
      fun m _ z hz => (hG m z hz).continuousWithinAt⟩
  exact ⟨H.contDiffOn, fun i z hz => (H.eq_iteratedFDerivWithin_of_uniqueDiffOn (mod_cast le_top) hS hz).symm⟩

private instance properSpace_multilinear_plane_vec (i : ℕ) :
    ProperSpace ((ℝ × ℝ) [×i]→L[ℝ] (ℝ × ℝ)) := by
  have : FiniteDimensional ℝ ((ℝ × ℝ) [×i]→L[ℝ] (ℝ × ℝ)) :=
    FiniteDimensional.of_injective
      (ContinuousMultilinearMap.toMultilinearMapLinear (R' := ℝ) (A := ℝ)
        (M₁ := fun _ : Fin i => ℝ × ℝ) (M₂ := ℝ × ℝ))
      ContinuousMultilinearMap.toMultilinearMap_injective
  exact FiniteDimensional.proper_real _

/-- Every ultrafilter on `GevreyAt ρ size CV d` converges uniformly on `sqr ρ` in every `Cᵏ`
to a limit in `GevreyAt ρ size CV d`. -/
private lemma gevreyAt_ultrafilter_limit {ρ size CV d : ℝ}
    (hρ : 0 < ρ) (hsize : 0 ≤ size) (hCV : 0 < CV) (hd : 0 < d)
    {ι : Type*} (𝒰 : Ultrafilter ι) {V : ι → ℝ × ℝ → ℝ × ℝ}
    (hV : ∀ᶠ n in (𝒰 : Filter ι), GevreyAt ρ size CV d (V n)) :
    ∃ W : ℝ × ℝ → ℝ × ℝ, GevreyAt ρ size CV d W ∧
      ∀ k : ℕ, ∀ ε > 0, ∀ᶠ n in (𝒰 : Filter ι), ∀ p ∈ sqr ρ,
        ‖iteratedFDerivWithin ℝ k (V n) (sqr ρ) p - iteratedFDerivWithin ℝ k W (sqr ρ) p‖ ≤ ε := by
  set S := sqr ρ
  have hS_conv : Convex ℝ S := convex_sqr ρ
  have hS_comp : IsCompact S := isCompact_sqr ρ
  have hS_uniq : UniqueDiffOn ℝ S := uniqueDiffOn_sqr' hρ
  let M : ℕ → ℝ := fun n => size * CV ^ (n + 1) * (n.factorial : ℝ) ^ 2 / d ^ n
  have hM_nn : ∀ n, 0 ≤ M n := fun n => by positivity
  -- Lipschitz bound on `iteratedFDerivWithin ℝ i (V n) S` over convex `S`
  have hV_lip : ∀ {U : ℝ × ℝ → ℝ × ℝ}, GevreyAt ρ size CV d U → ∀ i : ℕ, ∀ x ∈ S, ∀ y ∈ S,
      ‖iteratedFDerivWithin ℝ i U S x - iteratedFDerivWithin ℝ i U S y‖ ≤ M (i + 1) * ‖x - y‖ := by
    intro U hU i x hx y hy
    have hhd : ∀ z ∈ S, HasFDerivWithinAt (iteratedFDerivWithin ℝ i U S)
        (iteratedFDerivWithin ℝ (i + 1) U S z).curryLeft S z := fun z hz => by
      have hft := hU.smooth.ftaylorSeriesWithin hS_uniq
      exact hft.fderivWithin i (mod_cast ENat.natCast_lt_top i) z hz
    have hbd : ∀ z ∈ S, ‖(iteratedFDerivWithin ℝ (i + 1) U S z).curryLeft‖ ≤ M (i + 1) := fun z hz => by
      rw [ContinuousMultilinearMap.curryLeft_norm]; exact hU.bound (i + 1) z hz
    have hmv := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le hhd hbd hS_conv hy hx
    exact hmv
  -- Pointwise limits of all derivatives along `𝒰`
  have hex : ∀ (i : ℕ) (p : ℝ × ℝ), p ∈ S →
      ∃ G : (ℝ × ℝ) [×i]→L[ℝ] (ℝ × ℝ), ‖G‖ ≤ M i ∧
        Tendsto (fun n => iteratedFDerivWithin ℝ i (V n) S p) 𝒰 (𝓝 G) := by
    intro i p hp
    obtain ⟨G, hG, hle⟩ :=
      (isCompact_closedBall (0 : (ℝ × ℝ) [×i]→L[ℝ] (ℝ × ℝ)) (M i)).ultrafilter_le_nhds'
        (𝒰.map fun n => iteratedFDerivWithin ℝ i (V n) S p) (by
          rw [Ultrafilter.mem_map]
          refine mem_of_superset hV fun n hn => ?_
          simpa using hn.bound i p hp)
    exact ⟨G, by simpa using hG, hle⟩
  classical
  let G : ∀ i : ℕ, ℝ × ℝ → (ℝ × ℝ) [×i]→L[ℝ] (ℝ × ℝ) := fun i p =>
    if hp : p ∈ S then (hex i p hp).choose else 0
  have hGb : ∀ i, ∀ p ∈ S, ‖G i p‖ ≤ M i := fun i p hp => by
    simp only [G, hp, ↓reduceDIte]; exact (hex i p hp).choose_spec.1
  have hGt : ∀ i, ∀ p ∈ S, Tendsto (fun n => iteratedFDerivWithin ℝ i (V n) S p) 𝒰 (𝓝 (G i p)) :=
    fun i p hp => by simp only [G, hp, ↓reduceDIte]; exact (hex i p hp).choose_spec.2
  let W : ℝ × ℝ → ℝ × ℝ := fun p => (G 0 p).curry0
  have hW_pt : ∀ p ∈ S, Tendsto (fun n => V n p) 𝒰 (𝓝 (W p)) := fun p hp => by
    have h := ((continuousMultilinearCurryFin0 ℝ (ℝ × ℝ) (ℝ × ℝ)).continuous.tendsto _).comp (hGt 0 p hp)
    simpa [W, Function.comp_def] using h
  have hG_deriv : ∀ i, ∀ p ∈ S, HasFDerivWithinAt (G i) (G (i + 1) p).curryLeft S p := by
    intro i p hp
    refine hasFDerivWithinAt_of_tendsto_of_lipschitz_on hS_conv (hM_nn (i + 2))
      (f := fun n => iteratedFDerivWithin ℝ i (V n) S)
      (f' := fun n y => (iteratedFDerivWithin ℝ (i + 1) (V n) S y).curryLeft)
      (g := G i) (g' := fun y => (G (i + 1) y).curryLeft) ?_ ?_ (hGt i) ?_ hp
    · filter_upwards [hV] with n hn y hy
      exact (hn.smooth.ftaylorSeriesWithin hS_uniq).fderivWithin i (mod_cast ENat.natCast_lt_top i) y hy
    · filter_upwards [hV] with n hn y hy z hz
      have hsub := hV_lip hn (i + 1) y hy z hz
      have heq : (iteratedFDerivWithin ℝ (i + 1) (V n) S y).curryLeft -
          (iteratedFDerivWithin ℝ (i + 1) (V n) S z).curryLeft =
          (iteratedFDerivWithin ℝ (i + 1) (V n) S y -
            iteratedFDerivWithin ℝ (i + 1) (V n) S z).curryLeft := by
        ext v <;> simp
      rw [heq, ContinuousMultilinearMap.curryLeft_norm]
      exact hsub
    · intro y hy
      exact ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (i + 1) => ℝ × ℝ)
        (ℝ × ℝ)).continuous.tendsto _).comp (hGt (i + 1) y hy)
  obtain ⟨hW_sm, hW_fd⟩ := contDiffOn_of_hasFDerivWithinAt_chain hS_uniq (fun _ _ => rfl) hG_deriv
  have hW_odd : ∀ p ∈ S, W (-p) = -W p := by
    intro p hp
    have hneg_in : -p ∈ S := by simpa [S, sqr] using hp
    have h1 := hW_pt (-p) hneg_in
    have h2 : Tendsto (fun n => V n (-p)) 𝒰 (𝓝 (-W p)) :=
      ((hW_pt p hp).neg).congr' (hV.mono fun n hn => (hn.odd p hp).symm)
    exact tendsto_nhds_unique h1 h2
  have hW_gev : GevreyAt ρ size CV d W :=
    ⟨hW_sm, hW_odd, fun n p hp => by rw [hW_fd n p hp]; exact hGb n p hp⟩
  refine ⟨W, hW_gev, fun k ε hε => ?_⟩
  have hW_lip : ∀ x ∈ S, ∀ y ∈ S,
      ‖iteratedFDerivWithin ℝ k W S x - iteratedFDerivWithin ℝ k W S y‖ ≤ M (k + 1) * dist x y :=
    fun x hx y hy => by simpa [dist_eq_norm] using hV_lip hW_gev k x hx y hy
  exact tendstoUniformly_of_ultrafilter_equicont hS_comp (hM_nn (k + 1))
    (hV.mono fun n hn x hx y hy => by simpa [dist_eq_norm] using hV_lip hn k x hx y hy)
    hW_lip (fun p hp => by rw [hW_fd k p hp]; exact hGt k p hp) ε hε

/-- Proof of `SQG.exists_projV` (`sqg.tex` line 889): `L²(sqr ρ)` projection onto
`GevreyAt ρ size CV d`, uniformly continuous from `C⁰(sqr ρ)` to every `Cᵏ(sqr ρ)`. -/
theorem exists_projV_proof {ρ size CV d : ℝ} (hρ : 0 < ρ) (hsize : 0 ≤ size) (hCV : 0 < CV)
    (hd : 0 < d) :
    ∃ pr : (ℝ × ℝ → ℝ × ℝ) → (ℝ × ℝ → ℝ × ℝ),
      (∀ G : ℝ × ℝ → ℝ × ℝ, ContinuousOn G (sqr ρ) → GevreyAt ρ size CV d (pr G)) ∧
      (∀ G : ℝ × ℝ → ℝ × ℝ, GevreyAt ρ size CV d G → ∀ p ∈ sqr ρ, pr G p = G p) ∧
      (∀ k : ℕ, ∀ ε > 0, ∃ η > 0, ∀ G G' : ℝ × ℝ → ℝ × ℝ,
        ContinuousOn G (sqr ρ) → ContinuousOn G' (sqr ρ) →
        (∀ p ∈ sqr ρ, ‖G p - G' p‖ ≤ η) →
        ∀ p ∈ sqr ρ, ‖iteratedFDerivWithin ℝ k (pr G) (sqr ρ) p -
          iteratedFDerivWithin ℝ k (pr G') (sqr ρ) p‖ ≤ ε) := by
  set S := sqr ρ
  have hS_comp : IsCompact S := isCompact_sqr ρ
  have hS_meas : MeasurableSet S := measurableSet_sqr ρ
  have hS_uniq : UniqueDiffOn ℝ S := uniqueDiffOn_sqr' hρ
  let μ : Measure (ℝ × ℝ) := volume.restrict S
  let toL2 : ∀ (V : ℝ × ℝ → ℝ × ℝ), ContinuousOn V S → Lp (EuclideanSpace ℝ (Fin 2)) 2 μ :=
    fun V hV => (memLp_of_continuousOn_compact hS_comp hS_meas
      (continuous_pToE2.comp_continuousOn hV)).toLp (pToE2 ∘ V)
  let C_V : Set (Lp (EuclideanSpace ℝ (Fin 2)) 2 μ) :=
    {u | ∃ V, ∃ hV : GevreyAt ρ size CV d V, toL2 V hV.smooth.continuousOn = u}
  have hCV_ne : C_V.Nonempty := by
    have h0 : GevreyAt ρ size CV d (fun _ => 0) :=
      ⟨contDiffOn_const, fun _ _ => by simp, fun n p hp => by
        rw [show iteratedFDerivWithin ℝ n (fun _ : ℝ × ℝ => (0 : ℝ × ℝ)) S p = 0 by simp]
        simp; positivity⟩
    exact ⟨toL2 _ h0.smooth.continuousOn, _, h0, rfl⟩
  have hCV_conv : Convex ℝ C_V := by
    rintro u₁ ⟨V₁, hV₁, rfl⟩ u₂ ⟨V₂, hV₂, rfl⟩ a b ha hb hab
    let V : ℝ × ℝ → ℝ × ℝ := fun p => a • V₁ p + b • V₂ p
    have hV : GevreyAt ρ size CV d V := by
      refine ⟨(hV₁.smooth.const_smul a).add (hV₂.smooth.const_smul b), fun p hp => ?_, fun n p hp => ?_⟩
      · simp only [V, hV₁.odd p hp, hV₂.odd p hp, smul_neg]; abel
      · have h1 : ContDiffWithinAt ℝ n (a • V₁) S p :=
          (hV₁.smooth.const_smul a).contDiffWithinAt hp |>.of_le (mod_cast le_top)
        have h2 : ContDiffWithinAt ℝ n (b • V₂) S p :=
          (hV₂.smooth.const_smul b).contDiffWithinAt hp |>.of_le (mod_cast le_top)
        have hadd := iteratedFDerivWithin_add_apply h1 h2 hS_uniq hp
        have hs1 := iteratedFDerivWithin_const_smul_apply (i := n) (a := a)
          ((hV₁.smooth.contDiffWithinAt hp).of_le (mod_cast le_top)) hS_uniq hp
        have hs2 := iteratedFDerivWithin_const_smul_apply (i := n) (a := b)
          ((hV₂.smooth.contDiffWithinAt hp).of_le (mod_cast le_top)) hS_uniq hp
        change ‖iteratedFDerivWithin ℝ n (a • V₁ + b • V₂) S p‖ ≤ _
        rw [hadd, hs1, hs2]
        calc ‖a • iteratedFDerivWithin ℝ n V₁ S p + b • iteratedFDerivWithin ℝ n V₂ S p‖
            ≤ a * ‖iteratedFDerivWithin ℝ n V₁ S p‖ + b * ‖iteratedFDerivWithin ℝ n V₂ S p‖ := by
              refine (norm_add_le _ _).trans ?_
              rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
          _ ≤ a * (size * CV ^ (n + 1) * (n.factorial : ℝ) ^ 2 / d ^ n) +
              b * (size * CV ^ (n + 1) * (n.factorial : ℝ) ^ 2 / d ^ n) :=
              add_le_add (mul_le_mul_of_nonneg_left (hV₁.bound n p hp) ha)
                (mul_le_mul_of_nonneg_left (hV₂.bound n p hp) hb)
          _ = size * CV ^ (n + 1) * (n.factorial : ℝ) ^ 2 / d ^ n := by
              linear_combination (size * CV ^ (n + 1) * (n.factorial : ℝ) ^ 2 / d ^ n) * hab
    refine ⟨V, hV, ?_⟩
    apply Lp.ext
    simp only [toL2]
    filter_upwards
      [(memLp_of_continuousOn_compact hS_comp hS_meas (continuous_pToE2.comp_continuousOn hV.smooth.continuousOn)).coeFn_toLp,
       Lp.coeFn_add (a • (memLp_of_continuousOn_compact hS_comp hS_meas (continuous_pToE2.comp_continuousOn hV₁.smooth.continuousOn)).toLp (pToE2 ∘ V₁))
         (b • (memLp_of_continuousOn_compact hS_comp hS_meas (continuous_pToE2.comp_continuousOn hV₂.smooth.continuousOn)).toLp (pToE2 ∘ V₂)),
       Lp.coeFn_smul a ((memLp_of_continuousOn_compact hS_comp hS_meas (continuous_pToE2.comp_continuousOn hV₁.smooth.continuousOn)).toLp (pToE2 ∘ V₁)),
       Lp.coeFn_smul b ((memLp_of_continuousOn_compact hS_comp hS_meas (continuous_pToE2.comp_continuousOn hV₂.smooth.continuousOn)).toLp (pToE2 ∘ V₂)),
       (memLp_of_continuousOn_compact hS_comp hS_meas (continuous_pToE2.comp_continuousOn hV₁.smooth.continuousOn)).coeFn_toLp,
       (memLp_of_continuousOn_compact hS_comp hS_meas (continuous_pToE2.comp_continuousOn hV₂.smooth.continuousOn)).coeFn_toLp] with
      p h1 h2 h3 h4 h5 h6
    simp only [h1, h2, Pi.add_apply, h3, h4, Pi.smul_apply, h5, h6, Function.comp_apply, V,
      pToE2_add, pToE2_smul]
  have hCV_compact : IsCompact C_V := by
    rw [isCompact_iff_ultrafilter_le_nhds]
    intro 𝒰 h𝒰
    classical
    let rep : Lp (EuclideanSpace ℝ (Fin 2)) 2 μ → ℝ × ℝ → ℝ × ℝ := fun u =>
      if h : u ∈ C_V then h.choose else fun _ => 0
    have hrep_gev : ∀ u ∈ C_V, GevreyAt ρ size CV d (rep u) := fun u hu => by
      simp only [rep, hu, ↓reduceDIte]; exact hu.choose_spec.choose
    have hrep_eq : ∀ u (hu : u ∈ C_V), toL2 (rep u) (hrep_gev u hu).smooth.continuousOn = u := fun u hu => by
      simp only [rep, hu, ↓reduceDIte]; exact hu.choose_spec.choose_spec
    have hCV_mem : C_V ∈ (𝒰 : Filter _) := le_principal_iff.1 h𝒰
    obtain ⟨W, hW_gev, hW_unif⟩ := gevreyAt_ultrafilter_limit hρ hsize hCV hd 𝒰
      (mem_of_superset hCV_mem hrep_gev)
    refine ⟨toL2 W hW_gev.smooth.continuousOn, ⟨W, hW_gev, rfl⟩, ?_⟩
    change Tendsto id (𝒰 : Filter _) (𝓝 (toL2 W hW_gev.smooth.continuousOn))
    rw [Metric.tendsto_nhds]
    intro ε hε
    set δ : ℝ := ε / (2 * √2 * (2 * ρ))
    have hδ : 0 < δ := by positivity
    filter_upwards [hCV_mem, hW_unif 0 δ hδ] with u hu hu_unif
    rw [dist_eq_norm, ← hrep_eq u hu]
    have hsq : ‖toL2 (rep u) (hrep_gev u hu).smooth.continuousOn - toL2 W hW_gev.smooth.continuousOn‖ ^ 2 ≤
        (ε / 2) ^ 2 := by
      rw [L2_norm_sub_sq]
      have hpt : ∀ p ∈ S, ‖pToE2 (rep u p) - pToE2 (W p)‖ ^ 2 ≤ (√2 * δ) ^ 2 := by
        intro p hp
        have h0 := hu_unif p hp
        have hdiff0 : iteratedFDerivWithin ℝ 0 (fun q => rep u q - W q) S p =
            iteratedFDerivWithin ℝ 0 (rep u) S p - iteratedFDerivWithin ℝ 0 W S p := by
          ext m <;> simp
        have hnorm0 : ‖rep u p - W p‖ ≤ δ := by
          have : ‖iteratedFDerivWithin ℝ 0 (rep u) S p - iteratedFDerivWithin ℝ 0 W S p‖ = ‖rep u p - W p‖ := by
            rw [← hdiff0, norm_iteratedFDerivWithin_zero]
          linarith
        rw [← pToE2_sub]
        exact pow_le_pow_left₀ (norm_nonneg _)
          ((norm_pToE2_le _).trans (mul_le_mul_of_nonneg_left hnorm0 (Real.sqrt_nonneg 2))) 2
      have hmono := setIntegral_mono_on
        (((continuous_pToE2.comp_continuousOn (hrep_gev u hu).smooth.continuousOn).sub
          (continuous_pToE2.comp_continuousOn hW_gev.smooth.continuousOn)).norm.pow 2
          |>.integrableOn_compact (μ := volume) hS_comp)
        (continuousOn_const.integrableOn_compact (μ := volume) hS_comp) hS_meas hpt
      rw [setIntegral_const, smul_eq_mul, volume_real_sqr hρ] at hmono
      refine hmono.trans_eq ?_
      simp only [δ]; field_simp
    have hnn := norm_nonneg (toL2 (rep u) (hrep_gev u hu).smooth.continuousOn -
      toL2 W hW_gev.smooth.continuousOn)
    have hle2 : ‖toL2 (rep u) (hrep_gev u hu).smooth.continuousOn -
        toL2 W hW_gev.smooth.continuousOn‖ ≤ ε / 2 := by nlinarith
    dsimp only [id]; linarith
  obtain ⟨P_H, hP_mem, hP_id, hP_lip⟩ := exists_hilbert_proj hCV_ne hCV_compact.isComplete hCV_conv
  classical
  let pr : (ℝ × ℝ → ℝ × ℝ) → ℝ × ℝ → ℝ × ℝ := fun G =>
    if hG : ContinuousOn G S then (hP_mem (toL2 G hG)).choose else fun _ => 0
  have hpr_gev : ∀ G (hG : ContinuousOn G S), GevreyAt ρ size CV d (pr G) := fun G hG => by
    simp only [pr, hG, ↓reduceDIte]; exact (hP_mem (toL2 G hG)).choose_spec.choose
  have hpr_L2 : ∀ G (hG : ContinuousOn G S),
      toL2 (pr G) (hpr_gev G hG).smooth.continuousOn = P_H (toL2 G hG) := fun G hG => by
    simp only [pr, hG, ↓reduceDIte]; exact (hP_mem (toL2 G hG)).choose_spec.choose_spec
  refine ⟨pr, hpr_gev, fun G hG => ?_, fun k ε hε => ?_⟩
  · -- Retraction on `GevreyAt`
    have hL2 : toL2 (pr G) (hpr_gev G hG.smooth.continuousOn).smooth.continuousOn =
        toL2 G hG.smooth.continuousOn := by
      rw [hpr_L2 G hG.smooth.continuousOn]
      exact hP_id _ ⟨G, hG, rfl⟩
    exact eqOn_sqr_of_L2_eq hρ (hpr_gev G hG.smooth.continuousOn).smooth.continuousOn
      hG.smooth.continuousOn hL2
  · -- Uniform continuity from `C⁰(sqr ρ)` to `Cᵏ(sqr ρ)` by ultrafilter compactness contradiction
    by_contra hcon
    push Not at hcon
    have hseq : ∀ n : ℕ, ∃ G G' : ℝ × ℝ → ℝ × ℝ, ContinuousOn G S ∧ ContinuousOn G' S ∧
        (∀ p ∈ S, ‖G p - G' p‖ ≤ 1 / ((n : ℝ) + 1)) ∧
        ∃ p ∈ S, ε < ‖iteratedFDerivWithin ℝ k (pr G) S p - iteratedFDerivWithin ℝ k (pr G') S p‖ := by
      intro n
      obtain ⟨G, G', hG, hG', hbd, p, hp, hgt⟩ := hcon (1 / ((n : ℝ) + 1)) (by positivity)
      exact ⟨G, G', hG, hG', hbd, p, hp, hgt⟩
    choose Gn Gn' hGn hGn' hdiff pn hpn hgt using hseq
    let 𝒰 : Ultrafilter ℕ := Ultrafilter.of atTop
    have h𝒰_le : (𝒰 : Filter ℕ) ≤ atTop := Ultrafilter.of_le atTop
    obtain ⟨W, hW_gev, hW_unif⟩ := gevreyAt_ultrafilter_limit hρ hsize hCV hd 𝒰
      (Eventually.of_forall fun n => hpr_gev (Gn n) (hGn n))
    obtain ⟨W', hW'_gev, hW'_unif⟩ := gevreyAt_ultrafilter_limit hρ hsize hCV hd 𝒰
      (Eventually.of_forall fun n => hpr_gev (Gn' n) (hGn' n))
    -- Show `toL2 W = toL2 W'`, hence `W = W'` on `S`
    have hL2_W_eq : toL2 W hW_gev.smooth.continuousOn = toL2 W' hW'_gev.smooth.continuousOn := by
      have hnorm0 : ‖toL2 W hW_gev.smooth.continuousOn - toL2 W' hW'_gev.smooth.continuousOn‖ = 0 := by
        refine le_antisymm ?_ (norm_nonneg _)
        refine le_of_forall_pos_le_add fun η hη => ?_
        rw [zero_add]
        set δ : ℝ := η / (3 * √2 * (2 * ρ))
        have hδ : 0 < δ := by positivity
        have hL2_small : ∀ {U V : ℝ × ℝ → ℝ × ℝ} (hU : ContinuousOn U S) (hV : ContinuousOn V S),
            (∀ p ∈ S, ‖U p - V p‖ ≤ δ) → ‖toL2 U hU - toL2 V hV‖ ≤ η / 3 := by
          intro U V hU hV hUV
          have hsq : ‖toL2 U hU - toL2 V hV‖ ^ 2 ≤ (η / 3) ^ 2 := by
            rw [L2_norm_sub_sq]
            have hmono := setIntegral_mono_on
              (((continuous_pToE2.comp_continuousOn hU).sub
                (continuous_pToE2.comp_continuousOn hV)).norm.pow 2 |>.integrableOn_compact (μ := volume) hS_comp)
              (continuousOn_const.integrableOn_compact (μ := volume) hS_comp) hS_meas fun p hp => by
                show ‖pToE2 (U p) - pToE2 (V p)‖ ^ 2 ≤ (√2 * δ) ^ 2
                rw [← pToE2_sub]
                exact pow_le_pow_left₀ (norm_nonneg _)
                  ((norm_pToE2_le _).trans (mul_le_mul_of_nonneg_left (hUV p hp) (Real.sqrt_nonneg 2))) 2
            rw [setIntegral_const, smul_eq_mul, volume_real_sqr hρ] at hmono
            refine hmono.trans_eq ?_
            simp only [δ]; field_simp
          nlinarith [norm_nonneg (toL2 U hU - toL2 V hV)]
        have hsmall_n : ∀ᶠ n : ℕ in (𝒰 : Filter ℕ), 1 / ((n : ℝ) + 1) ≤ δ := by
          refine h𝒰_le ?_
          change ∀ᶠ n : ℕ in atTop, 1 / ((n : ℝ) + 1) ≤ δ
          rw [eventually_atTop]
          refine ⟨Nat.ceil (1 / δ), fun n hn => ?_⟩
          have h1 : 1 / δ ≤ (n : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.2 hn)
          rw [div_le_iff₀ (by positivity)]
          have := (div_le_iff₀ hδ).1 h1
          nlinarith
        have hev := (hW_unif 0 δ hδ).and ((hW'_unif 0 δ hδ).and hsmall_n)
        obtain ⟨n, hnW, hnW', hnδ⟩ := hev.exists
        set uW := toL2 W hW_gev.smooth.continuousOn
        set uW' := toL2 W' hW'_gev.smooth.continuousOn
        set uGn := toL2 (pr (Gn n)) (hpr_gev _ (hGn n)).smooth.continuousOn
        set uGn' := toL2 (pr (Gn' n)) (hpr_gev _ (hGn' n)).smooth.continuousOn
        have h1 : ‖uGn - uW‖ ≤ η / 3 :=
          hL2_small (hpr_gev _ (hGn n)).smooth.continuousOn hW_gev.smooth.continuousOn fun p hp => by
            have := hnW p hp
            have heq : ‖iteratedFDerivWithin ℝ 0 (pr (Gn n)) S p - iteratedFDerivWithin ℝ 0 W S p‖ =
                ‖pr (Gn n) p - W p‖ := by
              have hd0 : iteratedFDerivWithin ℝ 0 (fun q => pr (Gn n) q - W q) S p =
                  iteratedFDerivWithin ℝ 0 (pr (Gn n)) S p - iteratedFDerivWithin ℝ 0 W S p := by
                ext m <;> simp
              rw [← hd0, norm_iteratedFDerivWithin_zero]
            linarith
        have h2 : ‖uGn' - uW'‖ ≤ η / 3 :=
          hL2_small (hpr_gev _ (hGn' n)).smooth.continuousOn hW'_gev.smooth.continuousOn fun p hp => by
            have := hnW' p hp
            have heq : ‖iteratedFDerivWithin ℝ 0 (pr (Gn' n)) S p - iteratedFDerivWithin ℝ 0 W' S p‖ =
                ‖pr (Gn' n) p - W' p‖ := by
              have hd0 : iteratedFDerivWithin ℝ 0 (fun q => pr (Gn' n) q - W' q) S p =
                  iteratedFDerivWithin ℝ 0 (pr (Gn' n)) S p - iteratedFDerivWithin ℝ 0 W' S p := by
                ext m <;> simp
              rw [← hd0, norm_iteratedFDerivWithin_zero]
            linarith
        have h3 : ‖uGn - uGn'‖ ≤ η / 3 := by
          simp only [uGn, uGn']
          rw [hpr_L2 (Gn n) (hGn n), hpr_L2 (Gn' n) (hGn' n)]
          exact (hP_lip _ _).trans (hL2_small (hGn n) (hGn' n) fun p hp => (hdiff n p hp).trans hnδ)
        have htri : uW - uW' = -(uGn - uW) + (uGn - uGn') + (uGn' - uW') := by abel
        change ‖uW - uW'‖ ≤ η
        rw [htri]
        calc ‖-(uGn - uW) + (uGn - uGn') + (uGn' - uW')‖
            ≤ ‖-(uGn - uW) + (uGn - uGn')‖ + ‖uGn' - uW'‖ := norm_add_le _ _
          _ ≤ ‖uGn - uW‖ + ‖uGn - uGn'‖ + ‖uGn' - uW'‖ := by
              gcongr; exact (norm_add_le _ _).trans (by rw [norm_neg])
          _ ≤ η := by linarith
      exact sub_eq_zero.1 (norm_eq_zero.1 hnorm0)
    have hWW' : ∀ p ∈ S, W p = W' p :=
      eqOn_sqr_of_L2_eq hρ hW_gev.smooth.continuousOn hW'_gev.smooth.continuousOn hL2_W_eq
    have hfd_WW' : ∀ p ∈ S, iteratedFDerivWithin ℝ k W S p = iteratedFDerivWithin ℝ k W' S p :=
      fun p hp => iteratedFDerivWithin_congr hWW' hp k
    -- Contradict `ε < ‖D^k (pr (Gn n)) (pn n) - D^k (pr (Gn' n)) (pn n)‖`
    obtain ⟨n, hn1, hn2⟩ := ((hW_unif k (ε / 2) (by positivity)).and
      (hW'_unif k (ε / 2) (by positivity))).exists
    have h1 := hn1 (pn n) (hpn n)
    have h2 := hn2 (pn n) (hpn n)
    have h3 := hgt n
    rw [hfd_WW' (pn n) (hpn n)] at h1
    have htri : iteratedFDerivWithin ℝ k (pr (Gn n)) S (pn n) -
        iteratedFDerivWithin ℝ k (pr (Gn' n)) S (pn n) =
        (iteratedFDerivWithin ℝ k (pr (Gn n)) S (pn n) - iteratedFDerivWithin ℝ k W' S (pn n)) -
        (iteratedFDerivWithin ℝ k (pr (Gn' n)) S (pn n) - iteratedFDerivWithin ℝ k W' S (pn n)) := by
      abel
    rw [htri] at h3
    have hle := (norm_sub_le _ _).trans (add_le_add h1 h2)
    linarith

end ChoiceAux
