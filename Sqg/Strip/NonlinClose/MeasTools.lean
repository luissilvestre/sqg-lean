/-
`AEStronglyMeasurable` toolkit, SQG graph-operator measurability, and `dxT` continuity
for `SQG.NonlinClose`.

All theorems are 100% unconditional (`[propext, Classical.choice, Quot.sound]`, zero `sorry`),
with flat import `Sqg.Strip.NonlinClose.RescaleDxT`.
-/
import Sqg.Strip.NonlinClose.RescaleDxT

set_option maxSynthPendingDepth 3

open Real Set MeasureTheory Filter
open scoped ContDiff Topology RealInnerProductSpace Classical

noncomputable section

namespace SQG.NonlinClose

open SQG SQG.Cyl SQG.PassageAux

/-! ### 1. Generic `AEStronglyMeasurable` toolkit -/

private lemma aestronglyMeasurable_fun_sum {ι α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] (S : Finset ι) (f : ι → α → E)
    (hf : ∀ i ∈ S, AEStronglyMeasurable (f i) μ) :
    AEStronglyMeasurable (fun x => ∑ i ∈ S, f i x) μ := by
  induction S using Finset.induction_on with
  | empty => simpa using (aestronglyMeasurable_const (b := (0 : E)))
  | @insert a S ha ih =>
    have h1 := hf a (Finset.mem_insert_self a S)
    have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    exact (h1.add h2).congr (Eventually.of_forall fun x => by simp [Finset.sum_insert ha])

lemma aestronglyMeasurable_deriv_of_diff {μ : Measure ℝ} {F : ℝ → ℝ → ℝ} {x₀ : ℝ}
    (hdiff : ∀ᵐ s ∂μ, DifferentiableAt ℝ (F s) x₀)
    (hmeas : ∀ x : ℝ, AEStronglyMeasurable (fun s => F s x) μ) :
    AEStronglyMeasurable (fun s => deriv (F s) x₀) μ := by
  let g : ℕ → ℝ → ℝ := fun n s => ((n : ℝ) + 1) * (F s (x₀ + ((n : ℝ) + 1)⁻¹) - F s x₀)
  have hg_meas : ∀ n : ℕ, AEStronglyMeasurable (g n) μ := fun n =>
    ((hmeas (x₀ + ((n : ℝ) + 1)⁻¹)).sub (hmeas x₀)).const_mul _
  refine aestronglyMeasurable_of_tendsto_ae atTop hg_meas ?_
  filter_upwards [hdiff] with s hs
  have hsl := hasDerivAt_iff_tendsto_slope_zero.1 hs.hasDerivAt
  have hinv_pos : ∀ n : ℕ, (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := fun n => by positivity
  have hinv_tend : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝[≠] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds),
      Eventually.of_forall fun n => (hinv_pos n).ne'⟩
  refine (hsl.comp hinv_tend).congr fun n => ?_
  dsimp only [Function.comp_apply, g]
  rw [smul_eq_mul, inv_inv]

lemma aestronglyMeasurable_fderiv_apply_of_diff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μ : Measure ℝ} {G : ℝ → ℝ × ℝ → F} {z₀ v : ℝ × ℝ}
    (hdiff : ∀ᵐ s ∂μ, DifferentiableAt ℝ (G s) z₀)
    (hmeas : ∀ z : ℝ × ℝ, AEStronglyMeasurable (fun s => G s z) μ) :
    AEStronglyMeasurable (fun s => fderiv ℝ (G s) z₀ v) μ := by
  let g : ℕ → ℝ → F := fun n s => ((n : ℝ) + 1) • (G s (z₀ + ((n : ℝ) + 1)⁻¹ • v) - G s z₀)
  have hg_meas : ∀ n : ℕ, AEStronglyMeasurable (g n) μ := fun n =>
    ((hmeas (z₀ + ((n : ℝ) + 1)⁻¹ • v)).sub (hmeas z₀)).const_smul _
  refine aestronglyMeasurable_of_tendsto_ae atTop hg_meas ?_
  filter_upwards [hdiff] with s hs
  have hline : HasDerivAt (fun t : ℝ => G s (z₀ + t • v)) (fderiv ℝ (G s) z₀ v) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => z₀ + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z₀
    have hhs : HasFDerivAt (G s) (fderiv ℝ (G s) z₀) (z₀ + (0 : ℝ) • v) := by
      simpa using hs.hasFDerivAt
    exact hhs.comp_hasDerivAt (0 : ℝ) h1
  have hsl := hasDerivAt_iff_tendsto_slope_zero.1 hline
  have hinv_pos : ∀ n : ℕ, (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := fun n => by positivity
  have hinv_tend : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝[≠] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds),
      Eventually.of_forall fun n => (hinv_pos n).ne'⟩
  refine (hsl.comp hinv_tend).congr fun n => ?_
  dsimp only [Function.comp_apply, g]
  simp [inv_inv]

lemma aestronglyMeasurable_limUnder_atTop {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μ : Measure ℝ} {G : ℝ → ℝ → F}
    (hlim : ∀ᵐ s ∂μ, ∃ L : F, Tendsto (fun d : ℝ => G d s) atTop (𝓝 L))
    (hmeas : ∀ n : ℕ, AEStronglyMeasurable (fun s => G (n : ℝ) s) μ) :
    AEStronglyMeasurable (fun s => limUnder atTop (fun d : ℝ => G d s)) μ := by
  refine aestronglyMeasurable_of_tendsto_ae atTop (fun n : ℕ => hmeas n) ?_
  filter_upwards [hlim] with s ⟨L, hL⟩
  rw [hL.limUnder_eq]
  exact hL.comp tendsto_natCast_atTop_atTop

/-- Carathéodory measurability: if `G s` is continuous on `ℝ²` for a.e. `s`, `s ↦ G s z` is
`AEStronglyMeasurable` for every `z`, and `h : ℝ → ℝ × ℝ` is `AEStronglyMeasurable`, then
`s ↦ G s (h s)` is `AEStronglyMeasurable`. -/
lemma aestronglyMeasurable_comp_caratheodory_plane {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μ : Measure ℝ} {G : ℝ → ℝ × ℝ → F} {h : ℝ → ℝ × ℝ}
    (hG_cont : ∀ᵐ s ∂μ, Continuous (G s))
    (hG_meas : ∀ z : ℝ × ℝ, AEStronglyMeasurable (fun s => G s z) μ)
    (hh_meas : AEStronglyMeasurable h μ) :
    AEStronglyMeasurable (fun s => G s (h s)) μ := by
  let hm : ℝ → ℝ × ℝ := hh_meas.mk h
  have hhm_meas : Measurable hm := hh_meas.stronglyMeasurable_mk.measurable
  have hhm_ae : h =ᵐ[μ] hm := hh_meas.ae_eq_mk
  let _ : Encodable (ℤ × ℤ) := Encodable.ofCountable (ℤ × ℤ)
  let gridPt : ℕ → ℤ × ℤ → ℝ × ℝ := fun n k => ((k.1 : ℝ) / (2 : ℝ) ^ n, (k.2 : ℝ) / (2 : ℝ) ^ n)
  let idx : ℕ → ℝ → ℤ × ℤ := fun n s => (⌊(2 : ℝ) ^ n * (hm s).1⌋, ⌊(2 : ℝ) ^ n * (hm s).2⌋)
  have hidx_meas : ∀ n : ℕ, Measurable (idx n) := fun n =>
    (Int.measurable_floor.comp (measurable_const.mul (measurable_fst.comp hhm_meas))).prodMk
      (Int.measurable_floor.comp (measurable_const.mul (measurable_snd.comp hhm_meas)))
  let approx : ℕ → ℝ → F := fun n s => G s (gridPt n (idx n s))
  have happrox_meas : ∀ n : ℕ, AEStronglyMeasurable (approx n) μ := fun n => by
    let term : ℕ → ℝ → F := fun j s =>
      match Encodable.decode (α := ℤ × ℤ) j with
      | none => 0
      | some k => if Encodable.encode k = j then
          ((idx n) ⁻¹' {k}).indicator (fun s => G s (gridPt n k)) s else 0
    have hterm_meas : ∀ j : ℕ, AEStronglyMeasurable (term j) μ := fun j => by
      dsimp only [term]
      cases hdec : Encodable.decode (α := ℤ × ℤ) j with
      | none => exact aestronglyMeasurable_const
      | some k =>
        by_cases henc : Encodable.encode k = j
        · simp only [henc, ↓reduceIte]
          exact (hG_meas (gridPt n k)).indicator (hidx_meas n (measurableSet_singleton k))
        · simp only [henc, ↓reduceIte]; exact aestronglyMeasurable_const
    let psum : ℕ → ℝ → F := fun N s => ∑ j ∈ Finset.range N, term j s
    have hpsum_meas : ∀ N : ℕ, AEStronglyMeasurable (psum N) μ := fun N =>
      aestronglyMeasurable_fun_sum (Finset.range N) term fun j _ => hterm_meas j
    refine aestronglyMeasurable_of_tendsto_ae atTop hpsum_meas (Eventually.of_forall fun s => ?_)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (Encodable.encode (idx n s))] with N hN
    dsimp only [psum, approx]
    rw [Finset.sum_eq_single (Encodable.encode (idx n s))]
    · dsimp only [term]
      rw [Encodable.encodek]
      simp [Set.indicator_of_mem]
    · intro j _ hne
      dsimp only [term]
      cases hdec : Encodable.decode (α := ℤ × ℤ) j with
      | none => rfl
      | some k =>
        by_cases henc : Encodable.encode k = j
        · simp only [henc, ↓reduceIte]
          have hkne : idx n s ≠ k := fun heq => hne (by rw [heq, henc])
          exact Set.indicator_of_notMem (by simpa using hkne) _
        · simp only [henc, ↓reduceIte]
    · intro hnot; exact absurd (Finset.mem_range.2 hN) hnot
  refine aestronglyMeasurable_of_tendsto_ae atTop happrox_meas ?_
  filter_upwards [hG_cont, hhm_ae] with s hs_cont hseq
  rw [hseq]
  have hgrid_tend : Tendsto (fun n : ℕ => gridPt n (idx n s)) atTop (𝓝 (hm s)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    refine ⟨N, fun n hn => ?_⟩
    have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have h2n_gt : (1 : ℝ) / ε < (2 : ℝ) ^ n := by
      have h1 : (n : ℝ) < (2 : ℝ) ^ n := by exact_mod_cast Nat.lt_two_pow_self (n := n)
      have h2 : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have hinv_lt : ((2 : ℝ) ^ n)⁻¹ < ε := by
      rw [inv_lt_comm₀ h2n_pos hε]; rwa [one_div] at h2n_gt
    have hdist1 : |(gridPt n (idx n s)).1 - (hm s).1| ≤ ((2 : ℝ) ^ n)⁻¹ := by
      dsimp only [gridPt, idx]
      have hfl1 := Int.floor_le ((2 : ℝ) ^ n * (hm s).1)
      have hfl2 := Int.lt_floor_add_one ((2 : ℝ) ^ n * (hm s).1)
      have heq : (⌊(2 : ℝ) ^ n * (hm s).1⌋ : ℝ) / (2 : ℝ) ^ n - (hm s).1 =
          ((⌊(2 : ℝ) ^ n * (hm s).1⌋ : ℝ) - (2 : ℝ) ^ n * (hm s).1) / (2 : ℝ) ^ n := by
        field_simp [h2n_pos.ne']
      rw [heq, abs_div, abs_of_pos h2n_pos, div_le_iff₀ h2n_pos, inv_mul_cancel₀ h2n_pos.ne', abs_le]
      constructor <;> linarith
    have hdist2 : |(gridPt n (idx n s)).2 - (hm s).2| ≤ ((2 : ℝ) ^ n)⁻¹ := by
      dsimp only [gridPt, idx]
      have hfl1 := Int.floor_le ((2 : ℝ) ^ n * (hm s).2)
      have hfl2 := Int.lt_floor_add_one ((2 : ℝ) ^ n * (hm s).2)
      have heq : (⌊(2 : ℝ) ^ n * (hm s).2⌋ : ℝ) / (2 : ℝ) ^ n - (hm s).2 =
          ((⌊(2 : ℝ) ^ n * (hm s).2⌋ : ℝ) - (2 : ℝ) ^ n * (hm s).2) / (2 : ℝ) ^ n := by
        field_simp [h2n_pos.ne']
      rw [heq, abs_div, abs_of_pos h2n_pos, div_le_iff₀ h2n_pos, inv_mul_cancel₀ h2n_pos.ne', abs_le]
      constructor <;> linarith
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    exact lt_of_le_of_lt (max_le hdist1 hdist2) hinv_lt
  exact (hs_cont.tendsto (hm s)).comp hgrid_tend

private lemma integrableOn_fun_sum {ι : Type*} {K' : Set (ℝ × ℝ)} (hK' : MeasurableSet K')
    (S : Finset ι) (g : ι → ℝ × ℝ → ℝ) (hg : ∀ k ∈ S, IntegrableOn (g k) K' volume) :
    IntegrableOn (fun w => ∑ k ∈ S, g k w) K' volume ∧
      (∫ w in K', ∑ k ∈ S, g k w) = ∑ k ∈ S, ∫ w in K', g k w := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    have ha_int : IntegrableOn (g a) K' volume := hg a (Finset.mem_insert_self a S)
    obtain ⟨hS_int, hS_eq⟩ := ih (fun k hk => hg k (Finset.mem_insert_of_mem hk))
    refine ⟨(ha_int.add hS_int).congr_fun (fun w _ => by simp [Finset.sum_insert ha]) hK', ?_⟩
    simp_rw [Finset.sum_insert ha]
    rw [integral_add ha_int hS_int, hS_eq]

/-- 2D Riemann sum convergence for a continuous function on a compact box `Icc a₁ b₁ ×ˢ Icc a₂ b₂`. -/
private lemma tendsto_riemannSum_Icc_prod {a₁ b₁ a₂ b₂ : ℝ} (h1 : a₁ < b₁) (h2 : a₂ < b₂)
    {f : ℝ × ℝ → ℝ} (hf : ContinuousOn f (Icc a₁ b₁ ×ˢ Icc a₂ b₂)) :
    let mid : ℕ → ℕ → ℕ → ℝ × ℝ := fun m i j =>
      (a₁ + ((i : ℝ) + 1 / 2) * ((b₁ - a₁) / (m + 1 : ℝ)),
       a₂ + ((j : ℝ) + 1 / 2) * ((b₂ - a₂) / (m + 1 : ℝ)))
    Tendsto (fun m : ℕ =>
      ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m + 1),
        f (mid m i j) * (((b₁ - a₁) / (m + 1 : ℝ)) * ((b₂ - a₂) / (m + 1 : ℝ))))
      atTop (𝓝 (∫ w in Icc a₁ b₁ ×ˢ Icc a₂ b₂, f w)) := by
  intro mid
  let K : Set (ℝ × ℝ) := Icc a₁ b₁ ×ˢ Icc a₂ b₂
  let K' : Set (ℝ × ℝ) := Ioc a₁ b₁ ×ˢ Ioc a₂ b₂
  have hK_comp : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hK'_meas : MeasurableSet K' := measurableSet_Ioc.prod measurableSet_Ioc
  have hvol_eq : volume.restrict K = volume.restrict K' := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, ← Measure.prod_restrict]
    congr 1 <;> exact (Measure.restrict_congr_set Ioc_ae_eq_Icc).symm
  let cellX : ℕ → ℕ → Set ℝ := fun m i =>
    Ioc (a₁ + (i : ℝ) * ((b₁ - a₁) / (m + 1 : ℝ))) (a₁ + ((i : ℝ) + 1) * ((b₁ - a₁) / (m + 1 : ℝ)))
  let cellY : ℕ → ℕ → Set ℝ := fun m j =>
    Ioc (a₂ + (j : ℝ) * ((b₂ - a₂) / (m + 1 : ℝ))) (a₂ + ((j : ℝ) + 1) * ((b₂ - a₂) / (m + 1 : ℝ)))
  have hmid_mem : ∀ m i j, i < m + 1 → j < m + 1 → mid m i j ∈ K := fun m i j hi hj => by
    have hm_pos : (0 : ℝ) < (m + 1 : ℝ) := by positivity
    have hi1 : (i : ℝ) + 1 / 2 ≤ (m + 1 : ℝ) := by
      have : (i : ℝ) + 1 ≤ (m + 1 : ℝ) := by exact_mod_cast hi
      linarith
    have hj1 : (j : ℝ) + 1 / 2 ≤ (m + 1 : ℝ) := by
      have : (j : ℝ) + 1 ≤ (m + 1 : ℝ) := by exact_mod_cast hj
      linarith
    have hdx : 0 < (b₁ - a₁) / (m + 1 : ℝ) := div_pos (sub_pos.2 h1) hm_pos
    have hdy : 0 < (b₂ - a₂) / (m + 1 : ℝ) := div_pos (sub_pos.2 h2) hm_pos
    dsimp only [mid]
    refine ⟨⟨by nlinarith, ?_⟩, ⟨by nlinarith, ?_⟩⟩
    · have : ((i : ℝ) + 1 / 2) * ((b₁ - a₁) / (m + 1 : ℝ)) ≤ (m + 1 : ℝ) * ((b₁ - a₁) / (m + 1 : ℝ)) :=
        mul_le_mul_of_nonneg_right hi1 hdx.le
      rw [mul_div_cancel₀ _ hm_pos.ne'] at this; linarith
    · have : ((j : ℝ) + 1 / 2) * ((b₂ - a₂) / (m + 1 : ℝ)) ≤ (m + 1 : ℝ) * ((b₂ - a₂) / (m + 1 : ℝ)) :=
        mul_le_mul_of_nonneg_right hj1 hdy.le
      rw [mul_div_cancel₀ _ hm_pos.ne'] at this; linarith
  have huc : UniformContinuousOn f K := hK_comp.uniformContinuousOn_of_continuous hf
  have hF_int : IntegrableOn f K' volume :=
    (hf.integrableOn_compact hK_comp).mono_set (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  rw [hvol_eq, Metric.tendsto_atTop]
  intro ε hε
  have hvol_pos : 0 < (b₁ - a₁) * (b₂ - a₂) := mul_pos (sub_pos.2 h1) (sub_pos.2 h2)
  set η := ε / (2 * ((b₁ - a₁) * (b₂ - a₂)))
  have hη : 0 < η := by positivity
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ, hδ_unif⟩ := huc η hη
  obtain ⟨M, hM⟩ := exists_nat_gt (max (b₁ - a₁) (b₂ - a₂) / δ)
  refine ⟨M, fun m hm => ?_⟩
  have hm_pos : (0 : ℝ) < (m + 1 : ℝ) := by positivity
  set dx := (b₁ - a₁) / (m + 1 : ℝ)
  set dy := (b₂ - a₂) / (m + 1 : ℝ)
  have hdx_pos : 0 < dx := div_pos (sub_pos.2 h1) hm_pos
  have hdy_pos : 0 < dy := div_pos (sub_pos.2 h2) hm_pos
  have hstep_lt : max dx dy < δ := by
    have hM_le : (M : ℝ) < (m + 1 : ℝ) := by
      have : (M : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      linarith
    have h1' : max (b₁ - a₁) (b₂ - a₂) / δ < (m + 1 : ℝ) := hM.trans hM_le
    rw [div_lt_iff₀ hδ] at h1'
    have hmax_eq : max dx dy = max (b₁ - a₁) (b₂ - a₂) / (m + 1 : ℝ) := by
      rcases le_total (b₁ - a₁) (b₂ - a₂) with hle | hle
      · rw [max_eq_right hle, max_eq_right (div_le_div_of_nonneg_right hle hm_pos.le)]
      · rw [max_eq_left hle, max_eq_left (div_le_div_of_nonneg_right hle hm_pos.le)]
    rw [hmax_eq, div_lt_iff₀ hm_pos]; linarith
  let step : ℝ × ℝ → ℝ := fun w =>
    ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m + 1),
      (cellX m i ×ˢ cellY m j).indicator (fun _ => f (mid m i j)) w
  have hcell_sub : ∀ i j, i < m + 1 → j < m + 1 → cellX m i ×ˢ cellY m j ⊆ K' := fun i j hi hj => by
    have hi1 : (i : ℝ) + 1 ≤ (m + 1 : ℝ) := by exact_mod_cast hi
    have hj1 : (j : ℝ) + 1 ≤ (m + 1 : ℝ) := by exact_mod_cast hj
    refine prod_mono (Ioc_subset_Ioc (by nlinarith) ?_) (Ioc_subset_Ioc (by nlinarith) ?_)
    · have : ((i : ℝ) + 1) * dx ≤ (m + 1 : ℝ) * dx := mul_le_mul_of_nonneg_right hi1 hdx_pos.le
      rw [mul_div_cancel₀ _ hm_pos.ne'] at this; linarith
    · have : ((j : ℝ) + 1) * dy ≤ (m + 1 : ℝ) * dy := mul_le_mul_of_nonneg_right hj1 hdy_pos.le
      rw [mul_div_cancel₀ _ hm_pos.ne'] at this; linarith
  have hcell_int : ∀ i j, i < m + 1 → j < m + 1 →
      IntegrableOn ((cellX m i ×ˢ cellY m j).indicator (fun _ => f (mid m i j))) K' volume ∧
      (∫ w in K', (cellX m i ×ˢ cellY m j).indicator (fun _ => f (mid m i j)) w) =
        f (mid m i j) * (dx * dy) := fun i j hi hj => by
    have hms : MeasurableSet (cellX m i ×ˢ cellY m j) := measurableSet_Ioc.prod measurableSet_Ioc
    have hfin : volume (cellX m i ×ˢ cellY m j) < ⊤ := by
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc, Real.volume_Ioc]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
    have hint : IntegrableOn ((cellX m i ×ˢ cellY m j).indicator (fun _ => f (mid m i j))) K' volume := by
      rw [IntegrableOn, integrable_indicator_iff hms]
      exact integrableOn_const (hs := ((Measure.restrict_le_self _).trans_lt hfin).ne)
    refine ⟨hint, ?_⟩
    rw [setIntegral_indicator hms, Set.inter_eq_right.2 (hcell_sub i j hi hj), setIntegral_const,
      smul_eq_mul, mul_comm, Measure.real_def, Measure.volume_eq_prod, Measure.prod_prod,
      Real.volume_Ioc, Real.volume_Ioc, ← ENNReal.ofReal_mul (by linarith),
      ENNReal.toReal_ofReal (by nlinarith)]
    ring
  have hrow_int : ∀ i ∈ Finset.range (m + 1),
      IntegrableOn (fun w => ∑ j ∈ Finset.range (m + 1),
        (cellX m i ×ˢ cellY m j).indicator (fun _ => f (mid m i j)) w) K' volume ∧
      (∫ w in K', ∑ j ∈ Finset.range (m + 1),
        (cellX m i ×ˢ cellY m j).indicator (fun _ => f (mid m i j)) w) =
        ∑ j ∈ Finset.range (m + 1), f (mid m i j) * (dx * dy) := fun i hi => by
    have h := integrableOn_fun_sum hK'_meas (Finset.range (m + 1))
      (fun j w => (cellX m i ×ˢ cellY m j).indicator (fun _ => f (mid m i j)) w)
      (fun j hj => (hcell_int i j (Finset.mem_range.1 hi) (Finset.mem_range.1 hj)).1)
    exact ⟨h.1, h.2.trans (Finset.sum_congr rfl fun j hj => (hcell_int i j (Finset.mem_range.1 hi) (Finset.mem_range.1 hj)).2)⟩
  have hstep_int_eq := integrableOn_fun_sum hK'_meas (Finset.range (m + 1))
    (fun i w => ∑ j ∈ Finset.range (m + 1), (cellX m i ×ˢ cellY m j).indicator (fun _ => f (mid m i j)) w)
    (fun i hi => (hrow_int i hi).1)
  have hstep_int : IntegrableOn step K' volume := hstep_int_eq.1
  have hrsum_eq : (∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m + 1),
      f (mid m i j) * (dx * dy)) = ∫ w in K', step w := by
    symm
    exact hstep_int_eq.2.trans (Finset.sum_congr rfl fun i hi => (hrow_int i hi).2)
  have hstep_diff : ∀ w ∈ K', ‖step w - f w‖ ≤ η := fun w hw => by
    have hex1 : ∃ i < m + 1, w.1 ∈ cellX m i := by
      have ht_pos : 0 < (w.1 - a₁) / dx := div_pos (sub_pos.2 hw.1.1) hdx_pos
      have ht_le : (w.1 - a₁) / dx ≤ ((m + 1 : ℕ) : ℝ) := by
        push_cast; rw [div_le_iff₀ hdx_pos]; dsimp only [dx]; rw [mul_div_cancel₀ _ hm_pos.ne']; linarith [hw.1.2]
      let i : ℕ := Nat.ceil ((w.1 - a₁) / dx) - 1
      have hceil_pos : 1 ≤ Nat.ceil ((w.1 - a₁) / dx) := Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 ht_pos).ne'
      have hceil_le : Nat.ceil ((w.1 - a₁) / dx) ≤ m + 1 := Nat.ceil_le.2 ht_le
      refine ⟨i, by omega, ?_, ?_⟩
      · have hlt : (i : ℝ) < (w.1 - a₁) / dx := Nat.lt_ceil.1 (by omega)
        have := (lt_div_iff₀ hdx_pos).1 hlt; linarith
      · have hle : (w.1 - a₁) / dx ≤ (i : ℝ) + 1 := by
          have heq : (i : ℝ) + 1 = (Nat.ceil ((w.1 - a₁) / dx) : ℝ) := by
            have : i + 1 = Nat.ceil ((w.1 - a₁) / dx) := by omega
            exact_mod_cast this
          rw [heq]; exact Nat.le_ceil _
        have := (div_le_iff₀ hdx_pos).1 hle; linarith
    have hex2 : ∃ j < m + 1, w.2 ∈ cellY m j := by
      have ht_pos : 0 < (w.2 - a₂) / dy := div_pos (sub_pos.2 hw.2.1) hdy_pos
      have ht_le : (w.2 - a₂) / dy ≤ ((m + 1 : ℕ) : ℝ) := by
        push_cast; rw [div_le_iff₀ hdy_pos]; dsimp only [dy]; rw [mul_div_cancel₀ _ hm_pos.ne']; linarith [hw.2.2]
      let j : ℕ := Nat.ceil ((w.2 - a₂) / dy) - 1
      have hceil_pos : 1 ≤ Nat.ceil ((w.2 - a₂) / dy) := Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 ht_pos).ne'
      have hceil_le : Nat.ceil ((w.2 - a₂) / dy) ≤ m + 1 := Nat.ceil_le.2 ht_le
      refine ⟨j, by omega, ?_, ?_⟩
      · have hlt : (j : ℝ) < (w.2 - a₂) / dy := Nat.lt_ceil.1 (by omega)
        have := (lt_div_iff₀ hdy_pos).1 hlt; linarith
      · have hle : (w.2 - a₂) / dy ≤ (j : ℝ) + 1 := by
          have heq : (j : ℝ) + 1 = (Nat.ceil ((w.2 - a₂) / dy) : ℝ) := by
            have : j + 1 = Nat.ceil ((w.2 - a₂) / dy) := by omega
            exact_mod_cast this
          rw [heq]; exact Nat.le_ceil _
        have := (div_le_iff₀ hdy_pos).1 hle; linarith
    obtain ⟨i₀, hi₀, hwx⟩ := hex1
    obtain ⟨j₀, hj₀, hwy⟩ := hex2
    have huniqX : ∀ i, w.1 ∈ cellX m i → i = i₀ := fun i hi => by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 : (i : ℝ) + 1 ≤ (i₀ : ℝ) := by exact_mod_cast hlt
        nlinarith [hi.2, hwx.1]
      · have h1 : (i₀ : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast hgt
        nlinarith [hwx.2, hi.1]
    have huniqY : ∀ j, w.2 ∈ cellY m j → j = j₀ := fun j hj => by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 : (j : ℝ) + 1 ≤ (j₀ : ℝ) := by exact_mod_cast hlt
        nlinarith [hj.2, hwy.1]
      · have h1 : (j₀ : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hgt
        nlinarith [hwy.2, hj.1]
    have hstep_val : step w = f (mid m i₀ j₀) := by
      dsimp only [step]
      rw [Finset.sum_eq_single i₀]
      · rw [Finset.sum_eq_single j₀]
        · exact Set.indicator_of_mem (s := cellX m i₀ ×ˢ cellY m j₀) ⟨hwx, hwy⟩ _
        · intro j _ hne; exact Set.indicator_of_notMem (s := cellX m i₀ ×ˢ cellY m j) (fun h => hne (huniqY j h.2)) _
        · intro hnot; exact absurd (Finset.mem_range.2 hj₀) hnot
      · intro i _ hne
        exact Finset.sum_eq_zero fun j _ =>
          Set.indicator_of_notMem (s := cellX m i ×ˢ cellY m j) (fun h => hne (huniqX i h.1)) _
      · intro hnot; exact absurd (Finset.mem_range.2 hi₀) hnot
    rw [hstep_val]
    have hdist_w : dist (mid m i₀ j₀) w < δ := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      have hd1 : |(mid m i₀ j₀).1 - w.1| ≤ dx := by
        dsimp only [mid]; rw [abs_le]; constructor <;> nlinarith [hwx.1, hwx.2]
      have hd2 : |(mid m i₀ j₀).2 - w.2| ≤ dy := by
        dsimp only [mid]; rw [abs_le]; constructor <;> nlinarith [hwy.1, hwy.2]
      exact lt_of_le_of_lt (max_le (hd1.trans (le_max_left _ _)) (hd2.trans (le_max_right _ _))) hstep_lt
    have hwK : w ∈ K := ⟨Ioc_subset_Icc_self hw.1, Ioc_subset_Icc_self hw.2⟩
    have hlt := hδ_unif (mid m i₀ j₀) (hmid_mem m i₀ j₀ hi₀ hj₀) w hwK hdist_w
    rw [Real.dist_eq, ← Real.norm_eq_abs] at hlt
    exact hlt.le
  rw [hrsum_eq, Real.dist_eq, ← Real.norm_eq_abs, ← integral_sub hstep_int hF_int]
  have hvolK'_lt : volume K' < ⊤ := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc, Real.volume_Ioc]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have hvolK' : (volume K').toReal = (b₁ - a₁) * (b₂ - a₂) := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc, Real.volume_Ioc,
      ← ENNReal.ofReal_mul (sub_pos.2 h1).le, ENNReal.toReal_ofReal hvol_pos.le]
  have hbound : ‖∫ w in K', step w - f w‖ ≤ η * (volume K').toReal := by
    calc ‖∫ w in K', step w - f w‖
        ≤ ∫ w in K', ‖step w - f w‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ _ in K', η := setIntegral_mono_on (hstep_int.sub hF_int).norm
            (integrableOn_const (hs := hvolK'_lt.ne)) (measurableSet_Ioc.prod measurableSet_Ioc) hstep_diff
      _ = η * (volume K').toReal := by rw [setIntegral_const, smul_eq_mul, mul_comm, Measure.real_def]
  calc ‖∫ w in K', step w - f w‖
      ≤ η * (volume K').toReal := hbound
    _ = ε / 2 := by rw [hvolK']; dsimp only [η]; field_simp [hvol_pos.ne']
    _ < ε := half_lt_self hε

/-- `AEStronglyMeasurable` of a parametric integral over a compact 2D box `Icc a₁ b₁ ×ˢ Icc a₂ b₂`
when `F s` is `ContinuousOn` the box for a.e. `s` and `s ↦ F s w` is `AEStronglyMeasurable` for each `w`. -/
lemma aestronglyMeasurable_setIntegral_Icc_prod {μ : Measure ℝ} {a₁ b₁ a₂ b₂ : ℝ}
    (h1 : a₁ < b₁) (h2 : a₂ < b₂) {F : ℝ → ℝ × ℝ → ℝ}
    (hF_cont : ∀ᵐ s ∂μ, ContinuousOn (F s) (Icc a₁ b₁ ×ˢ Icc a₂ b₂))
    (hF_meas : ∀ w ∈ Icc a₁ b₁ ×ˢ Icc a₂ b₂, AEStronglyMeasurable (fun s => F s w) μ) :
    AEStronglyMeasurable (fun s => ∫ w in Icc a₁ b₁ ×ˢ Icc a₂ b₂, F s w) μ := by
  let mid : ℕ → ℕ → ℕ → ℝ × ℝ := fun m i j =>
    (a₁ + ((i : ℝ) + 1 / 2) * ((b₁ - a₁) / (m + 1 : ℝ)),
     a₂ + ((j : ℝ) + 1 / 2) * ((b₂ - a₂) / (m + 1 : ℝ)))
  have hmid_mem : ∀ m i j, i < m + 1 → j < m + 1 → mid m i j ∈ Icc a₁ b₁ ×ˢ Icc a₂ b₂ := fun m i j hi hj => by
    have hm_pos : (0 : ℝ) < (m + 1 : ℝ) := by positivity
    have hi1 : (i : ℝ) + 1 / 2 ≤ (m + 1 : ℝ) := by
      have : (i : ℝ) + 1 ≤ (m + 1 : ℝ) := by exact_mod_cast hi
      linarith
    have hj1 : (j : ℝ) + 1 / 2 ≤ (m + 1 : ℝ) := by
      have : (j : ℝ) + 1 ≤ (m + 1 : ℝ) := by exact_mod_cast hj
      linarith
    have hdx : 0 < (b₁ - a₁) / (m + 1 : ℝ) := div_pos (sub_pos.2 h1) hm_pos
    have hdy : 0 < (b₂ - a₂) / (m + 1 : ℝ) := div_pos (sub_pos.2 h2) hm_pos
    dsimp only [mid]
    refine ⟨⟨by nlinarith, ?_⟩, ⟨by nlinarith, ?_⟩⟩
    · have : ((i : ℝ) + 1 / 2) * ((b₁ - a₁) / (m + 1 : ℝ)) ≤ (m + 1 : ℝ) * ((b₁ - a₁) / (m + 1 : ℝ)) :=
        mul_le_mul_of_nonneg_right hi1 hdx.le
      rw [mul_div_cancel₀ _ hm_pos.ne'] at this; linarith
    · have : ((j : ℝ) + 1 / 2) * ((b₂ - a₂) / (m + 1 : ℝ)) ≤ (m + 1 : ℝ) * ((b₂ - a₂) / (m + 1 : ℝ)) :=
        mul_le_mul_of_nonneg_right hj1 hdy.le
      rw [mul_div_cancel₀ _ hm_pos.ne'] at this; linarith
  let rsum : ℕ → ℝ → ℝ := fun m s =>
    ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m + 1),
      F s (mid m i j) * (((b₁ - a₁) / (m + 1 : ℝ)) * ((b₂ - a₂) / (m + 1 : ℝ)))
  have hrsum_meas : ∀ m : ℕ, AEStronglyMeasurable (rsum m) μ := fun m =>
    aestronglyMeasurable_fun_sum (Finset.range (m + 1)) _ fun i hi =>
      aestronglyMeasurable_fun_sum (Finset.range (m + 1)) _ fun j hj =>
        (hF_meas _ (hmid_mem m i j (Finset.mem_range.1 hi) (Finset.mem_range.1 hj))).mul_const _
  refine aestronglyMeasurable_of_tendsto_ae atTop hrsum_meas ?_
  filter_upwards [hF_cont] with s hs_cont
  exact tendsto_riemannSum_Icc_prod h1 h2 hs_cont

/-! ### 2. `graphScalar` and `physScalar` regularity and measurability -/

/-- For a strip profile `P`, any `C¹` admissible graph `Z` produces a globally `C¹` scalar
`graphScalar P Z`. -/
theorem graphScalar_contDiff_one {P : Profile} (hP : P.IsStrip) {Z : ℝ × ℝ → ℝ}
    (hZ_cd : ContDiffOn ℝ (1 : ℕ) Z (univ ×ˢ P.E)) (hZ_ok : GraphOK P Z) :
    ContDiff ℝ (1 : ℕ) (graphScalar P Z) := by
  have hsc := scalar_of_graph P hP 0 1 zero_lt_one (fun _ _ => (0, 0)) (fun _ => Z)
    (hZ_cd.comp contDiff_snd.contDiffOn (fun a ha => ha.2))
    (fun _ _ => hZ_ok)
    (fun s _ q _ => by
      have h0 : (0 : ℝ) - 0 * deriv (fun x => Z (x, q.2)) q.1 = 0 := by ring
      rw [h0]; exact hasDerivWithinAt_const s (Icc 0 1) (Z q))
  have hcomp : ContDiffOn ℝ (1 : ℕ) (fun z : ℝ × ℝ => graphScalar P Z z) univ :=
    hsc.1.comp (contDiff_const (c := (1 / 2 : ℝ)) |>.prodMk contDiff_id).contDiffOn
      (fun z _ => ⟨⟨by norm_num, by norm_num⟩, mem_univ z⟩)
  exact contDiffOn_univ.1 hcomp

/-- For a `PerX N`, `C¹`, admissible graph `Z`, `physScalar P lam Z` is globally `C¹`,
takes values in `[0, 1]`, and has globally bounded `fderiv`. -/
theorem physScalar_contDiff_one_and_bdd {P : Profile} (hP : P.IsStrip) {N lam : ℝ}
    (hN : 0 < N) (hlam : 0 < lam) {Z : ℝ × ℝ → ℝ}
    (hZ_per : PerX N Z) (hZ_cd : ContDiffOn ℝ (1 : ℕ) Z (univ ×ˢ P.E))
    (hZ_ok : GraphOK P Z) :
    ContDiff ℝ (1 : ℕ) (physScalar P lam Z) ∧
    (∃ M : ℝ, 0 ≤ M ∧ (∀ z, |physScalar P lam Z z| ≤ M) ∧
      ∀ z, ‖fderiv ℝ (physScalar P lam Z) z‖ ≤ M) := by
  have hgs_cd : ContDiff ℝ (1 : ℕ) (graphScalar P Z) := graphScalar_contDiff_one hP hZ_cd hZ_ok
  have hθ_cd : ContDiff ℝ (1 : ℕ) (physScalar P lam Z) :=
    hgs_cd.comp ((contDiff_const.mul contDiff_fst).prodMk contDiff_snd)
  refine ⟨hθ_cd, ?_⟩
  have h2πN : 0 < 2 * π * N / lam := by positivity
  have hlo : 0 < P.lo := hP.lo_pos
  have hθ_bd : ∀ z : ℝ × ℝ, |physScalar P lam Z z| ≤ 1 := fun z => by
    have hr := (graphScalar_range P hP Z hZ_ok (lam * z.1, z.2)).1
    dsimp only [physScalar]; rw [abs_le]; constructor <;> linarith [hr.1, hr.2]
  have hθ_zero_far : ∀ z : ℝ × ℝ, P.hi + P.lo / 2 < |z.2| → physScalar P lam Z z = 0 := fun z hz => by
    have hE_eq : P.E = Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi := profile_E_eq_union hP
    have hhiE : P.hi ∈ P.E := by rw [hE_eq]; exact Or.inr ⟨hP.lo_lt_hi.le, le_rfl⟩
    have h1 := hZ_ok.small (lam * z.1) P.hi hhiE
    have hb_hi : P.b P.hi = 0 := hP.b_top P.hi le_rfl
    dsimp only [physScalar]
    rcases le_total 0 z.2 with h0 | h0
    · rw [abs_of_nonneg h0] at hz
      have hmem : P.hi ∈ {y | y ∈ P.E ∧ y + Z (lam * z.1, y) ≤ z.2} :=
        ⟨hhiE, by linarith [(abs_le.1 h1).2]⟩
      have hex : ∃ y ∈ P.E, y + Z (lam * z.1, y) ≤ z.2 := ⟨P.hi, hmem⟩
      have hgr : IsGreatest {y | y ∈ P.E ∧ y + Z (lam * z.1, y) ≤ z.2} P.hi :=
        ⟨hmem, fun y hy => (abs_le.1 hy.1.2).2⟩
      simp only [graphScalar, hex, ↓reduceIte, hgr.csSup_eq, hb_hi]
    · rw [abs_of_nonpos h0] at hz
      have hno : ¬ ∃ y ∈ P.E, y + Z (lam * z.1, y) ≤ z.2 := by
        rintro ⟨y, hyE, hyY⟩
        have hsm := hZ_ok.small (lam * z.1) y hyE
        have hy_lb : -P.hi ≤ y := (abs_le.1 hyE.2).1
        linarith [(abs_le.1 hsm).1]
      simp only [graphScalar, hno, ↓reduceIte, hb_hi]
  have hK : IsCompact (Icc (0 : ℝ) (2 * π * N / lam) ×ˢ Icc (-(P.hi + P.lo)) (P.hi + P.lo)) :=
    isCompact_Icc.prod isCompact_Icc
  obtain ⟨M1, hM1⟩ := hK.exists_bound_of_continuousOn
    (hθ_cd.continuous_fderiv (by simp)).continuousOn
  refine ⟨max 1 (max M1 0), by positivity, fun z => (hθ_bd z).trans (le_max_left _ _), fun z => ?_⟩
  by_cases hfar : P.hi + P.lo < |z.2|
  · have hopen : IsOpen {w : ℝ × ℝ | P.hi + P.lo / 2 < |w.2|} :=
      isOpen_lt continuous_const (continuous_abs.comp continuous_snd)
    have hloc : physScalar P lam Z =ᶠ[𝓝 z] fun _ => (0 : ℝ) :=
      Filter.eventually_of_mem (hopen.mem_nhds (by show P.hi + P.lo / 2 < |z.2|; linarith)) hθ_zero_far
    rw [hloc.fderiv_eq, fderiv_const_apply]; simp
  · push Not at hfar
    set x₀ := toIocMod h2πN 0 z.1
    let k : ℤ := -toIocDiv h2πN 0 z.1
    have hk : z.1 = x₀ + (-k : ℤ) * (2 * π * N / lam) := by
      have h1 : x₀ - z.1 = (k : ℝ) * (2 * π * N / lam) := by simp [k, x₀, zsmul_eq_mul]
      push_cast; linarith
    have hx₀ : x₀ ∈ Icc (0 : ℝ) (2 * π * N / lam) := by
      have hm := toIocMod_mem_Ioc h2πN 0 z.1; exact ⟨hm.1.le, by linarith [hm.2]⟩
    have hθ_per : ∀ w : ℝ × ℝ, physScalar P lam Z (w + (((-k : ℤ) : ℝ) * (2 * π * N / lam), (0 : ℝ))) =
        physScalar P lam Z w := fun w => by
      dsimp only [physScalar, graphScalar]
      have harg : lam * (w.1 + ((-k : ℤ) : ℝ) * (2 * π * N / lam)) =
          lam * w.1 + ((-k : ℤ) : ℝ) * (2 * π * N) := by field_simp [hlam.ne']
      have hZ_eq : ∀ y, Z (lam * (w.1 + ((-k : ℤ) : ℝ) * (2 * π * N / lam)), y) = Z (lam * w.1, y) := fun y => by
        rw [harg]
        have hp : Function.Periodic (fun t => Z (t, y)) (2 * π * N) := fun t => hZ_per (t, y)
        exact hp.int_mul (-k) (lam * w.1)
      simp only [Prod.fst_add, Prod.snd_add, add_zero, hZ_eq]
    have hpt : (x₀, z.2) + (((-k : ℤ) : ℝ) * (2 * π * N / lam), (0 : ℝ)) = z :=
      Prod.ext (by simp only [Prod.fst_add]; linarith) (by simp)
    have hfd : fderiv ℝ (fun w : ℝ × ℝ => physScalar P lam Z (w + (((-k : ℤ) : ℝ) * (2 * π * N / lam), (0 : ℝ)))) (x₀, z.2) =
        fderiv ℝ (physScalar P lam Z) ((x₀, z.2) + (((-k : ℤ) : ℝ) * (2 * π * N / lam), (0 : ℝ))) :=
      fderiv_comp_add_right (((-k : ℤ) : ℝ) * (2 * π * N / lam), (0 : ℝ))
    have hfun : (fun w : ℝ × ℝ => physScalar P lam Z (w + (((-k : ℤ) : ℝ) * (2 * π * N / lam), (0 : ℝ)))) =
        physScalar P lam Z := funext hθ_per
    rw [hfun, hpt] at hfd
    rw [← hfd]
    exact (hM1 (x₀, z.2) ⟨hx₀, abs_le.1 hfar⟩).trans ((le_max_left M1 0).trans (le_max_right _ _))

/-- Measurability of `s ↦ graphScalar P (Z s) z` for any fixed `z = (X, Y) ∈ ℝ²`, proved via
uniform step-sum approximation of the clamped inverse on `[P.lo, P.hi]` (or `[-P.hi, -P.lo]`). -/
theorem aestronglyMeasurable_graphScalar {P : Profile} (hP : P.IsStrip) {μ : Measure ℝ}
    {Z : ℝ → ℝ × ℝ → ℝ}
    (hZ_ok : ∀ᵐ s ∂μ, GraphOK P (Z s))
    (hZ_meas : ∀ q ∈ (univ : Set ℝ) ×ˢ P.E, AEStronglyMeasurable (fun s => Z s q) μ)
    (z : ℝ × ℝ) :
    AEStronglyMeasurable (fun s => graphScalar P (Z s) z) μ := by
  have hlo : 0 < P.lo := hP.lo_pos
  have hlt : P.lo < P.hi := hP.lo_lt_hi
  have hE_eq : P.E = Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi := profile_E_eq_union hP
  have hpos_sub : Icc P.lo P.hi ⊆ P.E := by rw [hE_eq]; exact subset_union_right
  have hneg_sub : Icc (-P.hi) (-P.lo) ⊆ P.E := by rw [hE_eq]; exact subset_union_left
  -- Helper: on `[a, b] ⊆ P.E`, if `c s ∈ [a, b]` satisfies `∀ t ∈ Ico a b, t < c s ↔ t + Z s (z.1, t) < z.2`
  -- for a.e. `s`, then `c` is `AEStronglyMeasurable`.
  have hclamp_meas : ∀ {a b : ℝ}, a < b → Icc a b ⊆ P.E →
      ∀ (c : ℝ → ℝ),
        (∀ᵐ s ∂μ, c s ∈ Icc a b ∧ ∀ t ∈ Ico a b, t < c s ↔ t + Z s (z.1, t) < z.2) →
        AEStronglyMeasurable c μ := fun {a b} hab hsub c hc_spec => by
    let grid : ℕ → ℕ → ℝ := fun n k => a + (k : ℝ) * ((b - a) / ((n : ℝ) + 1))
    have hgrid_mem : ∀ n k, k < n + 1 → grid n k ∈ Ico a b := fun n k hk => by
      have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hk1 : (k : ℝ) < (n : ℝ) + 1 := by exact_mod_cast hk
      have hstep : 0 < (b - a) / ((n : ℝ) + 1) := div_pos (sub_pos.2 hab) hn
      refine ⟨by dsimp only [grid]; nlinarith, ?_⟩
      dsimp only [grid]
      have : (k : ℝ) * ((b - a) / ((n : ℝ) + 1)) < ((n : ℝ) + 1) * ((b - a) / ((n : ℝ) + 1)) :=
        mul_lt_mul_of_pos_right hk1 hstep
      rw [mul_div_cancel₀ _ hn.ne'] at this; linarith
    let step : ℕ → ℝ → ℝ := fun n s =>
      a + ∑ k ∈ Finset.range (n + 1),
        if grid n k + Z s (z.1, grid n k) < z.2 then (b - a) / ((n : ℝ) + 1) else 0
    have hstep_meas : ∀ n : ℕ, AEStronglyMeasurable (step n) μ := fun n => by
      have hsum : AEStronglyMeasurable (fun s => ∑ k ∈ Finset.range (n + 1),
          if grid n k + Z s (z.1, grid n k) < z.2 then (b - a) / ((n : ℝ) + 1) else 0) μ :=
        aestronglyMeasurable_fun_sum (Finset.range (n + 1)) _ fun k hk => by
          have htk_mem : (z.1, grid n k) ∈ (univ : Set ℝ) ×ˢ P.E :=
            ⟨trivial, hsub (Ico_subset_Icc_self (hgrid_mem n k (Finset.mem_range.1 hk)))⟩
          have hmZ := hZ_meas (z.1, grid n k) htk_mem
          let Zm := hmZ.mk (fun s => Z s (z.1, grid n k))
          have hset : MeasurableSet {s : ℝ | grid n k + Zm s < z.2} :=
            measurableSet_lt (measurable_const.add hmZ.stronglyMeasurable_mk.measurable) measurable_const
          refine ((aestronglyMeasurable_const (b := (b - a) / ((n : ℝ) + 1))).indicator hset).congr ?_
          filter_upwards [hmZ.ae_eq_mk] with s hs
          by_cases hlt' : grid n k + Z s (z.1, grid n k) < z.2
          · have hmem : s ∈ {t : ℝ | grid n k + Zm t < z.2} := by show grid n k + Zm s < z.2; dsimp only [Zm]; rwa [← hs]
            rw [Set.indicator_of_mem hmem, ite_eq_left_iff.2 (fun h => absurd hlt' h)]
          · have hnot : s ∉ {t : ℝ | grid n k + Zm t < z.2} := by show ¬ grid n k + Zm s < z.2; dsimp only [Zm]; rwa [← hs]
            rw [Set.indicator_of_notMem hnot, ite_eq_right_iff.2 (fun h => absurd h hlt')]
      exact aestronglyMeasurable_const.add hsum
    refine aestronglyMeasurable_of_tendsto_ae atTop hstep_meas ?_
    filter_upwards [hc_spec] with s ⟨hcI, hc_iff⟩
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt ((b - a) / ε)
    refine ⟨N, fun n hn => ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    set h := (b - a) / ((n : ℝ) + 1)
    have hh_pos : 0 < h := div_pos (sub_pos.2 hab) hn_pos
    have hh_lt : h < ε := by
      have h1 : (b - a) / ε < (n : ℝ) + 1 := by
        have h2 : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      rw [div_lt_iff₀ hε] at h1; rw [div_lt_iff₀ hn_pos]; linarith
    let cnt : ℕ := ((Finset.range (n + 1)).filter (fun k => grid n k < c s)).card
    have hstep_eq : step n s = a + (cnt : ℝ) * h := by
      dsimp only [step]; congr 1
      have hsum_congr : (∑ k ∈ Finset.range (n + 1),
          if grid n k + Z s (z.1, grid n k) < z.2 then h else 0) =
          ∑ k ∈ Finset.range (n + 1), if grid n k < c s then h else 0 :=
        Finset.sum_congr rfl fun k hk => by
          have hiff := hc_iff (grid n k) (hgrid_mem n k (Finset.mem_range.1 hk))
          by_cases hlt' : grid n k < c s
          · have hlt2 := hiff.1 hlt'; simp only [hlt', hlt2, ↓reduceIte]
          · have hlt2 := mt hiff.2 hlt'; simp only [hlt', hlt2, ↓reduceIte]
      rw [hsum_congr, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    have hcnt_le : cnt ≤ n + 1 := (Finset.card_filter_le _ _).trans (by simp)
    have hmono_grid : ∀ k₁ k₂ : ℕ, k₁ ≤ k₂ → grid n k₁ ≤ grid n k₂ := fun k₁ k₂ hle => by
      dsimp only [grid]
      have hcast : (k₁ : ℝ) ≤ (k₂ : ℝ) := by exact_mod_cast hle
      exact add_le_add_right (mul_le_mul_of_nonneg_right hcast hh_pos.le) a
    have hfilt_eq : (Finset.range (n + 1)).filter (fun k => grid n k < c s) = Finset.range cnt := by
      apply Finset.eq_of_subset_of_card_le
      · intro k hk; rw [Finset.mem_range]
        by_contra hge; push Not at hge
        have hsub_r : Finset.range (k + 1) ⊆ (Finset.range (n + 1)).filter (fun j => grid n j < c s) := by
          intro j hj
          have hjk : j ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
          have hkn : k < n + 1 := Finset.mem_range.1 (Finset.mem_filter.1 hk).1
          exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega),
            (hmono_grid j k hjk).trans_lt (Finset.mem_filter.1 hk).2⟩
        have hcard := Finset.card_le_card hsub_r
        rw [Finset.card_range] at hcard; omega
      · rw [Finset.card_range]
    -- Show `a + (cnt - 1) * h ≤ c s ≤ a + cnt * h` (and when `cnt = 0`, `c s = a`)!
    have habs_le : |a + (cnt : ℝ) * h - c s| ≤ h := by
      rcases Nat.eq_zero_or_pos cnt with h0 | hpos
      · have hnot0 : 0 ∉ (Finset.range (n + 1)).filter (fun k => grid n k < c s) := by
          rw [hfilt_eq, h0]; simp
        have hle_a : c s ≤ a := by
          by_contra hgt; push Not at hgt
          exact hnot0 (Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.zero_lt_succ n), by simpa [grid] using hgt⟩)
        have hca : c s = a := le_antisymm hle_a hcI.1
        rw [h0, hca]; simp [hh_pos.le]
      · have hmem_prev : cnt - 1 ∈ (Finset.range (n + 1)).filter (fun k => grid n k < c s) := by
          rw [hfilt_eq, Finset.mem_range]; omega
        have hlb : a + ((cnt : ℝ) - 1) * h < c s := by
          have hlt' := (Finset.mem_filter.1 hmem_prev).2
          have heq : ((cnt - 1 : ℕ) : ℝ) = (cnt : ℝ) - 1 := by
            have : cnt - 1 + 1 = cnt := by omega
            have hcast : ((cnt - 1 : ℕ) : ℝ) + 1 = (cnt : ℝ) := by exact_mod_cast this
            linarith
          dsimp only [grid] at hlt'; rwa [heq] at hlt'
        have hub : c s ≤ a + (cnt : ℝ) * h := by
          rcases eq_or_lt_of_le hcnt_le with heq | hlt_n
          · have hmul : (cnt : ℝ) * h = b - a := by
              rw [heq]; push_cast; dsimp only [h]; exact mul_div_cancel₀ _ hn_pos.ne'
            linarith [hcI.2]
          · have hnot : cnt ∉ (Finset.range (n + 1)).filter (fun k => grid n k < c s) := by
              rw [hfilt_eq, Finset.mem_range]; exact lt_irrefl _
            have hge : ¬ grid n cnt < c s := fun hlt' => hnot (Finset.mem_filter.2 ⟨Finset.mem_range.2 hlt_n, hlt'⟩)
            push Not at hge; exact hge
        rw [abs_le]; constructor <;> linarith
    rw [Real.dist_eq, hstep_eq]; exact habs_le.trans_lt hh_lt
  -- Helper: on `[a, b]`, strictly increasing continuous `g : ℝ → ℝ` defines clamped inverse
  -- `c = if ∃ y ∈ [a, b], g y ≤ Y then sSup {y ∈ [a, b] | g y ≤ Y} else a` with `∀ t ∈ Ico a b, t < c ↔ g t < Y`.
  have hclamp_char : ∀ {a b : ℝ}, a < b → ∀ {g : ℝ → ℝ}, StrictMonoOn g (Icc a b) → ContinuousOn g (Icc a b) →
      let c := if ∃ y ∈ Icc a b, g y ≤ z.2 then sSup {y | y ∈ Icc a b ∧ g y ≤ z.2} else a
      c ∈ Icc a b ∧ (∀ t ∈ Ico a b, t < c ↔ g t < z.2) ∧
        ((∃ y ∈ Icc a b, g y ≤ z.2) → c ∈ {y | y ∈ Icc a b ∧ g y ≤ z.2} ∧ IsGreatest {y | y ∈ Icc a b ∧ g y ≤ z.2} c) := by
    intro a b hab g hmono hcont c
    by_cases hex : ∃ y ∈ Icc a b, g y ≤ z.2
    · have hc_eq : c = sSup {y | y ∈ Icc a b ∧ g y ≤ z.2} := by dsimp only [c]; exact ite_eq_left_iff.2 fun h => absurd hex h
      have hne : {y | y ∈ Icc a b ∧ g y ≤ z.2}.Nonempty := hex
      have hbdd : BddAbove {y | y ∈ Icc a b ∧ g y ≤ z.2} := ⟨b, fun y hy => hy.1.2⟩
      have hcI : c ∈ Icc a b := by
        obtain ⟨y₀, hy₀I, hy₀⟩ := hex; rw [hc_eq]
        exact ⟨hy₀I.1.trans (le_csSup hbdd ⟨hy₀I, hy₀⟩), csSup_le hne fun y hy => hy.1.2⟩
      have hcg : g c ≤ z.2 := by
        by_contra hgt; push Not at hgt
        obtain ⟨δ, hδ, hδ_gt⟩ := Metric.continuousOn_iff.1 hcont c hcI (g c - z.2) (sub_pos.2 hgt)
        obtain ⟨y, hy, hy_gt⟩ := exists_lt_of_lt_csSup hne (show c - δ / 2 < sSup _ by rw [← hc_eq]; linarith)
        have hy_le : y ≤ c := by rw [hc_eq]; exact le_csSup hbdd hy
        have hdist : dist y c < δ := by rw [Real.dist_eq, abs_of_nonpos (by linarith)]; linarith
        have hgd := hδ_gt y hy.1 hdist
        rw [Real.dist_eq] at hgd
        linarith [(abs_lt.1 hgd).1, hy.2]
      have hgr : IsGreatest {y | y ∈ Icc a b ∧ g y ≤ z.2} c :=
        ⟨⟨hcI, hcg⟩, fun y hy => by rw [hc_eq]; exact le_csSup hbdd hy⟩
      refine ⟨hcI, fun t ht => ⟨fun htc => (hmono (Ico_subset_Icc_self ht) hcI htc).trans_le hcg, fun hgt => ?_⟩,
        fun _ => ⟨⟨hcI, hcg⟩, hgr⟩⟩
      obtain ⟨δ, hδ, hδ_lt⟩ := Metric.continuousOn_iff.1 hcont t (Ico_subset_Icc_self ht) (z.2 - g t) (sub_pos.2 hgt)
      set t' := min (t + δ / 2) b
      have ht'_gt : t < t' := lt_min (by linarith) ht.2
      have ht'_I : t' ∈ Icc a b := ⟨ht.1.trans ht'_gt.le, min_le_right _ _⟩
      have ht'_dist : dist t' t < δ := by
        rw [Real.dist_eq, abs_of_pos (by linarith)]
        have : t' ≤ t + δ / 2 := min_le_left _ _
        linarith
      have hgd := hδ_lt t' ht'_I ht'_dist
      rw [Real.dist_eq] at hgd
      have ht'_in : t' ∈ {y | y ∈ Icc a b ∧ g y ≤ z.2} := ⟨ht'_I, by linarith [(abs_lt.1 hgd).2]⟩
      exact ht'_gt.trans_le (hgr.2 ht'_in)
    · have hc_eq : c = a := by dsimp only [c]; rw [ite_eq_right_iff]; intro h; exact absurd h hex
      rw [hc_eq]
      refine ⟨⟨le_rfl, hab.le⟩, fun t ht => ?_, fun h => absurd h hex⟩
      constructor
      · intro hlt'; exact absurd hlt' (not_lt.2 ht.1)
      · intro hlt'; exact absurd ⟨t, Ico_subset_Icc_self ht, hlt'.le⟩ hex
  -- Also note `P.b` is even (`P.b (-y) = P.b y`):
  have hb_even : ∀ y : ℝ, P.b (-y) = P.b y := fun y => by
    have h0 := graphScalar_even P hP (fun _ => 0)
      (by refine ⟨fun _ _ _ => by simp; linarith, fun _ _ _ _ _ _ => by simp; positivity⟩)
      (fun _ => rfl) (0, y)
    simpa [graphScalar_flat P hP] using h0
  -- Monotonicity and continuity of `t ↦ t + Z s (z.1, t)` from `GraphOK.lip`:
  have hmono_pos : ∀ {s}, GraphOK P (Z s) → StrictMonoOn (fun t => t + Z s (z.1, t)) (Icc P.lo P.hi) :=
    fun hs t₁ ht₁ t₂ ht₂ h12 => by
      have hlip := hs.lip z.1 t₁ (hpos_sub ht₁) t₂ (hpos_sub ht₂) (mul_pos (by linarith [ht₁.1]) (by linarith [ht₂.1]))
      rw [abs_of_neg (sub_neg.2 h12)] at hlip
      linarith [(abs_le.1 hlip).2]
  have hcont_pos : ∀ {s}, GraphOK P (Z s) → ContinuousOn (fun t => t + Z s (z.1, t)) (Icc P.lo P.hi) :=
    fun hs => continuousOn_id.add (Metric.continuousOn_iff.2 fun t₀ ht₀ ε hε =>
      ⟨ε, hε, fun t ht hdt => by
        have hlip := hs.lip z.1 t (hpos_sub ht) t₀ (hpos_sub ht₀) (mul_pos (by linarith [ht.1]) (by linarith [ht₀.1]))
        rw [Real.dist_eq] at hdt ⊢; linarith⟩)
  have hmono_neg : ∀ {s}, GraphOK P (Z s) → StrictMonoOn (fun t => t + Z s (z.1, t)) (Icc (-P.hi) (-P.lo)) :=
    fun hs t₁ ht₁ t₂ ht₂ h12 => by
      have hlip := hs.lip z.1 t₁ (hneg_sub ht₁) t₂ (hneg_sub ht₂) (mul_pos_of_neg_of_neg (by linarith [ht₁.2]) (by linarith [ht₂.2]))
      rw [abs_of_neg (sub_neg.2 h12)] at hlip
      linarith [(abs_le.1 hlip).2]
  have hcont_neg : ∀ {s}, GraphOK P (Z s) → ContinuousOn (fun t => t + Z s (z.1, t)) (Icc (-P.hi) (-P.lo)) :=
    fun hs => continuousOn_id.add (Metric.continuousOn_iff.2 fun t₀ ht₀ ε hε =>
      ⟨ε, hε, fun t ht hdt => by
        have hlip := hs.lip z.1 t (hneg_sub ht) t₀ (hneg_sub ht₀) (mul_pos_of_neg_of_neg (by linarith [ht.2]) (by linarith [ht₀.2]))
        rw [Real.dist_eq] at hdt ⊢; linarith⟩)
  rcases le_total 0 z.2 with hz0 | hz0
  · let c : ℝ → ℝ := fun s =>
      if ∃ y ∈ Icc P.lo P.hi, y + Z s (z.1, y) ≤ z.2 then
        sSup {y | y ∈ Icc P.lo P.hi ∧ y + Z s (z.1, y) ≤ z.2}
      else P.lo
    have hc_meas : AEStronglyMeasurable c μ := by
      refine hclamp_meas hlt hpos_sub c ?_
      filter_upwards [hZ_ok] with s hs
      have hch := hclamp_char hlt (hmono_pos hs) (hcont_pos hs)
      exact ⟨hch.1, hch.2.1⟩
    refine (hP.b_smooth.continuous.comp_aestronglyMeasurable hc_meas).congr ?_
    filter_upwards [hZ_ok] with s hs
    have hneglo : -P.lo ∈ {y | y ∈ P.E ∧ y + Z s (z.1, y) ≤ z.2} := by
      refine ⟨hneg_sub ⟨by linarith, le_rfl⟩, ?_⟩
      have hsm := hs.small z.1 (-P.lo) (hneg_sub ⟨by linarith, le_rfl⟩)
      linarith [(abs_le.1 hsm).2]
    have hex_E : ∃ y ∈ P.E, y + Z s (z.1, y) ≤ z.2 := ⟨-P.lo, hneglo⟩
    have hch := hclamp_char hlt (hmono_pos hs) (hcont_pos hs)
    dsimp only [Function.comp_apply, graphScalar]
    simp only [hex_E, ↓reduceIte]
    by_cases hex_pos : ∃ y ∈ Icc P.lo P.hi, y + Z s (z.1, y) ≤ z.2
    · obtain ⟨⟨hcI, hcg⟩, hgr⟩ := hch.2.2 hex_pos
      have hgr_E : IsGreatest {y | y ∈ P.E ∧ y + Z s (z.1, y) ≤ z.2} (c s) := by
        refine ⟨⟨hpos_sub hcI, hcg⟩, fun y hy => ?_⟩
        have hy_u : y ∈ Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi := by rw [← hE_eq]; exact hy.1
        rcases hy_u with hneg | hpos
        · linarith [hneg.2, hcI.1]
        · exact hgr.2 ⟨hpos, hy.2⟩
      rw [hgr_E.csSup_eq]
    · have hc_eq : c s = P.lo := by dsimp only [c]; rw [ite_eq_right_iff]; intro h; exact absurd h hex_pos
      have hgr_E : IsGreatest {y | y ∈ P.E ∧ y + Z s (z.1, y) ≤ z.2} (-P.lo) := by
        refine ⟨hneglo, fun y hy => ?_⟩
        have hy_u : y ∈ Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi := by rw [← hE_eq]; exact hy.1
        rcases hy_u with hneg | hpos
        · exact hneg.2
        · exact absurd ⟨y, hpos, hy.2⟩ hex_pos
      rw [hgr_E.csSup_eq, hc_eq, hb_even]
  · let c : ℝ → ℝ := fun s =>
      if ∃ y ∈ Icc (-P.hi) (-P.lo), y + Z s (z.1, y) ≤ z.2 then
        sSup {y | y ∈ Icc (-P.hi) (-P.lo) ∧ y + Z s (z.1, y) ≤ z.2}
      else -P.hi
    have hc_meas : AEStronglyMeasurable c μ := by
      refine hclamp_meas (by linarith : -P.hi < -P.lo) hneg_sub c ?_
      filter_upwards [hZ_ok] with s hs
      have hch := hclamp_char (by linarith : -P.hi < -P.lo) (hmono_neg hs) (hcont_neg hs)
      exact ⟨hch.1, hch.2.1⟩
    refine (hP.b_smooth.continuous.comp_aestronglyMeasurable hc_meas).congr ?_
    filter_upwards [hZ_ok] with s hs
    have hno_pos : ∀ y ∈ Icc P.lo P.hi, ¬ y + Z s (z.1, y) ≤ z.2 := fun y hy hle => by
      have hsm := hs.small z.1 y (hpos_sub hy)
      linarith [(abs_le.1 hsm).1, hy.1]
    have hch := hclamp_char (by linarith : -P.hi < -P.lo) (hmono_neg hs) (hcont_neg hs)
    dsimp only [Function.comp_apply, graphScalar]
    by_cases hex_neg : ∃ y ∈ Icc (-P.hi) (-P.lo), y + Z s (z.1, y) ≤ z.2
    · obtain ⟨⟨hcI, hcg⟩, hgr⟩ := hch.2.2 hex_neg
      have hex_E : ∃ y ∈ P.E, y + Z s (z.1, y) ≤ z.2 := ⟨c s, hneg_sub hcI, hcg⟩
      have hgr_E : IsGreatest {y | y ∈ P.E ∧ y + Z s (z.1, y) ≤ z.2} (c s) := by
        refine ⟨⟨hneg_sub hcI, hcg⟩, fun y hy => ?_⟩
        have hy_u : y ∈ Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi := by rw [← hE_eq]; exact hy.1
        rcases hy_u with hneg | hpos
        · exact hgr.2 ⟨hneg, hy.2⟩
        · exact absurd hy.2 (hno_pos y hpos)
      simp only [hex_E, ↓reduceIte, hgr_E.csSup_eq]
    · have hc_eq : c s = -P.hi := by dsimp only [c]; rw [ite_eq_right_iff]; intro h; exact absurd h hex_neg
      have hno_E : ¬ ∃ y ∈ P.E, y + Z s (z.1, y) ≤ z.2 := by
        rintro ⟨y, hyE, hyY⟩
        have hy_u : y ∈ Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi := by rw [← hE_eq]; exact hyE
        rcases hy_u with hneg | hpos
        · exact hex_neg ⟨y, hneg, hyY⟩
        · exact hno_pos y hpos hyY
      simp only [hno_E, ↓reduceIte, hc_eq, hb_even]

theorem aestronglyMeasurable_physScalar {P : Profile} (hP : P.IsStrip) {μ : Measure ℝ}
    {lam : ℝ → ℝ} {Z : ℝ → ℝ × ℝ → ℝ}
    (hlam_meas : AEStronglyMeasurable lam μ)
    (hZ_cd : ∀ᵐ s ∂μ, ContDiffOn ℝ (1 : ℕ) (Z s) (univ ×ˢ P.E))
    (hZ_ok : ∀ᵐ s ∂μ, GraphOK P (Z s))
    (hZ_meas : ∀ q ∈ (univ : Set ℝ) ×ˢ P.E, AEStronglyMeasurable (fun s => Z s q) μ)
    (z : ℝ × ℝ) :
    AEStronglyMeasurable (fun s => physScalar P (lam s) (Z s) z) μ := by
  have hG_cont : ∀ᵐ s ∂μ, Continuous (graphScalar P (Z s)) := by
    filter_upwards [hZ_cd, hZ_ok] with s hcd hok
    exact (graphScalar_contDiff_one hP hcd hok).continuous
  have hG_meas : ∀ w : ℝ × ℝ, AEStronglyMeasurable (fun s => graphScalar P (Z s) w) μ :=
    aestronglyMeasurable_graphScalar hP hZ_ok hZ_meas
  have hh_meas : AEStronglyMeasurable (fun s => (lam s * z.1, z.2)) μ :=
    (hlam_meas.mul_const z.1).prodMk aestronglyMeasurable_const
  exact aestronglyMeasurable_comp_caratheodory_plane
    (G := fun s w => graphScalar P (Z s) w) (h := fun s => (lam s * z.1, z.2))
    hG_cont hG_meas hh_meas

/-! ### 3. `nearPotential`, `Kd`, `graphVel`, `graphAZ`, `dx graphAZ`, `divΦ` measurability -/

private def GcutReg (ϱ : GevreyBump) (d : ℝ) (k : ℕ) (w : ℝ × ℝ) : ℝ :=
  ϱ.toFun (w.1 / d) * ϱ.toFun (w.2 / d) / (2 * π * √(w.1 ^ 2 + w.2 ^ 2 + ((k : ℝ) + 1)⁻¹ ^ 2))

private lemma GcutReg_continuous (ϱ : GevreyBump) (d : ℝ) (k : ℕ) :
    Continuous (GcutReg ϱ d k) := by
  unfold GcutReg
  refine ((ϱ.smooth.continuous.comp (continuous_fst.div_const d)).mul
    (ϱ.smooth.continuous.comp (continuous_snd.div_const d))).div
    (continuous_const.mul (Real.continuous_sqrt.comp
      (((continuous_fst.pow 2).add (continuous_snd.pow 2)).add continuous_const))) fun w => ?_
  have hpos : 0 < w.1 ^ 2 + w.2 ^ 2 + ((k : ℝ) + 1)⁻¹ ^ 2 := by positivity
  have hsq : 0 < √(w.1 ^ 2 + w.2 ^ 2 + ((k : ℝ) + 1)⁻¹ ^ 2) := Real.sqrt_pos.2 hpos
  positivity

private lemma GcutReg_le_Gcut (ϱ : GevreyBump) (d : ℝ) (k : ℕ) {w : ℝ × ℝ} (hw : w ≠ 0) :
    0 ≤ GcutReg ϱ d k w ∧ GcutReg ϱ d k w ≤ Gcut ϱ d w := by
  have hr2 : 0 < w.1 ^ 2 + w.2 ^ 2 := by
    by_contra h; push Not at h
    have h1 : w.1 = 0 := by nlinarith [sq_nonneg w.1, sq_nonneg w.2]
    have h2 : w.2 = 0 := by nlinarith [sq_nonneg w.1, sq_nonneg w.2]
    exact hw (Prod.ext h1 h2)
  have hnum_nn : 0 ≤ ϱ.toFun (w.1 / d) * ϱ.toFun (w.2 / d) :=
    mul_nonneg (ϱ.range _).1 (ϱ.range _).1
  unfold GcutReg Gcut
  refine ⟨by positivity, ?_⟩
  refine div_le_div_of_nonneg_left hnum_nn (by positivity) ?_
  refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by positivity)
  linarith [sq_nonneg (((k : ℝ) + 1)⁻¹)]

private lemma GcutReg_tendsto (ϱ : GevreyBump) (d : ℝ) {w : ℝ × ℝ} (hw : w ≠ 0) :
    Tendsto (fun k : ℕ => GcutReg ϱ d k w) atTop (𝓝 (Gcut ϱ d w)) := by
  have hr2 : 0 < w.1 ^ 2 + w.2 ^ 2 := by
    by_contra h; push Not at h
    have h1 : w.1 = 0 := by nlinarith [sq_nonneg w.1, sq_nonneg w.2]
    have h2 : w.2 = 0 := by nlinarith [sq_nonneg w.1, sq_nonneg w.2]
    exact hw (Prod.ext h1 h2)
  unfold GcutReg Gcut
  have hinv : Tendsto (fun k : ℕ => ((k : ℝ) + 1)⁻¹ ^ 2) atTop (𝓝 (0 : ℝ)) := by
    have h0 : Tendsto (fun k : ℕ => ((k : ℝ) + 1)⁻¹ ^ 2) atTop (𝓝 ((0 : ℝ) ^ 2)) :=
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).pow 2
    simpa only [sq, mul_zero] using h0
  have hsum : Tendsto (fun k : ℕ => w.1 ^ 2 + w.2 ^ 2 + ((k : ℝ) + 1)⁻¹ ^ 2) atTop (𝓝 (w.1 ^ 2 + w.2 ^ 2)) := by
    simpa only [add_zero] using tendsto_const_nhds.add hinv
  have hden : Tendsto (fun k : ℕ => 2 * π * √(w.1 ^ 2 + w.2 ^ 2 + ((k : ℝ) + 1)⁻¹ ^ 2)) atTop
      (𝓝 (2 * π * √(w.1 ^ 2 + w.2 ^ 2))) :=
    tendsto_const_nhds.mul ((Real.continuous_sqrt.tendsto _).comp hsum)
  exact tendsto_const_nhds.div hden (by positivity)

theorem aestronglyMeasurable_nearPotential (ϱ : GevreyBump) {d : ℝ} (hd : 0 < d) {P : Profile}
    (hP : P.IsStrip) {μ : Measure ℝ} {lam : ℝ → ℝ} {Z : ℝ → ℝ × ℝ → ℝ}
    (hlam_meas : AEStronglyMeasurable lam μ)
    (hZ_cd : ∀ᵐ s ∂μ, ContDiffOn ℝ (1 : ℕ) (Z s) (univ ×ˢ P.E))
    (hZ_ok : ∀ᵐ s ∂μ, GraphOK P (Z s))
    (hZ_meas : ∀ q ∈ (univ : Set ℝ) ×ˢ P.E, AEStronglyMeasurable (fun s => Z s q) μ)
    (z : ℝ × ℝ) :
    AEStronglyMeasurable (fun s => nearPotential ϱ d (physScalar P (lam s) (Z s)) z) μ := by
  let K : Set (ℝ × ℝ) := Icc (-d) d ×ˢ Icc (-d) d
  let approx : ℕ → ℝ → ℝ := fun k s =>
    ∫ w in K, GcutReg ϱ d k w * physScalar P (lam s) (Z s) (z - w)
  have happrox_meas : ∀ k : ℕ, AEStronglyMeasurable (approx k) μ := fun k => by
    refine aestronglyMeasurable_setIntegral_Icc_prod (by linarith : -d < d) (by linarith : -d < d) ?_ ?_
    · filter_upwards [hZ_cd, hZ_ok] with s hcd hok
      have hθ_cont : Continuous (physScalar P (lam s) (Z s)) :=
        ((graphScalar_contDiff_one hP hcd hok).continuous).comp
          ((continuous_const.mul continuous_fst).prodMk continuous_snd)
      exact ((GcutReg_continuous ϱ d k).mul (hθ_cont.comp (continuous_const.sub continuous_id))).continuousOn
    · intro w _
      exact (aestronglyMeasurable_physScalar hP hlam_meas hZ_cd hZ_ok hZ_meas (z - w)).const_mul _
  refine aestronglyMeasurable_of_tendsto_ae atTop happrox_meas ?_
  filter_upwards [hZ_cd, hZ_ok] with s hcd hok
  have hθ_cont : Continuous (physScalar P (lam s) (Z s)) :=
    ((graphScalar_contDiff_one hP hcd hok).continuous).comp
      ((continuous_const.mul continuous_fst).prodMk continuous_snd)
  have hθ_bd : ∀ w, |physScalar P (lam s) (Z s) w| ≤ 1 := fun w => by
    have hr := (graphScalar_range P hP (Z s) hok (lam s * w.1, w.2)).1
    dsimp only [physScalar]; rw [abs_le]; constructor <;> linarith [hr.1, hr.2]
  have hnp_eq : nearPotential ϱ d (physScalar P (lam s) (Z s)) z =
      ∫ w in K, Gcut ϱ d w * physScalar P (lam s) (Z s) (z - w) := by
    rw [NearPot.nearPotential_eq_sub]
    symm; refine setIntegral_eq_integral_of_forall_compl_eq_zero fun w hw => ?_
    have hge : d ≤ |w.1| ∨ d ≤ |w.2| := by
      by_contra h; push Not at h
      exact hw ⟨abs_le.1 h.1.le, abs_le.1 h.2.le⟩
    rw [NearPot.Gcut_eq_zero_of_abs_ge ϱ hd hge, zero_mul]
  rw [hnp_eq]
  have hae0 : ∀ᵐ w : ℝ × ℝ ∂(volume.restrict K), w ≠ (0 : ℝ × ℝ) :=
    ae_restrict_of_ae (by rw [ae_iff, show {w : ℝ × ℝ | ¬w ≠ 0} = {(0 : ℝ × ℝ)} by ext; simp]; exact measure_singleton _)
  refine tendsto_integral_of_dominated_convergence (Gcut ϱ d)
    (fun k => ((GcutReg_continuous ϱ d k).mul (hθ_cont.comp (continuous_const.sub continuous_id))).aestronglyMeasurable)
    (NearPot.Gcut_integrable ϱ hd).integrableOn
    (fun k => by
      filter_upwards [hae0] with w hw
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (GcutReg_le_Gcut ϱ d k hw).1]
      calc GcutReg ϱ d k w * |physScalar P (lam s) (Z s) (z - w)|
          ≤ Gcut ϱ d w * 1 := mul_le_mul (GcutReg_le_Gcut ϱ d k hw).2 (hθ_bd _) (abs_nonneg _) (NearPot.Gcut_nonneg ϱ d w)
        _ = Gcut ϱ d w := mul_one _)
    (by
      filter_upwards [hae0] with w hw
      exact (GcutReg_tendsto ϱ d hw).mul_const _)

/-- Continuity of `Kd ϱ d (physScalar P lam Z)` on `ℝ²` via `NearPot.Kd_eq_integral_fderiv`. -/
lemma continuous_Kd_of_physScalar (ϱ : GevreyBump) {d : ℝ} (hd : 0 < d) {P : Profile}
    (hP : P.IsStrip) {N lam : ℝ} (hN : 0 < N) (hlam : 0 < lam) {Z : ℝ × ℝ → ℝ}
    (hZ_per : PerX N Z) (hZ_cd : ContDiffOn ℝ (1 : ℕ) Z (univ ×ˢ P.E)) (hZ_ok : GraphOK P Z) :
    Continuous (Kd ϱ d (physScalar P lam Z)) := by
  obtain ⟨hθ_cd, M, hM_nn, hθ_bd, hθ'_bd⟩ := physScalar_contDiff_one_and_bdd hP hN hlam hZ_per hZ_cd hZ_ok
  have hθ'_cont : Continuous (fderiv ℝ (physScalar P lam Z)) := hθ_cd.continuous_fderiv (by simp)
  have hdiff : ∀ z, HasFDerivAt (physScalar P lam Z) (fderiv ℝ (physScalar P lam Z) z) z :=
    fun z => (hθ_cd.differentiable (by simp) z).hasFDerivAt
  have hcomp_cont : ∀ v : ℝ × ℝ, Continuous (fun z : ℝ × ℝ =>
      ∫ w : ℝ × ℝ, Gcut ϱ d w * fderiv ℝ (physScalar P lam Z) (z - w) v) := fun v => by
    refine continuous_of_dominated (bound := fun w => Gcut ϱ d w * (M * ‖v‖)) ?_ ?_
      ((NearPot.Gcut_integrable ϱ hd).mul_const (M * ‖v‖)) ?_
    · intro z
      exact ((NearPot.Gcut_measurable ϱ d).aestronglyMeasurable.mul
        (((ContinuousLinearMap.apply ℝ ℝ v).continuous.comp hθ'_cont).comp
          (continuous_const.sub continuous_id)).aestronglyMeasurable)
    · intro z; refine Eventually.of_forall fun w => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (NearPot.Gcut_nonneg ϱ d w)]
      refine mul_le_mul_of_nonneg_left ?_ (NearPot.Gcut_nonneg ϱ d w)
      calc |fderiv ℝ (physScalar P lam Z) (z - w) v| = ‖fderiv ℝ (physScalar P lam Z) (z - w) v‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖fderiv ℝ (physScalar P lam Z) (z - w)‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ M * ‖v‖ := mul_le_mul_of_nonneg_right (hθ'_bd (z - w)) (norm_nonneg v)
    · refine Eventually.of_forall fun w => ?_
      exact continuous_const.mul (((ContinuousLinearMap.apply ℝ ℝ v).continuous.comp hθ'_cont).comp
        (continuous_id.sub continuous_const))
  have hKd_eq : Kd ϱ d (physScalar P lam Z) = fun z =>
      (-(∫ w : ℝ × ℝ, Gcut ϱ d w * fderiv ℝ (physScalar P lam Z) (z - w) (0, 1)),
        ∫ w : ℝ × ℝ, Gcut ϱ d w * fderiv ℝ (physScalar P lam Z) (z - w) (1, 0)) := by
    ext z
    · rw [(NearPot.Kd_eq_integral_fderiv ϱ hd M hθ_cd.continuous hθ'_cont hθ_bd hθ'_bd hdiff z)]
      dsimp only; congr 1
      have hsub := MeasureTheory.integral_sub_left_eq_self
        (fun w : ℝ × ℝ => Gcut ϱ d w * fderiv ℝ (physScalar P lam Z) (z - w) (0, 1)) volume z
      simpa only [sub_sub_cancel] using hsub
    · rw [(NearPot.Kd_eq_integral_fderiv ϱ hd M hθ_cd.continuous hθ'_cont hθ_bd hθ'_bd hdiff z)]
      dsimp only
      have hsub := MeasureTheory.integral_sub_left_eq_self
        (fun w : ℝ × ℝ => Gcut ϱ d w * fderiv ℝ (physScalar P lam Z) (z - w) (1, 0)) volume z
      simpa only [sub_sub_cancel] using hsub
  rw [hKd_eq]
  exact (hcomp_cont (0, 1)).neg.prodMk (hcomp_cont (1, 0))

theorem aestronglyMeasurable_Kd (ϱ : GevreyBump) {d : ℝ} (hd : 0 < d) {P : Profile}
    (hP : P.IsStrip) {N : ℝ} (hN : 0 < N) {μ : Measure ℝ} {lam : ℝ → ℝ} {Z : ℝ → ℝ × ℝ → ℝ}
    (hlam_meas : AEStronglyMeasurable lam μ)
    (hlam_pos : ∀ᵐ s ∂μ, 0 < lam s)
    (hZ_per : ∀ᵐ s ∂μ, PerX N (Z s))
    (hZ_cd : ∀ᵐ s ∂μ, ContDiffOn ℝ (1 : ℕ) (Z s) (univ ×ˢ P.E))
    (hZ_ok : ∀ᵐ s ∂μ, GraphOK P (Z s))
    (hZ_meas : ∀ q ∈ (univ : Set ℝ) ×ˢ P.E, AEStronglyMeasurable (fun s => Z s q) μ)
    (z : ℝ × ℝ) :
    AEStronglyMeasurable (fun s => Kd ϱ d (physScalar P (lam s) (Z s)) z) μ := by
  have hdiff : ∀ᵐ s ∂μ, DifferentiableAt ℝ (nearPotential ϱ d (physScalar P (lam s) (Z s))) z := by
    filter_upwards [hlam_pos, hZ_per, hZ_cd, hZ_ok] with s hlam hper hcd hok
    obtain ⟨hθ_cd, M, _, hθ_bd, hθ'_bd⟩ := physScalar_contDiff_one_and_bdd hP hN hlam hper hcd hok
    exact (NearPot.hasFDerivAt_nearPotential ϱ hd M hθ_cd.continuous (hθ_cd.continuous_fderiv (by simp))
      hθ_bd hθ'_bd (fun w => (hθ_cd.differentiable (by simp) w).hasFDerivAt) z).differentiableAt
  have hnp_meas : ∀ w : ℝ × ℝ, AEStronglyMeasurable (fun s => nearPotential ϱ d (physScalar P (lam s) (Z s)) w) μ :=
    aestronglyMeasurable_nearPotential ϱ hd hP hlam_meas hZ_cd hZ_ok hZ_meas
  have h1 := aestronglyMeasurable_fderiv_apply_of_diff (v := (0, 1)) hdiff hnp_meas
  have h2 := aestronglyMeasurable_fderiv_apply_of_diff (v := (1, 0)) hdiff hnp_meas
  exact h1.neg.prodMk h2

/-- Measurability of `s ↦ graphVel ϱ k P (lam s) (Z s) p` for BOTH `some d` (`d > 0`) and `none`. -/
theorem aestronglyMeasurable_graphVel (ϱ : GevreyBump) {k : Option ℝ} {P : Profile}
    (hP : P.IsStrip) {N : ℝ} (hN : 0 < N) {μ : Measure ℝ} {lam : ℝ → ℝ} {Z : ℝ → ℝ × ℝ → ℝ}
    (hlam_meas : AEStronglyMeasurable lam μ)
    (hlam_pos : ∀ᵐ s ∂μ, 0 < lam s)
    (hZ_per : ∀ᵐ s ∂μ, PerX N (Z s))
    (hZ_cd : ∀ᵐ s ∂μ, ContDiffOn ℝ (1 : ℕ) (Z s) (univ ×ˢ P.E))
    (hZ_ok : ∀ᵐ s ∂μ, GraphOK P (Z s))
    (hZ_meas : ∀ q ∈ (univ : Set ℝ) ×ˢ P.E, AEStronglyMeasurable (fun s => Z s q) μ)
    (hk_pos : ∀ d : ℝ, k = some d → 0 < d)
    (hfull_conv : k = none → ∀ p : ℝ × ℝ, p.2 ∈ P.E →
      ∀ᵐ s ∂μ, ∃ L : ℝ × ℝ, Tendsto (fun d : ℝ => graphVel ϱ (some d) P (lam s) (Z s) p) atTop (𝓝 L))
    {p : ℝ × ℝ} (hpE : p.2 ∈ P.E) :
    AEStronglyMeasurable (fun s => graphVel ϱ k P (lam s) (Z s) p) μ := by
  have hsome : ∀ d : ℝ, 0 < d → AEStronglyMeasurable (fun s => graphVel ϱ (some d) P (lam s) (Z s) p) μ := fun d hd => by
    have hG_cont : ∀ᵐ s ∂μ, Continuous (Kd ϱ d (physScalar P (lam s) (Z s))) := by
      filter_upwards [hlam_pos, hZ_per, hZ_cd, hZ_ok] with s hlam hper hcd hok
      exact continuous_Kd_of_physScalar ϱ hd hP hN hlam hper hcd hok
    have hG_meas : ∀ z : ℝ × ℝ, AEStronglyMeasurable (fun s => Kd ϱ d (physScalar P (lam s) (Z s)) z) μ :=
      aestronglyMeasurable_Kd ϱ hd hP hN hlam_meas hlam_pos hZ_per hZ_cd hZ_ok hZ_meas
    have hh_meas : AEStronglyMeasurable (fun s => (p.1 / lam s, p.2 + Z s p)) μ :=
      (((aestronglyMeasurable_const (b := p.1)).mul (measurable_inv.comp_aemeasurable hlam_meas.aemeasurable).aestronglyMeasurable).congr
        (Eventually.of_forall fun s => by simp [div_eq_mul_inv])).prodMk
        (aestronglyMeasurable_const.add (hZ_meas p ⟨trivial, hpE⟩))
    exact aestronglyMeasurable_comp_caratheodory_plane
      (G := fun s z => Kd ϱ d (physScalar P (lam s) (Z s)) z)
      (h := fun s => (p.1 / lam s, p.2 + Z s p)) hG_cont hG_meas hh_meas
  cases k with
  | some d => exact hsome d (hk_pos d rfl)
  | none =>
    have hlim := hfull_conv rfl p hpE
    have hmeas_nat : ∀ n : ℕ, AEStronglyMeasurable (fun s => graphVel ϱ (some ((n : ℝ) + 1)) P (lam s) (Z s) p) μ :=
      fun n => hsome ((n : ℝ) + 1) (by positivity)
    refine aestronglyMeasurable_of_tendsto_ae atTop hmeas_nat ?_
    filter_upwards [hlim] with s ⟨L, hL⟩
    change Tendsto (fun n : ℕ => graphVel ϱ (some ((n : ℝ) + 1)) P (lam s) (Z s) p) atTop
      (𝓝 (limUnder atTop (fun d : ℝ => Kd ϱ d (physScalar P (lam s) (Z s)) (p.1 / lam s, p.2 + Z s p))))
    have hL' : Tendsto (fun d : ℝ => Kd ϱ d (physScalar P (lam s) (Z s)) (p.1 / lam s, p.2 + Z s p)) atTop (𝓝 L) := hL
    rw [hL'.limUnder_eq]
    exact hL'.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

/-- Measurability of `s ↦ graphAZ ... p`, `s ↦ deriv (graphAZ ... (·, p.2)) p.1`, and `s ↦ divΦ ... (p.1, p.2 + Z s p)`. -/
theorem aestronglyMeasurable_graphAZ_dx_divΦ (ϱ : GevreyBump) {k : Option ℝ} {P : Profile}
    (hP : P.IsStrip) {N : ℝ} (hN : 0 < N) {μ : Measure ℝ}
    {lam Bhat : ℝ → ℝ} {Φ : ℝ → ℝ × ℝ → ℝ × ℝ} {Z : ℝ → ℝ × ℝ → ℝ}
    (hlam_meas : AEStronglyMeasurable lam μ)
    (hBhat_meas : AEStronglyMeasurable Bhat μ)
    (hlam_pos : ∀ᵐ s ∂μ, 0 < lam s)
    (hZ_per : ∀ᵐ s ∂μ, PerX N (Z s))
    (hZ_cd : ∀ᵐ s ∂μ, ContDiffOn ℝ (1 : ℕ) (Z s) (univ ×ˢ P.E))
    (hZ_ok : ∀ᵐ s ∂μ, GraphOK P (Z s))
    (hΦ_cd : ∀ᵐ s ∂μ, ContDiff ℝ (2 : ℕ) (Φ s))
    (hZ_meas : ∀ q ∈ (univ : Set ℝ) ×ˢ P.E, AEStronglyMeasurable (fun s => Z s q) μ)
    (hΦ_meas : ∀ z : ℝ × ℝ, AEStronglyMeasurable (fun s => Φ s z) μ)
    (hk_pos : ∀ d : ℝ, k = some d → 0 < d)
    (hfull_conv : k = none → ∀ p : ℝ × ℝ, p.2 ∈ P.E →
      ∀ᵐ s ∂μ, ∃ L : ℝ × ℝ, Tendsto (fun d : ℝ => graphVel ϱ (some d) P (lam s) (Z s) p) atTop (𝓝 L))
    (hAZ_diff : ∀ p : ℝ × ℝ, p.2 ∈ P.E →
      ∀ᵐ s ∂μ, DifferentiableAt ℝ (fun x => graphAZ ϱ k P (lam s) (Bhat s) (Φ s) (Z s) (x, p.2)) p.1)
    {p : ℝ × ℝ} (hpE : p.2 ∈ P.E) :
    AEStronglyMeasurable (fun s => graphAZ ϱ k P (lam s) (Bhat s) (Φ s) (Z s) p) μ ∧
    AEStronglyMeasurable (fun s => deriv (fun x => graphAZ ϱ k P (lam s) (Bhat s) (Φ s) (Z s) (x, p.2)) p.1) μ ∧
    AEStronglyMeasurable (fun s => divΦ (lam s) (Φ s) (p.1, p.2 + Z s p)) μ := by
  have hAZ_at : ∀ q : ℝ × ℝ, q.2 ∈ P.E →
      AEStronglyMeasurable (fun s => graphAZ ϱ k P (lam s) (Bhat s) (Φ s) (Z s) q) μ := fun q hqE => by
    have hv := aestronglyMeasurable_graphVel ϱ hP hN hlam_meas hlam_pos hZ_per hZ_cd hZ_ok hZ_meas
      hk_pos hfull_conv hqE
    have hΦ_comp : AEStronglyMeasurable (fun s => Φ s (q.1, q.2 + Z s q)) μ :=
      aestronglyMeasurable_comp_caratheodory_plane
        (hΦ_cd.mono fun s hs => hs.continuous) hΦ_meas
        (aestronglyMeasurable_const.prodMk (aestronglyMeasurable_const.add (hZ_meas q ⟨trivial, hqE⟩)))
    have h1 : AEStronglyMeasurable (fun s => (graphVel ϱ k P (lam s) (Z s) q).1) μ :=
      continuous_fst.comp_aestronglyMeasurable hv
    have h2 : AEStronglyMeasurable (fun s => Bhat s * (q.2 + Z s q)) μ :=
      hBhat_meas.mul (aestronglyMeasurable_const.add (hZ_meas q ⟨trivial, hqE⟩))
    have h3 : AEStronglyMeasurable (fun s => (Φ s (q.1, q.2 + Z s q)).1) μ :=
      continuous_fst.comp_aestronglyMeasurable hΦ_comp
    exact (h1.add h2).add h3
  have hdxAZ : AEStronglyMeasurable
      (fun s => deriv (fun x => graphAZ ϱ k P (lam s) (Bhat s) (Φ s) (Z s) (x, p.2)) p.1) μ :=
    aestronglyMeasurable_deriv_of_diff (hAZ_diff p hpE) (fun x => hAZ_at (x, p.2) hpE)
  have hdiv : AEStronglyMeasurable (fun s => divΦ (lam s) (Φ s) (p.1, p.2 + Z s p)) μ := by
    have hfd_comp : ∀ v : ℝ × ℝ,
        AEStronglyMeasurable (fun s => fderiv ℝ (Φ s) (p.1, p.2 + Z s p) v) μ := fun v => by
      refine aestronglyMeasurable_comp_caratheodory_plane
        (G := fun s z => fderiv ℝ (Φ s) z v)
        (h := fun s => (p.1, p.2 + Z s p)) ?_ ?_
        (aestronglyMeasurable_const.prodMk (aestronglyMeasurable_const.add (hZ_meas p ⟨trivial, hpE⟩)))
      · filter_upwards [hΦ_cd] with s hs
        exact (ContinuousLinearMap.apply ℝ (ℝ × ℝ) v).continuous.comp (hs.continuous_fderiv (by simp))
      · intro z
        exact aestronglyMeasurable_fderiv_apply_of_diff
          (hΦ_cd.mono fun s hs => hs.differentiable (by simp) z) hΦ_meas
    have h1 := hlam_meas.mul (continuous_fst.comp_aestronglyMeasurable (hfd_comp (1, 0)))
    have h2 := continuous_snd.comp_aestronglyMeasurable (hfd_comp (0, 1))
    exact h1.add h2
  exact ⟨hAZ_at p hpE, hdxAZ, hdiv⟩

/-! ### 4. `Tcut` & `dxT` measurability and `dxT` continuity -/

/-- Measurability of `s ↦ Tcut ϱ d (lam s) P (Z s) q a` for fixed `PerX N`, `C¹` function `q`. -/
theorem aestronglyMeasurable_Tcut (ϱ : GevreyBump) {d : ℝ} (hd : 0 < d) {P : Profile}
    (hP : P.IsStrip) {N lamhi : ℝ} (hN : 0 < N) (hlamhi : 0 < lamhi) {μ : Measure ℝ}
    {lam : ℝ → ℝ} {Z : ℝ → ℝ × ℝ → ℝ} {q : ℝ × ℝ → ℝ}
    (hlam_meas : AEStronglyMeasurable lam μ)
    (hlam_bd : ∀ᵐ s ∂μ, 0 < lam s ∧ lam s ≤ lamhi)
    (hZt_Cm : ∀ᵐ s ∂μ, CmLe P 2 (fun p => Z s (lam s * p.1, p.2)) (stripExtSmallEps hP))
    (hZ_meas : ∀ p ∈ (univ : Set ℝ) ×ˢ P.E, AEStronglyMeasurable (fun s => Z s p) μ)
    (hq_per : PerX N q) (hq_cd : ContDiffOn ℝ (1 : ℕ) q (univ ×ˢ P.E))
    {a : ℝ × ℝ} (haE : a.2 ∈ P.E) :
    AEStronglyMeasurable (fun s => Tcut ϱ d (lam s) P (Z s) q a) μ := by
  have hlo := hP.lo_pos
  have hlt := hP.lo_lt_hi
  have hE_eq : P.E = Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi := profile_E_eq_union hP
  have hdisj : Disjoint (Icc (-P.hi) (-P.lo)) (Icc P.lo P.hi) :=
    Set.disjoint_left.2 fun y h1 h2 => by linarith [h1.2, h2.1]
  have hE_meas : MeasurableSet P.E := by rw [hE_eq]; exact measurableSet_Icc.union measurableSet_Icc
  obtain ⟨Mq, hMq_nn, hq_Cm⟩ := c1_bdd_of_perX_contDiffOn hP hN hq_per hq_cd
  have hq_abs : ∀ p ∈ (univ : Set ℝ) ×ˢ P.E, |q p| ≤ Mq := fun p hp => by
    simpa [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs] using hq_Cm.2 0 (Nat.zero_le 1) p hp
  set R := lamhi * d
  have hR : 0 < R := mul_pos hlamhi hd
  let Kneg : Set (ℝ × ℝ) := Icc (a.1 - R) (a.1 + R) ×ˢ Icc (-P.hi) (-P.lo)
  let Kpos : Set (ℝ × ℝ) := Icc (a.1 - R) (a.1 + R) ×ˢ Icc P.lo P.hi
  let regF : ℕ → ℝ → ℝ × ℝ → ℝ := fun k s p =>
    GcutReg ϱ d k ((a.1 - p.1) / lam s, a.2 - p.2 + Z s a - Z s p) * q p / lam s
  let approx : ℕ → ℝ → ℝ := fun k s =>
    (∫ p in Kneg, regF k s p) + (∫ p in Kpos, regF k s p)
  have hbox_meas : ∀ (k : ℕ) (y₁ y₂ : ℝ), y₁ < y₂ → Icc y₁ y₂ ⊆ P.E →
      AEStronglyMeasurable (fun s => ∫ p in Icc (a.1 - R) (a.1 + R) ×ˢ Icc y₁ y₂, regF k s p) μ :=
    fun k y₁ y₂ hy12 hsub => by
      refine aestronglyMeasurable_setIntegral_Icc_prod (by linarith : a.1 - R < a.1 + R) hy12 ?_ ?_
      · filter_upwards [hlam_bd, hZt_Cm] with s ⟨hlam_pos, _⟩ hZt
        have hZ_cd : ContDiffOn ℝ (2 : ℕ) (Z s) (univ ×ˢ P.E) := by
          have hcomp : ContDiffOn ℝ (2 : ℕ) (fun p : ℝ × ℝ => Z s (lam s * (p.1 / lam s), p.2)) (univ ×ˢ P.E) :=
            hZt.1.comp ((contDiff_fst.div_const (lam s)).prodMk contDiff_snd).contDiffOn
              (fun p hp => ⟨trivial, hp.2⟩)
          exact hcomp.congr fun p _ => by simp [mul_div_cancel₀ _ hlam_pos.ne']
        have hbox_sub : Icc (a.1 - R) (a.1 + R) ×ˢ Icc y₁ y₂ ⊆ (univ : Set ℝ) ×ˢ P.E :=
          prod_mono (subset_univ _) hsub
        have harg : ContinuousOn (fun p : ℝ × ℝ => ((a.1 - p.1) / lam s, a.2 - p.2 + Z s a - Z s p))
            (Icc (a.1 - R) (a.1 + R) ×ˢ Icc y₁ y₂) :=
          (((continuousOn_const.sub continuousOn_fst).div_const (lam s)).prodMk
            (((continuousOn_const.sub continuousOn_snd).add continuousOn_const).sub
              (hZ_cd.continuousOn.mono hbox_sub)))
        exact (((GcutReg_continuous ϱ d k).comp_continuousOn harg).mul
          (hq_cd.continuousOn.mono hbox_sub)).div_const (lam s)
      · intro p hp
        have hpE : p ∈ (univ : Set ℝ) ×ˢ P.E := ⟨trivial, hsub hp.2⟩
        have harg : AEStronglyMeasurable (fun s => ((a.1 - p.1) / lam s, a.2 - p.2 + Z s a - Z s p)) μ :=
          (((aestronglyMeasurable_const (b := a.1 - p.1)).mul (measurable_inv.comp_aemeasurable hlam_meas.aemeasurable).aestronglyMeasurable).congr
            (Eventually.of_forall fun s => by simp [div_eq_mul_inv])).prodMk
            ((aestronglyMeasurable_const.add (hZ_meas a ⟨trivial, haE⟩)).sub (hZ_meas p hpE))
        exact ((((GcutReg_continuous ϱ d k).comp_aestronglyMeasurable harg).mul_const (q p)).mul
          (measurable_inv.comp_aemeasurable hlam_meas.aemeasurable).aestronglyMeasurable).congr
            (Eventually.of_forall fun s => by dsimp only [regF]; simp only [div_eq_mul_inv]; rfl)
  have happrox_meas : ∀ k : ℕ, AEStronglyMeasurable (approx k) μ := fun k =>
    (hbox_meas k (-P.hi) (-P.lo) (by linarith) (by rw [hE_eq]; exact subset_union_left)).add
      (hbox_meas k P.lo P.hi hlt (by rw [hE_eq]; exact subset_union_right))
  refine aestronglyMeasurable_of_tendsto_ae atTop happrox_meas ?_
  filter_upwards [hlam_bd, hZt_Cm] with s ⟨hlam_pos, hlam_le⟩ hZt
  -- Build global `C²` extension `Ze` of `Zt(X, y) = Z s (lam s * X, y)` to get `Tcut_integrable_prod`!
  let Zt : ℝ × ℝ → ℝ := fun p => Z s (lam s * p.1, p.2)
  let Ze : ℝ × ℝ → ℝ := StripExt.stripExtOp P.lo P.hi hlo hlt 2 Zt
  have hExt2 := (StripExt.stripExtOp_contDiff_and_bound hlo hlt 2).choose_spec
  set C2 := (StripExt.stripExtOp_contDiff_and_bound hlo hlt 2).choose
  have hZe_res := hExt2.2 Zt (stripExtSmallEps hP) (stripExtSmallEps_pos hP).le
    (by rw [← hE_eq]; exact hZt.1) (by rw [← hE_eq]; exact hZt.2)
  have hZe_cd : ContDiff ℝ (2 : ℕ) Ze := hZe_res.1
  have hZe_bd : ∀ i ≤ 2, ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ i Ze p‖ ≤ 1 / 4 := fun i hi p =>
    (hZe_res.2 i hi p).trans (by
      have hne : (StripExt.stripExtOp_contDiff_and_bound hlo hlt 2).choose ≠ 0 := hExt2.1.ne'
      have hmul : C2 * stripExtSmallEps hP = 1 / 4 := by
        dsimp only [stripExtSmallEps, C2]; field_simp [hne]
      exact hmul.le)
  have hZe_eq : ∀ p : ℝ × ℝ, p.2 ∈ P.E → Ze p = Zt p := fun p hp =>
    StripExt.stripExtOp_eq_of_mem hlo hlt 2 Zt (by rwa [← hE_eq])
  let qt : ℝ × ℝ → ℝ := fun p => q (lam s * p.1, p.2)
  have hqt_cont : ContinuousOn qt (univ ×ˢ P.E) :=
    hq_cd.continuousOn.comp ((continuous_const.mul continuous_fst).prodMk continuous_snd).continuousOn
      fun p hp => ⟨trivial, hp.2⟩
  have hint_prod_1 := Tcut_integrable_prod ϱ hd hP hZe_cd hZe_bd hMq_nn hqt_cont
    (fun p hp => hq_abs (lam s * p.1, p.2) ⟨trivial, hp.2⟩) (a.1 / lam s, a.2)
  -- Pull back integrability from `u` to `x' = lam s * u` on `volume.prod (volume.restrict P.E)`:
  let fullF : ℝ × ℝ → ℝ := fun p =>
    Gcut ϱ d ((a.1 - p.1) / lam s, a.2 - p.2 + Z s a - Z s p) * q p / lam s
  have hfull_int : Integrable fullF (volume.prod (volume.restrict P.E)) := by
    let F1 : ℝ × ℝ → ℝ := fun p =>
      Gcut ϱ d (a.1 / lam s - p.1, a.2 - p.2 + Ze (a.1 / lam s, a.2) - Ze p) * qt p
    have h1_scaled : Integrable (fun p : ℝ × ℝ => F1 (p.1 / lam s, p.2) / lam s)
        (volume.prod (volume.restrict P.E)) := by
      have hsc : Integrable (fun p : ℝ × ℝ => F1 ((lam s)⁻¹ * p.1, p.2))
          (volume.prod (volume.restrict P.E)) := by
        have hmp : MeasurePreserving (fun p : ℝ × ℝ => ((lam s)⁻¹ * p.1, p.2))
            (volume.prod (volume.restrict P.E))
            (((ENNReal.ofReal (lam s)) • (volume : Measure ℝ)).prod (volume.restrict P.E)) := by
          have h1d : MeasurePreserving (fun x : ℝ => (lam s)⁻¹ * x) volume
              (ENNReal.ofReal (lam s) • (volume : Measure ℝ)) := by
            refine ⟨measurable_id'.const_mul (lam s)⁻¹, ?_⟩
            ext S hS
            rw [Measure.map_apply (measurable_id'.const_mul (lam s)⁻¹) hS,
              Real.volume_preimage_mul_left (inv_ne_zero hlam_pos.ne'), inv_inv, abs_of_pos hlam_pos]
            rfl
          exact h1d.prod (MeasurePreserving.id (volume.restrict P.E))
        have hsmul : Integrable F1 (((ENNReal.ofReal (lam s)) • (volume : Measure ℝ)).prod (volume.restrict P.E)) := by
          rw [Measure.prod_smul_left]; exact hint_prod_1.smul_measure ENNReal.ofReal_ne_top
        have hemb : MeasurableEmbedding (fun p : ℝ × ℝ => ((lam s)⁻¹ * p.1, p.2)) :=
          (MeasurableEquiv.mulLeft₀ (lam s)⁻¹ (inv_ne_zero hlam_pos.ne')).measurableEmbedding.prodMap
            MeasurableEmbedding.id
        exact (hmp.integrable_comp_emb hemb).2 hsmul
      simpa only [div_eq_inv_mul] using hsc.div_const (lam s)
    refine h1_scaled.congr ?_
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hE_meas)] with p hpE
    dsimp only [F1, fullF, qt]
    rw [hZe_eq (a.1 / lam s, a.2) haE, hZe_eq (p.1 / lam s, p.2) hpE]
    dsimp only [Zt]
    rw [mul_div_cancel₀ _ hlam_pos.ne', mul_div_cancel₀ _ hlam_pos.ne', sub_div]
  have hmeq : (volume : Measure ℝ).prod (volume.restrict P.E) = volume.restrict ((univ : Set ℝ) ×ˢ P.E) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
  have hfull_intOn : IntegrableOn fullF ((univ : Set ℝ) ×ˢ P.E) volume := by
    rw [IntegrableOn, ← hmeq]; exact hfull_int
  have hTcut_eq : Tcut ϱ d (lam s) P (Z s) q a =
      (∫ p in Kneg, fullF p) + (∫ p in Kpos, fullF p) := by
    have h1 : Tcut ϱ d (lam s) P (Z s) q a = ∫ p in (univ : Set ℝ) ×ˢ P.E, fullF p := by
      rw [← hmeq, integral_prod _ hfull_int]; rfl
    rw [h1]
    have hcut : (∫ p in (univ : Set ℝ) ×ˢ P.E, fullF p) = ∫ p in Icc (a.1 - R) (a.1 + R) ×ˢ P.E, fullF p := by
      have hind := setIntegral_indicator (μ := volume) (s := (univ : Set ℝ) ×ˢ P.E)
        (t := Icc (a.1 - R) (a.1 + R) ×ˢ P.E) (f := fullF) (measurableSet_Icc.prod hE_meas)
      rw [Set.inter_eq_right.2 (prod_mono (subset_univ _) subset_rfl)] at hind
      rw [← hind]
      refine setIntegral_congr_fun (MeasurableSet.univ.prod hE_meas) fun p hp => ?_
      by_cases hmem : p ∈ Icc (a.1 - R) (a.1 + R) ×ˢ P.E
      · exact (Set.indicator_of_mem hmem _).symm
      · rw [Set.indicator_of_notMem hmem]
        have hgt : R < |a.1 - p.1| := by
          by_contra hle; push Not at hle
          have h1' := abs_le.1 hle
          exact hmem ⟨⟨by linarith, by linarith⟩, hp.2⟩
        have hge : d ≤ |(a.1 - p.1) / lam s| := by
          rw [abs_div, abs_of_pos hlam_pos, le_div_iff₀ hlam_pos]
          have : d * lam s ≤ d * lamhi := mul_le_mul_of_nonneg_left hlam_le hd.le
          dsimp only [R] at hgt; linarith
        dsimp only [fullF]; rw [NearPot.Gcut_eq_zero_of_abs_ge ϱ hd (Or.inl hge)]; ring
    rw [hcut, show Icc (a.1 - R) (a.1 + R) ×ˢ P.E = Kneg ∪ Kpos by rw [hE_eq, Set.prod_union]]
    exact setIntegral_union (Set.disjoint_left.2 fun p h1 h2 => Set.disjoint_left.1 hdisj h1.2 h2.2)
      (measurableSet_Icc.prod measurableSet_Icc)
      (hfull_intOn.mono_set (prod_mono (subset_univ _) (by rw [hE_eq]; exact subset_union_left)))
      (hfull_intOn.mono_set (prod_mono (subset_univ _) (by rw [hE_eq]; exact subset_union_right)))
  rw [hTcut_eq]
  have hbox_tend : ∀ {y₁ y₂ : ℝ}, Icc y₁ y₂ ⊆ P.E →
      Tendsto (fun k : ℕ => ∫ p in Icc (a.1 - R) (a.1 + R) ×ˢ Icc y₁ y₂, regF k s p) atTop
        (𝓝 (∫ p in Icc (a.1 - R) (a.1 + R) ×ˢ Icc y₁ y₂, fullF p)) := fun {y₁ y₂} hsub => by
    let B := Icc (a.1 - R) (a.1 + R) ×ˢ Icc y₁ y₂
    have hdom_int : IntegrableOn (fun p => |fullF p|) B volume := by
      have h1 : IntegrableOn (fun p => ‖fullF p‖) B volume :=
        IntegrableOn.mono_set hfull_intOn.norm (prod_mono (subset_univ _) hsub)
      simpa only [Real.norm_eq_abs] using h1
    have hZ_cd : ContDiffOn ℝ (2 : ℕ) (Z s) (univ ×ˢ P.E) := by
      have hcomp : ContDiffOn ℝ (2 : ℕ) (fun p : ℝ × ℝ => Z s (lam s * (p.1 / lam s), p.2)) (univ ×ˢ P.E) :=
        hZt.1.comp ((contDiff_fst.div_const (lam s)).prodMk contDiff_snd).contDiffOn
          (fun p hp => ⟨trivial, hp.2⟩)
      exact hcomp.congr fun p _ => by simp [mul_div_cancel₀ _ hlam_pos.ne']
    have hae_x : ∀ᵐ p : ℝ × ℝ ∂(volume.restrict B), p.1 ≠ a.1 := by
      have h1d : ∀ᵐ x : ℝ ∂(volume : Measure ℝ), x ≠ a.1 := by
        rw [ae_iff, show {x : ℝ | ¬x ≠ a.1} = {a.1} by ext; simp]; exact measure_singleton a.1
      refine ae_restrict_of_ae ?_
      rw [Measure.volume_eq_prod]
      exact Measure.quasiMeasurePreserving_fst.ae h1d
    refine tendsto_integral_of_dominated_convergence (fun p => |fullF p|)
      (fun k => by
        have hbox_sub : B ⊆ (univ : Set ℝ) ×ˢ P.E := prod_mono (subset_univ _) hsub
        have harg : ContinuousOn (fun p : ℝ × ℝ => ((a.1 - p.1) / lam s, a.2 - p.2 + Z s a - Z s p)) B :=
          (((continuousOn_const.sub continuousOn_fst).div_const (lam s)).prodMk
            (((continuousOn_const.sub continuousOn_snd).add continuousOn_const).sub
              (hZ_cd.continuousOn.mono hbox_sub)))
        exact ((((GcutReg_continuous ϱ d k).comp_continuousOn harg).mul
          (hq_cd.continuousOn.mono hbox_sub)).div_const (lam s)).aestronglyMeasurable
            (measurableSet_Icc.prod measurableSet_Icc))
      hdom_int
      (fun k => by
        filter_upwards [hae_x] with p hp1
        have hne : (((a.1 - p.1) / lam s, a.2 - p.2 + Z s a - Z s p) : ℝ × ℝ) ≠ 0 := fun h0 => by
          have hf : (a.1 - p.1) / lam s = 0 := congrArg Prod.fst h0
          rw [div_eq_zero_iff] at hf
          exact hp1 (sub_eq_zero.1 (hf.resolve_right hlam_pos.ne')).symm
        have hle := GcutReg_le_Gcut ϱ d k hne
        dsimp only [regF, fullF]
        rw [Real.norm_eq_abs, abs_div, abs_div, abs_mul, abs_mul,
          abs_of_nonneg hle.1, abs_of_nonneg (NearPot.Gcut_nonneg ϱ d _), abs_of_pos hlam_pos]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hle.2 (abs_nonneg _)) hlam_pos.le)
      (by
        filter_upwards [hae_x] with p hp1
        have hne : (((a.1 - p.1) / lam s, a.2 - p.2 + Z s a - Z s p) : ℝ × ℝ) ≠ 0 := fun h0 => by
          have hf : (a.1 - p.1) / lam s = 0 := congrArg Prod.fst h0
          rw [div_eq_zero_iff] at hf
          exact hp1 (sub_eq_zero.1 (hf.resolve_right hlam_pos.ne')).symm
        exact ((GcutReg_tendsto ϱ d hne).mul_const (q p)).div_const (lam s))
  exact (hbox_tend (by rw [hE_eq]; exact subset_union_left)).add
    (hbox_tend (by rw [hE_eq]; exact subset_union_right))

/-- Measurability of `s ↦ dxT ϱ k (lam s) P (Z s) q a` for BOTH `some d` (`d ≥ 4 * (P.hi + 1)`)
and `none`, for any fixed `PerX N`, `C¹` function `q`. -/
theorem aestronglyMeasurable_dxT (ϱ : GevreyBump) {k : Option ℝ} {P : Profile}
    (hP : P.IsStrip) {N lamhi : ℝ} (hN : 0 < N) (hlamhi : 0 < lamhi) {μ : Measure ℝ}
    {lam : ℝ → ℝ} {Z : ℝ → ℝ × ℝ → ℝ} {q : ℝ × ℝ → ℝ}
    (hk : KindOK (4 * (P.hi + 1)) k)
    (hlam_meas : AEStronglyMeasurable lam μ)
    (hlam_bd : ∀ᵐ s ∂μ, 0 < lam s ∧ lam s ≤ lamhi)
    (hZt_Cm : ∀ᵐ s ∂μ, CmLe P 2 (fun p => Z s (lam s * p.1, p.2)) (stripExtSmallEps hP))
    (hZ_meas : ∀ p ∈ (univ : Set ℝ) ×ˢ P.E, AEStronglyMeasurable (fun s => Z s p) μ)
    (hq_per : PerX N q) (hq_cd : ContDiffOn ℝ (1 : ℕ) q (univ ×ˢ P.E))
    {a : ℝ × ℝ} (haE : a.2 ∈ P.E) :
    AEStronglyMeasurable (fun s => dxT ϱ k (lam s) P (Z s) q a) μ := by
  have hsome : ∀ d ≥ 4 * (P.hi + 1),
      AEStronglyMeasurable (fun s => dxT ϱ (some d) (lam s) P (Z s) q a) μ := fun d hd => by
    have hd_pos : 0 < d := by have := hP.lo_pos.trans hP.lo_lt_hi; linarith
    refine aestronglyMeasurable_deriv_of_diff ?_ fun x =>
      aestronglyMeasurable_Tcut ϱ hd_pos hP hN hlamhi hlam_meas hlam_bd hZt_Cm hZ_meas hq_per hq_cd (a := (x, a.2)) haE
    filter_upwards [hlam_bd, hZt_Cm] with s ⟨hlam_pos, _⟩ hZt
    exact ((dxT_props_of_c1 ϱ hP hN hlam_pos hZt).1 hq_per hq_cd haE).1 d hd
  cases k with
  | some d => exact hsome d hk
  | none =>
    set d₀ : ℕ := Nat.ceil (4 * (P.hi + 1))
    have hmeas_nat : ∀ n : ℕ,
        AEStronglyMeasurable (fun s => dxT ϱ (some ((n + d₀ : ℕ) : ℝ)) (lam s) P (Z s) q a) μ := fun n =>
      hsome ((n + d₀ : ℕ) : ℝ) (by
        have h1 : 4 * (P.hi + 1) ≤ (d₀ : ℝ) := Nat.le_ceil _
        have h2 : (d₀ : ℝ) ≤ ((n + d₀ : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left d₀ n
        linarith)
    refine aestronglyMeasurable_of_tendsto_ae atTop hmeas_nat ?_
    filter_upwards [hlam_bd, hZt_Cm] with s ⟨hlam_pos, _⟩ hZt
    obtain ⟨L, hL⟩ := ((dxT_props_of_c1 ϱ hP hN hlam_pos hZt).1 hq_per hq_cd haE).2.1
    dsimp only [dxT] at hL ⊢
    rw [hL.limUnder_eq]
    have ht : Tendsto (fun n : ℕ => ((n + d₀ : ℕ) : ℝ)) atTop atTop := by
      have : (fun n : ℕ => ((n + d₀ : ℕ) : ℝ)) = fun n : ℕ => (n : ℝ) + (d₀ : ℝ) := by ext n; push_cast; rfl
      rw [this]; exact tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    exact hL.comp ht

/-! ### 5. Continuity of `a ↦ dxT ϱ k lam P Z q a` on `univ ×ˢ P.E` -/

/-- Continuity of `dxT ϱ (some d) 1 P Zt qt` on `univ ×ˢ P.E` given global `C²`-small extension `Ze`
and global `C¹`-bounded extension `qe`. -/
private lemma dxT_continuousOn_some_one (ϱ : GevreyBump) {P : Profile} (hP : P.IsStrip)
    {d : ℝ} (hd : 4 * (P.hi + 1) ≤ d)
    {Zt qt Ze qe : ℝ × ℝ → ℝ} (hZe_cd : ContDiff ℝ (2 : ℕ) Ze)
    (hZe_bd : ∀ i ≤ 2, ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ i Ze p‖ ≤ 1 / 4)
    (hZe_eq : ∀ p : ℝ × ℝ, p.2 ∈ P.E → Ze p = Zt p)
    (hqe_cd : ContDiff ℝ (1 : ℕ) qe) {Mq : ℝ} (hMq_nn : 0 ≤ Mq)
    (hqe_bd : ∀ i ≤ 1, ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ i qe p‖ ≤ Mq)
    (hqe_eq : ∀ p : ℝ × ℝ, p.2 ∈ P.E → qe p = qt p) :
    ContinuousOn (dxT ϱ (some d) 1 P Zt qt) (univ ×ˢ P.E) := by
  have hlo := hP.lo_pos
  have hlt := hP.lo_lt_hi
  have hhi := hlo.trans hlt
  have hE_eq : P.E = Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi := profile_E_eq_union hP
  have hE_meas : MeasurableSet P.E := by rw [hE_eq]; exact measurableSet_Icc.union measurableSet_Icc
  have hd_pos : 0 < d := by linarith
  let H : ℝ × ℝ → ℝ × ℝ → ℝ := fun a w =>
    if a.2 - w.2 ∈ P.E then
      (2 * π)⁻¹ * ϱ.toFun (w.1 / d) * (
        -((w.2 + Ze a - Ze (a - w)) *
            (w.1 ^ 2 + (w.2 + Ze a - Ze (a - w)) ^ 2) ^ (-3 / 2 : ℝ)) *
          (fderiv ℝ Ze a (1, 0) - fderiv ℝ Ze (a - w) (1, 0)) * qe (a - w) +
        (w.1 ^ 2 + (w.2 + Ze a - Ze (a - w)) ^ 2) ^ (-1 / 2 : ℝ) *
          fderiv ℝ qe (a - w) (1, 0))
    else 0
  let g1 : ℝ × ℝ → ℝ := fun w =>
    (if |w.1| ≤ 1 then |w.1| ^ (-1 / 2 : ℝ) else 0) *
    (if |w.2| ≤ 1 then |w.2| ^ (-1 / 2 : ℝ) else 0)
  let g2 : ℝ × ℝ → ℝ := fun w =>
    (if |w.1| ≤ d then (1 : ℝ) else 0) * (if |w.2| ≤ 2 * P.hi then (1 : ℝ) else 0)
  have h1d_rpow : Integrable (fun t : ℝ => if |t| ≤ 1 then |t| ^ (-1 / 2 : ℝ) else 0) volume := by
    have h_Ioc : IntegrableOn (fun t : ℝ => t ^ (-1 / 2 : ℝ)) (Ioc 0 1) volume :=
      (intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := 1)
        (by norm_num : (-1 : ℝ) < -1 / 2)).1
    have hpos : Integrable (fun t : ℝ => (Ioc 0 1).indicator (fun s : ℝ => s ^ (-1 / 2 : ℝ)) t) volume :=
      (integrable_indicator_iff measurableSet_Ioc).2 h_Ioc
    refine (hpos.add hpos.comp_neg).congr ?_
    filter_upwards [(by rw [ae_iff]; simp : ∀ᵐ t : ℝ ∂volume, t ≠ 0)] with t ht0
    rcases lt_or_gt_of_ne ht0 with hlt0 | hgt0
    · have hnot1 : t ∉ Ioc (0 : ℝ) 1 := fun h => by linarith [h.1]
      by_cases hle1 : |t| ≤ 1
      · have hle1' : -t ≤ 1 := by rwa [abs_of_neg hlt0] at hle1
        simp only [Pi.add_apply, indicator_of_notMem hnot1, indicator_of_mem (show -t ∈ Ioc 0 1 from ⟨by linarith, hle1'⟩),
          zero_add, abs_of_neg hlt0, hle1', ↓reduceIte]
      · have hnot2 : -t ∉ Ioc (0 : ℝ) 1 := fun h => hle1 (by rw [abs_of_neg hlt0]; exact h.2)
        simp only [Pi.add_apply, indicator_of_notMem hnot1, indicator_of_notMem hnot2, add_zero, hle1, ↓reduceIte]
    · have hnot2 : -t ∉ Ioc (0 : ℝ) 1 := fun h => by linarith [h.1]
      by_cases hle1 : |t| ≤ 1
      · have hle1' : t ≤ 1 := by rwa [abs_of_pos hgt0] at hle1
        simp only [Pi.add_apply, indicator_of_mem (show t ∈ Ioc 0 1 from ⟨hgt0, hle1'⟩), indicator_of_notMem hnot2,
          add_zero, abs_of_pos hgt0, hle1', ↓reduceIte]
      · have hnot1 : t ∉ Ioc (0 : ℝ) 1 := fun h => hle1 (by rw [abs_of_pos hgt0]; exact h.2)
        simp only [Pi.add_apply, indicator_of_notMem hnot1, indicator_of_notMem hnot2, add_zero, hle1, ↓reduceIte]
  have hg1_int : Integrable g1 volume := by rw [Measure.volume_eq_prod]; exact h1d_rpow.mul_prod h1d_rpow
  have hbox_1d : ∀ R : ℝ, Integrable (fun t : ℝ => if |t| ≤ R then (1 : ℝ) else 0) volume := fun R => by
    have heq : (fun t : ℝ => if |t| ≤ R then (1 : ℝ) else 0) = (Icc (-R) R).indicator (fun _ => (1 : ℝ)) := by
      ext t; by_cases h : |t| ≤ R
      · simp [h, indicator_of_mem (s := Icc (-R) R) (abs_le.1 h)]
      · simp [h, indicator_of_notMem (s := Icc (-R) R) (fun hm => h (abs_le.2 hm))]
    rw [heq, integrable_indicator_iff measurableSet_Icc]; exact integrableOn_const (hs := measure_Icc_lt_top.ne)
  have hg2_int : Integrable g2 volume := by
    rw [Measure.volume_eq_prod]; exact (hbox_1d d).mul_prod (hbox_1d (2 * P.hi))
  let env : ℝ × ℝ → ℝ := fun w => (2 * π)⁻¹ * (4 * Mq) * (g1 w + g2 w)
  have henv_int : Integrable env volume := (hg1_int.add hg2_int).const_mul _
  have hrad_cmp : ∀ (a w : ℝ × ℝ), (1 / 2 : ℝ) * √(w.1 ^ 2 + w.2 ^ 2) ≤ √(w.1 ^ 2 + (w.2 + Ze a - Ze (a - w)) ^ 2) := by
    intro a w
    set r := √(w.1 ^ 2 + w.2 ^ 2)
    have hlip := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := Ze) (s := univ) (C := 1 / 4)
      (fun p _ => hZe_cd.differentiable (by simp) p)
      (fun p _ => by simpa [norm_iteratedFDeriv_one] using hZe_bd 1 (by omega) p)
      convex_univ (mem_univ (a - w)) (mem_univ a)
    rw [Real.norm_eq_abs, show a - (a - w) = w by abel] at hlip
    have hnorm_le : ‖w‖ ≤ r := by
      rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
      exact max_le (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg w.2]))
        (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg w.1]))
    have hdz : |Ze a - Ze (a - w)| ≤ (1 / 4) * r :=
      hlip.trans (mul_le_mul_of_nonneg_left hnorm_le (by norm_num))
    have hr_sq : r ^ 2 = w.1 ^ 2 + w.2 ^ 2 := Real.sq_sqrt (by positivity)
    have hw2 : |w.2| ≤ r := by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg w.1])
    have hsq : ((1 / 2) * r) ^ 2 ≤ w.1 ^ 2 + (w.2 + Ze a - Ze (a - w)) ^ 2 := by
      have hcross : -2 * |w.2| * |Ze a - Ze (a - w)| ≤ 2 * w.2 * (Ze a - Ze (a - w)) := by
        have := neg_abs_le (w.2 * (Ze a - Ze (a - w))); rw [abs_mul] at this; linarith
      have hbd1 : 2 * |w.2| * |Ze a - Ze (a - w)| ≤ (1 / 2) * r ^ 2 := by
        have hr_nn : 0 ≤ r := Real.sqrt_nonneg _
        nlinarith [abs_nonneg w.2, abs_nonneg (Ze a - Ze (a - w))]
      have hexp : w.1 ^ 2 + (w.2 + Ze a - Ze (a - w)) ^ 2 =
          (w.1 ^ 2 + w.2 ^ 2) + 2 * w.2 * (Ze a - Ze (a - w)) + (Ze a - Ze (a - w)) ^ 2 := by ring
      nlinarith [sq_nonneg (Ze a - Ze (a - w)), hr_sq]
    rw [← Real.sqrt_sq (show 0 ≤ (1 / 2) * r by positivity)]; exact Real.sqrt_le_sqrt hsq
  have hZex_lip : ∀ (a w : ℝ × ℝ), |fderiv ℝ Ze a (1, 0) - fderiv ℝ Ze (a - w) (1, 0)| ≤
      (1 / 4) * √(w.1 ^ 2 + w.2 ^ 2) := fun a w => by
    have hfd_diff : Differentiable ℝ (fderiv ℝ Ze) :=
      (hZe_cd.fderiv_right (m := 1) (by norm_cast)).differentiable (by simp)
    have hlip := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (f := fun p => fderiv ℝ Ze p (1, 0)) (s := univ) (C := 1 / 4)
      (fun p _ => ((ContinuousLinearMap.apply ℝ ℝ (1, 0)).differentiableAt).comp p (hfd_diff p))
      (fun p _ => by
        have h1 : fderiv ℝ (fun q => fderiv ℝ Ze q (1, 0)) p =
            (ContinuousLinearMap.apply ℝ ℝ (1, 0)).comp (fderiv ℝ (fderiv ℝ Ze) p) :=
          ((ContinuousLinearMap.apply ℝ ℝ (1, 0)).hasFDerivAt.comp p (hfd_diff p).hasFDerivAt).fderiv
        rw [h1]
        refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v => ?_
        change ‖(fderiv ℝ (fderiv ℝ Ze) p v) (1, 0)‖ ≤ (1 / 4) * ‖v‖
        have heq : (fderiv ℝ (fderiv ℝ Ze) p v) (1, 0) = iteratedFDeriv ℝ 2 Ze p ![v, (1, 0)] := by
          rw [iteratedFDeriv_two_apply]; rfl
        rw [heq]
        calc ‖iteratedFDeriv ℝ 2 Ze p ![v, (1, 0)]‖
            ≤ ‖iteratedFDeriv ℝ 2 Ze p‖ * ∏ i : Fin 2, ‖(![v, (1, 0)] : Fin 2 → ℝ × ℝ) i‖ :=
              ContinuousMultilinearMap.le_opNorm _ _
          _ ≤ (1 / 4) * (‖v‖ * 1) := by
              refine mul_le_mul (hZe_bd 2 le_rfl p) ?_ (by positivity) (by norm_num)
              simp [Fin.prod_univ_two, Prod.norm_def]
          _ = (1 / 4) * ‖v‖ := by ring)
      convex_univ (mem_univ (a - w)) (mem_univ a)
    rw [Real.norm_eq_abs, show a - (a - w) = w by abel] at hlip
    have hnorm_le : ‖w‖ ≤ √(w.1 ^ 2 + w.2 ^ 2) := by
      rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
      exact max_le (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg w.2]))
        (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg w.1]))
    exact hlip.trans (mul_le_mul_of_nonneg_left hnorm_le (by norm_num))
  have hinv_le_g : ∀ {w : ℝ × ℝ}, |w.1| ≤ d → |w.2| ≤ 2 * P.hi → w.1 ≠ 0 → w.2 ≠ 0 →
      (√(w.1 ^ 2 + w.2 ^ 2))⁻¹ ≤ g1 w + g2 w := fun {w} hw1 hw2 hne1 hne2 => by
    by_cases hr1 : √(w.1 ^ 2 + w.2 ^ 2) ≤ 1
    · have h1 : |w.1| ≤ 1 := by rw [← Real.sqrt_sq_eq_abs]; exact (Real.sqrt_le_sqrt (by linarith [sq_nonneg w.2])).trans hr1
      have h2 : |w.2| ≤ 1 := by rw [← Real.sqrt_sq_eq_abs]; exact (Real.sqrt_le_sqrt (by linarith [sq_nonneg w.1])).trans hr1
      have ha : 0 < |w.1| := abs_pos.2 hne1
      have hb : 0 < |w.2| := abs_pos.2 hne2
      have hamgm : √(|w.1| * |w.2|) ≤ √(w.1 ^ 2 + w.2 ^ 2) :=
        Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (|w.1| - |w.2|), sq_abs w.1, sq_abs w.2])
      have hle1 : (√(w.1 ^ 2 + w.2 ^ 2))⁻¹ ≤ g1 w := by
        dsimp only [g1]; simp only [h1, h2, ↓reduceIte]
        calc (√(w.1 ^ 2 + w.2 ^ 2))⁻¹ ≤ (√(|w.1| * |w.2|))⁻¹ := inv_anti₀ (Real.sqrt_pos.2 (mul_pos ha hb)) hamgm
          _ = (√|w.1|)⁻¹ * (√|w.2|)⁻¹ := by rw [Real.sqrt_mul ha.le, mul_inv]
          _ = |w.1| ^ (-1 / 2 : ℝ) * |w.2| ^ (-1 / 2 : ℝ) := by
              rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_neg ha.le, ← Real.rpow_neg hb.le]; norm_num
      have hg2_nn : 0 ≤ g2 w := by dsimp only [g2]; simp [hw1, hw2]
      linarith
    · push Not at hr1
      have hinv1 : (√(w.1 ^ 2 + w.2 ^ 2))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hr1.le
      have hg1_nn : 0 ≤ g1 w := by dsimp only [g1]; split_ifs <;> positivity
      have hg2_1 : g2 w = 1 := by dsimp only [g2]; simp [hw1, hw2]
      linarith
  have hae_w1 : ∀ᵐ w : ℝ × ℝ ∂volume, w.1 ≠ 0 := by
    have h1d : ∀ᵐ x : ℝ ∂(volume : Measure ℝ), x ≠ 0 := by
      rw [ae_iff, show {x : ℝ | ¬x ≠ (0 : ℝ)} = {0} by ext; simp]; exact measure_singleton (0 : ℝ)
    rw [Measure.volume_eq_prod]
    exact Measure.quasiMeasurePreserving_fst.ae h1d
  have hae_w2 : ∀ᵐ w : ℝ × ℝ ∂volume, w.2 ≠ 0 := by
    have h1d : ∀ᵐ y : ℝ ∂(volume : Measure ℝ), y ≠ 0 := by
      rw [ae_iff, show {y : ℝ | ¬y ≠ (0 : ℝ)} = {0} by ext; simp]; exact measure_singleton (0 : ℝ)
    rw [Measure.volume_eq_prod]
    exact Measure.quasiMeasurePreserving_snd.ae h1d
  have hH_bound_pt : ∀ {a w : ℝ × ℝ}, a.2 ∈ P.E → w.1 ≠ 0 → w.2 ≠ 0 → ‖H a w‖ ≤ env w := fun {a w} haE hw1 hw2 => by
    rw [Real.norm_eq_abs]; dsimp only [H]
    split_ifs with hmem
    · by_cases hu_le : |w.1| ≤ d
      · have hv_le : |w.2| ≤ 2 * P.hi := by
          have h1 : |a.2| ≤ P.hi := haE.2
          have h2 : |a.2 - w.2| ≤ P.hi := hmem.2
          rw [show w.2 = a.2 - (a.2 - w.2) by ring]; exact (abs_sub _ _).trans (by linarith)
        set r := √(w.1 ^ 2 + w.2 ^ 2)
        set y := w.2 + Ze a - Ze (a - w)
        set Rz := √(w.1 ^ 2 + y ^ 2)
        have hr_pos : 0 < r := Real.sqrt_pos.2 (by positivity)
        have hRz_ge : (1 / 2) * r ≤ Rz := hrad_cmp a w
        have hRz_pos : 0 < Rz := by linarith
        have hy_le : |y| ≤ Rz := by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg w.1])
        have hpow1 : (w.1 ^ 2 + y ^ 2) ^ (-1 / 2 : ℝ) = Rz⁻¹ := by
          rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow]
        have hpow3 : (w.1 ^ 2 + y ^ 2) ^ (-3 / 2 : ℝ) = Rz⁻¹ ^ 3 := by
          dsimp only [Rz]
          rw [show (-3 / 2 : ℝ) = -(3 / 2 : ℝ) by norm_num, Real.rpow_neg (by positivity),
            show (3 / 2 : ℝ) = (1 / 2 : ℝ) * ((3 : ℕ) : ℝ) by norm_num, Real.rpow_mul (by positivity),
            ← Real.sqrt_eq_rpow, Real.rpow_natCast, inv_pow]
        have hqe0 : |qe (a - w)| ≤ Mq := by simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hqe_bd 0 (by omega) (a - w)
        have hqe1 : |fderiv ℝ qe (a - w) (1, 0)| ≤ Mq := by
          calc |fderiv ℝ qe (a - w) (1, 0)| = ‖fderiv ℝ qe (a - w) (1, 0)‖ := (Real.norm_eq_abs _).symm
            _ ≤ ‖fderiv ℝ qe (a - w)‖ * ‖((1 : ℝ), (0 : ℝ))‖ := ContinuousLinearMap.le_opNorm _ _
            _ ≤ Mq * 1 := mul_le_mul (by simpa [norm_iteratedFDeriv_one] using hqe_bd 1 le_rfl (a - w))
                (by simp [Prod.norm_def]) (norm_nonneg _) hMq_nn
            _ = Mq := mul_one _
        have hinv : Rz⁻¹ ≤ 2 * r⁻¹ := by
          rw [inv_le_iff_one_le_mul₀ hRz_pos]; have : 1 = r⁻¹ * r := (inv_mul_cancel₀ hr_pos.ne').symm; nlinarith
        have hterm1 : |-(y * Rz⁻¹ ^ 3) * (fderiv ℝ Ze a (1, 0) - fderiv ℝ Ze (a - w) (1, 0)) * qe (a - w)| ≤ Mq * r⁻¹ := by
          rw [abs_mul, abs_mul, abs_neg, abs_mul, abs_pow, abs_inv, abs_of_pos hRz_pos]
          have h1 : |y| * Rz⁻¹ ^ 3 ≤ Rz⁻¹ ^ 2 := by
            have : |y| * Rz⁻¹ ^ 3 ≤ Rz * Rz⁻¹ ^ 3 := mul_le_mul_of_nonneg_right hy_le (by positivity)
            exact this.trans_eq (by field_simp [hRz_pos.ne'])
          have h2 : Rz⁻¹ ^ 2 ≤ 4 * r⁻¹ ^ 2 := (pow_le_pow_left₀ (by positivity) hinv 2).trans_eq (by ring)
          calc |y| * Rz⁻¹ ^ 3 * |fderiv ℝ Ze a (1, 0) - fderiv ℝ Ze (a - w) (1, 0)| * |qe (a - w)|
              ≤ (4 * r⁻¹ ^ 2) * ((1 / 4) * r) * Mq :=
                mul_le_mul (mul_le_mul (h1.trans h2) (hZex_lip a w) (abs_nonneg _) (by positivity)) hqe0 (abs_nonneg _) (by positivity)
            _ = Mq * r⁻¹ := by field_simp [hr_pos.ne']
        have hterm2 : |Rz⁻¹ * fderiv ℝ qe (a - w) (1, 0)| ≤ 2 * Mq * r⁻¹ := by
          rw [abs_mul, abs_inv, abs_of_pos hRz_pos]
          calc Rz⁻¹ * |fderiv ℝ qe (a - w) (1, 0)| ≤ (2 * r⁻¹) * Mq :=
              mul_le_mul hinv hqe1 (abs_nonneg _) (by positivity)
            _ = 2 * Mq * r⁻¹ := by ring
        rw [hpow1, hpow3, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 * π)⁻¹),
          abs_of_nonneg (ϱ.range _).1]
        have hbr := (abs_add_le _ _).trans (add_le_add hterm1 hterm2)
        have hsum_le : Mq * r⁻¹ + 2 * Mq * r⁻¹ ≤ 4 * Mq * (g1 w + g2 w) := by
          have := hinv_le_g hu_le hv_le hw1 hw2
          have hr_nn : 0 ≤ r⁻¹ := inv_nonneg.2 hr_pos.le
          nlinarith
        calc (2 * π)⁻¹ * ϱ.toFun (w.1 / d) * _
            ≤ (2 * π)⁻¹ * 1 * (4 * Mq * (g1 w + g2 w)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left (ϱ.range _).2 (by positivity)) (hbr.trans hsum_le) (abs_nonneg _) (by positivity)
          _ = env w := by dsimp only [env]; ring
      · push Not at hu_le
        obtain ⟨r₀, hr₀1, hr₀⟩ := ϱ.support
        have h0 : ϱ.toFun (w.1 / d) = 0 := hr₀ _ (by rw [abs_div, abs_of_pos hd_pos, le_div_iff₀ hd_pos]; nlinarith)
        rw [h0, mul_zero, zero_mul, abs_zero]
        have hg1_nn : 0 ≤ g1 w := by dsimp only [g1]; split_ifs <;> positivity
        have hg2_nn : 0 ≤ g2 w := by dsimp only [g2]; split_ifs <;> positivity
        dsimp only [env]; positivity
    · rw [abs_zero]
      have hg1_nn : 0 ≤ g1 w := by dsimp only [g1]; split_ifs <;> positivity
      have hg2_nn : 0 ≤ g2 w := by dsimp only [g2]; split_ifs <;> positivity
      dsimp only [env]; positivity
  have hH_bd : ∀ a ∈ (univ : Set ℝ) ×ˢ P.E, ∀ᵐ w : ℝ × ℝ ∂volume, ‖H a w‖ ≤ env w := fun a ha => by
    filter_upwards [hae_w1, hae_w2] with w hw1 hw2
    exact hH_bound_pt ha.2 hw1 hw2
  have hH_meas : ∀ a ∈ (univ : Set ℝ) ×ˢ P.E, AEStronglyMeasurable (H a) volume := fun a _ => by
    have hmeas_ind : MeasurableSet {w : ℝ × ℝ | a.2 - w.2 ∈ P.E} :=
      hE_meas.preimage (continuous_const.sub continuous_snd).measurable
    have hcont_inner : Measurable (fun w : ℝ × ℝ =>
        (2 * π)⁻¹ * ϱ.toFun (w.1 / d) * (
          -((w.2 + Ze a - Ze (a - w)) *
              (w.1 ^ 2 + (w.2 + Ze a - Ze (a - w)) ^ 2) ^ (-3 / 2 : ℝ)) *
            (fderiv ℝ Ze a (1, 0) - fderiv ℝ Ze (a - w) (1, 0)) * qe (a - w) +
          (w.1 ^ 2 + (w.2 + Ze a - Ze (a - w)) ^ 2) ^ (-1 / 2 : ℝ) *
            fderiv ℝ qe (a - w) (1, 0))) := by
      have h1 : Measurable (fun w : ℝ × ℝ => (2 * π)⁻¹ * ϱ.toFun (w.1 / d)) :=
        (continuous_const.mul (ϱ.smooth.continuous.comp (continuous_fst.div_const d))).measurable
      have hy : Measurable (fun w : ℝ × ℝ => w.2 + Ze a - Ze (a - w)) :=
        ((continuous_snd.add continuous_const).sub (hZe_cd.continuous.comp (continuous_const.sub continuous_id))).measurable
      have hsq : Measurable (fun w : ℝ × ℝ => w.1 ^ 2 + (w.2 + Ze a - Ze (a - w)) ^ 2) :=
        (continuous_fst.pow 2).measurable.add (hy.pow_const 2)
      have hZex : Measurable (fun w : ℝ × ℝ => fderiv ℝ Ze a (1, 0) - fderiv ℝ Ze (a - w) (1, 0)) :=
        (continuous_const.sub (((ContinuousLinearMap.apply ℝ ℝ (1, 0)).continuous.comp
          (hZe_cd.continuous_fderiv (by simp))).comp (continuous_const.sub continuous_id))).measurable
      have hqem : Measurable (fun w : ℝ × ℝ => qe (a - w)) :=
        (hqe_cd.continuous.comp (continuous_const.sub continuous_id)).measurable
      have hqex : Measurable (fun w : ℝ × ℝ => fderiv ℝ qe (a - w) (1, 0)) :=
        (((ContinuousLinearMap.apply ℝ ℝ (1, 0)).continuous.comp
          (hqe_cd.continuous_fderiv (by simp))).comp (continuous_const.sub continuous_id)).measurable
      exact h1.mul (((((hy.mul (hsq.pow_const (-3 / 2 : ℝ))).neg).mul hZex).mul hqem).add
        ((hsq.pow_const (-1 / 2 : ℝ)).mul hqex))
    exact (hcont_inner.ite hmeas_ind measurable_const).aestronglyMeasurable
  have hInt_cont : ContinuousOn (fun a => ∫ w : ℝ × ℝ, H a w) (univ ×ˢ P.E) := by
    intro a₀ ha₀
    have hbad : ∀ c : ℝ, ∀ᵐ w : ℝ × ℝ ∂volume, w.2 ≠ c := fun c => by
      have h1d : ∀ᵐ y : ℝ ∂(volume : Measure ℝ), y ≠ c := by
        rw [ae_iff, show {y : ℝ | ¬y ≠ c} = {c} by ext; simp]; exact measure_singleton c
      rw [Measure.volume_eq_prod]
      exact Measure.quasiMeasurePreserving_snd.ae h1d
    have hne0 : ∀ᵐ w : ℝ × ℝ ∂volume, w ≠ 0 := by
      rw [ae_iff, show {w : ℝ × ℝ | ¬w ≠ (0 : ℝ × ℝ)} = {0} by ext; simp]; exact measure_singleton (0 : ℝ × ℝ)
    refine continuousWithinAt_of_dominated (bound := env)
      (Filter.eventually_of_mem self_mem_nhdsWithin hH_meas)
      (Filter.eventually_of_mem self_mem_nhdsWithin hH_bd) henv_int ?_
    filter_upwards [hne0, hbad (a₀.2 + P.hi), hbad (a₀.2 + P.lo),
      hbad (a₀.2 - P.lo), hbad (a₀.2 - P.hi)] with w hw0 hb1 hb2 hb3 hb4
    have hbdry : a₀.2 - w.2 ≠ -P.hi ∧ a₀.2 - w.2 ≠ -P.lo ∧ a₀.2 - w.2 ≠ P.lo ∧ a₀.2 - w.2 ≠ P.hi :=
      ⟨fun h => hb1 (by linarith), fun h => hb2 (by linarith), fun h => hb3 (by linarith), fun h => hb4 (by linarith)⟩
    by_cases hmem : a₀.2 - w.2 ∈ P.E
    · have hint_E : a₀.2 - w.2 ∈ Ioo (-P.hi) (-P.lo) ∪ Ioo P.lo P.hi := by
        rw [hE_eq] at hmem
        rcases hmem with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨lt_of_le_of_ne h1 hbdry.1.symm, lt_of_le_of_ne h2 hbdry.2.1⟩
        · exact Or.inr ⟨lt_of_le_of_ne h1 hbdry.2.2.1.symm, lt_of_le_of_ne h2 hbdry.2.2.2⟩
      have hopen : IsOpen {a : ℝ × ℝ | a.2 - w.2 ∈ Ioo (-P.hi) (-P.lo) ∪ Ioo P.lo P.hi} :=
        (isOpen_Ioo.union isOpen_Ioo).preimage (continuous_snd.sub continuous_const)
      have hinner_cont : ContinuousAt (fun a : ℝ × ℝ =>
          (2 * π)⁻¹ * ϱ.toFun (w.1 / d) * (
            -((w.2 + Ze a - Ze (a - w)) *
                (w.1 ^ 2 + (w.2 + Ze a - Ze (a - w)) ^ 2) ^ (-3 / 2 : ℝ)) *
              (fderiv ℝ Ze a (1, 0) - fderiv ℝ Ze (a - w) (1, 0)) * qe (a - w) +
            (w.1 ^ 2 + (w.2 + Ze a - Ze (a - w)) ^ 2) ^ (-1 / 2 : ℝ) *
              fderiv ℝ qe (a - w) (1, 0))) a₀ := by
        have hr_pos : 0 < w.1 ^ 2 + (w.2 + Ze a₀ - Ze (a₀ - w)) ^ 2 := by
          have hw_sq : 0 < w.1 ^ 2 + w.2 ^ 2 := by
            by_contra h; push Not at h
            have h1 : w.1 = 0 := by nlinarith [sq_nonneg w.1, sq_nonneg w.2]
            have h2 : w.2 = 0 := by nlinarith [sq_nonneg w.1, sq_nonneg w.2]
            exact hw0 (Prod.ext h1 h2)
          have h1 : 0 < √(w.1 ^ 2 + w.2 ^ 2) := Real.sqrt_pos.2 hw_sq
          have h2 := hrad_cmp a₀ w
          have h3 : 0 < √(w.1 ^ 2 + (w.2 + Ze a₀ - Ze (a₀ - w)) ^ 2) := by linarith
          exact Real.sqrt_pos.1 h3
        have hy_c : ContinuousAt (fun a : ℝ × ℝ => w.2 + Ze a - Ze (a - w)) a₀ :=
          ((continuous_const.add hZe_cd.continuous).sub
            (hZe_cd.continuous.comp (continuous_id.sub continuous_const))).continuousAt
        have hsq_c : ContinuousAt (fun a : ℝ × ℝ => w.1 ^ 2 + (w.2 + Ze a - Ze (a - w)) ^ 2) a₀ :=
          continuousAt_const.add (hy_c.pow 2)
        have hZex_c : ContinuousAt (fun a : ℝ × ℝ => fderiv ℝ Ze a (1, 0) - fderiv ℝ Ze (a - w) (1, 0)) a₀ :=
          (((ContinuousLinearMap.apply ℝ ℝ (1, 0)).continuous.comp (hZe_cd.continuous_fderiv (by simp))).sub
            (((ContinuousLinearMap.apply ℝ ℝ (1, 0)).continuous.comp (hZe_cd.continuous_fderiv (by simp))).comp
              (continuous_id.sub continuous_const))).continuousAt
        have hqe_c : ContinuousAt (fun a : ℝ × ℝ => qe (a - w)) a₀ :=
          (hqe_cd.continuous.comp (continuous_id.sub continuous_const)).continuousAt
        have hqex_c : ContinuousAt (fun a : ℝ × ℝ => fderiv ℝ qe (a - w) (1, 0)) a₀ :=
          (((ContinuousLinearMap.apply ℝ ℝ (1, 0)).continuous.comp (hqe_cd.continuous_fderiv (by simp))).comp
            (continuous_id.sub continuous_const)).continuousAt
        exact continuousAt_const.mul
          ((((((hy_c.mul (hsq_c.rpow continuousAt_const (Or.inl hr_pos.ne'))).neg).mul hZex_c).mul hqe_c).add
            ((hsq_c.rpow continuousAt_const (Or.inl hr_pos.ne')).mul hqex_c)))
      refine hinner_cont.continuousWithinAt.congr_of_eventuallyEq ?_ (by simp [H, hmem])
      filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds hint_E)] with a ha
      have haE : a.2 - w.2 ∈ P.E := by
        rw [hE_eq]; rcases ha with h1 | h1
        · exact Or.inl ⟨h1.1.le, h1.2.le⟩
        · exact Or.inr ⟨h1.1.le, h1.2.le⟩
      simp [H, haE]
    · have hopen : IsOpen {a : ℝ × ℝ | a.2 - w.2 ∉ P.E} := by
        have hcl : IsClosed P.E := by rw [hE_eq]; exact isClosed_Icc.union isClosed_Icc
        exact hcl.isOpen_compl.preimage (continuous_snd.sub continuous_const)
      refine (continuousWithinAt_const (b := (0 : ℝ))).congr_of_eventuallyEq ?_ (by simp [H, hmem])
      filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds hmem)] with a ha
      simp [H, ha]
  refine hInt_cont.congr fun a ha => ?_
  let Gx : ℝ → ℝ × ℝ → ℝ := fun x w =>
    if a.2 - w.2 ∈ P.E then
      (2 * π)⁻¹ * ϱ.toFun (w.1 / d) *
        (w.1 ^ 2 + (w.2 + Ze (x, a.2) - Ze (x - w.1, a.2 - w.2)) ^ 2) ^ (-1 / 2 : ℝ) *
        qe (x - w.1, a.2 - w.2)
    else 0
  have hGx_eq_ind : ∀ x : ℝ,
      (fun w : ℝ × ℝ => ((univ : Set ℝ) ×ˢ P.E).indicator
        (fun p => Gcut ϱ d (x - p.1, a.2 - p.2 + Ze (x, a.2) - Ze p) * qe p) ((x, a.2) - w)) =ᵐ[volume] Gx x := fun x => by
    filter_upwards [hae_w1] with w hw1
    dsimp only [Gx]
    by_cases hmem : a.2 - w.2 ∈ P.E
    · have hmem' : (x, a.2) - w ∈ (univ : Set ℝ) ×ˢ P.E := ⟨trivial, hmem⟩
      rw [Set.indicator_of_mem hmem', ite_eq_left_iff.2 (fun h => absurd hmem h)]
      have hvy_le : |(w.2 + Ze (x, a.2) - Ze (x - w.1, a.2 - w.2)) / d| ≤ 1 / 2 := by
        have hZ1 : |Ze (x, a.2)| ≤ 1 / 4 := by simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hZe_bd 0 (by omega) (x, a.2)
        have hZ2 : |Ze (x - w.1, a.2 - w.2)| ≤ 1 / 4 := by simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hZe_bd 0 (by omega) (x - w.1, a.2 - w.2)
        have h1 : |a.2| ≤ P.hi := ha.2.2
        have h2 : |a.2 - w.2| ≤ P.hi := hmem.2
        have hw2 : |w.2| ≤ 2 * P.hi := by rw [show w.2 = a.2 - (a.2 - w.2) by ring]; exact (abs_sub _ _).trans (by linarith)
        have htri : |w.2 + Ze (x, a.2) - Ze (x - w.1, a.2 - w.2)| ≤ 2 * P.hi + 1 / 2 := by
          calc |w.2 + Ze (x, a.2) - Ze (x - w.1, a.2 - w.2)|
              = |w.2 + (Ze (x, a.2) - Ze (x - w.1, a.2 - w.2))| := by ring_nf
            _ ≤ |w.2| + |Ze (x, a.2) - Ze (x - w.1, a.2 - w.2)| := abs_add_le _ _
            _ ≤ 2 * P.hi + (|Ze (x, a.2)| + |Ze (x - w.1, a.2 - w.2)|) := add_le_add hw2 (abs_sub _ _)
            _ ≤ 2 * P.hi + 1 / 2 := by linarith
        rw [abs_div, abs_of_pos hd_pos, div_le_iff₀ hd_pos]; linarith
      have harg1 : x - ((x, a.2) - w).1 = w.1 := by simp
      have harg2 : a.2 - ((x, a.2) - w).2 = w.2 := by simp
      have hpt : (x, a.2) - w = (x - w.1, a.2 - w.2) := Prod.ext rfl rfl
      rw [harg1, harg2, hpt]
      unfold Gcut
      rw [ϱ.one _ hvy_le, mul_one,
        show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg (by positivity),
        ← Real.sqrt_eq_rpow]
      ring
    · have hnot : (x, a.2) - w ∉ (univ : Set ℝ) ×ˢ P.E := fun hm => hmem hm.2
      rw [Set.indicator_of_notMem hnot, ite_eq_right_iff.2 (fun h => absurd h hmem)]
  have hT_eq_Gx : ∀ x : ℝ, Tcut ϱ d 1 P Zt qt (x, a.2) = ∫ w : ℝ × ℝ, Gx x w := fun x => by
    have h1 := Tcut_integrable_prod ϱ hd_pos hP hZe_cd hZe_bd hMq_nn hqe_cd.continuous.continuousOn
      (fun p _ => by simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hqe_bd 0 (by omega) p) (x, a.2)
    have hT_rew : Tcut ϱ d 1 P Zt qt (x, a.2) =
        ∫ p : ℝ × ℝ, Gcut ϱ d (x - p.1, a.2 - p.2 + Ze (x, a.2) - Ze p) * qe p
          ∂(volume.prod (volume.restrict P.E)) := by
      rw [integral_prod _ h1]; unfold Tcut; simp only [div_one]
      congr 1; ext x'
      exact setIntegral_congr_fun hE_meas fun y' hy' => by
        rw [hZe_eq (x, a.2) ha.2, hZe_eq (x', y') hy', hqe_eq (x', y') hy']
    rw [hT_rew]
    have hmeq : (volume : Measure ℝ).prod (volume.restrict P.E) = volume.restrict ((univ : Set ℝ) ×ˢ P.E) := by
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
    rw [hmeq, ← integral_indicator (MeasurableSet.univ.prod hE_meas)]
    have hsub := MeasureTheory.integral_sub_left_eq_self
      (fun p : ℝ × ℝ => ((univ : Set ℝ) ×ˢ P.E).indicator
        (fun p => Gcut ϱ d (x - p.1, a.2 - p.2 + Ze (x, a.2) - Ze p) * qe p) p) volume (x, a.2)
    rw [← hsub]
    exact integral_congr_ae (hGx_eq_ind x)
  have hGx_int : ∀ x : ℝ, Integrable (Gx x) volume := fun x => by
    have h1 := Tcut_integrable_prod ϱ hd_pos hP hZe_cd hZe_bd hMq_nn hqe_cd.continuous.continuousOn
      (fun p _ => by simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hqe_bd 0 (by omega) p) (x, a.2)
    have hmeq : (volume : Measure ℝ).prod (volume.restrict P.E) = volume.restrict ((univ : Set ℝ) ×ˢ P.E) := by
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
    have h1_on : IntegrableOn (fun p => Gcut ϱ d (x - p.1, a.2 - p.2 + Ze (x, a.2) - Ze p) * qe p)
        ((univ : Set ℝ) ×ˢ P.E) volume := by rw [IntegrableOn, ← hmeq]; exact h1
    have hind : Integrable (((univ : Set ℝ) ×ˢ P.E).indicator
        (fun p => Gcut ϱ d (x - p.1, a.2 - p.2 + Ze (x, a.2) - Ze p) * qe p)) volume :=
      (integrable_indicator_iff (MeasurableSet.univ.prod hE_meas)).2 h1_on
    exact (hind.comp_sub_left (x, a.2)).congr (hGx_eq_ind x)
  have hGx_hasDeriv : HasDerivAt (fun x => ∫ w : ℝ × ℝ, Gx x w) (∫ w : ℝ × ℝ, H a w) a.1 := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F' := fun x w => H (x, a.2) w)
      (bound := env) (s := univ) univ_mem
      (Eventually.of_forall fun x => (hGx_int x).aestronglyMeasurable)
      (hGx_int a.1) (hH_meas a ha) ?_ henv_int ?_).2
    · filter_upwards [hae_w1, hae_w2] with w hw1 hw2 x _
      exact hH_bound_pt (a := (x, a.2)) ha.2 hw1 hw2
    · filter_upwards [hae_w1] with w hw1 x _
      dsimp only [Gx, H]
      split_ifs with hmem
      · have hdZ1 : HasDerivAt (fun t => Ze (t, a.2)) (fderiv ℝ Ze (x, a.2) (1, 0)) x :=
          (hZe_cd.differentiable (by simp) (x, a.2)).hasFDerivAt.comp_hasDerivAt x
            ((hasDerivAt_id' x).prodMk (hasDerivAt_const x a.2))
        have hdZ2 : HasDerivAt (fun t => Ze (t - w.1, a.2 - w.2)) (fderiv ℝ Ze (x - w.1, a.2 - w.2) (1, 0)) x :=
          (hZe_cd.differentiable (by simp) (x - w.1, a.2 - w.2)).hasFDerivAt.comp_hasDerivAt x
            (((hasDerivAt_id' x).sub_const w.1).prodMk (hasDerivAt_const x (a.2 - w.2)))
        have hdq : HasDerivAt (fun t => qe (t - w.1, a.2 - w.2)) (fderiv ℝ qe (x - w.1, a.2 - w.2) (1, 0)) x :=
          (hqe_cd.differentiable (by simp) (x - w.1, a.2 - w.2)).hasFDerivAt.comp_hasDerivAt x
            (((hasDerivAt_id' x).sub_const w.1).prodMk (hasDerivAt_const x (a.2 - w.2)))
        have hdy : HasDerivAt (fun t => w.2 + Ze (t, a.2) - Ze (t - w.1, a.2 - w.2))
            (fderiv ℝ Ze (x, a.2) (1, 0) - fderiv ℝ Ze (x - w.1, a.2 - w.2) (1, 0)) x := by
          have h1 := ((hasDerivAt_const x w.2).fun_add hdZ1).fun_sub hdZ2
          simpa only [zero_add] using h1
        have hdsq : HasDerivAt (fun t => w.1 ^ 2 + (w.2 + Ze (t, a.2) - Ze (t - w.1, a.2 - w.2)) ^ 2)
            (2 * (w.2 + Ze (x, a.2) - Ze (x - w.1, a.2 - w.2)) *
              (fderiv ℝ Ze (x, a.2) (1, 0) - fderiv ℝ Ze (x - w.1, a.2 - w.2) (1, 0))) x := by
          have hp := hdy.pow 2
          have hadd := (hasDerivAt_const x (w.1 ^ 2)).fun_add hp
          convert hadd using 1; ring
        have hpos_sq : 0 < w.1 ^ 2 + (w.2 + Ze (x, a.2) - Ze (x - w.1, a.2 - w.2)) ^ 2 := by positivity
        have hdrpow : HasDerivAt (fun t => (w.1 ^ 2 + (w.2 + Ze (t, a.2) - Ze (t - w.1, a.2 - w.2)) ^ 2) ^ (-1 / 2 : ℝ))
            (-((w.2 + Ze (x, a.2) - Ze (x - w.1, a.2 - w.2)) *
              (w.1 ^ 2 + (w.2 + Ze (x, a.2) - Ze (x - w.1, a.2 - w.2)) ^ 2) ^ (-3 / 2 : ℝ)) *
              (fderiv ℝ Ze (x, a.2) (1, 0) - fderiv ℝ Ze (x - w.1, a.2 - w.2) (1, 0))) x := by
          have h1 := hdsq.rpow_const (p := (-1 / 2 : ℝ)) (Or.inl hpos_sq.ne')
          have hexp : (-1 / 2 : ℝ) - 1 = (-3 / 2 : ℝ) := by norm_num
          rw [hexp] at h1
          convert h1 using 1; ring
        have hprod := (hdrpow.fun_mul hdq).const_mul ((2 * π)⁻¹ * ϱ.toFun (w.1 / d))
        have hpt : (x, a.2) - w = (x - w.1, a.2 - w.2) := Prod.ext rfl rfl
        rw [hpt]
        have hfun_eq : (fun t => (2 * π)⁻¹ * ϱ.toFun (w.1 / d) *
            (w.1 ^ 2 + (w.2 + Ze (t, a.2) - Ze (t - w.1, a.2 - w.2)) ^ 2) ^ (-1 / 2 : ℝ) *
            qe (t - w.1, a.2 - w.2)) =
            fun t => (2 * π)⁻¹ * ϱ.toFun (w.1 / d) *
              ((w.1 ^ 2 + (w.2 + Ze (t, a.2) - Ze (t - w.1, a.2 - w.2)) ^ 2) ^ (-1 / 2 : ℝ) *
              qe (t - w.1, a.2 - w.2)) := funext fun _ => by ring
        rw [hfun_eq]
        exact hprod
      · exact hasDerivAt_const x 0
  dsimp only [dxT]
  rw [show (fun x => Tcut ϱ d 1 P Zt qt (x, a.2)) = fun x => ∫ w : ℝ × ℝ, Gx x w from funext hT_eq_Gx]
  exact hGx_hasDeriv.deriv

/-- Continuity of `dxT ϱ k lam P Z q` on `univ ×ˢ P.E` for `C²`-small `Zt`, `PerX N` `C¹` `q`,
and `KindOK (4 * (P.hi + 1)) k` (for both `some d` and `none`). -/
theorem dxT_continuousOn_of_c1 (ϱ : GevreyBump) {P : Profile} (hP : P.IsStrip) {N lam : ℝ}
    (hN : 0 < N) (hlam : 0 < lam) {Z q : ℝ × ℝ → ℝ}
    (hZt_Cm : CmLe P 2 (fun p => Z (lam * p.1, p.2)) (stripExtSmallEps hP))
    (hq_per : PerX N q) (hq_cd1 : ContDiffOn ℝ (1 : ℕ) q (univ ×ˢ P.E))
    {k : Option ℝ} (hk : KindOK (4 * (P.hi + 1)) k) :
    ContinuousOn (dxT ϱ k lam P Z q) (univ ×ˢ P.E) := by
  have hlo := hP.lo_pos
  have hlt := hP.lo_lt_hi
  have hE_eq : P.E = Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi := profile_E_eq_union hP
  have hE_meas : MeasurableSet P.E := by rw [hE_eq]; exact measurableSet_Icc.union measurableSet_Icc
  let Zt : ℝ × ℝ → ℝ := fun p => Z (lam * p.1, p.2)
  let qt : ℝ × ℝ → ℝ := fun p => q (lam * p.1, p.2)
  suffices h1 : ContinuousOn (dxT ϱ k 1 P Zt qt) (univ ×ˢ P.E) by
    have hcomp : ContinuousOn (fun a : ℝ × ℝ => lam⁻¹ * dxT ϱ k 1 P Zt qt (a.1 / lam, a.2)) (univ ×ˢ P.E) :=
      continuousOn_const.mul (h1.comp ((continuous_fst.div_const lam).prodMk continuous_snd).continuousOn
        fun a ha => ⟨trivial, ha.2⟩)
    refine hcomp.congr fun a ha => ?_
    have hsc := ((dxT_props_of_c1 ϱ hP hN hlam hZt_Cm).1 hq_per hq_cd1 ha.2).2.2 k
    dsimp only [Zt, qt]
    rw [← hsc, ← mul_assoc, inv_mul_cancel₀ hlam.ne', one_mul]
  let Ze : ℝ × ℝ → ℝ := StripExt.stripExtOp P.lo P.hi hlo hlt 2 Zt
  have hExt2 := (StripExt.stripExtOp_contDiff_and_bound hlo hlt 2).choose_spec
  set C2 := (StripExt.stripExtOp_contDiff_and_bound hlo hlt 2).choose
  have hZe_res := hExt2.2 Zt (stripExtSmallEps hP) (stripExtSmallEps_pos hP).le
    (by rw [← hE_eq]; exact hZt_Cm.1) (by rw [← hE_eq]; exact hZt_Cm.2)
  have hZe_cd : ContDiff ℝ (2 : ℕ) Ze := hZe_res.1
  have hZe_bd : ∀ i ≤ 2, ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ i Ze p‖ ≤ 1 / 4 := fun i hi p =>
    (hZe_res.2 i hi p).trans (by
      have hne : (StripExt.stripExtOp_contDiff_and_bound hlo hlt 2).choose ≠ 0 := hExt2.1.ne'
      have hmul : C2 * stripExtSmallEps hP = 1 / 4 := by
        dsimp only [stripExtSmallEps, C2]; field_simp [hne]
      exact hmul.le)
  have hZe_eq : ∀ p : ℝ × ℝ, p.2 ∈ P.E → Ze p = Zt p := fun p hp =>
    StripExt.stripExtOp_eq_of_mem hlo hlt 2 Zt (by rwa [← hE_eq])
  have hqt_per : PerX (N / lam) qt := fun p => by
    dsimp only [qt]; rw [show lam * (p.1 + 2 * π * (N / lam)) = lam * p.1 + 2 * π * N by field_simp [hlam.ne']]
    exact hq_per (lam * p.1, p.2)
  have hqt_cd1 : ContDiffOn ℝ (1 : ℕ) qt (univ ×ˢ P.E) :=
    hq_cd1.comp ((contDiff_const.mul contDiff_fst).prodMk contDiff_snd).contDiffOn fun p hp => ⟨trivial, hp.2⟩
  obtain ⟨M1, hM1_nn, hqt_Cm⟩ := c1_bdd_of_perX_contDiffOn hP (div_pos hN hlam) hqt_per hqt_cd1
  obtain ⟨C1, hC1_pos, hExt1⟩ := StripExt.stripExtOp_contDiff_and_bound hlo hlt 1
  let qe := StripExt.stripExtOp P.lo P.hi hlo hlt 1 qt
  have hqe_res := hExt1 qt M1 hM1_nn (by rw [← hE_eq]; exact hqt_Cm.1) (by rw [← hE_eq]; exact hqt_Cm.2)
  have hqe_cd : ContDiff ℝ (1 : ℕ) qe := hqe_res.1
  set Mq := C1 * M1
  have hMq_nn : 0 ≤ Mq := by positivity
  have hqe_bd : ∀ i ≤ 1, ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ i qe p‖ ≤ Mq := hqe_res.2
  have hqe_eq : ∀ p : ℝ × ℝ, p.2 ∈ P.E → qe p = qt p := fun p hp =>
    StripExt.stripExtOp_eq_of_mem hlo hlt 1 qt (by rwa [← hE_eq])
  have hcont_some : ∀ d ≥ 4 * (P.hi + 1), ContinuousOn (dxT ϱ (some d) 1 P Zt qt) (univ ×ˢ P.E) :=
    fun d hd => dxT_continuousOn_some_one ϱ hP hd hZe_cd hZe_bd hZe_eq hqe_cd hMq_nn hqe_bd hqe_eq
  cases k with
  | some d => exact hcont_some d hk
  | none =>
    have hunif := (dxT_one_tendstoUniformlyOn ϱ hP hZe_cd hZe_bd hqe_cd hMq_nn hqe_bd).2
    have hD_eq : ∀ d' : ℝ, ∀ a ∈ (univ : Set ℝ) ×ˢ P.E,
        dxT ϱ (some d') 1 P Zt qt a =
          deriv (fun x => ∫ x', ∫ y' in P.E, Gcut ϱ d' (x - x', a.2 - y' + Ze (x, a.2) - Ze (x', y')) * qe (x', y')) a.1 :=
      fun d' a ha => by
        dsimp only [dxT]; congr 1; ext x; unfold Tcut; simp only [div_one]
        congr 1; ext x'
        exact setIntegral_congr_fun hE_meas fun y' hy' => by
          rw [hZe_eq (x, a.2) ha.2, hZe_eq (x', y') hy', hqe_eq (x', y') hy']
    have hunif' : TendstoUniformlyOn (fun d' a => dxT ϱ (some d') 1 P Zt qt a)
        (dxT ϱ none 1 P Zt qt) atTop (univ ×ˢ P.E) := by
      refine (hunif.congr ?_).congr_right ?_
      · filter_upwards with d' a ha; exact (hD_eq d' a ha).symm
      · intro a ha; dsimp only [dxT]; congr 1; funext d'; exact (hD_eq d' a ha).symm
    exact hunif'.continuousOn ((eventually_ge_atTop (4 * (P.hi + 1))).mono fun d' hd' => hcont_some d' hd').frequently

end SQG.NonlinClose
