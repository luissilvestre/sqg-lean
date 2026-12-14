/-
Cylinder-to-mode assembly infrastructure for Proposition 9.1 (`SQG.earlylow`, `sqg.tex` §9.7):
1. `Tuned` lower bound `(2 / 3) * S.lamC ≤ lamf` for large `L` and `ApOK` mode bound `2 * n ≤ 3 * N`;
2. Density of `IsTest1D` in `L2E`, weak-to-strong `AEStronglyMeasurable` in `L2E`, Riemann-sum
   measurability of interval integrals, and pointwise-to-`H1D` `AEStronglyMeasurable` lifting;
3. Canonical `H1D` horizontal Fourier mode extraction (`extractH1D`, `fMode0Raw`, `fModeCosRaw`,
   `fModeSinRaw`) with linearity, `H1D.inclCLM` consistency, pointwise `derivRep 0` agreement,
   `AEStronglyMeasurable` lifting from `F.cont` + `F.meas`, and simultaneous `N`-independent
   Parseval sum bound from `HmLe N P j f A`;
4. Direct `H1D j` trigonometric-sum synthesis into `HmLe N P j` (`N`-independent!), `PerX`,
   `ContinuousOn`, `LowFreq`, and finite Minkowski integral inequality via `EuclideanSpace`;
5. Pointwise `graphOpSingle` / `modeZero` mild-ODE evaluation (bridging `PerModeNeumann` into
   `LowFreqFourier.mildSol_finset_trigSum`) and exact pointwise `eigenLiftH1D` ↔ `waveFre`/`waveFim`
   identification.
-/
import Sqg.Strip.Wave
import Sqg.Strip.Passage.PerModeNeumann
import Sqg.Strip.Passage.LowFreqFourier
import Mathlib.Analysis.InnerProductSpace.l2Space

open Real Set MeasureTheory Filter
open scoped ContDiff Topology ENNReal RealInnerProductSpace

noncomputable section

namespace SQG.PassageAux

private lemma intervalIntegral_finset_sum_ela {ι : Type*} {a b : ℝ} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∫ x in a..b, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  have hsum_int : ∀ t : Finset ι, (∀ j ∈ t, IntervalIntegrable (f j) volume a b) →
      IntervalIntegrable (fun x => ∑ j ∈ t, f j x) volume a b := by
    intro t; induction t using Finset.induction_on with
    | empty => intro _; simp [intervalIntegrable_const]
    | insert k t hk iht =>
      intro ht
      have heq : (fun x => ∑ j ∈ insert k t, f j x) = fun x => f k x + ∑ j ∈ t, f j x := by
        funext x; exact Finset.sum_insert hk
      rw [heq]
      exact (ht k (Finset.mem_insert_self k t)).add (iht fun j hj => ht j (Finset.mem_insert_of_mem hj))
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have h1 := hf i (Finset.mem_insert_self i s)
    have h2 : ∀ j ∈ s, IntervalIntegrable (f j) volume a b := fun j hj =>
      hf j (Finset.mem_insert_of_mem hj)
    have heq : (fun x => ∑ j ∈ insert i s, f j x) = fun x => f i x + ∑ j ∈ s, f j x := by
      funext x; exact Finset.sum_insert hi
    rw [heq, intervalIntegral.integral_add h1 (hsum_int s h2), Finset.sum_insert hi, ih h2]

private lemma continuousOn_sum_ela {ι α : Type*} [TopologicalSpace α] {S : Set α}
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, ContinuousOn (f i) S) :
    ContinuousOn (fun x => ∑ i ∈ s, f i x) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousOn_const]
  | insert i s hi ih =>
    have heq : (fun x => ∑ j ∈ insert i s, f j x) = fun x => f i x + ∑ j ∈ s, f j x := by
      funext x; exact Finset.sum_insert hi
    rw [heq]
    exact (hf i (Finset.mem_insert_self i s)).add (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private lemma continuous_sum_ela {ι α : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  rw [← continuousOn_univ]
  exact continuousOn_sum_ela s f fun i hi => (hf i hi).continuousOn

private lemma intervalIntegrable_clm_comp {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {a b : ℝ} (L : E →L[ℝ] F) {f : ℝ → E}
    (hf : IntervalIntegrable f volume a b) :
    IntervalIntegrable (fun x => L (f x)) volume a b :=
  ⟨L.integrable_comp hf.1, L.integrable_comp hf.2⟩

private lemma integrable_finset_sum_ela {ι α : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x => ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have heq : (fun x => ∑ j ∈ insert i s, f j x) = fun x => f i x + ∑ j ∈ s, f j x := by
      funext x; exact Finset.sum_insert hi
    rw [heq]
    exact (hf i (Finset.mem_insert_self i s)).add (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private lemma integral_finset_sum_ela {ι α : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have h1 := hf i (Finset.mem_insert_self i s)
    have h2 : ∀ j ∈ s, Integrable (f j) μ := fun j hj => hf j (Finset.mem_insert_of_mem hj)
    have heq : (fun x => ∑ j ∈ insert i s, f j x) = fun x => f i x + ∑ j ∈ s, f j x := by
      funext x; exact Finset.sum_insert hi
    rw [heq, integral_add h1 (integrable_finset_sum_ela s f h2), Finset.sum_insert hi, ih h2]

/-! ### Part 1: `Tuned` lower bound and `ApOK` mode cutoff `2 * n ≤ 3 * N` -/

/-- For `L` sufficiently large, `Tuned S L lamf q Pv` forces `(2 / 3) * S.lamC ≤ lamf`. -/
theorem tuned_lamf_ge_two_thirds {S : Shear} {c C : ℝ} (hS : GoodShear S c C) :
    ∃ L_tune : ℝ, 1 ≤ L_tune ∧
      ∀ {L lamf : ℝ} {q Pv : ℝ → ℝ}, L_tune ≤ L → Tuned S L lamf q Pv →
        (2 / 3 : ℝ) * S.lamC ≤ lamf := by
  have hcross := blocks_crossing hS 0 le_rfl
  have hlamC : 0 < S.lamC := hcross.1
  have hIcc_ne : (Icc (S.lamC / 2) ((2 / 3 : ℝ) * S.lamC)).Nonempty :=
    ⟨S.lamC / 2, le_rfl, by linarith⟩
  have hIcc_sub : Icc (S.lamC / 2) ((2 / 3 : ℝ) * S.lamC) ⊆ Ioo 0 S.lamC := fun κ hκ =>
    ⟨by linarith [hκ.1], by linarith [hκ.2]⟩
  have hz_cont : ContinuousOn (fun κ => S.zOf κ 0) (Icc (S.lamC / 2) ((2 / 3 : ℝ) * S.lamC)) :=
    (zOf_continuousOn hS).mono hIcc_sub
  obtain ⟨κ₀, hκ₀_mem, hκ₀_min⟩ := isCompact_Icc.exists_isMinOn hIcc_ne hz_cont
  have hκ₀_ioo := hIcc_sub hκ₀_mem
  have hΔ₀ : S.Delta κ₀ 0 < 0 := hcross.2.2.2.2.1 κ₀ hκ₀_ioo.1 hκ₀_ioo.2
  obtain ⟨z₀, q₀, P₀, hcr₀⟩ := (critical_iff hS κ₀ 0 hκ₀_ioo.1 le_rfl).2 hΔ₀
  have hz₀_eq : S.zOf κ₀ 0 = z₀ := zOf_eq hS κ₀ 0 hκ₀_ioo.1 le_rfl hcr₀
  have hz₀_pos : 0 < S.zOf κ₀ 0 := hz₀_eq ▸ hcr₀.z_pos
  refine ⟨max 1 ((S.zOf κ₀ 0)⁻¹ + 1), le_max_left _ _, fun {L lamf q Pv} hL ht => ?_⟩
  have hL1 : 1 ≤ L := (le_max_left _ _).trans hL
  have hLpos : 0 < L := lt_of_lt_of_le zero_lt_one hL1
  have hLinv : (S.zOf κ₀ 0)⁻¹ < L := lt_of_lt_of_le (by linarith) ((le_max_right _ _).trans hL)
  have hlamf_pos : 0 < lamf := lt_of_lt_of_le (half_pos hlamC) ht.near
  have hz_lamf : S.zOf lamf 0 = (L ^ (12 : ℕ))⁻¹ := zOf_eq hS lamf 0 hlamf_pos le_rfl ht.crit
  by_contra hlt
  push Not at hlt
  have hmem : lamf ∈ Icc (S.lamC / 2) ((2 / 3 : ℝ) * S.lamC) := ⟨ht.near, hlt.le⟩
  have hmin : S.zOf κ₀ 0 ≤ S.zOf lamf 0 := hκ₀_min hmem
  have hpow : L ≤ L ^ (12 : ℕ) := by
    calc L = L ^ (1 : ℕ) := (pow_one L).symm
      _ ≤ L ^ (12 : ℕ) := pow_le_pow_right₀ hL1 (by norm_num)
  have hlt2 : (L ^ (12 : ℕ))⁻¹ < S.zOf κ₀ 0 := by
    calc (L ^ (12 : ℕ))⁻¹ ≤ L⁻¹ := inv_anti₀ hLpos hpow
      _ < S.zOf κ₀ 0 := by rwa [inv_lt_comm₀ hLpos hz₀_pos]
  linarith

/-- Any mode `n ≥ 1` with `lamf / L ^ 12 ≤ S.sigma (lamf * n / N) 0` and `(2 / 3) * S.lamC ≤ lamf`
satisfies `2 * n ≤ 3 * N` (hence `n ∈ Finset.Icc 1 (3 * N / 2)`). -/
lemma apOK_le_three_halves {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    {L lamf : ℝ} {N n : ℕ} (hN : 1 ≤ N) (hL : 0 < L)
    (hlamf_lo : (2 / 3 : ℝ) * S.lamC ≤ lamf) (hn1 : 1 ≤ n)
    (hsup : lamf / L ^ (12 : ℕ) ≤ S.sigma (lamf * (n : ℝ) / N) 0) :
    2 * n ≤ 3 * N := by
  have hcross := blocks_crossing hS 0 le_rfl
  have hlamC : 0 < S.lamC := hcross.1
  have hlamf_pos : 0 < lamf := by linarith
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have hκ_pos : 0 < lamf * (n : ℝ) / N := by positivity
  have hσ_pos : 0 < S.sigma (lamf * (n : ℝ) / N) 0 :=
    lt_of_lt_of_le (div_pos hlamf_pos (pow_pos hL 12)) hsup
  have hκ_lt : lamf * (n : ℝ) / N < S.lamC := by
    by_contra hge
    push Not at hge
    have hΔ_nn : 0 ≤ S.Delta (lamf * (n : ℝ) / N) 0 := by
      rcases eq_or_lt_of_le hge with hEq | hGt
      · rw [← hEq]; unfold Shear.lamC; rw [hcross.2.1]
      · exact (hcross.2.2.2.2.2 _ hGt).le
    have hno : ¬ ∃ z q Pv, S.IsCritical (lamf * (n : ℝ) / N) 0 z q Pv := by
      intro h; linarith [(critical_iff hS _ 0 hκ_pos le_rfl).1 h]
    have hz0 : S.zOf (lamf * (n : ℝ) / N) 0 = 0 := by unfold Shear.zOf; rw [dite_eq_right hno]
    unfold Shear.sigma at hσ_pos
    rw [hz0, mul_zero] at hσ_pos
    exact lt_irrefl 0 hσ_pos
  have hdiv : (n : ℝ) / (N : ℝ) < 3 / 2 := by
    have h1 : lamf * ((n : ℝ) / N) < (3 / 2 : ℝ) * lamf := by
      calc lamf * ((n : ℝ) / N) = lamf * (n : ℝ) / N := by ring
        _ < S.lamC := hκ_lt
        _ ≤ (3 / 2 : ℝ) * lamf := by linarith
    exact lt_of_mul_lt_mul_left (by linarith : lamf * ((n : ℝ) / N) < lamf * (3 / 2 : ℝ)) hlamf_pos.le
  have hreal : (2 * n : ℝ) < (3 * N : ℝ) := by
    have := (div_lt_iff₀ hNpos).1 hdiv; linarith
  have hnat : 2 * n < 3 * N := by exact_mod_cast hreal
  omega

/-! ### Part 2: `IsTest1D` density, Hilbert weak-to-strong & Riemann-sum `AEStronglyMeasurable` -/

/-- The subspace of `IsTest1D lo hi` test functions is dense in `L2E lo hi`. -/
theorem dense_isTest1D_L2E {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi) :
    Dense ({v : L2E lo hi | ∃ φ : ℝ → ℝ, IsTest1D lo hi φ ∧ (v : ℝ → ℝ) =ᵐ[volume.restrict (symE lo hi)] φ}) := by
  set μ : Measure ℝ := volume.restrict (symE lo hi)
  have : IsFiniteMeasure μ := isFiniteMeasure_symE hlo
  set U : Set ℝ := Ioo (-hi) (-lo) ∪ Ioo lo hi
  have hU_open : IsOpen U := isOpen_Ioo.union isOpen_Ioo
  have hμ_eq : μ = volume.restrict U := volume_restrict_symE_eq_open hlo
  have hmemLp_test : ∀ φ, IsTest1D lo hi φ → MemLp φ 2 μ := fun φ hφ => by
    obtain ⟨M, hM⟩ := (isCompact_symE hlo).exists_bound_of_continuousOn hφ.1.continuous.continuousOn
    refine MemLp.of_bound hφ.1.continuous.aestronglyMeasurable M ?_
    filter_upwards [ae_restrict_mem (measurableSet_symE hlo)] with y hy
    exact hM y hy
  let V : Submodule ℝ (L2E lo hi) :=
    { carrier := {v : L2E lo hi | ∃ φ : ℝ → ℝ, IsTest1D lo hi φ ∧ (v : ℝ → ℝ) =ᵐ[μ] φ}
      zero_mem' := ⟨0, ⟨contDiff_const, (hi - lo) / 2, by linarith, fun _ _ => rfl⟩,
        Lp.coeFn_zero ℝ 2 μ⟩
      add_mem' := by
        rintro u v ⟨φ₁, h1, hu⟩ ⟨φ₂, h2, hv⟩
        refine ⟨fun y => φ₁ y + φ₂ y, ?_, ?_⟩
        · obtain ⟨δ₁, hδ₁, hs1⟩ := h1.2
          obtain ⟨δ₂, hδ₂, hs2⟩ := h2.2
          refine ⟨h1.1.add h2.1, min δ₁ δ₂, lt_min hδ₁ hδ₂, fun y hy => ?_⟩
          have h1' : |y| ≤ lo + δ₁ ∨ hi - δ₁ ≤ |y| := hy.imp
            (fun h => h.trans (by linarith [min_le_left δ₁ δ₂]))
            (fun h => le_trans (by linarith [min_le_left δ₁ δ₂]) h)
          have h2' : |y| ≤ lo + δ₂ ∨ hi - δ₂ ≤ |y| := hy.imp
            (fun h => h.trans (by linarith [min_le_right δ₁ δ₂]))
            (fun h => le_trans (by linarith [min_le_right δ₁ δ₂]) h)
          simp [hs1 y h1', hs2 y h2']
        · filter_upwards [Lp.coeFn_add u v, hu, hv] with y hadd h1 h2
          rw [hadd, Pi.add_apply, h1, h2]
      smul_mem' := by
        rintro c u ⟨φ, hφ, hu⟩
        obtain ⟨δ, hδ, hs⟩ := hφ.2
        refine ⟨fun y => c * φ y, ⟨contDiff_const.mul hφ.1, δ, hδ, fun y hy => by simp [hs y hy]⟩, ?_⟩
        filter_upwards [Lp.coeFn_smul c u, hu] with y hsm h1
        rw [hsm, Pi.smul_apply, smul_eq_mul, h1] }
  change Dense (V : Set (L2E lo hi))
  rw [Submodule.dense_iff_topologicalClosure_eq_top, ← Submodule.orthogonal_eq_bot_iff, eq_bot_iff]
  intro h hh
  have hh_orth : ∀ v ∈ V, ⟪v, h⟫ = 0 := fun v hv =>
    (Submodule.mem_orthogonal _ _).mp hh v (Submodule.le_topologicalClosure V hv)
  let hfn : ℝ → ℝ := (h : ℝ → ℝ)
  have hh_intU : IntegrableOn hfn U volume := by
    have h1 : Integrable hfn μ := (Lp.memLp h).integrable one_le_two
    rwa [hμ_eq] at h1
  have hzero_U : ∀ᵐ y ∂volume, y ∈ U → hfn y = 0 := by
    refine hU_open.ae_eq_zero_of_integral_contDiff_smul_eq_zero hh_intU.locallyIntegrableOn ?_
    intro φ hφ_cd hφ_comp hφ_sub
    have hφ_test : IsTest1D lo hi φ := isTest1D_of_compact_open hlo hlt hφ_cd hφ_comp hφ_sub
    let v : L2E lo hi := (hmemLp_test φ hφ_test).toLp φ
    have h0 : ⟪v, h⟫ = 0 := hh_orth v ⟨φ, hφ_test, MemLp.coeFn_toLp _⟩
    rw [L2.inner_def] at h0
    have h1 : (∫ y, φ y • hfn y) = ∫ y in U, φ y * hfn y := by
      rw [← integral_indicator hU_open.measurableSet]
      congr 1; ext y
      by_cases hy : y ∈ U
      · simp [hy]
      · have hφ0 : φ y = 0 := by by_contra hne; exact hy (hφ_sub (subset_tsupport φ hne))
        simp [hy, hφ0]
    rw [h1, ← hμ_eq]
    have h2 : (∫ y, φ y * hfn y ∂μ) = ∫ y, ⟪(v : ℝ → ℝ) y, hfn y⟫ ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [(hmemLp_test φ hφ_test).coeFn_toLp] with y hy
      rw [hy]; show φ y * hfn y = hfn y * φ y; ring
    rw [h2]; exact h0
  refine Lp.ext ?_
  have h1 : ∀ᵐ y ∂μ, hfn y = 0 := by
    rw [hμ_eq, ae_restrict_iff' hU_open.measurableSet]
    exact hzero_U
  filter_upwards [h1, Lp.coeFn_zero ℝ 2 μ] with y hy h0
  rw [h0, Pi.zero_apply]; exact hy

/-- Weak-to-strong `AEStronglyMeasurable` in `L2E lo hi`: if `τ ↦ ∫_E (g τ) * φ` is
`AEStronglyMeasurable` for every `φ` with `IsTest1D lo hi φ`, then `g : ℝ → L2E lo hi` is
`AEStronglyMeasurable`. -/
theorem aestronglyMeasurable_L2E_of_test1D {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi)
    {μ₀ : Measure ℝ} {g : ℝ → L2E lo hi}
    (hweak : ∀ φ : ℝ → ℝ, IsTest1D lo hi φ →
      AEStronglyMeasurable (fun τ => ∫ y in symE lo hi, (g τ : ℝ → ℝ) y * φ y) μ₀) :
    AEStronglyMeasurable g μ₀ := by
  have : IsFiniteMeasure (volume.restrict (symE lo hi)) := isFiniteMeasure_symE hlo
  -- First show `τ ↦ ⟪g τ, v⟫` is `AEStronglyMeasurable` for EVERY `v : L2E lo hi`
  have hinner_m : ∀ v : L2E lo hi, AEStronglyMeasurable (fun τ => ⟪g τ, v⟫) μ₀ := by
    intro v
    have hdense := dense_isTest1D_L2E hlo hlt
    have hex : ∀ k : ℕ, ∃ w : L2E lo hi, ‖w - v‖ < (k + 1 : ℝ)⁻¹ ∧
        ∃ φ : ℝ → ℝ, IsTest1D lo hi φ ∧ (w : ℝ → ℝ) =ᵐ[volume.restrict (symE lo hi)] φ := by
      intro k
      obtain ⟨w, hw_mem, hw_ball⟩ := Metric.mem_closure_iff.1 (hdense v) ((k + 1 : ℝ)⁻¹) (by positivity)
      rw [dist_eq_norm, norm_sub_rev] at hw_ball
      exact ⟨w, hw_ball, hw_mem⟩
    choose w hw_dist φ hφ_test hw_ae using hex
    refine aestronglyMeasurable_of_tendsto_ae atTop (f := fun k τ => ⟪g τ, w k⟫) (fun k => ?_) ?_
    · have heq : (fun τ => ⟪g τ, w k⟫) = fun τ => ∫ y in symE lo hi, (g τ : ℝ → ℝ) y * φ k y := by
        funext τ
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [hw_ae k] with y hy
        rw [hy]; show φ k y * (g τ : ℝ → ℝ) y = (g τ : ℝ → ℝ) y * φ k y; ring
      rw [heq]; exact hweak (φ k) (hφ_test k)
    · refine Eventually.of_forall fun τ => ?_
      have hw_lim : Tendsto w atTop (𝓝 v) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨K, hK⟩ := exists_nat_gt ε⁻¹
        refine ⟨K, fun k hk => ?_⟩
        rw [dist_eq_norm]
        refine (hw_dist k).trans ?_
        have hk1 : ε⁻¹ < (k + 1 : ℝ) := lt_of_lt_of_le hK (by exact_mod_cast Nat.le_succ_of_le hk)
        exact (inv_lt_comm₀ (by positivity) hε).2 hk1
      exact ((continuous_const.inner continuous_id).tendsto v).comp hw_lim
  -- Expand `g τ` in a countable Hilbert basis of the separable Hilbert space `L2E lo hi`!
  classical
  obtain ⟨ι, b, _⟩ := exists_hilbertBasis ℝ (L2E lo hi)
  have hcnt : Countable ι := by
    have : CompactSpace (symE lo hi) := isCompact_iff_compactSpace.1 (isCompact_symE hlo)
    obtain ⟨dC, hdC⟩ := TopologicalSpace.exists_dense_seq C(symE lo hi, ℝ)
    let extE : C(symE lo hi, ℝ) → ℝ → ℝ := fun f y => if hy : y ∈ symE lo hi then f ⟨y, hy⟩ else 0
    have hext_mem : ∀ f : C(symE lo hi, ℝ), MemLp (extE f) 2 (volume.restrict (symE lo hi)) := fun f => by
      have hcont_on : ContinuousOn (extE f) (symE lo hi) := by
        intro y hy
        rw [Metric.continuousWithinAt_iff]
        intro ε hε
        obtain ⟨δ, hδ, h⟩ := Metric.continuous_iff.1 f.continuous ⟨y, hy⟩ ε hε
        refine ⟨δ, hδ, fun z hz hdz => ?_⟩
        dsimp [extE]; rw [dite_eq_left hz, dite_eq_left hy]
        exact h ⟨z, hz⟩ hdz
      refine MemLp.of_bound (hcont_on.aestronglyMeasurable (measurableSet_symE hlo)) ‖f‖ ?_
      filter_upwards [ae_restrict_mem (measurableSet_symE hlo)] with y hy
      dsimp [extE]; rw [dite_eq_left hy]; exact ContinuousMap.norm_coe_le_norm f ⟨y, hy⟩
    let toL2 : C(symE lo hi, ℝ) → L2E lo hi := fun f => (hext_mem f).toLp (extE f)
    have htoL2_norm : ∀ f₁ f₂ : C(symE lo hi, ℝ),
        ‖toL2 f₁ - toL2 f₂‖ ≤ √((volume (symE lo hi)).toReal) * ‖f₁ - f₂‖ := fun f₁ f₂ => by
      have hsq : ‖toL2 f₁ - toL2 f₂‖ ^ 2 ≤ (volume (symE lo hi)).toReal * ‖f₁ - f₂‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        have heq : (∫ y in symE lo hi, ⟪((toL2 f₁ - toL2 f₂ : L2E lo hi) : ℝ → ℝ) y,
            ((toL2 f₁ - toL2 f₂ : L2E lo hi) : ℝ → ℝ) y⟫) =
            ∫ y in symE lo hi, (extE f₁ y - extE f₂ y) ^ 2 := by
          refine integral_congr_ae ?_
          filter_upwards [Lp.coeFn_sub (toL2 f₁) (toL2 f₂), (hext_mem f₁).coeFn_toLp,
            (hext_mem f₂).coeFn_toLp] with y hsub h1 h2
          rw [hsub, Pi.sub_apply, h1, h2]; show (extE f₁ y - extE f₂ y) * (extE f₁ y - extE f₂ y) = _; ring
        rw [heq]
        have hbd : ∀ᵐ y ∂(volume.restrict (symE lo hi)), (extE f₁ y - extE f₂ y) ^ 2 ≤ ‖f₁ - f₂‖ ^ 2 := by
          filter_upwards [ae_restrict_mem (measurableSet_symE hlo)] with y hy
          dsimp [extE]; rw [dite_eq_left hy, dite_eq_left hy]
          have h1 : |f₁ ⟨y, hy⟩ - f₂ ⟨y, hy⟩| ≤ ‖f₁ - f₂‖ := ContinuousMap.norm_coe_le_norm (f₁ - f₂) ⟨y, hy⟩
          have h2 : (f₁ ⟨y, hy⟩ - f₂ ⟨y, hy⟩) ^ 2 = |f₁ ⟨y, hy⟩ - f₂ ⟨y, hy⟩| ^ 2 := (sq_abs _).symm
          rw [h2]; exact sq_le_sq₀ (abs_nonneg _) (norm_nonneg _) |>.2 h1
        have hint_lhs : Integrable (fun y => (extE f₁ y - extE f₂ y) ^ 2) (volume.restrict (symE lo hi)) :=
          ((hext_mem f₁).sub (hext_mem f₂)).integrable_sq
        calc (∫ y in symE lo hi, (extE f₁ y - extE f₂ y) ^ 2)
            ≤ ∫ _ in symE lo hi, ‖f₁ - f₂‖ ^ 2 := integral_mono_ae hint_lhs (integrable_const _) hbd
          _ = (volume (symE lo hi)).toReal * ‖f₁ - f₂‖ ^ 2 := by
              rw [setIntegral_const, smul_eq_mul, Measure.real]
      have hsq2 : ‖toL2 f₁ - toL2 f₂‖ ^ 2 ≤ (√((volume (symE lo hi)).toReal) * ‖f₁ - f₂‖) ^ 2 := by
        rw [mul_pow, sq_sqrt ENNReal.toReal_nonneg]; exact hsq
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 hsq2
    have hdense_d : ∀ v : L2E lo hi, ∀ ε > 0, ∃ k : ℕ, ‖toL2 (dC k) - v‖ < ε := by
      intro v ε hε
      obtain ⟨w, ⟨φ, hφ_t, hw_ae⟩, hw_d⟩ := Metric.mem_closure_iff.1 (dense_isTest1D_L2E hlo hlt v) (ε / 2) (half_pos hε)
      rw [dist_eq_norm, norm_sub_rev] at hw_d
      let φC : C(symE lo hi, ℝ) := ⟨fun y => φ y.1, hφ_t.1.continuous.comp continuous_subtypeVal⟩
      have hw_eq : w = toL2 φC := by
        ext1
        filter_upwards [hw_ae, (hext_mem φC).coeFn_toLp, ae_restrict_mem (measurableSet_symE hlo)] with y h1 h2 hy
        rw [h1, h2]; dsimp [extE, φC]; rw [ite_eq_left hy]
      have hden : 0 < √((volume (symE lo hi)).toReal) + 1 := by positivity
      obtain ⟨_, ⟨k, rfl⟩, hk⟩ := Metric.mem_closure_iff.1 (hdC φC) (ε / (2 * (√((volume (symE lo hi)).toReal) + 1))) (by positivity)
      rw [dist_eq_norm, norm_sub_rev] at hk
      refine ⟨k, ?_⟩
      calc ‖toL2 (dC k) - v‖ = ‖(toL2 (dC k) - toL2 φC) + (w - v)‖ := by rw [hw_eq]; abel_nf
        _ ≤ ‖toL2 (dC k) - toL2 φC‖ + ‖w - v‖ := norm_add_le _ _
        _ ≤ √((volume (symE lo hi)).toReal) * ‖dC k - φC‖ + ‖w - v‖ := add_le_add (htoL2_norm (dC k) φC) le_rfl
        _ < √((volume (symE lo hi)).toReal) * (ε / (2 * (√((volume (symE lo hi)).toReal) + 1))) + ε / 2 := by
            have h1 : √((volume (symE lo hi)).toReal) * ‖dC k - φC‖ ≤
                √((volume (symE lo hi)).toReal) * (ε / (2 * (√((volume (symE lo hi)).toReal) + 1))) :=
              mul_le_mul_of_nonneg_left hk.le (sqrt_nonneg _)
            linarith
        _ ≤ ε / 2 + ε / 2 := by
            have h1 : √((volume (symE lo hi)).toReal) / (√((volume (symE lo hi)).toReal) + 1) ≤ 1 :=
              (div_le_one hden).2 (by linarith)
            have h2 : √((volume (symE lo hi)).toReal) * (ε / (2 * (√((volume (symE lo hi)).toReal) + 1))) =
                (√((volume (symE lo hi)).toReal) / (√((volume (symE lo hi)).toReal) + 1)) * (ε / 2) := by
              field_simp [hden.ne']
            rw [h2]; nlinarith
        _ = ε := by ring
    have hpick : ∀ i : ι, ∃ k : ℕ, ‖toL2 (dC k) - b i‖ < 1 / 2 := fun i => hdense_d (b i) (1 / 2) (by norm_num)
    choose idx hidx using hpick
    refine Function.Injective.countable (f := idx) fun i j hij => ?_
    by_contra hne
    have hdist : ‖b i - b j‖ = √2 := by
      have hsq : ‖b i - b j‖ ^ 2 = 2 := by
        rw [norm_sub_sq_real, b.orthonormal.1 i, b.orthonormal.1 j, b.orthonormal.2 hne]; norm_num
      rw [← hsq, sqrt_sq (norm_nonneg _)]
    have hlt1 : ‖b i - b j‖ < 1 := by
      calc ‖b i - b j‖ = ‖(toL2 (dC (idx j)) - b j) - (toL2 (dC (idx i)) - b i)‖ := by rw [hij]; abel_nf
        _ ≤ ‖toL2 (dC (idx j)) - b j‖ + ‖toL2 (dC (idx i)) - b i‖ := norm_sub_le _ _
        _ < 1 / 2 + 1 / 2 := add_lt_add (hidx j) (hidx i)
        _ = 1 := by norm_num
    have h1_lt : (1 : ℝ) < √2 := by
      have : (1 : ℝ) ^ 2 < (√2) ^ 2 := by rw [one_pow, sq_sqrt (by norm_num)]; norm_num
      exact (sq_lt_sq₀ zero_le_one (sqrt_nonneg 2)).1 this
    linarith
  have : Countable ι := hcnt
  by_cases hne : Nonempty ι
  · obtain ⟨e, he_surj⟩ := exists_surjective_nat ι
    let F : ℕ → Finset ι := fun K => (Finset.range K).image e
    have hF_sum : ∀ τ, Tendsto (fun K => ∑ i ∈ F K, ⟪b i, g τ⟫ • b i) atTop (𝓝 (g τ)) := by
      intro τ
      have hhas : HasSum (fun i => ⟪b i, g τ⟫ • b i) (g τ) := by
        simpa [HilbertBasis.repr_apply_apply] using b.hasSum_repr (g τ)
      rw [HasSum] at hhas
      refine hhas.comp ?_
      change Tendsto F atTop atTop
      rw [Filter.tendsto_atTop_atTop]
      intro s
      have hex_i : ∀ i : ι, ∃ n : ℕ, e n = i := fun i => he_surj i
      choose idx hidx using hex_i
      refine ⟨(s.image idx).sup id + 1, fun K hK i hi => ?_⟩
      refine Finset.mem_image.2 ⟨idx i, Finset.mem_range.2 ?_, hidx i⟩
      have hle : idx i ≤ (s.image idx).sup id :=
        Finset.le_sup (f := id) (Finset.mem_image_of_mem idx hi)
      omega
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun K τ => ∑ i ∈ F K, ⟪b i, g τ⟫ • b i) (fun K => ?_) (Eventually.of_forall hF_sum)
    have hsum_m : AEStronglyMeasurable (∑ i ∈ F K, fun τ => ⟪b i, g τ⟫ • b i) μ₀ :=
      Finset.aestronglyMeasurable_sum (F K) fun i _ =>
        ((by simpa [real_inner_comm] using hinner_m (b i) : AEStronglyMeasurable (fun τ => ⟪b i, g τ⟫) μ₀)).smul_const (b i)
    have hfun : (fun τ => ∑ i ∈ F K, ⟪b i, g τ⟫ • b i) = (∑ i ∈ F K, fun τ => ⟪b i, g τ⟫ • b i) := by
      funext τ; rw [Finset.sum_apply]
    rwa [hfun]
  · have hzero : g = fun _ => 0 := by
      funext τ
      have hhas := b.hasSum_repr (g τ)
      have h0 : HasSum (fun i : ι => (b.repr (g τ) i) • b i) 0 := by
        convert hasSum_zero using 1; funext i; exact (hne ⟨i⟩).elim
      exact hhas.unique h0
    rw [hzero]; exact aestronglyMeasurable_const

/-- Riemann-sum measurability: if `g : ℝ → ℝ → ℝ` is `ContinuousOn (g τ) (Icc a b)` for a.e. `τ`
and `τ ↦ g τ x` is `AEStronglyMeasurable` for every `x ∈ Icc a b`, then `τ ↦ ∫ x in a..b, g τ x`
is `AEStronglyMeasurable`. -/
theorem aestronglyMeasurable_intervalIntegral_of_cont {a b : ℝ} (hab : a ≤ b)
    {μ₀ : Measure ℝ} {g : ℝ → ℝ → ℝ}
    (hcont : ∀ᵐ τ ∂μ₀, ContinuousOn (g τ) (Icc a b))
    (hmeas : ∀ x ∈ Icc a b, AEStronglyMeasurable (fun τ => g τ x) μ₀) :
    AEStronglyMeasurable (fun τ => ∫ x in a..b, g τ x) μ₀ := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp [intervalIntegral.integral_same]; exact aestronglyMeasurable_const
  let R : ℕ → ℝ → ℝ := fun K τ =>
    ((b - a) / (K + 1 : ℝ)) * ∑ k ∈ Finset.range (K + 1), g τ (a + (k : ℝ) / (K + 1 : ℝ) * (b - a))
  have hR_meas : ∀ K, AEStronglyMeasurable (R K) μ₀ := fun K => by
    have hsum : AEStronglyMeasurable (∑ k ∈ Finset.range (K + 1),
        fun τ => g τ (a + (k : ℝ) / (K + 1 : ℝ) * (b - a))) μ₀ :=
      Finset.aestronglyMeasurable_sum (Finset.range (K + 1)) fun k hk => by
        refine hmeas _ ⟨?_, ?_⟩
        · have : 0 ≤ (k : ℝ) / (K + 1 : ℝ) * (b - a) := by positivity
          linarith
        · have hk_le : (k : ℝ) ≤ (K + 1 : ℝ) := by exact_mod_cast (Finset.mem_range.1 hk).le
          have hdiv : (k : ℝ) / (K + 1 : ℝ) ≤ 1 := (div_le_one (by positivity)).2 hk_le
          nlinarith
    have heq : R K = fun τ => ((b - a) / (K + 1 : ℝ)) * (∑ k ∈ Finset.range (K + 1),
        fun τ => g τ (a + (k : ℝ) / (K + 1 : ℝ) * (b - a))) τ := by
      funext τ; dsimp only [R]; rw [Finset.sum_apply]
    rw [heq]; exact hsum.const_mul _
  have hR_lim : ∀ᵐ τ ∂μ₀, Tendsto (fun K => R K τ) atTop (𝓝 (∫ x in a..b, g τ x)) := by
    filter_upwards [hcont] with τ hτ
    have huc : UniformContinuousOn (g τ) (Icc a b) := isCompact_Icc.uniformContinuousOn_of_continuous hτ
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hba : 0 < b - a := sub_pos.2 hlt
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.1 huc (ε / (2 * (b - a))) (by positivity)
    obtain ⟨K₀, hK₀⟩ := exists_nat_gt ((b - a) / δ)
    refine ⟨K₀, fun K hK => ?_⟩
    rw [Real.dist_eq]
    have hK1 : (0 : ℝ) < (K + 1 : ℝ) := by positivity
    have hstep_lt : (b - a) / (K + 1 : ℝ) < δ := by
      have h1 : (b - a) / δ < (K + 1 : ℝ) := lt_of_lt_of_le hK₀ (by exact_mod_cast Nat.le_succ_of_le hK)
      exact (div_lt_iff₀ hK1).2 ((div_lt_iff₀ hδ_pos).1 h1 |> fun h => by linarith)
    let xpt : ℕ → ℝ := fun k => a + (k : ℝ) / (K + 1 : ℝ) * (b - a)
    have hxpt_mem : ∀ k ≤ K + 1, xpt k ∈ Icc a b := fun k hk => by
      have hk_r : (k : ℝ) ≤ (K + 1 : ℝ) := by exact_mod_cast hk
      have hdiv : (k : ℝ) / (K + 1 : ℝ) ≤ 1 := (div_le_one hK1).2 hk_r
      exact ⟨by dsimp [xpt]; nlinarith [div_nonneg (Nat.cast_nonneg k) hK1.le],
             by dsimp [xpt]; nlinarith⟩
    have hxpt_step : ∀ k, xpt (k + 1) - xpt k = (b - a) / (K + 1 : ℝ) := fun k => by
      dsimp [xpt]; push_cast; ring
    have hint_g : ∀ k < K + 1, IntervalIntegrable (g τ) volume (xpt k) (xpt (k + 1)) := fun k hk =>
      (hτ.mono (uIcc_subset_Icc (hxpt_mem k hk.le) (hxpt_mem (k + 1) hk))).intervalIntegrable
    have hsplit : (∫ x in a..b, g τ x) = ∑ k ∈ Finset.range (K + 1), ∫ x in xpt k..xpt (k + 1), g τ x := by
      have hsum := intervalIntegral.sum_integral_adjacent_intervals (a := xpt) (μ := volume)
        (n := K + 1) (f := g τ) hint_g
      have hx0 : xpt 0 = a := by dsimp [xpt]; simp
      have hxN : xpt (K + 1) = b := by
        dsimp [xpt]; push_cast; field_simp [hK1.ne']; ring
      rw [hx0, hxN] at hsum; exact hsum.symm
    have hR_eq : R K τ = ∑ k ∈ Finset.range (K + 1), ∫ _ in xpt k..xpt (k + 1), g τ (xpt k) := by
      dsimp only [R]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [intervalIntegral.integral_const, smul_eq_mul, hxpt_step k]
    rw [hR_eq, hsplit, ← Finset.sum_sub_distrib]
    have hterm : ∀ k ∈ Finset.range (K + 1),
        |(∫ _ in xpt k..xpt (k + 1), g τ (xpt k)) - (∫ x in xpt k..xpt (k + 1), g τ x)| ≤
          ((b - a) / (K + 1 : ℝ)) * (ε / (2 * (b - a))) := fun k hk => by
      have hkl : k < K + 1 := Finset.mem_range.1 hk
      have hle : xpt k ≤ xpt (k + 1) := by linarith [hxpt_step k, div_pos hba hK1]
      rw [← intervalIntegral.integral_sub intervalIntegrable_const (hint_g k hkl)]
      have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := xpt k) (b := xpt (k + 1))
        (C := ε / (2 * (b - a))) (f := fun x => g τ (xpt k) - g τ x) (fun x hx => by
          rw [uIoc_of_le hle] at hx
          have hx_mem : x ∈ Icc a b := ⟨(hxpt_mem k hkl.le).1.trans hx.1.le, hx.2.trans (hxpt_mem (k + 1) hkl).2⟩
          have hdist : dist (xpt k) x < δ := by
            rw [Real.dist_eq, abs_of_nonpos (by linarith [hx.1])]
            linarith [hx.2, hxpt_step k]
          exact (hδ (xpt k) (hxpt_mem k hkl.le) x hx_mem hdist).le)
      rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hle), hxpt_step k] at hbd
      linarith
    have hsum_bd : |∑ k ∈ Finset.range (K + 1),
        ((∫ _ in xpt k..xpt (k + 1), g τ (xpt k)) - (∫ x in xpt k..xpt (k + 1), g τ x))| ≤ ε / 2 := by
      calc _ ≤ ∑ k ∈ Finset.range (K + 1),
              |(∫ _ in xpt k..xpt (k + 1), g τ (xpt k)) - (∫ x in xpt k..xpt (k + 1), g τ x)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ ∈ Finset.range (K + 1), ((b - a) / (K + 1 : ℝ)) * (ε / (2 * (b - a))) :=
            Finset.sum_le_sum hterm
        _ = (K + 1 : ℝ) * (((b - a) / (K + 1 : ℝ)) * (ε / (2 * (b - a)))) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
        _ = ε / 2 := by field_simp [hK1.ne', hba.ne']
    linarith
  exact aestronglyMeasurable_of_tendsto_ae atTop hR_meas hR_lim

private lemma integral_hasDerivWithinAt_Icc_ela {f : ℝ → ℝ} {a b a₀ t : ℝ}
    (hf : ContinuousOn f (Icc a b)) (ha₀ : a₀ ∈ Icc a b) (ht : t ∈ Icc a b) :
    HasDerivWithinAt (fun u => ∫ x in a₀..u, f x) (f t) (Icc a b) t := by
  rw [hasDerivWithinAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hcont⟩ := Metric.continuousOn_iff.mp hf t ht (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, fun u hu hdist => ?_⟩
  have huIcc : u ∈ Icc a b := hu.1
  have hne : u ≠ t := by simpa [mem_singleton_iff] using hu.2
  have h1 : IntervalIntegrable f volume a₀ t := (hf.mono (uIcc_subset_Icc ha₀ ht)).intervalIntegrable
  have h2 : IntervalIntegrable f volume t u := (hf.mono (uIcc_subset_Icc ht huIcc)).intervalIntegrable
  have hdiff : (∫ x in a₀..u, f x) - (∫ x in a₀..t, f x) = ∫ x in t..u, f x := by
    have := intervalIntegral.integral_add_adjacent_intervals h1 h2; linarith
  have hconst : (∫ _ in t..u, f t) = (u - t) * f t := by rw [intervalIntegral.integral_const, smul_eq_mul]
  have hslope : slope (fun v => ∫ x in a₀..v, f x) t u - f t = (u - t)⁻¹ * ∫ x in t..u, (f x - f t) := by
    rw [slope_def_field, hdiff, intervalIntegral.integral_sub h2 intervalIntegrable_const, hconst]
    have hsub : u - t ≠ 0 := sub_ne_zero.mpr hne
    field_simp
  rw [Real.dist_eq, hslope, abs_mul, abs_inv]
  have hbound : |∫ x in t..u, (f x - f t)| ≤ (ε / 2) * |u - t| := by
    have hnorm : ∀ x ∈ uIcc t u, ‖f x - f t‖ ≤ ε / 2 := by
      intro x hx
      have hxIcc : x ∈ Icc a b := uIcc_subset_Icc ht huIcc hx
      have hxdist : dist x t < δ := by
        rw [Real.dist_eq] at hdist ⊢
        rcases le_or_gt t u with htu | hut
        · rw [uIcc_of_le htu] at hx
          rw [abs_of_nonneg (sub_nonneg.mpr hx.1)]
          rw [abs_of_nonneg (sub_nonneg.mpr htu)] at hdist
          linarith [hx.2]
        · rw [uIcc_of_ge hut.le] at hx
          rw [abs_of_nonpos (sub_nonpos.mpr hx.2)]
          rw [abs_of_nonpos (sub_nonpos.mpr hut.le)] at hdist
          linarith [hx.1]
      exact (le_of_lt (by simpa [Real.dist_eq, Real.norm_eq_abs] using hcont x hxIcc hxdist))
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := t) (b := u) (f := fun x => f x - f t)
      (C := ε / 2) fun x hx => hnorm x (uIoc_subset_uIcc hx)
    simpa [Real.norm_eq_abs, abs_sub_comm] using hle
  have hpos_ut : 0 < |u - t| := abs_pos.mpr (sub_ne_zero.mpr hne)
  calc |u - t|⁻¹ * |∫ x in t..u, (f x - f t)|
      ≤ |u - t|⁻¹ * ((ε / 2) * |u - t|) := mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr hpos_ut.le)
    _ = ε / 2 := by field_simp [hpos_ut.ne']
    _ < ε := half_lt_self hε

/-- Pointwise-to-`H1D` `AEStronglyMeasurable` lifting: if `u : ℝ → H1D lo hi j` (`1 ≤ j`) has
`τ ↦ H1D.derivRep lo hi j (u τ) 0 y` `AEStronglyMeasurable` for every `y ∈ symE lo hi`, then `u`
is `AEStronglyMeasurable` as an `H1D lo hi j`-valued function! -/
theorem aestronglyMeasurable_H1D_of_pointwise {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi)
    {j : ℕ} (hj : 1 ≤ j) {μ₀ : Measure ℝ} {u : ℝ → H1D lo hi j}
    (hpt : ∀ y ∈ symE lo hi, AEStronglyMeasurable (fun τ => H1D.derivRep lo hi j (u τ) 0 y) μ₀) :
    AEStronglyMeasurable u μ₀ := by
  have : IsFiniteMeasure (volume.restrict (symE lo hi)) := isFiniteMeasure_symE hlo
  have h1 : AEStronglyMeasurable (fun τ => (u τ).1) μ₀ := by
    refine aestronglyMeasurable_L2E_of_test1D hlo hlt fun φ hφ => ?_
    have heq : (fun τ => ∫ y in symE lo hi, ((u τ).1 : ℝ → ℝ) y * φ y) =
        fun τ => (-1 : ℝ) ^ j * ∫ y in symE lo hi, H1D.derivRep lo hi j (u τ) 0 y * iteratedDeriv j φ y := by
      funext τ
      have hibp := H1D.ibp hlo hlt j (u τ) j le_rfl hφ
      rw [H1D.derivRep_top lo hi j (u τ)] at hibp
      have hsq : (-1 : ℝ) ^ j * (-1 : ℝ) ^ j = 1 := by rw [← pow_add, ← two_mul, pow_mul]; norm_num
      calc (∫ y in symE lo hi, ((u τ).1 : ℝ → ℝ) y * φ y)
          = (-1 : ℝ) ^ j * ((-1 : ℝ) ^ j * ∫ y in symE lo hi, ((u τ).1 : ℝ → ℝ) y * φ y) := by
              rw [← mul_assoc, hsq, one_mul]
        _ = (-1 : ℝ) ^ j * ∫ y in symE lo hi, H1D.derivRep lo hi j (u τ) 0 y * iteratedDeriv j φ y := by
              rw [← hibp]
    rw [heq]
    have hsplit : ∀ τ, (∫ y in symE lo hi, H1D.derivRep lo hi j (u τ) 0 y * iteratedDeriv j φ y) =
        (∫ y in (-hi)..(-lo), H1D.derivRep lo hi j (u τ) 0 y * iteratedDeriv j φ y) +
        (∫ y in lo..hi, H1D.derivRep lo hi j (u τ) 0 y * iteratedDeriv j φ y) := fun τ => by
      have hc : ContinuousOn (fun y => H1D.derivRep lo hi j (u τ) 0 y * iteratedDeriv j φ y) (symE lo hi) :=
        (H1D.derivRep_continuousOn hlo hlt j (u τ) 0 hj).mul
          (contDiff_infty_iteratedDeriv_1d hφ.1 j).continuous.continuousOn
      have hint := hc.integrableOn_compact (μ := volume) (isCompact_symE hlo)
      rw [symE_eq_union hlo, setIntegral_union (by
        rw [Set.disjoint_left]; intro y hy1 hy2; linarith [hy1.2, hy2.1]) measurableSet_Icc
        (hint.mono_set (by rw [symE_eq_union hlo]; exact subset_union_left))
        (hint.mono_set (by rw [symE_eq_union hlo]; exact subset_union_right))]
      rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le (by linarith : -hi ≤ -lo),
          ← Measure.restrict_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le hlt.le]
    simp_rw [hsplit]
    have hsub_neg : Icc (-hi) (-lo) ⊆ symE lo hi := by rw [symE_eq_union hlo]; exact subset_union_left
    have hsub_pos : Icc lo hi ⊆ symE lo hi := by rw [symE_eq_union hlo]; exact subset_union_right
    have hm_neg : AEStronglyMeasurable
        (fun τ => ∫ y in (-hi)..(-lo), H1D.derivRep lo hi j (u τ) 0 y * iteratedDeriv j φ y) μ₀ :=
      aestronglyMeasurable_intervalIntegral_of_cont (by linarith)
        (Eventually.of_forall fun τ =>
          ((H1D.derivRep_continuousOn hlo hlt j (u τ) 0 hj).mono hsub_neg).mul
            (contDiff_infty_iteratedDeriv_1d hφ.1 j).continuous.continuousOn)
        (fun y hy => (hpt y (hsub_neg hy)).mul_const _)
    have hm_pos : AEStronglyMeasurable
        (fun τ => ∫ y in lo..hi, H1D.derivRep lo hi j (u τ) 0 y * iteratedDeriv j φ y) μ₀ :=
      aestronglyMeasurable_intervalIntegral_of_cont hlt.le
        (Eventually.of_forall fun τ =>
          ((H1D.derivRep_continuousOn hlo hlt j (u τ) 0 hj).mono hsub_pos).mul
            (contDiff_infty_iteratedDeriv_1d hφ.1 j).continuous.continuousOn)
        (fun y hy => (hpt y (hsub_pos hy)).mul_const _)
    exact (hm_neg.add hm_pos).const_mul _
  -- Component 2: `τ ↦ (u τ).2 : Fin j → ℝ × ℝ`, proved by induction on `r < j` via difference quotients!
  have hderiv_meas : ∀ r : ℕ, r < j → ∀ y ∈ symE lo hi,
      AEStronglyMeasurable (fun τ => H1D.derivRep lo hi j (u τ) r y) μ₀ := by
    intro r
    induction r with
    | zero => intro _ y hy; exact hpt y hy
    | succ r ih =>
      intro hr y hy
      have hr_lt : r < j := Nat.lt_of_succ_lt hr
      -- `derivRep r` is `C¹` on each half of `symE lo hi` with derivative `derivRep (r + 1)`!
      have hderiv_pos : ∀ τ, ∀ t ∈ Icc lo hi,
          HasDerivWithinAt (H1D.derivRep lo hi j (u τ) r) (H1D.derivRep lo hi j (u τ) (r + 1) t) (Icc lo hi) t := by
        intro τ t ht
        have hstep := H1D.derivRep_step lo hi j (u τ) hr_lt
        have hcont1 : ContinuousOn (H1D.derivRep lo hi j (u τ) (r + 1)) (Icc lo hi) :=
          (H1D.derivRep_continuousOn hlo hlt j (u τ) (r + 1) hr).mono
            (by rw [symE_eq_union hlo]; exact subset_union_right)
        have hftc := integral_hasDerivWithinAt_Icc_ela hcont1 (left_mem_Icc.2 hlt.le) ht
        have hcongr : EqOn (H1D.derivRep lo hi j (u τ) r)
            (fun z => ((u τ).2 ⟨r, hr_lt⟩).2 + ∫ s in lo..z, H1D.derivRep lo hi j (u τ) (r + 1) s) (Icc lo hi) := by
          intro z hz
          rw [hstep]; unfold H1D.antiderivStep
          rw [ite_eq_left (lt_of_lt_of_le hlo hz.1).le]
        exact (hftc.const_add _).congr hcongr (hcongr ht)
      have hderiv_neg : ∀ τ, ∀ t ∈ Icc (-hi) (-lo),
          HasDerivWithinAt (H1D.derivRep lo hi j (u τ) r) (H1D.derivRep lo hi j (u τ) (r + 1) t) (Icc (-hi) (-lo)) t := by
        intro τ t ht
        have hstep := H1D.derivRep_step lo hi j (u τ) hr_lt
        have hcont1 : ContinuousOn (H1D.derivRep lo hi j (u τ) (r + 1)) (Icc (-hi) (-lo)) :=
          (H1D.derivRep_continuousOn hlo hlt j (u τ) (r + 1) hr).mono
            (by rw [symE_eq_union hlo]; exact subset_union_left)
        have hftc := integral_hasDerivWithinAt_Icc_ela hcont1 (right_mem_Icc.2 (by linarith : -hi ≤ -lo)) ht
        have hcongr : EqOn (H1D.derivRep lo hi j (u τ) r)
            (fun z => ((u τ).2 ⟨r, hr_lt⟩).1 + ∫ s in (-lo)..z, H1D.derivRep lo hi j (u τ) (r + 1) s) (Icc (-hi) (-lo)) := by
          intro z hz
          rw [hstep]; unfold H1D.antiderivStep
          rw [ite_eq_right (not_le.2 (lt_of_le_of_lt hz.2 (neg_lt_zero.2 hlo)))]
        exact (hftc.const_add _).congr hcongr (hcongr ht)
      -- Pick an interior point `y_target` in the same connected component of `symE lo hi` (`y_target ≠ y`)
      -- so `y_k = y + (y_target - y) / (k + 2)` stays inside the component and converges to `y`!
      have hdiff_lim : ∀ {a b : ℝ} (hab : a < b) (hy_ab : y ∈ Icc a b) (hsub : Icc a b ⊆ symE lo hi),
          (∀ τ, HasDerivWithinAt (H1D.derivRep lo hi j (u τ) r)
            (H1D.derivRep lo hi j (u τ) (r + 1) y) (Icc a b) y) →
          AEStronglyMeasurable (fun τ => H1D.derivRep lo hi j (u τ) (r + 1) y) μ₀ := by
        intro a b hab hy_ab hsub hd
        let z0 : ℝ := if y < (a + b) / 2 then b else a
        have hz0_mem : z0 ∈ Icc a b := by dsimp [z0]; split_ifs <;> [exact right_mem_Icc.2 hab.le; exact left_mem_Icc.2 hab.le]
        have hz0_ne : z0 - y ≠ 0 := by dsimp [z0]; split_ifs with h <;> linarith [hy_ab.1, hy_ab.2]
        let seq : ℕ → ℝ := fun k => y + (z0 - y) / (k + 2 : ℝ)
        have hseq_mem : ∀ k, seq k ∈ Icc a b := fun k => by
          have hk : (0 : ℝ) < (k + 2 : ℝ) := by positivity
          have hk1 : (1 : ℝ) / (k + 2 : ℝ) ≤ 1 := (div_le_one hk).2 (by linarith)
          dsimp [seq]
          have heq : y + (z0 - y) / (k + 2 : ℝ) = (1 - 1 / (k + 2 : ℝ)) * y + (1 / (k + 2 : ℝ)) * z0 := by ring
          rw [heq]
          exact ⟨by nlinarith [hy_ab.1, hz0_mem.1, div_nonneg zero_le_one hk.le],
                 by nlinarith [hy_ab.2, hz0_mem.2, div_nonneg zero_le_one hk.le]⟩
        have hseq_ne : ∀ k, seq k ≠ y := fun k h => by
          dsimp [seq] at h
          have : (z0 - y) / (k + 2 : ℝ) = 0 := by linarith
          exact hz0_ne ((div_eq_zero_iff.1 this).resolve_right (by positivity))
        have hseq_lim : Tendsto seq atTop (𝓝 y) := by
          have h0 : Tendsto (fun k : ℕ => (z0 - y) / ((k + 2 : ℕ) : ℝ)) atTop (𝓝 0) :=
            (tendsto_const_div_atTop_nhds_zero_nat (z0 - y)).comp (tendsto_add_atTop_nat 2)
          have h0' : Tendsto (fun k : ℕ => y + (z0 - y) / ((k + 2 : ℕ) : ℝ)) atTop (𝓝 (y + 0)) := h0.const_add y
          rw [add_zero] at h0'
          exact h0'.congr fun k => by dsimp [seq]; push_cast; rfl
        refine aestronglyMeasurable_of_tendsto_ae atTop
          (f := fun k τ => (H1D.derivRep lo hi j (u τ) r (seq k) - H1D.derivRep lo hi j (u τ) r y) / (seq k - y))
          (fun k => by
            have h1 : AEStronglyMeasurable (fun τ => (H1D.derivRep lo hi j (u τ) r (seq k) - H1D.derivRep lo hi j (u τ) r y) * (seq k - y)⁻¹) μ₀ :=
              ((ih hr_lt (seq k) (hsub (hseq_mem k))).sub (ih hr_lt y hy)).mul_const (seq k - y)⁻¹
            simpa only [div_eq_mul_inv] using h1)
          (Eventually.of_forall fun τ => ?_)
        have hslope := (hasDerivWithinAt_iff_tendsto_slope.1 (hd τ)).comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseq_lim
            (Eventually.of_forall fun k => ⟨hseq_mem k, hseq_ne k⟩))
        exact hslope.congr fun k => by simp [slope_def_field]
      rw [symE_eq_union hlo] at hy
      rcases hy with hy_neg | hy_pos
      · exact hdiff_lim (by linarith) hy_neg (by rw [symE_eq_union hlo]; exact subset_union_left) (fun τ => hderiv_neg τ y hy_neg)
      · exact hdiff_lim hlt hy_pos (by rw [symE_eq_union hlo]; exact subset_union_right) (fun τ => hderiv_pos τ y hy_pos)
  have h2 : AEStronglyMeasurable (fun τ => (u τ).2) μ₀ := by
    classical
    have hneg_mem : -lo ∈ symE lo hi := by rw [symE_eq_union hlo]; exact Or.inl (right_mem_Icc.2 (by linarith))
    have hpos_mem : lo ∈ symE lo hi := by rw [symE_eq_union hlo]; exact Or.inr (left_mem_Icc.2 hlt.le)
    have hcoord : ∀ r : Fin j, AEStronglyMeasurable (fun τ => (u τ).2 r) μ₀ := fun r => by
      have hEq1 : (fun τ => ((u τ).2 r).1) = fun τ => H1D.derivRep lo hi j (u τ) r.1 (-lo) := by
        funext τ
        rw [H1D.derivRep_step lo hi j (u τ) r.2]; unfold H1D.antiderivStep
        rw [ite_eq_right (not_le.2 (neg_lt_zero.2 hlo)), intervalIntegral.integral_same, add_zero]
      have hEq2 : (fun τ => ((u τ).2 r).2) = fun τ => H1D.derivRep lo hi j (u τ) r.1 lo := by
        funext τ
        rw [H1D.derivRep_step lo hi j (u τ) r.2]; unfold H1D.antiderivStep
        rw [ite_eq_left hlo.le, intervalIntegral.integral_same, add_zero]
      exact (hEq1 ▸ hderiv_meas r.1 r.2 (-lo) hneg_mem).prodMk (hEq2 ▸ hderiv_meas r.1 r.2 lo hpos_mem)
    have hsum : AEStronglyMeasurable (∑ r : Fin j, fun τ => Pi.single r ((u τ).2 r)) μ₀ :=
      Finset.aestronglyMeasurable_sum Finset.univ fun r _ =>
        (ContinuousLinearMap.single ℝ (fun _ : Fin j => ℝ × ℝ) r).continuous.comp_aestronglyMeasurable (hcoord r)
    convert hsum using 1
    funext τ r
    rw [Finset.sum_apply, Finset.sum_apply]
    rw [Finset.sum_eq_single r]
    · simp
    · intro r' _ hr'; simp [Pi.single_eq_of_ne (Ne.symm hr')]
    · intro h; exact absurd (Finset.mem_univ r) h
  exact h1.prodMk h2

/-! ### Part 3: Canonical horizontal Fourier mode extraction into `H1D` + simultaneous Parseval bound -/

/-- Raw mode-0 horizontal average `(2πN)⁻¹ ∫_0^{2πN} f(x, y) dx`. -/
def fMode0Raw (N : ℕ) (f : ℝ × ℝ → ℝ) (y : ℝ) : ℝ :=
  (2 * π * (N : ℝ))⁻¹ * ∫ x in (0 : ℝ)..(2 * π * N), f (x, y)

/-- Raw cosine mode `(πN)⁻¹ ∫_0^{2πN} f(x, y) cos(nx/N) dx`. -/
def fModeCosRaw (N n : ℕ) (f : ℝ × ℝ → ℝ) (y : ℝ) : ℝ :=
  (π * (N : ℝ))⁻¹ * ∫ x in (0 : ℝ)..(2 * π * N), f (x, y) * cos ((n : ℝ) * x / N)

/-- Raw sine mode `(πN)⁻¹ ∫_0^{2πN} f(x, y) sin(nx/N) dx`. -/
def fModeSinRaw (N n : ℕ) (f : ℝ × ℝ → ℝ) (y : ℝ) : ℝ :=
  (π * (N : ℝ))⁻¹ * ∫ x in (0 : ℝ)..(2 * π * N), f (x, y) * sin ((n : ℝ) * x / N)

/-- Canonical lift of a function `g : ℝ → ℝ` on `symE lo hi` into `H1D lo hi j` (`1 ≤ j` ensures
uniqueness via `H1D.ext_of_derivL2_zero`), returning `0` if not in `H1D`. -/
def extractH1D (lo hi : ℝ) (j : ℕ) (g : ℝ → ℝ) : H1D lo hi j := by
  classical
  exact if h : ∃ u : H1D lo hi j, ∀ y ∈ symE lo hi, H1D.derivRep lo hi j u 0 y = g y then h.choose else 0

lemma extractH1D_eq_unique {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi) {j : ℕ}
    {g : ℝ → ℝ} {u : H1D lo hi j} (hu : ∀ y ∈ symE lo hi, H1D.derivRep lo hi j u 0 y = g y) :
    extractH1D lo hi j g = u := by
  classical
  have hex : ∃ v : H1D lo hi j, ∀ y ∈ symE lo hi, H1D.derivRep lo hi j v 0 y = g y := ⟨u, hu⟩
  unfold extractH1D
  rw [dite_eq_left hex]
  refine H1D.ext_of_derivL2_zero hlo hlt j ?_
  ext1
  filter_upwards [H1D.derivL2CLM_coeFn hlo hlt j 0 (Nat.zero_le j) hex.choose,
    H1D.derivL2CLM_coeFn hlo hlt j 0 (Nat.zero_le j) u,
    ae_restrict_mem (measurableSet_symE hlo)] with y h1 h2 hy
  rw [h1, h2, hex.choose_spec y hy, hu y hy]

lemma extractH1D_add_smul {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi) {j : ℕ} (hj : 1 ≤ j)
    {g₁ g₂ : ℝ → ℝ} (h1 : ∃ u : H1D lo hi j, ∀ y ∈ symE lo hi, H1D.derivRep lo hi j u 0 y = g₁ y)
    (h2 : ∃ u : H1D lo hi j, ∀ y ∈ symE lo hi, H1D.derivRep lo hi j u 0 y = g₂ y) (t : ℝ) :
    extractH1D lo hi j (fun y => g₁ y + t * g₂ y) =
      extractH1D lo hi j g₁ + t • extractH1D lo hi j g₂ := by
  obtain ⟨u₁, hu₁⟩ := h1
  obtain ⟨u₂, hu₂⟩ := h2
  rw [extractH1D_eq_unique hlo hlt hu₁, extractH1D_eq_unique hlo hlt hu₂]
  refine extractH1D_eq_unique hlo hlt fun y hy => ?_
  rw [H1D.derivRep_add_pt hlo hlt j u₁ (t • u₂) hj hy,
      H1D.derivRep_smul_pt hlo j t u₂ hj hy, hu₁ y hy, hu₂ y hy]

lemma extractH1D_inclCLM {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi) {i j : ℕ}
    (hi1 : 1 ≤ i) (hij : i ≤ j) {g : ℝ → ℝ}
    (hg : ∃ u : H1D lo hi j, ∀ y ∈ symE lo hi, H1D.derivRep lo hi j u 0 y = g y) :
    H1D.inclCLM hlo hlt hij (extractH1D lo hi j g) = extractH1D lo hi i g := by
  obtain ⟨u, hu⟩ := hg
  rw [extractH1D_eq_unique hlo hlt hu]
  symm
  refine extractH1D_eq_unique hlo hlt fun y hy => ?_
  rw [(H1D.inclCLM_derivRep hlo hlt hij u 0 (Nat.zero_le i)).2 hi1 y hy, hu y hy]

/-- Continuity on `P.E` of the raw Fourier modes of a continuous function on `ℝ × P.E`. -/
lemma continuousOn_fModeRaw {N : ℕ} (hN : 1 ≤ N) {P : Profile} (hP : P.IsStrip)
    {f : ℝ × ℝ → ℝ} (hf_cont : ContinuousOn f (univ ×ˢ P.E)) :
    ContinuousOn (fMode0Raw N f) P.E ∧
    (∀ n : ℕ, ContinuousOn (fModeCosRaw N n f) P.E) ∧
    (∀ n : ℕ, ContinuousOn (fModeSinRaw N n f) P.E) := by
  have h2piN : (0 : ℝ) ≤ 2 * π * N := by positivity
  have hgen : ∀ (w : ℝ → ℝ), Continuous w →
      ContinuousOn (fun y => ∫ x in (0 : ℝ)..(2 * π * N), f (x, y) * w x) P.E := by
    intro w hw y₀ hy₀
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    have hcomp : IsCompact (Icc (0 : ℝ) (2 * π * N) ×ˢ P.E) :=
      isCompact_Icc.prod (isCompact_symE hP.lo_pos)
    have hfw : ContinuousOn (fun q : ℝ × ℝ => f q * w q.1) (Icc (0 : ℝ) (2 * π * N) ×ˢ P.E) :=
      (hf_cont.mono (Set.prod_mono (subset_univ _) subset_rfl)).mul (hw.comp continuous_fst).continuousOn
    have huc := hcomp.uniformContinuousOn_of_continuous hfw
    have hden : 0 < 2 * π * (N : ℝ) + 1 := by positivity
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.1 huc (ε / (2 * π * (N : ℝ) + 1)) (by positivity)
    refine ⟨δ, hδ_pos, fun y hy hdy => ?_⟩
    rw [Real.dist_eq]
    have hint1 : IntervalIntegrable (fun x => f (x, y) * w x) volume 0 (2 * π * N) :=
      ((hfw.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun x hx => ⟨hx, hy⟩)).intervalIntegrable_of_Icc h2piN)
    have hint2 : IntervalIntegrable (fun x => f (x, y₀) * w x) volume 0 (2 * π * N) :=
      ((hfw.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun x hx => ⟨hx, hy₀⟩)).intervalIntegrable_of_Icc h2piN)
    rw [← intervalIntegral.integral_sub hint1 hint2]
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 2 * π * N)
      (C := ε / (2 * π * (N : ℝ) + 1)) (f := fun x => f (x, y) * w x - f (x, y₀) * w x) (fun x hx => by
        rw [uIoc_of_le h2piN] at hx
        have hdp : dist (x, y) (x, y₀) < δ := by
          simpa [Prod.dist_eq, max_eq_right dist_nonneg] using hdy
        exact (hδ (x, y) ⟨⟨hx.1.le, hx.2⟩, hy⟩ (x, y₀) ⟨⟨hx.1.le, hx.2⟩, hy₀⟩ hdp).le)
    rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg h2piN] at hbd
    have hlt2 : ε / (2 * π * (N : ℝ) + 1) * (2 * π * (N : ℝ)) < ε := by
      have : 2 * π * (N : ℝ) < 2 * π * (N : ℝ) + 1 := by linarith
      calc ε / (2 * π * (N : ℝ) + 1) * (2 * π * (N : ℝ))
          < ε / (2 * π * (N : ℝ) + 1) * (2 * π * (N : ℝ) + 1) :=
            mul_lt_mul_of_pos_left this (by positivity)
        _ = ε := div_mul_cancel₀ ε hden.ne'
    exact lt_of_le_of_lt hbd hlt2
  refine ⟨?_, fun n => ?_, fun n => ?_⟩
  · have hEq : fMode0Raw N f = fun y => (2 * π * (N : ℝ))⁻¹ * ∫ x in (0 : ℝ)..(2 * π * N), f (x, y) * 1 := by
      funext y; simp [fMode0Raw]
    rw [hEq]
    exact (hgen (fun _ => 1) continuous_const).const_mul _
  · exact (hgen (fun x => cos ((n : ℝ) * x / N)) (by fun_prop)).const_mul _
  · exact (hgen (fun x => sin ((n : ℝ) * x / N)) (by fun_prop)).const_mul _

set_option maxHeartbeats 600000 in
/-- **Main mode extraction + simultaneous `N`-independent Parseval bound:**
Given `1 ≤ j`, `1 ≤ N`, `M : ℕ`, `0 ≤ A`, `ContinuousOn f (univ ×ˢ P.E)`, and `HmLe N P j f A`:
1. Each mode `fMode0Raw N f`, `fModeCosRaw N n f`, `fModeSinRaw N n f` (`n ∈ Icc 1 M`) is
   represented pointwise on `P.E` by its canonical `extractH1D P.lo P.hi j` element;
2. The weighted Parseval sum across ALL modes satisfies the `N`-independent bound
   `(2πN) ‖u₀‖² + (πN) ∑_{n=1}^M (‖ua_n‖² + ‖ub_n‖²) ≤ C_ext * A²`! -/
theorem extractModes_of_hmLe {P : Profile} (hP : P.IsStrip) (j : ℕ) (hj : 1 ≤ j) :
    ∃ C_ext : ℝ, 0 < C_ext ∧
      ∀ {N M : ℕ} (_hN : 1 ≤ N) {f : ℝ × ℝ → ℝ} {A : ℝ} (_hA : 0 ≤ A),
        ContinuousOn f (univ ×ˢ P.E) → HmLe (N : ℝ) P j f A →
        let u₀ := extractH1D P.lo P.hi j (fMode0Raw N f)
        let ua := fun n => extractH1D P.lo P.hi j (fModeCosRaw N n f)
        let ub := fun n => extractH1D P.lo P.hi j (fModeSinRaw N n f)
        (∀ y ∈ P.E, H1D.derivRep P.lo P.hi j u₀ 0 y = fMode0Raw N f y) ∧
        (∀ n ∈ Finset.Icc 1 M, ∀ y ∈ P.E,
          H1D.derivRep P.lo P.hi j (ua n) 0 y = fModeCosRaw N n f y ∧
          H1D.derivRep P.lo P.hi j (ub n) 0 y = fModeSinRaw N n f y) ∧
        (2 * π * (N : ℝ)) * ‖u₀‖ ^ 2 +
          (π * (N : ℝ)) * ∑ n ∈ Finset.Icc 1 M, (‖ua n‖ ^ 2 + ‖ub n‖ ^ 2) ≤ C_ext * A ^ 2 := by
  have hlo := hP.lo_pos
  have hlt := hP.lo_lt_hi
  have : IsFiniteMeasure (volume.restrict (symE P.lo P.hi)) := isFiniteMeasure_symE hlo
  obtain ⟨C_tr, hCtr_nn, htr⟩ := H1D.norm_le_sum_derivL2 hlo hlt j
  set C_ext : ℝ := (C_tr + 1) ^ 2 * ((j + 1 : ℝ) ^ 2)
  refine ⟨C_ext, by positivity, fun {N M} hN {f A} hA hf_cont hf_hm => ?_⟩
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  have h2piN : 0 < 2 * π * (N : ℝ) := by positivity
  have hpiN : 0 < π * (N : ℝ) := by positivity
  obtain ⟨hc0, hcc, hcs⟩ := continuousOn_fModeRaw hN hP hf_cont
  -- Step 1: Existence of `H1D P.lo P.hi j` representative for mode 0 and every mode `n ∈ Icc 1 M`
  have hu0_ex : ∃ u : H1D P.lo P.hi j, ∀ y ∈ symE P.lo P.hi, H1D.derivRep P.lo P.hi j u 0 y = fMode0Raw N f y := by
    have hweak : ∀ (r : Fin (j + 1)) (φ : ℝ → ℝ), IsTest1D P.lo P.hi φ →
        |∫ y in symE P.lo P.hi, fMode0Raw N f y * iteratedDeriv r.1 φ y| ≤
          (A / √(2 * π * N)) * √(∫ y in symE P.lo P.hi, φ y ^ 2) := by
      intro r φ ⟨hφ_cd, δ, hδ, hφ_supp⟩
      have hb := mode_bessel_duality_bound (N := N) (M := M) (m := j) (j := r.1) hN (Nat.lt_succ_iff.1 r.2)
        hP hA hf_cont hf_hm φ (fun _ _ => 0) (fun _ _ => 0) hφ_cd (fun _ _ => contDiff_const)
        (fun _ _ => contDiff_const) hδ hφ_supp (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
      have h0d : ∀ y, iteratedDeriv r.1 (fun _ : ℝ => (0 : ℝ)) y = 0 := fun y => by simp
      simp only [h0d, mul_zero, zero_pow two_ne_zero, integral_zero, add_zero, Finset.sum_const_zero] at hb
      rw [abs_mul, abs_of_pos h2piN, sqrt_mul h2piN.le] at hb
      have hsq_pos : 0 < √(2 * π * (N : ℝ)) := sqrt_pos.2 h2piN
      have hsq2 : √(2 * π * (N : ℝ)) * √(2 * π * (N : ℝ)) = 2 * π * (N : ℝ) := mul_self_sqrt h2piN.le
      have h2 : √(2 * π * (N : ℝ)) * |∫ y in symE P.lo P.hi, fMode0Raw N f y * iteratedDeriv r.1 φ y| ≤
          A * √(∫ y in symE P.lo P.hi, φ y ^ 2) := by
        refine le_of_mul_le_mul_left ?_ hsq_pos
        change √(2 * π * (N : ℝ)) * (√(2 * π * (N : ℝ)) * |∫ y in P.E, fMode0Raw N f y * iteratedDeriv r.1 φ y|) ≤
          √(2 * π * (N : ℝ)) * (A * √(∫ y in P.E, φ y ^ 2))
        rw [← mul_assoc, hsq2]
        have : √(2 * π * (N : ℝ)) * (A * √(∫ y in P.E, φ y ^ 2)) =
            A * (√(2 * π * (N : ℝ)) * √(∫ y in P.E, φ y ^ 2)) := by ring
        rw [this]; exact hb
      rw [div_mul_eq_mul_div, le_div_iff₀ hsq_pos]; linarith
    obtain ⟨u, _, hpt, _⟩ := H1D.exists_of_weak_bounds hlo hlt j hc0 (fun _ => by positivity) hweak
    exact ⟨u, hpt hj⟩
  have hua_ex : ∀ n ∈ Finset.Icc 1 M,
      ∃ u : H1D P.lo P.hi j, ∀ y ∈ symE P.lo P.hi, H1D.derivRep P.lo P.hi j u 0 y = fModeCosRaw N n f y := by
    intro n hn
    have hweak : ∀ (r : Fin (j + 1)) (φ : ℝ → ℝ), IsTest1D P.lo P.hi φ →
        |∫ y in symE P.lo P.hi, fModeCosRaw N n f y * iteratedDeriv r.1 φ y| ≤
          (A / √(π * N)) * √(∫ y in symE P.lo P.hi, φ y ^ 2) := by
      intro r φ ⟨hφ_cd, δ, hδ, hφ_supp⟩
      let φm : ℕ → ℝ → ℝ := fun k => if k = n then φ else 0
      have hb := mode_bessel_duality_bound (N := N) (M := M) (m := j) (j := r.1) hN (Nat.lt_succ_iff.1 r.2)
        hP hA hf_cont hf_hm (fun _ => 0) φm (fun _ _ => 0) contDiff_const
        (fun k _ => by dsimp [φm]; split_ifs; exact hφ_cd; exact contDiff_const)
        (fun _ _ => contDiff_const) hδ (fun _ _ => rfl)
        (fun k _ y hy => by dsimp [φm]; split_ifs; exact hφ_supp y hy; rfl)
        (fun _ _ _ _ => rfl)
      have h0d : ∀ y, iteratedDeriv r.1 (fun _ : ℝ => (0 : ℝ)) y = 0 := fun y => by simp
      have hsum1 : ∑ k ∈ Finset.Icc 1 M,
          ((∫ y in P.E, ((π * N)⁻¹ * ∫ x in (0 : ℝ)..(2 * π * N), f (x, y) * cos ((k : ℝ) * x / N)) *
              iteratedDeriv r.1 (φm k) y) +
           (∫ y in P.E, ((π * N)⁻¹ * ∫ x in (0 : ℝ)..(2 * π * N), f (x, y) * sin ((k : ℝ) * x / N)) *
              iteratedDeriv r.1 (fun _ => 0) y)) =
          ∫ y in P.E, fModeCosRaw N n f y * iteratedDeriv r.1 φ y := by
        rw [Finset.sum_eq_single n]
        · simp [φm, fModeCosRaw, h0d]
        · intro k _ hkn; simp [φm, hkn, h0d]
        · intro h; exact absurd hn h
      have hsum2 : ∑ k ∈ Finset.Icc 1 M, ((∫ y in P.E, φm k y ^ 2) + (∫ y in P.E, (0 : ℝ) ^ 2)) =
          ∫ y in P.E, φ y ^ 2 := by
        rw [Finset.sum_eq_single n]
        · simp [φm]
        · intro k _ hkn; simp [φm, hkn]
        · intro h; exact absurd hn h
      rw [hsum1, hsum2] at hb
      simp only [h0d, mul_zero, zero_pow two_ne_zero, integral_zero, zero_add] at hb
      rw [abs_mul, abs_of_pos hpiN, sqrt_mul hpiN.le] at hb
      have hsq_pos : 0 < √(π * (N : ℝ)) := sqrt_pos.2 hpiN
      have hsq2 : √(π * (N : ℝ)) * √(π * (N : ℝ)) = π * (N : ℝ) := mul_self_sqrt hpiN.le
      have h2 : √(π * (N : ℝ)) * |∫ y in symE P.lo P.hi, fModeCosRaw N n f y * iteratedDeriv r.1 φ y| ≤
          A * √(∫ y in symE P.lo P.hi, φ y ^ 2) := by
        refine le_of_mul_le_mul_left ?_ hsq_pos
        change √(π * (N : ℝ)) * (√(π * (N : ℝ)) * |∫ y in P.E, fModeCosRaw N n f y * iteratedDeriv r.1 φ y|) ≤
          √(π * (N : ℝ)) * (A * √(∫ y in P.E, φ y ^ 2))
        rw [← mul_assoc, hsq2]
        have : √(π * (N : ℝ)) * (A * √(∫ y in P.E, φ y ^ 2)) =
            A * (√(π * (N : ℝ)) * √(∫ y in P.E, φ y ^ 2)) := by ring
        rw [this]; exact hb
      rw [div_mul_eq_mul_div, le_div_iff₀ hsq_pos]; linarith
    obtain ⟨u, _, hpt, _⟩ := H1D.exists_of_weak_bounds hlo hlt j (hcc n) (fun _ => by positivity) hweak
    exact ⟨u, hpt hj⟩
  have hub_ex : ∀ n ∈ Finset.Icc 1 M,
      ∃ u : H1D P.lo P.hi j, ∀ y ∈ symE P.lo P.hi, H1D.derivRep P.lo P.hi j u 0 y = fModeSinRaw N n f y := by
    intro n hn
    have hweak : ∀ (r : Fin (j + 1)) (φ : ℝ → ℝ), IsTest1D P.lo P.hi φ →
        |∫ y in symE P.lo P.hi, fModeSinRaw N n f y * iteratedDeriv r.1 φ y| ≤
          (A / √(π * N)) * √(∫ y in symE P.lo P.hi, φ y ^ 2) := by
      intro r φ ⟨hφ_cd, δ, hδ, hφ_supp⟩
      let ψm : ℕ → ℝ → ℝ := fun k => if k = n then φ else 0
      have hb := mode_bessel_duality_bound (N := N) (M := M) (m := j) (j := r.1) hN (Nat.lt_succ_iff.1 r.2)
        hP hA hf_cont hf_hm (fun _ => 0) (fun _ _ => 0) ψm contDiff_const
        (fun _ _ => contDiff_const)
        (fun k _ => by dsimp [ψm]; split_ifs; exact hφ_cd; exact contDiff_const)
        hδ (fun _ _ => rfl) (fun _ _ _ _ => rfl)
        (fun k _ y hy => by dsimp [ψm]; split_ifs; exact hφ_supp y hy; rfl)
      have h0d : ∀ y, iteratedDeriv r.1 (fun _ : ℝ => (0 : ℝ)) y = 0 := fun y => by simp
      have hsum1 : ∑ k ∈ Finset.Icc 1 M,
          ((∫ y in P.E, ((π * N)⁻¹ * ∫ x in (0 : ℝ)..(2 * π * N), f (x, y) * cos ((k : ℝ) * x / N)) *
              iteratedDeriv r.1 (fun _ => 0) y) +
           (∫ y in P.E, ((π * N)⁻¹ * ∫ x in (0 : ℝ)..(2 * π * N), f (x, y) * sin ((k : ℝ) * x / N)) *
              iteratedDeriv r.1 (ψm k) y)) =
          ∫ y in P.E, fModeSinRaw N n f y * iteratedDeriv r.1 φ y := by
        rw [Finset.sum_eq_single n]
        · simp [ψm, fModeSinRaw, h0d]
        · intro k _ hkn; simp [ψm, hkn, h0d]
        · intro h; exact absurd hn h
      have hsum2 : ∑ k ∈ Finset.Icc 1 M, ((∫ y in P.E, (0 : ℝ) ^ 2) + (∫ y in P.E, ψm k y ^ 2)) =
          ∫ y in P.E, φ y ^ 2 := by
        rw [Finset.sum_eq_single n]
        · simp [ψm]
        · intro k _ hkn; simp [ψm, hkn]
        · intro h; exact absurd hn h
      rw [hsum1, hsum2] at hb
      simp only [h0d, mul_zero, zero_pow two_ne_zero, integral_zero, zero_add] at hb
      rw [abs_mul, abs_of_pos hpiN, sqrt_mul hpiN.le] at hb
      have hsq_pos : 0 < √(π * (N : ℝ)) := sqrt_pos.2 hpiN
      have hsq2 : √(π * (N : ℝ)) * √(π * (N : ℝ)) = π * (N : ℝ) := mul_self_sqrt hpiN.le
      have h2 : √(π * (N : ℝ)) * |∫ y in symE P.lo P.hi, fModeSinRaw N n f y * iteratedDeriv r.1 φ y| ≤
          A * √(∫ y in symE P.lo P.hi, φ y ^ 2) := by
        refine le_of_mul_le_mul_left ?_ hsq_pos
        change √(π * (N : ℝ)) * (√(π * (N : ℝ)) * |∫ y in P.E, fModeSinRaw N n f y * iteratedDeriv r.1 φ y|) ≤
          √(π * (N : ℝ)) * (A * √(∫ y in P.E, φ y ^ 2))
        rw [← mul_assoc, hsq2]
        have : √(π * (N : ℝ)) * (A * √(∫ y in P.E, φ y ^ 2)) =
            A * (√(π * (N : ℝ)) * √(∫ y in P.E, φ y ^ 2)) := by ring
        rw [this]; exact hb
      rw [div_mul_eq_mul_div, le_div_iff₀ hsq_pos]; linarith
    obtain ⟨u, _, hpt, _⟩ := H1D.exists_of_weak_bounds hlo hlt j (hcs n) (fun _ => by positivity) hweak
    exact ⟨u, hpt hj⟩
  let u₀ := extractH1D P.lo P.hi j (fMode0Raw N f)
  let ua := fun n => extractH1D P.lo P.hi j (fModeCosRaw N n f)
  let ub := fun n => extractH1D P.lo P.hi j (fModeSinRaw N n f)
  have hu0_pt : ∀ y ∈ P.E, H1D.derivRep P.lo P.hi j u₀ 0 y = fMode0Raw N f y := by
    obtain ⟨u, hu⟩ := hu0_ex; dsimp only [u₀]; rw [extractH1D_eq_unique hlo hlt hu]; exact hu
  have hua_pt : ∀ n ∈ Finset.Icc 1 M, ∀ y ∈ P.E, H1D.derivRep P.lo P.hi j (ua n) 0 y = fModeCosRaw N n f y := by
    intro n hn; obtain ⟨u, hu⟩ := hua_ex n hn; dsimp only [ua]; rw [extractH1D_eq_unique hlo hlt hu]; exact hu
  have hub_pt : ∀ n ∈ Finset.Icc 1 M, ∀ y ∈ P.E, H1D.derivRep P.lo P.hi j (ub n) 0 y = fModeSinRaw N n f y := by
    intro n hn; obtain ⟨u, hu⟩ := hub_ex n hn; dsimp only [ub]; rw [extractH1D_eq_unique hlo hlt hu]; exact hu
  refine ⟨hu0_pt, fun n hn y hy => ⟨hua_pt n hn y hy, hub_pt n hn y hy⟩, ?_⟩
  -- Step 2: Simultaneous Parseval bound for EACH derivative order `r : Fin (j + 1)` via `dense_isTest1D_L2E`!
  have hderiv_parseval : ∀ r : Fin (j + 1),
      (2 * π * (N : ℝ)) * ‖H1D.derivL2CLM hlo hlt j r.1 u₀‖ ^ 2 +
        (π * (N : ℝ)) * ∑ n ∈ Finset.Icc 1 M,
          (‖H1D.derivL2CLM hlo hlt j r.1 (ua n)‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt j r.1 (ub n)‖ ^ 2) ≤ A ^ 2 := by
    intro r
    set g₀ : L2E P.lo P.hi := H1D.derivL2CLM hlo hlt j r.1 u₀
    set ga : ℕ → L2E P.lo P.hi := fun n => H1D.derivL2CLM hlo hlt j r.1 (ua n)
    set gb : ℕ → L2E P.lo P.hi := fun n => H1D.derivL2CLM hlo hlt j r.1 (ub n)
    set S_r : ℝ := (2 * π * (N : ℝ)) * ‖g₀‖ ^ 2 +
      (π * (N : ℝ)) * ∑ n ∈ Finset.Icc 1 M, (‖ga n‖ ^ 2 + ‖gb n‖ ^ 2)
    have hSr_nn : 0 ≤ S_r := by
      refine add_nonneg (mul_nonneg h2piN.le (sq_nonneg _))
        (mul_nonneg hpiN.le (Finset.sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)))
    -- For any `ε > 0`, approximate `g₀, ga n, gb n` by `IsTest1D` functions within `ε`
    have hSr_le_eps : ∀ ε > 0, S_r ≤ A * √S_r + ε := by
      intro ε hε
      have hdense := dense_isTest1D_L2E hlo hlt
      -- Pick a small tolerance `η > 0`
      set Mtot : ℝ := (2 * π * (N : ℝ)) * (‖g₀‖ + 1) +
        (π * (N : ℝ)) * ∑ n ∈ Finset.Icc 1 M, (‖ga n‖ + ‖gb n‖ + 2) + A + 1
      have hMtot_pos : 0 < Mtot := by
        have hsum_nn : 0 ≤ ∑ n ∈ Finset.Icc 1 M, (‖ga n‖ + ‖gb n‖ + 2) :=
          Finset.sum_nonneg fun _ _ => by positivity
        dsimp [Mtot]; positivity
      set η : ℝ := min 1 (min (ε / (4 * Mtot)) (ε ^ 2 / (32 * Mtot ^ 3)))
      have hη_pos : 0 < η := lt_min zero_lt_one (lt_min (by positivity) (by positivity))
      have happrox : ∀ v : L2E P.lo P.hi, ∃ w : L2E P.lo P.hi, ‖w - v‖ < η ∧
          ∃ φ : ℝ → ℝ, IsTest1D P.lo P.hi φ ∧ (w : ℝ → ℝ) =ᵐ[volume.restrict (symE P.lo P.hi)] φ := fun v => by
        obtain ⟨w, hw_mem, hw_ball⟩ := Metric.mem_closure_iff.1 (hdense v) η hη_pos
        rw [dist_eq_norm, norm_sub_rev] at hw_ball
        exact ⟨w, hw_ball, hw_mem⟩
      obtain ⟨w₀, hw₀_d, φ₀, hφ₀_t, hw₀_ae⟩ := happrox g₀
      choose wa hwa_d φa hφa_t hwa_ae using fun n => happrox (ga n)
      choose wb hwb_d ψb hψb_t hwb_ae using fun n => happrox (gb n)
      -- Common support margin `δ > 0` across `{φ₀}` and `{φa n, ψb n | n ∈ Icc 1 M}`
      obtain ⟨δ₀, hδ₀_pos, hδ₀_supp⟩ := hφ₀_t.2
      choose δa hδa_pos hδa_supp using fun n => (hφa_t n).2
      choose δb hδb_pos hδb_supp using fun n => (hψb_t n).2
      have hδ_ex : ∃ δ > 0, δ ≤ δ₀ ∧ ∀ n ∈ Finset.Icc 1 M, δ ≤ δa n ∧ δ ≤ δb n := by
        let S_δ : Finset ℝ := insert δ₀ ((Finset.Icc 1 M).image δa ∪ (Finset.Icc 1 M).image δb)
        have hS_ne : S_δ.Nonempty := ⟨δ₀, Finset.mem_insert_self _ _⟩
        refine ⟨S_δ.min' hS_ne, ?_, Finset.min'_le _ _ (Finset.mem_insert_self _ _), fun n hn => ⟨?_, ?_⟩⟩
        · show 0 < S_δ.min' hS_ne
          rw [Finset.lt_min'_iff]
          intro x hx
          rcases Finset.mem_insert.1 hx with rfl | hx
          · exact hδ₀_pos
          · rcases Finset.mem_union.1 hx with hx | hx
            · obtain ⟨k, _, rfl⟩ := Finset.mem_image.1 hx; exact hδa_pos k
            · obtain ⟨k, _, rfl⟩ := Finset.mem_image.1 hx; exact hδb_pos k
        · exact Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hn)))
        · exact Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hn)))
      obtain ⟨δ, hδ_pos, hδ0_le, hδab_le⟩ := hδ_ex
      have hsupp_mono : ∀ {δ' : ℝ} {φ : ℝ → ℝ}, δ ≤ δ' →
          (∀ y, (|y| ≤ P.lo + δ' ∨ P.hi - δ' ≤ |y|) → φ y = 0) →
          ∀ y, (|y| ≤ P.lo + δ ∨ P.hi - δ ≤ |y|) → φ y = 0 := fun hle hs y hy =>
        hs y (hy.imp (fun h => by linarith) (fun h => by linarith))
      have hb := mode_bessel_duality_bound (N := N) (M := M) (m := j) (j := r.1) hN (Nat.lt_succ_iff.1 r.2)
        hP hA hf_cont hf_hm φ₀ φa ψb hφ₀_t.1 (fun n _ => (hφa_t n).1) (fun n _ => (hψb_t n).1)
        hδ_pos (hsupp_mono hδ0_le hδ₀_supp)
        (fun n hn => hsupp_mono (hδab_le n hn).1 (hδa_supp n))
        (fun n hn => hsupp_mono (hδab_le n hn).2 (hδb_supp n))
      -- Rewrite LHS integrals via `H1D.ibp` to `⟪g, w⟫`, and RHS `∫ φ²` to `‖w‖²`!
      have hibp_eq : ∀ (u : H1D P.lo P.hi j) (fraw : ℝ → ℝ) (w : L2E P.lo P.hi) (φ : ℝ → ℝ),
          (∀ y ∈ P.E, H1D.derivRep P.lo P.hi j u 0 y = fraw y) →
          IsTest1D P.lo P.hi φ →
          (w : ℝ → ℝ) =ᵐ[volume.restrict (symE P.lo P.hi)] φ →
          (∫ y in P.E, fraw y * iteratedDeriv r.1 φ y) =
            (-1 : ℝ) ^ r.1 * ⟪H1D.derivL2CLM hlo hlt j r.1 u, w⟫ := by
        intro u fraw w φ hpt_u hφ_t hwae
        have h1 : (∫ y in P.E, fraw y * iteratedDeriv r.1 φ y) =
            ∫ y in symE P.lo P.hi, H1D.derivRep P.lo P.hi j u 0 y * iteratedDeriv r.1 φ y := by
          refine setIntegral_congr_fun (measurableSet_symE hlo) fun y hy => by rw [hpt_u y hy]
        rw [h1, H1D.ibp hlo hlt j u r.1 (Nat.lt_succ_iff.1 r.2) hφ_t]
        congr 1
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [H1D.derivL2CLM_coeFn hlo hlt j r.1 (Nat.lt_succ_iff.1 r.2) u, hwae] with y h1 h2
        rw [h1, h2]; show H1D.derivRep P.lo P.hi j u r.1 y * φ y = φ y * H1D.derivRep P.lo P.hi j u r.1 y; ring
      have hnorm_sq_eq : ∀ (w : L2E P.lo P.hi) (φ : ℝ → ℝ),
          (w : ℝ → ℝ) =ᵐ[volume.restrict (symE P.lo P.hi)] φ →
          (∫ y in P.E, φ y ^ 2) = ‖w‖ ^ 2 := fun w φ hwae => by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [hwae] with y hy; rw [hy]; show φ y ^ 2 = φ y * φ y; ring
      have hlhs_eq : (2 * π * (N : ℝ)) * (∫ y in P.E, fMode0Raw N f y * iteratedDeriv r.1 φ₀ y) +
          (π * (N : ℝ)) * ∑ n ∈ Finset.Icc 1 M,
            ((∫ y in P.E, fModeCosRaw N n f y * iteratedDeriv r.1 (φa n) y) +
             (∫ y in P.E, fModeSinRaw N n f y * iteratedDeriv r.1 (ψb n) y)) =
          (-1 : ℝ) ^ r.1 * ((2 * π * (N : ℝ)) * ⟪g₀, w₀⟫ +
            (π * (N : ℝ)) * ∑ n ∈ Finset.Icc 1 M, (⟪ga n, wa n⟫ + ⟪gb n, wb n⟫)) := by
        rw [hibp_eq u₀ (fMode0Raw N f) w₀ φ₀ hu0_pt hφ₀_t hw₀_ae]
        have hs : ∑ n ∈ Finset.Icc 1 M,
            ((∫ y in P.E, fModeCosRaw N n f y * iteratedDeriv r.1 (φa n) y) +
             (∫ y in P.E, fModeSinRaw N n f y * iteratedDeriv r.1 (ψb n) y)) =
            (-1 : ℝ) ^ r.1 * ∑ n ∈ Finset.Icc 1 M, (⟪ga n, wa n⟫ + ⟪gb n, wb n⟫) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun n hn => ?_
          rw [hibp_eq (ua n) (fModeCosRaw N n f) (wa n) (φa n) (hua_pt n hn) (hφa_t n) (hwa_ae n),
              hibp_eq (ub n) (fModeSinRaw N n f) (wb n) (ψb n) (hub_pt n hn) (hψb_t n) (hwb_ae n)]
          ring
        rw [hs]; ring
      change |(2 * π * (N : ℝ)) * (∫ y in P.E, fMode0Raw N f y * iteratedDeriv r.1 φ₀ y) +
          (π * (N : ℝ)) * ∑ n ∈ Finset.Icc 1 M,
            ((∫ y in P.E, fModeCosRaw N n f y * iteratedDeriv r.1 (φa n) y) +
             (∫ y in P.E, fModeSinRaw N n f y * iteratedDeriv r.1 (ψb n) y))| ≤ _ at hb
      rw [hlhs_eq, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
          hnorm_sq_eq w₀ φ₀ hw₀_ae] at hb
      have hrhs_eq : ∑ n ∈ Finset.Icc 1 M, ((∫ y in P.E, φa n y ^ 2) + (∫ y in P.E, ψb n y ^ 2)) =
          ∑ n ∈ Finset.Icc 1 M, (‖wa n‖ ^ 2 + ‖wb n‖ ^ 2) :=
        Finset.sum_congr rfl fun n _ => by rw [hnorm_sq_eq (wa n) (φa n) (hwa_ae n), hnorm_sq_eq (wb n) (ψb n) (hwb_ae n)]
      rw [hrhs_eq] at hb
      -- Compare `S_r` with the approximated inner product and norm-squared!
      have hdiff_ip : ∀ (v w : L2E P.lo P.hi), ‖w - v‖ < η →
          ‖v‖ ^ 2 - ⟪v, w⟫ ≤ ‖v‖ * η ∧ ‖w‖ ^ 2 - ‖v‖ ^ 2 ≤ (2 * ‖v‖ + 1) * η := fun v w hd => by
        have h1 : ‖v‖ ^ 2 - ⟪v, w⟫ = -⟪v, w - v⟫ := by
          rw [inner_sub_right, real_inner_self_eq_norm_sq]; ring
        have h2 : |⟪v, w - v⟫| ≤ ‖v‖ * η :=
          (abs_real_inner_le_norm v (w - v)).trans (mul_le_mul_of_nonneg_left hd.le (norm_nonneg v))
        have h3 : ‖w‖ ≤ ‖v‖ + η := by
          calc ‖w‖ = ‖(w - v) + v‖ := by abel_nf
            _ ≤ ‖w - v‖ + ‖v‖ := norm_add_le _ _
            _ ≤ ‖v‖ + η := by linarith
        have hη1 : η ≤ 1 := min_le_left _ _
        have h4 : ‖w‖ ^ 2 - ‖v‖ ^ 2 ≤ (2 * ‖v‖ + 1) * η := by
          have hsq : ‖w‖ ^ 2 ≤ (‖v‖ + η) ^ 2 := sq_le_sq' (by linarith [norm_nonneg w, norm_nonneg v]) h3
          nlinarith [sq_nonneg η, hη1, hη_pos]
        exact ⟨by linarith [(abs_le.1 h2).1], h4⟩
      set IP_w : ℝ := (2 * π * (N : ℝ)) * ⟪g₀, w₀⟫ +
        (π * (N : ℝ)) * ∑ n ∈ Finset.Icc 1 M, (⟪ga n, wa n⟫ + ⟪gb n, wb n⟫)
      set N2_w : ℝ := (2 * π * (N : ℝ)) * ‖w₀‖ ^ 2 +
        (π * (N : ℝ)) * ∑ n ∈ Finset.Icc 1 M, (‖wa n‖ ^ 2 + ‖wb n‖ ^ 2)
      have hSr_sub_IP : S_r - IP_w ≤ Mtot * η := by
        have h0 := (hdiff_ip g₀ w₀ hw₀_d).1
        have hsum : ∑ n ∈ Finset.Icc 1 M, ((‖ga n‖ ^ 2 - ⟪ga n, wa n⟫) + (‖gb n‖ ^ 2 - ⟪gb n, wb n⟫)) ≤
            (∑ n ∈ Finset.Icc 1 M, (‖ga n‖ + ‖gb n‖ + 2)) * η := by
          rw [Finset.sum_mul]
          refine Finset.sum_le_sum fun n _ => ?_
          have ha := (hdiff_ip (ga n) (wa n) (hwa_d n)).1
          have hb' := (hdiff_ip (gb n) (wb n) (hwb_d n)).1
          nlinarith [hη_pos]
        have hrewrite : S_r - IP_w = (2 * π * (N : ℝ)) * (‖g₀‖ ^ 2 - ⟪g₀, w₀⟫) +
            (π * (N : ℝ)) * ∑ n ∈ Finset.Icc 1 M, ((‖ga n‖ ^ 2 - ⟪ga n, wa n⟫) + (‖gb n‖ ^ 2 - ⟪gb n, wb n⟫)) := by
          dsimp only [S_r, IP_w]; simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]; ring
        rw [hrewrite]
        calc _ ≤ (2 * π * (N : ℝ)) * (‖g₀‖ * η) +
                (π * (N : ℝ)) * ((∑ n ∈ Finset.Icc 1 M, (‖ga n‖ + ‖gb n‖ + 2)) * η) :=
              add_le_add (mul_le_mul_of_nonneg_left h0 h2piN.le) (mul_le_mul_of_nonneg_left hsum hpiN.le)
          _ ≤ Mtot * η := by
              dsimp only [Mtot]; nlinarith [h2piN, hη_pos, hA]
      have hN2_le : N2_w ≤ S_r + (2 * Mtot) * η := by
        have h0 := (hdiff_ip g₀ w₀ hw₀_d).2
        have hsum : ∑ n ∈ Finset.Icc 1 M, ((‖wa n‖ ^ 2 - ‖ga n‖ ^ 2) + (‖wb n‖ ^ 2 - ‖gb n‖ ^ 2)) ≤
            2 * (∑ n ∈ Finset.Icc 1 M, (‖ga n‖ + ‖gb n‖ + 2)) * η := by
          rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_le_sum fun n _ => ?_
          have ha := (hdiff_ip (ga n) (wa n) (hwa_d n)).2
          have hb' := (hdiff_ip (gb n) (wb n) (hwb_d n)).2
          nlinarith [hη_pos]
        have hrewrite : N2_w - S_r = (2 * π * (N : ℝ)) * (‖w₀‖ ^ 2 - ‖g₀‖ ^ 2) +
            (π * (N : ℝ)) * ∑ n ∈ Finset.Icc 1 M, ((‖wa n‖ ^ 2 - ‖ga n‖ ^ 2) + (‖wb n‖ ^ 2 - ‖gb n‖ ^ 2)) := by
          dsimp only [N2_w, S_r]; simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]; ring
        have hsub : N2_w - S_r ≤ (2 * Mtot) * η := by
          rw [hrewrite]
          calc _ ≤ (2 * π * (N : ℝ)) * ((2 * ‖g₀‖ + 1) * η) +
                  (π * (N : ℝ)) * (2 * (∑ n ∈ Finset.Icc 1 M, (‖ga n‖ + ‖gb n‖ + 2)) * η) :=
                add_le_add (mul_le_mul_of_nonneg_left h0 h2piN.le) (mul_le_mul_of_nonneg_left hsum hpiN.le)
            _ ≤ (2 * Mtot) * η := by dsimp only [Mtot]; nlinarith [h2piN, hη_pos, hA]
        linarith
      have hsqrt_le : √N2_w ≤ √S_r + √((2 * Mtot) * η) := by
        calc √N2_w ≤ √(S_r + (2 * Mtot) * η) := sqrt_le_sqrt hN2_le
          _ ≤ √S_r + √((2 * Mtot) * η) := (sqrt_le_iff).2 ⟨by positivity, by
              rw [add_sq, sq_sqrt hSr_nn, sq_sqrt (by positivity)]
              linarith [mul_nonneg (sqrt_nonneg S_r) (sqrt_nonneg ((2 * Mtot) * η))]⟩
      have hMtot_η : Mtot * η ≤ ε / 4 := by
        have h1 : η ≤ ε / (4 * Mtot) := (min_le_right _ _).trans (min_le_left _ _)
        have h2 := mul_le_mul_of_nonneg_left h1 hMtot_pos.le
        have heq : Mtot * (ε / (4 * Mtot)) = ε / 4 := by field_simp [hMtot_pos.ne']
        rwa [heq] at h2
      have hA_sqrt : A * √((2 * Mtot) * η) ≤ ε / 2 := by
        have h1 : η ≤ ε ^ 2 / (32 * Mtot ^ 3) := (min_le_right _ _).trans (min_le_right _ _)
        have hA_le : A ≤ Mtot := by
          have hsum_nn : 0 ≤ ∑ n ∈ Finset.Icc 1 M, (‖ga n‖ + ‖gb n‖ + 2) :=
            Finset.sum_nonneg fun _ _ => by positivity
          dsimp [Mtot]; nlinarith [norm_nonneg g₀, h2piN, hpiN]
        have hsq : A ^ 2 * ((2 * Mtot) * η) ≤ (ε / 2) ^ 2 := by
          have hA2 : A ^ 2 ≤ Mtot ^ 2 := sq_le_sq' (by linarith) hA_le
          calc A ^ 2 * ((2 * Mtot) * η)
              ≤ Mtot ^ 2 * ((2 * Mtot) * (ε ^ 2 / (32 * Mtot ^ 3))) :=
                mul_le_mul hA2 (mul_le_mul_of_nonneg_left h1 (by positivity)) (by positivity) (sq_nonneg Mtot)
            _ = ε ^ 2 / 16 := by field_simp [hMtot_pos.ne']; ring
            _ ≤ (ε / 2) ^ 2 := by nlinarith [sq_nonneg ε]
        have h2 : (A * √((2 * Mtot) * η)) ^ 2 ≤ (ε / 2) ^ 2 := by
          rw [mul_pow, sq_sqrt (by positivity)]; exact hsq
        exact (sq_le_sq₀ (by positivity) (by positivity)).1 h2
      have hIP_le : IP_w ≤ A * √N2_w := (le_abs_self IP_w).trans hb
      have hIP_le2 : A * √N2_w ≤ A * √S_r + A * √((2 * Mtot) * η) := by
        calc A * √N2_w ≤ A * (√S_r + √((2 * Mtot) * η)) := mul_le_mul_of_nonneg_left hsqrt_le hA
          _ = A * √S_r + A * √((2 * Mtot) * η) := by ring
      linarith [hSr_sub_IP, hIP_le, hIP_le2, hMtot_η, hA_sqrt]
    -- Wait: let's make `hSr_le_eps` hold cleanly by fixing `η` above!
    have hSr_le_A : S_r ≤ A * √S_r := by
      by_contra hgt; push Not at hgt
      have h1 := hSr_le_eps ((S_r - A * √S_r) / 2) (by linarith)
      linarith
    rcases eq_or_lt_of_le hSr_nn with h0 | hpos
    · rw [← h0]; exact sq_nonneg A
    · have hrt : √S_r ≤ A := by
        have h1 : √S_r * √S_r ≤ √S_r * A := by rw [mul_self_sqrt hSr_nn, mul_comm]; exact hSr_le_A
        exact le_of_mul_le_mul_left h1 (sqrt_pos.2 hpos)
      calc S_r = (√S_r) ^ 2 := (sq_sqrt hSr_nn).symm
        _ ≤ A ^ 2 := sq_le_sq' (by linarith [sqrt_nonneg S_r]) hrt
  -- Step 3: Combine `H1D.norm_le_sum_derivL2` + Cauchy-Schwarz over `r : Fin (j + 1)` with `hderiv_parseval`!
  have hnorm_sq_le : ∀ u : H1D P.lo P.hi j,
      ‖u‖ ^ 2 ≤ (C_tr + 1) ^ 2 * (j + 1 : ℝ) * ∑ r : Fin (j + 1), ‖H1D.derivL2CLM hlo hlt j r.1 u‖ ^ 2 := by
    intro u
    have h1 : ‖u‖ ≤ (C_tr + 1) * ∑ r : Fin (j + 1), ‖H1D.derivL2CLM hlo hlt j r.1 u‖ :=
      (htr u).trans (mul_le_mul_of_nonneg_right (by linarith) (Finset.sum_nonneg fun _ _ => norm_nonneg _))
    have hcs : (∑ r : Fin (j + 1), ‖H1D.derivL2CLM hlo hlt j r.1 u‖) ^ 2 ≤
        (j + 1 : ℝ) * ∑ r : Fin (j + 1), ‖H1D.derivL2CLM hlo hlt j r.1 u‖ ^ 2 := by
      have h2 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin (j + 1)))
        (fun _ => (1 : ℝ)) (fun r => ‖H1D.derivL2CLM hlo hlt j r.1 u‖)
      simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin] using h2
    have hsum_nn : 0 ≤ ∑ r : Fin (j + 1), ‖H1D.derivL2CLM hlo hlt j r.1 u‖ :=
      Finset.sum_nonneg fun _ _ => norm_nonneg _
    calc ‖u‖ ^ 2 ≤ ((C_tr + 1) * ∑ r : Fin (j + 1), ‖H1D.derivL2CLM hlo hlt j r.1 u‖) ^ 2 :=
          sq_le_sq' (by linarith [norm_nonneg u, mul_nonneg (by linarith : (0 : ℝ) ≤ C_tr + 1) hsum_nn]) h1
      _ = (C_tr + 1) ^ 2 * (∑ r : Fin (j + 1), ‖H1D.derivL2CLM hlo hlt j r.1 u‖) ^ 2 := mul_pow _ _ 2
      _ ≤ (C_tr + 1) ^ 2 * ((j + 1 : ℝ) * ∑ r : Fin (j + 1), ‖H1D.derivL2CLM hlo hlt j r.1 u‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
      _ = _ := by ring
  set K_fac : ℝ := (C_tr + 1) ^ 2 * (j + 1 : ℝ)
  have hKfac_nn : 0 ≤ K_fac := by positivity
  have hswap : (2 * π * (N : ℝ)) * (K_fac * ∑ r : Fin (j + 1), ‖H1D.derivL2CLM hlo hlt j r.1 u₀‖ ^ 2) +
      (π * (N : ℝ)) * ∑ n ∈ Finset.Icc 1 M,
        (K_fac * ∑ r : Fin (j + 1), ‖H1D.derivL2CLM hlo hlt j r.1 (ua n)‖ ^ 2 +
         K_fac * ∑ r : Fin (j + 1), ‖H1D.derivL2CLM hlo hlt j r.1 (ub n)‖ ^ 2) =
      K_fac * ∑ r : Fin (j + 1),
        ((2 * π * (N : ℝ)) * ‖H1D.derivL2CLM hlo hlt j r.1 u₀‖ ^ 2 +
         (π * (N : ℝ)) * ∑ n ∈ Finset.Icc 1 M,
           (‖H1D.derivL2CLM hlo hlt j r.1 (ua n)‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt j r.1 (ub n)‖ ^ 2)) := by
    have h1 : ∀ n, K_fac * ∑ r : Fin (j + 1), ‖H1D.derivL2CLM hlo hlt j r.1 (ua n)‖ ^ 2 +
        K_fac * ∑ r : Fin (j + 1), ‖H1D.derivL2CLM hlo hlt j r.1 (ub n)‖ ^ 2 =
        K_fac * ∑ r : Fin (j + 1), (‖H1D.derivL2CLM hlo hlt j r.1 (ua n)‖ ^ 2 +
          ‖H1D.derivL2CLM hlo hlt j r.1 (ub n)‖ ^ 2) := fun n => by
      rw [← mul_add, ← Finset.sum_add_distrib]
    simp_rw [h1, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    ring
  calc (2 * π * (N : ℝ)) * ‖u₀‖ ^ 2 + (π * (N : ℝ)) * ∑ n ∈ Finset.Icc 1 M, (‖ua n‖ ^ 2 + ‖ub n‖ ^ 2)
      ≤ (2 * π * (N : ℝ)) * (K_fac * ∑ r : Fin (j + 1), ‖H1D.derivL2CLM hlo hlt j r.1 u₀‖ ^ 2) +
        (π * (N : ℝ)) * ∑ n ∈ Finset.Icc 1 M,
          (K_fac * ∑ r : Fin (j + 1), ‖H1D.derivL2CLM hlo hlt j r.1 (ua n)‖ ^ 2 +
           K_fac * ∑ r : Fin (j + 1), ‖H1D.derivL2CLM hlo hlt j r.1 (ub n)‖ ^ 2) :=
        add_le_add (mul_le_mul_of_nonneg_left (hnorm_sq_le u₀) h2piN.le)
          (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ => add_le_add (hnorm_sq_le (ua n)) (hnorm_sq_le (ub n))) hpiN.le)
    _ = K_fac * ∑ r : Fin (j + 1),
          ((2 * π * (N : ℝ)) * ‖H1D.derivL2CLM hlo hlt j r.1 u₀‖ ^ 2 +
           (π * (N : ℝ)) * ∑ n ∈ Finset.Icc 1 M,
             (‖H1D.derivL2CLM hlo hlt j r.1 (ua n)‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt j r.1 (ub n)‖ ^ 2)) := hswap
    _ ≤ K_fac * ∑ _ : Fin (j + 1), A ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ => hderiv_parseval r) hKfac_nn
    _ = C_ext * A ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        dsimp [K_fac, C_ext]; push_cast; ring

/-! ### Part 4: Cylinder `HmLe` synthesis from `H1D` modes + finite Minkowski integral inequality -/

/-- Trigonometric sum on the cylinder synthesized from `H1D lo hi j` mode profiles. -/
def trigSumH1D (N M : ℕ) {lo hi : ℝ} (j : ℕ) (a₀ : H1D lo hi j) (a b : ℕ → H1D lo hi j)
    (q : ℝ × ℝ) : ℝ :=
  H1D.derivRep lo hi j a₀ 0 q.2 +
    ∑ n ∈ Finset.Icc 1 M,
      (H1D.derivRep lo hi j (a n) 0 q.2 * cos ((n : ℝ) * q.1 / N) +
       H1D.derivRep lo hi j (b n) 0 q.2 * sin ((n : ℝ) * q.1 / N))

lemma trigSumH1D_perX {N M : ℕ} (hN : 1 ≤ N) {lo hi : ℝ} (j : ℕ)
    (a₀ : H1D lo hi j) (a b : ℕ → H1D lo hi j) :
    PerX (N : ℝ) (trigSumH1D N M j a₀ a b) := fun q => by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  dsimp only [trigSumH1D]
  apply congrArg (H1D.derivRep lo hi j a₀ 0 q.2 + ·)
  refine Finset.sum_congr rfl fun n _ => ?_
  have harg : (n : ℝ) * (q.1 + 2 * π * N) / N = (n : ℝ) * q.1 / N + (n : ℝ) * (2 * π) := by
    field_simp [hNpos.ne']
  rw [harg, Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi]

lemma trigSumH1D_continuousOn {N M : ℕ} {P : Profile} (hP : P.IsStrip) {j : ℕ} (hj : 1 ≤ j)
    (a₀ : H1D P.lo P.hi j) (a b : ℕ → H1D P.lo P.hi j) :
    ContinuousOn (trigSumH1D N M j a₀ a b) (univ ×ˢ P.E) := by
  have h0 : ContinuousOn (fun q : ℝ × ℝ => H1D.derivRep P.lo P.hi j a₀ 0 q.2) (univ ×ˢ P.E) :=
    (H1D.derivRep_continuousOn hP.lo_pos hP.lo_lt_hi j a₀ 0 hj).comp continuousOn_snd (fun q hq => hq.2)
  have hsum : ContinuousOn (fun q : ℝ × ℝ => ∑ n ∈ Finset.Icc 1 M,
      (H1D.derivRep P.lo P.hi j (a n) 0 q.2 * cos ((n : ℝ) * q.1 / N) +
       H1D.derivRep P.lo P.hi j (b n) 0 q.2 * sin ((n : ℝ) * q.1 / N))) (univ ×ˢ P.E) :=
    continuousOn_sum_ela (S := univ ×ˢ P.E) (Finset.Icc 1 M)
      (fun n (q : ℝ × ℝ) => H1D.derivRep P.lo P.hi j (a n) 0 q.2 * cos ((n : ℝ) * q.1 / N) +
        H1D.derivRep P.lo P.hi j (b n) 0 q.2 * sin ((n : ℝ) * q.1 / N)) fun n _ =>
      (((H1D.derivRep_continuousOn hP.lo_pos hP.lo_lt_hi j (a n) 0 hj).comp
          (continuousOn_snd (s := univ ×ˢ P.E)) (fun q hq => hq.2)).mul
        (by fun_prop : Continuous fun q : ℝ × ℝ => cos ((n : ℝ) * q.1 / N)).continuousOn).add
      (((H1D.derivRep_continuousOn hP.lo_pos hP.lo_lt_hi j (b n) 0 hj).comp
          (continuousOn_snd (s := univ ×ˢ P.E)) (fun q hq => hq.2)).mul
        (by fun_prop : Continuous fun q : ℝ × ℝ => sin ((n : ℝ) * q.1 / N)).continuousOn)
  exact h0.add hsum

/-- Any `trigSumH1D N (3 * N / 2)` has zero horizontal Fourier coefficients for all `2 * n > 3 * N`. -/
lemma trigSumH1D_high_modes_zero {N : ℕ} (hN : 1 ≤ N) {lo hi : ℝ} (j : ℕ)
    (a₀ : H1D lo hi j) (a b : ℕ → H1D lo hi j) {n : ℕ} (hn : 3 * N < 2 * n) (y : ℝ) :
    fModeCosRaw N n (trigSumH1D N (3 * N / 2) j a₀ a b) y = 0 ∧
    fModeSinRaw N n (trigSumH1D N (3 * N / 2) j a₀ a b) y = 0 := by
  have hn1 : 1 ≤ n := by omega
  have hnot : n ∉ Finset.Icc 1 (3 * N / 2) := by
    intro hm; have := (Finset.mem_Icc.1 hm).2; omega
  have hint_sum : ∀ (w : ℝ → ℝ), Continuous w →
      (∫ x in (0 : ℝ)..(2 * π * N), trigSumH1D N (3 * N / 2) j a₀ a b (x, y) * w x) =
      H1D.derivRep lo hi j a₀ 0 y * (∫ x in (0 : ℝ)..(2 * π * N), w x) +
      ∑ k ∈ Finset.Icc 1 (3 * N / 2),
        (H1D.derivRep lo hi j (a k) 0 y * (∫ x in (0 : ℝ)..(2 * π * N), cos ((k : ℝ) * x / N) * w x) +
         H1D.derivRep lo hi j (b k) 0 y * (∫ x in (0 : ℝ)..(2 * π * N), sin ((k : ℝ) * x / N) * w x)) := by
    intro w hw
    have hexp : (fun x => trigSumH1D N (3 * N / 2) j a₀ a b (x, y) * w x) =
        fun x => H1D.derivRep lo hi j a₀ 0 y * w x +
          ∑ k ∈ Finset.Icc 1 (3 * N / 2),
            (H1D.derivRep lo hi j (a k) 0 y * (cos ((k : ℝ) * x / N) * w x) +
             H1D.derivRep lo hi j (b k) 0 y * (sin ((k : ℝ) * x / N) * w x)) := by
      funext x; unfold trigSumH1D; rw [add_mul, Finset.sum_mul]
      congr 1; refine Finset.sum_congr rfl fun k _ => by ring
    rw [hexp, intervalIntegral.integral_add ((hw.const_mul _).intervalIntegrable _ _)
      ((continuous_sum_ela _ _ fun k _ => by fun_prop).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul,
      intervalIntegral_finset_sum_ela _ _ (fun k _ => (by fun_prop : Continuous fun x => _).intervalIntegrable _ _)]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [intervalIntegral.integral_add ((by fun_prop : Continuous fun x => _).intervalIntegrable _ _)
        ((by fun_prop : Continuous fun x => _).intervalIntegrable _ _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  constructor
  · unfold fModeCosRaw
    have hcos0 : (∫ x in (0 : ℝ)..(2 * π * N), cos ((n : ℝ) * x / N)) = 0 := by
      simpa using integral_cos_int_div N hN (n : ℤ) (by omega)
    rw [hint_sum (fun x => cos ((n : ℝ) * x / N)) (by fun_prop), hcos0, mul_zero, zero_add]
    rw [Finset.sum_eq_zero fun k hk => ?_, mul_zero]
    have hkn : k ≠ n := fun h => hnot (h ▸ hk)
    have hsc : (∫ x in (0 : ℝ)..(2 * π * N), sin ((k : ℝ) * x / N) * cos ((n : ℝ) * x / N)) = 0 := by
      have : (fun x => sin ((k : ℝ) * x / N) * cos ((n : ℝ) * x / N)) =
          fun x => cos ((n : ℝ) * x / N) * sin ((k : ℝ) * x / N) := by funext x; ring
      rw [this, integral_cos_mul_sin N hN n k]
    rw [integral_cos_mul_cos N hN k n (Finset.mem_Icc.1 hk).1 hn1, ite_eq_right hkn,
        hsc, mul_zero, mul_zero, add_zero]
  · unfold fModeSinRaw
    have hsin0 : (∫ x in (0 : ℝ)..(2 * π * N), sin ((n : ℝ) * x / N)) = 0 := by
      simpa using integral_sin_int_div N hN (n : ℤ)
    rw [hint_sum (fun x => sin ((n : ℝ) * x / N)) (by fun_prop), hsin0, mul_zero, zero_add]
    rw [Finset.sum_eq_zero fun k hk => ?_, mul_zero]
    have hkn : k ≠ n := fun h => hnot (h ▸ hk)
    rw [integral_cos_mul_sin N hN k n,
        integral_sin_mul_sin N hN k n (Finset.mem_Icc.1 hk).1 hn1, ite_eq_right hkn,
        mul_zero, mul_zero, add_zero]

/-- **Direct `N`-independent `H^m` synthesis from `H1D m` modes (`sqg.tex` §9.7):**
For ANY `m ≥ 1`, `1 ≤ N`, `M ≤ 3 * N / 2`, and `a₀, a n, b n : H1D P.lo P.hi m`,
`HmLe N P m (trigSumH1D N M m a₀ a b) (C_syn * √((2πN) ‖a₀‖² + (πN) ∑_{n=1}^M (‖a n‖² + ‖b n‖²)))`. -/
theorem hmLe_trigSum_H1D {P : Profile} (hP : P.IsStrip) (m : ℕ) (hm : 1 ≤ m) :
    ∃ C_syn : ℝ, 0 < C_syn ∧
      ∀ {N M : ℕ} (_hN : 1 ≤ N) (_hM : M ≤ 3 * N / 2)
        (a₀ : H1D P.lo P.hi m) (a b : ℕ → H1D P.lo P.hi m),
        HmLe (N : ℝ) P m (trigSumH1D N M m a₀ a b)
          (C_syn * √((2 * π * (N : ℝ)) * ‖a₀‖ ^ 2 +
            (π * (N : ℝ)) * ∑ n ∈ Finset.Icc 1 M, (‖a n‖ ^ 2 + ‖b n‖ ^ 2))) := by
  have hlo := hP.lo_pos
  have hlt := hP.lo_lt_hi
  have : IsFiniteMeasure (volume.restrict (symE P.lo P.hi)) := isFiniteMeasure_symE hlo
  -- Uniform bound on `‖H1D.derivL2CLM hlo hlt m q‖` for `q ≤ m`
  let dop : Fin (m + 1) → ℝ := fun r => ‖H1D.derivL2CLM hlo hlt m r.1‖
  set C_d : ℝ := (∑ r : Fin (m + 1), dop r) + 1
  have hCd_pos : 0 < C_d := by
    have : 0 ≤ ∑ r : Fin (m + 1), dop r := Finset.sum_nonneg fun _ _ => norm_nonneg _
    dsimp [C_d]; linarith
  have hderiv_op : ∀ (q : ℕ) (hq : q ≤ m) (u : H1D P.lo P.hi m),
      ‖H1D.derivL2CLM hlo hlt m q u‖ ≤ C_d * ‖u‖ := fun q hq u => by
    have hle : ‖H1D.derivL2CLM hlo hlt m q‖ ≤ C_d := by
      have h1 : dop ⟨q, Nat.lt_succ_of_le hq⟩ ≤ ∑ r : Fin (m + 1), dop r :=
        Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ (⟨q, Nat.lt_succ_of_le hq⟩ : Fin (m + 1)))
      dsimp only [dop, C_d] at h1 ⊢; linarith
    exact ((H1D.derivL2CLM hlo hlt m q).le_opNorm u).trans (mul_le_mul_of_nonneg_right hle (norm_nonneg u))
  set C_syn : ℝ := (m + 1 : ℝ) * (3 / 2 : ℝ) ^ m * C_d
  refine ⟨C_syn, by positivity, fun {N M} hN hM a₀ a b => ?_⟩
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  have h2piN : 0 ≤ 2 * π * (N : ℝ) := by positivity
  have hpiN : 0 ≤ π * (N : ℝ) := by positivity
  set S_tot : ℝ := (2 * π * (N : ℝ)) * ‖a₀‖ ^ 2 +
    (π * (N : ℝ)) * ∑ n ∈ Finset.Icc 1 M, (‖a n‖ ^ 2 + ‖b n‖ ^ 2)
  have hStot_nn : 0 ≤ S_tot := by
    refine add_nonneg (mul_nonneg h2piN (sq_nonneg _))
      (mul_nonneg hpiN (Finset.sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)))
  set f := trigSumH1D N M m a₀ a b
  have hf_cont : ContinuousOn f (univ ×ˢ P.E) := trigSumH1D_continuousOn hP hm a₀ a b
  have hfin_cyl : IsFiniteMeasure (cylMeasure (N : ℝ) P) := isFiniteMeasure_cylMeas hlo
  have hcont_int : ∀ g : ℝ × ℝ → ℝ, ContinuousOn g (univ ×ˢ P.E) → Integrable g (cylMeasure (N : ℝ) P) := by
    intro g hg
    have hcomp : IsCompact (Icc (0 : ℝ) (2 * π * N) ×ˢ P.E) := isCompact_Icc.prod (isCompact_symE hlo)
    obtain ⟨K, hK⟩ := hcomp.exists_bound_of_continuousOn (hg.mono (Set.prod_mono (subset_univ _) subset_rfl))
    have hcyl_eq : cylMeasure (N : ℝ) P = volume.restrict (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE P.lo P.hi) := by
      unfold cylMeasure; rw [Measure.prod_restrict, ← Measure.volume_eq_prod]; rfl
    have hmeas_cyl : AEStronglyMeasurable g (cylMeasure (N : ℝ) P) := by
      have hm_set : MeasurableSet (univ ×ˢ symE P.lo P.hi : Set (ℝ × ℝ)) := MeasurableSet.univ.prod (measurableSet_symE hlo)
      have h1 : AEStronglyMeasurable g (volume.restrict (univ ×ˢ symE P.lo P.hi)) := hg.aestronglyMeasurable hm_set
      rw [hcyl_eq]
      exact h1.mono_measure (Measure.restrict_mono (Set.prod_mono (subset_univ _) subset_rfl) le_rfl)
    refine (integrable_const K).mono' hmeas_cyl ?_
    have hmem : ∀ᵐ q ∂(cylMeasure (N : ℝ) P), q ∈ Icc (0 : ℝ) (2 * π * N) ×ˢ P.E := by
      rw [hcyl_eq, ae_restrict_iff' (measurableSet_Ioc.prod (measurableSet_symE hlo))]
      exact Eventually.of_forall fun q hq => ⟨Ioc_subset_Icc_self hq.1, hq.2⟩
    filter_upwards [hmem] with q hq; exact hK q hq
  refine ⟨hcont_int f hf_cont, ?_⟩
  -- Bound `weakL2 N P p q f` for every `p + q ≤ m` via `x`-IBP first, then `y`-IBP (`H1D.ibp`)!
  have hweak_pq : ∀ (p q : ℕ), p + q ≤ m →
      weakL2 (N : ℝ) P p q f ≤ ENNReal.ofReal ((3 / 2 : ℝ) ^ m * C_d * √S_tot) := by
    intro p q hpq
    refine iSup_le fun ⟨ψ, hψ_test, hψ_L2⟩ => ENNReal.ofReal_le_ofReal ?_
    -- `ψq (x, y) := ∂_y^q ψ (x, y)` is `IsTest N P`, and `dxy p q ψ = dxy p 0 ψq`!
    let ψq : ℝ × ℝ → ℝ := fun r => iteratedDeriv q (fun y => ψ (r.1, y)) r.2
    have hψq_props : IsTest (N : ℝ) P ψq ∧ ∀ r, dxy p q ψ r = dxy p 0 ψq r := by
      have hgen : ∀ (k : ℕ) (g : ℝ × ℝ → ℝ), IsTest (N : ℝ) P g →
          IsTest (N : ℝ) P (fun r => iteratedDeriv k (fun y => g (r.1, y)) r.2) ∧
          ∀ r, dxy p k g r = dxy p 0 (fun z => iteratedDeriv k (fun y => g (z.1, y)) z.2) r := by
        intro k
        induction k with
        | zero =>
          intro g hg
          have h0 : (fun r : ℝ × ℝ => iteratedDeriv 0 (fun y => g (r.1, y)) r.2) = g := by
            funext r; rw [iteratedDeriv_zero]
          rw [h0]; exact ⟨hg, fun _ => rfl⟩
        | succ k ih =>
          intro g hg
          have hgy : IsTest (N : ℝ) P (fun z => deriv (fun y => g (z.1, y)) z.2) := isCylTest_deriv_y hg
          obtain ⟨h1, h2⟩ := ih _ hgy
          have heq : (fun r : ℝ × ℝ => iteratedDeriv (k + 1) (fun y => g (r.1, y)) r.2) =
              fun r => iteratedDeriv k (fun y => (fun z : ℝ × ℝ => deriv (fun t => g (z.1, t)) z.2) (r.1, y)) r.2 := by
            funext r; rw [iteratedDeriv_succ']
          rw [heq]
          refine ⟨h1, fun r => ?_⟩
          have hstep : dxy p (k + 1) g r = dxy p k (fun z => deriv (fun y => g (z.1, y)) z.2) r :=
            dxyRaw_succ_y p k hg.1 r
          rw [hstep, h2 r]
      exact hgen q ψ hψ_test
    have hψq_test : IsTest (N : ℝ) P ψq := hψq_props.1
    have hψq_dxy : ∀ r, dxy p q ψ r = dxy p 0 ψq r := hψq_props.2
    -- `dxy p' 0 φ` is `IsTest N P` whenever `φ` is `IsTest N P`
    have hdxy_x_test : ∀ (p' : ℕ) (φ : ℝ × ℝ → ℝ), IsTest (N : ℝ) P φ → IsTest (N : ℝ) P (dxy p' 0 φ) := by
      intro p'
      induction p' with
      | zero =>
        intro φ hφ
        have : dxy 0 0 φ = φ := by funext r; exact dxyRaw_zero_zero φ r
        rwa [this]
      | succ p' ih =>
        intro φ hφ
        have h1 : dxy (p' + 1) 0 φ = dxy p' 0 (fun z => deriv (fun x => φ (x, z.2)) z.1) := by
          funext r; exact dxyRaw_succ_x p' hφ.1 r
        rw [h1]; exact ih _ (isCylTest_deriv_x hφ)
    have hψqp_test : IsTest (N : ℝ) P (dxy p 0 ψq) := hdxy_x_test p ψq hψq_test
    -- Helper: `x`-IBP for constant mode and trig pair mode against ANY `IsTest N P φ`!
    have hibp_x0 : ∀ (p' : ℕ) (φ : ℝ × ℝ → ℝ), IsTest (N : ℝ) P φ → ∀ (y : ℝ),
        (∫ x in (0 : ℝ)..(2 * π * N), dxy p' 0 φ (x, y)) =
          if p' = 0 then ∫ x in (0 : ℝ)..(2 * π * N), φ (x, y) else 0 := by
      intro p'
      induction p' with
      | zero =>
        intro φ _ y; simp only [↓reduceIte]
        refine intervalIntegral.integral_congr fun x _ => dxyRaw_zero_zero φ (x, y)
      | succ p' ih =>
        intro φ hφ y; simp only [Nat.succ_ne_zero, ↓reduceIte]
        have h1 : ∀ x, dxy (p' + 1) 0 φ (x, y) = dxy p' 0 (fun z => deriv (fun t => φ (t, z.2)) z.1) (x, y) :=
          fun x => dxyRaw_succ_x p' hφ.1 (x, y)
        simp_rw [h1]
        rw [ih _ (isCylTest_deriv_x hφ) y]
        split_ifs with hp0
        · have hcd : ContDiff ℝ ∞ (fun t => φ (t, y)) := hφ.1.comp (contDiff_id.prodMk contDiff_const)
          have hper : φ (2 * π * N, y) = φ (0, y) := by have := hφ.2.1 (0, y); simpa using this
          have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 2 * π * N)
            (f := fun t => φ (t, y)) (f' := fun t => deriv (fun s => φ (s, y)) t)
            (fun x _ => (hcd.differentiable (by simp) x).hasDerivAt)
            ((hcd.continuous_deriv (by simp)).intervalIntegrable _ _)
          rw [hftc, hper, sub_self]
        · rfl
    have hibp_xmode : ∀ (k : ℝ) (p' : ℕ) (A B : ℝ) (φ : ℝ × ℝ → ℝ), IsTest (N : ℝ) P φ →
        ∀ (y : ℝ), (∀ x, cos (k * (x + 2 * π * N)) = cos (k * x) ∧ sin (k * (x + 2 * π * N)) = sin (k * x)) →
        (∫ x in (0 : ℝ)..(2 * π * N), (A * cos (k * x) + B * sin (k * x)) * dxy p' 0 φ (x, y)) =
          (-1 : ℝ) ^ p' * ∫ x in (0 : ℝ)..(2 * π * N),
            ((trigDerivPair k p' (A, B)).1 * cos (k * x) + (trigDerivPair k p' (A, B)).2 * sin (k * x)) * φ (x, y) := by
      intro k p'
      induction p' with
      | zero =>
        intro A B φ _ y _
        simp only [pow_zero, one_mul, trigDerivPair]
        refine intervalIntegral.integral_congr fun x _ => congrArg _ (dxyRaw_zero_zero φ (x, y))
      | succ p' ih =>
        intro A B φ hφ y hper_k
        have hφx : IsTest (N : ℝ) P (fun r => deriv (fun x => φ (x, r.2)) r.1) := isCylTest_deriv_x hφ
        have h1 : ∀ x, dxy (p' + 1) 0 φ (x, y) = dxy p' 0 (fun r => deriv (fun t => φ (t, r.2)) r.1) (x, y) :=
          fun x => dxyRaw_succ_x p' hφ.1 (x, y)
        simp_rw [h1]
        rw [ih A B _ hφx y hper_k]
        set P1 : ℝ := (trigDerivPair k p' (A, B)).1
        set P2 : ℝ := (trigDerivPair k p' (A, B)).2
        have hshift : trigDerivPair k (p' + 1) (A, B) = (k * P2, -(k * P1)) := by
          have hgen : ∀ (ii : ℕ) (pr : ℝ × ℝ),
              trigDerivPair k (ii + 1) pr = (k * (trigDerivPair k ii pr).2, -(k * (trigDerivPair k ii pr).1)) := by
            intro ii; induction ii with
            | zero => intro pr; rfl
            | succ ii ih' => intro pr; exact ih' (k * pr.2, -(k * pr.1))
          exact hgen p' (A, B)
        have hibp1 := ibp_per_one (N := (N : ℝ))
          (u := fun x => P1 * cos (k * x) + P2 * sin (k * x))
          (u' := fun x => k * P2 * cos (k * x) + -(k * P1) * sin (k * x))
          (φ := fun x => φ (x, y))
          (fun x => by
            have hc := (hasDerivAt_cos (k * x)).comp x (by simpa using (hasDerivAt_id x).const_mul k)
            have hs := (hasDerivAt_sin (k * x)).comp x (by simpa using (hasDerivAt_id x).const_mul k)
            have hadd := (hc.const_mul P1).add (hs.const_mul P2)
            have heq : P1 * (-sin (k * x) * k) + P2 * (cos (k * x) * k) =
                k * P2 * cos (k * x) + -(k * P1) * sin (k * x) := by ring
            rwa [heq] at hadd)
          (by fun_prop)
          (by have := hper_k 0; simp only [zero_add] at this; rw [this.1, this.2])
          (hφ.1.comp (contDiff_id.prodMk contDiff_const))
          (by have := hφ.2.1 (0, y); simpa using this)
        rw [hibp1, hshift]; ring
    -- Define the `H1D m` modes after `x`-IBP: `a0_p`, `ap n`, `bp n`!
    let a0_p : H1D P.lo P.hi m := if p = 0 then a₀ else 0
    let pairH1D : ∀ (k : ℝ) (ii : ℕ), H1D P.lo P.hi m × H1D P.lo P.hi m → H1D P.lo P.hi m × H1D P.lo P.hi m :=
      fun k ii => Nat.rec id (fun _ prev pr => prev (k • pr.2, -(k • pr.1))) ii
    have hpairH1D_derivRep : ∀ (k : ℝ) (ii : ℕ) (u v : H1D P.lo P.hi m) (y : ℝ), y ∈ P.E →
        H1D.derivRep P.lo P.hi m (pairH1D k ii (u, v)).1 0 y =
          (trigDerivPair k ii (H1D.derivRep P.lo P.hi m u 0 y, H1D.derivRep P.lo P.hi m v 0 y)).1 ∧
        H1D.derivRep P.lo P.hi m (pairH1D k ii (u, v)).2 0 y =
          (trigDerivPair k ii (H1D.derivRep P.lo P.hi m u 0 y, H1D.derivRep P.lo P.hi m v 0 y)).2 := by
      intro k ii; induction ii with
      | zero => intro _ _ _ _; exact ⟨rfl, rfl⟩
      | succ ii ih =>
        intro u v y hy
        have hneg : -(k • u) = (-k) • u := by simp
        have h1 := ih (k • v) (-(k • u)) y hy
        rw [H1D.derivRep_smul_pt hlo m k v hm hy, hneg, H1D.derivRep_smul_pt hlo m (-k) u hm hy] at h1
        simpa [pairH1D, trigDerivPair, neg_mul] using h1
    have hpairH1D_derivL2 : ∀ (k : ℝ) (ii : ℕ) (u v : H1D P.lo P.hi m),
        ((H1D.derivL2CLM hlo hlt m q (pairH1D k ii (u, v)).1 : L2E P.lo P.hi) : ℝ → ℝ) =ᵐ[volume.restrict P.E]
          (fun y => (trigDerivPair k ii ((H1D.derivL2CLM hlo hlt m q u : ℝ → ℝ) y,
            (H1D.derivL2CLM hlo hlt m q v : ℝ → ℝ) y)).1) ∧
        ((H1D.derivL2CLM hlo hlt m q (pairH1D k ii (u, v)).2 : L2E P.lo P.hi) : ℝ → ℝ) =ᵐ[volume.restrict P.E]
          (fun y => (trigDerivPair k ii ((H1D.derivL2CLM hlo hlt m q u : ℝ → ℝ) y,
            (H1D.derivL2CLM hlo hlt m q v : ℝ → ℝ) y)).2) := by
      intro k ii; induction ii with
      | zero => intro _ _; exact ⟨EventuallyEq.rfl, EventuallyEq.rfl⟩
      | succ ii ih =>
        intro u v
        have h1 := ih (k • v) (-(k • u))
        have hsm1 : ((H1D.derivL2CLM hlo hlt m q (k • v) : L2E P.lo P.hi) : ℝ → ℝ) =ᵐ[volume.restrict P.E]
            fun y => k * (H1D.derivL2CLM hlo hlt m q v : ℝ → ℝ) y := by
          rw [map_smul]; filter_upwards [Lp.coeFn_smul k (H1D.derivL2CLM hlo hlt m q v)] with y hy
          rw [hy, Pi.smul_apply, smul_eq_mul]
        have hsm2 : ((H1D.derivL2CLM hlo hlt m q (-(k • u)) : L2E P.lo P.hi) : ℝ → ℝ) =ᵐ[volume.restrict P.E]
            fun y => -(k * (H1D.derivL2CLM hlo hlt m q u : ℝ → ℝ) y) := by
          rw [map_neg, map_smul]
          filter_upwards [Lp.coeFn_neg (k • H1D.derivL2CLM hlo hlt m q u),
            Lp.coeFn_smul k (H1D.derivL2CLM hlo hlt m q u)] with y hn hs
          rw [hn, Pi.neg_apply, hs, Pi.smul_apply, smul_eq_mul]
        constructor
        · filter_upwards [h1.1, hsm1, hsm2] with y hy h1' h2'; simp only [pairH1D, trigDerivPair, hy, h1', h2']
        · filter_upwards [h1.2, hsm1, hsm2] with y hy h1' h2'; simp only [pairH1D, trigDerivPair, hy, h1', h2']
    let ap : ℕ → H1D P.lo P.hi m := fun n => (pairH1D ((n : ℝ) / N) p (a n, b n)).1
    let bp : ℕ → H1D P.lo P.hi m := fun n => (pairH1D ((n : ℝ) / N) p (a n, b n)).2
    let Fp : ℝ × ℝ → ℝ := trigSumH1D N M m a0_p ap bp
    have hFp_cont : ContinuousOn Fp (univ ×ˢ P.E) := trigSumH1D_continuousOn hP hm a0_p ap bp
    -- Step A (`x`-IBP first): `∫ f * dxy p q ψ = (-1)^p * ∫ Fp * ψq`!
    have hstepA : (∫ r, f r * dxy p q ψ r ∂(cylMeasure (N : ℝ) P)) =
        (-1 : ℝ) ^ p * ∫ r, Fp r * ψq r ∂(cylMeasure (N : ℝ) P) := by
      have hintL : Integrable (fun r => f r * dxy p 0 ψq r) (cylMeasure (N : ℝ) P) :=
        hcont_int _ (hf_cont.mul hψqp_test.1.continuous.continuousOn)
      have hintR : Integrable (fun r => Fp r * ψq r) (cylMeasure (N : ℝ) P) :=
        hcont_int _ (hFp_cont.mul hψq_test.1.continuous.continuousOn)
      have hcongr_L : (fun r => f r * dxy p q ψ r) = fun r => f r * dxy p 0 ψq r := by
        funext r; rw [hψq_dxy r]
      rw [hcongr_L]
      unfold cylMeasure at hintL hintR ⊢
      rw [MeasureTheory.integral_prod_symm _ hintL, MeasureTheory.integral_prod_symm _ hintR, ← integral_const_mul]
      refine setIntegral_congr_fun (measurableSet_symE hlo) fun y hy => ?_
      rw [← intervalIntegral.integral_of_le h2piN, ← intervalIntegral.integral_of_le h2piN]
      have hL_eq : (fun x => f (x, y) * dxy p 0 ψq (x, y)) =
          fun x => H1D.derivRep P.lo P.hi m a₀ 0 y * dxy p 0 ψq (x, y) +
            ∑ n ∈ Finset.Icc 1 M,
              (H1D.derivRep P.lo P.hi m (a n) 0 y * cos ((n : ℝ) * x / N) +
               H1D.derivRep P.lo P.hi m (b n) 0 y * sin ((n : ℝ) * x / N)) * dxy p 0 ψq (x, y) := by
        funext x; dsimp only [f, trigSumH1D]; rw [add_mul, Finset.sum_mul]
      have hR_eq : (fun x => Fp (x, y) * ψq (x, y)) =
          fun x => H1D.derivRep P.lo P.hi m a0_p 0 y * ψq (x, y) +
            ∑ n ∈ Finset.Icc 1 M,
              (H1D.derivRep P.lo P.hi m (ap n) 0 y * cos ((n : ℝ) * x / N) +
               H1D.derivRep P.lo P.hi m (bp n) 0 y * sin ((n : ℝ) * x / N)) * ψq (x, y) := by
        funext x; dsimp only [Fp, trigSumH1D]; rw [add_mul, Finset.sum_mul]
      have hc1 : Continuous (fun x => dxy p 0 ψq (x, y)) := hψqp_test.1.continuous.comp (continuous_id.prodMk continuous_const)
      have hc2 : Continuous (fun x => ψq (x, y)) := hψq_test.1.continuous.comp (continuous_id.prodMk continuous_const)
      have hct1 : ∀ n ∈ Finset.Icc 1 M, Continuous (fun x =>
          (H1D.derivRep P.lo P.hi m (a n) 0 y * cos ((n : ℝ) * x / N) +
           H1D.derivRep P.lo P.hi m (b n) 0 y * sin ((n : ℝ) * x / N)) * dxy p 0 ψq (x, y)) := fun n _ =>
        ((continuous_const.mul (by fun_prop)).add (continuous_const.mul (by fun_prop))).mul hc1
      have hct2 : ∀ n ∈ Finset.Icc 1 M, Continuous (fun x =>
          (H1D.derivRep P.lo P.hi m (ap n) 0 y * cos ((n : ℝ) * x / N) +
           H1D.derivRep P.lo P.hi m (bp n) 0 y * sin ((n : ℝ) * x / N)) * ψq (x, y)) := fun n _ =>
        ((continuous_const.mul (by fun_prop)).add (continuous_const.mul (by fun_prop))).mul hc2
      rw [hL_eq, hR_eq,
          intervalIntegral.integral_add ((hc1.const_mul _).intervalIntegrable _ _)
            ((continuous_sum_ela _ _ hct1).intervalIntegrable _ _),
          intervalIntegral.integral_add ((hc2.const_mul _).intervalIntegrable _ _)
            ((continuous_sum_ela _ _ hct2).intervalIntegrable _ _),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          intervalIntegral_finset_sum_ela _ _ (fun n hn => (hct1 n hn).intervalIntegrable _ _),
          intervalIntegral_finset_sum_ela _ _ (fun n hn => (hct2 n hn).intervalIntegrable _ _),
          hibp_x0 p ψq hψq_test y, mul_add, Finset.mul_sum]
      congr 1
      · by_cases hp0 : p = 0
        · subst hp0; simp [a0_p]
        · have hz0 : H1D.derivRep P.lo P.hi m (0 : H1D P.lo P.hi m) 0 y = 0 := by
            have := H1D.derivRep_smul_pt hlo m 0 (0 : H1D P.lo P.hi m) hm hy; simpa using this
          simp [a0_p, hp0, hz0]
      · refine Finset.sum_congr rfl fun n _ => ?_
        have hper_n : ∀ x, cos (((n : ℝ) / N) * (x + 2 * π * N)) = cos (((n : ℝ) / N) * x) ∧
            sin (((n : ℝ) / N) * (x + 2 * π * N)) = sin (((n : ℝ) / N) * x) := fun x => by
          have harg : ((n : ℝ) / N) * (x + 2 * π * N) = ((n : ℝ) / N) * x + (n : ℝ) * (2 * π) := by
            field_simp [hNpos.ne']
          rw [harg, Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi]; exact ⟨rfl, rfl⟩
        have hmode := hibp_xmode ((n : ℝ) / N) p
          (H1D.derivRep P.lo P.hi m (a n) 0 y) (H1D.derivRep P.lo P.hi m (b n) 0 y) ψq hψq_test y hper_n
        have hp_eq := hpairH1D_derivRep ((n : ℝ) / N) p (a n) (b n) y hy
        dsimp only [ap, bp]
        rw [hp_eq.1, hp_eq.2]
        simpa only [div_mul_eq_mul_div] using hmode
    -- Step B (`y`-IBP second): `∫ Fp * ψq = (-1)^q * ∫ G * ψ`!
    let g₀q : ℝ → ℝ := (H1D.derivL2CLM hlo hlt m q a₀ : L2E P.lo P.hi)
    let gaq : ℕ → ℝ → ℝ := fun n => (H1D.derivL2CLM hlo hlt m q (a n) : L2E P.lo P.hi)
    let gbq : ℕ → ℝ → ℝ := fun n => (H1D.derivL2CLM hlo hlt m q (b n) : L2E P.lo P.hi)
    set G : ℝ × ℝ → ℝ := fun r =>
      (if p = 0 then g₀q r.2 else 0) +
        ∑ n ∈ Finset.Icc 1 M,
          ((trigDerivPair ((n : ℝ) / N) p (gaq n r.2, gbq n r.2)).1 * cos ((n : ℝ) * r.1 / N) +
           (trigDerivPair ((n : ℝ) / N) p (gaq n r.2, gbq n r.2)).2 * sin ((n : ℝ) * r.1 / N))
    have hG_mem : MemLp G 2 (cylMeasure (N : ℝ) P) := by
      have hsep : ∀ (v : L2E P.lo P.hi) (w : ℝ → ℝ), Continuous w → (∀ x, |w x| ≤ 1) →
          MemLp (fun r : ℝ × ℝ => (v : ℝ → ℝ) r.2 * w r.1) 2 (cylMeasure (N : ℝ) P) := by
        intro v w hw hw1
        have hv_prod : MemLp (fun r : ℝ × ℝ => (v : ℝ → ℝ) r.2) 2 (cylMeasure (N : ℝ) P) := by
          unfold cylMeasure
          have h1 : Integrable (fun r : ℝ × ℝ => (1 : ℝ) * (v : ℝ → ℝ) r.2 ^ 2)
              ((volume.restrict (Ioc (0 : ℝ) (2 * π * N))).prod (volume.restrict (symE P.lo P.hi))) :=
            (integrable_const (1 : ℝ)).mul_prod (Lp.memLp v).integrable_sq
          exact (memLp_two_iff_integrable_sq
            ((Lp.memLp v).aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)).2 (by simpa using h1)
        refine hv_prod.norm.mono' (hv_prod.aestronglyMeasurable.mul (hw.comp continuous_fst).aestronglyMeasurable) ?_
        filter_upwards with r
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
        exact (mul_le_mul_of_nonneg_left (hw1 r.1) (abs_nonneg _)).trans_eq (mul_one _)
      have h0_mem : MemLp (fun r : ℝ × ℝ => if p = 0 then g₀q r.2 else 0) 2 (cylMeasure (N : ℝ) P) := by
        split_ifs
        · simpa using hsep (H1D.derivL2CLM hlo hlt m q a₀) (fun _ => 1) continuous_const (fun _ => by norm_num)
        · exact memLp_const 0
      have hsum_mem : MemLp (fun r : ℝ × ℝ => ∑ n ∈ Finset.Icc 1 M,
          ((trigDerivPair ((n : ℝ) / N) p (gaq n r.2, gbq n r.2)).1 * cos ((n : ℝ) * r.1 / N) +
           (trigDerivPair ((n : ℝ) / N) p (gaq n r.2, gbq n r.2)).2 * sin ((n : ℝ) * r.1 / N))) 2 (cylMeasure (N : ℝ) P) := by
        have hgen : ∀ s : Finset ℕ, MemLp (fun r : ℝ × ℝ => ∑ n ∈ s,
            ((trigDerivPair ((n : ℝ) / N) p (gaq n r.2, gbq n r.2)).1 * cos ((n : ℝ) * r.1 / N) +
             (trigDerivPair ((n : ℝ) / N) p (gaq n r.2, gbq n r.2)).2 * sin ((n : ℝ) * r.1 / N))) 2 (cylMeasure (N : ℝ) P) := by
          intro s; induction s using Finset.cons_induction with
          | empty => simp
          | cons n s hn ih =>
            have hterm : MemLp (fun r : ℝ × ℝ =>
                (trigDerivPair ((n : ℝ) / N) p (gaq n r.2, gbq n r.2)).1 * cos ((n : ℝ) * r.1 / N) +
                (trigDerivPair ((n : ℝ) / N) p (gaq n r.2, gbq n r.2)).2 * sin ((n : ℝ) * r.1 / N)) 2 (cylMeasure (N : ℝ) P) := by
              have h1 := (hsep (H1D.derivL2CLM hlo hlt m q (ap n)) (fun x => cos ((n : ℝ) * x / N)) (by fun_prop) (fun _ => abs_cos_le_one _)).add
                (hsep (H1D.derivL2CLM hlo hlt m q (bp n)) (fun x => sin ((n : ℝ) * x / N)) (by fun_prop) (fun _ => abs_sin_le_one _))
              refine h1.ae_eq ?_
              have hpL := hpairH1D_derivL2 ((n : ℝ) / N) p (a n) (b n)
              filter_upwards [Measure.quasiMeasurePreserving_snd.ae hpL.1, Measure.quasiMeasurePreserving_snd.ae hpL.2] with r h1' h2'
              dsimp only [Pi.add_apply, ap, bp, gaq, gbq]; rw [h1', h2']
            exact (hterm.add ih).ae_eq (Eventually.of_forall fun r => by dsimp only [Pi.add_apply]; rw [Finset.sum_cons])
        exact hgen (Finset.Icc 1 M)
      exact h0_mem.add hsum_mem
    have hψ_mem : MemLp ψ 2 (cylMeasure (N : ℝ) P) := by
      obtain ⟨K, hK⟩ := (isCompact_Icc.prod (isCompact_symE hlo)).exists_bound_of_continuousOn hψ_test.1.continuous.continuousOn
      refine MemLp.of_bound hψ_test.1.continuous.aestronglyMeasurable K ?_
      have hcyl_eq : cylMeasure (N : ℝ) P = volume.restrict (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE P.lo P.hi) := by
        unfold cylMeasure; rw [Measure.prod_restrict, ← Measure.volume_eq_prod]; rfl
      have hmem : ∀ᵐ r ∂(cylMeasure (N : ℝ) P), r ∈ Icc (0 : ℝ) (2 * π * N) ×ˢ P.E := by
        rw [hcyl_eq, ae_restrict_iff' (measurableSet_Ioc.prod (measurableSet_symE hlo))]
        exact Eventually.of_forall fun r hr => ⟨Ioc_subset_Icc_self hr.1, hr.2⟩
      filter_upwards [hmem] with r hr; exact hK r hr
    have hIBP_tot : (∫ r, f r * dxy p q ψ r ∂(cylMeasure (N : ℝ) P)) =
        (-1 : ℝ) ^ (p + q) * ∫ r, G r * ψ r ∂(cylMeasure (N : ℝ) P) := by
      rw [hstepA, pow_add, mul_assoc]
      congr 1
      have hintL : Integrable (fun r => Fp r * ψq r) (cylMeasure (N : ℝ) P) :=
        hcont_int _ (hFp_cont.mul hψq_test.1.continuous.continuousOn)
      have hintR : Integrable (fun r => G r * ψ r) (cylMeasure (N : ℝ) P) := hG_mem.integrable_mul hψ_mem
      unfold cylMeasure at hintL hintR ⊢
      rw [MeasureTheory.integral_prod _ hintL, MeasureTheory.integral_prod _ hintR, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioc fun x _ => ?_
      have htx : IsTest1D P.lo P.hi (fun y => ψ (x, y)) := by
        obtain ⟨hcd, _, δ, hδ, hsupp⟩ := hψ_test
        exact ⟨hcd.comp (contDiff_const.prodMk contDiff_id), δ, hδ, fun y hy => hsupp (x, y) hy⟩
      have hψ_bdd : ∃ K : ℝ, 0 ≤ K ∧ ∀ y ∈ P.E, |ψ (x, y)| ≤ K := by
        obtain ⟨K, hK⟩ := (isCompact_symE hlo).exists_bound_of_continuousOn
          (hψ_test.1.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
        exact ⟨max K 0, le_max_right _ _, fun y hy => (show |ψ (x, y)| ≤ K by simpa [Real.norm_eq_abs] using hK y hy).trans (le_max_left _ _)⟩
      obtain ⟨Kx, _, hKx⟩ := hψ_bdd
      have hibp_u : ∀ (u : H1D P.lo P.hi m) (c0 : ℝ),
          IntegrableOn (fun y => H1D.derivRep P.lo P.hi m u 0 y * c0 * ψq (x, y)) P.E volume ∧
          IntegrableOn (fun y => (H1D.derivL2CLM hlo hlt m q u : ℝ → ℝ) y * c0 * ψ (x, y)) P.E volume ∧
          (∫ y in P.E, H1D.derivRep P.lo P.hi m u 0 y * c0 * ψq (x, y)) =
            (-1 : ℝ) ^ q * ∫ y in P.E, (H1D.derivL2CLM hlo hlt m q u : ℝ → ℝ) y * c0 * ψ (x, y) := by
        intro u c0
        have hint1 : IntegrableOn (fun y => H1D.derivRep P.lo P.hi m u 0 y * c0 * ψq (x, y)) P.E volume :=
          (((H1D.derivRep_continuousOn hlo hlt m u 0 hm).mul continuousOn_const).mul
            (hψq_test.1.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn).integrableOn_compact (isCompact_symE hlo)
        have hint2 : IntegrableOn (fun y => (H1D.derivL2CLM hlo hlt m q u : ℝ → ℝ) y * c0 * ψ (x, y)) P.E volume := by
          refine ((((Lp.memLp (H1D.derivL2CLM hlo hlt m q u)).integrable one_le_two).norm).const_mul (|c0| * Kx)).mono'
            (((Lp.memLp _).aestronglyMeasurable.mul aestronglyMeasurable_const).mul
              (hψ_test.1.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable) ?_
          filter_upwards [ae_restrict_mem (measurableSet_symE hlo)] with y hy
          rw [Real.norm_eq_abs, abs_mul, abs_mul]
          calc |(H1D.derivL2CLM hlo hlt m q u : ℝ → ℝ) y| * |c0| * |ψ (x, y)|
              ≤ |(H1D.derivL2CLM hlo hlt m q u : ℝ → ℝ) y| * |c0| * Kx :=
                mul_le_mul_of_nonneg_left (hKx y hy) (by positivity)
            _ = |c0| * Kx * |(H1D.derivL2CLM hlo hlt m q u : ℝ → ℝ) y| := by ring
        refine ⟨hint1, hint2, ?_⟩
        have h1 : (fun y => H1D.derivRep P.lo P.hi m u 0 y * c0 * ψq (x, y)) =
            fun y => c0 * (H1D.derivRep P.lo P.hi m u 0 y * iteratedDeriv q (fun t => ψ (x, t)) y) := by
          funext y; dsimp only [ψq]; ring
        have h2 : (fun y => (H1D.derivL2CLM hlo hlt m q u : ℝ → ℝ) y * c0 * ψ (x, y)) =
            fun y => c0 * ((H1D.derivL2CLM hlo hlt m q u : ℝ → ℝ) y * ψ (x, y)) := by funext y; ring
        rw [h1, h2, integral_const_mul, integral_const_mul]
        have hE_ibp := H1D.ibp hlo hlt m u q (by omega) htx
        change c0 * ∫ y in symE P.lo P.hi, H1D.derivRep P.lo P.hi m u 0 y * iteratedDeriv q (fun t => ψ (x, t)) y = _
        rw [hE_ibp]
        have hae : (∫ y in symE P.lo P.hi, H1D.derivRep P.lo P.hi m u q y * ψ (x, y)) =
            ∫ y in P.E, (H1D.derivL2CLM hlo hlt m q u : ℝ → ℝ) y * ψ (x, y) := by
          refine integral_congr_ae ?_
          filter_upwards [H1D.derivL2CLM_coeFn hlo hlt m q (by omega) u] with y hy; rw [hy]
        rw [hae]; ring
      -- Rewrite `G (x, y) * ψ (x, y)` a.e. in terms of `H1D.derivL2CLM q (a0_p, ap n, bp n)`!
      have hG_ae : (fun y => G (x, y) * ψ (x, y)) =ᵐ[volume.restrict P.E]
          fun y => (H1D.derivL2CLM hlo hlt m q a0_p : ℝ → ℝ) y * 1 * ψ (x, y) +
            ∑ n ∈ Finset.Icc 1 M,
              ((H1D.derivL2CLM hlo hlt m q (ap n) : ℝ → ℝ) y * cos ((n : ℝ) * x / N) * ψ (x, y) +
               (H1D.derivL2CLM hlo hlt m q (bp n) : ℝ → ℝ) y * sin ((n : ℝ) * x / N) * ψ (x, y)) := by
        have h0_ae : (fun y => (if p = 0 then g₀q y else 0)) =ᵐ[volume.restrict P.E]
            (H1D.derivL2CLM hlo hlt m q a0_p : ℝ → ℝ) := by
          by_cases hp0 : p = 0
          · subst hp0; simp [a0_p, g₀q]
          · simp only [a0_p, hp0, ↓reduceIte, map_zero]
            filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict (symE P.lo P.hi))] with y hy; rw [hy]; rfl
        have hsum_ae : ∀ s : Finset ℕ,
            (fun y => ∑ n ∈ s, ((trigDerivPair ((n : ℝ) / N) p (gaq n y, gbq n y)).1 * cos ((n : ℝ) * x / N) +
              (trigDerivPair ((n : ℝ) / N) p (gaq n y, gbq n y)).2 * sin ((n : ℝ) * x / N))) =ᵐ[volume.restrict P.E]
            (fun y => ∑ n ∈ s, ((H1D.derivL2CLM hlo hlt m q (ap n) : ℝ → ℝ) y * cos ((n : ℝ) * x / N) +
              (H1D.derivL2CLM hlo hlt m q (bp n) : ℝ → ℝ) y * sin ((n : ℝ) * x / N))) := by
          intro s; induction s using Finset.cons_induction with
          | empty => exact EventuallyEq.rfl
          | cons n s hn ih =>
            have hpL := hpairH1D_derivL2 ((n : ℝ) / N) p (a n) (b n)
            filter_upwards [hpL.1, hpL.2, ih] with y h1 h2 hs
            simp only [Finset.sum_cons]; dsimp only [ap, bp, gaq, gbq] at h1 h2 ⊢; rw [h1, h2, hs]
        filter_upwards [h0_ae, hsum_ae (Finset.Icc 1 M)] with y h0 hs
        dsimp only [G]; rw [h0, hs, add_mul, Finset.sum_mul, mul_one]
        congr 1; refine Finset.sum_congr rfl fun n _ => by ring
      rw [integral_congr_ae hG_ae]
      have hL_eq : (fun y => Fp (x, y) * ψq (x, y)) =
          fun y => H1D.derivRep P.lo P.hi m a0_p 0 y * 1 * ψq (x, y) +
            ∑ n ∈ Finset.Icc 1 M,
              (H1D.derivRep P.lo P.hi m (ap n) 0 y * cos ((n : ℝ) * x / N) * ψq (x, y) +
               H1D.derivRep P.lo P.hi m (bp n) 0 y * sin ((n : ℝ) * x / N) * ψq (x, y)) := by
        funext y; dsimp only [Fp, trigSumH1D]; rw [add_mul, Finset.sum_mul, mul_one]
        congr 1; refine Finset.sum_congr rfl fun n _ => by ring
      have hintL_t : ∀ n ∈ Finset.Icc 1 M, IntegrableOn (fun y =>
          H1D.derivRep P.lo P.hi m (ap n) 0 y * cos ((n : ℝ) * x / N) * ψq (x, y) +
          H1D.derivRep P.lo P.hi m (bp n) 0 y * sin ((n : ℝ) * x / N) * ψq (x, y)) P.E volume := fun n _ =>
        (hibp_u (ap n) _).1.add (hibp_u (bp n) _).1
      have hintR_t : ∀ n ∈ Finset.Icc 1 M, IntegrableOn (fun y =>
          (H1D.derivL2CLM hlo hlt m q (ap n) : ℝ → ℝ) y * cos ((n : ℝ) * x / N) * ψ (x, y) +
          (H1D.derivL2CLM hlo hlt m q (bp n) : ℝ → ℝ) y * sin ((n : ℝ) * x / N) * ψ (x, y)) P.E volume := fun n _ =>
        (hibp_u (ap n) _).2.1.add (hibp_u (bp n) _).2.1
      rw [hL_eq,
          integral_add (hibp_u a0_p 1).1 (integrable_finset_sum_ela _ _ hintL_t),
          integral_add (hibp_u a0_p 1).2.1 (integrable_finset_sum_ela _ _ hintR_t),
          integral_finset_sum_ela _ _ hintL_t,
          integral_finset_sum_ela _ _ hintR_t,
          (hibp_u a0_p 1).2.2, mul_add, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [integral_add (hibp_u (ap n) _).1 (hibp_u (bp n) _).1,
          integral_add (hibp_u (ap n) _).2.1 (hibp_u (bp n) _).2.1,
          (hibp_u (ap n) _).2.2, (hibp_u (bp n) _).2.2]; ring
    -- Finally bound `|∫ G * ψ| ≤ √(∫ G²) * √(∫ ψ²) ≤ √(∫ G²) ≤ (3/2)^m * C_d * √S_tot`!
    have hCS : |∫ r, G r * ψ r ∂(cylMeasure (N : ℝ) P)| ≤ √(∫ r, G r ^ 2 ∂(cylMeasure (N : ℝ) P)) := by
      have h1 := abs_real_inner_le_norm (hG_mem.toLp G) (hψ_mem.toLp ψ)
      have hG_n : ‖hG_mem.toLp G‖ = √(∫ r, G r ^ 2 ∂(cylMeasure (N : ℝ) P)) := by
        have hsq : ‖hG_mem.toLp G‖ ^ 2 = ∫ r, G r ^ 2 ∂(cylMeasure (N : ℝ) P) := by
          rw [← real_inner_self_eq_norm_sq, L2.inner_def]
          refine integral_congr_ae ?_
          filter_upwards [hG_mem.coeFn_toLp] with r hr; rw [hr]; show G r * G r = G r ^ 2; ring
        rw [← hsq, sqrt_sq (norm_nonneg _)]
      have hψ_n : ‖hψ_mem.toLp ψ‖ ≤ 1 := by
        have hsq : ‖hψ_mem.toLp ψ‖ ^ 2 = ∫ r, ψ r ^ 2 ∂(cylMeasure (N : ℝ) P) := by
          rw [← real_inner_self_eq_norm_sq, L2.inner_def]
          refine integral_congr_ae ?_
          filter_upwards [hψ_mem.coeFn_toLp] with r hr; rw [hr]; show ψ r * ψ r = ψ r ^ 2; ring
        have : ‖hψ_mem.toLp ψ‖ ^ 2 ≤ 1 ^ 2 := by rw [one_pow, hsq]; exact hψ_L2
        exact (sq_le_sq₀ (norm_nonneg _) zero_le_one).1 this
      have hip_eq : ⟪hG_mem.toLp G, hψ_mem.toLp ψ⟫ = ∫ r, G r * ψ r ∂(cylMeasure (N : ℝ) P) := by
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [hG_mem.coeFn_toLp, hψ_mem.coeFn_toLp] with r h1 h2
        rw [h1, h2]; show ψ r * G r = G r * ψ r; ring
      rw [← hip_eq]
      exact h1.trans (by rw [hG_n]; exact mul_le_of_le_one_right (sqrt_nonneg _) hψ_n)
    -- Compute `∫ G² ∂(cylMeasure N P)` by Fubini + `TrigOrtho`!
    have hG_sq : (∫ r, G r ^ 2 ∂(cylMeasure (N : ℝ) P)) ≤ ((3 / 2 : ℝ) ^ m * C_d) ^ 2 * S_tot := by
      have hsq_int : Integrable (fun r => G r ^ 2) (cylMeasure (N : ℝ) P) := hG_mem.integrable_sq
      unfold cylMeasure at hsq_int ⊢
      rw [MeasureTheory.integral_prod_symm _ hsq_int]
      have hinner : ∀ y ∈ P.E,
          (∫ x in Ioc (0 : ℝ) (2 * π * N), G (x, y) ^ 2) =
            (2 * π * (N : ℝ)) * (if p = 0 then g₀q y else 0) ^ 2 +
            (π * (N : ℝ)) * ∑ n ∈ Finset.Icc 1 M,
              ((n : ℝ) / N) ^ (2 * p) * (gaq n y ^ 2 + gbq n y ^ 2) := by
        intro y _
        rw [← intervalIntegral.integral_of_le h2piN]
        -- Expand `(c₀ + Σ_n (A_n cos + B_n sin))²` via `integral_sq_trigSum` + cross terms = 0!
        set c₀ : ℝ := if p = 0 then g₀q y else 0
        set An : ℕ → ℝ := fun n => (trigDerivPair ((n : ℝ) / N) p (gaq n y, gbq n y)).1
        set Bn : ℕ → ℝ := fun n => (trigDerivPair ((n : ℝ) / N) p (gaq n y, gbq n y)).2
        have hexp : (fun x => G (x, y) ^ 2) =
            fun x => c₀ ^ 2 + 2 * c₀ * (∑ n ∈ Finset.Icc 1 M, (An n * cos ((n : ℝ) * x / N) + Bn n * sin ((n : ℝ) * x / N))) +
              (∑ n ∈ Finset.Icc 1 M, (An n * cos ((n : ℝ) * x / N) + Bn n * sin ((n : ℝ) * x / N))) ^ 2 := by
          funext x; dsimp only [G, c₀, An, Bn]; ring
        have hcross0 : (∫ x in (0 : ℝ)..(2 * π * N),
            ∑ n ∈ Finset.Icc 1 M, (An n * cos ((n : ℝ) * x / N) + Bn n * sin ((n : ℝ) * x / N))) = 0 := by
          rw [intervalIntegral_finset_sum_ela _ _ (fun n _ => (by fun_prop : Continuous fun x => _).intervalIntegrable _ _)]
          refine Finset.sum_eq_zero fun n hn => ?_
          have hcos0 : (∫ x in (0 : ℝ)..(2 * π * N), cos ((n : ℝ) * x / N)) = 0 := by
            have hn1 := (Finset.mem_Icc.1 hn).1
            simpa using integral_cos_int_div N hN (n : ℤ) (by omega)
          have hsin0 : (∫ x in (0 : ℝ)..(2 * π * N), sin ((n : ℝ) * x / N)) = 0 := by
            simpa using integral_sin_int_div N hN (n : ℤ)
          rw [intervalIntegral.integral_add ((by fun_prop : Continuous fun x => _).intervalIntegrable _ _)
              ((by fun_prop : Continuous fun x => _).intervalIntegrable _ _),
              intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
              hcos0, hsin0, mul_zero, mul_zero, add_zero]
        have hsum_c : Continuous (fun x => ∑ n ∈ Finset.Icc 1 M, (An n * cos ((n : ℝ) * x / N) + Bn n * sin ((n : ℝ) * x / N))) :=
          continuous_sum_ela (Finset.Icc 1 M) (fun n x => An n * cos ((n : ℝ) * x / N) + Bn n * sin ((n : ℝ) * x / N))
            fun n _ => (continuous_const.mul (by fun_prop)).add (continuous_const.mul (by fun_prop))
        have hsum_sq_c : Continuous (fun x => (∑ n ∈ Finset.Icc 1 M, (An n * cos ((n : ℝ) * x / N) + Bn n * sin ((n : ℝ) * x / N))) ^ 2) :=
          hsum_c.pow 2
        rw [hexp,
            intervalIntegral.integral_add
              ((intervalIntegrable_const).add ((hsum_c.const_mul _).intervalIntegrable _ _))
              (hsum_sq_c.intervalIntegrable _ _),
            intervalIntegral.integral_add intervalIntegrable_const
              ((hsum_c.const_mul _).intervalIntegrable _ _),
            intervalIntegral.integral_const, smul_eq_mul, sub_zero,
            intervalIntegral.integral_const_mul, hcross0, mul_zero, add_zero,
            integral_sq_trigSum N hN (Finset.Icc 1 M) (fun n hn => (Finset.mem_Icc.1 hn).1) An Bn]
        congr 1; congr 1
        refine Finset.sum_congr rfl fun n _ => ?_
        exact trigDerivPair_norm_sq ((n : ℝ) / N) p (gaq n y) (gbq n y)
      have hinner' : ∀ y ∈ symE P.lo P.hi,
          (∫ x in Ioc (0 : ℝ) (2 * π * N), G (x, y) ^ 2) =
            (2 * π * (N : ℝ)) * (if p = 0 then g₀q y else 0) ^ 2 +
            (π * (N : ℝ)) * ∑ n ∈ Finset.Icc 1 M,
              ((n : ℝ) / N) ^ (2 * p) * (gaq n y ^ 2 + gbq n y ^ 2) := hinner
      change (∫ y in symE P.lo P.hi, ∫ x in Ioc (0 : ℝ) (2 * π * N), G (x, y) ^ 2) ≤ _
      rw [setIntegral_congr_fun (measurableSet_symE hlo) hinner']
      have h0_int : IntegrableOn (fun y => (2 * π * (N : ℝ)) * (if p = 0 then g₀q y else 0) ^ 2) (symE P.lo P.hi) volume := by
        split_ifs
        · exact (Lp.memLp (H1D.derivL2CLM hlo hlt m q a₀)).integrable_sq.const_mul _
        · simp
      have hterm_int : ∀ n ∈ Finset.Icc 1 M, IntegrableOn (fun y =>
          ((n : ℝ) / N) ^ (2 * p) * (gaq n y ^ 2 + gbq n y ^ 2)) (symE P.lo P.hi) volume := fun n _ =>
        ((Lp.memLp (H1D.derivL2CLM hlo hlt m q (a n))).integrable_sq.add
         (Lp.memLp (H1D.derivL2CLM hlo hlt m q (b n))).integrable_sq).const_mul _
      rw [integral_add h0_int ((integrable_finset_sum_ela _ _ hterm_int).const_mul _),
          integral_const_mul, integral_const_mul, integral_finset_sum_ela _ _ hterm_int]
      have hL2_sq : ∀ (v : L2E P.lo P.hi), (∫ y in P.E, (v : ℝ → ℝ) y ^ 2) = ‖v‖ ^ 2 := fun v => by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        refine integral_congr_ae (Eventually.of_forall fun y => by show (v : ℝ → ℝ) y ^ 2 = (v : ℝ → ℝ) y * (v : ℝ → ℝ) y; ring)
      have h0_bd : (∫ y in P.E, (if p = 0 then g₀q y else 0) ^ 2) ≤ ((3 / 2 : ℝ) ^ m * C_d) ^ 2 * ‖a₀‖ ^ 2 := by
        split_ifs
        · rw [hL2_sq]
          have h1 : ‖H1D.derivL2CLM hlo hlt m q a₀‖ ≤ (3 / 2 : ℝ) ^ m * C_d * ‖a₀‖ := by
            have hge1 : (1 : ℝ) ≤ (3 / 2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
            have hnn : 0 ≤ C_d * ‖a₀‖ := by positivity
            calc ‖H1D.derivL2CLM hlo hlt m q a₀‖ ≤ C_d * ‖a₀‖ := hderiv_op q (by omega) a₀
              _ = 1 * (C_d * ‖a₀‖) := (one_mul _).symm
              _ ≤ (3 / 2 : ℝ) ^ m * (C_d * ‖a₀‖) := mul_le_mul_of_nonneg_right hge1 hnn
              _ = (3 / 2 : ℝ) ^ m * C_d * ‖a₀‖ := by ring
          calc ‖H1D.derivL2CLM hlo hlt m q a₀‖ ^ 2 ≤ ((3 / 2 : ℝ) ^ m * C_d * ‖a₀‖) ^ 2 :=
                pow_le_pow_left₀ (norm_nonneg _) h1 2
            _ = ((3 / 2 : ℝ) ^ m * C_d) ^ 2 * ‖a₀‖ ^ 2 := by ring
        · simp; positivity
      have hn_bd : ∀ n ∈ Finset.Icc 1 M,
          (∫ y in P.E, ((n : ℝ) / N) ^ (2 * p) * (gaq n y ^ 2 + gbq n y ^ 2)) ≤
            ((3 / 2 : ℝ) ^ m * C_d) ^ 2 * (‖a n‖ ^ 2 + ‖b n‖ ^ 2) := fun n hn => by
        rw [integral_const_mul]
        have hint_a : IntegrableOn (fun y => gaq n y ^ 2) P.E volume :=
          (Lp.memLp (H1D.derivL2CLM hlo hlt m q (a n))).integrable_sq
        have hint_b : IntegrableOn (fun y => gbq n y ^ 2) P.E volume :=
          (Lp.memLp (H1D.derivL2CLM hlo hlt m q (b n))).integrable_sq
        rw [integral_add hint_a hint_b, hL2_sq, hL2_sq]
        have hn_le : (n : ℝ) / N ≤ 3 / 2 := by
          have h1 : n ≤ 3 * N / 2 := (Finset.mem_Icc.1 hn).2.trans hM
          have h2 : 2 * n ≤ 3 * N := by omega
          have h3 : (2 * n : ℝ) ≤ (3 * N : ℝ) := by exact_mod_cast h2
          rw [div_le_iff₀ hNpos]; linarith
        have hpow_le : ((n : ℝ) / N) ^ (2 * p) ≤ ((3 / 2 : ℝ) ^ m) ^ 2 := by
          calc ((n : ℝ) / N) ^ (2 * p) ≤ (3 / 2 : ℝ) ^ (2 * p) := pow_le_pow_left₀ (by positivity) hn_le _
            _ ≤ (3 / 2 : ℝ) ^ (2 * m) := pow_le_pow_right₀ (by norm_num) (by omega)
            _ = ((3 / 2 : ℝ) ^ m) ^ 2 := by rw [pow_mul', sq]
        have ha_sq : ‖H1D.derivL2CLM hlo hlt m q (a n)‖ ^ 2 ≤ C_d ^ 2 * ‖a n‖ ^ 2 := by
          rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hderiv_op q (by omega) (a n)) 2
        have hb_sq : ‖H1D.derivL2CLM hlo hlt m q (b n)‖ ^ 2 ≤ C_d ^ 2 * ‖b n‖ ^ 2 := by
          rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hderiv_op q (by omega) (b n)) 2
        calc ((n : ℝ) / N) ^ (2 * p) * (‖H1D.derivL2CLM hlo hlt m q (a n)‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt m q (b n)‖ ^ 2)
            ≤ ((3 / 2 : ℝ) ^ m) ^ 2 * (C_d ^ 2 * ‖a n‖ ^ 2 + C_d ^ 2 * ‖b n‖ ^ 2) :=
              mul_le_mul hpow_le (add_le_add ha_sq hb_sq) (by positivity) (by positivity)
          _ = ((3 / 2 : ℝ) ^ m * C_d) ^ 2 * (‖a n‖ ^ 2 + ‖b n‖ ^ 2) := by ring
      calc (2 * π * (N : ℝ)) * (∫ y in P.E, (if p = 0 then g₀q y else 0) ^ 2) +
            (π * (N : ℝ)) * ∑ n ∈ Finset.Icc 1 M, ∫ y in P.E, ((n : ℝ) / N) ^ (2 * p) * (gaq n y ^ 2 + gbq n y ^ 2)
          ≤ (2 * π * (N : ℝ)) * (((3 / 2 : ℝ) ^ m * C_d) ^ 2 * ‖a₀‖ ^ 2) +
            (π * (N : ℝ)) * ∑ n ∈ Finset.Icc 1 M, (((3 / 2 : ℝ) ^ m * C_d) ^ 2 * (‖a n‖ ^ 2 + ‖b n‖ ^ 2)) :=
            add_le_add (mul_le_mul_of_nonneg_left h0_bd h2piN)
              (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hn_bd) hpiN)
        _ = ((3 / 2 : ℝ) ^ m * C_d) ^ 2 * S_tot := by rw [← Finset.mul_sum]; dsimp only [S_tot]; ring
    rw [hIBP_tot, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    calc |∫ r, G r * ψ r ∂(cylMeasure (N : ℝ) P)|
        ≤ √(∫ r, G r ^ 2 ∂(cylMeasure (N : ℝ) P)) := hCS
      _ ≤ √(((3 / 2 : ℝ) ^ m * C_d) ^ 2 * S_tot) := sqrt_le_sqrt hG_sq
      _ = (3 / 2 : ℝ) ^ m * C_d * √S_tot := by
          rw [sqrt_mul (sq_nonneg _), sqrt_sq (by positivity)]
  -- Sum `weakL2 ^ 2` over `p ∈ range (m + 1)` and `q ∈ range (min m (m - p) + 1)`!
  unfold hmSq
  set B_pq : ℝ := (3 / 2 : ℝ) ^ m * C_d * √S_tot
  have hBpq_nn : 0 ≤ B_pq := by positivity
  calc ∑ p ∈ Finset.range (m + 1), ∑ q ∈ Finset.range (min m (m - p) + 1), weakL2 (N : ℝ) P p q f ^ 2
      ≤ ∑ p ∈ Finset.range (m + 1), ∑ _ ∈ Finset.range (min m (m - p) + 1), ENNReal.ofReal B_pq ^ 2 := by
        refine Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun q hq => ?_
        have hp_le : p ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hp)
        have hq_le : q ≤ m - p := (Nat.lt_succ_iff.1 (Finset.mem_range.1 hq)).trans (min_le_right _ _)
        exact pow_le_pow_left (hweak_pq p q (by omega)) 2
    _ ≤ ∑ _ ∈ Finset.range (m + 1), ∑ _ ∈ Finset.range (m + 1), ENNReal.ofReal B_pq ^ 2 := by
        refine Finset.sum_le_sum fun p _ => ?_
        refine Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_succ (min_le_left _ _)))
    _ = ((m + 1 : ℕ) * (m + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (B_pq ^ 2) := by
        rw [← ENNReal.ofReal_pow hBpq_nn]
        simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
    _ = ENNReal.ofReal ((C_syn * √S_tot) ^ 2) := by
        have hnat : ((m + 1 : ℕ) * (m + 1 : ℕ) : ℝ≥0∞) = ENNReal.ofReal ((m + 1 : ℝ) ^ 2) := by
          rw [sq, ENNReal.ofReal_mul (by positivity), show ((m + 1 : ℝ)) = ((m + 1 : ℕ) : ℝ) by push_cast; rfl,
              ENNReal.ofReal_natCast]
        rw [hnat, ← ENNReal.ofReal_mul (sq_nonneg _)]
        congr 1; dsimp only [C_syn, B_pq]; ring

/-- Finite Minkowski integral inequality on `Finset.Icc 1 M`:
`√(∑ n ∈ Icc 1 M, (∫ σ in a..b, g n σ) ^ 2) ≤ ∫ σ in a..b, √(∑ n ∈ Icc 1 M, (g n σ) ^ 2)`. -/
lemma sqrt_sum_intervalIntegral_sq_le {M : ℕ} {a b : ℝ} (hab : a ≤ b)
    (g : ℕ → ℝ → ℝ) (hg_int : ∀ n ∈ Finset.Icc 1 M, IntervalIntegrable (g n) volume a b) :
    √(∑ n ∈ Finset.Icc 1 M, (∫ σ in a..b, g n σ) ^ 2) ≤
      ∫ σ in a..b, √(∑ n ∈ Finset.Icc 1 M, g n σ ^ 2) := by
  let c : ℕ → ℝ := fun n => ∫ σ in a..b, g n σ
  set S : ℝ := √(∑ n ∈ Finset.Icc 1 M, c n ^ 2)
  have hS_nn : 0 ≤ S := sqrt_nonneg _
  rcases eq_or_lt_of_le hS_nn with h0 | hS_pos
  · rw [← h0]; exact intervalIntegral.integral_nonneg hab fun _ _ => sqrt_nonneg _
  have hsum_int : IntervalIntegrable (fun σ => ∑ n ∈ Finset.Icc 1 M, c n * g n σ) volume a b := by
    have hgen : ∀ s : Finset ℕ, (∀ n ∈ s, IntervalIntegrable (fun σ => c n * g n σ) volume a b) →
        IntervalIntegrable (fun σ => ∑ n ∈ s, c n * g n σ) volume a b := by
      intro s; induction s using Finset.cons_induction with
      | empty => intro _; simp [intervalIntegrable_const]
      | cons n s hn ih =>
        intro hs
        have heq : (fun σ => ∑ k ∈ Finset.cons n s hn, c k * g k σ) = fun σ => c n * g n σ + ∑ k ∈ s, c k * g k σ := by
          funext σ; exact Finset.sum_cons hn
        rw [heq]
        exact (hs n (Finset.mem_cons_self n s)).add (ih fun k hk => hs k (Finset.mem_cons_of_mem hk))
    exact hgen (Finset.Icc 1 M) fun n hn => (hg_int n hn).const_mul (c n)
  have hnorm_int : IntervalIntegrable (fun σ => √(∑ n ∈ Finset.Icc 1 M, g n σ ^ 2)) volume a b := by
    have habs_int : IntervalIntegrable (fun σ => ∑ n ∈ Finset.Icc 1 M, |g n σ|) volume a b := by
      have hgen : ∀ s : Finset ℕ, (∀ n ∈ s, IntervalIntegrable (fun σ => |g n σ|) volume a b) →
          IntervalIntegrable (fun σ => ∑ n ∈ s, |g n σ|) volume a b := by
        intro s; induction s using Finset.cons_induction with
        | empty => intro _; simp [intervalIntegrable_const]
        | cons n s hn ih =>
          intro hs
          have heq : (fun σ => ∑ k ∈ Finset.cons n s hn, |g k σ|) = fun σ => |g n σ| + ∑ k ∈ s, |g k σ| := by
            funext σ; exact Finset.sum_cons hn
          rw [heq]
          exact (hs n (Finset.mem_cons_self n s)).add (ih fun k hk => hs k (Finset.mem_cons_of_mem hk))
      exact hgen (Finset.Icc 1 M) fun n hn => (hg_int n hn).abs
    have hmeas : AEStronglyMeasurable (fun σ => √(∑ n ∈ Finset.Icc 1 M, g n σ ^ 2))
        (volume.restrict (uIoc a b)) := by
      rw [uIoc_of_le hab]
      have hsum_m : AEStronglyMeasurable (∑ n ∈ Finset.Icc 1 M, fun σ => g n σ ^ 2)
          (volume.restrict (Ioc a b)) :=
        Finset.aestronglyMeasurable_sum (Finset.Icc 1 M) fun n hn =>
          (hg_int n hn).1.aestronglyMeasurable.pow 2
      have hsum_m' : AEStronglyMeasurable (fun σ => ∑ n ∈ Finset.Icc 1 M, g n σ ^ 2)
          (volume.restrict (Ioc a b)) := by
        have heq : (fun σ => ∑ n ∈ Finset.Icc 1 M, g n σ ^ 2) = (∑ n ∈ Finset.Icc 1 M, fun σ => g n σ ^ 2) := by
          funext σ; rw [Finset.sum_apply]
        rwa [heq]
      exact Real.continuous_sqrt.comp_aestronglyMeasurable hsum_m'
    rw [intervalIntegrable_iff] at habs_int ⊢
    refine habs_int.mono' hmeas (Eventually.of_forall fun σ => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sqrt_nonneg _), sqrt_le_iff]
    refine ⟨Finset.sum_nonneg fun _ _ => abs_nonneg _, ?_⟩
    have hsq : ∑ n ∈ Finset.Icc 1 M, g n σ ^ 2 ≤ (∑ n ∈ Finset.Icc 1 M, |g n σ|) ^ 2 := by
      have hgen : ∀ s : Finset ℕ, ∑ n ∈ s, g n σ ^ 2 ≤ (∑ n ∈ s, |g n σ|) ^ 2 := by
        intro s; induction s using Finset.cons_induction with
        | empty => simp
        | cons n s hn ih =>
          rw [Finset.sum_cons, Finset.sum_cons, add_sq, sq_abs]
          have hnn : 0 ≤ ∑ k ∈ s, |g k σ| := Finset.sum_nonneg fun _ _ => abs_nonneg _
          nlinarith [abs_nonneg (g n σ)]
      exact hgen (Finset.Icc 1 M)
    exact hsq
  have hS_sq : S ^ 2 ≤ S * ∫ σ in a..b, √(∑ n ∈ Finset.Icc 1 M, g n σ ^ 2) := by
    have h1 : S ^ 2 = ∫ σ in a..b, ∑ n ∈ Finset.Icc 1 M, c n * g n σ := by
      rw [sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
          intervalIntegral_finset_sum_ela _ _ fun n hn => (hg_int n hn).const_mul (c n)]
      refine Finset.sum_congr rfl fun n _ => by rw [intervalIntegral.integral_const_mul]; dsimp [c]; ring
    rw [h1, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hab hsum_int (hnorm_int.const_mul S) fun σ _ => ?_
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc 1 M) c (fun n => g n σ)
    have h2 : (∑ n ∈ Finset.Icc 1 M, c n * g n σ) ^ 2 ≤ (S * √(∑ n ∈ Finset.Icc 1 M, g n σ ^ 2)) ^ 2 := by
      rw [mul_pow, sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
          sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      exact hcs
    exact (abs_le_of_sq_le_sq' (by nlinarith) (by positivity)).2
  exact le_of_mul_le_mul_left (by rw [← sq]; exact hS_sq) hS_pos

/-- Weighted `L²` triangle inequality for modewise norms:
if `0 ≤ z n ≤ c n + d n` on a finite set, then `√(∑ (z n)²) ≤ √(∑ (c n)²) + √(∑ (d n)²)`. -/
lemma sqrt_sum_sq_le_add {ι : Type*} (s : Finset ι) (z c d : ι → ℝ)
    (hz : ∀ i ∈ s, 0 ≤ z i) (hc : ∀ i ∈ s, 0 ≤ c i) (hd : ∀ i ∈ s, 0 ≤ d i)
    (hle : ∀ i ∈ s, z i ≤ c i + d i) :
    √(∑ i ∈ s, z i ^ 2) ≤ √(∑ i ∈ s, c i ^ 2) + √(∑ i ∈ s, d i ^ 2) := by
  have hsc : 0 ≤ ∑ i ∈ s, c i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsd : 0 ≤ ∑ i ∈ s, d i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hcs : ∑ i ∈ s, c i * d i ≤ √(∑ i ∈ s, c i ^ 2) * √(∑ i ∈ s, d i ^ 2) := by
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq s c d
    have h2 : (∑ i ∈ s, c i * d i) ^ 2 ≤ (√(∑ i ∈ s, c i ^ 2) * √(∑ i ∈ s, d i ^ 2)) ^ 2 := by
      rw [mul_pow, sq_sqrt hsc, sq_sqrt hsd]; exact h1
    exact (sq_le_sq₀ (Finset.sum_nonneg fun i hi => mul_nonneg (hc i hi) (hd i hi)) (by positivity)).1 h2
  have hsq : ∑ i ∈ s, z i ^ 2 ≤ (√(∑ i ∈ s, c i ^ 2) + √(∑ i ∈ s, d i ^ 2)) ^ 2 := by
    have h1 : ∑ i ∈ s, z i ^ 2 ≤ ∑ i ∈ s, (c i + d i) ^ 2 :=
      Finset.sum_le_sum fun i hi => sq_le_sq' (by linarith [hz i hi, hc i hi, hd i hi]) (hle i hi)
    have h2 : ∑ i ∈ s, (c i + d i) ^ 2 =
        (∑ i ∈ s, c i ^ 2) + 2 * (∑ i ∈ s, c i * d i) + (∑ i ∈ s, d i ^ 2) := by
      have hmul2 : ∑ i ∈ s, 2 * c i * d i = 2 * ∑ i ∈ s, c i * d i := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      simp only [add_sq, Finset.sum_add_distrib, hmul2]
    have h3 : (√(∑ i ∈ s, c i ^ 2) + √(∑ i ∈ s, d i ^ 2)) ^ 2 =
        (∑ i ∈ s, c i ^ 2) + 2 * (√(∑ i ∈ s, c i ^ 2) * √(∑ i ∈ s, d i ^ 2)) + (∑ i ∈ s, d i ^ 2) := by
      rw [add_sq, sq_sqrt hsc, sq_sqrt hsd]; ring
    linarith
  exact (sqrt_le_iff).2 ⟨by positivity, hsq⟩

/-! ### Part 5: Pointwise `graphOpSingle` mild-ODE evaluation & `eigenLiftH1D` ↔ `waveFre`/`waveFim` -/

/-- Exact pointwise formula on `S.P.E` for `H1D.derivRep (graphOpSingle hS j hκ B u) 0 y` (`1 ≤ j`). -/
lemma graphOpSingle_derivRep_zero_pt {S : Shear} {c C : ℝ} (hS : GoodShear S c C) {j : ℕ}
    (hj : 1 ≤ j) {κ : ℝ} (hκ : 0 < κ) (B : ℝ) (u : H1D S.P.lo S.P.hi j)
    {y : ℝ} (hy : y ∈ S.P.E) :
    H1D.derivRep S.P.lo S.P.hi j (graphOpSingle hS j hκ B u) 0 y =
      S.UB B y * H1D.derivRep S.P.lo S.P.hi j u 0 y -
        ∫ t in S.P.E, gker κ (y - t) * (S.P.p t * H1D.derivRep S.P.lo S.P.hi j u 0 t) := by
  have hlo := hS.strip.lo_pos
  have hlt := hS.strip.lo_lt_hi
  have hp_cd := profileP_contDiff hS.strip
  have hp_z := profileP_zero_outside hS.strip
  have hsub_pt : ∀ v w : H1D S.P.lo S.P.hi j,
      H1D.derivRep S.P.lo S.P.hi j (v - w) 0 y =
        H1D.derivRep S.P.lo S.P.hi j v 0 y - H1D.derivRep S.P.lo S.P.hi j w 0 y := fun v w => by
    rw [sub_eq_add_neg, H1D.derivRep_add_pt hlo hlt j v (-w) hj hy,
        show -w = (-1 : ℝ) • w by simp, H1D.derivRep_smul_pt hlo j (-1) w hj hy]; ring
  change H1D.derivRep S.P.lo S.P.hi j
    (H1D.mulSmoothCLM hlo hlt j (S.UB B) (stripUB_contDiff hS B) u -
      gkerConvH1D hlo hlt j hκ S.P.p hp_cd u) 0 y = _
  rw [hsub_pt]
  have hm1 := (H1D.mulSmoothCLM_derivRep hlo hlt j (S.UB B) (stripUB_contDiff hS B) u 0 (Nat.zero_le j)).2 hj y hy
  simp only [Nat.zero_add, Finset.sum_range_one, Nat.choose_self, Nat.cast_one, Nat.sub_self,
    iteratedDeriv_zero, one_mul] at hm1
  have hm2 := (gkerConvH1D_derivRep hlo hlt j hκ S.P.p hp_cd hp_z u 0 (Nat.zero_le j)).2 hj y hy
  have hm3 := (H1D.mulSmoothCLM_derivRep hlo hlt j S.P.p hp_cd u 0 (Nat.zero_le j)).2 hj
  simp only [Nat.zero_add, Finset.sum_range_one, Nat.choose_self, Nat.cast_one, Nat.sub_self,
    iteratedDeriv_zero, one_mul] at hm3
  rw [hm1, hm2]
  congr 1
  refine setIntegral_congr_fun (measurableSet_symE hlo) fun t ht => ?_
  rw [hm3 t ht]
  rfl

/-- Converts an `H1D j × H1D j` mild ODE for `graphOpPair` (`1 ≤ j`) into the exact pointwise
pair mild equations (`hmilda`, `hmildb`) required by `LowFreqFourier.mildSol_finset_trigSum`! -/
lemma modePair_mild_to_pointwise {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    {j : ℕ} (hj : 1 ≤ j) {I : Set ℝ} {lam B : ℝ → ℝ} (hlam : ∀ s ∈ I, 0 < lam s)
    {k : ℝ} (hk : 0 < k)
    {z F : ℝ → H1D S.P.lo S.P.hi j × H1D S.P.lo S.P.hi j}
    (hmild : ∀ s₁ ∈ I, ∀ s₂ ∈ I,
      IntervalIntegrable (fun σ => (if h : 0 < k * lam σ then graphOpPair hS j h (B σ) else 0) (z σ) + F σ) volume s₁ s₂ ∧
      z s₂ - z s₁ = ∫ σ in s₁..s₂,
        ((if h : 0 < k * lam σ then graphOpPair hS j h (B σ) else 0) (z σ) + F σ)) :
    (∀ s₁ ∈ I, ∀ s₂ ∈ I, (∀ σ ∈ uIcc s₁ s₂, σ ∈ I) → ∀ y ∈ S.P.E,
      let rhs := fun σ => (lam σ * k) * (-S.UB (B σ) y * H1D.derivRep S.P.lo S.P.hi j (z σ).2 0 y +
        ∫ y' in S.P.E, gker (lam σ * k) (y - y') * (S.P.p y' * H1D.derivRep S.P.lo S.P.hi j (z σ).2 0 y')) +
        H1D.derivRep S.P.lo S.P.hi j (F σ).1 0 y
      IntervalIntegrable rhs volume s₁ s₂ ∧
      H1D.derivRep S.P.lo S.P.hi j (z s₂).1 0 y - H1D.derivRep S.P.lo S.P.hi j (z s₁).1 0 y =
        ∫ σ in s₁..s₂, rhs σ) ∧
    (∀ s₁ ∈ I, ∀ s₂ ∈ I, (∀ σ ∈ uIcc s₁ s₂, σ ∈ I) → ∀ y ∈ S.P.E,
      let rhs := fun σ => (lam σ * k) * (S.UB (B σ) y * H1D.derivRep S.P.lo S.P.hi j (z σ).1 0 y -
        ∫ y' in S.P.E, gker (lam σ * k) (y - y') * (S.P.p y' * H1D.derivRep S.P.lo S.P.hi j (z σ).1 0 y')) +
        H1D.derivRep S.P.lo S.P.hi j (F σ).2 0 y
      IntervalIntegrable rhs volume s₁ s₂ ∧
      H1D.derivRep S.P.lo S.P.hi j (z s₂).2 0 y - H1D.derivRep S.P.lo S.P.hi j (z s₁).2 0 y =
        ∫ σ in s₁..s₂, rhs σ) := by
  have hlo := hS.strip.lo_pos
  have hlt := hS.strip.lo_lt_hi
  constructor
  · intro s₁ hs₁ s₂ hs₂ hsub y hy
    obtain ⟨hint, heq⟩ := hmild s₁ hs₁ s₂ hs₂
    let ev1 : (H1D S.P.lo S.P.hi j × H1D S.P.lo S.P.hi j) →L[ℝ] ℝ :=
      (H1D.evalCLM hlo hlt j 0 hj y hy).comp (ContinuousLinearMap.fst ℝ _ _)
    have hint1 := intervalIntegrable_clm_comp ev1 hint
    have heq1 : ev1 (z s₂ - z s₁) = ∫ σ in s₁..s₂, ev1 ((if h : 0 < k * lam σ then graphOpPair hS j h (B σ) else 0) (z σ) + F σ) := by
      rw [heq, ev1.intervalIntegral_comp_comm hint]
    have hcongr : ∀ σ ∈ uIcc s₁ s₂,
        ev1 ((if h : 0 < k * lam σ then graphOpPair hS j h (B σ) else 0) (z σ) + F σ) =
        (lam σ * k) * (-S.UB (B σ) y * H1D.derivRep S.P.lo S.P.hi j (z σ).2 0 y +
          ∫ y' in S.P.E, gker (lam σ * k) (y - y') * (S.P.p y' * H1D.derivRep S.P.lo S.P.hi j (z σ).2 0 y')) +
          H1D.derivRep S.P.lo S.P.hi j (F σ).1 0 y := by
      intro σ hσ
      have hκ : 0 < k * lam σ := mul_pos hk (hlam σ (hsub σ hσ))
      rw [dite_eq_left hκ, graphOpPair_apply, map_add]
      change H1D.derivRep S.P.lo S.P.hi j (-((k * lam σ) • graphOpSingle hS j hκ (B σ) (z σ).2)) 0 y +
        H1D.derivRep S.P.lo S.P.hi j (F σ).1 0 y = _
      have hneg : -((k * lam σ) • graphOpSingle hS j hκ (B σ) (z σ).2) =
          (-(k * lam σ)) • graphOpSingle hS j hκ (B σ) (z σ).2 := by simp
      rw [hneg, H1D.derivRep_smul_pt hlo j (-(k * lam σ)) _ hj hy,
          graphOpSingle_derivRep_zero_pt hS hj hκ (B σ) (z σ).2 hy, mul_comm k (lam σ)]
      ring
    refine ⟨hint1.congr (fun σ hσ => hcongr σ (Ioc_subset_Icc_self hσ)), ?_⟩
    rw [map_sub] at heq1
    change H1D.derivRep S.P.lo S.P.hi j (z s₂).1 0 y - H1D.derivRep S.P.lo S.P.hi j (z s₁).1 0 y = _ at heq1
    rw [heq1]
    exact intervalIntegral.integral_congr hcongr
  · intro s₁ hs₁ s₂ hs₂ hsub y hy
    obtain ⟨hint, heq⟩ := hmild s₁ hs₁ s₂ hs₂
    let ev2 : (H1D S.P.lo S.P.hi j × H1D S.P.lo S.P.hi j) →L[ℝ] ℝ :=
      (H1D.evalCLM hlo hlt j 0 hj y hy).comp (ContinuousLinearMap.snd ℝ _ _)
    have hint2 := intervalIntegrable_clm_comp ev2 hint
    have heq2 : ev2 (z s₂ - z s₁) = ∫ σ in s₁..s₂, ev2 ((if h : 0 < k * lam σ then graphOpPair hS j h (B σ) else 0) (z σ) + F σ) := by
      rw [heq, ev2.intervalIntegral_comp_comm hint]
    have hcongr : ∀ σ ∈ uIcc s₁ s₂,
        ev2 ((if h : 0 < k * lam σ then graphOpPair hS j h (B σ) else 0) (z σ) + F σ) =
        (lam σ * k) * (S.UB (B σ) y * H1D.derivRep S.P.lo S.P.hi j (z σ).1 0 y -
          ∫ y' in S.P.E, gker (lam σ * k) (y - y') * (S.P.p y' * H1D.derivRep S.P.lo S.P.hi j (z σ).1 0 y')) +
          H1D.derivRep S.P.lo S.P.hi j (F σ).2 0 y := by
      intro σ hσ
      have hκ : 0 < k * lam σ := mul_pos hk (hlam σ (hsub σ hσ))
      rw [dite_eq_left hκ, graphOpPair_apply, map_add]
      change H1D.derivRep S.P.lo S.P.hi j ((k * lam σ) • graphOpSingle hS j hκ (B σ) (z σ).1) 0 y +
        H1D.derivRep S.P.lo S.P.hi j (F σ).2 0 y = _
      rw [H1D.derivRep_smul_pt hlo j (k * lam σ) _ hj hy,
          graphOpSingle_derivRep_zero_pt hS hj hκ (B σ) (z σ).1 hy, mul_comm k (lam σ)]
    refine ⟨hint2.congr (fun σ hσ => hcongr σ (Ioc_subset_Icc_self hσ)), ?_⟩
    rw [map_sub] at heq2
    change H1D.derivRep S.P.lo S.P.hi j (z s₂).2 0 y - H1D.derivRep S.P.lo S.P.hi j (z s₁).2 0 y = _ at heq2
    rw [heq2]
    exact intervalIntegral.integral_congr hcongr

/-- Converts a mode-0 `H1D j` mild ODE (`1 ≤ j`) into the exact pointwise `hmild0` equation for
`LowFreqFourier.mildSol_finset_trigSum`. -/
lemma modeZero_mild_to_pointwise {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi)
    {j : ℕ} (hj : 1 ≤ j) {I : Set ℝ} {z₀ f₀ : ℝ → H1D lo hi j}
    (hmild0 : ∀ s₁ ∈ I, ∀ s₂ ∈ I,
      IntervalIntegrable f₀ volume s₁ s₂ ∧ z₀ s₂ - z₀ s₁ = ∫ σ in s₁..s₂, f₀ σ) :
    ∀ s₁ ∈ I, ∀ s₂ ∈ I, ∀ y ∈ symE lo hi,
      IntervalIntegrable (fun σ => H1D.derivRep lo hi j (f₀ σ) 0 y) volume s₁ s₂ ∧
      H1D.derivRep lo hi j (z₀ s₂) 0 y - H1D.derivRep lo hi j (z₀ s₁) 0 y =
        ∫ σ in s₁..s₂, H1D.derivRep lo hi j (f₀ σ) 0 y := by
  intro s₁ hs₁ s₂ hs₂ y hy
  obtain ⟨hint, heq⟩ := hmild0 s₁ hs₁ s₂ hs₂
  let ev := H1D.evalCLM hlo hlt j 0 hj y hy
  refine ⟨intervalIntegrable_clm_comp ev hint, ?_⟩
  have h1 : ev (z₀ s₂ - z₀ s₁) = ∫ σ in s₁..s₂, ev (f₀ σ) := by
    rw [heq, ev.intervalIntegral_comp_comm hint]
  rw [map_sub] at h1
  exact h1

/-- Exact pointwise match between `exists_eigenLiftH1D_family` at `B = 0` and `(S.zOf κ 0)⁻¹ * waveFre/waveFim`
for ANY `(qn, Pn)` satisfying `S.IsCritical κ 0 (S.zOf κ 0) qn Pn`! -/
lemma eigenLiftH1D_eq_waveF {S : Shear} {c C : ℝ} (hS : GoodShear S c C) {j : ℕ}
    {κ : ℝ} (hκ : 0 < κ) {qn Pn : ℝ → ℝ} (hcr : S.IsCritical κ 0 (S.zOf κ 0) qn Pn)
    {W_re W_im : H1D S.P.lo S.P.hi j}
    (hpt : ∀ y ∈ symE S.P.lo S.P.hi,
      H1D.derivRep S.P.lo S.P.hi j W_re 0 y =
        (S.UB 0 y * GevRaw κ S.P.lo S.P.hi (fun t => S.P.φ t * (qOfL2 hS κ 0 : ℝ → ℝ) t) |y| -
          S.zOf κ 0 * (Real.sign y * GodRaw κ S.P.lo S.P.hi (fun t => S.P.φ t * (pOfL2 hS κ 0 : ℝ → ℝ) t) |y|)) /
          (S.UB 0 y ^ 2 + S.zOf κ 0 ^ 2) ∧
      H1D.derivRep S.P.lo S.P.hi j W_im 0 y =
        (S.UB 0 y * (Real.sign y * GodRaw κ S.P.lo S.P.hi (fun t => S.P.φ t * (pOfL2 hS κ 0 : ℝ → ℝ) t) |y|) +
          S.zOf κ 0 * GevRaw κ S.P.lo S.P.hi (fun t => S.P.φ t * (qOfL2 hS κ 0 : ℝ → ℝ) t) |y|) /
          (S.UB 0 y ^ 2 + S.zOf κ 0 ^ 2)) :
    ∀ y ∈ S.P.E,
      H1D.derivRep S.P.lo S.P.hi j W_re 0 y = (S.zOf κ 0)⁻¹ * waveFre S κ (S.zOf κ 0) qn Pn y ∧
      H1D.derivRep S.P.lo S.P.hi j W_im 0 y = (S.zOf κ 0)⁻¹ * waveFim S κ (S.zOf κ 0) qn Pn y := by
  have hΔ : S.Delta κ 0 < 0 := (critical_iff hS κ 0 hκ le_rfl).1 ⟨S.zOf κ 0, qn, Pn, hcr⟩
  have htr := crit_triple_props hS hκ le_rfl hΔ
  obtain ⟨_, hq_ae, hP_ae⟩ := critical_unique hS κ 0 hκ le_rfl htr.2.1 hcr
  have hGev_eq : ∀ r : ℝ, GevRaw κ S.P.lo S.P.hi (fun t => S.P.φ t * (qOfL2 hS κ 0 : ℝ → ℝ) t) r =
      S.Gev κ (fun t => S.P.φ t * qn t) r := fun r => by
    unfold GevRaw Shear.Gev
    rw [hS.hg, intervalIntegral.integral_of_le hS.strip.lo_lt_hi.le,
        intervalIntegral.integral_of_le hS.strip.lo_lt_hi.le, Measure.restrict_congr_set Ioc_ae_eq_Icc]
    refine integral_congr_ae ?_
    filter_upwards [hq_ae] with t ht; rw [ht]; rfl
  have hGod_eq : ∀ r : ℝ, GodRaw κ S.P.lo S.P.hi (fun t => S.P.φ t * (pOfL2 hS κ 0 : ℝ → ℝ) t) r =
      S.God κ (fun t => S.P.φ t * Pn t) r := fun r => by
    unfold GodRaw Shear.God
    rw [hS.hg, intervalIntegral.integral_of_le hS.strip.lo_lt_hi.le,
        intervalIntegral.integral_of_le hS.strip.lo_lt_hi.le, Measure.restrict_congr_set Ioc_ae_eq_Icc]
    refine integral_congr_ae ?_
    filter_upwards [hP_ae] with t ht; rw [ht]; rfl
  intro y hy
  obtain ⟨h1, h2⟩ := hpt y hy
  have hUB0 : S.UB 0 y = S.U y := by unfold Shear.UB; ring
  rw [hUB0, hGev_eq |y|, hGod_eq |y|] at h1 h2
  unfold waveFre waveFim
  have hz0 : S.zOf κ 0 ≠ 0 := hcr.z_pos.ne'
  refine ⟨?_, ?_⟩
  · rw [h1]; field_simp [hz0]
  · rw [h2]; field_simp [hz0]

end SQG.PassageAux
