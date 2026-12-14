/-
Quantitative `HmLe2 N P (m - 1)` continuity of the SQG graph velocity `graphVel ϱ k P lam (Z + u)`
in `(lam, Z)` at a fixed small `HmGraph N P m u η_in` (`8 ≤ m`):
- `graphVel_cont_Hm`: for small `C^{m+2}` periodic graphs `Z₁, Z₂` (`CmLe P (m + 2) Z_i ε_in`),
  `lam₁, lam₂ ∈ [lam_lo, lam_hi]`, and any fixed `HmGraph N P m u η_in`,
  `graphVel ϱ k P lam₁ (Z₁ + u) - graphVel ϱ k P lam₂ (Z₂ + u)` is uniformly continuous
  into `HmLe2 N P (m - 1)` as `‖Z₁ - Z₂‖_{C^{m+2}} + |lam₁ - lam₂| → 0`.
  Crucially, `ε_in`, `η_in`, and `d_min` are **independent of `N ≥ N₀`, `k`, and `u`**!

All results are 100% unconditional (`[propext, Classical.choice, Quot.sound]`, zero `sorry`)
and stay strictly upstream of `Sqg/Strip/Nonlinear.lean`.
-/
import Sqg.Strip.NonlinClose.GraphVelCont

set_option maxSynthPendingDepth 3

open Real Set MeasureTheory Filter
open scoped ContDiff Topology ENNReal BigOperators Classical

noncomputable section

namespace SQG.NonlinClose

open SQG SQG.Legendre SQG.SmoothVel SQG.CylWeak SQG.CylSobolev SQG.CylAlgebra SQG.MultiVel

/-! ### Section 1: Periodic Integral Bound, `shiftedPerMod_hmLe_of_perX`, `hmGraph_cmLe`, Rescaling Wrappers -/

private lemma continuous_finset_sum_aux {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have h3 : Continuous (fun x => f a x + ∑ i ∈ s, f i x) := h1.add h2
    simpa only [Finset.sum_insert ha] using h3

private lemma integrable_finset_sum_aux' {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x => ∑ i ∈ s, f i x) μ := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    exact (h1.add h2).congr (Eventually.of_forall fun x => by simp [Finset.sum_insert ha])

private lemma integral_finset_sum_aux' {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := integrable_finset_sum_aux' s fun i hi => hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    rw [integral_add h1 h2, ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

private lemma integral_Icc_le_mul_period {P a b : ℝ} {K : ℕ} (hP : 0 < P) (hab : a ≤ b)
    (hK : b - a ≤ (K : ℝ) * P) {h : ℝ → ℝ} (hh_cont : Continuous h) (hh_nn : ∀ x, 0 ≤ h x)
    (hh_per : Function.Periodic h P) :
    ∫ x in Icc a b, h x ≤ (K : ℝ) * ∫ x in Ioc 0 P, h x := by
  have h1 : ∫ x in Icc a b, h x = ∫ x in a..b, h x := by
    rw [intervalIntegral.integral_of_le hab, MeasureTheory.integral_Icc_eq_integral_Ioc]
  have h2 : ∫ x in a..b, h x ≤ ∫ x in a..(a + (K : ℝ) * P), h x := by
    refine intervalIntegral.integral_mono_interval (μ := volume) le_rfl hab (by linarith) ?_
      (hh_cont.intervalIntegrable a (a + (K : ℝ) * P))
    exact Eventually.of_forall hh_nn
  have h3 : ∀ n : ℕ, ∫ x in a..(a + (n : ℝ) * P), h x = (n : ℝ) * ∫ x in (0 : ℝ)..P, h x := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        (hh_cont.intervalIntegrable (μ := volume) a (a + (n : ℝ) * P))
        (hh_cont.intervalIntegrable (μ := volume) (a + (n : ℝ) * P) (a + ((n + 1 : ℕ) : ℝ) * P))
      rw [← hadd, ih]
      have hper_step : ∫ x in (a + (n : ℝ) * P)..(a + ((n + 1 : ℕ) : ℝ) * P), h x =
          ∫ x in (0 : ℝ)..P, h x := by
        have hstep : a + ((n + 1 : ℕ) : ℝ) * P = (a + (n : ℝ) * P) + P := by push_cast; ring
        rw [hstep]
        simpa only [zero_add] using hh_per.intervalIntegral_add_eq (a + (n : ℝ) * P) 0
      rw [hper_step]; push_cast; ring
  rw [h1]
  refine h2.trans_eq ?_
  rw [h3 K, intervalIntegral.integral_of_le hP.le]

/-- `HmLe` bound for `shiftedPerMod M b c s₀ w` when `w` is smooth and `PerX N'`,
with constant `C_sh` depending ONLY on `m` and `K` covering `c - b + 2 ≤ K * (2π N')`! -/
lemma shiftedPerMod_hmLe_of_perX {P : Profile} (hP : P.IsStrip) (m : ℕ) :
    ∃ C_sh : ℝ, 0 < C_sh ∧ ∀ {N' M b c s₀ B : ℝ} {K : ℕ} {w : ℝ × ℝ → ℝ},
      0 < N' → 0 < M → 2 ≤ b → b < c → c + 2 < 2 * π * M → 0 ≤ B →
      1 ≤ K → c - b + 2 ≤ (K : ℝ) * (2 * π * N') →
      ContDiff ℝ ∞ w → PerX N' w → HmLe N' P m w B →
      HmLe M P m (shiftedPerMod M b c s₀ w) (C_sh * √(K : ℝ) * B) := by
  have hψ_bdd : ∀ i : ℕ, ∃ M_i : ℝ, 0 < M_i ∧ ∀ b c x : ℝ, |iteratedDeriv i (unitPlateau b c) x| ≤ M_i := fun i => by
    obtain ⟨Mi, hMi_nn, hMi⟩ := unitPlateau_iteratedDeriv_bdd i
    exact ⟨Mi + 1, by linarith, fun b c x => (hMi b c i le_rfl x).trans (by linarith)⟩
  choose M_i hMi_pos hMi_bd using hψ_bdd
  obtain ⟨Mψ, hMψ_def⟩ : ∃ x : ℝ, x = ∑ i ∈ Finset.range (m + 1), M_i i + 1 := ⟨_, rfl⟩
  have hMψ_pos : 0 < Mψ := by
    rw [hMψ_def]; linarith [Finset.sum_nonneg (s := Finset.range (m + 1)) fun i _ => (hMi_pos i).le]
  have hMψ_bd : ∀ i ≤ m, ∀ b c x : ℝ, |iteratedDeriv i (unitPlateau b c) x| ≤ Mψ := fun i hi b c x => by
    rw [hMψ_def]
    exact (hMi_bd i b c x).trans ((Finset.single_le_sum (f := M_i) (s := Finset.range (m + 1))
      (fun j _ => (hMi_pos j).le) (Finset.mem_range.2 (by omega))).trans (by linarith))
  obtain ⟨C_sh, hCsh_def⟩ : ∃ x : ℝ, x = ((m : ℝ) + 1) * (2 : ℝ) ^ m * Mψ := ⟨_, rfl⟩
  refine ⟨C_sh, by rw [hCsh_def]; positivity, fun {N' M b c s₀ B K w} hN' hM hb hbc hc hB hK1 hKlen hw_cd hw_per hw_hm => ?_⟩
  have hP1 : 0 < 2 * π * N' := by positivity
  have hP2 : 0 < 2 * π * M := by positivity
  have hE_eq : P.E = cylE P.lo P.hi := profile_E_eq_union hP
  have hE_meas : MeasurableSet (cylE P.lo P.hi) := cylE_measurableSet P.lo P.hi
  let μ1 := cylμ (2 * π * N') P.lo P.hi
  let μ2 := cylμ (2 * π * M) P.lo P.hi
  have : IsFiniteMeasure μ1 := isFiniteMeasure_cylμ hP1 hP.lo_pos hP.lo_lt_hi
  have : IsFiniteMeasure μ2 := isFiniteMeasure_cylμ hP2 hP.lo_pos hP.lo_lt_hi
  -- Extract `∑ ∫ (dxyAux i j w)^2 ∂μ1 ≤ B^2` from `hw_hm`:
  have hw_dxy_sum : ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m - i + 1),
      ∫ q, TailDxT.dxyAux i j w q ^ 2 ∂μ1 ≤ B ^ 2 := by
    have hcyl := (hmLe_iff_hmCylJ N' hP m w B).1 hw_hm
    rw [HmCylJ_iff_exists_weakDeriv hP1 hP.lo_pos hP.lo_lt_hi m m hB] at hcyl
    obtain ⟨_, g, hg_mem, hg_weak, hsum⟩ := hcyl
    have hmin_eq : ∀ i, min m (m - i) = m - i := fun i => min_eq_right (Nat.sub_le m i)
    simp_rw [hmin_eq] at hsum hg_mem hg_weak
    refine (Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_).trans_le hsum
    have hi_le : i ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have hj_le : j ≤ m - i := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    have hdxy_cont : Continuous (TailDxT.dxyAux i j w) := by
      let e : Fin (i + j) → ℝ × ℝ := fun l => if (l : ℕ) < i then (1, 0) else (0, 1)
      exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin (i + j) => ℝ × ℝ) ℝ e).continuous.comp
        (hw_cd.continuous_iteratedFDeriv (by simp))
    have hdxy_mem : MemLp (TailDxT.dxyAux i j w) 2 μ1 := by
      obtain ⟨M0, hM0⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
        (s := Icc 0 (2 * π * N') ×ˢ Icc (-P.hi) P.hi) hdxy_cont.continuousOn
      refine MemLp.of_bound hdxy_cont.aestronglyMeasurable (max M0 0) ?_
      dsimp only [μ1]; rw [cylμ_eq_restrict]
      filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod hE_meas)] with q hq
      have hq' : q ∈ Icc 0 (2 * π * N') ×ˢ Icc (-P.hi) P.hi := by
        refine ⟨⟨hq.1.1.le, hq.1.2⟩, ?_⟩
        rcases hq.2 with h' | h' <;> exact ⟨by linarith [h'.1, hP.lo_pos, hP.lo_lt_hi], by linarith [h'.2, hP.lo_pos, hP.lo_lt_hi]⟩
      exact (hM0 q hq').trans (le_max_left _ _)
    have hae := weakDeriv_unique hP1 hP.lo_pos hP.lo_lt_hi hdxy_mem (hg_mem i hi_le j hj_le) fun ψ hψ => by
      have h1 := ibp_dxyAux_cyl (i := i) (j := j) hP1 hP.lo_pos hP.lo_lt_hi
        (hw_cd.of_le (by simp)) (fun p => hw_per p) hψ
      have h2 := hg_weak i hi_le j hj_le ψ hψ
      have hpow : (-1 : ℝ) ^ (i + j) ≠ 0 := pow_ne_zero _ (by norm_num)
      exact mul_left_cancel₀ hpow (h1.symm.trans h2)
    exact integral_congr_ae (hae.mono fun q hq => by simp [hq])
  -- Smoothness & periodicity of `W := shiftedPerMod M b c s₀ w`:
  let g : ℝ × ℝ → ℝ := fun p => unitPlateau b c p.1 * w (p.1 - s₀, p.2)
  have hg_cd : ContDiff ℝ ∞ g :=
    ((unitPlateau_smooth b c).comp contDiff_fst).mul
      (hw_cd.comp ((contDiff_fst.sub contDiff_const).prodMk contDiff_snd))
  have hg_supp : ∀ p : ℝ × ℝ, p.1 ∉ Icc (b - 1) (c + 1) → g p = 0 := fun p hp => by
    dsimp only [g]; rw [unitPlateau_supp hp, zero_mul]
  have hpm_cd : ContDiff ℝ ∞ (perMod (2 * π * M) g) :=
    perMod_contDiff hP2 (by linarith) (by linarith) (by linarith) hg_cd hg_supp
  let W : ℝ × ℝ → ℝ := shiftedPerMod M b c s₀ w
  have hW_cd : ContDiff ℝ ∞ W := hpm_cd.comp ((contDiff_fst.add contDiff_const).prodMk contDiff_snd)
  have hW_per : ∀ q : ℝ × ℝ, W (q.1 + 2 * π * M, q.2) = W q := fun q =>
    shiftedPerMod_periodic hM b c s₀ w q.1 q.2
  -- Bound each `∫ q, (dxyAux i j W q)^2 ∂μ2` by `((m+1) * 2^(2m) * Mψ^2 * K) * ∑_{l ≤ i} ∫ (dxyAux l j w)^2 ∂μ1`:
  have hterm_bd : ∀ i ≤ m, ∀ j ≤ m - i,
      ∫ q, TailDxT.dxyAux i j W q ^ 2 ∂μ2 ≤
        ((m : ℝ) + 1) * ((2 : ℝ) ^ m * Mψ) ^ 2 * (K : ℝ) *
          ∑ l ∈ Finset.range (i + 1), ∫ q, TailDxT.dxyAux l j w q ^ 2 ∂μ1 := by
    intro i hi j hj
    have hdxyW_cont : Continuous (TailDxT.dxyAux i j W) := by
      let e : Fin (i + j) → ℝ × ℝ := fun l => if (l : ℕ) < i then (1, 0) else (0, 1)
      exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin (i + j) => ℝ × ℝ) ℝ e).continuous.comp
        (hW_cd.continuous_iteratedFDeriv (by simp))
    have hdxyW_per : ∀ x y : ℝ, TailDxT.dxyAux i j W (x + 2 * π * M, y) = TailDxT.dxyAux i j W (x, y) := fun x y => by
      have hfn : (fun p : ℝ × ℝ => W (p + (2 * π * M, 0))) = W :=
        funext fun p => by show W (p.1 + 2 * π * M, p.2 + 0) = W p; rw [add_zero]; exact hW_per p
      dsimp only [TailDxT.dxyAux]
      have h1 : iteratedFDeriv ℝ (i + j) W (x + 2 * π * M, y) = iteratedFDeriv ℝ (i + j) W (x, y) := by
        have h2 : iteratedFDeriv ℝ (i + j) (fun p : ℝ × ℝ => W (p + (2 * π * M, 0))) (x, y) =
            iteratedFDeriv ℝ (i + j) W ((x, y) + (2 * π * M, 0)) := iteratedFDeriv_comp_add_right _ _ _
        rw [hfn] at h2
        simpa only [Prod.mk_add_mk, add_zero] using h2.symm
      rw [h1]
    have hdxy_shift_W : ∀ x y : ℝ,
        TailDxT.dxyAux i j W (x - s₀, y) = TailDxT.dxyAux i j (perMod (2 * π * M) g) (x, y) := fun x y => by
      have hfn : (fun p : ℝ × ℝ => perMod (2 * π * M) g (p + (s₀, 0))) = W :=
        funext fun p => by
          show perMod (2 * π * M) g (p.1 + s₀, p.2 + 0) = perMod (2 * π * M) g (p.1 + s₀, p.2)
          rw [add_zero]
      dsimp only [TailDxT.dxyAux]
      have h1 : iteratedFDeriv ℝ (i + j) W (x - s₀, y) = iteratedFDeriv ℝ (i + j) (perMod (2 * π * M) g) (x, y) := by
        have h2 : iteratedFDeriv ℝ (i + j) (fun p : ℝ × ℝ => perMod (2 * π * M) g (p + (s₀, 0))) (x - s₀, y) =
            iteratedFDeriv ℝ (i + j) (perMod (2 * π * M) g) ((x - s₀, y) + (s₀, 0)) := iteratedFDeriv_comp_add_right _ _ _
        rw [hfn] at h2
        have hpt : (x - s₀, y) + (s₀, (0 : ℝ)) = (x, y) := by apply Prod.ext <;> simp
        rwa [hpt] at h2
      rw [h1]
    have hdxy_pm_eq : ∀ x y : ℝ, x ∈ Ioo 0 (2 * π * M) →
        TailDxT.dxyAux i j (perMod (2 * π * M) g) (x, y) = TailDxT.dxyAux i j g (x, y) := fun x y hx => by
      have hnhd : perMod (2 * π * M) g =ᶠ[𝓝 (x, y)] g := by
        have hopen : IsOpen ((Prod.fst ⁻¹' Ioo 0 (2 * π * M)) : Set (ℝ × ℝ)) := isOpen_Ioo.preimage continuous_fst
        filter_upwards [hopen.mem_nhds hx] with p hp
        exact perMod_eq_of_mem hP2 g hp.1.le hp.2
      dsimp only [TailDxT.dxyAux]
      rw [(hnhd.iteratedFDeriv ℝ (i + j)).self_of_nhds]
    -- Rewrite `∫ ∂μ2` by Fubini, shift `x ↦ x - s₀`, restrict to `Icc (b-1) (c+1)`, expand `dxyAux i j g`:
    have hint2 : Integrable (fun q => TailDxT.dxyAux i j W q ^ 2) μ2 := by
      obtain ⟨M0, hM0⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
        (s := Icc 0 (2 * π * M) ×ˢ Icc (-P.hi) P.hi) (hdxyW_cont.pow 2).continuousOn
      refine (integrable_const (max M0 0)).mono' (hdxyW_cont.pow 2).aestronglyMeasurable ?_
      dsimp only [μ2]; rw [cylμ_eq_restrict]
      filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod hE_meas)] with q hq
      have hq' : q ∈ Icc 0 (2 * π * M) ×ˢ Icc (-P.hi) P.hi := by
        refine ⟨⟨hq.1.1.le, hq.1.2⟩, ?_⟩
        rcases hq.2 with h' | h' <;> exact ⟨by linarith [h'.1, hP.lo_pos, hP.lo_lt_hi], by linarith [h'.2, hP.lo_pos, hP.lo_lt_hi]⟩
      exact (hM0 q hq').trans (le_max_left _ _)
    have hfub2 : ∫ q, TailDxT.dxyAux i j W q ^ 2 ∂μ2 =
        ∫ y in cylE P.lo P.hi, ∫ x in Ioc 0 (2 * π * M), TailDxT.dxyAux i j W (x, y) ^ 2 := by
      dsimp only [μ2, cylμ]; exact MeasureTheory.integral_prod_symm _ hint2
    rw [hfub2]
    have hy_bd : ∀ y ∈ cylE P.lo P.hi,
        ∫ x in Ioc 0 (2 * π * M), TailDxT.dxyAux i j W (x, y) ^ 2 ≤
          ((m : ℝ) + 1) * ((2 : ℝ) ^ m * Mψ) ^ 2 * (K : ℝ) *
            ∑ l ∈ Finset.range (i + 1), ∫ x in Ioc 0 (2 * π * N'), TailDxT.dxyAux l j w (x, y) ^ 2 := by
      intro y _
      have hper_x : Function.Periodic (fun x => TailDxT.dxyAux i j W (x, y) ^ 2) (2 * π * M) := fun x => by
        dsimp only; rw [hdxyW_per x y]
      have hshift_int : ∫ x in Ioc 0 (2 * π * M), TailDxT.dxyAux i j W (x, y) ^ 2 =
          ∫ x in Ioc 0 (2 * π * M), TailDxT.dxyAux i j g (x, y) ^ 2 := by
        have h1 : ∫ x in Ioc 0 (2 * π * M), TailDxT.dxyAux i j W (x, y) ^ 2 =
            ∫ x in (-s₀)..(-s₀ + 2 * π * M), TailDxT.dxyAux i j W (x, y) ^ 2 := by
          rw [← intervalIntegral.integral_of_le hP2.le]
          simpa only [zero_add] using (hper_x.intervalIntegral_add_eq (-s₀) 0).symm
        have h2 : ∫ x in (-s₀)..(-s₀ + 2 * π * M), TailDxT.dxyAux i j W (x, y) ^ 2 =
            ∫ x in (0 : ℝ)..(2 * π * M), TailDxT.dxyAux i j W (x - s₀, y) ^ 2 := by
          have hc := intervalIntegral.integral_comp_sub_right (fun x => TailDxT.dxyAux i j W (x, y) ^ 2) s₀ (a := 0) (b := 2 * π * M)
          rw [zero_sub, show 2 * π * M - s₀ = -s₀ + 2 * π * M by ring] at hc
          exact hc.symm
        rw [h1, h2, intervalIntegral.integral_of_le hP2.le, MeasureTheory.integral_Ioc_eq_integral_Ioo,
          MeasureTheory.integral_Ioc_eq_integral_Ioo]
        refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
        rw [hdxy_shift_W x y, hdxy_pm_eq x y hx]
      rw [hshift_int]
      -- Outside `Icc (b - 1) (c + 1)`, `dxyAux i j g (x, y) = 0`; inside, bound by `dxyAux_mul_fst`!
      have hg_dxy_zero : ∀ x : ℝ, x ∉ Icc (b - 1) (c + 1) → TailDxT.dxyAux i j g (x, y) = 0 := fun x hx => by
        have hnhd : g =ᶠ[𝓝 (x, y)] (fun _ : ℝ × ℝ => (0 : ℝ)) := by
          have hopen : IsOpen ((Prod.fst ⁻¹' (Icc (b - 1) (c + 1))ᶜ) : Set (ℝ × ℝ)) :=
            isClosed_Icc.isOpen_compl.preimage continuous_fst
          filter_upwards [hopen.mem_nhds hx] with p hp; exact hg_supp p hp
        dsimp only [TailDxT.dxyAux]
        rw [(hnhd.iteratedFDeriv ℝ (i + j)).self_of_nhds]
        rcases Nat.eq_zero_or_pos (i + j) with h0 | hpos
        · rw [h0]; simp
        · rw [iteratedFDeriv_const_of_ne hpos.ne']; rfl
      have hsub_icc : Icc (b - 1) (c + 1) ⊆ Ioc 0 (2 * π * M) := fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have hcont_g : Continuous (fun x => TailDxT.dxyAux i j g (x, y) ^ 2) := by
        let e : Fin (i + j) → ℝ × ℝ := fun l => if (l : ℕ) < i then (1, 0) else (0, 1)
        exact (((ContinuousMultilinearMap.apply ℝ (fun _ : Fin (i + j) => ℝ × ℝ) ℝ e).continuous.comp
          (hg_cd.continuous_iteratedFDeriv (by simp))).comp (continuous_id.prodMk continuous_const)).pow 2
      have hrest_eq : ∫ x in Ioc 0 (2 * π * M), TailDxT.dxyAux i j g (x, y) ^ 2 =
          ∫ x in Icc (b - 1) (c + 1), TailDxT.dxyAux i j g (x, y) ^ 2 :=
        setIntegral_eq_of_subset_of_ae_sdiff_eq_zero (f := fun x => TailDxT.dxyAux i j g (x, y) ^ 2)
          measurableSet_Ioc.nullMeasurableSet hsub_icc
          (Eventually.of_forall fun x hx => by rw [hg_dxy_zero x hx.2]; ring)
      rw [hrest_eq]
      -- Pointwise Cauchy-Schwarz on `dxyAux_mul_fst`:
      have hpw : ∀ x : ℝ, TailDxT.dxyAux i j g (x, y) ^ 2 ≤
          ((m : ℝ) + 1) * ((2 : ℝ) ^ m * Mψ) ^ 2 *
            ∑ l ∈ Finset.range (i + 1), TailDxT.dxyAux l j w (x - s₀, y) ^ 2 := fun x => by
        have hwsh_cd : ContDiff ℝ ∞ (fun p : ℝ × ℝ => w (p.1 - s₀, p.2)) :=
          hw_cd.comp ((contDiff_fst.sub contDiff_const).prodMk contDiff_snd)
        have hmul := dxyAux_mul_fst i j (unitPlateau_smooth b c) hwsh_cd (x, y)
        have hdxy_sh : ∀ a : ℕ, TailDxT.dxyAux a j (fun p : ℝ × ℝ => w (p.1 - s₀, p.2)) (x, y) =
            TailDxT.dxyAux a j w (x - s₀, y) := fun a => by
          have hfn : (fun p : ℝ × ℝ => w (p.1 - s₀, p.2)) = fun p => w (p + (-s₀, 0)) :=
            funext fun p => by congr 1; apply Prod.ext <;> simp [sub_eq_add_neg]
          dsimp only [TailDxT.dxyAux]
          rw [hfn, iteratedFDeriv_comp_add_right]
          have hpt : (x, y) + (-s₀, (0 : ℝ)) = (x - s₀, y) := by apply Prod.ext <;> simp [sub_eq_add_neg]
          rw [hpt]
        have hcs : (∑ k ∈ Finset.range (i + 1), (i.choose k : ℝ) * iteratedDeriv k (unitPlateau b c) x *
            TailDxT.dxyAux (i - k) j w (x - s₀, y)) ^ 2 ≤
            ((i : ℝ) + 1) * ∑ k ∈ Finset.range (i + 1),
              ((i.choose k : ℝ) * iteratedDeriv k (unitPlateau b c) x * TailDxT.dxyAux (i - k) j w (x - s₀, y)) ^ 2 := by
          have h1 := sq_sum_le_card_mul_sum_sq (s := Finset.range (i + 1))
            (f := fun k => (i.choose k : ℝ) * iteratedDeriv k (unitPlateau b c) x * TailDxT.dxyAux (i - k) j w (x - s₀, y))
          simpa only [Finset.card_range, Nat.cast_add, Nat.cast_one] using h1
        have hterm_sq : ∀ k ∈ Finset.range (i + 1),
            ((i.choose k : ℝ) * iteratedDeriv k (unitPlateau b c) x * TailDxT.dxyAux (i - k) j w (x - s₀, y)) ^ 2 ≤
            ((2 : ℝ) ^ m * Mψ) ^ 2 * TailDxT.dxyAux (i - k) j w (x - s₀, y) ^ 2 := fun k hk => by
          have hki : k ≤ i := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
          have hch : (i.choose k : ℝ) ≤ (2 : ℝ) ^ m := by
            have h1 : i.choose k ≤ 2 ^ i := (Nat.choose_le_two_pow i k)
            have h2 : (i.choose k : ℝ) ≤ (2 : ℝ) ^ i := by exact_mod_cast h1
            exact h2.trans (pow_le_pow_right₀ (by norm_num) hi)
          have hψk : |iteratedDeriv k (unitPlateau b c) x| ≤ Mψ := hMψ_bd k (hki.trans hi) b c x
          have habs : |(i.choose k : ℝ) * iteratedDeriv k (unitPlateau b c) x| ≤ (2 : ℝ) ^ m * Mψ := by
            rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
            exact mul_le_mul hch hψk (abs_nonneg _) (by positivity)
          rw [mul_pow]
          exact mul_le_mul_of_nonneg_right (by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) habs 2) (sq_nonneg _)
        have hrev : ∑ k ∈ Finset.range (i + 1), TailDxT.dxyAux (i - k) j w (x - s₀, y) ^ 2 =
            ∑ l ∈ Finset.range (i + 1), TailDxT.dxyAux l j w (x - s₀, y) ^ 2 := by
          refine Finset.sum_nbij (fun k => i - k) (fun k hk => Finset.mem_range.2 (by
              have := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk); omega))
            (fun k₁ hk₁ k₂ hk₂ heq => by
              dsimp only at heq
              have h1 := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk₁)
              have h2 := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk₂); omega)
            (fun l hl => ⟨i - l, Finset.mem_range.2 (by have := Nat.lt_succ_iff.1 (Finset.mem_range.1 hl); omega), by
              dsimp only; have := Nat.lt_succ_iff.1 (Finset.mem_range.1 hl); omega⟩)
            (fun _ _ => rfl)
        have hrew : TailDxT.dxyAux i j g (x, y) = ∑ k ∈ Finset.range (i + 1),
            (i.choose k : ℝ) * iteratedDeriv k (unitPlateau b c) x * TailDxT.dxyAux (i - k) j w (x - s₀, y) := by
          dsimp only [g]; rw [hmul]
          exact Finset.sum_congr rfl fun k _ => by rw [hdxy_sh (i - k)]
        rw [hrew]
        calc _ ≤ ((i : ℝ) + 1) * ∑ k ∈ Finset.range (i + 1),
                ((2 : ℝ) ^ m * Mψ) ^ 2 * TailDxT.dxyAux (i - k) j w (x - s₀, y) ^ 2 :=
              hcs.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm_sq) (by positivity))
          _ = ((i : ℝ) + 1) * ((2 : ℝ) ^ m * Mψ) ^ 2 *
                ∑ l ∈ Finset.range (i + 1), TailDxT.dxyAux l j w (x - s₀, y) ^ 2 := by
              rw [← Finset.mul_sum, hrev]; ring
          _ ≤ ((m : ℝ) + 1) * ((2 : ℝ) ^ m * Mψ) ^ 2 *
                ∑ l ∈ Finset.range (i + 1), TailDxT.dxyAux l j w (x - s₀, y) ^ 2 := by
              have him : (i : ℝ) + 1 ≤ (m : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hi
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right him (sq_nonneg _))
                (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      have hcont_rhs : Continuous (fun x : ℝ => ∑ l ∈ Finset.range (i + 1), TailDxT.dxyAux l j w (x - s₀, y) ^ 2) :=
        continuous_finset_sum_aux _ fun l _ => by
          let e : Fin (l + j) → ℝ × ℝ := fun t => if (t : ℕ) < l then (1, 0) else (0, 1)
          exact (((ContinuousMultilinearMap.apply ℝ (fun _ : Fin (l + j) => ℝ × ℝ) ℝ e).continuous.comp
            (hw_cd.continuous_iteratedFDeriv (by simp))).comp
            ((continuous_id.sub continuous_const).prodMk continuous_const)).pow 2
      have hper_rhs : Function.Periodic (fun x : ℝ => ∑ l ∈ Finset.range (i + 1), TailDxT.dxyAux l j w (x - s₀, y) ^ 2) (2 * π * N') := fun x => by
        refine Finset.sum_congr rfl fun l _ => ?_
        have hfn : (fun p : ℝ × ℝ => w (p + (2 * π * N', 0))) = w :=
          funext fun p => by show w (p.1 + 2 * π * N', p.2 + 0) = w p; rw [add_zero]; exact hw_per p
        dsimp only [TailDxT.dxyAux]
        have h1 : iteratedFDeriv ℝ (l + j) w (x + 2 * π * N' - s₀, y) = iteratedFDeriv ℝ (l + j) w (x - s₀, y) := by
          have h2 : iteratedFDeriv ℝ (l + j) (fun p : ℝ × ℝ => w (p + (2 * π * N', 0))) (x - s₀, y) =
              iteratedFDeriv ℝ (l + j) w ((x - s₀, y) + (2 * π * N', 0)) := iteratedFDeriv_comp_add_right _ _ _
          rw [hfn] at h2
          have hpt : (x - s₀, y) + (2 * π * N', (0 : ℝ)) = (x + 2 * π * N' - s₀, y) := by
            apply Prod.ext <;> dsimp only [Prod.fst_add, Prod.snd_add] <;> ring
          rw [hpt] at h2; exact h2.symm
        rw [h1]
      have hint_g : IntegrableOn (fun x => TailDxT.dxyAux i j g (x, y) ^ 2) (Icc (b - 1) (c + 1)) volume :=
        hcont_g.continuousOn.integrableOn_compact isCompact_Icc
      have hint_r : IntegrableOn (fun x => ((m : ℝ) + 1) * ((2 : ℝ) ^ m * Mψ) ^ 2 *
          ∑ l ∈ Finset.range (i + 1), TailDxT.dxyAux l j w (x - s₀, y) ^ 2) (Icc (b - 1) (c + 1)) volume :=
        (continuous_const.mul hcont_rhs).continuousOn.integrableOn_compact isCompact_Icc
      have hper_int := integral_Icc_le_mul_period hP1 (by linarith : b - 1 ≤ c + 1) (by linarith)
        hcont_rhs (fun x => Finset.sum_nonneg fun _ _ => sq_nonneg _) hper_rhs
      have hshift_back : ∫ x in Ioc 0 (2 * π * N'),
            (∑ l ∈ Finset.range (i + 1), TailDxT.dxyAux l j w (x - s₀, y) ^ 2) =
          ∑ l ∈ Finset.range (i + 1), ∫ x in Ioc 0 (2 * π * N'), TailDxT.dxyAux l j w (x, y) ^ 2 := by
        have hsum_int : ∀ l ∈ Finset.range (i + 1),
            IntegrableOn (fun x => TailDxT.dxyAux l j w (x - s₀, y) ^ 2) (Ioc 0 (2 * π * N')) volume := fun l _ => by
          let e : Fin (l + j) → ℝ × ℝ := fun t => if (t : ℕ) < l then (1, 0) else (0, 1)
          have hc : Continuous (fun x => TailDxT.dxyAux l j w (x - s₀, y) ^ 2) :=
            (((ContinuousMultilinearMap.apply ℝ (fun _ : Fin (l + j) => ℝ × ℝ) ℝ e).continuous.comp
              (hw_cd.continuous_iteratedFDeriv (by simp))).comp
              ((continuous_id.sub continuous_const).prodMk continuous_const)).pow 2
          exact (hc.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
        rw [integral_finset_sum_aux' _ hsum_int]
        refine Finset.sum_congr rfl fun l _ => ?_
        have hper_l : Function.Periodic (fun x => TailDxT.dxyAux l j w (x, y) ^ 2) (2 * π * N') := fun x => by
          have hfn : (fun p : ℝ × ℝ => w (p + (2 * π * N', 0))) = w :=
            funext fun p => by show w (p.1 + 2 * π * N', p.2 + 0) = w p; rw [add_zero]; exact hw_per p
          dsimp only [TailDxT.dxyAux]
          have h1 : iteratedFDeriv ℝ (l + j) w (x + 2 * π * N', y) = iteratedFDeriv ℝ (l + j) w (x, y) := by
            have h2 : iteratedFDeriv ℝ (l + j) (fun p : ℝ × ℝ => w (p + (2 * π * N', 0))) (x, y) =
                iteratedFDeriv ℝ (l + j) w ((x, y) + (2 * π * N', 0)) := iteratedFDeriv_comp_add_right _ _ _
            rw [hfn] at h2; simpa only [Prod.mk_add_mk, add_zero] using h2.symm
          rw [h1]
        rw [← intervalIntegral.integral_of_le hP1.le, ← intervalIntegral.integral_of_le hP1.le,
          intervalIntegral.integral_comp_sub_right (fun x => TailDxT.dxyAux l j w (x, y) ^ 2) s₀,
          zero_sub, show 2 * π * N' - s₀ = -s₀ + 2 * π * N' by ring]
        simpa only [zero_add] using hper_l.intervalIntegral_add_eq (-s₀) 0
      calc ∫ x in Icc (b - 1) (c + 1), TailDxT.dxyAux i j g (x, y) ^ 2
          ≤ ∫ x in Icc (b - 1) (c + 1), ((m : ℝ) + 1) * ((2 : ℝ) ^ m * Mψ) ^ 2 *
              ∑ l ∈ Finset.range (i + 1), TailDxT.dxyAux l j w (x - s₀, y) ^ 2 :=
            setIntegral_mono_on hint_g hint_r measurableSet_Icc fun x _ => hpw x
        _ = ((m : ℝ) + 1) * ((2 : ℝ) ^ m * Mψ) ^ 2 *
              ∫ x in Icc (b - 1) (c + 1), ∑ l ∈ Finset.range (i + 1), TailDxT.dxyAux l j w (x - s₀, y) ^ 2 :=
            MeasureTheory.integral_const_mul _ _
        _ ≤ ((m : ℝ) + 1) * ((2 : ℝ) ^ m * Mψ) ^ 2 *
              ((K : ℝ) * ∑ l ∈ Finset.range (i + 1), ∫ x in Ioc 0 (2 * π * N'), TailDxT.dxyAux l j w (x, y) ^ 2) := by
            rw [← hshift_back]; exact mul_le_mul_of_nonneg_left hper_int (by positivity)
        _ = ((m : ℝ) + 1) * ((2 : ℝ) ^ m * Mψ) ^ 2 * (K : ℝ) *
              ∑ l ∈ Finset.range (i + 1), ∫ x in Ioc 0 (2 * π * N'), TailDxT.dxyAux l j w (x, y) ^ 2 := by ring
    -- Integrate `hy_bd` over `y ∈ cylE P.lo P.hi`:
    have hint_l : ∀ l ∈ Finset.range (i + 1),
        Integrable (fun q => TailDxT.dxyAux l j w q ^ 2) μ1 := fun l _ => by
      let e : Fin (l + j) → ℝ × ℝ := fun t => if (t : ℕ) < l then (1, 0) else (0, 1)
      have hc : Continuous (fun q => TailDxT.dxyAux l j w q ^ 2) :=
        ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin (l + j) => ℝ × ℝ) ℝ e).continuous.comp
          (hw_cd.continuous_iteratedFDeriv (by simp))).pow 2
      obtain ⟨M0, hM0⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
        (s := Icc 0 (2 * π * N') ×ˢ Icc (-P.hi) P.hi) hc.continuousOn
      refine (integrable_const (max M0 0)).mono' hc.aestronglyMeasurable ?_
      dsimp only [μ1]; rw [cylμ_eq_restrict]
      filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod hE_meas)] with q hq
      have hq' : q ∈ Icc 0 (2 * π * N') ×ˢ Icc (-P.hi) P.hi := by
        refine ⟨⟨hq.1.1.le, hq.1.2⟩, ?_⟩
        rcases hq.2 with h' | h' <;> exact ⟨by linarith [h'.1, hP.lo_pos, hP.lo_lt_hi], by linarith [h'.2, hP.lo_pos, hP.lo_lt_hi]⟩
      exact (hM0 q hq').trans (le_max_left _ _)
    have hint_y_lhs : IntegrableOn (fun y => ∫ x in Ioc 0 (2 * π * M), TailDxT.dxyAux i j W (x, y) ^ 2)
        (cylE P.lo P.hi) volume := hint2.integral_prod_right
    have hint_y_l : ∀ l ∈ Finset.range (i + 1),
        IntegrableOn (fun y => ∫ x in Ioc 0 (2 * π * N'), TailDxT.dxyAux l j w (x, y) ^ 2)
          (cylE P.lo P.hi) volume := fun l hl => (hint_l l hl).integral_prod_right
    have hint_y_rhs : IntegrableOn (fun y => ((m : ℝ) + 1) * ((2 : ℝ) ^ m * Mψ) ^ 2 * (K : ℝ) *
        ∑ l ∈ Finset.range (i + 1), ∫ x in Ioc 0 (2 * π * N'), TailDxT.dxyAux l j w (x, y) ^ 2)
        (cylE P.lo P.hi) volume :=
      (integrable_finset_sum_aux' _ hint_y_l).const_mul _
    calc ∫ y in cylE P.lo P.hi, ∫ x in Ioc 0 (2 * π * M), TailDxT.dxyAux i j W (x, y) ^ 2
        ≤ ∫ y in cylE P.lo P.hi, ((m : ℝ) + 1) * ((2 : ℝ) ^ m * Mψ) ^ 2 * (K : ℝ) *
            ∑ l ∈ Finset.range (i + 1), ∫ x in Ioc 0 (2 * π * N'), TailDxT.dxyAux l j w (x, y) ^ 2 :=
          setIntegral_mono_on hint_y_lhs hint_y_rhs hE_meas hy_bd
      _ = ((m : ℝ) + 1) * ((2 : ℝ) ^ m * Mψ) ^ 2 * (K : ℝ) *
            ∑ l ∈ Finset.range (i + 1), ∫ y in cylE P.lo P.hi,
              ∫ x in Ioc 0 (2 * π * N'), TailDxT.dxyAux l j w (x, y) ^ 2 := by
          rw [MeasureTheory.integral_const_mul, integral_finset_sum_aux' _ hint_y_l]
      _ = ((m : ℝ) + 1) * ((2 : ℝ) ^ m * Mψ) ^ 2 * (K : ℝ) *
            ∑ l ∈ Finset.range (i + 1), ∫ q, TailDxT.dxyAux l j w q ^ 2 ∂μ1 := by
          congr 1; refine Finset.sum_congr rfl fun l hl => ?_
          exact (MeasureTheory.integral_prod_symm _ (hint_l l hl)).symm
  -- Sum `hterm_bd` over `i + j ≤ m` and conclude via `HmCylJ_of_contDiff`!
  rw [hmLe_iff_hmCylJ M hP]
  have hCsh_pos : 0 < C_sh := by rw [hCsh_def]; positivity
  refine HmCylJ_of_contDiff hP2 hP.lo_pos hP.lo_lt_hi m m (hW_cd.of_le (by simp)) hW_per (by positivity) ?_
  have hmin_eq : ∀ i, min m (m - i) = m - i := fun i => min_eq_right (Nat.sub_le m i)
  simp_rw [hmin_eq]
  have hsum_step : ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m - i + 1),
      ∑ l ∈ Finset.range (i + 1), ∫ q, TailDxT.dxyAux l j w q ^ 2 ∂μ1 ≤
      ((m : ℝ) + 1) * ∑ l ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m - l + 1),
        ∫ q, TailDxT.dxyAux l j w q ^ 2 ∂μ1 := by
    have hinner : ∀ i ∈ Finset.range (m + 1),
        ∑ j ∈ Finset.range (m - i + 1), ∑ l ∈ Finset.range (i + 1), ∫ q, TailDxT.dxyAux l j w q ^ 2 ∂μ1 ≤
        ∑ l ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m - l + 1), ∫ q, TailDxT.dxyAux l j w q ^ 2 ∂μ1 := by
      intro i hi
      have hi_le : i ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
      rw [Finset.sum_comm]
      refine (Finset.sum_le_sum fun l hl => ?_).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ hi_le))
          (fun _ _ _ => Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _))
      have hli : l ≤ i := Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
        (fun _ _ _ => integral_nonneg fun _ => sq_nonneg _)
    calc ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m - i + 1),
            ∑ l ∈ Finset.range (i + 1), ∫ q, TailDxT.dxyAux l j w q ^ 2 ∂μ1
        ≤ ∑ _i ∈ Finset.range (m + 1), ∑ l ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m - l + 1),
            ∫ q, TailDxT.dxyAux l j w q ^ 2 ∂μ1 := Finset.sum_le_sum hinner
      _ = ((m : ℝ) + 1) * _ := by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; rfl
  calc ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m - i + 1), ∫ q, TailDxT.dxyAux i j W q ^ 2 ∂μ2
      ≤ ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m - i + 1),
          ((m : ℝ) + 1) * ((2 : ℝ) ^ m * Mψ) ^ 2 * (K : ℝ) *
            ∑ l ∈ Finset.range (i + 1), ∫ q, TailDxT.dxyAux l j w q ^ 2 ∂μ1 :=
        Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj =>
          hterm_bd i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)) j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))
    _ = ((m : ℝ) + 1) * ((2 : ℝ) ^ m * Mψ) ^ 2 * (K : ℝ) *
          ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m - i + 1),
            ∑ l ∈ Finset.range (i + 1), ∫ q, TailDxT.dxyAux l j w q ^ 2 ∂μ1 := by
        simp_rw [← Finset.mul_sum]
    _ ≤ ((m : ℝ) + 1) * ((2 : ℝ) ^ m * Mψ) ^ 2 * (K : ℝ) *
          (((m : ℝ) + 1) * B ^ 2) :=
        mul_le_mul_of_nonneg_left (hsum_step.trans (mul_le_mul_of_nonneg_left hw_dxy_sum (by positivity))) (by positivity)
    _ = (C_sh * √(K : ℝ) * B) ^ 2 := by
        have hsq : (C_sh * √(K : ℝ) * B) ^ 2 = C_sh ^ 2 * (√(K : ℝ) ^ 2) * B ^ 2 := by ring
        rw [hsq, Real.sq_sqrt (Nat.cast_nonneg K), hCsh_def]; ring

/-- Sobolev embedding for `HmGraph N P m u η` (`m ≥ 4`, `N ≥ N₀ > 0`):
gives `CmLe P (m - 2) u (C_sob * η)` with `C_sob` independent of `N ≥ N₀`! -/
lemma hmGraph_cmLe {P : Profile} (hP : P.IsStrip) (m : ℕ) (hm : 4 ≤ m) {N₀ : ℝ} (hN₀ : 0 < N₀) :
    ∃ C_sob : ℝ, 0 < C_sob ∧ ∀ {N η : ℝ} {u : ℝ × ℝ → ℝ}, N₀ ≤ N → 0 ≤ η →
      HmGraph N P m u η → CmLe P (m - 2) u (C_sob * η) := by
  obtain ⟨C_sob, hCsob_pos, hSob⟩ :=
    CylSobolev.contDiffOn_and_CmLe_of_Hm (P₀ := 2 * π * N₀) (by positivity) hP.lo_pos hP.lo_lt_hi m (by omega)
  refine ⟨C_sob, hCsob_pos, fun {N η u} hN hη hu => ?_⟩
  have hN_pos : 0 < N := lt_of_lt_of_le hN₀ hN
  have hP_pos : 0 < 2 * π * N := by positivity
  have hP_ge : 2 * π * N₀ ≤ 2 * π * N := mul_le_mul_of_nonneg_left hN (by positivity)
  have hE_eq : P.E = cylE P.lo P.hi := profile_E_eq_union hP
  have hcyl := (hmLe_iff_hmCylJ N hP m u η).1 hu.bound
  rw [HmCylJ_iff_exists_weakDeriv hP_pos hP.lo_pos hP.lo_lt_hi m m hη] at hcyl
  obtain ⟨hint, g, hg_mem, hg_weak, hsum⟩ := hcyl
  have hsob := hSob (2 * π * N) hP_ge u η hη (fun x y => hu.per (x, y))
    (by rw [← hE_eq]; exact hu.c1.continuousOn) hint g
    (fun i hi j hj => hg_mem i hi j (le_min (by omega) hj))
    (fun i hi j hj => hg_weak i hi j (le_min (by omega) hj))
    (by
      refine le_trans ?_ hsum
      refine Finset.sum_le_sum fun i _ => ?_
      have hmin : m - i ≤ min m (m - i) := le_min (Nat.sub_le m i) le_rfl
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ hmin))
        (fun _ _ _ => integral_nonneg fun _ => sq_nonneg _))
  rw [← hE_eq] at hsob
  exact ⟨hsob.1, hsob.2.1⟩

/-- `K = 1` forward rescaling wrapper `HmLe N P m f η → HmLe (N / lam) P m (f(lam ·)) (s * η)`. -/
lemma hmLe_rescale_up_1 {P : Profile} (hP : P.IsStrip) {N lam η : ℝ} {m : ℕ}
    (hN : 0 < N) (hlam : 0 < lam) {f : ℝ × ℝ → ℝ} (hf_per : PerX N f) (hf : HmLe N P m f η) :
    HmLe (N / lam) P m (fun q => f (lam * q.1, q.2)) (max (lam ^ m / √lam) (1 / √lam) * η) := by
  have h := hmLeJ_rescale_up (K := 1) hP hN hlam le_rfl hf_per hf
  dsimp only at h
  rw [Nat.cast_one, one_mul, Real.sqrt_one, one_mul] at h
  exact h

/-- `K = 1` backward rescaling wrapper `HmLe (N / lam) P m gt A → HmLe N P m (gt(· / lam)) (r * A)`. -/
lemma hmLe_rescale_down_1 {P : Profile} (hP : P.IsStrip) {N lam A : ℝ} {m : ℕ}
    (hN : 0 < N) (hlam : 0 < lam) {gt : ℝ × ℝ → ℝ} (hgt_per : PerX (N / lam) gt)
    (hgt : HmLe (N / lam) P m gt A) :
    HmLe N P m (fun q => gt (q.1 / lam, q.2)) (max (√lam) (√lam / lam ^ m) * A) := by
  have h := hmLeJ_rescale_down (K := 1) hP hN hlam le_rfl hgt_per
    (by rw [Nat.cast_one, one_mul]; exact hgt)
  dsimp only at h
  rw [Nat.cast_one, Real.sqrt_one, inv_one, one_mul] at h
  exact h

/-! ### Section 2: Step 0 (Smooth Approximation Stability) and Step 1 (Tail `O((√N + 1)/d₀)` Bound) -/

/-- Step 0 (`HmLe2 N P (m - 1)`): replacing `u` by a smooth approximant `v` changes
`graphVel ϱ k P lam (Z + u)` by at most `C_app * η_v` in `HmLe2 N P (m - 1)`
(uniform in `N ≥ N₀`, `lam ∈ [lam_lo, lam_hi]`, and `KindOK (4 * (P.hi + 1)) k`). -/
private lemma graphVel_approx_smooth_HmLe2 (ϱ : GevreyBump) {P : Profile} (hP : P.IsStrip)
    (m : ℕ) (hm : 8 ≤ m) {N₀ lam_lo lam_hi : ℝ}
    (hN₀ : 0 < N₀) (hlam_lo : 0 < lam_lo) (hlam_hi : lam_lo ≤ lam_hi) :
    ∃ C_app ε_a η_a : ℝ, 0 < C_app ∧ 0 < ε_a ∧ 0 < η_a ∧
      ∀ {N lam η_v : ℝ} {k : Option ℝ} {Z u v : ℝ × ℝ → ℝ},
        N₀ ≤ N → KindOK (4 * (P.hi + 1)) k →
        lam_lo ≤ lam → lam ≤ lam_hi → 0 ≤ η_v → η_v ≤ η_a →
        PerX N Z → CmLe P (m + 2) Z ε_a →
        HmGraph N P m u η_a →
        ContDiff ℝ ∞ v → PerX N v → HmLe N P m (fun q => u q - v q) η_v →
        HmLe2 N P (m - 1) (fun q =>
          graphVel ϱ k P lam (fun p => Z p + u p) q - graphVel ϱ k P lam (fun p => Z p + v p) q)
          (C_app * η_v) := by
  have hlam_hi_pos : 0 < lam_hi := lt_of_lt_of_le hlam_lo hlam_hi
  have hN₀' : 0 < N₀ / lam_hi := div_pos hN₀ hlam_hi_pos
  have hp_zero : ∀ y : ℝ, |y| ∉ Ioo P.lo P.hi → P.p y = 0 := fun y hy => by
    have h1 := hP.φ_zero |y| (abs_nonneg y) hy
    rcases le_total 0 y with h | h
    · rw [abs_of_nonneg h] at h1; simp [Profile.p, h1]
    · rw [abs_of_nonpos h, hP.φ_even] at h1; simp [Profile.p, h1]
  obtain ⟨C_cut, ε_cut, hCcut_pos, hεcut_pos, _, hCut⟩ :=
    MultiVel.velCut_diff_and_quad_diff_Hm ϱ hP.lo_pos hP.lo_lt_hi hN₀' (profile_p_smooth hP) hp_zero (m - 1) (by omega)
  obtain ⟨C_full, ε_full, hCfull_pos, hεfull_pos, _, hFull⟩ :=
    MultiVel.velFull_diff_and_quad_diff_Hm ϱ hP.lo_pos hP.lo_lt_hi hN₀' (profile_p_smooth hP) hp_zero (m - 1) (by omega)
  obtain ⟨C_ext, hCext_pos, hExt⟩ := StripExt.stripExtOp_contDiff_and_bound hP.lo_pos hP.lo_lt_hi (m + 1)
  obtain ⟨C_ext2, hCext2_pos, hExt2⟩ := StripExt.stripExtOp_contDiff_and_bound hP.lo_pos hP.lo_lt_hi 2
  obtain ⟨C_sob, hCsob_pos, hSob⟩ := hmGraph_cmLe hP m (by omega) hN₀'
  obtain ⟨C_t, ε_t, hCt_pos, hεt_pos, hεt_4, hTail0⟩ :=
    SmoothVel.velCut_tail_bound ϱ hP.lo_pos hP.lo_lt_hi (profile_p_smooth hP) hp_zero 0
  -- Rescaling constants on `[lam_lo, lam_hi]`:
  obtain ⟨S_cm, hScm_def⟩ : ∃ x : ℝ, x = (max 1 lam_hi) ^ (m + 2) := ⟨_, rfl⟩
  have hScm_pos : 0 < S_cm := by rw [hScm_def]; positivity
  obtain ⟨S_up, hSup_def⟩ : ∃ x : ℝ, x = max (max 1 lam_hi ^ m / √lam_lo) (1 / √lam_lo) := ⟨_, rfl⟩
  have hSup_pos : 0 < S_up := by
    rw [hSup_def]; exact lt_of_lt_of_le (by positivity) (le_max_right _ _)
  obtain ⟨S_dn, hSdn_def⟩ : ∃ x : ℝ, x = max (√lam_hi) (√lam_hi / lam_lo ^ (m - 1)) := ⟨_, rfl⟩
  have hSdn_pos : 0 < S_dn := by
    rw [hSdn_def]; exact lt_of_lt_of_le (by positivity) (le_max_left _ _)
  obtain ⟨ε₀, hε₀_def⟩ : ∃ x : ℝ, x = min (min ε_cut ε_full) (min (min ε_t (1 / 4)) (P.lo / 2)) := ⟨_, rfl⟩
  have hε₀_pos : 0 < ε₀ := by
    rw [hε₀_def]; exact lt_min (lt_min hεcut_pos hεfull_pos) (lt_min (lt_min hεt_pos (by norm_num)) (by linarith [hP.lo_pos]))
  obtain ⟨ε_a, hεa_def⟩ : ∃ x : ℝ, x = ε₀ / (4 * (C_ext + 1) * S_cm + 1) := ⟨_, rfl⟩
  have hεa_pos : 0 < ε_a := by rw [hεa_def]; exact div_pos hε₀_pos (by positivity)
  obtain ⟨η_a, hηa_def⟩ : ∃ x : ℝ, x = ε₀ / (4 * (C_ext2 + 1) * (C_sob + 1) * S_up + 1) := ⟨_, rfl⟩
  have hηa_pos : 0 < η_a := by rw [hηa_def]; exact div_pos hε₀_pos (by positivity)
  obtain ⟨C_app, hCapp_def⟩ : ∃ x : ℝ, x = S_dn * max C_cut C_full * S_up := ⟨_, rfl⟩
  refine ⟨C_app, ε_a, η_a, by rw [hCapp_def]; positivity, hεa_pos, hηa_pos, ?_⟩
  intro N lam η_v k Z u v hN hk hlam_l hlam_h hηv0 hηv_le hZ_per hZ_cm hu hv_cd hv_per huv_hm
  have hN_pos : 0 < N := lt_of_lt_of_le hN₀ hN
  have hlam : 0 < lam := lt_of_lt_of_le hlam_lo hlam_l
  have hN'_ge : N₀ / lam_hi ≤ N / lam := div_le_div₀ hN_pos.le hN hlam hlam_h
  have hN'_pos : 0 < N / lam := div_pos hN_pos hlam
  have hE_eq : P.E = Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi := profile_E_eq_union hP
  -- Rescaled functions at `lam = 1`, period `N' = N / lam`:
  let Zt : ℝ × ℝ → ℝ := fun p => Z (lam * p.1, p.2)
  let ut : ℝ × ℝ → ℝ := fun p => u (lam * p.1, p.2)
  let vt : ℝ × ℝ → ℝ := fun p => v (lam * p.1, p.2)
  have hper_sc : ∀ f : ℝ × ℝ → ℝ, PerX N f → PerX (N / lam) (fun p => f (lam * p.1, p.2)) := fun f hf p => by
    dsimp only
    rw [show lam * (p.1 + 2 * π * (N / lam)) = lam * p.1 + 2 * π * N by field_simp [hlam.ne']]
    exact hf (lam * p.1, p.2)
  have hZt_per : PerX (N / lam) Zt := hper_sc Z hZ_per
  have hut_per : PerX (N / lam) ut := hper_sc u hu.per
  have hvt_per : PerX (N / lam) vt := hper_sc v hv_per
  have hsc_up_le : ∀ r : ℕ, r ≤ m → max (lam ^ r / √lam) (1 / √lam) ≤ S_up := fun r hr => by
    rw [hSup_def]
    refine max_le_max ?_ (div_le_div_of_nonneg_left zero_le_one (Real.sqrt_pos.2 hlam_lo) (Real.sqrt_le_sqrt hlam_l))
    have h1 : lam ^ r ≤ max 1 lam_hi ^ m :=
      (pow_le_pow_left₀ hlam.le (hlam_h.trans (le_max_right 1 lam_hi)) r).trans
        (pow_le_pow_right₀ (le_max_left 1 lam_hi) hr)
    exact div_le_div₀ (by positivity) h1 (Real.sqrt_pos.2 hlam_lo) (Real.sqrt_le_sqrt hlam_l)
  have hZt_cm : CmLe P (m + 1) Zt (S_cm * ε_a) := by
    have h1 := cmLe_scaleX hP (c := lam) (cmLe_mono_order (by omega : m + 1 ≤ m + 2) hZ_cm)
    refine cmLe_mono_C ?_ h1
    have hml : (max 1 |lam|) ^ (m + 1) ≤ S_cm := by
      rw [hScm_def, abs_of_pos hlam]
      exact (pow_le_pow_left₀ (by positivity) (max_le_max_left 1 hlam_h) (m + 1)).trans
        (pow_le_pow_right₀ (le_max_left 1 lam_hi) (by omega))
    exact mul_le_mul_of_nonneg_right hml hεa_pos.le
  have hut_hm : HmLe (N / lam) P m ut (S_up * η_a) :=
    hmLe_mono_C' hP (by positivity) (mul_le_mul_of_nonneg_right (hsc_up_le m le_rfl) hηa_pos.le)
      (hmLe_rescale_up_1 hP hN_pos hlam hu.per hu.bound)
  have huvt_hm : HmLe (N / lam) P m (fun p => ut p - vt p) (S_up * η_v) :=
    hmLe_mono_C' hP (by positivity) (mul_le_mul_of_nonneg_right (hsc_up_le m le_rfl) hηv0)
      (hmLe_rescale_up_1 hP hN_pos hlam (fun p => by rw [hu.per p, hv_per p]) huv_hm)
  have hvt_hm : HmLe (N / lam) P m vt (2 * S_up * η_a) := by
    have h1 := hmLe_sub' hN'_pos hP (by positivity) (by positivity) hut_hm huvt_hm
    refine hmLe_mono_C' hP (by positivity) ?_ (hmLe_congr_E' hN'_pos hP (fun p _ => by ring) h1)
    have : S_up * η_v ≤ S_up * η_a := mul_le_mul_of_nonneg_left hηv_le hSup_pos.le
    linarith
  have hut_gr : HmGraph (N / lam) P m ut (2 * S_up * η_a) :=
    ⟨hut_per, hu.c1.comp ((contDiff_const.mul contDiff_fst).prodMk contDiff_snd).contDiffOn (fun p hp => ⟨trivial, hp.2⟩),
      hmLe_mono_C' hP (by positivity) (by linarith [mul_pos hSup_pos hηa_pos]) hut_hm⟩
  have hvt_gr : HmGraph (N / lam) P m vt (2 * S_up * η_a) :=
    ⟨hvt_per, ((hv_cd.comp ((contDiff_const.mul contDiff_fst).prodMk contDiff_snd)).of_le
      (show ((1 : ℕ) : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)).contDiffOn, hvt_hm⟩
  have hut_cm2 : CmLe P 2 ut (C_sob * (2 * S_up * η_a)) :=
    cmLe_mono_order (by omega) (hSob hN'_ge (by positivity) hut_gr)
  have hvt_cm2 : CmLe P 2 vt (C_sob * (2 * S_up * η_a)) :=
    cmLe_mono_order (by omega) (hSob hN'_ge (by positivity) hvt_gr)
  -- Strip extensions (opaque local variables):
  obtain ⟨Ze, hZe_def⟩ : ∃ f : ℝ × ℝ → ℝ, f = StripExt.stripExtOp P.lo P.hi hP.lo_pos hP.lo_lt_hi (m + 1) Zt := ⟨_, rfl⟩
  obtain ⟨ue, hue_def⟩ : ∃ f : ℝ × ℝ → ℝ, f = StripExt.stripExtOp P.lo P.hi hP.lo_pos hP.lo_lt_hi 2 ut := ⟨_, rfl⟩
  obtain ⟨ve, hve_def⟩ : ∃ f : ℝ × ℝ → ℝ, f = StripExt.stripExtOp P.lo P.hi hP.lo_pos hP.lo_lt_hi 2 vt := ⟨_, rfl⟩
  have hZe_props : ContDiff ℝ (m + 1 : ℕ) Ze ∧ ∀ l ≤ m + 1, ∀ q, ‖iteratedFDeriv ℝ l Ze q‖ ≤ C_ext * (S_cm * ε_a) := by
    rw [hZe_def]; exact hExt Zt _ (by positivity) (by rw [← hE_eq]; exact hZt_cm.1) (by rw [← hE_eq]; exact hZt_cm.2)
  have hue_props : ContDiff ℝ (2 : ℕ) ue ∧ ∀ l ≤ 2, ∀ q, ‖iteratedFDeriv ℝ l ue q‖ ≤ C_ext2 * (C_sob * (2 * S_up * η_a)) := by
    rw [hue_def]; exact hExt2 ut _ (by positivity) (by rw [← hE_eq]; exact hut_cm2.1) (by rw [← hE_eq]; exact hut_cm2.2)
  have hve_props : ContDiff ℝ (2 : ℕ) ve ∧ ∀ l ≤ 2, ∀ q, ‖iteratedFDeriv ℝ l ve q‖ ≤ C_ext2 * (C_sob * (2 * S_up * η_a)) := by
    rw [hve_def]; exact hExt2 vt _ (by positivity) (by rw [← hE_eq]; exact hvt_cm2.1) (by rw [← hE_eq]; exact hvt_cm2.2)
  have hZe_per : ∀ x y, Ze (x + 2 * π * (N / lam), y) = Ze (x, y) := fun x y => by
    rw [hZe_def]; exact StripExt.stripExtOp_perX hP.lo_pos hP.lo_lt_hi (m + 1) (2 * π * (N / lam)) hZt_per (x, y)
  have hue_per : ∀ x y, ue (x + 2 * π * (N / lam), y) = ue (x, y) := fun x y => by
    rw [hue_def]; exact StripExt.stripExtOp_perX hP.lo_pos hP.lo_lt_hi 2 (2 * π * (N / lam)) hut_per (x, y)
  have hve_per : ∀ x y, ve (x + 2 * π * (N / lam), y) = ve (x, y) := fun x y => by
    rw [hve_def]; exact StripExt.stripExtOp_perX hP.lo_pos hP.lo_lt_hi 2 (2 * π * (N / lam)) hvt_per (x, y)
  have hZe_eq : ∀ q ∈ (univ : Set ℝ) ×ˢ P.E, Ze q = Zt q := fun q hq => by
    rw [hZe_def]; exact StripExt.stripExtOp_eq_of_mem hP.lo_pos hP.lo_lt_hi (m + 1) Zt (by rw [← hE_eq]; exact hq.2)
  have hue_eq : ∀ q ∈ (univ : Set ℝ) ×ˢ P.E, ue q = ut q := fun q hq => by
    rw [hue_def]; exact StripExt.stripExtOp_eq_of_mem hP.lo_pos hP.lo_lt_hi 2 ut (by rw [← hE_eq]; exact hq.2)
  have hve_eq : ∀ q ∈ (univ : Set ℝ) ×ˢ P.E, ve q = vt q := fun q hq => by
    rw [hve_def]; exact StripExt.stripExtOp_eq_of_mem hP.lo_pos hP.lo_lt_hi 2 vt (by rw [← hE_eq]; exact hq.2)
  -- Smallness inequalities for `MultiVel` (`δ, δ_fg, η ≤ ε₀ / 2`):
  have hδZ_le : C_ext * (S_cm * ε_a) ≤ ε₀ / 4 := by
    have h1 : ε_a * (4 * (C_ext + 1) * S_cm + 1) = ε₀ := by rw [hεa_def]; field_simp
    have h2 : 4 * (C_ext * (S_cm * ε_a)) ≤ ε_a * (4 * (C_ext + 1) * S_cm + 1) := by
      have : ε_a * (4 * (C_ext + 1) * S_cm + 1) - 4 * (C_ext * (S_cm * ε_a)) = 4 * S_cm * ε_a + ε_a := by ring
      have hpos : 0 ≤ 4 * S_cm * ε_a + ε_a := by positivity
      linarith
    linarith
  have hδuv_le : C_ext2 * (C_sob * (2 * S_up * η_a)) ≤ ε₀ / 2 := by
    have h1 : η_a * (4 * (C_ext2 + 1) * (C_sob + 1) * S_up + 1) = ε₀ := by rw [hηa_def]; field_simp
    have h2 : 2 * (C_ext2 * (C_sob * (2 * S_up * η_a))) ≤ η_a * (4 * (C_ext2 + 1) * (C_sob + 1) * S_up + 1) := by
      have : η_a * (4 * (C_ext2 + 1) * (C_sob + 1) * S_up + 1) - 2 * (C_ext2 * (C_sob * (2 * S_up * η_a))) =
          4 * C_ext2 * S_up * η_a + 4 * C_sob * S_up * η_a + 4 * S_up * η_a + η_a := by ring
      have hpos : 0 ≤ 4 * C_ext2 * S_up * η_a + 4 * C_sob * S_up * η_a + 4 * S_up * η_a + η_a := by positivity
      linarith
    linarith
  have hηuv_le : 2 * S_up * η_a ≤ ε₀ / 2 := by
    have h1 : η_a * (4 * (C_ext2 + 1) * (C_sob + 1) * S_up + 1) = ε₀ := by rw [hηa_def]; field_simp
    have h2 : 2 * (2 * S_up * η_a) ≤ η_a * (4 * (C_ext2 + 1) * (C_sob + 1) * S_up + 1) := by
      have : η_a * (4 * (C_ext2 + 1) * (C_sob + 1) * S_up + 1) - 2 * (2 * S_up * η_a) =
          4 * C_ext2 * C_sob * S_up * η_a + 4 * C_ext2 * S_up * η_a + 4 * C_sob * S_up * η_a + η_a := by ring
      have hpos : 0 ≤ 4 * C_ext2 * C_sob * S_up * η_a + 4 * C_ext2 * S_up * η_a + 4 * C_sob * S_up * η_a + η_a := by positivity
      linarith
    linarith
  have hScmε_le : S_cm * ε_a ≤ ε₀ / 4 := by
    have h1 : ε_a * (4 * (C_ext + 1) * S_cm + 1) = ε₀ := by rw [hεa_def]; field_simp
    have h2 : 4 * (S_cm * ε_a) ≤ ε_a * (4 * (C_ext + 1) * S_cm + 1) := by
      have : ε_a * (4 * (C_ext + 1) * S_cm + 1) - 4 * (S_cm * ε_a) = 4 * C_ext * S_cm * ε_a + ε_a := by ring
      have hpos : 0 ≤ 4 * C_ext * S_cm * ε_a + ε_a := by positivity
      linarith
    linarith
  have hCsobη_le : C_sob * (2 * S_up * η_a) ≤ ε₀ / 2 := by
    have h1 : η_a * (4 * (C_ext2 + 1) * (C_sob + 1) * S_up + 1) = ε₀ := by rw [hηa_def]; field_simp
    have h2 : 2 * (C_sob * (2 * S_up * η_a)) ≤ η_a * (4 * (C_ext2 + 1) * (C_sob + 1) * S_up + 1) := by
      have : η_a * (4 * (C_ext2 + 1) * (C_sob + 1) * S_up + 1) - 2 * (C_sob * (2 * S_up * η_a)) =
          4 * C_ext2 * C_sob * S_up * η_a + 4 * C_ext2 * S_up * η_a + 4 * S_up * η_a + η_a := by ring
      have hpos : 0 ≤ 4 * C_ext2 * C_sob * S_up * η_a + 4 * C_ext2 * S_up * η_a + 4 * S_up * η_a + η_a := by positivity
      linarith
    linarith
  have hε₀_cut : ε₀ ≤ ε_cut := by rw [hε₀_def]; exact (min_le_left _ _).trans (min_le_left _ _)
  have hε₀_full : ε₀ ≤ ε_full := by rw [hε₀_def]; exact (min_le_left _ _).trans (min_le_right _ _)
  have hε₀_t : ε₀ ≤ ε_t := by rw [hε₀_def]; exact (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hε₀_4 : ε₀ ≤ 1 / 4 := by rw [hε₀_def]; exact (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hε₀_lo : ε₀ ≤ P.lo / 2 := by rw [hε₀_def]; exact (min_le_right _ _).trans (min_le_right _ _)
  -- `HmCylJ` bounds for `ue`, `ve`, `ue - ve` at order `m - 1`:
  have hue_hm : HmCylJ (2 * π * (N / lam)) P.lo P.hi (m - 1) (m - 1) ue (2 * S_up * η_a) :=
    (hmLe_iff_hmCylJ (N / lam) hP _ _ _).1
      (hmLe_congr_E' hN'_pos hP (fun q hq => (hue_eq q ⟨trivial, hq⟩).symm)
        (hmLe_mono_order (by omega : m - 1 ≤ m) hut_gr.bound))
  have hve_hm : HmCylJ (2 * π * (N / lam)) P.lo P.hi (m - 1) (m - 1) ve (2 * S_up * η_a) :=
    (hmLe_iff_hmCylJ (N / lam) hP _ _ _).1
      (hmLe_congr_E' hN'_pos hP (fun q hq => (hve_eq q ⟨trivial, hq⟩).symm)
        (hmLe_mono_order (by omega : m - 1 ≤ m) hvt_hm))
  have huve_hm : HmCylJ (2 * π * (N / lam)) P.lo P.hi (m - 1) (m - 1) (fun q => ue q - ve q) (S_up * η_v) :=
    (hmLe_iff_hmCylJ (N / lam) hP _ _ _).1
      (hmLe_congr_E' hN'_pos hP (fun q hq => by rw [hue_eq q ⟨trivial, hq⟩, hve_eq q ⟨trivial, hq⟩])
        (hmLe_mono_order (by omega : m - 1 ≤ m) huvt_hm))
  -- Identify `graphVel ϱ k P 1 (Zt + ut) - graphVel ϱ k P 1 (Zt + vt)` on `P.E` with `velCut` / `limUnder velCut`:
  have hZu_cm : CmLe P 2 (fun q => Zt q + ut q) ε₀ :=
    cmLe_mono_C (by linarith) (cmLe_add hP (cmLe_mono_order (by omega) hZt_cm) hut_cm2)
  have hZv_cm : CmLe P 2 (fun q => Zt q + vt q) ε₀ :=
    cmLe_mono_C (by linarith) (cmLe_add hP (cmLe_mono_order (by omega) hZt_cm) hvt_cm2)
  have hZu_ok := graphOK_of_cmLe_small' hP (by omega) hε₀_pos.le hε₀_lo (by linarith) hZu_cm
  have hZv_ok := graphOK_of_cmLe_small' hP (by omega) hε₀_pos.le hε₀_lo (by linarith) hZv_cm
  have hZue_bd2 : ∀ l ≤ 2, ∀ q, ‖iteratedFDeriv ℝ l (fun p => Ze p + ue p) q‖ ≤ ε₀ := fun l hl q => by
    change ‖iteratedFDeriv ℝ l (Ze + ue) q‖ ≤ ε₀
    rw [iteratedFDeriv_add_apply ((hZe_props.1.of_le (Nat.cast_le.2 (by omega))).contDiffAt)
      ((hue_props.1.of_le (Nat.cast_le.2 hl)).contDiffAt)]
    exact (norm_add_le _ _).trans ((add_le_add (hZe_props.2 l (by omega) q) (hue_props.2 l hl q)).trans (by linarith))
  have hZve_bd2 : ∀ l ≤ 2, ∀ q, ‖iteratedFDeriv ℝ l (fun p => Ze p + ve p) q‖ ≤ ε₀ := fun l hl q => by
    change ‖iteratedFDeriv ℝ l (Ze + ve) q‖ ≤ ε₀
    rw [iteratedFDeriv_add_apply ((hZe_props.1.of_le (Nat.cast_le.2 (by omega))).contDiffAt)
      ((hve_props.1.of_le (Nat.cast_le.2 hl)).contDiffAt)]
    exact (norm_add_le _ _).trans ((add_le_add (hZe_props.2 l (by omega) q) (hve_props.2 l hl q)).trans (by linarith))
  -- Prove `HmLe2 (N / lam) P (m - 1)` for `graphVel k 1 (Zt + ut) - graphVel k 1 (Zt + vt)` bounded by `max C_cut C_full * (S_up * η_v)`:
  have hres_1 : HmLe2 (N / lam) P (m - 1) (fun q =>
      graphVel ϱ k P 1 (fun p => Zt p + ut p) q - graphVel ϱ k P 1 (fun p => Zt p + vt p) q)
      (max C_cut C_full * (S_up * η_v)) := by
    cases k with
    | some d =>
      have hd : 4 * (P.hi + 1) ≤ d := hk
      have hmv := hCut (N / lam) d hN'_ge hd Ze ue ve (C_ext * (S_cm * ε_a))
        (C_ext2 * (C_sob * (2 * S_up * η_a))) (2 * S_up * η_a) (S_up * η_v)
        (by positivity) (by linarith) (by positivity) (by linarith) (by positivity) (by linarith) (by positivity)
        (hZe_props.1.of_le (Nat.cast_le.2 (by omega))) hZe_per (fun l hl => hZe_props.2 l (by omega))
        hue_props.1 hue_per hue_props.2 hue_hm hve_props.1 hve_per hve_props.2 hve_hm huve_hm
      have hid : ∀ q : ℝ × ℝ, q.2 ∈ P.E →
          (vel1Cut ϱ d P.hi P.p (fun p => Ze p + ue p) q - vel1Cut ϱ d P.hi P.p (fun p => Ze p + ve p) q,
           vel2Cut ϱ d P.hi P.p (fun p => Ze p + ue p) q - vel2Cut ϱ d P.hi P.p (fun p => Ze p + ve p) q) =
          graphVel ϱ (some d) P 1 (fun p => Zt p + ut p) q - graphVel ϱ (some d) P 1 (fun p => Zt p + vt p) q := fun q hq => by
        have h1 := graphVel_cut_sub_zero_eq_velCut ϱ hP hN'_pos hd (fun p => by rw [hZt_per p, hut_per p])
          (cmLe_mono_order (by omega) hZu_cm) hZu_ok hε₀_pos.le hε₀_4
          ((hZe_props.1.of_le (Nat.cast_le.2 (by omega))).add hue_props.1) hZue_bd2
          (fun p hp => by rw [hZe_eq p hp, hue_eq p hp]) hq
        have h2 := graphVel_cut_sub_zero_eq_velCut ϱ hP hN'_pos hd (fun p => by rw [hZt_per p, hvt_per p])
          (cmLe_mono_order (by omega) hZv_cm) hZv_ok hε₀_pos.le hε₀_4
          ((hZe_props.1.of_le (Nat.cast_le.2 (by omega))).add hve_props.1) hZve_bd2
          (fun p hp => by rw [hZe_eq p hp, hve_eq p hp]) hq
        rw [← Prod.mk_sub_mk, ← h1, ← h2]
        ext <;> simp only [Prod.fst_sub, Prod.snd_sub] <;> ring
      refine hmLe2_mono_C hP (by positivity)
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
        (hmLe2_congr_E hN'_pos hP hid ⟨(hmLe_iff_hmCylJ (N / lam) hP _ _ _).2 hmv.1,
          (hmLe_iff_hmCylJ (N / lam) hP _ _ _).2 hmv.2.1⟩)
    | none =>
      have hmv := hFull (N / lam) hN'_ge Ze ue ve (C_ext * (S_cm * ε_a))
        (C_ext2 * (C_sob * (2 * S_up * η_a))) (2 * S_up * η_a) (S_up * η_v)
        (by positivity) (by linarith) (by positivity) (by linarith) (by positivity) (by linarith) (by positivity)
        (hZe_props.1.of_le (Nat.cast_le.2 (by omega))) hZe_per (fun l hl => hZe_props.2 l (by omega))
        hue_props.1 hue_per hue_props.2 hue_hm hve_props.1 hve_per hve_props.2 hve_hm huve_hm
      -- Pointwise `d → ∞` convergence for `velCut (Ze + ue)` and `velCut (Ze + ve)`:
      have htend : ∀ (Y : ℝ × ℝ → ℝ), ContDiff ℝ (2 : ℕ) Y → (∀ l ≤ 2, ∀ q, ‖iteratedFDeriv ℝ l Y q‖ ≤ ε₀) →
          ∀ q : ℝ × ℝ, (∃ v1, Tendsto (fun d => vel1Cut ϱ d P.hi P.p Y q) atTop (𝓝 v1)) ∧
            (∃ v2, Tendsto (fun d => vel2Cut ϱ d P.hi P.p Y q) atTop (𝓝 v2)) := by
        intro Y hY_cd hY_bd q
        have hd0_pos : 0 < 4 * (P.hi + 1) := by linarith [hP.lo_pos, hP.lo_lt_hi]
        have hc : ∀ d₁ d₂, 4 * (P.hi + 1) ≤ d₁ → d₁ ≤ d₂ →
            |vel1Cut ϱ d₁ P.hi P.p Y q - vel1Cut ϱ d₂ P.hi P.p Y q| ≤ C_t * ε₀ / d₁ ∧
            |vel2Cut ϱ d₁ P.hi P.p Y q - vel2Cut ϱ d₂ P.hi P.p Y q| ≤ C_t * ε₀ / d₁ := fun d₁ d₂ hd1 h12 => by
          have ht := hTail0 d₁ d₂ hd1 h12 Y ε₀ hε₀_pos.le hε₀_t hY_cd hY_bd
          have h1 := ht.1.2 0 (Nat.zero_le _) q
          have h2 := ht.2.2 0 (Nat.zero_le _) q
          rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h1 h2; exact ⟨h1, h2⟩
        constructor
        · refine ⟨limUnder atTop (fun d => vel1Cut ϱ d P.hi P.p Y q),
            (FullTail.tendstoUniformlyOn_limUnder_of_cauchy_inv (α := Unit) (S := univ)
              (F := fun d _ => vel1Cut ϱ d P.hi P.p Y q) (C := C_t * ε₀) (d₀ := 4 * (P.hi + 1))
              (by positivity) hd0_pos (fun da hda db hdb _ _ => by
                wlog hab : da ≤ db generalizing da db
                · rw [abs_sub_comm, add_comm]; exact this db hdb da hda (le_of_not_ge hab)
                have h2 : 0 ≤ 1 / db := div_nonneg zero_le_one (by linarith)
                calc |vel1Cut ϱ da P.hi P.p Y q - vel1Cut ϱ db P.hi P.p Y q|
                    ≤ C_t * ε₀ / da := (hc da db hda hab).1
                  _ = C_t * ε₀ * (1 / da) := by ring
                  _ ≤ C_t * ε₀ * (1 / da + 1 / db) := mul_le_mul_of_nonneg_left (by linarith) (by positivity))).1 () trivial⟩
        · refine ⟨limUnder atTop (fun d => vel2Cut ϱ d P.hi P.p Y q),
            (FullTail.tendstoUniformlyOn_limUnder_of_cauchy_inv (α := Unit) (S := univ)
              (F := fun d _ => vel2Cut ϱ d P.hi P.p Y q) (C := C_t * ε₀) (d₀ := 4 * (P.hi + 1))
              (by positivity) hd0_pos (fun da hda db hdb _ _ => by
                wlog hab : da ≤ db generalizing da db
                · rw [abs_sub_comm, add_comm]; exact this db hdb da hda (le_of_not_ge hab)
                have h2 : 0 ≤ 1 / db := div_nonneg zero_le_one (by linarith)
                calc |vel2Cut ϱ da P.hi P.p Y q - vel2Cut ϱ db P.hi P.p Y q|
                    ≤ C_t * ε₀ / da := (hc da db hda hab).2
                  _ = C_t * ε₀ * (1 / da) := by ring
                  _ ≤ C_t * ε₀ * (1 / da + 1 / db) := mul_le_mul_of_nonneg_left (by linarith) (by positivity))).1 () trivial⟩
      have hid : ∀ q : ℝ × ℝ, q.2 ∈ P.E →
          (limUnder atTop (fun d => vel1Cut ϱ d P.hi P.p (fun p => Ze p + ue p) q) -
           limUnder atTop (fun d => vel1Cut ϱ d P.hi P.p (fun p => Ze p + ve p) q),
           limUnder atTop (fun d => vel2Cut ϱ d P.hi P.p (fun p => Ze p + ue p) q) -
           limUnder atTop (fun d => vel2Cut ϱ d P.hi P.p (fun p => Ze p + ve p) q)) =
          graphVel ϱ none P 1 (fun p => Zt p + ut p) q - graphVel ϱ none P 1 (fun p => Zt p + vt p) q := fun q hq => by
        obtain ⟨⟨u1, hu1⟩, ⟨u2, hu2⟩⟩ := htend (fun p => Ze p + ue p) ((hZe_props.1.of_le (Nat.cast_le.2 (by omega))).add hue_props.1) hZue_bd2 q
        obtain ⟨⟨v1, hv1⟩, ⟨v2, hv2⟩⟩ := htend (fun p => Ze p + ve p) ((hZe_props.1.of_le (Nat.cast_le.2 (by omega))).add hve_props.1) hZve_bd2 q
        have h1 := graphVel_none_sub_zero_eq_limUnder_velCut ϱ hP hN'_pos (fun p => by rw [hZt_per p, hut_per p])
          (cmLe_mono_order (by omega) hZu_cm) hZu_ok hε₀_pos.le hε₀_4
          ((hZe_props.1.of_le (Nat.cast_le.2 (by omega))).add hue_props.1) hZue_bd2
          (fun p hp => by rw [hZe_eq p hp, hue_eq p hp]) hq hu1 hu2
        have h2 := graphVel_none_sub_zero_eq_limUnder_velCut ϱ hP hN'_pos (fun p => by rw [hZt_per p, hvt_per p])
          (cmLe_mono_order (by omega) hZv_cm) hZv_ok hε₀_pos.le hε₀_4
          ((hZe_props.1.of_le (Nat.cast_le.2 (by omega))).add hve_props.1) hZve_bd2
          (fun p hp => by rw [hZe_eq p hp, hve_eq p hp]) hq hv1 hv2
        rw [← Prod.mk_sub_mk, ← h1, ← h2]
        ext <;> simp only [Prod.fst_sub, Prod.snd_sub] <;> ring
      refine hmLe2_mono_C hP (by positivity)
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
        (hmLe2_congr_E hN'_pos hP hid ⟨(hmLe_iff_hmCylJ (N / lam) hP _ _ _).2 hmv.1,
          (hmLe_iff_hmCylJ (N / lam) hP _ _ _).2 hmv.2.1⟩)
  -- Rescale `hres_1` back from `N / lam` to `N`:
  have hper1 : PerX (N / lam) (fun q => (graphVel ϱ k P 1 (fun p => Zt p + ut p) q -
      graphVel ϱ k P 1 (fun p => Zt p + vt p) q).1) := fun q => by
    dsimp only [Prod.fst_sub]
    rw [graphVel_perX ϱ k P (N / lam) (fun p => by rw [hZt_per p, hut_per p]) q,
        graphVel_perX ϱ k P (N / lam) (fun p => by rw [hZt_per p, hvt_per p]) q]
  have hper2 : PerX (N / lam) (fun q => (graphVel ϱ k P 1 (fun p => Zt p + ut p) q -
      graphVel ϱ k P 1 (fun p => Zt p + vt p) q).2) := fun q => by
    dsimp only [Prod.snd_sub]
    rw [graphVel_perX ϱ k P (N / lam) (fun p => by rw [hZt_per p, hut_per p]) q,
        graphVel_perX ϱ k P (N / lam) (fun p => by rw [hZt_per p, hvt_per p]) q]
  have hdn1 := hmLe_rescale_down_1 hP hN_pos hlam hper1 hres_1.1
  have hdn2 := hmLe_rescale_down_1 hP hN_pos hlam hper2 hres_1.2
  have hdn_le : max (√lam) (√lam / lam ^ (m - 1)) ≤ S_dn := by
    rw [hSdn_def]
    exact max_le_max (Real.sqrt_le_sqrt hlam_h)
      (div_le_div₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt hlam_h) (pow_pos hlam_lo _)
        (pow_le_pow_left₀ hlam_lo.le hlam_l _))
  have hsc_eq : ∀ q : ℝ × ℝ, q.2 ∈ P.E →
      (graphVel ϱ k P 1 (fun p => Zt p + ut p) (q.1 / lam, q.2) -
       graphVel ϱ k P 1 (fun p => Zt p + vt p) (q.1 / lam, q.2)) =
      graphVel ϱ k P lam (fun p => Z p + u p) q - graphVel ϱ k P lam (fun p => Z p + v p) q := fun q _ => by
    rw [← graphVel_scaleX ϱ k P hlam.ne' (fun p => Z p + u p) q,
        ← graphVel_scaleX ϱ k P hlam.ne' (fun p => Z p + v p) q]
  refine hmLe2_mono_C hP (by positivity) ?_ (hmLe2_congr_E hN_pos hP hsc_eq ⟨hdn1, hdn2⟩)
  calc max (√lam) (√lam / lam ^ (m - 1)) * (max C_cut C_full * (S_up * η_v))
      ≤ S_dn * (max C_cut C_full * (S_up * η_v)) := mul_le_mul_of_nonneg_right hdn_le (by positivity)
    _ = C_app * η_v := by rw [hCapp_def]; ring

/-- Step 1 (`HmLe2 N P (m - 1)`): `O((√N + 1) / d₀)` tail bound for
`(graphVel k lam₁ (Z₁ + v) - graphVel (some d_eff) lam₁ (Z₁ + v)) -
 (graphVel k lam₂ (Z₂ + v) - graphVel (some d_eff) lam₂ (Z₂ + v))`
where `d_eff = Option.elim k d₀ (fun d => min d d₀)`. -/
private lemma graphVel_tail_smooth_HmLe2 (ϱ : GevreyBump) {P : Profile} (hP : P.IsStrip)
    (m : ℕ) (hm : 8 ≤ m) {N₀ lam_lo lam_hi : ℝ}
    (hN₀ : 0 < N₀) (hlam_lo : 0 < lam_lo) (hlam_hi : lam_lo ≤ lam_hi) :
    ∃ C_t ε_t η_t d_t : ℝ, 0 < C_t ∧ 0 < ε_t ∧ 0 < η_t ∧ 0 < d_t ∧
      ∀ {N d₀ lam₁ lam₂ : ℝ} {k : Option ℝ} {Z₁ Z₂ v : ℝ × ℝ → ℝ},
        N₀ ≤ N → d_t ≤ d₀ → KindOK d_t k →
        lam_lo ≤ lam₁ → lam₁ ≤ lam_hi → lam_lo ≤ lam₂ → lam₂ ≤ lam_hi →
        PerX N Z₁ → PerX N Z₂ →
        CmLe P (m + 2) Z₁ ε_t → CmLe P (m + 2) Z₂ ε_t →
        ContDiff ℝ ∞ v → PerX N v → HmLe N P m v η_t →
        let d_eff : ℝ := Option.elim k d₀ (fun d => min d d₀)
        HmLe2 N P (m - 1) (fun q =>
          (graphVel ϱ k P lam₁ (fun p => Z₁ p + v p) q - graphVel ϱ (some d_eff) P lam₁ (fun p => Z₁ p + v p) q) -
          (graphVel ϱ k P lam₂ (fun p => Z₂ p + v p) q - graphVel ϱ (some d_eff) P lam₂ (fun p => Z₂ p + v p) q))
          (C_t * (√N + 1) / d₀) := by
  have hlam_hi_pos : 0 < lam_hi := lt_of_lt_of_le hlam_lo hlam_hi
  have hN₀' : 0 < N₀ / lam_hi := div_pos hN₀ hlam_hi_pos
  have hp_zero : ∀ y : ℝ, |y| ∉ Ioo P.lo P.hi → P.p y = 0 := fun y hy => by
    have h1 := hP.φ_zero |y| (abs_nonneg y) hy
    rcases le_total 0 y with h | h
    · rw [abs_of_nonneg h] at h1; simp [Profile.p, h1]
    · rw [abs_of_nonpos h, hP.φ_even] at h1; simp [Profile.p, h1]
  obtain ⟨C_ct, ε_ct, hCct_pos, hεct_pos, _, hCT⟩ :=
    velCut_tail_sub_Hm ϱ hP.lo_pos hP.lo_lt_hi hN₀' (profile_p_smooth hP) hp_zero (m - 1) (by omega)
  obtain ⟨C_cfh, ε_cfh, hCcfh_pos, hεcfh_pos, _, hCFH⟩ :=
    velCut_vs_full_sub_Hm ϱ hP.lo_pos hP.lo_lt_hi hN₀' (profile_p_smooth hP) hp_zero (m - 1) (by omega)
  obtain ⟨C_cf, ε_cf, d₀_cf, hεcf_pos, hCF⟩ := SQG.kernel_cut_vs_full ϱ P hP m (by omega) (N₀ / lam_hi) hN₀'
  obtain ⟨C_hm, hChm_pos, hHmCm⟩ := hmLe_of_cmLe hP (m - 1)
  obtain ⟨C_ext, hCext_pos, hExt⟩ := StripExt.stripExtOp_contDiff_and_bound hP.lo_pos hP.lo_lt_hi (m + 1)
  obtain ⟨C_ext2, hCext2_pos, hExt2⟩ := StripExt.stripExtOp_contDiff_and_bound hP.lo_pos hP.lo_lt_hi 2
  obtain ⟨C_sob, hCsob_pos, hSob⟩ := hmGraph_cmLe hP m (by omega) hN₀'
  obtain ⟨C_t0, ε_t0, hCt0_pos, hεt0_pos, _, hTail0⟩ :=
    SmoothVel.velCut_tail_bound ϱ hP.lo_pos hP.lo_lt_hi (profile_p_smooth hP) hp_zero 0
  obtain ⟨S_cm, hScm_def⟩ : ∃ x : ℝ, x = (max 1 lam_hi) ^ (m + 2) := ⟨_, rfl⟩
  have hScm_pos : 0 < S_cm := by rw [hScm_def]; positivity
  obtain ⟨S_up, hSup_def⟩ : ∃ x : ℝ, x = max (max 1 lam_hi ^ m / √lam_lo) (1 / √lam_lo) := ⟨_, rfl⟩
  have hSup_pos : 0 < S_up := by rw [hSup_def]; exact lt_of_lt_of_le (by positivity) (le_max_right _ _)
  obtain ⟨S_dn, hSdn_def⟩ : ∃ x : ℝ, x = max (√lam_hi) (√lam_hi / lam_lo ^ (m - 1)) := ⟨_, rfl⟩
  have hSdn_pos : 0 < S_dn := by rw [hSdn_def]; exact lt_of_lt_of_le (by positivity) (le_max_left _ _)
  obtain ⟨S_cmdn, hScmdn_def⟩ : ∃ x : ℝ, x = (max 1 (lam_lo⁻¹)) ^ (m - 1) := ⟨_, rfl⟩
  have hScmdn_pos : 0 < S_cmdn := by rw [hScmdn_def]; positivity
  obtain ⟨ε₀, hε₀_def⟩ : ∃ x : ℝ, x =
      min (min (min ε_ct ε_cfh) (min ε_cf ε_t0)) (min (P.lo / 2) (1 / 4)) := ⟨_, rfl⟩
  have hε₀_pos : 0 < ε₀ := by
    rw [hε₀_def]
    exact lt_min (lt_min (lt_min hεct_pos hεcfh_pos) (lt_min hεcf_pos hεt0_pos))
      (lt_min (by linarith [hP.lo_pos]) (by norm_num))
  obtain ⟨ε_t, hεt_def⟩ : ∃ x : ℝ, x = ε₀ / (4 * (C_ext + 1) * S_cm + 1) := ⟨_, rfl⟩
  have hεt_pos : 0 < ε_t := by rw [hεt_def]; exact div_pos hε₀_pos (by positivity)
  obtain ⟨η_t, hηt_def⟩ : ∃ x : ℝ, x = ε₀ / (4 * (C_ext2 + 1) * (C_sob + 1) * S_up + 1) := ⟨_, rfl⟩
  have hηt_pos : 0 < η_t := by rw [hηt_def]; exact div_pos hε₀_pos (by positivity)
  obtain ⟨d_t, hdt_def⟩ : ∃ x : ℝ, x = max d₀_cf (max (4 * (P.hi + 2) + 2) 12) := ⟨_, rfl⟩
  have hdt_pos : 0 < d_t := by
    rw [hdt_def]; exact lt_of_lt_of_le (by norm_num) ((le_max_right _ _).trans (le_max_right _ _))
  obtain ⟨C_sub, hCsub_def⟩ : ∃ x : ℝ, x = S_dn * max C_ct C_cfh * (S_up * η_t) := ⟨_, rfl⟩
  have hCsub_pos : 0 < C_sub := by rw [hCsub_def]; positivity
  obtain ⟨C_z, hCz_def⟩ : ∃ x : ℝ, x = C_hm * (S_cmdn * max C_cf 1 * ε_cf) := ⟨_, rfl⟩
  have hCz_pos : 0 < C_z := by rw [hCz_def]; positivity
  obtain ⟨C_t, hCt_def⟩ : ∃ x : ℝ, x = 4 * max C_sub C_z := ⟨_, rfl⟩
  refine ⟨C_t, ε_t, η_t, d_t, by rw [hCt_def]; positivity, hεt_pos, hηt_pos, hdt_pos, ?_⟩
  intro N d₀ lam₁ lam₂ k Z₁ Z₂ v hN hd₀ hk hlam₁_lo hlam₁_hi hlam₂_lo hlam₂_hi
    hZ₁_per hZ₂_per hZ₁_cm hZ₂_cm hv_cd hv_per hv_hm d_eff
  have hN_pos : 0 < N := lt_of_lt_of_le hN₀ hN
  have hd₀_pos : 0 < d₀ := lt_of_lt_of_le hdt_pos hd₀
  have hlam₁ : 0 < lam₁ := lt_of_lt_of_le hlam_lo hlam₁_lo
  have hlam₂ : 0 < lam₂ := lt_of_lt_of_le hlam_lo hlam₂_lo
  have hE_eq : P.E = Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi := profile_E_eq_union hP
  -- Smallness bounds:
  have hδZ_le : C_ext * (S_cm * ε_t) ≤ ε₀ / 4 := by
    have h1 : ε_t * (4 * (C_ext + 1) * S_cm + 1) = ε₀ := by rw [hεt_def]; field_simp
    have : ε_t * (4 * (C_ext + 1) * S_cm + 1) - 4 * (C_ext * (S_cm * ε_t)) = 4 * S_cm * ε_t + ε_t := by ring
    have hpos : 0 ≤ 4 * S_cm * ε_t + ε_t := by positivity
    linarith
  have hScmε_le : S_cm * ε_t ≤ ε₀ / 4 := by
    have h1 : ε_t * (4 * (C_ext + 1) * S_cm + 1) = ε₀ := by rw [hεt_def]; field_simp
    have : ε_t * (4 * (C_ext + 1) * S_cm + 1) - 4 * (S_cm * ε_t) = 4 * C_ext * S_cm * ε_t + ε_t := by ring
    have hpos : 0 ≤ 4 * C_ext * S_cm * ε_t + ε_t := by positivity
    linarith
  have hδv_le : C_ext2 * (C_sob * (S_up * η_t)) ≤ ε₀ / 4 := by
    have h1 : η_t * (4 * (C_ext2 + 1) * (C_sob + 1) * S_up + 1) = ε₀ := by rw [hηt_def]; field_simp
    have : η_t * (4 * (C_ext2 + 1) * (C_sob + 1) * S_up + 1) - 4 * (C_ext2 * (C_sob * (S_up * η_t))) =
        4 * C_ext2 * S_up * η_t + 4 * C_sob * S_up * η_t + 4 * S_up * η_t + η_t := by ring
    have hpos : 0 ≤ 4 * C_ext2 * S_up * η_t + 4 * C_sob * S_up * η_t + 4 * S_up * η_t + η_t := by positivity
    linarith
  have hCsobv_le : C_sob * (S_up * η_t) ≤ ε₀ / 4 := by
    have h1 : η_t * (4 * (C_ext2 + 1) * (C_sob + 1) * S_up + 1) = ε₀ := by rw [hηt_def]; field_simp
    have : η_t * (4 * (C_ext2 + 1) * (C_sob + 1) * S_up + 1) - 4 * (C_sob * (S_up * η_t)) =
        4 * C_ext2 * C_sob * S_up * η_t + 4 * C_ext2 * S_up * η_t + 4 * S_up * η_t + η_t := by ring
    have hpos : 0 ≤ 4 * C_ext2 * C_sob * S_up * η_t + 4 * C_ext2 * S_up * η_t + 4 * S_up * η_t + η_t := by positivity
    linarith
  have hηv_le : S_up * η_t ≤ ε₀ / 4 := by
    have h1 : η_t * (4 * (C_ext2 + 1) * (C_sob + 1) * S_up + 1) = ε₀ := by rw [hηt_def]; field_simp
    have : η_t * (4 * (C_ext2 + 1) * (C_sob + 1) * S_up + 1) - 4 * (S_up * η_t) =
        4 * C_ext2 * C_sob * S_up * η_t + 4 * C_ext2 * S_up * η_t + 4 * C_sob * S_up * η_t + η_t := by ring
    have hpos : 0 ≤ 4 * C_ext2 * C_sob * S_up * η_t + 4 * C_ext2 * S_up * η_t + 4 * C_sob * S_up * η_t + η_t := by positivity
    linarith
  have hε₀_ct : ε₀ ≤ ε_ct := by rw [hε₀_def]; exact ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
  have hε₀_cfh : ε₀ ≤ ε_cfh := by rw [hε₀_def]; exact ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _)
  have hε₀_cf : ε₀ ≤ ε_cf := by rw [hε₀_def]; exact ((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hε₀_t0 : ε₀ ≤ ε_t0 := by rw [hε₀_def]; exact ((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
  have hε₀_lo : ε₀ ≤ P.lo / 2 := by rw [hε₀_def]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hε₀_4 : ε₀ ≤ 1 / 4 := by rw [hε₀_def]; exact (min_le_right _ _).trans (min_le_right _ _)
  -- Helper A: single-graph `(Z + v) - Z` tail bound between `some d₁` and `k' ∈ {some d₂, none}` (`d₀ ≤ d₁ ≤ d₂`):
  have hsub_tail : ∀ {lam : ℝ} {Z : ℝ × ℝ → ℝ} {k' : Option ℝ},
      lam_lo ≤ lam → lam ≤ lam_hi → (match k' with | none => True | some d₂ => d₀ ≤ d₂) →
      PerX N Z → CmLe P (m + 2) Z ε_t →
      HmLe2 N P (m - 1) (fun q =>
        (graphVel ϱ (some d₀) P lam (fun p => Z p + v p) q - graphVel ϱ (some d₀) P lam Z q) -
        (graphVel ϱ k' P lam (fun p => Z p + v p) q - graphVel ϱ k' P lam Z q))
        (C_sub / d₀) := by
    intro lam Z k' hl_lo hl_hi hk' hZ_per hZ_cm
    have hlam : 0 < lam := lt_of_lt_of_le hlam_lo hl_lo
    have hN'_ge : N₀ / lam_hi ≤ N / lam := div_le_div₀ hN_pos.le hN hlam hl_hi
    have hN'_pos : 0 < N / lam := div_pos hN_pos hlam
    have hd₀_4 : 4 * (P.hi + 1) ≤ d₀ := by
      have : 4 * (P.hi + 2) + 2 ≤ d_t := by rw [hdt_def]; exact (le_max_left _ _).trans (le_max_right _ _)
      linarith
    let Zt : ℝ × ℝ → ℝ := fun p => Z (lam * p.1, p.2)
    let vt : ℝ × ℝ → ℝ := fun p => v (lam * p.1, p.2)
    have hZt_per : PerX (N / lam) Zt := fun p => by
      dsimp only [Zt]; rw [show lam * (p.1 + 2 * π * (N / lam)) = lam * p.1 + 2 * π * N by field_simp [hlam.ne']]
      exact hZ_per (lam * p.1, p.2)
    have hvt_per : PerX (N / lam) vt := fun p => by
      dsimp only [vt]; rw [show lam * (p.1 + 2 * π * (N / lam)) = lam * p.1 + 2 * π * N by field_simp [hlam.ne']]
      exact hv_per (lam * p.1, p.2)
    have hZt_cm : CmLe P (m + 1) Zt (S_cm * ε_t) := by
      have h1 := cmLe_scaleX hP (c := lam) (cmLe_mono_order (by omega : m + 1 ≤ m + 2) hZ_cm)
      refine cmLe_mono_C ?_ h1
      have hml : (max 1 |lam|) ^ (m + 1) ≤ S_cm := by
        rw [hScm_def, abs_of_pos hlam]
        exact (pow_le_pow_left₀ (by positivity) (max_le_max_left 1 hl_hi) (m + 1)).trans
          (pow_le_pow_right₀ (le_max_left 1 lam_hi) (by omega))
      exact mul_le_mul_of_nonneg_right hml hεt_pos.le
    have hsc_up : max (lam ^ m / √lam) (1 / √lam) ≤ S_up := by
      rw [hSup_def]
      refine max_le_max ?_ (div_le_div_of_nonneg_left zero_le_one (Real.sqrt_pos.2 hlam_lo) (Real.sqrt_le_sqrt hl_lo))
      have h1 : lam ^ m ≤ max 1 lam_hi ^ m := pow_le_pow_left₀ hlam.le (hl_hi.trans (le_max_right 1 lam_hi)) m
      exact div_le_div₀ (by positivity) h1 (Real.sqrt_pos.2 hlam_lo) (Real.sqrt_le_sqrt hl_lo)
    have hvt_hm : HmLe (N / lam) P m vt (S_up * η_t) :=
      hmLe_mono_C' hP (by positivity) (mul_le_mul_of_nonneg_right hsc_up hηt_pos.le)
        (hmLe_rescale_up_1 hP hN_pos hlam hv_per hv_hm)
    have hvt_gr : HmGraph (N / lam) P m vt (S_up * η_t) :=
      ⟨hvt_per, ((hv_cd.comp ((contDiff_const.mul contDiff_fst).prodMk contDiff_snd)).of_le
        (show ((1 : ℕ) : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)).contDiffOn, hvt_hm⟩
    have hvt_cm2 : CmLe P 2 vt (C_sob * (S_up * η_t)) :=
      cmLe_mono_order (by omega) (hSob hN'_ge (by positivity) hvt_gr)
    obtain ⟨Ze, hZe_def⟩ : ∃ f : ℝ × ℝ → ℝ, f = StripExt.stripExtOp P.lo P.hi hP.lo_pos hP.lo_lt_hi (m + 1) Zt := ⟨_, rfl⟩
    obtain ⟨ve, hve_def⟩ : ∃ f : ℝ × ℝ → ℝ, f = StripExt.stripExtOp P.lo P.hi hP.lo_pos hP.lo_lt_hi 2 vt := ⟨_, rfl⟩
    have hZe_props : ContDiff ℝ (m + 1 : ℕ) Ze ∧ ∀ l ≤ m + 1, ∀ q, ‖iteratedFDeriv ℝ l Ze q‖ ≤ C_ext * (S_cm * ε_t) := by
      rw [hZe_def]; exact hExt Zt _ (by positivity) (by rw [← hE_eq]; exact hZt_cm.1) (by rw [← hE_eq]; exact hZt_cm.2)
    have hve_props : ContDiff ℝ (2 : ℕ) ve ∧ ∀ l ≤ 2, ∀ q, ‖iteratedFDeriv ℝ l ve q‖ ≤ C_ext2 * (C_sob * (S_up * η_t)) := by
      rw [hve_def]; exact hExt2 vt _ (by positivity) (by rw [← hE_eq]; exact hvt_cm2.1) (by rw [← hE_eq]; exact hvt_cm2.2)
    have hZe_per : ∀ x y, Ze (x + 2 * π * (N / lam), y) = Ze (x, y) := fun x y => by
      rw [hZe_def]; exact StripExt.stripExtOp_perX hP.lo_pos hP.lo_lt_hi (m + 1) (2 * π * (N / lam)) hZt_per (x, y)
    have hve_per : ∀ x y, ve (x + 2 * π * (N / lam), y) = ve (x, y) := fun x y => by
      rw [hve_def]; exact StripExt.stripExtOp_perX hP.lo_pos hP.lo_lt_hi 2 (2 * π * (N / lam)) hvt_per (x, y)
    have hZe_eq : ∀ q ∈ (univ : Set ℝ) ×ˢ P.E, Ze q = Zt q := fun q hq => by
      rw [hZe_def]; exact StripExt.stripExtOp_eq_of_mem hP.lo_pos hP.lo_lt_hi (m + 1) Zt (by rw [← hE_eq]; exact hq.2)
    have hve_eq : ∀ q ∈ (univ : Set ℝ) ×ˢ P.E, ve q = vt q := fun q hq => by
      rw [hve_def]; exact StripExt.stripExtOp_eq_of_mem hP.lo_pos hP.lo_lt_hi 2 vt (by rw [← hE_eq]; exact hq.2)
    have hve_hm : HmCylJ (2 * π * (N / lam)) P.lo P.hi (m - 1) (m - 1) ve (S_up * η_t) :=
      (hmLe_iff_hmCylJ (N / lam) hP _ _ _).1
        (hmLe_congr_E' hN'_pos hP (fun q hq => (hve_eq q ⟨trivial, hq⟩).symm)
          (hmLe_mono_order (by omega : m - 1 ≤ m) hvt_hm))
    have hZt_cm2 : CmLe P 2 Zt ε₀ := cmLe_mono_C (by linarith) (cmLe_mono_order (by omega) hZt_cm)
    have hZv_cm2 : CmLe P 2 (fun q => Zt q + vt q) ε₀ :=
      cmLe_mono_C (by linarith) (cmLe_add hP (cmLe_mono_order (by omega) hZt_cm) hvt_cm2)
    have hZt_ok := graphOK_of_cmLe_small' hP (by omega) hε₀_pos.le hε₀_lo (by linarith) hZt_cm2
    have hZv_ok := graphOK_of_cmLe_small' hP (by omega) hε₀_pos.le hε₀_lo (by linarith) hZv_cm2
    have hZe_bd2 : ∀ l ≤ 2, ∀ q, ‖iteratedFDeriv ℝ l Ze q‖ ≤ ε₀ := fun l hl q =>
      (hZe_props.2 l (by omega) q).trans (by linarith)
    have hZve_bd2 : ∀ l ≤ 2, ∀ q, ‖iteratedFDeriv ℝ l (fun p => Ze p + ve p) q‖ ≤ ε₀ := fun l hl q => by
      change ‖iteratedFDeriv ℝ l (Ze + ve) q‖ ≤ ε₀
      rw [iteratedFDeriv_add_apply ((hZe_props.1.of_le (Nat.cast_le.2 (by omega))).contDiffAt)
        ((hve_props.1.of_le (Nat.cast_le.2 hl)).contDiffAt)]
      exact (norm_add_le _ _).trans ((add_le_add (hZe_props.2 l (by omega) q) (hve_props.2 l hl q)).trans (by linarith))
    have h1_bound : HmLe2 (N / lam) P (m - 1) (fun q =>
        (graphVel ϱ (some d₀) P 1 (fun p => Zt p + vt p) q - graphVel ϱ (some d₀) P 1 Zt q) -
        (graphVel ϱ k' P 1 (fun p => Zt p + vt p) q - graphVel ϱ k' P 1 Zt q))
        (max C_ct C_cfh * (S_up * η_t) / d₀) := by
      cases k' with
      | some d₂ =>
        have hd02 : d₀ ≤ d₂ := hk'
        have hct := hCT (N / lam) d₀ d₂ hN'_ge hd₀_4 hd02 Ze ve (C_ext * (S_cm * ε_t))
          (C_ext2 * (C_sob * (S_up * η_t))) (S_up * η_t)
          (by positivity) (by linarith) (by positivity) (by linarith) (by positivity) (by linarith)
          (hZe_props.1.of_le (Nat.cast_le.2 (by omega))) hZe_per (fun l hl => hZe_props.2 l (by omega))
          hve_props.1 hve_per hve_props.2 hve_hm
        have hid : ∀ q : ℝ × ℝ, q.2 ∈ P.E →
            ((vel1Cut ϱ d₀ P.hi P.p (fun p => Ze p + ve p) q - vel1Cut ϱ d₀ P.hi P.p Ze q) -
             (vel1Cut ϱ d₂ P.hi P.p (fun p => Ze p + ve p) q - vel1Cut ϱ d₂ P.hi P.p Ze q),
             (vel2Cut ϱ d₀ P.hi P.p (fun p => Ze p + ve p) q - vel2Cut ϱ d₀ P.hi P.p Ze q) -
             (vel2Cut ϱ d₂ P.hi P.p (fun p => Ze p + ve p) q - vel2Cut ϱ d₂ P.hi P.p Ze q)) =
            (graphVel ϱ (some d₀) P 1 (fun p => Zt p + vt p) q - graphVel ϱ (some d₀) P 1 Zt q) -
            (graphVel ϱ (some d₂) P 1 (fun p => Zt p + vt p) q - graphVel ϱ (some d₂) P 1 Zt q) := fun q hq => by
          have ha := graphVel_cut_sub_zero_eq_velCut ϱ hP hN'_pos hd₀_4 (fun p => by rw [hZt_per p, hvt_per p])
            (cmLe_mono_order (by omega) hZv_cm2) hZv_ok hε₀_pos.le hε₀_4
            ((hZe_props.1.of_le (Nat.cast_le.2 (by omega))).add hve_props.1) hZve_bd2
            (fun p hp => by rw [hZe_eq p hp, hve_eq p hp]) hq
          have hb := graphVel_cut_sub_zero_eq_velCut ϱ hP hN'_pos hd₀_4 hZt_per
            (cmLe_mono_order (by omega) hZt_cm2) hZt_ok hε₀_pos.le hε₀_4
            (hZe_props.1.of_le (Nat.cast_le.2 (by omega))) hZe_bd2 hZe_eq hq
          have hc := graphVel_cut_sub_zero_eq_velCut ϱ hP hN'_pos (hd₀_4.trans hd02) (fun p => by rw [hZt_per p, hvt_per p])
            (cmLe_mono_order (by omega) hZv_cm2) hZv_ok hε₀_pos.le hε₀_4
            ((hZe_props.1.of_le (Nat.cast_le.2 (by omega))).add hve_props.1) hZve_bd2
            (fun p hp => by rw [hZe_eq p hp, hve_eq p hp]) hq
          have hd := graphVel_cut_sub_zero_eq_velCut ϱ hP hN'_pos (hd₀_4.trans hd02) hZt_per
            (cmLe_mono_order (by omega) hZt_cm2) hZt_ok hε₀_pos.le hε₀_4
            (hZe_props.1.of_le (Nat.cast_le.2 (by omega))) hZe_bd2 hZe_eq hq
          rw [← Prod.mk_sub_mk, ← Prod.mk_sub_mk, ← Prod.mk_sub_mk, ← ha, ← hb, ← hc, ← hd]
          ext <;> simp only [Prod.fst_sub, Prod.snd_sub] <;> ring
        refine hmLe2_mono_C hP (by positivity)
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) hd₀_pos.le)
          (hmLe2_congr_E hN'_pos hP hid ⟨(hmLe_iff_hmCylJ (N / lam) hP _ _ _).2 hct.1,
            (hmLe_iff_hmCylJ (N / lam) hP _ _ _).2 hct.2⟩)
      | none =>
        have hcfh := hCFH (N / lam) d₀ hN'_ge hd₀_4 Ze ve (C_ext * (S_cm * ε_t))
          (C_ext2 * (C_sob * (S_up * η_t))) (S_up * η_t)
          (by positivity) (by linarith) (by positivity) (by linarith) (by positivity) (by linarith)
          (hZe_props.1.of_le (Nat.cast_le.2 (by omega))) hZe_per (fun l hl => hZe_props.2 l (by omega))
          hve_props.1 hve_per hve_props.2 hve_hm
        have htend : ∀ (Y : ℝ × ℝ → ℝ), ContDiff ℝ (2 : ℕ) Y → (∀ l ≤ 2, ∀ q, ‖iteratedFDeriv ℝ l Y q‖ ≤ ε₀) →
            ∀ q : ℝ × ℝ, (∃ v1, Tendsto (fun d => vel1Cut ϱ d P.hi P.p Y q) atTop (𝓝 v1)) ∧
              (∃ v2, Tendsto (fun d => vel2Cut ϱ d P.hi P.p Y q) atTop (𝓝 v2)) := by
          intro Y hY_cd hY_bd q
          have hd0_pos : 0 < 4 * (P.hi + 1) := by linarith [hP.lo_pos, hP.lo_lt_hi]
          have hc : ∀ d₁ d₂, 4 * (P.hi + 1) ≤ d₁ → d₁ ≤ d₂ →
              |vel1Cut ϱ d₁ P.hi P.p Y q - vel1Cut ϱ d₂ P.hi P.p Y q| ≤ C_t0 * ε₀ / d₁ ∧
              |vel2Cut ϱ d₁ P.hi P.p Y q - vel2Cut ϱ d₂ P.hi P.p Y q| ≤ C_t0 * ε₀ / d₁ := fun d₁ d₂ hd1 h12 => by
            have ht := hTail0 d₁ d₂ hd1 h12 Y ε₀ hε₀_pos.le hε₀_t0 hY_cd hY_bd
            have h1 := ht.1.2 0 (Nat.zero_le _) q; have h2 := ht.2.2 0 (Nat.zero_le _) q
            rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h1 h2; exact ⟨h1, h2⟩
          constructor
          · refine ⟨limUnder atTop (fun d => vel1Cut ϱ d P.hi P.p Y q),
              (FullTail.tendstoUniformlyOn_limUnder_of_cauchy_inv (α := Unit) (S := univ)
                (F := fun d _ => vel1Cut ϱ d P.hi P.p Y q) (C := C_t0 * ε₀) (d₀ := 4 * (P.hi + 1))
                (by positivity) hd0_pos (fun da hda db hdb _ _ => by
                  wlog hab : da ≤ db generalizing da db
                  · rw [abs_sub_comm, add_comm]; exact this db hdb da hda (le_of_not_ge hab)
                  have h2 : 0 ≤ 1 / db := div_nonneg zero_le_one (by linarith)
                  calc |vel1Cut ϱ da P.hi P.p Y q - vel1Cut ϱ db P.hi P.p Y q|
                      ≤ C_t0 * ε₀ / da := (hc da db hda hab).1
                    _ = C_t0 * ε₀ * (1 / da) := by ring
                    _ ≤ C_t0 * ε₀ * (1 / da + 1 / db) := mul_le_mul_of_nonneg_left (by linarith) (by positivity))).1 () trivial⟩
          · refine ⟨limUnder atTop (fun d => vel2Cut ϱ d P.hi P.p Y q),
              (FullTail.tendstoUniformlyOn_limUnder_of_cauchy_inv (α := Unit) (S := univ)
                (F := fun d _ => vel2Cut ϱ d P.hi P.p Y q) (C := C_t0 * ε₀) (d₀ := 4 * (P.hi + 1))
                (by positivity) hd0_pos (fun da hda db hdb _ _ => by
                  wlog hab : da ≤ db generalizing da db
                  · rw [abs_sub_comm, add_comm]; exact this db hdb da hda (le_of_not_ge hab)
                  have h2 : 0 ≤ 1 / db := div_nonneg zero_le_one (by linarith)
                  calc |vel2Cut ϱ da P.hi P.p Y q - vel2Cut ϱ db P.hi P.p Y q|
                      ≤ C_t0 * ε₀ / da := (hc da db hda hab).2
                    _ = C_t0 * ε₀ * (1 / da) := by ring
                    _ ≤ C_t0 * ε₀ * (1 / da + 1 / db) := mul_le_mul_of_nonneg_left (by linarith) (by positivity))).1 () trivial⟩
        have hid : ∀ q : ℝ × ℝ, q.2 ∈ P.E →
            ((vel1Cut ϱ d₀ P.hi P.p (fun p => Ze p + ve p) q - vel1Cut ϱ d₀ P.hi P.p Ze q) -
             (limUnder atTop (fun d => vel1Cut ϱ d P.hi P.p (fun p => Ze p + ve p) q) -
              limUnder atTop (fun d => vel1Cut ϱ d P.hi P.p Ze q)),
             (vel2Cut ϱ d₀ P.hi P.p (fun p => Ze p + ve p) q - vel2Cut ϱ d₀ P.hi P.p Ze q) -
             (limUnder atTop (fun d => vel2Cut ϱ d P.hi P.p (fun p => Ze p + ve p) q) -
              limUnder atTop (fun d => vel2Cut ϱ d P.hi P.p Ze q))) =
            (graphVel ϱ (some d₀) P 1 (fun p => Zt p + vt p) q - graphVel ϱ (some d₀) P 1 Zt q) -
            (graphVel ϱ none P 1 (fun p => Zt p + vt p) q - graphVel ϱ none P 1 Zt q) := fun q hq => by
          obtain ⟨⟨u1, hu1⟩, ⟨u2, hu2⟩⟩ := htend (fun p => Ze p + ve p) ((hZe_props.1.of_le (Nat.cast_le.2 (by omega))).add hve_props.1) hZve_bd2 q
          obtain ⟨⟨z1, hz1⟩, ⟨z2, hz2⟩⟩ := htend Ze (hZe_props.1.of_le (Nat.cast_le.2 (by omega))) hZe_bd2 q
          have ha := graphVel_cut_sub_zero_eq_velCut ϱ hP hN'_pos hd₀_4 (fun p => by rw [hZt_per p, hvt_per p])
            (cmLe_mono_order (by omega) hZv_cm2) hZv_ok hε₀_pos.le hε₀_4
            ((hZe_props.1.of_le (Nat.cast_le.2 (by omega))).add hve_props.1) hZve_bd2
            (fun p hp => by rw [hZe_eq p hp, hve_eq p hp]) hq
          have hb := graphVel_cut_sub_zero_eq_velCut ϱ hP hN'_pos hd₀_4 hZt_per
            (cmLe_mono_order (by omega) hZt_cm2) hZt_ok hε₀_pos.le hε₀_4
            (hZe_props.1.of_le (Nat.cast_le.2 (by omega))) hZe_bd2 hZe_eq hq
          have hc := graphVel_none_sub_zero_eq_limUnder_velCut ϱ hP hN'_pos (fun p => by rw [hZt_per p, hvt_per p])
            (cmLe_mono_order (by omega) hZv_cm2) hZv_ok hε₀_pos.le hε₀_4
            ((hZe_props.1.of_le (Nat.cast_le.2 (by omega))).add hve_props.1) hZve_bd2
            (fun p hp => by rw [hZe_eq p hp, hve_eq p hp]) hq hu1 hu2
          have hd := graphVel_none_sub_zero_eq_limUnder_velCut ϱ hP hN'_pos hZt_per
            (cmLe_mono_order (by omega) hZt_cm2) hZt_ok hε₀_pos.le hε₀_4
            (hZe_props.1.of_le (Nat.cast_le.2 (by omega))) hZe_bd2 hZe_eq hq hz1 hz2
          rw [← Prod.mk_sub_mk, ← Prod.mk_sub_mk, ← Prod.mk_sub_mk, ← ha, ← hb, ← hc, ← hd]
          ext <;> simp only [Prod.fst_sub, Prod.snd_sub] <;> ring
        refine hmLe2_mono_C hP (by positivity)
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) hd₀_pos.le)
          (hmLe2_congr_E hN'_pos hP hid ⟨(hmLe_iff_hmCylJ (N / lam) hP _ _ _).2 hcfh.1,
            (hmLe_iff_hmCylJ (N / lam) hP _ _ _).2 hcfh.2⟩)
    -- Rescale `h1_bound` back from `N / lam` to `N`:
    have hper1 : PerX (N / lam) (fun q =>
        ((graphVel ϱ (some d₀) P 1 (fun p => Zt p + vt p) q - graphVel ϱ (some d₀) P 1 Zt q) -
         (graphVel ϱ k' P 1 (fun p => Zt p + vt p) q - graphVel ϱ k' P 1 Zt q)).1) := fun q => by
      dsimp only [Prod.fst_sub]
      rw [graphVel_perX ϱ (some d₀) P (N / lam) (fun p => by rw [hZt_per p, hvt_per p]) q,
          graphVel_perX ϱ (some d₀) P (N / lam) hZt_per q,
          graphVel_perX ϱ k' P (N / lam) (fun p => by rw [hZt_per p, hvt_per p]) q,
          graphVel_perX ϱ k' P (N / lam) hZt_per q]
    have hper2 : PerX (N / lam) (fun q =>
        ((graphVel ϱ (some d₀) P 1 (fun p => Zt p + vt p) q - graphVel ϱ (some d₀) P 1 Zt q) -
         (graphVel ϱ k' P 1 (fun p => Zt p + vt p) q - graphVel ϱ k' P 1 Zt q)).2) := fun q => by
      dsimp only [Prod.snd_sub]
      rw [graphVel_perX ϱ (some d₀) P (N / lam) (fun p => by rw [hZt_per p, hvt_per p]) q,
          graphVel_perX ϱ (some d₀) P (N / lam) hZt_per q,
          graphVel_perX ϱ k' P (N / lam) (fun p => by rw [hZt_per p, hvt_per p]) q,
          graphVel_perX ϱ k' P (N / lam) hZt_per q]
    have hdn_le : max (√lam) (√lam / lam ^ (m - 1)) ≤ S_dn := by
      rw [hSdn_def]
      exact max_le_max (Real.sqrt_le_sqrt hl_hi)
        (div_le_div₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt hl_hi) (pow_pos hlam_lo _)
          (pow_le_pow_left₀ hlam_lo.le hl_lo _))
    have hsc_eq : ∀ q : ℝ × ℝ, q.2 ∈ P.E →
        ((graphVel ϱ (some d₀) P 1 (fun p => Zt p + vt p) (q.1 / lam, q.2) - graphVel ϱ (some d₀) P 1 Zt (q.1 / lam, q.2)) -
         (graphVel ϱ k' P 1 (fun p => Zt p + vt p) (q.1 / lam, q.2) - graphVel ϱ k' P 1 Zt (q.1 / lam, q.2))) =
        (graphVel ϱ (some d₀) P lam (fun p => Z p + v p) q - graphVel ϱ (some d₀) P lam Z q) -
        (graphVel ϱ k' P lam (fun p => Z p + v p) q - graphVel ϱ k' P lam Z q) := fun q _ => by
      rw [← graphVel_scaleX ϱ (some d₀) P hlam.ne' (fun p => Z p + v p) q,
          ← graphVel_scaleX ϱ (some d₀) P hlam.ne' Z q,
          ← graphVel_scaleX ϱ k' P hlam.ne' (fun p => Z p + v p) q,
          ← graphVel_scaleX ϱ k' P hlam.ne' Z q]
    refine hmLe2_mono_C hP (by positivity) ?_ (hmLe2_congr_E hN_pos hP hsc_eq
      ⟨hmLe_rescale_down_1 hP hN_pos hlam hper1 h1_bound.1,
       hmLe_rescale_down_1 hP hN_pos hlam hper2 h1_bound.2⟩)
    calc max (√lam) (√lam / lam ^ (m - 1)) * (max C_ct C_cfh * (S_up * η_t) / d₀)
        ≤ S_dn * (max C_ct C_cfh * (S_up * η_t) / d₀) := mul_le_mul_of_nonneg_right hdn_le (by positivity)
      _ = C_sub / d₀ := by rw [hCsub_def]; ring
  -- Helper B: single-graph `Z - 0` tail bound in `HmLe2 N P (m - 1)` via `SQG.kernel_cut_vs_full` + `hmLe_of_cmLe`:
  have hZ_tail : ∀ {lam d : ℝ} {Z : ℝ × ℝ → ℝ}, lam_lo ≤ lam → lam ≤ lam_hi → d₀ ≤ d →
      PerX N Z → CmLe P (m + 2) Z ε_t →
      HmLe2 N P (m - 1) (fun q =>
        (graphVel ϱ (some d) P lam Z q - graphVel ϱ (some d) P lam (fun _ => 0) q) -
        (graphVel ϱ none P lam Z q - graphVel ϱ none P lam (fun _ => 0) q))
        (C_z * √N / d₀) := by
    intro lam d Z hl_lo hl_hi hd hZ_per hZ_cm
    have hlam : 0 < lam := lt_of_lt_of_le hlam_lo hl_lo
    have hN'_ge : N₀ / lam_hi ≤ N / lam := div_le_div₀ hN_pos.le hN hlam hl_hi
    have hd_cf : d₀_cf ≤ d := ((le_max_left _ _).trans (by rw [← hdt_def]; exact hd₀)).trans hd
    let Zt : ℝ × ℝ → ℝ := fun p => Z (lam * p.1, p.2)
    have hZt_per : PerX (N / lam) Zt := fun p => by
      dsimp only [Zt]; rw [show lam * (p.1 + 2 * π * (N / lam)) = lam * p.1 + 2 * π * N by field_simp [hlam.ne']]
      exact hZ_per (lam * p.1, p.2)
    have hZt_cm : CmLe P (m + 2) Zt ε_cf := by
      have h1 := cmLe_scaleX hP (c := lam) hZ_cm
      refine cmLe_mono_C ?_ h1
      have hml : (max 1 |lam|) ^ (m + 2) ≤ S_cm := by
        rw [hScm_def, abs_of_pos hlam]; exact pow_le_pow_left₀ (by positivity) (max_le_max_left 1 hl_hi) (m + 2)
      exact (mul_le_mul_of_nonneg_right hml hεt_pos.le).trans (by linarith)
    have hbd1 := (hCF (N / lam) d hN'_ge hd_cf).2 Zt ε_cf hZt_per le_rfl hZt_cm |>.1
    have hbd_sc := cmLe2_scaleX hP (c := lam⁻¹) (cmLe2_mono_order (by omega : m - 1 ≤ m + 1) hbd1)
    have heq_sc : ∀ q : ℝ × ℝ, q.2 ∈ P.E →
        ((graphVel ϱ (some d) P 1 Zt (lam⁻¹ * q.1, q.2) - graphVel ϱ (some d) P 1 (fun _ => 0) (lam⁻¹ * q.1, q.2)) -
         (graphVel ϱ none P 1 Zt (lam⁻¹ * q.1, q.2) - graphVel ϱ none P 1 (fun _ => 0) (lam⁻¹ * q.1, q.2))) =
        ((graphVel ϱ (some d) P lam Z q - graphVel ϱ (some d) P lam (fun _ => 0) q) -
         (graphVel ϱ none P lam Z q - graphVel ϱ none P lam (fun _ => 0) q)) := fun q _ => by
      rw [show lam⁻¹ * q.1 = q.1 / lam by ring]
      rw [← graphVel_scaleX ϱ (some d) P hlam.ne' Z q, ← graphVel_scaleX ϱ (some d) P hlam.ne' (fun _ => 0) q,
          ← graphVel_scaleX ϱ none P hlam.ne' Z q, ← graphVel_scaleX ϱ none P hlam.ne' (fun _ => 0) q]
    have hcm_lam : CmLe2 P (m - 1) (fun q =>
        (graphVel ϱ (some d) P lam Z q - graphVel ϱ (some d) P lam (fun _ => 0) q) -
        (graphVel ϱ none P lam Z q - graphVel ϱ none P lam (fun _ => 0) q))
        (S_cmdn * max C_cf 1 * ε_cf / d₀) := by
      refine cmLe2_mono_C ?_ (cmLe2_congr hP heq_sc hbd_sc)
      have hinv_le : (max 1 |lam⁻¹|) ^ (m - 1) ≤ S_cmdn := by
        rw [hScmdn_def, abs_of_pos (inv_pos.2 hlam)]
        exact pow_le_pow_left₀ (by positivity) (max_le_max_left 1 (inv_anti₀ hlam_lo hl_lo)) (m - 1)
      have hCcf_nn : 0 ≤ C_cf * ε_cf / d := by
        have hmem : ((0 : ℝ), P.hi) ∈ (univ : Set ℝ) ×ˢ P.E :=
          ⟨trivial, by rw [hE_eq]; exact Or.inr ⟨hP.lo_lt_hi.le, le_rfl⟩⟩
        exact (norm_nonneg _).trans (hbd1.1.2 0 (Nat.zero_le _) _ hmem)
      have hCcf_le : C_cf * ε_cf / d ≤ max C_cf 1 * ε_cf / d₀ :=
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hεcf_pos.le)
          (lt_of_lt_of_le hd₀_pos hd).le).trans (div_le_div_of_nonneg_left (by positivity) hd₀_pos hd)
      calc (max 1 |lam⁻¹|) ^ (m - 1) * (C_cf * ε_cf / d)
          ≤ S_cmdn * (max C_cf 1 * ε_cf / d₀) := mul_le_mul hinv_le hCcf_le hCcf_nn hScmdn_pos.le
        _ = S_cmdn * max C_cf 1 * ε_cf / d₀ := by ring
    have hper1 : PerX N (fun q => ((graphVel ϱ (some d) P lam Z q - graphVel ϱ (some d) P lam (fun _ => 0) q) -
        (graphVel ϱ none P lam Z q - graphVel ϱ none P lam (fun _ => 0) q)).1) := fun q => by
      dsimp only [Prod.fst_sub]
      rw [graphVel_perX ϱ (some d) P N hZ_per q, graphVel_perX ϱ (some d) P N (fun _ => rfl) q,
          graphVel_perX ϱ none P N hZ_per q, graphVel_perX ϱ none P N (fun _ => rfl) q]
    have hper2 : PerX N (fun q => ((graphVel ϱ (some d) P lam Z q - graphVel ϱ (some d) P lam (fun _ => 0) q) -
        (graphVel ϱ none P lam Z q - graphVel ϱ none P lam (fun _ => 0) q)).2) := fun q => by
      dsimp only [Prod.snd_sub]
      rw [graphVel_perX ϱ (some d) P N hZ_per q, graphVel_perX ϱ (some d) P N (fun _ => rfl) q,
          graphVel_perX ϱ none P N hZ_per q, graphVel_perX ϱ none P N (fun _ => rfl) q]
    refine hmLe2_mono_C hP (by positivity) (by rw [hCz_def]; ring_nf; rfl)
      ⟨hHmCm hN_pos (by positivity) hper1 hcm_lam.1, hHmCm hN_pos (by positivity) hper2 hcm_lam.2⟩
  -- Combine Helper A + Helper B + flat cancellation for both `k = none` and `k = some d`!
  have hflat_cancel : ∀ (k₁ k₂ : Option ℝ) (q : ℝ × ℝ),
      (graphVel ϱ k₁ P lam₁ (fun p => Z₁ p + v p) q - graphVel ϱ k₂ P lam₁ (fun p => Z₁ p + v p) q) -
      (graphVel ϱ k₁ P lam₂ (fun p => Z₂ p + v p) q - graphVel ϱ k₂ P lam₂ (fun p => Z₂ p + v p) q) =
      ((graphVel ϱ k₂ P lam₂ (fun p => Z₂ p + v p) q - graphVel ϱ k₂ P lam₂ Z₂ q) -
       (graphVel ϱ k₁ P lam₂ (fun p => Z₂ p + v p) q - graphVel ϱ k₁ P lam₂ Z₂ q)) -
      ((graphVel ϱ k₂ P lam₁ (fun p => Z₁ p + v p) q - graphVel ϱ k₂ P lam₁ Z₁ q) -
       (graphVel ϱ k₁ P lam₁ (fun p => Z₁ p + v p) q - graphVel ϱ k₁ P lam₁ Z₁ q)) +
      (((graphVel ϱ k₁ P lam₁ Z₁ q - graphVel ϱ k₁ P lam₁ (fun _ => 0) q) -
        (graphVel ϱ k₂ P lam₁ Z₁ q - graphVel ϱ k₂ P lam₁ (fun _ => 0) q)) -
       ((graphVel ϱ k₁ P lam₂ Z₂ q - graphVel ϱ k₁ P lam₂ (fun _ => 0) q) -
        (graphVel ϱ k₂ P lam₂ Z₂ q - graphVel ϱ k₂ P lam₂ (fun _ => 0) q))) := fun k₁ k₂ q => by
    have h01 : graphVel ϱ k₁ P lam₁ (fun _ => 0) q = graphVel ϱ k₁ P lam₂ (fun _ => 0) q := by
      rw [graphVel_zero_indep ϱ k₁ hP hlam₁ q.1 q.2, graphVel_zero_indep ϱ k₁ hP hlam₂ q.1 q.2]
    have h02 : graphVel ϱ k₂ P lam₁ (fun _ => 0) q = graphVel ϱ k₂ P lam₂ (fun _ => 0) q := by
      rw [graphVel_zero_indep ϱ k₂ hP hlam₁ q.1 q.2, graphVel_zero_indep ϱ k₂ hP hlam₂ q.1 q.2]
    ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, h01, h02] <;> ring
  cases k with
  | none =>
    have hdeff : d_eff = d₀ := rfl
    rw [hdeff]
    have hA1 := hsub_tail (k' := none) hlam₁_lo hlam₁_hi trivial hZ₁_per hZ₁_cm
    have hA2 := hsub_tail (k' := none) hlam₂_lo hlam₂_hi trivial hZ₂_per hZ₂_cm
    have hB1 := hZ_tail hlam₁_lo hlam₁_hi le_rfl hZ₁_per hZ₁_cm
    have hB2 := hZ_tail hlam₂_lo hlam₂_hi le_rfl hZ₂_per hZ₂_cm
    have hcomb := hmLe2_add hN_pos hP (by positivity) (by positivity)
      (hmLe2_sub hN_pos hP (by positivity) (by positivity) hA2 hA1)
      (hmLe2_sub hN_pos hP (by positivity) (by positivity) hB2 hB1)
    refine hmLe2_mono_C hP (by positivity) ?_ (hmLe2_congr_E hN_pos hP (fun q _ => ?_) hcomb)
    · rw [hCt_def]
      have h1 : C_sub / d₀ ≤ max C_sub C_z / d₀ := div_le_div_of_nonneg_right (le_max_left _ _) hd₀_pos.le
      have h2 : C_z * √N / d₀ ≤ max C_sub C_z * √N / d₀ :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _)) hd₀_pos.le
      have h3 : 0 ≤ max C_sub C_z / d₀ := by positivity
      have h4 : 0 ≤ max C_sub C_z * √N / d₀ := by positivity
      have heq : 4 * max C_sub C_z * (√N + 1) / d₀ = 4 * (max C_sub C_z * √N / d₀) + 4 * (max C_sub C_z / d₀) := by ring
      rw [heq]; linarith
    · rw [hflat_cancel none (some d₀) q]
      ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub] <;> ring
  | some d =>
    have hdeff : d_eff = min d d₀ := rfl
    rw [hdeff]
    rcases le_or_gt d d₀ with hle | hgt
    · rw [min_eq_left hle]
      refine hmLe2_congr_E hN_pos hP (fun q _ => by simp) (hmLe2_zero hP (by rw [hCt_def]; positivity))
    · rw [min_eq_right hgt.le]
      have hA1 := hsub_tail (k' := some d) hlam₁_lo hlam₁_hi hgt.le hZ₁_per hZ₁_cm
      have hA2 := hsub_tail (k' := some d) hlam₂_lo hlam₂_hi hgt.le hZ₂_per hZ₂_cm
      have hB1d := hZ_tail hlam₁_lo hlam₁_hi hgt.le hZ₁_per hZ₁_cm
      have hB10 := hZ_tail hlam₁_lo hlam₁_hi le_rfl hZ₁_per hZ₁_cm
      have hB2d := hZ_tail hlam₂_lo hlam₂_hi hgt.le hZ₂_per hZ₂_cm
      have hB20 := hZ_tail hlam₂_lo hlam₂_hi le_rfl hZ₂_per hZ₂_cm
      have hcomb := hmLe2_add hN_pos hP (by positivity) (by positivity)
        (hmLe2_sub hN_pos hP (by positivity) (by positivity) hA2 hA1)
        (hmLe2_sub hN_pos hP (by positivity) (by positivity)
          (hmLe2_sub hN_pos hP (by positivity) (by positivity) hB1d hB10)
          (hmLe2_sub hN_pos hP (by positivity) (by positivity) hB2d hB20))
      refine hmLe2_mono_C hP (by positivity) ?_ (hmLe2_congr_E hN_pos hP (fun q _ => ?_) hcomb)
      · rw [hCt_def]
        have h1 : C_sub / d₀ ≤ max C_sub C_z / d₀ := div_le_div_of_nonneg_right (le_max_left _ _) hd₀_pos.le
        have h2 : C_z * √N / d₀ ≤ max C_sub C_z * √N / d₀ :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _)) hd₀_pos.le
        have h3 : 0 ≤ max C_sub C_z / d₀ := by positivity
        have heq : 4 * max C_sub C_z * (√N + 1) / d₀ = 4 * (max C_sub C_z * √N / d₀) + 4 * (max C_sub C_z / d₀) := by ring
        rw [heq]; linarith
      · rw [hflat_cancel (some d) (some d₀) q]
        ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub] <;> ring

/-! ### Section 3: Step 3 (Local Near `HmLe2 N P (m - 1)`) and Master Theorem `graphVel_cont_Hm` -/

private lemma integrable_cylMeasure_of_continuousOn {N : ℝ} (hN : 0 < N) {P : Profile} (hP : P.IsStrip)
    {F : ℝ × ℝ → ℝ} (hF : ContinuousOn F ((univ : Set ℝ) ×ˢ P.E)) :
    Integrable F (cylMeasure N P) := by
  have hP_pos : 0 < 2 * π * N := by positivity
  have hE_eq : P.E = cylE P.lo P.hi := profile_E_eq_union hP
  have hE_meas : MeasurableSet (cylE P.lo P.hi) := cylE_measurableSet P.lo P.hi
  rw [cylMeasure_eq_cylμ N hP]
  have : IsFiniteMeasure (cylμ (2 * π * N) P.lo P.hi) := isFiniteMeasure_cylμ hP_pos hP.lo_pos hP.lo_lt_hi
  have hK_comp : IsCompact (Icc 0 (2 * π * N) ×ˢ P.E) := by
    rw [hE_eq, cylE]; exact isCompact_Icc.prod (isCompact_Icc.union isCompact_Icc)
  obtain ⟨M, hM⟩ := hK_comp.exists_bound_of_continuousOn (hF.mono fun q hq => ⟨trivial, hq.2⟩)
  have ham : AEStronglyMeasurable F (cylμ (2 * π * N) P.lo P.hi) := by
    rw [cylμ_eq_restrict]
    exact (hF.mono fun q hq => ⟨trivial, by rw [hE_eq]; exact hq.2⟩).aestronglyMeasurable
      (measurableSet_Ioc.prod hE_meas)
  refine (integrable_const (max M 0)).mono' ham ?_
  rw [cylμ_eq_restrict]
  filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod hE_meas)] with q hq
  exact (hM q ⟨⟨hq.1.1.le, hq.1.2⟩, by rw [hE_eq]; exact hq.2⟩).trans (le_max_left _ _)

/-- Helper: any smooth `PerX N` function has a finite `CmLe P k` bound on `univ ×ˢ P.E`. -/
private lemma exists_cmLe_of_contDiff_perX {N : ℝ} (hN : 0 < N) {P : Profile} (hP : P.IsStrip)
    (k : ℕ) {v : ℝ × ℝ → ℝ} (hv_cd : ContDiff ℝ ∞ v) (hv_per : PerX N v) :
    ∃ M : ℝ, 0 < M ∧ CmLe P k v M := by
  have hP_pos : 0 < 2 * π * N := by positivity
  have hE_eq : P.E = Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi := profile_E_eq_union hP
  have hbd_i : ∀ i : ℕ, ∃ Mi ≥ (0 : ℝ), ∀ q : ℝ × ℝ, q.2 ∈ P.E → ‖iteratedFDeriv ℝ i v q‖ ≤ Mi := fun i => by
    obtain ⟨M0, hM0⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
      (s := Icc 0 (2 * π * N) ×ˢ Icc (-P.hi) P.hi) (hv_cd.continuous_iteratedFDeriv (by simp)).continuousOn
    refine ⟨max M0 0, le_max_right _ _, fun q hq => ?_⟩
    let n : ℤ := ⌊q.1 / (2 * π * N)⌋
    let x₀ : ℝ := q.1 - (n : ℝ) * (2 * π * N)
    have hx₀_lo : 0 ≤ x₀ := by
      have := (le_div_iff₀ hP_pos).1 (Int.floor_le (q.1 / (2 * π * N))); dsimp only [x₀, n]; linarith
    have hx₀_hi : x₀ ≤ 2 * π * N := by
      have := (div_lt_iff₀ hP_pos).1 (Int.lt_floor_add_one (q.1 / (2 * π * N))); dsimp only [x₀, n]; linarith
    have hper_n : ∀ p : ℝ × ℝ, v (p.1 + (n : ℝ) * (2 * π * N), p.2) = v p := fun p => by
      have hper1 : Function.Periodic (fun t => v (t, p.2)) (2 * π * N) := fun t => hv_per (t, p.2)
      exact hper1.int_mul n p.1
    have hfn : (fun p : ℝ × ℝ => v (p + ((n : ℝ) * (2 * π * N), 0))) = v :=
      funext fun p => by show v (p.1 + (n : ℝ) * (2 * π * N), p.2 + 0) = v p; rw [add_zero]; exact hper_n p
    have hshift : iteratedFDeriv ℝ i v q = iteratedFDeriv ℝ i v (x₀, q.2) := by
      have h1 : iteratedFDeriv ℝ i (fun p : ℝ × ℝ => v (p + ((n : ℝ) * (2 * π * N), 0))) (x₀, q.2) =
          iteratedFDeriv ℝ i v ((x₀, q.2) + ((n : ℝ) * (2 * π * N), 0)) := iteratedFDeriv_comp_add_right _ _ _
      rw [hfn] at h1
      have hpt : (x₀, q.2) + ((n : ℝ) * (2 * π * N), (0 : ℝ)) = q := by
        apply Prod.ext <;> dsimp only [Prod.fst_add, Prod.snd_add, x₀] <;> ring
      rw [hpt] at h1; exact h1.symm
    rw [hshift]
    have hmem : (x₀, q.2) ∈ Icc 0 (2 * π * N) ×ˢ Icc (-P.hi) P.hi := by
      refine ⟨⟨hx₀_lo, hx₀_hi⟩, ?_⟩
      rw [hE_eq] at hq
      rcases hq with h | h <;> exact ⟨by linarith [h.1, hP.lo_pos, hP.lo_lt_hi], by linarith [h.2, hP.lo_pos, hP.lo_lt_hi]⟩
    exact (hM0 (x₀, q.2) hmem).trans (le_max_left _ _)
  choose Mi hMi_nn hMi using hbd_i
  refine ⟨∑ i ∈ Finset.range (k + 1), Mi i + 1,
    by linarith [Finset.sum_nonneg (s := Finset.range (k + 1)) fun i _ => hMi_nn i], ?_⟩
  refine cmLe_of_contDiff hP (hv_cd.of_le (by simp)) fun i hi q hq => ?_
  exact (hMi i q hq.2).trans ((Finset.single_le_sum (f := Mi) (s := Finset.range (k + 1))
    (fun j _ => hMi_nn j) (Finset.mem_range.2 (by omega))).trans (by linarith))

/-- If `F` is `PerX N₁` and equals `H (q.1 / r, q.2)` on `Icc 1 (2π N₁ + 2) ×ˢ P.E` where `H` is
integrable on `cylμ (2π N₂) P.lo P.hi` with `2 * (2π N₁ + 3) < 2π N₂` and `r ∈ [1/2, 2]`,
then `F` is integrable on `cylMeasure N₁ P` (zero smoothness needed!). -/
private lemma integrable_cylMeasure_of_perX_eqOn_dilateX {P : Profile} (hP : P.IsStrip)
    {N₁ N₂ r : ℝ} (hN₁ : 0 < N₁) (hN₂ : 2 * (2 * π * N₁ + 3) < 2 * π * N₂)
    (hr_lo : 1 / 2 ≤ r) (_hr_hi : r ≤ 2) {F H : ℝ × ℝ → ℝ}
    (hF_per : PerX N₁ F) (hH_int : Integrable H (cylμ (2 * π * N₂) P.lo P.hi))
    (heq : ∀ q : ℝ × ℝ, q.1 ∈ Icc 1 (2 * π * N₁ + 2) → q.2 ∈ P.E → F q = H (q.1 / r, q.2)) :
    Integrable F (cylMeasure N₁ P) := by
  have hr_pos : 0 < r := by linarith
  have hP₁ : 0 < 2 * π * N₁ := by positivity
  have hP₂ : 0 < 2 * π * N₂ := by linarith
  have hE_eq : P.E = cylE P.lo P.hi := profile_E_eq_union hP
  have hE_meas : MeasurableSet (cylE P.lo P.hi) := cylE_measurableSet P.lo P.hi
  -- Step 1: `f := (Ioc 0 (2π N₂) ×ˢ E).indicator H` is `Integrable` on `volume` (`ℝ × ℝ`),
  -- hence `q ↦ f (q.1 / r, q.2)` is `Integrable` on `volume`.
  rw [cylμ_eq_restrict] at hH_int
  let S₂ : Set (ℝ × ℝ) := Ioc 0 (2 * π * N₂) ×ˢ cylE P.lo P.hi
  have hS₂_meas : MeasurableSet S₂ := measurableSet_Ioc.prod hE_meas
  have hf_int : Integrable (S₂.indicator H) (volume : Measure (ℝ × ℝ)) :=
    (integrable_indicator_iff hS₂_meas).2 hH_int
  let T : ℝ × ℝ → ℝ × ℝ := Prod.map (fun x : ℝ => r⁻¹ * x) id
  have hT_meas : Measurable T := (measurable_const.mul measurable_id).prodMap measurable_id
  have hmap_T : Measure.map T (volume : Measure (ℝ × ℝ)) = ENNReal.ofReal r • (volume : Measure (ℝ × ℝ)) := by
    have hm1 : Measurable (fun x : ℝ => r⁻¹ * x) := measurable_const.mul measurable_id
    dsimp only [T]
    rw [Measure.volume_eq_prod, ← Measure.map_prod_map volume volume hm1 measurable_id,
      Measure.map_id, Real.map_volume_mul_left (inv_ne_zero hr_pos.ne')]
    rw [inv_inv, abs_of_pos hr_pos, Measure.prod_smul_left]
  have hfT_int : Integrable (fun q : ℝ × ℝ => S₂.indicator H (q.1 / r, q.2)) (volume : Measure (ℝ × ℝ)) := by
    have hcomp : (fun q : ℝ × ℝ => S₂.indicator H (q.1 / r, q.2)) = (S₂.indicator H) ∘ T := by
      ext q; dsimp only [Function.comp, T, Prod.map, id]; rw [div_eq_inv_mul]
    rw [hcomp]
    refine (integrable_map_measure ?_ hT_meas.aemeasurable).1 ?_
    · rw [hmap_T]; exact hf_int.aestronglyMeasurable.smul_measure _
    · rw [hmap_T]; exact hf_int.smul_measure ENNReal.ofReal_ne_top
  -- Step 2: `F` is `IntegrableOn` `Icc 1 (2π N₁ + 2) ×ˢ E`:
  have hF_icc : IntegrableOn F (Icc 1 (2 * π * N₁ + 2) ×ˢ cylE P.lo P.hi) (volume : Measure (ℝ × ℝ)) := by
    refine hfT_int.integrableOn.congr_fun (fun q hq => ?_) (measurableSet_Icc.prod hE_meas)
    have hq_mem : (q.1 / r, q.2) ∈ S₂ := by
      refine ⟨⟨div_pos (by linarith [hq.1.1]) hr_pos, ?_⟩, hq.2⟩
      rw [div_le_iff₀ hr_pos]
      have h1 : q.1 ≤ 2 * π * N₁ + 2 := hq.1.2
      nlinarith [hr_lo, hN₂]
    dsimp only
    rw [Set.indicator_of_mem hq_mem, heq q hq.1 (by rw [hE_eq]; exact hq.2)]
  -- Step 3: Shift-invariance lemma for `PerX N₁ F`:
  have hshift_int : ∀ (c a b : ℝ), Ioc (a + c) (b + c) ⊆ Icc 1 (2 * π * N₁ + 2) →
      (∀ q : ℝ × ℝ, F (q.1 + c, q.2) = F q) →
      IntegrableOn F (Ioc a b ×ˢ cylE P.lo P.hi) (volume : Measure (ℝ × ℝ)) := fun c a b hsub hper_c => by
    have hmp := measurePreserving_add_right (volume : Measure (ℝ × ℝ)) (c, (0 : ℝ))
    have hemb := (MeasurableEquiv.addRight (c, (0 : ℝ))).measurableEmbedding
    have hpre : (fun q : ℝ × ℝ => q + (c, (0 : ℝ))) ⁻¹' (Ioc (a + c) (b + c) ×ˢ cylE P.lo P.hi) =
        Ioc a b ×ˢ cylE P.lo P.hi := by
      ext q; simp only [Set.mem_preimage, Set.mem_prod, Set.mem_Ioc, Prod.fst_add, Prod.snd_add, add_zero]
      constructor <;> rintro ⟨⟨h1, h2⟩, h3⟩ <;> exact ⟨⟨by linarith, by linarith⟩, h3⟩
    have hcomp : (F ∘ fun q : ℝ × ℝ => q + (c, (0 : ℝ))) = F := funext fun q => by
      change F (q.1 + c, q.2 + 0) = F q; rw [add_zero]; exact hper_c q
    have h1 := (hmp.integrableOn_comp_preimage hemb).2 (hF_icc.mono_set (Set.prod_mono hsub Subset.rfl))
    rwa [hpre, hcomp] at h1
  -- Step 4: Cover `Ioc 0 (2π N₁) ×ˢ E` depending on `1 ≤ 2π N₁` vs `2π N₁ < 1`:
  rw [cylMeasure_eq_cylμ N₁ hP, cylμ_eq_restrict]
  rcases le_or_gt 1 (2 * π * N₁) with hge1 | hlt1
  · have hcov : Ioc 0 (2 * π * N₁) ×ˢ cylE P.lo P.hi ⊆
        (Ioc 0 1 ×ˢ cylE P.lo P.hi) ∪ (Ioc 1 (2 * π * N₁) ×ˢ cylE P.lo P.hi) := by
      rintro ⟨x, y⟩ ⟨⟨hx0, hx1⟩, hy⟩
      rcases le_or_gt x 1 with h | h
      · exact Or.inl ⟨⟨hx0, h⟩, hy⟩
      · exact Or.inr ⟨⟨h, hx1⟩, hy⟩
    refine ((hshift_int (2 * π * N₁) 0 1 (fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩) hF_per).union
      (hF_icc.mono_set (Set.prod_mono (show Ioc 1 (2 * π * N₁) ⊆ Icc 1 (2 * π * N₁ + 2) from
        fun x hx => ⟨hx.1.le, by linarith [hx.2]⟩) Subset.rfl))).mono_set hcov
  · let n : ℕ := ⌈1 / (2 * π * N₁)⌉₊
    have hn_lo : 1 ≤ (n : ℝ) * (2 * π * N₁) := by
      have := (div_le_iff₀ hP₁).1 (Nat.le_ceil (1 / (2 * π * N₁))); linarith
    have hn_hi : (n : ℝ) * (2 * π * N₁) < 1 + 2 * π * N₁ := by
      have hpos_arg : 0 ≤ 1 / (2 * π * N₁) := by positivity
      have h1 : (n : ℝ) < 1 / (2 * π * N₁) + 1 := Nat.ceil_lt_add_one hpos_arg
      have h2 := mul_lt_mul_of_pos_right h1 hP₁
      rw [add_mul, div_mul_cancel₀ _ hP₁.ne', one_mul] at h2
      exact h2
    have hper_n : ∀ k : ℕ, ∀ q : ℝ × ℝ, F (q.1 + (k : ℝ) * (2 * π * N₁), q.2) = F q := fun k => by
      induction k with
      | zero => intro q; simp
      | succ k ih =>
        intro q
        have hstep : q.1 + ((k + 1 : ℕ) : ℝ) * (2 * π * N₁) = (q.1 + (k : ℝ) * (2 * π * N₁)) + 2 * π * N₁ := by
          push_cast; ring
        rw [hstep, hF_per (q.1 + (k : ℝ) * (2 * π * N₁), q.2), ih q]
    exact hshift_int ((n : ℝ) * (2 * π * N₁)) 0 (2 * π * N₁)
      (fun x hx => ⟨by linarith [hx.1, hn_lo], by linarith [hx.2, hn_hi, hlt1]⟩) (hper_n n)

/-- Helper for Step 3: given the period-`M_near` extended graphs `W₁ = Z_base + fe`, `W₂ = Z_base + ge`,
their `HmLe M_near` bounds (`velCut W₁ - velCut W₂` and `velCut W₂`), and local equality on `Icc 1 (2π N' + 2) × P.E`,
transfer to `HmLe2 N P (m - 1)` of `graphVel (some d_fixed) lam₁ (Z₁ + v) - graphVel (some d_fixed) lam₂ (Z₂ + v)`. -/
private lemma graphVel_near_transfer_HmLe2 (ϱ : GevreyBump) {P : Profile} (hP : P.IsStrip)
    {m : ℕ} (hm : 8 ≤ m) {d_fixed N lam_lo lam_hi lam₁ lam₂ M_near Δ ε₀ B_V2 C_dil C_d_mv S_dn : ℝ}
    (hd_4 : 4 * (P.hi + 1) ≤ d_fixed)
    (hN_pos : 0 < N) (hlam_lo : 0 < lam_lo) (hlam₂_lo : lam_lo ≤ lam₂) (_hlam₂_hi : lam₂ ≤ lam_hi)
    (hlam₁ : 0 < lam₁) (hMnear_pos : 0 < M_near) (hΔ : 0 ≤ Δ)
    (hε₀_pos : 0 < ε₀) (hε₀_lo : ε₀ ≤ P.lo / 2) (hε₀_4 : ε₀ ≤ 1 / 4)
    (hBV2_pos : 0 < B_V2) (hCdil_pos : 0 < C_dil) (hCdmv_nn : 0 ≤ C_d_mv)
    (hSdn_ge : max (√lam₂) (√lam₂ / lam₂ ^ (m - 1)) ≤ S_dn)
    (hr_lo : 3 / 4 ≤ lam₁ / lam₂) (hr_hi : lam₁ / lam₂ ≤ 5 / 4)
    (hr_sub : |lam₁ / lam₂ - 1| ≤ lam_lo⁻¹ * Δ)
    (hMnear_big : 2 * (2 * π * (N / lam₂) + 3) < 2 * π * M_near)
    {χ : ℝ → ℝ} (hχ_one : ∀ x ∈ Icc (1 / 2 : ℝ) (2 * (2 * π * (N / lam_lo) + 2)), χ x = 1)
    (hDilHm : ∀ {V : ℝ × ℝ → ℝ} {B r' : ℝ}, 0 ≤ B → 1 / 2 ≤ r' → r' ≤ 2 → PerX M_near V →
      HmLe M_near P m V B → HmLe M_near P (m - 1) (fun q => χ q.1 * (V (q.1 / r', q.2) - V q)) (C_dil * |r' - 1| * B))
    {Z₁ Z₂ v W₁ W₂ : ℝ × ℝ → ℝ}
    (hZ₁_per : PerX N Z₁) (hZ₂_per : PerX N Z₂) (hv_per : PerX N v)
    (hY1_cm2 : CmLe P 2 (fun p => Z₁ (lam₂ * p.1, p.2) + v (lam₂ * p.1, p.2)) ε₀)
    (hY2_cm2 : CmLe P 2 (fun p => Z₂ (lam₂ * p.1, p.2) + v (lam₂ * p.1, p.2)) ε₀)
    (hW1_per : PerX M_near W₁) (hW2_per : PerX M_near W₂)
    (hW1_cd : ContDiff ℝ (2 : ℕ) W₁) (hW2_cd : ContDiff ℝ (2 : ℕ) W₂)
    (hW1_bd2 : ∀ l ≤ 2, ∀ q, ‖iteratedFDeriv ℝ l W₁ q‖ ≤ ε₀)
    (hW2_bd2 : ∀ l ≤ 2, ∀ q, ‖iteratedFDeriv ℝ l W₂ q‖ ≤ ε₀)
    (hMV1 : HmLe M_near P (m - 1) (fun a => vel1Cut ϱ d_fixed P.hi P.p W₁ a - vel1Cut ϱ d_fixed P.hi P.p W₂ a) (C_d_mv * Δ))
    (hMV2 : HmLe M_near P (m - 1) (fun a => vel2Cut ϱ d_fixed P.hi P.p W₁ a - vel2Cut ϱ d_fixed P.hi P.p W₂ a) (C_d_mv * Δ))
    (hV2_hm1 : HmLe M_near P m (vel1Cut ϱ d_fixed P.hi P.p W₂) B_V2)
    (hV2_hm2 : HmLe M_near P m (vel2Cut ϱ d_fixed P.hi P.p W₂) B_V2)
    (hagree1 : ∀ q : ℝ × ℝ, q.1 ∈ Icc 1 (2 * π * (N / lam₂) + 2) → q.2 ∈ P.E →
      ∀ x' : ℝ, |x' - q.1 / (lam₁ / lam₂)| ≤ d_fixed → ∀ y' ∈ P.E,
        Z₁ (lam₂ * ((lam₁ / lam₂) * x'), y') + v (lam₂ * ((lam₁ / lam₂) * x'), y') = W₁ (x', y'))
    (hagree2 : ∀ q : ℝ × ℝ, q.1 ∈ Icc 1 (2 * π * (N / lam₂) + 2) → q.2 ∈ P.E →
      ∀ x' : ℝ, |x' - q.1| ≤ d_fixed → ∀ y' ∈ P.E,
        Z₂ (lam₂ * x', y') + v (lam₂ * x', y') = W₂ (x', y')) :
    HmLe2 N P (m - 1) (fun q =>
      graphVel ϱ (some d_fixed) P lam₁ (fun p => Z₁ p + v p) q -
      graphVel ϱ (some d_fixed) P lam₂ (fun p => Z₂ p + v p) q)
      (S_dn * ((2 : ℝ) ^ m * (C_d_mv + (4 / 3 : ℝ) * C_dil * lam_lo⁻¹ * B_V2)) * Δ) := by
  have hlam₂ : 0 < lam₂ := lt_of_lt_of_le hlam_lo hlam₂_lo
  have hd_pos : 0 < d_fixed := by linarith [hP.lo_pos, hP.lo_lt_hi]
  have hN'_pos : 0 < N / lam₂ := div_pos hN_pos hlam₂
  have hN'_le : N / lam₂ ≤ N / lam_lo := div_le_div_of_nonneg_left hN_pos.le hlam_lo hlam₂_lo
  set r : ℝ := lam₁ / lam₂
  have hr_pos : 0 < r := by linarith only [hr_lo]
  have hrinv_lo : 1 / 2 ≤ r⁻¹ := by rw [one_div, inv_le_inv₀ zero_lt_two hr_pos]; linarith only [hr_hi]
  have hrinv_hi : r⁻¹ ≤ 2 := by rw [inv_le_comm₀ hr_pos zero_lt_two]; linarith only [hr_lo]
  have hrinv_sub : |r⁻¹ - 1| ≤ (4 / 3 : ℝ) * lam_lo⁻¹ * Δ := by
    have heq : r⁻¹ - 1 = (1 - r) / r := by field_simp [hr_pos.ne']
    rw [heq, abs_div, abs_sub_comm, abs_of_pos hr_pos, div_eq_inv_mul]
    have hinv : r⁻¹ ≤ 4 / 3 := by rw [inv_le_comm₀ hr_pos (by norm_num : (0 : ℝ) < 4 / 3)]; linarith only [hr_lo]
    calc r⁻¹ * |r - 1| ≤ (4 / 3 : ℝ) * (lam_lo⁻¹ * Δ) :=
          mul_le_mul hinv hr_sub (abs_nonneg _) (by norm_num)
      _ = (4 / 3 : ℝ) * lam_lo⁻¹ * Δ := by ring
  have hV2_per := velCut_perX_of_perX ϱ (P := P) (d := d_fixed) hW2_per
  have hDil1_hm := hDilHm hBV2_pos.le hrinv_lo hrinv_hi (fun q => hV2_per.1 q.1 q.2) hV2_hm1
  have hDil2_hm := hDilHm hBV2_pos.le hrinv_lo hrinv_hi (fun q => hV2_per.2 q.1 q.2) hV2_hm2
  let H₁ : ℝ × ℝ → ℝ := fun u =>
    (vel1Cut ϱ d_fixed P.hi P.p W₁ u - vel1Cut ϱ d_fixed P.hi P.p W₂ u) -
      χ u.1 * (vel1Cut ϱ d_fixed P.hi P.p W₂ (u.1 / r⁻¹, u.2) - vel1Cut ϱ d_fixed P.hi P.p W₂ u)
  let H₂ : ℝ × ℝ → ℝ := fun u =>
    (vel2Cut ϱ d_fixed P.hi P.p W₁ u - vel2Cut ϱ d_fixed P.hi P.p W₂ u) -
      χ u.1 * (vel2Cut ϱ d_fixed P.hi P.p W₂ (u.1 / r⁻¹, u.2) - vel2Cut ϱ d_fixed P.hi P.p W₂ u)
  have hH1_hm : HmLe M_near P (m - 1) H₁ ((C_d_mv + (4 / 3 : ℝ) * C_dil * lam_lo⁻¹ * B_V2) * Δ) := by
    have h2 : HmLe M_near P (m - 1)
        (fun u => χ u.1 * (vel1Cut ϱ d_fixed P.hi P.p W₂ (u.1 / r⁻¹, u.2) - vel1Cut ϱ d_fixed P.hi P.p W₂ u))
        ((4 / 3 : ℝ) * C_dil * lam_lo⁻¹ * B_V2 * Δ) :=
      hmLe_mono_C' hP (by positivity)
        (by
          have hm' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrinv_sub hCdil_pos.le) hBV2_pos.le
          linarith only [hm']) hDil1_hm
    exact hmLe_mono_C' hP (by positivity) (by ring_nf; rfl) (hmLe_sub' hMnear_pos hP (by positivity) (by positivity) hMV1 h2)
  have hH2_hm : HmLe M_near P (m - 1) H₂ ((C_d_mv + (4 / 3 : ℝ) * C_dil * lam_lo⁻¹ * B_V2) * Δ) := by
    have h2 : HmLe M_near P (m - 1)
        (fun u => χ u.1 * (vel2Cut ϱ d_fixed P.hi P.p W₂ (u.1 / r⁻¹, u.2) - vel2Cut ϱ d_fixed P.hi P.p W₂ u))
        ((4 / 3 : ℝ) * C_dil * lam_lo⁻¹ * B_V2 * Δ) :=
      hmLe_mono_C' hP (by positivity)
        (by
          have hm' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrinv_sub hCdil_pos.le) hBV2_pos.le
          linarith only [hm']) hDil2_hm
    exact hmLe_mono_C' hP (by positivity) (by ring_nf; rfl) (hmLe_sub' hMnear_pos hP (by positivity) (by positivity) hMV2 h2)
  let Y₁ : ℝ × ℝ → ℝ := fun p => Z₁ (lam₂ * p.1, p.2) + v (lam₂ * p.1, p.2)
  let Y₂ : ℝ × ℝ → ℝ := fun p => Z₂ (lam₂ * p.1, p.2) + v (lam₂ * p.1, p.2)
  have hY1_per : PerX (N / lam₂) Y₁ := fun p => by
    dsimp only [Y₁]
    rw [show lam₂ * (p.1 + 2 * π * (N / lam₂)) = lam₂ * p.1 + 2 * π * N by field_simp [hlam₂.ne'],
        hZ₁_per (lam₂ * p.1, p.2), hv_per (lam₂ * p.1, p.2)]
  have hY2_per : PerX (N / lam₂) Y₂ := fun p => by
    dsimp only [Y₂]
    rw [show lam₂ * (p.1 + 2 * π * (N / lam₂)) = lam₂ * p.1 + 2 * π * N by field_simp [hlam₂.ne'],
        hZ₂_per (lam₂ * p.1, p.2), hv_per (lam₂ * p.1, p.2)]
  have hY1_ok := graphOK_of_cmLe_small' hP (by omega) hε₀_pos.le hε₀_lo (by linarith only [hε₀_4]) hY1_cm2
  have hY2_ok := graphOK_of_cmLe_small' hP (by omega) hε₀_pos.le hε₀_lo (by linarith only [hε₀_4]) hY2_cm2
  have hW1_cm2 : CmLe P 2 W₁ ε₀ := cmLe_of_contDiff hP hW1_cd (fun l hl q _ => hW1_bd2 l hl q)
  have hW2_cm2 : CmLe P 2 W₂ ε₀ := cmLe_of_contDiff hP hW2_cd (fun l hl q _ => hW2_bd2 l hl q)
  have hW1_ok := graphOK_of_cmLe_small' hP (by omega) hε₀_pos.le hε₀_lo (by linarith only [hε₀_4]) hW1_cm2
  have hW2_ok := graphOK_of_cmLe_small' hP (by omega) hε₀_pos.le hε₀_lo (by linarith only [hε₀_4]) hW2_cm2
  let G : ℝ × ℝ → ℝ × ℝ := fun q => graphVel ϱ (some d_fixed) P r Y₁ q - graphVel ϱ (some d_fixed) P 1 Y₂ q
  have hloc_G : ∀ q : ℝ × ℝ, q.1 ∈ Icc 1 (2 * π * (N / lam₂) + 2) → q.2 ∈ P.E →
      G q = (H₁ (q.1 / r, q.2), H₂ (q.1 / r, q.2)) := by
    intro q hq1 hq2
    have hq_lo_mem : q.1 ∈ Icc 1 (2 * π * (N / lam_lo) + 2) := by
      have hm' := mul_le_mul_of_nonneg_left hN'_le (by positivity : (0 : ℝ) ≤ 2 * π)
      exact ⟨hq1.1, by linarith only [hq1.2, hm']⟩
    have hqr_mem : q.1 / r ∈ Icc (1 / 2 : ℝ) (2 * (2 * π * (N / lam_lo) + 2)) := by
      refine ⟨?_, ?_⟩
      · rw [le_div_iff₀ hr_pos]; linarith only [hq1.1, hr_hi]
      · rw [div_le_iff₀ hr_pos]
        have h1 : q.1 ≤ 2 * π * (N / lam_lo) + 2 := hq_lo_mem.2
        have h2 : 0 ≤ 2 * π * (N / lam_lo) + 2 := by positivity
        nlinarith only [hr_lo, h1, h2]
    have hχqr : χ (q.1 / r) = 1 := hχ_one (q.1 / r) hqr_mem
    have hdiv_rinv : q.1 / r / r⁻¹ = q.1 := by field_simp [hr_pos.ne']
    have hloc1 := graphVel_cut_local_eq ϱ hP hN'_pos hMnear_pos hd_pos hr_pos
      hY1_per (cmLe_mono_order (by omega) hY1_cm2) hY1_ok
      hW1_per (cmLe_mono_order (by omega) hW1_cm2) hW1_ok hq2
      (fun x' hx' y' hy' => (hagree1 q hq1 hq2 x' hx' y' hy').symm)
    have hloc2 := graphVel_cut_local_eq ϱ hP hN'_pos hMnear_pos hd_pos one_pos
      hY2_per (cmLe_mono_order (by omega) hY2_cm2) hY2_ok
      hW2_per (cmLe_mono_order (by omega) hW2_cm2) hW2_ok hq2 (fun x' hx' y' hy' => by
        rw [div_one] at hx'; rw [one_mul]; exact (hagree2 q hq1 hq2 x' hx' y' hy').symm)
    dsimp only [G, H₁, H₂]; rw [hloc1, hloc2, div_one, hχqr, one_mul, one_mul, hdiv_rinv]
    have h0_eq : graphVel ϱ (some d_fixed) P 1 (fun _ => 0) (q.1 / r, q.2) =
        graphVel ϱ (some d_fixed) P 1 (fun _ => 0) q := by
      rw [graphVel_zero_indep ϱ (some d_fixed) hP one_pos (q.1 / r) q.2,
          graphVel_zero_indep ϱ (some d_fixed) hP one_pos q.1 q.2]
    have hv1 := graphVel_cut_sub_zero_eq_velCut ϱ hP hMnear_pos hd_4 hW1_per (cmLe_mono_order (by omega) hW1_cm2)
      hW1_ok hε₀_pos.le hε₀_4 hW1_cd hW1_bd2 (fun _ _ => rfl) (a := (q.1 / r, q.2)) hq2
    have hv2 := graphVel_cut_sub_zero_eq_velCut ϱ hP hMnear_pos hd_4 hW2_per (cmLe_mono_order (by omega) hW2_cm2)
      hW2_ok hε₀_pos.le hε₀_4 hW2_cd hW2_bd2 (fun _ _ => rfl) (a := q) hq2
    have hsub_eq : graphVel ϱ (some d_fixed) P 1 W₁ (q.1 / r, q.2) - graphVel ϱ (some d_fixed) P 1 W₂ q =
        (graphVel ϱ (some d_fixed) P 1 W₁ (q.1 / r, q.2) - graphVel ϱ (some d_fixed) P 1 (fun _ => 0) (q.1 / r, q.2)) -
        (graphVel ϱ (some d_fixed) P 1 W₂ q - graphVel ϱ (some d_fixed) P 1 (fun _ => 0) q) := by
      rw [h0_eq]; ext <;> simp only [Prod.fst_sub, Prod.snd_sub] <;> ring
    rw [hsub_eq, hv1, hv2]
    ext <;> simp only [Prod.fst_sub, Prod.snd_sub] <;> ring
  have hG_per : PerX (N / lam₂) G := fun q => by
    dsimp only [G]
    rw [graphVel_perX ϱ (some d_fixed) P (N / lam₂) (lam := r) hY1_per q,
        graphVel_perX ϱ (some d_fixed) P (N / lam₂) (lam := 1) hY2_per q]
  have hG1_per : PerX (N / lam₂) (fun q => (G q).1) := fun q => congrArg Prod.fst (hG_per q)
  have hG2_per : PerX (N / lam₂) (fun q => (G q).2) := fun q => congrArg Prod.snd (hG_per q)
  have hG1_int : Integrable (fun q => (G q).1) (cylMeasure (N / lam₂) P) :=
    integrable_cylMeasure_of_perX_eqOn_dilateX hP hN'_pos hMnear_big (by linarith only [hr_lo]) (by linarith only [hr_hi])
      hG1_per
      ((hmLe_iff_hmCylJ M_near hP _ _ _).1 hH1_hm).1
      (fun q hq1 hq2 => congrArg Prod.fst (hloc_G q hq1 hq2))
  have hG2_int : Integrable (fun q => (G q).2) (cylMeasure (N / lam₂) P) :=
    integrable_cylMeasure_of_perX_eqOn_dilateX hP hN'_pos hMnear_big (by linarith only [hr_lo]) (by linarith only [hr_hi])
      hG2_per
      ((hmLe_iff_hmCylJ M_near hP _ _ _).1 hH2_hm).1
      (fun q hq1 hq2 => congrArg Prod.snd (hloc_G q hq1 hq2))
  have hG1_hm : HmLe (N / lam₂) P (m - 1) (fun q => (G q).1)
      ((2 : ℝ) ^ m * (C_d_mv + (4 / 3 : ℝ) * C_dil * lam_lo⁻¹ * B_V2) * Δ) := by
    have h := hmLe_of_eqOn_period_dilateX hP hN'_pos hMnear_big (by linarith only [hr_lo]) (by linarith only [hr_hi]) (by positivity)
      hG1_per hG1_int hH1_hm
      (fun q hq1 hq2 => congrArg Prod.fst (hloc_G q hq1 hq2))
    rw [show m - 1 + 1 = m by omega] at h
    exact hmLe_mono_C' hP (by positivity) (by ring_nf; rfl) h
  have hG2_hm : HmLe (N / lam₂) P (m - 1) (fun q => (G q).2)
      ((2 : ℝ) ^ m * (C_d_mv + (4 / 3 : ℝ) * C_dil * lam_lo⁻¹ * B_V2) * Δ) := by
    have h := hmLe_of_eqOn_period_dilateX hP hN'_pos hMnear_big (by linarith only [hr_lo]) (by linarith only [hr_hi]) (by positivity)
      hG2_per hG2_int hH2_hm
      (fun q hq1 hq2 => congrArg Prod.snd (hloc_G q hq1 hq2))
    rw [show m - 1 + 1 = m by omega] at h
    exact hmLe_mono_C' hP (by positivity) (by ring_nf; rfl) h
  have hG_resc : ∀ q : ℝ × ℝ,
      graphVel ϱ (some d_fixed) P lam₁ (fun p => Z₁ p + v p) q -
        graphVel ϱ (some d_fixed) P lam₂ (fun p => Z₂ p + v p) q = G (q.1 / lam₂, q.2) := fun q => by
    dsimp only [G]
    have h1 := graphVel_scaleX ϱ (some d_fixed) P hlam₁.ne' (fun p => Z₁ p + v p) q
    have h1' := graphVel_scaleX ϱ (some d_fixed) P hr_pos.ne' Y₁ (q.1 / lam₂, q.2)
    have hY1r : (fun p : ℝ × ℝ => Y₁ (r * p.1, p.2)) = fun p => Z₁ (lam₁ * p.1, p.2) + v (lam₁ * p.1, p.2) := by
      ext p; dsimp only [Y₁, r]
      have hmul : lam₂ * (lam₁ / lam₂ * p.1) = lam₁ * p.1 := by field_simp [hlam₂.ne']
      rw [hmul]
    have harg : (q.1 / lam₂) / r = q.1 / lam₁ := by dsimp only [r]; field_simp [hlam₁.ne', hlam₂.ne']
    have h2 := graphVel_scaleX ϱ (some d_fixed) P hlam₂.ne' (fun p => Z₂ p + v p) q
    rw [h1', hY1r, harg, ← h1]; dsimp only [Y₂]; rw [← h2]
  have hfin1 := hmLe_rescale_down_1 hP hN_pos hlam₂ hG1_per hG1_hm
  have hfin2 := hmLe_rescale_down_1 hP hN_pos hlam₂ hG2_per hG2_hm
  refine ⟨hmLe_mono_C' hP (by positivity)
      ((mul_le_mul_of_nonneg_right hSdn_ge (by positivity)).trans_eq (by ring))
      (hmLe_congr_E' hN_pos hP (fun q _ => (congrArg Prod.fst (hG_resc q)).symm) hfin1),
    hmLe_mono_C' hP (by positivity)
      ((mul_le_mul_of_nonneg_right hSdn_ge (by positivity)).trans_eq (by ring))
      (hmLe_congr_E' hN_pos hP (fun q _ => (congrArg Prod.snd (hG_resc q)).symm) hfin2)⟩

/-- Helper for Step 3: `C^{m-1}` bound for the window difference `d_pert` on period `M_near`. -/
private lemma near_dpert_cm_bd {m : ℕ} (hm : 8 ≤ m)
    {M_near b_w c_w s₀ r lam_lo Δ C_ψ2 C_d1 B_Z B_Y : ℝ}
    (hMnear_pos : 0 < M_near) (hbw2 : 2 ≤ b_w) (hbwc : b_w < c_w) (hcw_lt : c_w + 2 < 2 * π * M_near)
    (hs₀_pos : 0 < s₀) (hlam_lo : 0 < lam_lo) (hΔ : 0 ≤ Δ)
    (hr_lo : 3 / 4 ≤ r) (hr_hi : r ≤ 5 / 4) (hr_sub : |r - 1| ≤ lam_lo⁻¹ * Δ)
    (_hCψ2 : 0 < C_ψ2) (hCd1 : 0 < C_d1) (hBZ : 0 ≤ B_Z) (hBY : 0 ≤ B_Y)
    (hShift2 : ∀ {M b c s₀' B : ℝ} {f : ℝ × ℝ → ℝ}, 0 < M → 2 ≤ b → b < c → c + 2 < 2 * π * M → 0 ≤ B →
      ContDiff ℝ (m - 1 : ℕ) f →
      (∀ i ≤ m - 1, ∀ q : ℝ × ℝ, q.1 ∈ Icc (b - 1 - s₀') (c + 1 - s₀') → ‖iteratedFDeriv ℝ i f q‖ ≤ B) →
      ContDiff ℝ (m - 1 : ℕ) (shiftedPerMod M b c s₀' f) ∧ PerX M (shiftedPerMod M b c s₀' f) ∧
        ∀ i ≤ m - 1, ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ i (shiftedPerMod M b c s₀' f) q‖ ≤ C_ψ2 * B)
    (hDil1 : ∀ {R c B : ℝ} {f : ℝ × ℝ → ℝ}, 0 ≤ R → 1 / 2 ≤ c → c ≤ 2 → 0 ≤ B →
      ContDiff ℝ ((m - 1) + 1 : ℕ) f → (∀ l ≤ (m - 1) + 1, ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ l f q‖ ≤ B) →
      ∀ j ≤ m - 1, ∀ q : ℝ × ℝ, |q.1| ≤ R →
        ‖iteratedFDeriv ℝ j (fun p : ℝ × ℝ => f (c * p.1, p.2) - f p) q‖ ≤ C_d1 * (R + 1) * |c - 1| * B)
    {Z1e Z2e Y2e : ℝ × ℝ → ℝ}
    (hZediff_cd : ContDiff ℝ (m + 2 : ℕ) (fun q => Z1e q - Z2e q))
    (hZediff_bd : ∀ j ≤ m + 2, ∀ q, ‖iteratedFDeriv ℝ j (fun q => Z1e q - Z2e q) q‖ ≤ B_Z * Δ)
    (hY2e_cd : ContDiff ℝ (m : ℕ) Y2e)
    (hY2e_bd : ∀ j ≤ m, ∀ q, ‖iteratedFDeriv ℝ j Y2e q‖ ≤ B_Y) :
    let d_pert := shiftedPerMod M_near b_w c_w s₀ (fun p => (Z1e (r * p.1, p.2) - Z2e (r * p.1, p.2)) + (Y2e (r * p.1, p.2) - Y2e p))
    ContDiff ℝ (m - 1 : ℕ) d_pert ∧ PerX M_near d_pert ∧
      (∀ j ≤ m - 1, ∀ q : ℝ × ℝ,
        ‖iteratedFDeriv ℝ j d_pert q‖ ≤ C_ψ2 * ((2 : ℝ) ^ (m - 1) * B_Z + C_d1 * (c_w + s₀ + 2) * lam_lo⁻¹ * B_Y) * Δ) := by
  have hr_pos : 0 < r := by linarith only [hr_lo]
  have hcw_pos : 0 < c_w := by linarith only [hbw2, hbwc]
  have hd1_cd : ContDiff ℝ (m - 1 : ℕ) (fun p : ℝ × ℝ => Z1e (r * p.1, p.2) - Z2e (r * p.1, p.2)) :=
    (hZediff_cd.comp ((contDiff_const.mul contDiff_fst).prodMk contDiff_snd)).of_le (Nat.cast_le.2 (by omega))
  have hd2_cd : ContDiff ℝ (m - 1 : ℕ) (fun p : ℝ × ℝ => Y2e (r * p.1, p.2) - Y2e p) :=
    ((hY2e_cd.comp ((contDiff_const.mul contDiff_fst).prodMk contDiff_snd)).sub hY2e_cd).of_le
      (Nat.cast_le.2 (by omega))
  have hsh := hShift2 (s₀' := s₀)
    (B := ((2 : ℝ) ^ (m - 1) * B_Z + C_d1 * (c_w + s₀ + 2) * lam_lo⁻¹ * B_Y) * Δ)
    hMnear_pos hbw2 hbwc hcw_lt (by positivity) (hd1_cd.add hd2_cd) (fun j hj q hq => by
      change ‖iteratedFDeriv ℝ j ((fun p : ℝ × ℝ => Z1e (r * p.1, p.2) - Z2e (r * p.1, p.2)) +
        (fun p : ℝ × ℝ => Y2e (r * p.1, p.2) - Y2e p)) q‖ ≤ _
      rw [iteratedFDeriv_add_apply (hd1_cd.of_le (Nat.cast_le.2 hj)).contDiffAt
        (hd2_cd.of_le (Nat.cast_le.2 hj)).contDiffAt]
      have hb1 : ‖iteratedFDeriv ℝ j (fun p : ℝ × ℝ => Z1e (r * p.1, p.2) - Z2e (r * p.1, p.2)) q‖ ≤
          (2 : ℝ) ^ (m - 1) * B_Z * Δ := by
        let L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := (r • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)
        have hL : ‖L‖ ≤ 2 := ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun w => by
          change ‖(r * w.1, w.2)‖ ≤ 2 * ‖w‖
          rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
          refine max_le ?_ ?_
          · rw [abs_mul, abs_of_pos hr_pos]; exact mul_le_mul (by linarith only [hr_hi]) (le_max_left _ _) (abs_nonneg _) (by norm_num)
          · have hnn : 0 ≤ max |w.1| |w.2| := le_max_of_le_left (abs_nonneg w.1); linarith only [le_max_right |w.1| |w.2|, hnn]
        rw [show (fun p : ℝ × ℝ => Z1e (r * p.1, p.2) - Z2e (r * p.1, p.2)) = (fun p => Z1e p - Z2e p) ∘ L from rfl,
          L.iteratedFDeriv_comp_right (hZediff_cd.of_le (Nat.cast_le.2 (show j ≤ m + 2 by omega))) q (by exact_mod_cast le_rfl)]
        calc ‖(iteratedFDeriv ℝ j (fun p => Z1e p - Z2e p) (L q)).compContinuousLinearMap fun _ => L‖
            ≤ ‖iteratedFDeriv ℝ j (fun p => Z1e p - Z2e p) (L q)‖ * ∏ _l : Fin j, ‖L‖ :=
              ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
          _ ≤ (B_Z * Δ) * (2 : ℝ) ^ j := by
              rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
              exact mul_le_mul (hZediff_bd j (by omega) (L q)) (pow_le_pow_left₀ (norm_nonneg _) hL j)
                (pow_nonneg (norm_nonneg _) j) (by positivity)
          _ ≤ (2 : ℝ) ^ (m - 1) * B_Z * Δ := by
              have hp : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ (m - 1) := pow_le_pow_right₀ (by norm_num) hj
              have := mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ B_Z * Δ)
              linarith only [this]
      have hb2 : ‖iteratedFDeriv ℝ j (fun p : ℝ × ℝ => Y2e (r * p.1, p.2) - Y2e p) q‖ ≤
          C_d1 * (c_w + s₀ + 2) * lam_lo⁻¹ * B_Y * Δ := by
        have hq_abs : |q.1| ≤ c_w + s₀ + 1 := abs_le.2 ⟨by linarith only [hq.1, hbw2, hcw_pos, hs₀_pos],
          by linarith only [hq.2, hs₀_pos]⟩
        have hd := hDil1 (R := c_w + s₀ + 1) (c := r) (B := B_Y) (by linarith only [hcw_pos, hs₀_pos])
          (by linarith only [hr_lo]) (by linarith only [hr_hi]) hBY
          (hY2e_cd.of_le (Nat.cast_le.2 (show m - 1 + 1 ≤ m by omega))) (fun l hl => hY2e_bd l (by omega)) j hj q hq_abs
        refine hd.trans ?_
        rw [show c_w + s₀ + 1 + 1 = c_w + s₀ + 2 by ring]
        have h1 := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hr_sub (show 0 ≤ C_d1 * (c_w + s₀ + 2) by positivity)) hBY
        linarith only [h1]
      exact (norm_add_le _ _).trans ((add_le_add hb1 hb2).trans_eq (by ring)))
  exact ⟨hsh.1, hsh.2.1, fun j hj q => (hsh.2.2 j hj q).trans_eq (by ring)⟩

/-- Pure arithmetic smallness helper for `graphVel_near_smooth_HmLe2`. -/
private lemma near_smallness_bounds
    {ε₀ C_ψ C_ext S_cm C_ext2 C_sob1 C_sobN C_sh sqK S_up C_w C_hm1 sqM Δ K_Z K_g K_df ε_n η_n : ℝ}
    (hε₀ : 0 < ε₀) (hCψ : 0 < C_ψ) (hCext : 0 < C_ext) (hScm : 0 < S_cm)
    (hCext2 : 0 < C_ext2) (hCsob1 : 0 < C_sob1) (hCsobN : 0 < C_sobN)
    (hCsh : 0 < C_sh) (hsqK : 0 ≤ sqK) (hSup : 0 < S_up) (hΔ : 0 ≤ Δ)
    (hKZ : K_Z = (C_ψ + 1) * (C_ext + 1) * S_cm + 1)
    (hKg : K_g = (C_ext2 + 1) * (C_sob1 + C_sobN + 1) * (C_sh * sqK + 1) * S_up + 1)
    (hKdf : K_df = max (C_ext2 * C_w) (C_hm1 * sqM * C_w)) (hKdf_pos : 0 < K_df)
    (hεn : ε_n = ε₀ / (8 * K_Z)) (hηn : η_n = ε₀ / (8 * K_g))
    (hΔ_le : Δ ≤ ε₀ / (4 * K_df)) :
    C_ψ * (C_ext * (S_cm * ε_n)) ≤ ε₀ / 8 ∧
    S_cm * ε_n ≤ ε₀ / 8 ∧
    C_ext2 * (C_sob1 * (C_sh * sqK * (S_up * η_n))) ≤ ε₀ / 8 ∧
    C_sh * sqK * (S_up * η_n) ≤ ε₀ / 8 ∧
    C_sobN * (S_up * η_n) ≤ ε₀ / 8 ∧
    C_ext2 * (C_w * Δ) ≤ ε₀ / 4 ∧
    C_hm1 * sqM * (C_w * Δ) ≤ ε₀ / 4 := by
  have hKZ_pos : 0 < K_Z := by rw [hKZ]; positivity
  have hKg_pos : 0 < K_g := by rw [hKg]; positivity
  have hεn_pos : 0 < ε_n := by rw [hεn]; positivity
  have hηn_pos : 0 < η_n := by rw [hηn]; positivity
  have hεn_eq : ε_n * (8 * K_Z) = ε₀ := by rw [hεn]; field_simp
  have hηn_eq : η_n * (8 * K_g) = ε₀ := by rw [hηn]; field_simp
  have hΔ_eq : Δ * (4 * K_df) ≤ ε₀ := (le_div_iff₀ (by positivity)).1 hΔ_le
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h2 : C_ψ * (C_ext * S_cm) ≤ K_Z := by
      rw [hKZ]; have : 0 ≤ C_ψ * S_cm + C_ext * S_cm + S_cm + 1 := by positivity
      linarith
    have h3 := mul_le_mul_of_nonneg_right h2 hεn_pos.le; linarith
  · have h2 : S_cm ≤ K_Z := by
      rw [hKZ]; have : 0 ≤ C_ψ * C_ext * S_cm + C_ψ * S_cm + C_ext * S_cm + 1 := by positivity
      linarith
    have h3 := mul_le_mul_of_nonneg_right h2 hεn_pos.le; linarith
  · have h2 : C_ext2 * C_sob1 * (C_sh * sqK) * S_up ≤ K_g := by
      rw [hKg]
      have hm1 := mul_le_mul (show C_ext2 ≤ C_ext2 + 1 by linarith)
        (show C_sob1 ≤ C_sob1 + C_sobN + 1 by linarith) hCsob1.le (by positivity)
      have hm2 := mul_le_mul hm1 (show C_sh * sqK ≤ C_sh * sqK + 1 by linarith) (by positivity) (by positivity)
      have hm3 := mul_le_mul_of_nonneg_right hm2 hSup.le; linarith
    have h3 := mul_le_mul_of_nonneg_right h2 hηn_pos.le; linarith
  · have h2 : C_sh * sqK * S_up ≤ K_g := by
      rw [hKg]
      have h1' : (1 : ℝ) ≤ (C_ext2 + 1) * (C_sob1 + C_sobN + 1) := by
        have := mul_le_mul (show (1 : ℝ) ≤ C_ext2 + 1 by linarith)
          (show (1 : ℝ) ≤ C_sob1 + C_sobN + 1 by linarith) zero_le_one (by positivity)
        linarith
      have hm1 := mul_le_mul h1' (show C_sh * sqK ≤ C_sh * sqK + 1 by linarith) (by positivity) (by positivity)
      have hm2 := mul_le_mul_of_nonneg_right hm1 hSup.le; linarith
    have h3 := mul_le_mul_of_nonneg_right h2 hηn_pos.le; linarith
  · have h2 : C_sobN * S_up ≤ K_g := by
      rw [hKg]
      have h1' : C_sobN ≤ (C_ext2 + 1) * (C_sob1 + C_sobN + 1) := by
        have := mul_le_mul (show (1 : ℝ) ≤ C_ext2 + 1 by linarith)
          (show C_sobN ≤ C_sob1 + C_sobN + 1 by linarith) hCsobN.le (by positivity)
        linarith
      have hm1 := mul_le_mul h1' (show (1 : ℝ) ≤ C_sh * sqK + 1 by linarith [mul_nonneg hCsh.le hsqK])
        zero_le_one (by positivity)
      have hm2 := mul_le_mul_of_nonneg_right hm1 hSup.le; linarith
    have h3 := mul_le_mul_of_nonneg_right h2 hηn_pos.le; linarith
  · have h3 : C_ext2 * C_w ≤ K_df := by rw [hKdf]; exact le_max_left _ _
    have h4 := mul_le_mul_of_nonneg_right h3 hΔ; linarith
  · have h3 : C_hm1 * sqM * C_w ≤ K_df := by rw [hKdf]; exact le_max_right _ _
    have h4 := mul_le_mul_of_nonneg_right h3 hΔ; linarith

/-- Step 3 (`HmLe2 N P (m - 1)`): for fixed `d_fixed`, fixed `N ≥ N₀`, and fixed smooth `v`
with `HmLe N P m v η_v` (`η_v ≤ η_n`) and `CmLe P (m + 1) v M_v`,
`graphVel ϱ (some d_fixed) P lam₁ (Z₁ + v) - graphVel ϱ (some d_fixed) P lam₂ (Z₂ + v)`
is Lipschitz in `Δ` (`CmLe P (m + 2) (Z₁ - Z₂) Δ` and `|lam₁ - lam₂| ≤ Δ`) for `Δ ≤ Δ_max`!
Crucially, `ε_n` and `η_n` are **independent of `N` and `v`**! -/
private lemma graphVel_near_smooth_HmLe2 (ϱ : GevreyBump) {P : Profile} (hP : P.IsStrip)
    (m : ℕ) (hm : 8 ≤ m) {d_fixed N₀ lam_lo lam_hi : ℝ}
    (hd_fix : 4 * (P.hi + 2) + 2 ≤ d_fixed)
    (hN₀ : 0 < N₀) (hlam_lo : 0 < lam_lo) (hlam_hi : lam_lo ≤ lam_hi) :
    ∃ ε_n η_n : ℝ, 0 < ε_n ∧ 0 < η_n ∧
      ∀ {N M_v : ℝ} {v : ℝ × ℝ → ℝ}, N₀ ≤ N → 0 < M_v →
        ContDiff ℝ ∞ v → PerX N v → HmLe N P m v η_n → CmLe P (m + 1) v M_v →
        ∃ C_n Δ_max : ℝ, 0 < C_n ∧ 0 < Δ_max ∧
          ∀ {lam₁ lam₂ Δ : ℝ} {Z₁ Z₂ : ℝ × ℝ → ℝ},
            lam_lo ≤ lam₁ → lam₁ ≤ lam_hi → lam_lo ≤ lam₂ → lam₂ ≤ lam_hi →
            0 ≤ Δ → Δ ≤ Δ_max → |lam₁ - lam₂| ≤ Δ →
            PerX N Z₁ → PerX N Z₂ →
            CmLe P (m + 2) Z₁ ε_n → CmLe P (m + 2) Z₂ ε_n →
            CmLe P (m + 2) (fun q => Z₁ q - Z₂ q) Δ →
            HmLe2 N P (m - 1) (fun q =>
              graphVel ϱ (some d_fixed) P lam₁ (fun p => Z₁ p + v p) q -
              graphVel ϱ (some d_fixed) P lam₂ (fun p => Z₂ p + v p) q) (C_n * Δ) := by
  have hd_pos : 0 < d_fixed := by linarith [hP.lo_pos, hP.lo_lt_hi]
  have hd_4 : 4 * (P.hi + 1) ≤ d_fixed := by linarith
  have hlam_hi_pos : 0 < lam_hi := lt_of_lt_of_le hlam_lo hlam_hi
  have hp_zero : ∀ y : ℝ, |y| ∉ Ioo P.lo P.hi → P.p y = 0 := fun y hy => by
    have h1 := hP.φ_zero |y| (abs_nonneg y) hy
    rcases le_total 0 y with h | h
    · rw [abs_of_nonneg h] at h1; simp [Profile.p, h1]
    · rw [abs_of_nonpos h, hP.φ_even] at h1; simp [Profile.p, h1]
  -- All `N`-independent constants:
  obtain ⟨C_ext, hCext_pos, hExt⟩ := StripExt.stripExtOp_contDiff_and_bound hP.lo_pos hP.lo_lt_hi (m + 2)
  obtain ⟨C_ext2, hCext2_pos, hExt2⟩ := StripExt.stripExtOp_contDiff_and_bound hP.lo_pos hP.lo_lt_hi 2
  obtain ⟨C_ψ, hCψ_pos, hShift⟩ := shiftedPerMod_contDiff_and_bd (m + 2)
  obtain ⟨C_ψ2, hCψ2_pos, hShift2⟩ := shiftedPerMod_contDiff_and_bd (m - 1)
  obtain ⟨C_sh, hCsh_pos, hShHm⟩ := shiftedPerMod_hmLe_of_perX hP m
  obtain ⟨C_mv, ε_mv, hCmv_pos, hεmv_pos, _, hMV⟩ :=
    MultiVel.velCut_diff_and_quad_diff_Hm ϱ hP.lo_pos hP.lo_lt_hi zero_lt_one (profile_p_smooth hP) hp_zero (m - 1) (by omega)
  obtain ⟨C_sub, ε_sub, hCsub_pos, hεsub_pos, _, hSub⟩ :=
    MultiVel.velCut_sub_and_quad_Hm ϱ hP.lo_pos hP.lo_lt_hi zero_lt_one (profile_p_smooth hP) hp_zero m (by omega)
  obtain ⟨C_v, ε_v, hCv_pos, hεv_pos, _, hVel⟩ :=
    SmoothVel.velCut_contDiff_and_bound ϱ hP.lo_pos hP.lo_lt_hi (profile_p_smooth hP) hp_zero m
  obtain ⟨C_sob1, hCsob1_pos, hSob1⟩ := hmGraph_cmLe hP m (by omega) zero_lt_one
  obtain ⟨C_sobN, hCsobN_pos, hSobN⟩ := hmGraph_cmLe hP m (by omega) (div_pos hN₀ hlam_hi_pos)
  obtain ⟨C_hm1, hChm1_pos, hHmCm1⟩ := hmLe_of_cmLe hP (m - 1)
  obtain ⟨C_hmm, hChmm_pos, hHmCmm⟩ := hmLe_of_cmLe hP m
  obtain ⟨C_d1, hCd1_pos, hDil1⟩ := dilateX_sub_Cm_local (m - 1)
  obtain ⟨S_cm, hScm_def⟩ : ∃ x : ℝ, x = (max 1 lam_hi) ^ (m + 2) := ⟨_, rfl⟩
  have hScm_pos : 0 < S_cm := by rw [hScm_def]; positivity
  obtain ⟨S_up, hSup_def⟩ : ∃ x : ℝ, x = max (max 1 lam_hi ^ m / √lam_lo) (1 / √lam_lo) := ⟨_, rfl⟩
  have hSup_pos : 0 < S_up := by rw [hSup_def]; exact lt_of_lt_of_le (by positivity) (le_max_right _ _)
  obtain ⟨S_dn, hSdn_def⟩ : ∃ x : ℝ, x = max (√lam_hi) (√lam_hi / lam_lo ^ (m - 1)) := ⟨_, rfl⟩
  have hSdn_pos : 0 < S_dn := by rw [hSdn_def]; exact lt_of_lt_of_le (by positivity) (le_max_left _ _)
  -- Period-cover multiplicity `K_max` (100% independent of `N`!):
  obtain ⟨K_max, hKmax_def⟩ : ∃ n : ℕ, n = ⌈2 * (lam_hi / lam_lo) + (2 * d_fixed + 13) * lam_hi / (2 * π * N₀)⌉₊ + 1 := ⟨_, rfl⟩
  have hKmax_ge1 : 1 ≤ K_max := by rw [hKmax_def]; exact Nat.le_add_left 1 _
  have hKmax_pos : (0 : ℝ) < (K_max : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hKmax_ge1)
  -- `N`-independent smallness thresholds `ε_n, η_n`:
  obtain ⟨ε₀, hε₀_def⟩ : ∃ x : ℝ, x = min (min ε_mv ε_sub) (min ε_v (min (P.lo / 2) (1 / 4))) := ⟨_, rfl⟩
  have hε₀_pos : 0 < ε₀ := by
    rw [hε₀_def]; exact lt_min (lt_min hεmv_pos hεsub_pos) (lt_min hεv_pos (lt_min (by linarith [hP.lo_pos]) (by norm_num)))
  obtain ⟨K_Z, hKZ_def⟩ : ∃ x : ℝ, x = (C_ψ + 1) * (C_ext + 1) * S_cm + 1 := ⟨_, rfl⟩
  have hKZ_pos : 0 < K_Z := by rw [hKZ_def]; positivity
  obtain ⟨K_g, hKg_def⟩ : ∃ x : ℝ, x = (C_ext2 + 1) * (C_sob1 + C_sobN + 1) * (C_sh * √(K_max : ℝ) + 1) * S_up + 1 := ⟨_, rfl⟩
  have hKg_pos : 0 < K_g := by rw [hKg_def]; positivity
  obtain ⟨ε_n, hεn_def⟩ : ∃ x : ℝ, x = ε₀ / (8 * K_Z) := ⟨_, rfl⟩
  have hεn_pos : 0 < ε_n := by rw [hεn_def]; exact div_pos hε₀_pos (by positivity)
  obtain ⟨η_n, hηn_def⟩ : ∃ x : ℝ, x = ε₀ / (8 * K_g) := ⟨_, rfl⟩
  have hηn_pos : 0 < η_n := by rw [hηn_def]; exact div_pos hε₀_pos (by positivity)
  refine ⟨ε_n, η_n, hεn_pos, hηn_pos, ?_⟩
  intro N M_v v hN hMv hv_cd hv_per hv_hm hv_cm
  have hN_pos : 0 < N := lt_of_lt_of_le hN₀ hN
  have hE_eq : P.E = Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi := profile_E_eq_union hP
  -- Fixed window geometry for this `N`:
  obtain ⟨s₀, hs₀_def⟩ : ∃ x : ℝ, x = d_fixed + 4 := ⟨_, rfl⟩
  obtain ⟨b_w, hbw_def⟩ : ∃ x : ℝ, x = 3 := ⟨_, rfl⟩
  obtain ⟨c_w, hcw_def⟩ : ∃ x : ℝ, x = 2 * (2 * π * (N / lam_lo) + 2) + 2 * d_fixed + 10 := ⟨_, rfl⟩
  have hcw_pos : 0 < c_w := by rw [hcw_def]; positivity
  obtain ⟨M_near, hMnear_def⟩ : ∃ x : ℝ, x = (⌈(c_w + 8) / (2 * π)⌉₊ : ℝ) + 4 := ⟨_, rfl⟩
  have hMnear_ge1 : 1 ≤ M_near := by rw [hMnear_def]; linarith [Nat.cast_nonneg (α := ℝ) ⌈(c_w + 8) / (2 * π)⌉₊]
  have hMnear_pos : 0 < M_near := lt_of_lt_of_le zero_lt_one hMnear_ge1
  have hcw_lt : c_w + 2 < 2 * π * M_near := by
    rw [hMnear_def]
    have h1 := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * π)).1 (Nat.le_ceil ((c_w + 8) / (2 * π)))
    have h2 : (0 : ℝ) < 2 * π := by positivity
    linarith [Real.pi_gt_three]
  -- Smooth cutoff `χ_u` equal to `1` on `Icc (1 / 2) (2 * (2 * π * (N / lam_lo) + 2))` and supported in `Icc (1/4) b_χ`:
  let b_χ : ℝ := 2 * (2 * π * (N / lam_lo) + 2) + 1
  have hbχ_lt : b_χ < 2 * π * M_near := by
    have h1 : b_χ ≤ c_w + 2 := by dsimp only [b_χ]; rw [hcw_def]; linarith [hd_pos]
    linarith
  let χ : ℝ → ℝ := fun x => unitPlateau (2 : ℝ) (4 * (2 * (2 * π * (N / lam_lo) + 2))) (4 * x)
  have hχ_cd : ContDiff ℝ ∞ χ := (unitPlateau_smooth _ _).comp (contDiff_const.mul contDiff_id)
  have hχ_supp : ∀ x : ℝ, x ∉ Icc (1 / 4) b_χ → χ x = 0 := fun x hx => by
    dsimp only [χ]; refine unitPlateau_supp fun hmem => hx ?_
    dsimp only [b_χ]; exact ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
  have hχ_one : ∀ x ∈ Icc (1 / 2 : ℝ) (2 * (2 * π * (N / lam_lo) + 2)), χ x = 1 := fun x hx => by
    dsimp only [χ]; exact unitPlateau_eq_one (by linarith [hx.1]) (by linarith [hx.2])
  obtain ⟨C_dil, hCdil_pos, hDilHm⟩ :=
    hmLe_cutoff_dilateX_sub hP m (by omega) hMnear_pos (by norm_num : (0 : ℝ) < 1 / 4)
      (by dsimp only [b_χ]; linarith [show (0 : ℝ) < 2 * π * (N / lam_lo) by positivity]) hbχ_lt hχ_cd hχ_supp
  -- Constants depending on `N` and `M_v` (allowed because `C_n, Δ_max` are chosen AFTER `N, v`!):
  obtain ⟨M_tot, hMtot_def⟩ : ∃ x : ℝ, x = S_cm * (ε_n + M_v) := ⟨_, rfl⟩
  have hMtot_pos : 0 < M_tot := by rw [hMtot_def]; positivity
  obtain ⟨C_ext1, hCext1_pos, hExt1⟩ := StripExt.stripExtOp_contDiff_and_bound hP.lo_pos hP.lo_lt_hi m
  obtain ⟨C_w, hCw_def⟩ : ∃ x : ℝ, x =
      C_ψ2 * ((2 : ℝ) ^ (m - 1) * C_ext * S_cm + C_d1 * (c_w + s₀ + 2) * lam_lo⁻¹ * C_ext1 * M_tot) := ⟨_, rfl⟩
  have hCw_pos : 0 < C_w := by rw [hCw_def, hs₀_def]; positivity
  obtain ⟨K_df, hKdf_def⟩ : ∃ x : ℝ, x = max (C_ext2 * C_w) (C_hm1 * √M_near * C_w) := ⟨_, rfl⟩
  have hKdf_pos : 0 < K_df := by rw [hKdf_def]; exact lt_of_lt_of_le (by positivity) (le_max_left _ _)
  obtain ⟨B_V2, hBV2_def⟩ : ∃ x : ℝ, x = C_sub * (C_sh * √(K_max : ℝ) * S_up * η_n) +
      C_hmm * √M_near * (C_v * (C_ψ * C_ext * S_cm * ε_n)) := ⟨_, rfl⟩
  have hBV2_pos : 0 < B_V2 := by rw [hBV2_def]; positivity
  obtain ⟨C_loc, hCloc_def⟩ : ∃ x : ℝ, x =
      (2 : ℝ) ^ m * (C_mv * (C_hm1 * √M_near * C_w) + (4 / 3 : ℝ) * C_dil * lam_lo⁻¹ * B_V2) := ⟨_, rfl⟩
  have hCloc_pos : 0 < C_loc := by rw [hCloc_def]; positivity
  obtain ⟨C_n, hCn_def⟩ : ∃ x : ℝ, x = S_dn * C_loc := ⟨_, rfl⟩
  obtain ⟨Δ_max, hΔmax_def⟩ : ∃ x : ℝ, x = min (lam_lo / 4) (ε₀ / (4 * K_df)) := ⟨_, rfl⟩
  refine ⟨C_n, Δ_max, by rw [hCn_def]; positivity, by rw [hΔmax_def]; exact lt_min (by positivity) (div_pos hε₀_pos (by positivity)), ?_⟩
  intro lam₁ lam₂ Δ Z₁ Z₂ hlam₁_lo hlam₁_hi hlam₂_lo hlam₂_hi hΔ hΔ_le hlam_diff
    hZ₁_per hZ₂_per hZ₁_cm hZ₂_cm hdiff_cm
  have hlam₁ : 0 < lam₁ := lt_of_lt_of_le hlam_lo hlam₁_lo
  have hlam₂ : 0 < lam₂ := lt_of_lt_of_le hlam_lo hlam₂_lo
  have hN'_pos : 0 < N / lam₂ := div_pos hN_pos hlam₂
  have hN'_ge : N₀ / lam_hi ≤ N / lam₂ := div_le_div₀ hN_pos.le hN hlam₂ hlam₂_hi
  have hN'_le : N / lam₂ ≤ N / lam_lo := div_le_div_of_nonneg_left hN_pos.le hlam_lo hlam₂_lo
  set r : ℝ := lam₁ / lam₂
  have hr_sub : |r - 1| ≤ lam_lo⁻¹ * Δ := by
    have heq : r - 1 = (lam₁ - lam₂) / lam₂ := by dsimp only [r]; field_simp [hlam₂.ne']
    rw [heq, abs_div, abs_of_pos hlam₂, div_eq_inv_mul]
    exact mul_le_mul (inv_anti₀ hlam_lo hlam₂_lo) hlam_diff (abs_nonneg _) (inv_nonneg.2 hlam_lo.le)
  have hΔ_lo : Δ ≤ lam_lo / 4 := hΔ_le.trans (by rw [hΔmax_def]; exact min_le_left _ _)
  have hr_sub_4 : |r - 1| ≤ 1 / 4 :=
    hr_sub.trans ((mul_le_mul_of_nonneg_left hΔ_lo (inv_nonneg.2 hlam_lo.le)).trans_eq (by field_simp [hlam_lo.ne']))
  have hr_lo : 3 / 4 ≤ r := by linarith [(abs_le.1 hr_sub_4).1]
  have hr_hi : r ≤ 5 / 4 := by linarith [(abs_le.1 hr_sub_4).2]
  have hr_pos : 0 < r := by linarith
  -- Rescaled functions by `lam₂`:
  let Z1t : ℝ × ℝ → ℝ := fun p => Z₁ (lam₂ * p.1, p.2)
  let Z2t : ℝ × ℝ → ℝ := fun p => Z₂ (lam₂ * p.1, p.2)
  let vt : ℝ × ℝ → ℝ := fun p => v (lam₂ * p.1, p.2)
  let Y₁ : ℝ × ℝ → ℝ := fun p => Z1t p + vt p
  let Y₂ : ℝ × ℝ → ℝ := fun p => Z2t p + vt p
  have hper_sc : ∀ f : ℝ × ℝ → ℝ, PerX N f → PerX (N / lam₂) (fun p => f (lam₂ * p.1, p.2)) := fun f hf p => by
    dsimp only; rw [show lam₂ * (p.1 + 2 * π * (N / lam₂)) = lam₂ * p.1 + 2 * π * N by field_simp [hlam₂.ne']]
    exact hf (lam₂ * p.1, p.2)
  have hZ1t_per : PerX (N / lam₂) Z1t := hper_sc Z₁ hZ₁_per
  have hZ2t_per : PerX (N / lam₂) Z2t := hper_sc Z₂ hZ₂_per
  have hvt_per : PerX (N / lam₂) vt := hper_sc v hv_per
  have hvt_cd : ContDiff ℝ ∞ vt := hv_cd.comp ((contDiff_const.mul contDiff_fst).prodMk contDiff_snd)
  have hScm_lam₂ : ∀ r0 : ℕ, r0 ≤ m + 2 → (max 1 |lam₂|) ^ r0 ≤ S_cm := fun r0 hr0 => by
    rw [hScm_def, abs_of_pos hlam₂]
    exact (pow_le_pow_left₀ (by positivity) (max_le_max_left 1 hlam₂_hi) r0).trans
      (pow_le_pow_right₀ (le_max_left 1 lam_hi) hr0)
  have hZ1t_cm : CmLe P (m + 2) Z1t (S_cm * ε_n) :=
    cmLe_mono_C (mul_le_mul_of_nonneg_right (hScm_lam₂ (m + 2) le_rfl) hεn_pos.le) (cmLe_scaleX hP (c := lam₂) hZ₁_cm)
  have hZ2t_cm : CmLe P (m + 2) Z2t (S_cm * ε_n) :=
    cmLe_mono_C (mul_le_mul_of_nonneg_right (hScm_lam₂ (m + 2) le_rfl) hεn_pos.le) (cmLe_scaleX hP (c := lam₂) hZ₂_cm)
  have hZdiff_cm : CmLe P (m + 2) (fun p => Z1t p - Z2t p) (S_cm * Δ) :=
    cmLe_mono_C (mul_le_mul_of_nonneg_right (hScm_lam₂ (m + 2) le_rfl) hΔ) (cmLe_scaleX hP (c := lam₂) hdiff_cm)
  have hvt_cm_mv : CmLe P (m + 1) vt (S_cm * M_v) :=
    cmLe_mono_C (mul_le_mul_of_nonneg_right (hScm_lam₂ (m + 1) (by omega)) hMv.le) (cmLe_scaleX hP (c := lam₂) hv_cm)
  have hsc_up : max (lam₂ ^ m / √lam₂) (1 / √lam₂) ≤ S_up := by
    rw [hSup_def]
    refine max_le_max ?_ (div_le_div_of_nonneg_left zero_le_one (Real.sqrt_pos.2 hlam_lo) (Real.sqrt_le_sqrt hlam₂_lo))
    have h1 : lam₂ ^ m ≤ max 1 lam_hi ^ m := pow_le_pow_left₀ hlam₂.le (hlam₂_hi.trans (le_max_right 1 lam_hi)) m
    exact div_le_div₀ (by positivity) h1 (Real.sqrt_pos.2 hlam_lo) (Real.sqrt_le_sqrt hlam₂_lo)
  have hvt_hm : HmLe (N / lam₂) P m vt (S_up * η_n) :=
    hmLe_mono_C' hP (by positivity) (mul_le_mul_of_nonneg_right hsc_up hηn_pos.le)
      (hmLe_rescale_up_1 hP hN_pos hlam₂ hv_per hv_hm)
  have hvt_cm2 : CmLe P 2 vt (C_sobN * (S_up * η_n)) :=
    cmLe_mono_order (by omega) (hSobN hN'_ge (by positivity) ⟨hvt_per, (hvt_cd.of_le (by simp : ((1 : ℕ) : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))).contDiffOn, hvt_hm⟩)
  -- Check `c_w - b_w + 2 ≤ K_max * (2 * π * (N / lam₂))`:
  have hKmax_cov : c_w - b_w + 2 ≤ (K_max : ℝ) * (2 * π * (N / lam₂)) := by
    have hP2_pos : 0 < 2 * π * (N / lam₂) := by positivity
    rw [← div_le_iff₀ hP2_pos]
    have hceil := Nat.le_ceil (2 * (lam_hi / lam_lo) + (2 * d_fixed + 13) * lam_hi / (2 * π * N₀))
    have h1 : (c_w - b_w + 2) / (2 * π * (N / lam₂)) =
        2 * (lam₂ / lam_lo) + (2 * d_fixed + 13) * lam₂ / (2 * π * N) := by
      rw [hcw_def, hbw_def]; field_simp [hN_pos.ne', hlam_lo.ne', hlam₂.ne', Real.pi_ne_zero]; ring
    have h2 : 2 * (lam₂ / lam_lo) ≤ 2 * (lam_hi / lam_lo) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hlam₂_hi hlam_lo.le) (by norm_num)
    have h3 : (2 * d_fixed + 13) * lam₂ / (2 * π * N) ≤ (2 * d_fixed + 13) * lam_hi / (2 * π * N₀) :=
      div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hlam₂_hi (by positivity))
        (by positivity) (mul_le_mul_of_nonneg_left hN (by positivity))
    have hKcast : (K_max : ℝ) = (⌈2 * (lam_hi / lam_lo) + (2 * d_fixed + 13) * lam_hi / (2 * π * N₀)⌉₊ : ℝ) + 1 := by
      rw [hKmax_def]; push_cast; rfl
    rw [h1, hKcast]; linarith
  -- Global strip extensions for `Z1t, Z2t, Y2`:
  obtain ⟨Z1e, hZ1e_def⟩ : ∃ f : ℝ × ℝ → ℝ, f = StripExt.stripExtOp P.lo P.hi hP.lo_pos hP.lo_lt_hi (m + 2) Z1t := ⟨_, rfl⟩
  obtain ⟨Z2e, hZ2e_def⟩ : ∃ f : ℝ × ℝ → ℝ, f = StripExt.stripExtOp P.lo P.hi hP.lo_pos hP.lo_lt_hi (m + 2) Z2t := ⟨_, rfl⟩
  obtain ⟨Y2e, hY2e_def⟩ : ∃ f : ℝ × ℝ → ℝ, f = StripExt.stripExtOp P.lo P.hi hP.lo_pos hP.lo_lt_hi m Y₂ := ⟨_, rfl⟩
  have hZ1e_eq : ∀ q : ℝ × ℝ, q.2 ∈ P.E → Z1e q = Z1t q := fun q hq => by
    rw [hZ1e_def]; exact StripExt.stripExtOp_eq_of_mem hP.lo_pos hP.lo_lt_hi (m + 2) Z1t (by rwa [← hE_eq])
  have hZ2e_eq : ∀ q : ℝ × ℝ, q.2 ∈ P.E → Z2e q = Z2t q := fun q hq => by
    rw [hZ2e_def]; exact StripExt.stripExtOp_eq_of_mem hP.lo_pos hP.lo_lt_hi (m + 2) Z2t (by rwa [← hE_eq])
  have hY2e_eq : ∀ q : ℝ × ℝ, q.2 ∈ P.E → Y2e q = Y₂ q := fun q hq => by
    rw [hY2e_def]; exact StripExt.stripExtOp_eq_of_mem hP.lo_pos hP.lo_lt_hi m Y₂ (by rwa [← hE_eq])
  have hZ2e_props : ContDiff ℝ (m + 2 : ℕ) Z2e ∧ ∀ j ≤ m + 2, ∀ q, ‖iteratedFDeriv ℝ j Z2e q‖ ≤ C_ext * (S_cm * ε_n) := by
    rw [hZ2e_def]; exact hExt Z2t _ (by positivity) (by rw [← hE_eq]; exact hZ2t_cm.1) (by rw [← hE_eq]; exact hZ2t_cm.2)
  have hZediff_props : ContDiff ℝ (m + 2 : ℕ) (fun q => Z1e q - Z2e q) ∧
      ∀ j ≤ m + 2, ∀ q, ‖iteratedFDeriv ℝ j (fun q => Z1e q - Z2e q) q‖ ≤ C_ext * (S_cm * Δ) := by
    have hlin : (fun q => Z1e q - Z2e q) = StripExt.stripExtOp P.lo P.hi hP.lo_pos hP.lo_lt_hi (m + 2) (fun q => Z1t q - Z2t q) := by
      ext q
      have hsub : (fun p => Z1t p - Z2t p) = fun p => Z1t p + (-1 : ℝ) * Z2t p := funext fun _ => by ring
      rw [hsub, StripExt.stripExtOp_add, StripExt.stripExtOp_smul, ← hZ1e_def, ← hZ2e_def]; ring
    rw [hlin]; exact hExt _ (S_cm * Δ) (by positivity) (by rw [← hE_eq]; exact hZdiff_cm.1) (by rw [← hE_eq]; exact hZdiff_cm.2)
  have hY2_cm_m : CmLe P m Y₂ M_tot := by
    have h1 := cmLe_add hP (cmLe_mono_order (by omega : m ≤ m + 2) hZ2t_cm) (cmLe_mono_order (by omega : m ≤ m + 1) hvt_cm_mv)
    exact cmLe_mono_C (by rw [hMtot_def]; ring_nf; rfl) h1
  have hY2e_props : ContDiff ℝ (m : ℕ) Y2e ∧ ∀ j ≤ m, ∀ q, ‖iteratedFDeriv ℝ j Y2e q‖ ≤ C_ext1 * M_tot := by
    rw [hY2e_def]; exact hExt1 Y₂ _ hMtot_pos.le (by rw [← hE_eq]; exact hY2_cm_m.1) (by rw [← hE_eq]; exact hY2_cm_m.2)
  -- Construct `Z_base, g_pert, d_pert` on period `M_near`:
  have hbw2 : 2 ≤ b_w := by rw [hbw_def]; norm_num
  have hbwc : b_w < c_w := by rw [hbw_def, hcw_def]; linarith [show (0 : ℝ) < 2 * π * (N / lam_lo) by positivity]
  let Z_base : ℝ × ℝ → ℝ := shiftedPerMod M_near b_w c_w s₀ Z2e
  let g_pert : ℝ × ℝ → ℝ := shiftedPerMod M_near b_w c_w s₀ vt
  let d_pert : ℝ × ℝ → ℝ := shiftedPerMod M_near b_w c_w s₀ (fun p => (Z1e (r * p.1, p.2) - Z2e (r * p.1, p.2)) + (Y2e (r * p.1, p.2) - Y2e p))
  have hZb_props := hShift (s₀ := s₀) (B := C_ext * (S_cm * ε_n)) hMnear_pos hbw2 hbwc hcw_lt (by positivity)
    hZ2e_props.1 (fun j hj q _ => hZ2e_props.2 j hj q)
  have hgp_hm : HmLe M_near P m g_pert (C_sh * √(K_max : ℝ) * (S_up * η_n)) :=
    hShHm hN'_pos hMnear_pos hbw2 hbwc hcw_lt (by positivity) hKmax_ge1 hKmax_cov hvt_cd hvt_per hvt_hm
  have hgp_cd : ContDiff ℝ ∞ g_pert := by
    let gg : ℝ × ℝ → ℝ := fun p => unitPlateau b_w c_w p.1 * vt (p.1 - s₀, p.2)
    have hgg_cd : ContDiff ℝ ∞ gg :=
      ((unitPlateau_smooth b_w c_w).comp contDiff_fst).mul (hvt_cd.comp ((contDiff_fst.sub contDiff_const).prodMk contDiff_snd))
    have hgg_supp : ∀ p : ℝ × ℝ, p.1 ∉ Icc (b_w - 1) (c_w + 1) → gg p = 0 := fun p hp => by
      dsimp only [gg]; rw [unitPlateau_supp hp, zero_mul]
    exact (perMod_contDiff (by positivity) (by linarith) (by linarith) (by linarith) hgg_cd hgg_supp).comp
      ((contDiff_fst.add contDiff_const).prodMk contDiff_snd)
  have hgp_per : PerX M_near g_pert := fun q => shiftedPerMod_periodic hMnear_pos b_w c_w s₀ vt q.1 q.2
  have hgp_cm2 : CmLe P 2 g_pert (C_sob1 * (C_sh * √(K_max : ℝ) * (S_up * η_n))) :=
    cmLe_mono_order (by omega) (hSob1 hMnear_ge1 (by positivity)
      ⟨hgp_per, (hgp_cd.of_le (by simp : ((1 : ℕ) : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))).contDiffOn, hgp_hm⟩)
  -- `C^{m-1}` (hence `C^2` and `H^{m-1}(M_near)`) bound for `d_pert`:
  have hdp_props : ContDiff ℝ (m - 1 : ℕ) d_pert ∧ PerX M_near d_pert ∧
      (∀ j ≤ m - 1, ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ j d_pert q‖ ≤ C_w * Δ) := by
    have h := near_dpert_cm_bd hm hMnear_pos hbw2 hbwc hcw_lt (show 0 < s₀ by rw [hs₀_def]; positivity) hlam_lo hΔ
      hr_lo hr_hi hr_sub hCψ2_pos hCd1_pos (by positivity : 0 ≤ C_ext * S_cm) (by positivity : 0 ≤ C_ext1 * M_tot)
      (fun h1 h2 h3 h4 h5 h6 h7 => hShift2 h1 h2 h3 h4 h5 h6 h7)
      (fun h1 h2 h3 h4 h5 h6 j hj q hq => hDil1 h1 h2 h3 h4 h5 h6 j hj q hq)
      hZediff_props.1 (fun j hj q => (hZediff_props.2 j hj q).trans_eq (by ring))
      hY2e_props.1 hY2e_props.2
    exact ⟨h.1, h.2.1, fun j hj q => (h.2.2 j hj q).trans_eq (by rw [hCw_def]; ring)⟩
  have hdp_cm : CmLe P (m - 1) d_pert (C_w * Δ) :=
    cmLe_of_contDiff hP hdp_props.1 (fun j hj q _ => hdp_props.2.2 j hj q)
  have hdp_hm : HmLe M_near P (m - 1) d_pert (C_hm1 * √M_near * (C_w * Δ)) :=
    hHmCm1 hMnear_pos (by positivity) hdp_props.2.1 hdp_cm
  -- Strip extensions (order 2) for `g_pert` and `f_pert := g_pert + d_pert`:
  obtain ⟨ge, hge_def⟩ : ∃ f : ℝ × ℝ → ℝ, f = StripExt.stripExtOp P.lo P.hi hP.lo_pos hP.lo_lt_hi 2 g_pert := ⟨_, rfl⟩
  obtain ⟨de, hde_def⟩ : ∃ f : ℝ × ℝ → ℝ, f = StripExt.stripExtOp P.lo P.hi hP.lo_pos hP.lo_lt_hi 2 d_pert := ⟨_, rfl⟩
  have hge_props : ContDiff ℝ (2 : ℕ) ge ∧ ∀ l ≤ 2, ∀ q, ‖iteratedFDeriv ℝ l ge q‖ ≤ C_ext2 * (C_sob1 * (C_sh * √(K_max : ℝ) * (S_up * η_n))) := by
    rw [hge_def]; exact hExt2 g_pert _ (by positivity) (by rw [← hE_eq]; exact hgp_cm2.1) (by rw [← hE_eq]; exact hgp_cm2.2)
  have hde_props : ContDiff ℝ (2 : ℕ) de ∧ ∀ l ≤ 2, ∀ q, ‖iteratedFDeriv ℝ l de q‖ ≤ C_ext2 * (C_w * Δ) := by
    rw [hde_def]; exact hExt2 d_pert _ (by positivity)
      (by rw [← hE_eq]; exact (cmLe_mono_order (by omega) hdp_cm).1) (by rw [← hE_eq]; exact (cmLe_mono_order (by omega) hdp_cm).2)
  have hge_per : ∀ x y, ge (x + 2 * π * M_near, y) = ge (x, y) := fun x y => by
    rw [hge_def]; exact StripExt.stripExtOp_perX hP.lo_pos hP.lo_lt_hi 2 (2 * π * M_near) hgp_per (x, y)
  have hde_per : ∀ x y, de (x + 2 * π * M_near, y) = de (x, y) := fun x y => by
    rw [hde_def]; exact StripExt.stripExtOp_perX hP.lo_pos hP.lo_lt_hi 2 (2 * π * M_near) hdp_props.2.1 (x, y)
  have hge_eq : ∀ q ∈ (univ : Set ℝ) ×ˢ P.E, ge q = g_pert q := fun q hq => by
    rw [hge_def]; exact StripExt.stripExtOp_eq_of_mem hP.lo_pos hP.lo_lt_hi 2 g_pert (by rw [← hE_eq]; exact hq.2)
  have hde_eq : ∀ q ∈ (univ : Set ℝ) ×ˢ P.E, de q = d_pert q := fun q hq => by
    rw [hde_def]; exact StripExt.stripExtOp_eq_of_mem hP.lo_pos hP.lo_lt_hi 2 d_pert (by rw [← hE_eq]; exact hq.2)
  let fe : ℝ × ℝ → ℝ := fun q => ge q + de q
  let W₁ : ℝ × ℝ → ℝ := fun q => Z_base q + fe q
  let W₂ : ℝ × ℝ → ℝ := fun q => Z_base q + ge q
  -- Verify ALL smallness bounds (`≤ ε₀ / 2`):
  obtain ⟨hZb_le, hScmε_le, hge_le, hgp_hm_le, hvt_cm2_le, hde_le, hdp_hm_le⟩ :=
    near_smallness_bounds hε₀_pos hCψ_pos hCext_pos hScm_pos hCext2_pos hCsob1_pos hCsobN_pos
      hCsh_pos (Real.sqrt_nonneg _) hSup_pos hΔ hKZ_def hKg_def hKdf_def hKdf_pos hεn_def hηn_def
      (hΔ_le.trans (by rw [hΔmax_def]; exact min_le_right _ _))
  have hε₀_mv : ε₀ ≤ ε_mv := by rw [hε₀_def]; exact (min_le_left _ _).trans (min_le_left _ _)
  have hε₀_sub : ε₀ ≤ ε_sub := by rw [hε₀_def]; exact (min_le_left _ _).trans (min_le_right _ _)
  have hε₀_v : ε₀ ≤ ε_v := by rw [hε₀_def]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hε₀_lo : ε₀ ≤ P.lo / 2 := by rw [hε₀_def]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hε₀_4 : ε₀ ≤ 1 / 4 := by rw [hε₀_def]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  -- Apply `MultiVel.velCut_diff_and_quad_diff_Hm` at `k = m - 1` (`Z = Z_base`, `f = fe`, `g = ge`):
  have hge_hm_m : HmCylJ (2 * π * M_near) P.lo P.hi m m ge (C_sh * √(K_max : ℝ) * (S_up * η_n)) :=
    (hmLe_iff_hmCylJ M_near hP _ _ _).1 (hmLe_congr_E' hMnear_pos hP (fun q hq => (hge_eq q ⟨trivial, hq⟩).symm) hgp_hm)
  have hge_hm1 : HmCylJ (2 * π * M_near) P.lo P.hi (m - 1) (m - 1) ge (ε₀ / 2) :=
    (hmLe_iff_hmCylJ M_near hP _ _ _).1
      (hmLe_mono_C' hP (by positivity) (by linarith only [hgp_hm_le, hε₀_pos])
        (hmLe_mono_order (by omega : m - 1 ≤ m) ((hmLe_iff_hmCylJ M_near hP _ _ _).2 hge_hm_m)))
  have hde_hm1 : HmCylJ (2 * π * M_near) P.lo P.hi (m - 1) (m - 1) de (C_hm1 * √M_near * (C_w * Δ)) :=
    (hmLe_iff_hmCylJ M_near hP _ _ _).1 (hmLe_congr_E' hMnear_pos hP (fun q hq => (hde_eq q ⟨trivial, hq⟩).symm) hdp_hm)
  have hfe_hm1 : HmCylJ (2 * π * M_near) P.lo P.hi (m - 1) (m - 1) fe (ε₀ / 2) := by
    have hadd := hmLe_add' hMnear_pos hP (by positivity) (by positivity)
      (hmLe_mono_order (by omega : m - 1 ≤ m) ((hmLe_iff_hmCylJ M_near hP _ _ _).2 hge_hm_m))
      ((hmLe_iff_hmCylJ M_near hP _ _ _).2 hde_hm1)
    exact (hmLe_iff_hmCylJ M_near hP _ _ _).1 (hmLe_mono_C' hP (by positivity) (by linarith only [hgp_hm_le, hdp_hm_le, hε₀_pos]) hadd)
  have hfe_bd2 : ∀ l ≤ 2, ∀ q, ‖iteratedFDeriv ℝ l fe q‖ ≤ ε₀ / 2 := fun l hl q => by
    change ‖iteratedFDeriv ℝ l (ge + de) q‖ ≤ ε₀ / 2
    rw [iteratedFDeriv_add_apply (hge_props.1.of_le (Nat.cast_le.2 hl)).contDiffAt
      (hde_props.1.of_le (Nat.cast_le.2 hl)).contDiffAt]
    exact (norm_add_le _ _).trans ((add_le_add (hge_props.2 l hl q) (hde_props.2 l hl q)).trans (by linarith only [hge_le, hde_le, hε₀_pos]))
  have hMV_res := hMV M_near d_fixed hMnear_ge1 hd_4 Z_base fe ge
    (C_ψ * (C_ext * (S_cm * ε_n))) (ε₀ / 2) (ε₀ / 2) (C_hm1 * √M_near * (C_w * Δ))
    (by positivity) (by linarith only [hZb_le, hε₀_mv, hε₀_pos])
    (by positivity) (by linarith only [hε₀_mv, hε₀_pos])
    (by positivity) (by linarith only [hε₀_mv, hε₀_pos]) (by positivity)
    (hZb_props.1.of_le (Nat.cast_le.2 (by omega))) (fun x y => hZb_props.2.1 (x, y))
    (fun l hl => hZb_props.2.2 l (by omega))
    (hge_props.1.add hde_props.1) (fun x y => by dsimp only [fe]; rw [hge_per x y, hde_per x y]) hfe_bd2 hfe_hm1
    hge_props.1 hge_per (fun l hl q => (hge_props.2 l hl q).trans (by linarith only [hge_le, hε₀_pos])) hge_hm1
    (by simpa only [fe, add_sub_cancel_left] using hde_hm1)
  -- Apply `MultiVel.velCut_sub_and_quad_Hm` at `k = m` + `SmoothVel.velCut_contDiff_and_bound` to get `HmLe M_near P m (velCut W₂) B_V2`:
  have hSub_res := hSub M_near d_fixed hMnear_ge1 hd_4 Z_base ge
    (C_ψ * (C_ext * (S_cm * ε_n))) (C_ext2 * (C_sob1 * (C_sh * √(K_max : ℝ) * (S_up * η_n))))
    (C_sh * √(K_max : ℝ) * (S_up * η_n))
    (by positivity) (by linarith only [hZb_le, hε₀_sub, hε₀_pos])
    (by positivity) (by linarith only [hge_le, hε₀_sub, hε₀_pos])
    (by positivity) (by linarith only [hgp_hm_le, hε₀_sub, hε₀_pos])
    hZb_props.1 (fun x y => hZb_props.2.1 (x, y)) hZb_props.2.2
    hge_props.1 hge_per hge_props.2 hge_hm_m
  have hVZb_sm := hVel d_fixed hd_4 Z_base (C_ψ * (C_ext * (S_cm * ε_n)))
    (by positivity) (by linarith only [hZb_le, hε₀_v, hε₀_pos])
    hZb_props.1 hZb_props.2.2
  have hVZb_per := velCut_perX_of_perX ϱ (P := P) (d := d_fixed) hZb_props.2.1
  have hVZb_hm1 : HmLe M_near P m (vel1Cut ϱ d_fixed P.hi P.p Z_base)
      (C_hmm * √M_near * (C_v * (C_ψ * (C_ext * (S_cm * ε_n))))) :=
    hHmCmm hMnear_pos (by positivity) (fun q => hVZb_per.1 q.1 q.2)
      (cmLe_of_contDiff hP (hVZb_sm.1.1.of_le (Nat.cast_le.2 (by omega))) (fun l hl q _ => hVZb_sm.1.2 l (by omega) q))
  have hVZb_hm2 : HmLe M_near P m (vel2Cut ϱ d_fixed P.hi P.p Z_base)
      (C_hmm * √M_near * (C_v * (C_ψ * (C_ext * (S_cm * ε_n))))) :=
    hHmCmm hMnear_pos (by positivity) (fun q => hVZb_per.2 q.1 q.2)
      (cmLe_of_contDiff hP (hVZb_sm.2.1.of_le (Nat.cast_le.2 (by omega))) (fun l hl q _ => hVZb_sm.2.2 l (by omega) q))
  have hV2_hm1 : HmLe M_near P m (vel1Cut ϱ d_fixed P.hi P.p W₂) B_V2 := by
    have hadd := hmLe_add' hMnear_pos hP (by positivity) (by positivity)
      ((hmLe_iff_hmCylJ M_near hP _ _ _).2 hSub_res.1) hVZb_hm1
    refine hmLe_mono_C' hP (by positivity) (by rw [hBV2_def]; ring_nf; rfl)
      (hmLe_congr_E' hMnear_pos hP (fun q _ => by dsimp only [W₂]; ring) hadd)
  have hV2_hm2 : HmLe M_near P m (vel2Cut ϱ d_fixed P.hi P.p W₂) B_V2 := by
    have hadd := hmLe_add' hMnear_pos hP (by positivity) (by positivity)
      ((hmLe_iff_hmCylJ M_near hP _ _ _).2 hSub_res.2.1) hVZb_hm2
    refine hmLe_mono_C' hP (by positivity) (by rw [hBV2_def]; ring_nf; rfl)
      (hmLe_congr_E' hMnear_pos hP (fun q _ => by dsimp only [W₂]; ring) hadd)
  have hW2_per : PerX M_near W₂ := fun q => by dsimp only [W₂, Z_base]; rw [hZb_props.2.1 q, hge_per q.1 q.2]
  have hW1_per : PerX M_near W₁ := fun q => by dsimp only [W₁, fe, Z_base]; rw [hZb_props.2.1 q, hge_per q.1 q.2, hde_per q.1 q.2]
  have hY1_cm2 : CmLe P 2 Y₁ ε₀ :=
    cmLe_mono_C (by linarith only [hScmε_le, hvt_cm2_le, hε₀_pos]) (cmLe_add hP (cmLe_mono_order (by omega) hZ1t_cm) hvt_cm2)
  have hY2_cm2 : CmLe P 2 Y₂ ε₀ :=
    cmLe_mono_C (by linarith only [hScmε_le, hvt_cm2_le, hε₀_pos]) (cmLe_add hP (cmLe_mono_order (by omega) hZ2t_cm) hvt_cm2)
  have hW1_bd2 : ∀ l ≤ 2, ∀ q, ‖iteratedFDeriv ℝ l W₁ q‖ ≤ ε₀ := fun l hl q => by
    change ‖iteratedFDeriv ℝ l (Z_base + fe) q‖ ≤ ε₀
    rw [iteratedFDeriv_add_apply (hZb_props.1.of_le (Nat.cast_le.2 (by omega))).contDiffAt
      ((hge_props.1.add hde_props.1).of_le (Nat.cast_le.2 hl)).contDiffAt]
    exact (norm_add_le _ _).trans ((add_le_add (hZb_props.2.2 l (by omega) q) (hfe_bd2 l hl q)).trans (by linarith only [hZb_le, hε₀_pos]))
  have hW2_bd2 : ∀ l ≤ 2, ∀ q, ‖iteratedFDeriv ℝ l W₂ q‖ ≤ ε₀ := fun l hl q => by
    change ‖iteratedFDeriv ℝ l (Z_base + ge) q‖ ≤ ε₀
    rw [iteratedFDeriv_add_apply (hZb_props.1.of_le (Nat.cast_le.2 (by omega))).contDiffAt
      (hge_props.1.of_le (Nat.cast_le.2 hl)).contDiffAt]
    exact (norm_add_le _ _).trans ((add_le_add (hZb_props.2.2 l (by omega) q) (hge_props.2 l hl q)).trans (by linarith only [hZb_le, hge_le, hε₀_pos]))
  have hMnear_big : 2 * (2 * π * (N / lam₂) + 3) < 2 * π * M_near := by
    have hm' := mul_le_mul_of_nonneg_left hN'_le (by positivity : (0 : ℝ) ≤ 2 * π)
    have h1 : 2 * (2 * π * (N / lam₂) + 3) ≤ c_w + 2 := by rw [hcw_def]; linarith only [hm', hd_pos]
    linarith only [h1, hcw_lt]
  have hsc_dn : max (√lam₂) (√lam₂ / lam₂ ^ (m - 1)) ≤ S_dn := by
    rw [hSdn_def]
    exact max_le_max (Real.sqrt_le_sqrt hlam₂_hi)
      (div_le_div₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt hlam₂_hi) (by positivity)
        (pow_le_pow_left₀ hlam_lo.le hlam₂_lo (m - 1)))
  have hres := graphVel_near_transfer_HmLe2 ϱ hP hm hd_4 hN_pos hlam_lo hlam₂_lo hlam₂_hi hlam₁ hMnear_pos hΔ
    hε₀_pos hε₀_lo hε₀_4 hBV2_pos hCdil_pos (by positivity : 0 ≤ C_mv * (C_hm1 * √M_near * C_w))
    hsc_dn hr_lo hr_hi hr_sub hMnear_big hχ_one (fun hB hr1 hr2 hV hVhm => hDilHm hB hr1 hr2 hV hVhm)
    hZ₁_per hZ₂_per hv_per hY1_cm2 hY2_cm2 hW1_per hW2_per
    ((hZb_props.1.of_le (Nat.cast_le.2 (by omega))).add (hge_props.1.add hde_props.1))
    ((hZb_props.1.of_le (Nat.cast_le.2 (by omega))).add hge_props.1)
    hW1_bd2 hW2_bd2
    (hmLe_mono_C' hP (by positivity) (by ring_nf; rfl) ((hmLe_iff_hmCylJ M_near hP _ _ _).2 hMV_res.1))
    (hmLe_mono_C' hP (by positivity) (by ring_nf; rfl) ((hmLe_iff_hmCylJ M_near hP _ _ _).2 hMV_res.2.1))
    hV2_hm1 hV2_hm2
    (fun q hq1 hq2 x' hx' y' hy' => by
      change |x' - q.1 / r| ≤ d_fixed at hx'
      have hq_lo_mem : q.1 ≤ 2 * π * (N / lam_lo) + 2 := by
        have hm' := mul_le_mul_of_nonneg_left hN'_le (by positivity : (0 : ℝ) ≤ 2 * π)
        linarith only [hq1.2, hm']
      have hqr_lo : 0 ≤ q.1 / r := div_nonneg (by linarith only [hq1.1]) hr_pos.le
      have hqr_hi : q.1 / r ≤ 2 * (2 * π * (N / lam_lo) + 2) := by
        rw [div_le_iff₀ hr_pos]
        have h2 : 0 ≤ 2 * π * (N / lam_lo) + 2 := by positivity
        nlinarith only [hr_lo, hq_lo_mem, h2]
      have hx'_in : x' + s₀ ∈ Icc b_w c_w := by
        have h1 := (abs_le.1 hx').1; have h2 := (abs_le.1 hx').2
        refine ⟨by rw [hs₀_def, hbw_def]; linarith only [h1, hqr_lo],
          by rw [hs₀_def, hcw_def]; linarith only [h2, hqr_hi]⟩
      dsimp only [W₁, fe]
      rw [hge_eq (x', y') ⟨trivial, hy'⟩, hde_eq (x', y') ⟨trivial, hy'⟩]
      dsimp only [Z_base, g_pert, d_pert]
      rw [shiftedPerMod_eq_of_mem hMnear_pos (by rw [hbw_def]; norm_num) hcw_lt _ hx'_in,
          shiftedPerMod_eq_of_mem hMnear_pos (by rw [hbw_def]; norm_num) hcw_lt _ hx'_in,
          shiftedPerMod_eq_of_mem hMnear_pos (by rw [hbw_def]; norm_num) hcw_lt _ hx'_in,
          hZ2e_eq (x', y') hy', hZ1e_eq (r * x', y') hy', hZ2e_eq (r * x', y') hy',
          hY2e_eq (r * x', y') hy', hY2e_eq (x', y') hy']
      dsimp only [Y₁, Y₂, Z1t, Z2t, vt]; ring)
    (fun q hq1 hq2 x' hx' y' hy' => by
      have hq_lo_mem : q.1 ≤ 2 * π * (N / lam_lo) + 2 := by
        have hm' := mul_le_mul_of_nonneg_left hN'_le (by positivity : (0 : ℝ) ≤ 2 * π)
        linarith only [hq1.2, hm']
      have hx'_in : x' + s₀ ∈ Icc b_w c_w := by
        have h1 := (abs_le.1 hx').1; have h2 := (abs_le.1 hx').2
        have hpos2 : (0 : ℝ) < 2 * π * (N / lam_lo) := by positivity
        refine ⟨by rw [hs₀_def, hbw_def]; linarith only [h1, hq1.1],
          by rw [hs₀_def, hcw_def]; linarith only [h2, hq_lo_mem, hpos2]⟩
      dsimp only [W₂]
      rw [hge_eq (x', y') ⟨trivial, hy'⟩]
      dsimp only [Z_base, g_pert]
      rw [shiftedPerMod_eq_of_mem hMnear_pos (by rw [hbw_def]; norm_num) hcw_lt _ hx'_in,
          shiftedPerMod_eq_of_mem hMnear_pos (by rw [hbw_def]; norm_num) hcw_lt _ hx'_in,
          hZ2e_eq (x', y') hy'])
  exact hmLe2_mono_C hP (by positivity) (le_of_eq (by rw [hCn_def, hCloc_def])) hres

/-! ### Section 4: Master `HmLe2 N P (m - 1)` Continuity Theorem (`graphVel_cont_Hm`) -/

/-- **Main `HmLe2` continuity of `graphVel` (`8 ≤ m`):**
Uniform in `N ≥ N₀`, `KindOK d_min k`, and any fixed `HmGraph N P m u η_in`, the velocity
`graphVel ϱ k P lam (Z + u)` is uniformly continuous in `(lam, Z) ∈ [lam_lo, lam_hi] × B_{C^{m+2}}(0, ε_in)`
into `HmLe2 N P (m - 1)`! Crucially, `ε_in`, `η_in`, and `d_min` are **independent of `N`, `k`, and `u`**. -/
theorem graphVel_cont_Hm (ϱ : GevreyBump) {P : Profile} (hP : P.IsStrip)
    (m : ℕ) (hm : 8 ≤ m) {N₀ lam_lo lam_hi : ℝ}
    (hN₀ : 0 < N₀) (hlam_lo : 0 < lam_lo) (hlam_hi : lam_lo ≤ lam_hi) :
    ∃ ε_in η_in d_min : ℝ, 0 < ε_in ∧ 0 < η_in ∧ 0 < d_min ∧
      ∀ {N : ℝ} {k : Option ℝ} {u : ℝ × ℝ → ℝ} {ε_out : ℝ},
        N₀ ≤ N → KindOK d_min k → HmGraph N P m u η_in → 0 < ε_out →
        ∃ δ > 0, ∀ {lam₁ lam₂ : ℝ} {Z₁ Z₂ : ℝ × ℝ → ℝ},
          lam_lo ≤ lam₁ → lam₁ ≤ lam_hi → lam_lo ≤ lam₂ → lam₂ ≤ lam_hi →
          PerX N Z₁ → PerX N Z₂ →
          CmLe P (m + 2) Z₁ ε_in → CmLe P (m + 2) Z₂ ε_in →
          CmLe P (m + 2) (fun q => Z₁ q - Z₂ q) δ → |lam₁ - lam₂| ≤ δ →
          HmLe2 N P (m - 1) (fun q =>
            graphVel ϱ k P lam₁ (fun p => Z₁ p + u p) q -
            graphVel ϱ k P lam₂ (fun p => Z₂ p + u p) q) ε_out := by
  obtain ⟨C_app, ε_a, η_a, hCapp_pos, hεa_pos, hηa_pos, hApp⟩ :=
    graphVel_approx_smooth_HmLe2 ϱ hP m hm hN₀ hlam_lo hlam_hi
  obtain ⟨C_t, ε_t, η_t, d_t, hCt_pos, hεt_pos, hηt_pos, hdt_pos, hTail⟩ :=
    graphVel_tail_smooth_HmLe2 ϱ hP m hm hN₀ hlam_lo hlam_hi
  obtain ⟨d_fixed, hdfix_def⟩ : ∃ x : ℝ, x = max d_t (4 * (P.hi + 2) + 2) := ⟨_, rfl⟩
  have hdfix_pos : 0 < d_fixed := by rw [hdfix_def]; exact lt_of_lt_of_le hdt_pos (le_max_left _ _)
  have hdfix_dt : d_t ≤ d_fixed := by rw [hdfix_def]; exact le_max_left _ _
  have hdfix_hi : 4 * (P.hi + 2) + 2 ≤ d_fixed := by rw [hdfix_def]; exact le_max_right _ _
  have hdfix_4 : 4 * (P.hi + 1) ≤ d_fixed := by linarith
  obtain ⟨ε_n, η_n, hεn_pos, hηn_pos, hNear⟩ :=
    graphVel_near_smooth_HmLe2 ϱ hP m hm hdfix_hi hN₀ hlam_lo hlam_hi
  obtain ⟨C_sob, hCsob_pos, hSob⟩ := hmGraph_cmLe hP m (by omega) hN₀
  obtain ⟨C_hm, hChm_pos, hHmCm⟩ := hmLe_of_cmLe hP (m - 1)
  obtain ⟨ε_in, hεin_def⟩ : ∃ x : ℝ, x = min (min ε_a ε_t) (min ε_n (min (P.lo / 4) (1 / 8))) := ⟨_, rfl⟩
  have hεin_pos : 0 < ε_in := by
    rw [hεin_def]
    exact lt_min (lt_min hεa_pos hεt_pos) (lt_min hεn_pos (lt_min (by linarith [hP.lo_pos]) (by norm_num)))
  obtain ⟨η_in, hηin_def⟩ : ∃ x : ℝ, x =
      min (min (η_a / 2) (η_t / 2)) (min (η_n / 2) (min (P.lo / (8 * (C_sob + 1))) (1 / (16 * (C_sob + 1))))) := ⟨_, rfl⟩
  have hηin_pos : 0 < η_in := by
    rw [hηin_def]
    exact lt_min (lt_min (by positivity) (by positivity))
      (lt_min (by positivity) (lt_min (div_pos hP.lo_pos (by positivity)) (div_pos one_pos (by positivity))))
  have hεin_a : ε_in ≤ ε_a := by rw [hεin_def]; exact (min_le_left _ _).trans (min_le_left _ _)
  have hεin_t : ε_in ≤ ε_t := by rw [hεin_def]; exact (min_le_left _ _).trans (min_le_right _ _)
  have hεin_n : ε_in ≤ ε_n := by rw [hεin_def]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hεin_lo : ε_in ≤ P.lo / 4 := by rw [hεin_def]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hεin_8 : ε_in ≤ 1 / 8 := by rw [hεin_def]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hηin_a : 2 * η_in ≤ η_a := by
    have : η_in ≤ η_a / 2 := by rw [hηin_def]; exact (min_le_left _ _).trans (min_le_left _ _)
    linarith
  have hηin_t : 2 * η_in ≤ η_t := by
    have : η_in ≤ η_t / 2 := by rw [hηin_def]; exact (min_le_left _ _).trans (min_le_right _ _)
    linarith
  have hηin_n : 2 * η_in ≤ η_n := by
    have : η_in ≤ η_n / 2 := by rw [hηin_def]; exact (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hηin_lo : C_sob * (2 * η_in) ≤ P.lo / 4 := by
    have h1 : η_in ≤ P.lo / (8 * (C_sob + 1)) := by
      rw [hηin_def]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have h2 : η_in * (8 * (C_sob + 1)) ≤ P.lo := (le_div_iff₀ (by positivity)).1 h1
    nlinarith [hηin_pos]
  have hηin_8 : C_sob * (2 * η_in) ≤ 1 / 8 := by
    have h1 : η_in ≤ 1 / (16 * (C_sob + 1)) := by
      rw [hηin_def]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    have h2 : η_in * (16 * (C_sob + 1)) ≤ 1 := (le_div_iff₀ (by positivity)).1 h1
    nlinarith [hηin_pos]
  refine ⟨ε_in, η_in, d_fixed, hεin_pos, hηin_pos, hdfix_pos, ?_⟩
  intro N k u ε_out hN hk hu hε_out
  have hN_pos : 0 < N := lt_of_lt_of_le hN₀ hN
  -- Step 0: Smooth approximant `v` of `u` with `HmLe N P m (u - v) η_v`:
  obtain ⟨η_v, hηv_def⟩ : ∃ x : ℝ, x = min η_in (ε_out / (5 * C_app)) := ⟨_, rfl⟩
  have hηv_pos : 0 < η_v := by rw [hηv_def]; exact lt_min hηin_pos (by positivity)
  have hηv_le_in : η_v ≤ η_in := by rw [hηv_def]; exact min_le_left _ _
  have hηv_err : C_app * η_v ≤ ε_out / 5 := by
    have h1 : η_v ≤ ε_out / (5 * C_app) := by rw [hηv_def]; exact min_le_right _ _
    have h2 : η_v * (5 * C_app) ≤ ε_out := (le_div_iff₀ (by positivity)).1 h1
    linarith
  obtain ⟨v, hv_cd, hv_per, huv_hm⟩ := exists_smooth_hmLe_approx hN_pos hP m hηin_pos.le hu.bound hηv_pos
  have hv_hm_2 : HmLe N P m v (2 * η_in) := by
    have hsub := hmLe_sub' hN_pos hP hηin_pos.le hηv_pos.le hu.bound huv_hm
    exact hmLe_mono_C' hP (by positivity) (by linarith)
      (hmLe_congr_E' hN_pos hP (fun q _ => by ring) hsub)
  have hv_cm2 : CmLe P 2 v (C_sob * (2 * η_in)) :=
    cmLe_mono_order (by omega) (hSob hN (by positivity)
      ⟨hv_per, (hv_cd.of_le (by simp : ((1 : ℕ) : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))).contDiffOn, hv_hm_2⟩)
  obtain ⟨M_v, hMv_pos, hv_cm_mv⟩ := exists_cmLe_of_contDiff_perX hN_pos hP (m + 1) hv_cd hv_per
  -- Step 1: Tail cutoff `d₀` and `d_eff`:
  obtain ⟨d₀, hd₀_def⟩ : ∃ x : ℝ, x = max d_fixed (5 * C_t * (√N + 1) / ε_out) := ⟨_, rfl⟩
  have hd₀_fix : d_fixed ≤ d₀ := by rw [hd₀_def]; exact le_max_left _ _
  have hd₀_dt : d_t ≤ d₀ := hdfix_dt.trans hd₀_fix
  have hd₀_pos : 0 < d₀ := lt_of_lt_of_le hdfix_pos hd₀_fix
  have htail_err : C_t * (√N + 1) / d₀ ≤ ε_out / 5 := by
    have h1 : 5 * C_t * (√N + 1) / ε_out ≤ d₀ := by rw [hd₀_def]; exact le_max_right _ _
    have h2 : 5 * C_t * (√N + 1) ≤ d₀ * ε_out := (div_le_iff₀ hε_out).1 h1
    rw [div_le_div_iff₀ hd₀_pos (by norm_num : (0 : ℝ) < 5)]
    linarith
  obtain ⟨d_eff, hdeff_def⟩ : ∃ x : ℝ, x = Option.elim k d₀ (fun d => min d d₀) := ⟨_, rfl⟩
  have hdfix_le_eff : d_fixed ≤ d_eff := by
    rw [hdeff_def]; cases k with
    | none => exact hd₀_fix
    | some d => exact le_min hk hd₀_fix
  have hk_4 : KindOK (4 * (P.hi + 1)) k := by
    cases k with
    | none => trivial
    | some d => exact hdfix_4.trans hk
  have hk_dt : KindOK d_t k := by
    cases k with
    | none => trivial
    | some d => exact hdfix_dt.trans hk
  -- Step 2: Mid-range `CmLe2 P (m - 1)` constant on `[d_fixed, d_eff]`:
  obtain ⟨C_mid, hCmid_pos, hMid⟩ :=
    graphVel_mid_diff_CmLe ϱ hP hdfix_pos hdfix_le_eff hlam_lo hlam_hi (by positivity : 0 ≤ ε_in + M_v) (m - 1)
  -- Step 3: Near-range `HmLe2 N P (m - 1)` Lipschitz constant at `d_fixed`:
  obtain ⟨C_n, Δ_max, hCn_pos, hΔmax_pos, hNear_v⟩ :=
    hNear hN hMv_pos hv_cd hv_per (hmLe_mono_C' hP (by positivity) hηin_n hv_hm_2) hv_cm_mv
  -- Final `δ > 0`:
  obtain ⟨δ, hδ_def⟩ : ∃ x : ℝ, x =
      min Δ_max (min (ε_out / (5 * C_n)) (ε_out / (5 * C_hm * √N * C_mid))) := ⟨_, rfl⟩
  have hδ_pos : 0 < δ := by
    rw [hδ_def]; exact lt_min hΔmax_pos (lt_min (by positivity) (by positivity))
  refine ⟨δ, hδ_pos, ?_⟩
  intro lam₁ lam₂ Z₁ Z₂ hlam₁_lo hlam₁_hi hlam₂_lo hlam₂_hi hZ₁_per hZ₂_per hZ₁_cm hZ₂_cm hdiff_cm hlam_diff
  have hδ_Δ : δ ≤ Δ_max := by rw [hδ_def]; exact min_le_left _ _
  have hnear_err : C_n * δ ≤ ε_out / 5 := by
    have h1 : δ ≤ ε_out / (5 * C_n) := by rw [hδ_def]; exact (min_le_right _ _).trans (min_le_left _ _)
    have h2 : δ * (5 * C_n) ≤ ε_out := (le_div_iff₀ (by positivity)).1 h1
    linarith
  have hmid_err : C_hm * √N * (C_mid * δ) ≤ ε_out / 5 := by
    have h1 : δ ≤ ε_out / (5 * C_hm * √N * C_mid) := by
      rw [hδ_def]; exact (min_le_right _ _).trans (min_le_right _ _)
    have h2 : δ * (5 * C_hm * √N * C_mid) ≤ ε_out := (le_div_iff₀ (by positivity)).1 h1
    linarith
  -- Piece 1 & 2 (Step 0): `Z₁ + u` vs `Z₁ + v`, and `Z₂ + u` vs `Z₂ + v`:
  have hu_a : HmGraph N P m u η_a := ⟨hu.per, hu.c1, hmLe_mono_C' hP hηin_pos.le (by linarith) hu.bound⟩
  have hp1 : HmLe2 N P (m - 1) (fun q =>
      graphVel ϱ k P lam₁ (fun p => Z₁ p + u p) q - graphVel ϱ k P lam₁ (fun p => Z₁ p + v p) q) (ε_out / 5) :=
    hmLe2_mono_C hP (by positivity) hηv_err
      (hApp hN hk_4 hlam₁_lo hlam₁_hi hηv_pos.le (by linarith) hZ₁_per (cmLe_mono_C hεin_a hZ₁_cm) hu_a hv_cd hv_per huv_hm)
  have hp2 : HmLe2 N P (m - 1) (fun q =>
      graphVel ϱ k P lam₂ (fun p => Z₂ p + v p) q - graphVel ϱ k P lam₂ (fun p => Z₂ p + u p) q) (ε_out / 5) := by
    have h := hmLe2_mono_C hP (by positivity) hηv_err
      (hApp hN hk_4 hlam₂_lo hlam₂_hi hηv_pos.le (by linarith) hZ₂_per (cmLe_mono_C hεin_a hZ₂_cm) hu_a hv_cd hv_per huv_hm)
    have hsub := hmLe2_sub hN_pos hP le_rfl (by positivity) (hmLe2_zero hP le_rfl) h
    rw [zero_add] at hsub
    exact hmLe2_congr_E hN_pos hP (fun q _ => by
      apply Prod.ext
      · simp only [Prod.fst_sub]; ring
      · simp only [Prod.snd_sub]; ring) hsub
  -- Piece 3 (Step 1): tail `k` vs `some d_eff`:
  have hp3 : HmLe2 N P (m - 1) (fun q =>
      (graphVel ϱ k P lam₁ (fun p => Z₁ p + v p) q - graphVel ϱ (some d_eff) P lam₁ (fun p => Z₁ p + v p) q) -
      (graphVel ϱ k P lam₂ (fun p => Z₂ p + v p) q - graphVel ϱ (some d_eff) P lam₂ (fun p => Z₂ p + v p) q)) (ε_out / 5) := by
    have h := hTail hN hd₀_dt hk_dt hlam₁_lo hlam₁_hi hlam₂_lo hlam₂_hi hZ₁_per hZ₂_per
      (cmLe_mono_C hεin_t hZ₁_cm) (cmLe_mono_C hεin_t hZ₂_cm) hv_cd hv_per
      (hmLe_mono_C' hP (by positivity) hηin_t hv_hm_2)
    rw [← hdeff_def] at h
    exact hmLe2_mono_C hP (by positivity) htail_err h
  -- Piece 4 (Step 2): mid-range `some d_eff` vs `some d_fixed`:
  have hZv1_per : PerX N (fun p => Z₁ p + v p) := fun p => by dsimp only; rw [hZ₁_per p, hv_per p]
  have hZv2_per : PerX N (fun p => Z₂ p + v p) := fun p => by dsimp only; rw [hZ₂_per p, hv_per p]
  have hZv1_ok : GraphOK P (fun p => Z₁ p + v p) :=
    graphOK_of_cmLe_small' hP (by omega) (by positivity) (by linarith) (by linarith)
      (cmLe_add hP (cmLe_mono_order (by omega) hZ₁_cm) hv_cm2)
  have hZv2_ok : GraphOK P (fun p => Z₂ p + v p) :=
    graphOK_of_cmLe_small' hP (by omega) (by positivity) (by linarith) (by linarith)
      (cmLe_add hP (cmLe_mono_order (by omega) hZ₂_cm) hv_cm2)
  have hZv1_cm : CmLe P ((m - 1) + 2) (fun p => Z₁ p + v p) (ε_in + M_v) := by
    rw [show m - 1 + 2 = m + 1 by omega]
    exact cmLe_add hP (cmLe_mono_order (by omega) hZ₁_cm) hv_cm_mv
  have hZv2_cm : CmLe P ((m - 1) + 2) (fun p => Z₂ p + v p) (ε_in + M_v) := by
    rw [show m - 1 + 2 = m + 1 by omega]
    exact cmLe_add hP (cmLe_mono_order (by omega) hZ₂_cm) hv_cm_mv
  have hZv_diff_cm : CmLe P ((m - 1) + 2) (fun q => (Z₁ q + v q) - (Z₂ q + v q)) δ := by
    have heq : (fun q => (Z₁ q + v q) - (Z₂ q + v q)) = fun q => Z₁ q - Z₂ q := funext fun _ => by ring
    rw [heq, show m - 1 + 2 = m + 1 by omega]
    exact cmLe_mono_order (by omega) hdiff_cm
  have hmid_cm := hMid hN_pos hlam₁_lo hlam₁_hi hlam₂_lo hlam₂_hi hδ_pos.le
    hZv1_per hZv2_per hZv1_ok hZv2_ok hZv1_cm hZv2_cm hZv_diff_cm hlam_diff
  have hmid_per : PerX N (fun q =>
      (graphVel ϱ (some d_eff) P lam₁ (fun p => Z₁ p + v p) q - graphVel ϱ (some d_fixed) P lam₁ (fun p => Z₁ p + v p) q) -
      (graphVel ϱ (some d_eff) P lam₂ (fun p => Z₂ p + v p) q - graphVel ϱ (some d_fixed) P lam₂ (fun p => Z₂ p + v p) q)) := fun q => by
    dsimp only
    rw [graphVel_perX ϱ (some d_eff) P N (lam := lam₁) hZv1_per q, graphVel_perX ϱ (some d_fixed) P N (lam := lam₁) hZv1_per q,
        graphVel_perX ϱ (some d_eff) P N (lam := lam₂) hZv2_per q, graphVel_perX ϱ (some d_fixed) P N (lam := lam₂) hZv2_per q]
  have hp4 : HmLe2 N P (m - 1) (fun q =>
      (graphVel ϱ (some d_eff) P lam₁ (fun p => Z₁ p + v p) q - graphVel ϱ (some d_fixed) P lam₁ (fun p => Z₁ p + v p) q) -
      (graphVel ϱ (some d_eff) P lam₂ (fun p => Z₂ p + v p) q - graphVel ϱ (some d_fixed) P lam₂ (fun p => Z₂ p + v p) q)) (ε_out / 5) :=
    ⟨hmLe_mono_C' hP (by positivity) hmid_err (hHmCm hN_pos (by positivity) (fun q => congrArg Prod.fst (hmid_per q)) hmid_cm.1),
     hmLe_mono_C' hP (by positivity) hmid_err (hHmCm hN_pos (by positivity) (fun q => congrArg Prod.snd (hmid_per q)) hmid_cm.2)⟩
  -- Piece 5 (Step 3): near-range `some d_fixed`:
  have hp5 : HmLe2 N P (m - 1) (fun q =>
      graphVel ϱ (some d_fixed) P lam₁ (fun p => Z₁ p + v p) q -
      graphVel ϱ (some d_fixed) P lam₂ (fun p => Z₂ p + v p) q) (ε_out / 5) :=
    hmLe2_mono_C hP (by positivity) hnear_err
      (hNear_v hlam₁_lo hlam₁_hi hlam₂_lo hlam₂_hi hδ_pos.le hδ_Δ hlam_diff
        hZ₁_per hZ₂_per (cmLe_mono_C hεin_n hZ₁_cm) (cmLe_mono_C hεin_n hZ₂_cm) hdiff_cm)
  -- Combine all 5 pieces by triangle inequality (`5 * (ε_out / 5) = ε_out`)!
  have h12 := hmLe2_add hN_pos hP (by positivity) (by positivity) hp1 hp2
  have h34 := hmLe2_add hN_pos hP (by positivity) (by positivity) hp3 hp4
  have h1234 := hmLe2_add hN_pos hP (by positivity) (by positivity) h12 h34
  have h12345 := hmLe2_add hN_pos hP (by positivity) (by positivity) h1234 hp5
  refine hmLe2_mono_C hP (by positivity) (by ring_nf; rfl) (hmLe2_congr_E hN_pos hP (fun q _ => ?_) h12345)
  ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub] <;> ring

end SQG.NonlinClose
