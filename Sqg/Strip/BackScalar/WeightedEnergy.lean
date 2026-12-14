/-
Weighted anisotropic `H^m` energy inequality (`sqg.tex` §13.2, `(e:scalarnorm)`–`(e:backineq)`,
lines 2462–2495) for mollified backward scalar transport solutions on `[t₁, t₂] ⊆ [0, t0]`.

Imports only `Sqg.Strip.BackScalar.EnergyIneq` (NO `Slow`, NO `GraphCm`!).

Main exports:
1. `hasDerivWithinAt_Dxy_of_pde`: exact commutation of `∂_t` and `Dxy i j` on `[t₁, t₂]`
   using local-ball differentiation under `∫ σ in t₁..t` (requires NO global bound on `∂_t u`!).
2. `Dxy_affine_shear` & `Dxy_transport_comm`: exact `Dxy i j` commutator identities for
   `(2 χ X + b_* Y) ∂_X u` and `V · ∇u`.
3. `weightC0_continuousOn`, `scalarEnergySq`, `scalarEnergy`, `HkPlaneLe_of_scalarEnergy`,
   `scalarEnergy_le_of_HkPlaneLe`: anisotropic running-max energy norm `(e:scalarnorm)` and its
   exact equivalence with `HkPlaneLe m`.
4. `mollified_backscalar_energy_ineq`: for any classical `H^{m+1}` (`4 ≤ m`) solution `u` of
   `∂_t u + (L_aff + V_bg + ν • Kd ϱ d (J_ε u)) · ∇u = -(ν • Kd ϱ d (J_ε u)) · ∇W_e + F_src`,
   proves `ContinuousOn N (Icc t₁ t₂)` and the exact integral Riccati inequality
   `N t ≤ N t₂ + ∫ s in t..t₂, (a_m * N s + β_m * (N s)² + ε_m)`.
5. `backward_riccati_bootstrap_on`: subinterval extension of `BackScalarCore.backward_riccati_bootstrap`
   to any `[t₁, t0] ⊆ [0, t0]`.

Zero `sorry`, strictly standard Lean axioms.
-/
import Sqg.Strip.BackScalar.EnergyIneq

open Real Set MeasureTheory Filter Topology
open scoped ContDiff NNReal

noncomputable section

namespace SQG.BackScalar

/-! ### Part 0: Elementary Finset Sum Helpers -/

private lemma integrable_sum {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x => ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    have h1 : (fun x => ∑ i ∈ insert a t, f i x) = fun x => f a x + ∑ i ∈ t, f i x :=
      funext fun x => Finset.sum_insert ha
    rw [h1]
    exact (hf a (Finset.mem_insert_self a t)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma integral_sum {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    have h1 : (fun x => ∑ i ∈ insert a t, f i x) = fun x => f a x + ∑ i ∈ t, f i x :=
      funext fun x => Finset.sum_insert ha
    rw [h1, integral_add (hf a (Finset.mem_insert_self a t))
      (integrable_sum t fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi), Finset.sum_insert ha]

private lemma continuousOn_sum {α ι : Type*} [TopologicalSpace α] {S : Set α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, ContinuousOn (f i) S) :
    ContinuousOn (fun x => ∑ i ∈ s, f i x) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (continuousOn_const : ContinuousOn (fun _ : α => (0 : ℝ)) S)
  | insert a t ha ih =>
    have h1 : (fun x => ∑ i ∈ insert a t, f i x) = fun x => f a x + ∑ i ∈ t, f i x :=
      funext fun x => Finset.sum_insert ha
    rw [h1]
    exact (hf a (Finset.mem_insert_self a t)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_sum {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) :=
  continuousOn_univ.mp (continuousOn_sum s fun i hi => (hf i hi).continuousOn)

private lemma continuous_Dxy (a b : ℕ) {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ (a + b : ℕ) f) :
    Continuous (Dxy a b f) :=
  (contDiff_Dxy a b 0 (hf.of_le (by exact_mod_cast (show 0 + a + b ≤ a + b by omega)))).continuous

private lemma finset_double_sum_split_zero (i j : ℕ) (F : ℕ → ℕ → ℝ) :
    ∑ p ∈ Finset.range (i + 1), ∑ q ∈ Finset.range (j + 1), F p q =
      F 0 0 + ∑ p ∈ Finset.range (i + 1), ∑ q ∈ Finset.range (j + 1), if p = 0 ∧ q = 0 then 0 else F p q := by
  have h1 : ∀ p ∈ Finset.range i, ∀ q ∈ Finset.range (j + 1),
      (if p + 1 = 0 ∧ q = 0 then (0 : ℝ) else F (p + 1) q) = F (p + 1) q :=
    fun _ _ _ _ => ite_eq_right_iff.mpr fun h => absurd h.1 (Nat.succ_ne_zero _)
  have h2 : ∀ q ∈ Finset.range j,
      (if (0 : ℕ) = 0 ∧ q + 1 = 0 then (0 : ℝ) else F 0 (q + 1)) = F 0 (q + 1) :=
    fun _ _ => ite_eq_right_iff.mpr fun h => absurd h.2 (Nat.succ_ne_zero _)
  conv_lhs => rw [Finset.sum_range_succ', Finset.sum_range_succ']
  conv_rhs => rw [Finset.sum_range_succ', Finset.sum_range_succ']
  rw [Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun q hq => h1 p hp q hq,
    Finset.sum_congr rfl fun q hq => h2 q hq]
  simp only [true_and, ite_true]; ring

/-! ### Part 1: Local-Ball Differentiation under `∫ σ in a..b` & `∂_t`–`Dxy` Commutation -/

/-- Exact evaluation of `Dxy a b f z` from `iteratedFDeriv ℝ (a + b) f z`:
used to lift joint continuity of `iteratedFDeriv` to joint continuity of `Dxy`! -/
lemma continuousOn_Dxy_of_iteratedFDeriv {S : Set ℝ} {u : ℝ → ℝ × ℝ → ℝ} (a b : ℕ)
    (hu_sm : ∀ s ∈ S, ContDiff ℝ (a + b : ℕ) (u s))
    (hu_cont : ∀ r ≤ a + b, ContinuousOn (fun q : ℝ × (ℝ × ℝ) => iteratedFDeriv ℝ r (u q.1) q.2) (S ×ˢ univ)) :
    ContinuousOn (fun q : ℝ × (ℝ × ℝ) => Dxy a b (u q.1) q.2) (S ×ˢ univ) := by
  -- Prove a stronger statement by induction on `a + b`: for every `k ≤ m - (a + b)`,
  -- `iteratedFDeriv ℝ k (Dxy a b (u q.1)) q.2` is jointly continuous!
  suffices h : ∀ (b' a' k : ℕ),
      (∀ s ∈ S, ContDiff ℝ (k + a' + b' : ℕ) (u s)) →
      (∀ r ≤ k + a' + b', ContinuousOn (fun q : ℝ × (ℝ × ℝ) => iteratedFDeriv ℝ r (u q.1) q.2) (S ×ˢ univ)) →
      ContinuousOn (fun q : ℝ × (ℝ × ℝ) => iteratedFDeriv ℝ k (Dxy a' b' (u q.1)) q.2) (S ×ˢ univ) by
    have h0 := h b a 0 (by simpa using hu_sm) (by simpa using hu_cont)
    have hev : Continuous (fun T : ContinuousMultilinearMap ℝ (fun _ : Fin 0 => ℝ × ℝ) ℝ => T Fin.elim0) :=
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => ℝ × ℝ) ℝ Fin.elim0).continuous
    exact (hev.comp_continuousOn h0).congr fun q _ => by simp [iteratedFDeriv_zero_apply]
  -- Helper: given joint continuity of `iteratedFDeriv ℝ (k + 1) (v q.1) q.2`, get joint continuity of
  -- `iteratedFDeriv ℝ k (fun z => fderiv ℝ (v q.1) z w) q.2` for fixed vector `w : ℝ × ℝ`!
  have hstep : ∀ (w : ℝ × ℝ) (k : ℕ) (v : ℝ → ℝ × ℝ → ℝ),
      (∀ s ∈ S, ContDiff ℝ (k + 1 : ℕ) (v s)) →
      ContinuousOn (fun q : ℝ × (ℝ × ℝ) => iteratedFDeriv ℝ (k + 1) (v q.1) q.2) (S ×ˢ univ) →
      ContinuousOn (fun q : ℝ × (ℝ × ℝ) => iteratedFDeriv ℝ k (fun z => fderiv ℝ (v q.1) z w) q.2) (S ×ˢ univ) := by
    intro w k v hv_sm hv_c
    let ev : (ℝ × ℝ →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ w
    let eRs := (continuousMultilinearCurryRightEquiv' ℝ k (ℝ × ℝ) ℝ).toContinuousLinearMap
    let evL := ContinuousLinearMap.compContinuousMultilinearMapL ℝ
      (fun _ : Fin k => ℝ × ℝ) (ℝ × ℝ →L[ℝ] ℝ) ℝ ev
    let L := evL.comp eRs
    have hpt : ∀ s ∈ S, ∀ z,
        iteratedFDeriv ℝ k (fun z => fderiv ℝ (v s) z w) z = L (iteratedFDeriv ℝ (k + 1) (v s) z) := by
      intro s hs z
      have hfd_sm : ContDiff ℝ k (fderiv ℝ (v s)) :=
        (hv_sm s hs).fderiv_right (by exact_mod_cast (show k + 1 ≤ k + 1 by omega))
      have hcomp := ev.iteratedFDeriv_comp_left (f := fderiv ℝ (v s)) (x := z) (i := k)
        (hfd_sm.contDiffAt) le_rfl
      have hsucc : iteratedFDeriv ℝ k (fderiv ℝ (v s)) z = eRs (iteratedFDeriv ℝ (k + 1) (v s) z) := by
        rw [iteratedFDeriv_succ_eq_comp_right]
        exact ((continuousMultilinearCurryRightEquiv' ℝ k (ℝ × ℝ) ℝ).apply_symm_apply _).symm
      change iteratedFDeriv ℝ k (ev ∘ fderiv ℝ (v s)) z = evL (eRs (iteratedFDeriv ℝ (k + 1) (v s) z))
      rw [hcomp, hsucc]; rfl
    exact (L.continuous.comp_continuousOn hv_c).congr fun q hq => hpt q.1 hq.1 q.2
  intro b'
  induction b' with
  | zero =>
    intro a'
    induction a' with
    | zero =>
      intro k _ hc; simpa [Dxy_zero_zero] using hc k (by omega)
    | succ a' iha =>
      intro k hsm hc
      have hprev := iha (k + 1) (fun s hs => (hsm s hs).of_le (by exact_mod_cast (show k + 1 + a' + 0 ≤ k + (a' + 1) + 0 by omega)))
        (fun r hr => hc r (by omega))
      have hD_sm : ∀ s ∈ S, ContDiff ℝ (k + 1 : ℕ) (Dxy a' 0 (u s)) := fun s hs =>
        contDiff_Dxy a' 0 (k + 1) ((hsm s hs).of_le (by exact_mod_cast (show k + 1 + a' + 0 ≤ k + (a' + 1) + 0 by omega)))
      have hres := hstep (1, 0) k (fun s => Dxy a' 0 (u s)) hD_sm hprev
      refine hres.congr fun q _ => ?_
      have heq : Dxy (a' + 1) 0 (u q.1) = fun z => fderiv ℝ (Dxy a' 0 (u q.1)) z (1, 0) :=
        funext fun z => by rw [Dxy_succ_zero]; rfl
      rw [heq]
  | succ b' ihb =>
    intro a' k hsm hc
    have hprev := ihb a' (k + 1) (fun s hs => (hsm s hs).of_le (by exact_mod_cast (show k + 1 + a' + b' ≤ k + a' + (b' + 1) by omega)))
      (fun r hr => hc r (by omega))
    have hD_sm : ∀ s ∈ S, ContDiff ℝ (k + 1 : ℕ) (Dxy a' b' (u s)) := fun s hs =>
      contDiff_Dxy a' b' (k + 1) ((hsm s hs).of_le (by exact_mod_cast (show k + 1 + a' + b' ≤ k + a' + (b' + 1) by omega)))
    have hres := hstep (0, 1) k (fun s => Dxy a' b' (u s)) hD_sm hprev
    refine hres.congr fun q _ => ?_
    have heq : Dxy a' (b' + 1) (u q.1) = fun z => fderiv ℝ (Dxy a' b' (u q.1)) z (0, 1) :=
      funext fun z => by rw [Dxy_succ_right]; rfl
    rw [heq]

/-- **Local-ball 1st-order differentiation under `∫ s in a..b`**:
requires ZERO global bound on `H` or `fderiv H` — only joint continuity on `Icc a b ×ˢ univ`! -/
lemma fderiv_intervalIntegral_local {a b : ℝ} (hab : a ≤ b) {H : ℝ → ℝ × ℝ → ℝ}
    (hH_sm : ∀ s ∈ Icc a b, ContDiff ℝ 1 (H s))
    (hH_c0 : ContinuousOn (fun q : ℝ × (ℝ × ℝ) => H q.1 q.2) (Icc a b ×ˢ univ))
    (hH_c1 : ContinuousOn (fun q : ℝ × (ℝ × ℝ) => fderiv ℝ (H q.1) q.2) (Icc a b ×ˢ univ))
    (p : ℝ × ℝ) :
    HasFDerivAt (fun q => ∫ s in a..b, H s q) (∫ s in a..b, fderiv ℝ (H s) p) p := by
  let μ : Measure ℝ := volume.restrict (Ioc a b)
  have hμ_fin : IsFiniteMeasure μ := ⟨by simp [μ, Real.volume_Ioc]⟩
  have hIoc_sub : Ioc a b ⊆ Icc a b := Ioc_subset_Icc_self
  have hcomp : IsCompact (Icc a b ×ˢ Metric.closedBall p 1) := isCompact_Icc.prod (isCompact_closedBall p 1)
  obtain ⟨M0, hM0⟩ := hcomp.exists_bound_of_continuousOn (hH_c0.mono (Set.prod_mono Subset.rfl (subset_univ _)))
  obtain ⟨M1, hM1⟩ := hcomp.exists_bound_of_continuousOn (hH_c1.mono (Set.prod_mono Subset.rfl (subset_univ _)))
  have heq1 : (fun q => ∫ s in a..b, H s q) = fun q => ∫ s, H s q ∂μ :=
    funext fun q => intervalIntegral.integral_of_le hab
  have heq2 : ∫ s in a..b, fderiv ℝ (H s) p = ∫ s, fderiv ℝ (H s) p ∂μ :=
    intervalIntegral.integral_of_le hab
  rw [heq1, heq2]
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ) (E := ℝ) (μ := μ)
    (F := fun q s => H s q) (F' := fun q s => fderiv ℝ (H s) q)
    (bound := fun _ => max M1 0) (Metric.ball_mem_nhds p zero_lt_one) ?_ ?_ ?_ ?_ (integrable_const _) ?_
  · refine Eventually.of_forall fun q => ?_
    have hc : ContinuousOn (fun s => H s q) (Icc a b) :=
      hH_c0.comp (continuousOn_id.prodMk continuousOn_const) (fun s hs => ⟨hs, mem_univ _⟩)
    exact (hc.mono hIoc_sub).aestronglyMeasurable measurableSet_Ioc
  · have hc : ContinuousOn (fun s => H s p) (Icc a b) :=
      hH_c0.comp (continuousOn_id.prodMk continuousOn_const) (fun s hs => ⟨hs, mem_univ _⟩)
    exact (hc.integrableOn_Icc).mono_set hIoc_sub
  · have hc' : ContinuousOn (fun s => fderiv ℝ (H s) p) (Icc a b) :=
      hH_c1.comp (continuousOn_id.prodMk continuousOn_const) (fun s hs => ⟨hs, mem_univ _⟩)
    exact (hc'.mono hIoc_sub).aestronglyMeasurable measurableSet_Ioc
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs q hq
    exact (hM1 (s, q) ⟨hIoc_sub hs, Metric.ball_subset_closedBall hq⟩).trans (le_max_left _ _)
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs q _
    exact ((hH_sm s (hIoc_sub hs)).differentiable one_ne_zero q).hasFDerivAt

/-- `Dxy i j` commutes with `∫ s in a..b, H s q` on `ℝ²` under ONLY local joint continuity of `Dxy`! -/
lemma Dxy_intervalIntegral_local {a b : ℝ} (hab : a ≤ b) {m : ℕ} {H : ℝ → ℝ × ℝ → ℝ}
    (hH_sm : ∀ s ∈ Icc a b, ContDiff ℝ m (H s))
    (hH_Dcont : ∀ p q, p + q ≤ m → ContinuousOn (fun x : ℝ × (ℝ × ℝ) => Dxy p q (H x.1) x.2) (Icc a b ×ˢ univ)) :
    ∀ i j : ℕ, i + j ≤ m → ∀ p : ℝ × ℝ,
      Dxy i j (fun q => ∫ s in a..b, H s q) p = ∫ s in a..b, Dxy i j (H s) p := by
  let μ : Measure ℝ := volume.restrict (Ioc a b)
  have hμ_fin : IsFiniteMeasure μ := ⟨by simp [μ, Real.volume_Ioc]⟩
  have hIoc_sub : Ioc a b ⊆ Icc a b := Ioc_subset_Icc_self
  have hdir : ∀ (w : ℝ × ℝ) (G : ℝ → ℝ × ℝ → ℝ),
      (∀ s ∈ Icc a b, ContDiff ℝ 1 (G s)) →
      ContinuousOn (fun q : ℝ × (ℝ × ℝ) => G q.1 q.2) (Icc a b ×ˢ univ) →
      ContinuousOn (fun q : ℝ × (ℝ × ℝ) => fderiv ℝ (G q.1) q.2) (Icc a b ×ˢ univ) →
      ∀ p : ℝ × ℝ, fderiv ℝ (fun q => ∫ s in a..b, G s q) p w = ∫ s in a..b, fderiv ℝ (G s) p w := by
    intro w G hG_sm hG_c0 hG_c1 p
    have hfd := fderiv_intervalIntegral_local hab hG_sm hG_c0 hG_c1 p
    rw [hfd.fderiv, intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
    have hint : Integrable (fun s => fderiv ℝ (G s) p) μ :=
      ((hG_c1.comp (continuousOn_id.prodMk continuousOn_const) (fun s hs => ⟨hs, mem_univ _⟩)).integrableOn_Icc).mono_set hIoc_sub
    exact ((ContinuousLinearMap.apply ℝ ℝ w).integral_comp_comm hint).symm
  have hfd_c : ∀ (a' b' : ℕ), a' + b' + 1 ≤ m →
      ContinuousOn (fun q : ℝ × (ℝ × ℝ) => fderiv ℝ (Dxy a' b' (H q.1)) q.2) (Icc a b ×ˢ univ) := by
    intro a' b' hab1
    have hpx' : ContinuousOn (fun q : ℝ × (ℝ × ℝ) => partialX (Dxy a' b' (H q.1)) q.2) (Icc a b ×ˢ univ) :=
      (hH_Dcont (a' + 1) b' (by omega)).congr fun q hq =>
        congr_fun (partialX_Dxy a' b' ((hH_sm q.1 hq.1).of_le (by exact_mod_cast hab1))) q.2
    have hpy' : ContinuousOn (fun q : ℝ × (ℝ × ℝ) => partialY (Dxy a' b' (H q.1)) q.2) (Icc a b ×ˢ univ) :=
      (hH_Dcont a' (b' + 1) (by omega)).congr fun q _ => (congr_fun (Dxy_succ_right a' b' (H q.1)) q.2).symm
    let e1 : ℝ × ℝ →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ
    let e2 : ℝ × ℝ →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ ℝ ℝ
    have hcomb : ContinuousOn (fun q : ℝ × (ℝ × ℝ) =>
        partialX (Dxy a' b' (H q.1)) q.2 • e1 + partialY (Dxy a' b' (H q.1)) q.2 • e2) (Icc a b ×ˢ univ) :=
      (hpx'.smul continuousOn_const).add (hpy'.smul continuousOn_const)
    refine hcomb.congr fun q _ => ?_
    refine ContinuousLinearMap.ext fun w => ?_
    have hw : w = w.1 • ((1 : ℝ), (0 : ℝ)) + w.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    have hL : fderiv ℝ (Dxy a' b' (H q.1)) q.2 w =
        w.1 * partialX (Dxy a' b' (H q.1)) q.2 + w.2 * partialY (Dxy a' b' (H q.1)) q.2 := by
      conv_lhs => rw [hw]
      simp only [map_add, map_smul, smul_eq_mul, partialX, partialY]
    have hR : (partialX (Dxy a' b' (H q.1)) q.2 • e1 + partialY (Dxy a' b' (H q.1)) q.2 • e2) w =
        partialX (Dxy a' b' (H q.1)) q.2 * w.1 + partialY (Dxy a' b' (H q.1)) q.2 * w.2 := rfl
    rw [hL, hR]; ring
  intro i j
  induction j generalizing i with
  | zero =>
    induction i with
    | zero => intro _ p; simp [Dxy_zero_zero]
    | succ i ihi =>
      intro him p
      have heq : Dxy i 0 (fun q => ∫ s in a..b, H s q) = fun q => ∫ s in a..b, Dxy i 0 (H s) q :=
        funext fun q => ihi (by omega) q
      rw [Dxy_succ_zero, heq]
      have hG_sm : ∀ s ∈ Icc a b, ContDiff ℝ 1 (Dxy i 0 (H s)) := fun s hs =>
        contDiff_Dxy i 0 1 ((hH_sm s hs).of_le (by exact_mod_cast (show 1 + i + 0 ≤ m by omega)))
      have hres := hdir (1, 0) (fun s => Dxy i 0 (H s)) hG_sm (hH_Dcont i 0 (by omega)) (hfd_c i 0 (by omega)) p
      simpa only [partialX, Dxy_succ_zero] using hres
  | succ j ihj =>
    intro hij p
    have heq : Dxy i j (fun q => ∫ s in a..b, H s q) = fun q => ∫ s in a..b, Dxy i j (H s) q :=
      funext fun q => ihj i (by omega) q
    rw [Dxy_succ_right, heq]
    have hG_sm : ∀ s ∈ Icc a b, ContDiff ℝ 1 (Dxy i j (H s)) := fun s hs =>
      contDiff_Dxy i j 1 ((hH_sm s hs).of_le (by exact_mod_cast (show 1 + i + j ≤ m by omega)))
    have hres := hdir (0, 1) (fun s => Dxy i j (H s)) hG_sm (hH_Dcont i j (by omega)) (hfd_c i j (by omega)) p
    simpa only [partialY, Dxy_succ_right] using hres

/-- **Exact `∂_t`–`Dxy i j` commutation** for any classical PDE `∂_t u = ut` on `[t₁, t₂]`:
requires ONLY `u s ∈ C^m`, `ut s ∈ C^m`, and joint continuity of `Dxy p q (ut ·)` for `p + q ≤ m`! -/
theorem hasDerivWithinAt_Dxy_of_pde {t₁ t₂ : ℝ} (ht12 : t₁ < t₂) {m : ℕ}
    {u ut : ℝ → ℝ × ℝ → ℝ}
    (hu_sm : ∀ s ∈ Icc t₁ t₂, ContDiff ℝ m (u s))
    (hut_sm : ∀ s ∈ Icc t₁ t₂, ContDiff ℝ m (ut s))
    (hut_Dcont : ∀ p q, p + q ≤ m → ContinuousOn (fun x : ℝ × (ℝ × ℝ) => Dxy p q (ut x.1) x.2) (Icc t₁ t₂ ×ˢ univ))
    (hpde : ∀ s ∈ Icc t₁ t₂, ∀ z : ℝ × ℝ, HasDerivWithinAt (fun σ => u σ z) (ut s z) (Icc t₁ t₂) s)
    {i j : ℕ} (hij : i + j ≤ m) :
    ∀ s ∈ Icc t₁ t₂, ∀ z : ℝ × ℝ,
      HasDerivWithinAt (fun σ => Dxy i j (u σ) z) (Dxy i j (ut s) z) (Icc t₁ t₂) s := by
  have hut_c0 : ContinuousOn (fun q : ℝ × (ℝ × ℝ) => ut q.1 q.2) (Icc t₁ t₂ ×ˢ univ) :=
    (hut_Dcont 0 0 (Nat.zero_le _)).congr fun q _ => by simp [Dxy_zero_zero]
  have hftc : ∀ t ∈ Icc t₁ t₂, ∀ z : ℝ × ℝ, u t z = u t₁ z + ∫ σ in t₁..t, ut σ z := by
    intro t ht z
    rcases eq_or_lt_of_le ht.1 with rfl | hlt
    · simp
    · have hsub : Icc t₁ t ⊆ Icc t₁ t₂ := Icc_subset_Icc_right ht.2
      have hcont : ContinuousOn (fun σ => u σ z) (Icc t₁ t) := fun σ hσ =>
        ((hpde σ (hsub hσ) z).continuousWithinAt).mono hsub
      have hderiv : ∀ σ ∈ Ioo t₁ t, HasDerivAt (fun τ => u τ z) (ut σ z) σ := fun σ hσ =>
        (hpde σ (hsub ⟨hσ.1.le, hσ.2.le⟩) z).hasDerivAt
          (Icc_mem_nhds hσ.1 (lt_of_lt_of_le hσ.2 ht.2))
      have hint : IntervalIntegrable (fun σ => ut σ z) volume t₁ t :=
        ((hut_c0.comp (continuousOn_id.prodMk continuousOn_const) (fun σ hσ => ⟨hsub hσ, mem_univ _⟩)).intervalIntegrable_of_Icc ht.1)
      have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 hcont hderiv hint
      linarith
  have hDxy_ftc : ∀ t ∈ Icc t₁ t₂, ∀ z : ℝ × ℝ,
      Dxy i j (u t) z = Dxy i j (u t₁) z + ∫ σ in t₁..t, Dxy i j (ut σ) z := by
    intro t ht z
    have hsub : Icc t₁ t ⊆ Icc t₁ t₂ := Icc_subset_Icc_right ht.2
    have heq_fn : u t = fun q => u t₁ q + ∫ σ in t₁..t, ut σ q := funext fun q => hftc t ht q
    have hint_sm : ContDiff ℝ m (fun q => ∫ σ in t₁..t, ut σ q) := by
      have heq_int : (fun q => ∫ σ in t₁..t, ut σ q) = fun q => u t q - u t₁ q :=
        funext fun q => by have := hftc t ht q; linarith
      rw [heq_int]
      exact (hu_sm t ht).sub (hu_sm t₁ ⟨le_rfl, ht12.le⟩)
    rw [heq_fn, congr_fun (Dxy_add i j ((hu_sm t₁ ⟨le_rfl, ht12.le⟩).of_le (by exact_mod_cast hij))
        (hint_sm.of_le (by exact_mod_cast hij))) z,
      Dxy_intervalIntegral_local ht.1 (fun σ hσ => hut_sm σ (hsub hσ))
        (fun p q hpq => (hut_Dcont p q hpq).mono (Set.prod_mono hsub Subset.rfl)) i j hij z]
  have hDut_c : ContinuousOn (fun q : ℝ × (ℝ × ℝ) => Dxy i j (ut q.1) q.2) (Icc t₁ t₂ ×ˢ univ) :=
    hut_Dcont i j hij
  intro s hs z
  have hfz : ContinuousOn (fun σ => Dxy i j (ut σ) z) (Icc t₁ t₂) :=
    hDut_c.comp (continuousOn_id.prodMk continuousOn_const) (fun σ hσ => ⟨hσ, mem_univ _⟩)
  have hint_s : IntervalIntegrable (fun σ => Dxy i j (ut σ) z) volume t₁ s :=
    (hfz.mono (Icc_subset_Icc_right hs.2)).intervalIntegrable_of_Icc hs.1
  have hint_d : HasDerivWithinAt (fun t => ∫ σ in t₁..t, Dxy i j (ut σ) z) (Dxy i j (ut s) z) (Icc t₁ t₂) s := by
    let g : ℝ → ℝ := fun σ => Dxy i j (ut (max t₁ (min t₂ σ))) z
    have hclamp_mem : ∀ σ : ℝ, max t₁ (min t₂ σ) ∈ Icc t₁ t₂ := fun σ =>
      ⟨le_max_left _ _, max_le ht12.le (min_le_left _ _)⟩
    have hclamp_eq : ∀ σ ∈ Icc t₁ t₂, max t₁ (min t₂ σ) = σ := fun σ hσ => by
      rw [min_eq_right hσ.2, max_eq_right hσ.1]
    have hg_cont : Continuous g :=
      hfz.comp_continuous (continuous_const.max (continuous_const.min continuous_id)) hclamp_mem
    have hderiv_g : HasDerivAt (fun t => ∫ σ in t₁..t, g σ) (g s) s :=
      intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable _ _)
        hg_cont.stronglyMeasurable.stronglyMeasurableAtFilter hg_cont.continuousAt
    have hcongr_int : ∀ t ∈ Icc t₁ t₂, ∫ σ in t₁..t, Dxy i j (ut σ) z = ∫ σ in t₁..t, g σ := fun t ht =>
      intervalIntegral.integral_congr fun σ hσ => by
        rw [Set.uIcc_of_le ht.1] at hσ
        dsimp only [g]; rw [hclamp_eq σ ⟨hσ.1, hσ.2.trans ht.2⟩]
    have hgs : g s = Dxy i j (ut s) z := by dsimp only [g]; rw [hclamp_eq s hs]
    rw [← hgs]
    exact hderiv_g.hasDerivWithinAt.congr hcongr_int (hcongr_int s hs)
  have hadd := (hasDerivWithinAt_const s (Icc t₁ t₂) (Dxy i j (u t₁) z)).add hint_d
  rw [zero_add] at hadd
  exact hadd.congr (fun t ht => hDxy_ftc t ht z) (hDxy_ftc s hs z)

/-! ### Part 2: Exact `Dxy i j` Commutator Identities -/

private lemma Dxy_lin_coord (a b : ℕ) (c₁ c₂ : ℝ) (z : ℝ × ℝ) :
    Dxy a b (fun w : ℝ × ℝ => c₁ * w.1 + c₂ * w.2) z =
      if a = 0 ∧ b = 0 then c₁ * z.1 + c₂ * z.2
      else if a = 1 ∧ b = 0 then c₁
      else if a = 0 ∧ b = 1 then c₂
      else 0 := by
  let f : ℝ × ℝ → ℝ := fun w => c₁ * w.1 + c₂ * w.2
  have hfd_f : ∀ w, fderiv ℝ f w = c₁ • ContinuousLinearMap.fst ℝ ℝ ℝ + c₂ • ContinuousLinearMap.snd ℝ ℝ ℝ := by
    intro w
    have h1 : HasFDerivAt (fun q : ℝ × ℝ => c₁ * q.1) (c₁ • ContinuousLinearMap.fst ℝ ℝ ℝ) w := by
      simpa using ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := w)).const_mul c₁
    have h2 : HasFDerivAt (fun q : ℝ × ℝ => c₂ * q.2) (c₂ • ContinuousLinearMap.snd ℝ ℝ ℝ) w := by
      simpa using ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := w)).const_mul c₂
    exact (h1.add h2).fderiv
  have hpx : partialX f = fun _ => c₁ := funext fun w => by
    simp [partialX, hfd_f w]
  have hpy : partialY f = fun _ => c₂ := funext fun w => by
    simp [partialY, hfd_f w]
  change Dxy a b f z = _
  match a, b with
  | 0, 0 => simp [Dxy_zero_zero, f]
  | 1, 0 => simp [Dxy_succ_zero, Dxy_zero_zero, hpx]
  | 0, 1 => simp [Dxy_succ_right, Dxy_zero_zero, hpy]
  | a + 2, 0 =>
    have hstep1 : Dxy 1 0 f = fun _ => c₁ := funext fun w => by simp [Dxy_succ_zero, Dxy_zero_zero, hpx]
    have h2 : Dxy 2 0 f = fun _ => 0 := funext fun w => by
      rw [Dxy_succ_zero, hstep1]; simp [partialX, fderiv_const_apply]
    have hall : ∀ n w, Dxy (n + 2) 0 f w = 0 := by
      intro n; induction n with
      | zero => intro w; exact congr_fun h2 w
      | succ n ihn =>
        intro w; rw [Dxy_succ_zero]
        have heq : Dxy (n + 2) 0 f = fun _ => 0 := funext ihn
        rw [heq]; simp [partialX, fderiv_const_apply]
    rw [hall a z]; simp
  | a + 1, b + 1 =>
    have hbase : Dxy (a + 1) 0 f = fun _ => (if a = 0 then c₁ else 0) := funext fun w => by
      cases a with
      | zero => simp [Dxy_succ_zero, Dxy_zero_zero, hpx]
      | succ a' =>
        have hstep1 : Dxy 1 0 f = fun _ => c₁ := funext fun q => by simp [Dxy_succ_zero, Dxy_zero_zero, hpx]
        have h2 : Dxy 2 0 f = fun _ => 0 := funext fun q => by
          rw [Dxy_succ_zero, hstep1]; simp [partialX, fderiv_const_apply]
        have hall : ∀ n q, Dxy (n + 2) 0 f q = 0 := by
          intro n; induction n with
          | zero => intro q; exact congr_fun h2 q
          | succ n ihn =>
            intro q; rw [Dxy_succ_zero]
            have heq : Dxy (n + 2) 0 f = fun _ => 0 := funext ihn
            rw [heq]; simp [partialX, fderiv_const_apply]
        rw [hall a' w]; simp
    have h1 : Dxy (a + 1) 1 f = fun _ => 0 := funext fun w => by
      rw [Dxy_succ_right, hbase]; simp [partialY, fderiv_const_apply]
    have hall : ∀ n w, Dxy (a + 1) (n + 1) f w = 0 := by
      intro n; induction n with
      | zero => intro w; exact congr_fun h1 w
      | succ n ihn =>
        intro w; rw [Dxy_succ_right]
        have heq : Dxy (a + 1) (n + 1) f = fun _ => 0 := funext ihn
        rw [heq]; simp [partialY, fderiv_const_apply]
    rw [hall b z]; simp
  | 0, b + 2 =>
    have h1 : Dxy 0 1 f = fun _ => c₂ := funext fun w => by simp [Dxy_succ_right, Dxy_zero_zero, hpy]
    have h2 : Dxy 0 2 f = fun _ => 0 := funext fun w => by
      rw [Dxy_succ_right, h1]; simp [partialY, fderiv_const_apply]
    have hall : ∀ n w, Dxy 0 (n + 2) f w = 0 := by
      intro n; induction n with
      | zero => intro w; exact congr_fun h2 w
      | succ n ihn =>
        intro w; rw [Dxy_succ_right]
        have heq : Dxy 0 (n + 2) f = fun _ => 0 := funext ihn
        rw [heq]; simp [partialY, fderiv_const_apply]
    rw [hall b z]; simp

/-- Helper: `Dxy a b (partialX u) z = Dxy (a + 1) b u z` and `Dxy a b (partialY u) z = Dxy a (b + 1) u z`! -/
lemma Dxy_partialX_eq (a b : ℕ) {u : ℝ × ℝ → ℝ} (hu : ContDiff ℝ (a + b + 1 : ℕ) u) (z : ℝ × ℝ) :
    Dxy a b (partialX u) z = Dxy (a + 1) b u z := by
  induction b generalizing z with
  | zero =>
    induction a generalizing z with
    | zero => simp [Dxy_zero_zero, Dxy_succ_zero]
    | succ a iha =>
      rw [Dxy_succ_zero, Dxy_succ_zero]
      have heq : Dxy a 0 (partialX u) = Dxy (a + 1) 0 u := funext fun w =>
        iha (hu.of_le (by exact_mod_cast (show a + 0 + 1 ≤ a + 1 + 0 + 1 by omega))) w
      rw [heq]
  | succ b ihb =>
    rw [Dxy_succ_right, Dxy_succ_right]
    have heq : Dxy a b (partialX u) = Dxy (a + 1) b u := funext fun w =>
      ihb (hu.of_le (by exact_mod_cast (show a + b + 1 ≤ a + (b + 1) + 1 by omega))) w
    rw [heq]

lemma Dxy_partialY_eq (a b : ℕ) {u : ℝ × ℝ → ℝ} (hu : ContDiff ℝ (a + b + 1 : ℕ) u) (z : ℝ × ℝ) :
    Dxy a b (partialY u) z = Dxy a (b + 1) u z := by
  induction b generalizing z with
  | zero =>
    induction a generalizing z with
    | zero => simp [Dxy_zero_zero, Dxy_succ_right]
    | succ a iha =>
      rw [Dxy_succ_zero]
      have heq : Dxy a 0 (partialY u) = Dxy a 1 u := funext fun w =>
        iha (hu.of_le (by exact_mod_cast (show a + 0 + 1 ≤ a + 1 + 0 + 1 by omega))) w
      rw [heq, congr_fun (partialX_Dxy a 1 (hu.of_le (by exact_mod_cast (show a + 1 + 1 ≤ a + 1 + 0 + 1 by omega)))) z]
  | succ b ihb =>
    rw [Dxy_succ_right, Dxy_succ_right]
    have heq : Dxy a b (partialY u) = Dxy a (b + 1) u := funext fun w =>
      ihb (hu.of_le (by exact_mod_cast (show a + b + 1 ≤ a + (b + 1) + 1 by omega))) w
    rw [heq]

/-- Exact commutator of `Dxy i j` with the affine shear `(2 χ X + b_* Y) ∂_X u`! -/
lemma Dxy_affine_shear (i j : ℕ) (χ bS : ℝ) {u : ℝ × ℝ → ℝ}
    (hu : ContDiff ℝ (i + j + 1 : ℕ) u) (z : ℝ × ℝ) :
    Dxy i j (fun w => (2 * χ * w.1 + bS * w.2) * partialX u w) z =
      (2 * χ * z.1 + bS * z.2) * partialX (Dxy i j u) z +
      (2 * (i : ℝ) * χ) * Dxy i j u z +
      (if j = 0 then 0 else (j : ℝ) * bS * Dxy (i + 1) (j - 1) u z) := by
  have hlin_sm : ContDiff ℝ (i + j : ℕ) (fun w : ℝ × ℝ => 2 * χ * w.1 + bS * w.2) :=
    (contDiff_const.mul contDiff_fst).add (contDiff_const.mul contDiff_snd)
  have hpx_sm : ContDiff ℝ (i + j : ℕ) (partialX u) :=
    contDiff_partialX (n := i + j) (hu.of_le (by exact_mod_cast (show i + j + 1 ≤ i + j + 1 by omega)))
  rw [Dxy_mul i j hlin_sm hpx_sm z]
  have hDxy_px : ∀ a b, a + b ≤ i + j → Dxy a b (partialX u) z = Dxy (a + 1) b u z := fun a b hab =>
    Dxy_partialX_eq a b (hu.of_le (by exact_mod_cast (show a + b + 1 ≤ i + j + 1 by omega))) z
  have hsum_term : ∀ p ∈ Finset.range (i + 1), ∀ q ∈ Finset.range (j + 1),
      (Nat.choose i p : ℝ) * (Nat.choose j q : ℝ) *
        Dxy p q (fun w => 2 * χ * w.1 + bS * w.2) z * Dxy (i - p) (j - q) (partialX u) z =
      (if p = 0 ∧ q = 0 then (2 * χ * z.1 + bS * z.2) * partialX (Dxy i j u) z
       else if p = 1 ∧ q = 0 then (2 * (i : ℝ) * χ) * Dxy i j u z
       else if p = 0 ∧ q = 1 then (j : ℝ) * bS * Dxy (i + 1) (j - 1) u z
       else 0) := by
    intro p hp q hq
    have hp_le : p ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
    have hq_le : q ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
    rw [Dxy_lin_coord p q (2 * χ) bS z]
    by_cases h00 : p = 0 ∧ q = 0
    · rcases h00 with ⟨rfl, rfl⟩
      simp only [true_and, ite_true, Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero]
      rw [hDxy_px i j le_rfl, ← congr_fun (partialX_Dxy i j hu) z]
    · simp only [h00, ite_false]
      by_cases h10 : p = 1 ∧ q = 0
      · rcases h10 with ⟨rfl, rfl⟩
        simp only [true_and, ite_true, Nat.choose_one_right, Nat.choose_zero_right, Nat.cast_one, mul_one, Nat.sub_zero]
        rw [hDxy_px (i - 1) j (by omega), Nat.sub_add_cancel hp_le]; ring
      · simp only [h10, ite_false]
        by_cases h01 : p = 0 ∧ q = 1
        · rcases h01 with ⟨rfl, rfl⟩
          simp only [true_and, ite_true, Nat.choose_zero_right, Nat.choose_one_right, Nat.cast_one, one_mul, Nat.sub_zero]
          rw [hDxy_px i (j - 1) (by omega)]
        · simp [h01]
  rw [Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun q hq => hsum_term p hp q hq]
  rw [Finset.sum_range_succ']
  have hinner0 : ∑ q ∈ Finset.range (j + 1),
      (if (0 = 0 ∧ q = 0) then (2 * χ * z.1 + bS * z.2) * partialX (Dxy i j u) z
       else if (0 = 1 ∧ q = 0) then (2 * (i : ℝ) * χ) * Dxy i j u z
       else if (0 = 0 ∧ q = 1) then (j : ℝ) * bS * Dxy (i + 1) (j - 1) u z
       else 0) =
      (2 * χ * z.1 + bS * z.2) * partialX (Dxy i j u) z +
      (if j = 0 then 0 else (j : ℝ) * bS * Dxy (i + 1) (j - 1) u z) := by
    rw [Finset.sum_range_succ']
    simp only [true_and, ite_true, Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, zero_ne_one, false_and]
    cases j with
    | zero => simp
    | succ j' =>
      rw [Finset.sum_range_succ']
      have hrest : ∑ x ∈ Finset.range j',
          (if (x + 1 + 1 = 1) then ((j' + 1 : ℕ) : ℝ) * bS * Dxy (i + 1) (j' + 1 - 1) u z else 0) = 0 :=
        Finset.sum_eq_zero fun x _ => ite_eq_right_iff.mpr fun h => by omega
      simp only [zero_add, ite_true, Nat.succ_ne_zero, ite_false]
      rw [hrest]; ring
  have houter : ∑ p ∈ Finset.range i, ∑ q ∈ Finset.range (j + 1),
      (if (p + 1 = 0 ∧ q = 0) then (2 * χ * z.1 + bS * z.2) * partialX (Dxy i j u) z
       else if (p + 1 = 1 ∧ q = 0) then (2 * (i : ℝ) * χ) * Dxy i j u z
       else if (p + 1 = 0 ∧ q = 1) then (j : ℝ) * bS * Dxy (i + 1) (j - 1) u z
       else 0) = (2 * (i : ℝ) * χ) * Dxy i j u z := by
    cases i with
    | zero => simp
    | succ i' =>
      rw [Finset.sum_range_succ']
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, false_and, ite_false, zero_add, true_and]
      have htail : ∑ p ∈ Finset.range i', ∑ q ∈ Finset.range (j + 1),
          (if p + 1 + 1 = 1 ∧ q = 0 then (2 * ((i' + 1 : ℕ) : ℝ) * χ) * Dxy (i' + 1) j u z else 0) = 0 := by
        refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ => ?_
        have hne : ¬ (p + 1 + 1 = 1 ∧ q = 0) := by omega
        simp only [hne, ite_false]
      rw [htail, zero_add, Finset.sum_range_succ']
      simp only [ite_true, Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, Finset.sum_const_zero, zero_add]
  rw [hinner0, houter]; ring

/-- Exact Leibniz / commutator expansion of `Dxy i j (fun w => fderiv ℝ u w (V w))`! -/
lemma Dxy_transport_comm (i j : ℕ) {V : ℝ × ℝ → ℝ × ℝ} {u : ℝ × ℝ → ℝ}
    (hV : ContDiff ℝ (i + j : ℕ) V) (hu : ContDiff ℝ (i + j + 1 : ℕ) u) (z : ℝ × ℝ) :
    Dxy i j (fun w => fderiv ℝ u w (V w)) z =
      fderiv ℝ (Dxy i j u) z (V z) +
      ∑ p ∈ Finset.range (i + 1), ∑ q ∈ Finset.range (j + 1),
        if p = 0 ∧ q = 0 then 0
        else (Nat.choose i p : ℝ) * (Nat.choose j q : ℝ) *
          (Dxy p q (fun w => (V w).1) z * Dxy (i - p + 1) (j - q) u z +
           Dxy p q (fun w => (V w).2) z * Dxy (i - p) (j - q + 1) u z) := by
  have heq : (fun w => fderiv ℝ u w (V w)) = fun w => (V w).1 * partialX u w + (V w).2 * partialY u w := by
    funext w
    have hV_split : V w = (V w).1 • ((1 : ℝ), (0 : ℝ)) + (V w).2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    conv_lhs => rw [hV_split]
    simp only [map_add, map_smul, smul_eq_mul, partialX, partialY]
  have hV1_sm : ContDiff ℝ (i + j : ℕ) (fun w => (V w).1) := contDiff_fst.comp hV
  have hV2_sm : ContDiff ℝ (i + j : ℕ) (fun w => (V w).2) := contDiff_snd.comp hV
  have hpx_sm : ContDiff ℝ (i + j : ℕ) (partialX u) := contDiff_partialX (n := i + j) hu
  have hpy_sm : ContDiff ℝ (i + j : ℕ) (partialY u) := contDiff_partialY (n := i + j) hu
  rw [heq, congr_fun (Dxy_add i j (hV1_sm.mul hpx_sm) (hV2_sm.mul hpy_sm)) z,
    Dxy_mul i j hV1_sm hpx_sm z, Dxy_mul i j hV2_sm hpy_sm z]
  -- Combine the two double sums into one double sum!
  have hcomb : (∑ p ∈ Finset.range (i + 1), ∑ q ∈ Finset.range (j + 1),
        (Nat.choose i p : ℝ) * (Nat.choose j q : ℝ) *
          Dxy p q (fun w => (V w).1) z * Dxy (i - p) (j - q) (partialX u) z) +
      (∑ p ∈ Finset.range (i + 1), ∑ q ∈ Finset.range (j + 1),
        (Nat.choose i p : ℝ) * (Nat.choose j q : ℝ) *
          Dxy p q (fun w => (V w).2) z * Dxy (i - p) (j - q) (partialY u) z) =
      ∑ p ∈ Finset.range (i + 1), ∑ q ∈ Finset.range (j + 1),
        (Nat.choose i p : ℝ) * (Nat.choose j q : ℝ) *
          (Dxy p q (fun w => (V w).1) z * Dxy (i - p + 1) (j - q) u z +
           Dxy p q (fun w => (V w).2) z * Dxy (i - p) (j - q + 1) u z) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q hq => ?_
    have hp_le : p ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
    have hq_le : q ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
    have hu' : ContDiff ℝ ((i - p) + (j - q) + 1 : ℕ) u :=
      hu.of_le (by exact_mod_cast (show (i - p) + (j - q) + 1 ≤ i + j + 1 by omega))
    rw [Dxy_partialX_eq (i - p) (j - q) hu' z, Dxy_partialY_eq (i - p) (j - q) hu' z]; ring
  rw [hcomb]
  -- Peel off `(p, q) = (0, 0)`!
  have h00 : fderiv ℝ (Dxy i j u) z (V z) =
      (Nat.choose i 0 : ℝ) * (Nat.choose j 0 : ℝ) *
        (Dxy 0 0 (fun w => (V w).1) z * Dxy (i - 0 + 1) (j - 0) u z +
         Dxy 0 0 (fun w => (V w).2) z * Dxy (i - 0) (j - 0 + 1) u z) := by
    have hV_split : V z = (V z).1 • ((1 : ℝ), (0 : ℝ)) + (V z).2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    conv_lhs => rw [hV_split]
    simp only [map_add, map_smul, smul_eq_mul, Nat.choose_zero_right, Nat.cast_one, one_mul,
      Dxy_zero_zero, Nat.sub_zero]
    rw [← congr_fun (partialX_Dxy i j hu) z, Dxy_succ_right]; rfl
  let F : ℕ → ℕ → ℝ := fun p q =>
    (Nat.choose i p : ℝ) * (Nat.choose j q : ℝ) *
      (Dxy p q (fun w => (V w).1) z * Dxy (i - p + 1) (j - q) u z +
       Dxy p q (fun w => (V w).2) z * Dxy (i - p) (j - q + 1) u z)
  change ∑ p ∈ Finset.range (i + 1), ∑ q ∈ Finset.range (j + 1), F p q =
    fderiv ℝ (Dxy i j u) z (V z) +
    ∑ p ∈ Finset.range (i + 1), ∑ q ∈ Finset.range (j + 1), if p = 0 ∧ q = 0 then 0 else F p q
  rw [finset_double_sum_split_zero i j F]
  dsimp only [F]; rw [← h00]

/-! ### Part 3: Weighted Anisotropic Energy Norm `(e:scalarnorm)` & Equivalence with `HkPlaneLe` -/

/-- Continuity of the running-max weight `weightC0 lv F t0` on `Icc 0 t0`! -/
lemma weightC0_continuousOn {K : OldConsts} {τ_p : ℝ} {lv : Level} {M F : ℝ → Mat2} {b0 : ℝ → ℝ}
    (hold : OldHyp K τ_p lv M F b0) {t0 : ℝ} (ht0 : t0 ∈ Icc 0 lv.T) :
    ContinuousOn (SQG.FinishAux.weightC0 lv F t0) (Icc 0 t0) := by
  have hA_c : ContinuousOn (SQG.FinishAux.weightA F t0) (Icc 0 t0) :=
    SQG.FinishAux.weightA_continuousOn hold ht0
  have hA_uc : UniformContinuousOn (SQG.FinishAux.weightA F t0) (Icc 0 t0) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hA_c
  unfold SQG.FinishAux.weightC0
  refine continuousOn_const.mul ?_
  let S : ℝ → ℝ := fun t => sSup (SQG.FinishAux.weightA F t0 '' Icc 0 t)
  have hbdd : ∀ t ∈ Icc 0 t0, BddAbove (SQG.FinishAux.weightA F t0 '' Icc 0 t) ∧
      (SQG.FinishAux.weightA F t0 '' Icc 0 t).Nonempty := fun t ht =>
    ⟨⟨1, by rintro _ ⟨s, hs, rfl⟩; exact (SQG.FinishAux.weightA_bounds hold ht0 ⟨hs.1, hs.2.trans ht.2⟩).2⟩,
      ⟨_, ⟨t, ⟨ht.1, le_rfl⟩, rfl⟩⟩⟩
  have hS_mono : MonotoneOn S (Icc 0 t0) := fun t₁ ht₁ t₂ ht₂ hle =>
    csSup_le_csSup (hbdd t₂ ht₂).1 (hbdd t₁ ht₁).2 (Set.image_mono (Icc_subset_Icc_right hle))
  rw [Metric.continuousOn_iff]
  intro t ht ε hε
  obtain ⟨δ, hδ, hclose⟩ := Metric.uniformContinuousOn_iff.mp hA_uc (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, fun s hs hdist => ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  -- For any `a ≤ b` in `Icc 0 t0` with `b - a < δ`, `0 ≤ S b - S a ≤ ε / 2`!
  have hdiff : ∀ a ∈ Icc 0 t0, ∀ b ∈ Icc 0 t0, a ≤ b → b - a < δ → 0 ≤ S b - S a ∧ S b - S a ≤ ε / 2 := by
    intro a ha b hb hab hba
    refine ⟨sub_nonneg.mpr (hS_mono ha hb hab), sub_le_iff_le_add'.mpr ?_⟩
    refine csSup_le (hbdd b hb).2 ?_
    rintro _ ⟨u, hu, rfl⟩
    by_cases hua : u ≤ a
    · exact (le_csSup (hbdd a ha).1 ⟨u, ⟨hu.1, hua⟩, rfl⟩).trans (by linarith)
    · push Not at hua
      have hu_mem : u ∈ Icc 0 t0 := ⟨hu.1, hu.2.trans hb.2⟩
      have hdu : dist u a < δ := by rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith [hu.2]
      have hc := hclose u hu_mem a ha hdu
      rw [Real.dist_eq] at hc
      have hAa_le : SQG.FinishAux.weightA F t0 a ≤ S a := le_csSup (hbdd a ha).1 ⟨a, ⟨ha.1, le_rfl⟩, rfl⟩
      linarith [(abs_lt.mp hc).2]
  rcases le_total s t with hle | hle
  · have hts : t - s < δ := by rwa [abs_of_nonpos (by linarith), neg_sub] at hdist
    have h1 := hdiff s hs t ht hle hts
    change |S s - S t| < ε
    rw [abs_sub_comm (S s) (S t), abs_of_nonneg h1.1]; linarith [h1.2]
  · have hst : s - t < δ := by rwa [abs_of_nonneg (by linarith)] at hdist
    have h1 := hdiff t ht s hs hle hst
    change |S s - S t| < ε
    rw [abs_of_nonneg h1.1]; linarith [h1.2]

/-- Squared anisotropic weighted `H^m` norm (`sqg.tex` `(e:scalarnorm)`):
`∑_{i+j ≤ m} (g(s)⁻² A(s)^{2i} C₀(s)^{2j}) ∫ (Dxy i j v z)²`. -/
def scalarEnergySq (lv : Level) (F : ℝ → Mat2) (t0 : ℝ) (m : ℕ) (s : ℝ) (v : ℝ × ℝ → ℝ) : ℝ :=
  ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m + 1 - i),
    ((Frame.g F s ^ 2)⁻¹ * (SQG.FinishAux.weightA F t0 s ^ i) ^ 2 *
      (SQG.FinishAux.weightC0 lv F t0 s ^ j) ^ 2) *
      ∫ z : ℝ × ℝ, (Dxy i j v z) ^ 2

/-- Anisotropic weighted `H^m` norm `N(s) = √(scalarEnergySq lv F t0 m s v)`. -/
def scalarEnergy (lv : Level) (F : ℝ → Mat2) (t0 : ℝ) (m : ℕ) (s : ℝ) (v : ℝ × ℝ → ℝ) : ℝ :=
  √(scalarEnergySq lv F t0 m s v)

lemma scalarEnergySq_nonneg (lv : Level) (F : ℝ → Mat2) (t0 : ℝ) (m : ℕ) (s : ℝ) (v : ℝ × ℝ → ℝ) :
    0 ≤ scalarEnergySq lv F t0 m s v := by
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
  exact mul_nonneg (mul_nonneg (mul_nonneg (inv_nonneg.mpr (sq_nonneg _)) (sq_nonneg _)) (sq_nonneg _))
    (integral_nonneg fun _ => sq_nonneg _)

lemma scalarEnergy_nonneg (lv : Level) (F : ℝ → Mat2) (t0 : ℝ) (m : ℕ) (s : ℝ) (v : ℝ × ℝ → ℝ) :
    0 ≤ scalarEnergy lv F t0 m s v := Real.sqrt_nonneg _

lemma scalarEnergy_sq (lv : Level) (F : ℝ → Mat2) (t0 : ℝ) (m : ℕ) (s : ℝ) (v : ℝ × ℝ → ℝ) :
    scalarEnergy lv F t0 m s v ^ 2 = scalarEnergySq lv F t0 m s v :=
  Real.sq_sqrt (scalarEnergySq_nonneg lv F t0 m s v)

/-- Single weighted term bound: for `i + j ≤ m`,
`(g(s)⁻² A(s)^{2i} C₀(s)^{2j}) ∫ (Dxy i j v)² ≤ scalarEnergySq lv F t0 m s v`! -/
lemma term_le_scalarEnergySq (lv : Level) (F : ℝ → Mat2) (t0 : ℝ) {m i j : ℕ} (hij : i + j ≤ m)
    (s : ℝ) (v : ℝ × ℝ → ℝ) :
    ((Frame.g F s ^ 2)⁻¹ * (SQG.FinishAux.weightA F t0 s ^ i) ^ 2 *
      (SQG.FinishAux.weightC0 lv F t0 s ^ j) ^ 2) * ∫ z : ℝ × ℝ, (Dxy i j v z) ^ 2 ≤
      scalarEnergySq lv F t0 m s v := by
  have hi : i ∈ Finset.range (m + 1) := Finset.mem_range.mpr (by omega)
  have hj : j ∈ Finset.range (m + 1 - i) := Finset.mem_range.mpr (by omega)
  have hinner : ((Frame.g F s ^ 2)⁻¹ * (SQG.FinishAux.weightA F t0 s ^ i) ^ 2 *
        (SQG.FinishAux.weightC0 lv F t0 s ^ j) ^ 2) * ∫ z : ℝ × ℝ, (Dxy i j v z) ^ 2 ≤
      ∑ j' ∈ Finset.range (m + 1 - i),
        ((Frame.g F s ^ 2)⁻¹ * (SQG.FinishAux.weightA F t0 s ^ i) ^ 2 *
          (SQG.FinishAux.weightC0 lv F t0 s ^ j') ^ 2) * ∫ z : ℝ × ℝ, (Dxy i j' v z) ^ 2 :=
    Finset.single_le_sum (f := fun j' => ((Frame.g F s ^ 2)⁻¹ * (SQG.FinishAux.weightA F t0 s ^ i) ^ 2 *
          (SQG.FinishAux.weightC0 lv F t0 s ^ j') ^ 2) * ∫ z : ℝ × ℝ, (Dxy i j' v z) ^ 2) (fun j' _ =>
      mul_nonneg (mul_nonneg (mul_nonneg (inv_nonneg.mpr (sq_nonneg _)) (sq_nonneg _)) (sq_nonneg _))
        (integral_nonneg fun _ => sq_nonneg _)) hj
  exact hinner.trans (Finset.single_le_sum (f := fun i' => ∑ j' ∈ Finset.range (m + 1 - i'),
      ((Frame.g F s ^ 2)⁻¹ * (SQG.FinishAux.weightA F t0 s ^ i') ^ 2 *
        (SQG.FinishAux.weightC0 lv F t0 s ^ j') ^ 2) * ∫ z : ℝ × ℝ, (Dxy i' j' v z) ^ 2) (fun i' _ =>
    Finset.sum_nonneg fun j' _ =>
      mul_nonneg (mul_nonneg (mul_nonneg (inv_nonneg.mpr (sq_nonneg _)) (sq_nonneg _)) (sq_nonneg _))
        (integral_nonneg fun _ => sq_nonneg _)) hi)

/-- Lower and upper bounds on `Frame.g F s` for `s ∈ Icc 0 t0`:
`lv.L⁻¹ ≤ Frame.g F s ≤ lv.L * exp (|K.C| * lv.l)`. -/
lemma frame_g_bounds {K : OldConsts} {τ_p : ℝ} {lv : Level} {M F : ℝ → Mat2} {b0 : ℝ → ℝ}
    (hold : OldHyp K τ_p lv M F b0) (hL1 : 1 ≤ lv.L) (hl0 : 0 ≤ lv.l)
    {t0 : ℝ} (ht0 : t0 ∈ Icc 0 lv.T) {s : ℝ} (hs : s ∈ Icc 0 t0) :
    lv.L⁻¹ ≤ Frame.g F s ∧ Frame.g F s ≤ lv.L * exp (|K.C| * lv.l) := by
  have hLpos : 0 < lv.L := lt_of_lt_of_le one_pos hL1
  have hgs_pos : 0 < Frame.g F s := hold.flow.g_pos hold.trace ⟨hs.1, hs.2.trans ht0.2⟩
  have hR_pos : 0 < lv.R F := hold.flow.g_pos hold.trace ⟨ht0.1.trans ht0.2, le_rfl⟩
  have hlo : lv.L⁻¹ ≤ Frame.g F s := by
    have hrat := hold.ratio 0 s le_rfl hs.1 (hs.2.trans ht0.2)
    have hg0 : Frame.g F 0 = 1 := by simp [Frame.g, hold.flow.init]
    rw [hg0, one_div] at hrat
    exact (inv_le_comm₀ hgs_pos hLpos).mp hrat
  have hhi : Frame.g F s ≤ lv.L * exp (|K.C| * lv.l) := by
    have hrat := hold.ratio s lv.T hs.1 (hs.2.trans ht0.2) le_rfl
    have h1 : Frame.g F s ≤ lv.L * lv.R F := (div_le_iff₀ hR_pos).mp hrat
    have h2 : lv.R F ≤ exp (|K.C| * lv.l) :=
      hold.R_upper.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_abs_self K.C) hl0))
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hLpos.le)
  exact ⟨hlo, hhi⟩

/-- Converting `HkPlaneLe m v M_v` into an upper bound on `scalarEnergy lv F t0 m s v`! -/
lemma scalarEnergy_le_of_HkPlaneLe {K : OldConsts} {τ_p : ℝ} {lv : Level} {M F : ℝ → Mat2} {b0 : ℝ → ℝ}
    (hold : OldHyp K τ_p lv M F b0) (hQ1 : 1 ≤ lv.Q) (hL1 : 1 ≤ lv.L) (hl0 : 0 ≤ lv.l)
    {t0 M_v : ℝ} (ht0 : t0 ∈ Icc 0 lv.T) (hMv : 0 ≤ M_v) {s : ℝ} (hs : s ∈ Icc 0 t0)
    {m : ℕ} {v : ℝ × ℝ → ℝ} (hv : HkPlaneLe m v M_v) :
    scalarEnergy lv F t0 m s v ≤ ((m : ℝ) + 1) * lv.L * M_v := by
  have hLpos : 0 < lv.L := lt_of_lt_of_le one_pos hL1
  have hgs_pos : 0 < Frame.g F s := hold.flow.g_pos hold.trace ⟨hs.1, hs.2.trans ht0.2⟩
  have hg_lo : lv.L⁻¹ ≤ Frame.g F s := (frame_g_bounds hold hL1 hl0 ht0 hs).1
  have hinv_g2 : (Frame.g F s ^ 2)⁻¹ ≤ lv.L ^ 2 := by
    rw [← inv_pow]
    have h1 : (Frame.g F s)⁻¹ ≤ lv.L := (inv_le_comm₀ hLpos hgs_pos).mp hg_lo
    exact pow_le_pow_left₀ (inv_nonneg.mpr hgs_pos.le) h1 2
  have hsq : scalarEnergySq lv F t0 m s v ≤ (((m : ℝ) + 1) * lv.L * M_v) ^ 2 := by
    have hterm : ∀ i ∈ Finset.range (m + 1), ∀ j ∈ Finset.range (m + 1 - i),
        ((Frame.g F s ^ 2)⁻¹ * (SQG.FinishAux.weightA F t0 s ^ i) ^ 2 *
          (SQG.FinishAux.weightC0 lv F t0 s ^ j) ^ 2) * ∫ z : ℝ × ℝ, (Dxy i j v z) ^ 2 ≤
          lv.L ^ 2 * M_v ^ 2 := by
      intro i hi j hj
      have hi_le : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hij : i + j ≤ m := by have := Finset.mem_range.mp hj; omega
      have hW_le1 : SQG.FinishAux.weightA F t0 s ^ i * SQG.FinishAux.weightC0 lv F t0 s ^ j ≤ 1 :=
        (SQG.FinishAux.weight_conversion_bounds hold hQ1 hL1 hl0 ht0 hs hij).2
      have hW_nn : 0 ≤ SQG.FinishAux.weightA F t0 s ^ i * SQG.FinishAux.weightC0 lv F t0 s ^ j :=
        mul_nonneg (pow_nonneg (SQG.FinishAux.weightA_bounds hold ht0 hs).1.le i)
          (pow_nonneg ((SQG.FinishAux.weightC0_props hold hQ1 ht0).1 s hs).1.le j)
      have hW2 : (SQG.FinishAux.weightA F t0 s ^ i) ^ 2 * (SQG.FinishAux.weightC0 lv F t0 s ^ j) ^ 2 ≤ 1 := by
        rw [← mul_pow]; exact pow_le_one₀ hW_nn hW_le1
      have hcoeff : (Frame.g F s ^ 2)⁻¹ * (SQG.FinishAux.weightA F t0 s ^ i) ^ 2 *
          (SQG.FinishAux.weightC0 lv F t0 s ^ j) ^ 2 ≤ lv.L ^ 2 := by
        rw [mul_assoc]
        calc (Frame.g F s ^ 2)⁻¹ * ((SQG.FinishAux.weightA F t0 s ^ i) ^ 2 * (SQG.FinishAux.weightC0 lv F t0 s ^ j) ^ 2)
            ≤ lv.L ^ 2 * 1 := mul_le_mul hinv_g2 hW2 (by positivity) (sq_nonneg _)
          _ = lv.L ^ 2 := mul_one _
      have hint_D : ∫ z : ℝ × ℝ, (Dxy i j v z) ^ 2 ≤ M_v ^ 2 := by
        have hD_le : ∀ z, (Dxy i j v z) ^ 2 ≤ ‖iteratedFDeriv ℝ (i + j) v z‖ ^ 2 := fun z => by
          rw [← sq_abs (Dxy i j v z)]
          exact pow_le_pow_left₀ (abs_nonneg _) (abs_Dxy_le_norm_iteratedFDeriv i j (hv.1.of_le (by exact_mod_cast hij)) z) 2
        have hD_int : Integrable (fun z => (Dxy i j v z) ^ 2) volume :=
          ((hv.2 (i + j) hij).1).mono'
            ((contDiff_Dxy i j 0 (hv.1.of_le (by exact_mod_cast (show 0 + i + j ≤ m by omega)))).continuous.pow 2).aestronglyMeasurable
            (Eventually.of_forall fun z => by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hD_le z)
        exact (integral_mono hD_int (hv.2 (i + j) hij).1 hD_le).trans (hv.2 (i + j) hij).2
      exact mul_le_mul hcoeff hint_D (integral_nonneg fun _ => sq_nonneg _) (sq_nonneg _)
    calc scalarEnergySq lv F t0 m s v
        ≤ ∑ _i ∈ Finset.range (m + 1), ∑ _j ∈ Finset.range (m + 1 - _i), (lv.L ^ 2 * M_v ^ 2) :=
          Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => hterm i hi j hj
      _ ≤ ∑ _i ∈ Finset.range (m + 1), ∑ _j ∈ Finset.range (m + 1), (lv.L ^ 2 * M_v ^ 2) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.range_mono (by omega)) (fun _ _ _ => by positivity)
      _ = (((m : ℝ) + 1) * lv.L * M_v) ^ 2 := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
  exact Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩

/-- Converting `scalarEnergy lv F t0 m s v ≤ R` back into `HkPlaneLe k v` (for any `k ≤ m`)! -/
lemma HkPlaneLe_of_scalarEnergy {K : OldConsts} {τ_p : ℝ} {lv : Level} {M F : ℝ → Mat2} {b0 : ℝ → ℝ}
    (hold : OldHyp K τ_p lv M F b0) (hQ1 : 1 ≤ lv.Q) (hL1 : 1 ≤ lv.L) (hl0 : 0 ≤ lv.l)
    {t0 R : ℝ} (ht0 : t0 ∈ Icc 0 lv.T) (_hR : 0 ≤ R) {s : ℝ} (hs : s ∈ Icc 0 t0)
    {k m : ℕ} (hkm : k ≤ m) {v : ℝ × ℝ → ℝ}
    (hv_sm : ContDiff ℝ m v)
    (hv_int : ∀ i j, i + j ≤ m → Integrable (fun z => (Dxy i j v z) ^ 2) volume)
    (hE : scalarEnergy lv F t0 m s v ≤ R) :
    let W_inv : ℝ := (lv.Q ^ (610 : ℝ) * lv.L ^ 4 * exp (2 * |K.C| * lv.l)) ^ m
    HkPlaneLe k v ((2 : ℝ) ^ k * ((k : ℝ) + 1) * (lv.L * exp (|K.C| * lv.l)) * W_inv * R) := by
  intro W_inv
  have hLpos : 0 < lv.L := lt_of_lt_of_le one_pos hL1
  have hQpos : 0 < lv.Q := lt_of_lt_of_le one_pos hQ1
  have hgs_pos : 0 < Frame.g F s := hold.flow.g_pos hold.trace ⟨hs.1, hs.2.trans ht0.2⟩
  have hg_hi : Frame.g F s ≤ lv.L * exp (|K.C| * lv.l) := (frame_g_bounds hold hL1 hl0 ht0 hs).2
  have hW_inv_pos : 0 < W_inv := by dsimp [W_inv]; positivity
  have hE_sq : scalarEnergySq lv F t0 m s v ≤ R ^ 2 := by
    rw [← scalarEnergy_sq lv F t0 m s v]
    exact pow_le_pow_left₀ (scalarEnergy_nonneg _ _ _ _ _ _) hE 2
  -- First bound `∫ (Dxy a b v z)²` for any `a + b ≤ m`!
  have hDxy_L2 : ∀ a b, a + b ≤ m →
      ∫ z : ℝ × ℝ, (Dxy a b v z) ^ 2 ≤ ((lv.L * exp (|K.C| * lv.l)) * W_inv * R) ^ 2 := by
    intro a b hab
    have hW_ge := (SQG.FinishAux.weight_conversion_bounds hold hQ1 hL1 hl0 ht0 hs hab).1
    have hW_inv_eq : ((lv.Q ^ (610 : ℝ) * lv.L ^ 4 * exp (2 * |K.C| * lv.l))⁻¹) ^ m = W_inv⁻¹ := by
      dsimp [W_inv]; rw [inv_pow]
    rw [hW_inv_eq] at hW_ge
    have hterm := (term_le_scalarEnergySq lv F t0 hab s v).trans hE_sq
    have hcoeff_ge : ((lv.L * exp (|K.C| * lv.l)) * W_inv)⁻¹ ^ 2 ≤
        (Frame.g F s ^ 2)⁻¹ * (SQG.FinishAux.weightA F t0 s ^ a) ^ 2 *
          (SQG.FinishAux.weightC0 lv F t0 s ^ b) ^ 2 := by
      conv_rhs => rw [mul_assoc, ← mul_pow]
      rw [mul_inv, mul_pow, inv_pow]
      have hg2 : ((lv.L * exp (|K.C| * lv.l)) ^ 2)⁻¹ ≤ (Frame.g F s ^ 2)⁻¹ :=
        inv_anti₀ (sq_pos_of_pos hgs_pos) (pow_le_pow_left₀ hgs_pos.le hg_hi 2)
      have hW2 : (W_inv⁻¹) ^ 2 ≤ (SQG.FinishAux.weightA F t0 s ^ a * SQG.FinishAux.weightC0 lv F t0 s ^ b) ^ 2 :=
        pow_le_pow_left₀ (inv_nonneg.mpr hW_inv_pos.le) hW_ge 2
      exact mul_le_mul hg2 hW2 (sq_nonneg _) (inv_nonneg.mpr (sq_nonneg _))
    have hmul : ((lv.L * exp (|K.C| * lv.l)) * W_inv)⁻¹ ^ 2 * ∫ z, (Dxy a b v z) ^ 2 ≤ R ^ 2 :=
      (mul_le_mul_of_nonneg_right hcoeff_ge (integral_nonneg fun _ => sq_nonneg _)).trans hterm
    have hpos_c : 0 < ((lv.L * exp (|K.C| * lv.l)) * W_inv) ^ 2 := by positivity
    rw [inv_pow] at hmul
    have h1 := mul_le_mul_of_nonneg_left hmul hpos_c.le
    rw [← mul_assoc, mul_inv_cancel₀ hpos_c.ne', one_mul] at h1
    exact h1.trans (by ring_nf; exact le_rfl)
  refine ⟨hv_sm.of_le (by exact_mod_cast hkm), fun r hr => ?_⟩
  have hsum_int : Integrable (fun z => ∑ a ∈ Finset.range (r + 1), (Dxy a (r - a) v z) ^ 2) volume :=
    integrable_sum _ fun a ha => hv_int a (r - a) (by have := Finset.mem_range.mp ha; omega)
  have hsm_r : ContDiff ℝ r v := hv_sm.of_le (by exact_mod_cast (hr.trans hkm))
  have hr_int : Integrable (fun z => ‖iteratedFDeriv ℝ r v z‖ ^ 2) volume :=
    (hsum_int.const_mul ((4 : ℝ) ^ r)).mono'
      (((hsm_r.continuous_iteratedFDeriv le_rfl).norm).pow 2).aestronglyMeasurable
      (Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact norm_iteratedFDeriv_sq_le_sum_Dxy_sq hsm_r z)
  refine ⟨hr_int, ?_⟩
  have h4r : (4 : ℝ) ^ r ≤ ((2 : ℝ) ^ k) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num]
    exact pow_le_pow_right₀ (by norm_num) hr
  have hr1 : (r : ℝ) + 1 ≤ ((k : ℝ) + 1) ^ 2 := by
    have : (r : ℝ) + 1 ≤ (k : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hr 1
    nlinarith
  calc ∫ z, ‖iteratedFDeriv ℝ r v z‖ ^ 2
      ≤ ∫ z, (4 : ℝ) ^ r * ∑ a ∈ Finset.range (r + 1), (Dxy a (r - a) v z) ^ 2 :=
        integral_mono hr_int (hsum_int.const_mul _) (norm_iteratedFDeriv_sq_le_sum_Dxy_sq hsm_r)
    _ = (4 : ℝ) ^ r * ∑ a ∈ Finset.range (r + 1), ∫ z, (Dxy a (r - a) v z) ^ 2 := by
        rw [integral_const_mul, integral_sum _ fun a ha => hv_int a (r - a) (by have := Finset.mem_range.mp ha; omega)]
    _ ≤ (4 : ℝ) ^ r * ∑ _a ∈ Finset.range (r + 1), ((lv.L * exp (|K.C| * lv.l)) * W_inv * R) ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a ha =>
          hDxy_L2 a (r - a) (by have := Finset.mem_range.mp ha; omega)) (by positivity)
    _ = ((4 : ℝ) ^ r * ((r : ℝ) + 1)) * ((lv.L * exp (|K.C| * lv.l)) * W_inv * R) ^ 2 := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
    _ ≤ (((2 : ℝ) ^ k) ^ 2 * ((k : ℝ) + 1) ^ 2) * ((lv.L * exp (|K.C| * lv.l)) * W_inv * R) ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul h4r hr1 (by positivity) (by positivity)) (sq_nonneg _)
    _ = ((2 : ℝ) ^ k * ((k : ℝ) + 1) * (lv.L * exp (|K.C| * lv.l)) * W_inv * R) ^ 2 := by ring

/-- Pointwise `L²` Cauchy-Schwarz helper: `|∫ f * g| ≤ √(∫ f²) * √(∫ g²)`. -/
lemma abs_integral_mul_le_L2 {f g : ℝ × ℝ → ℝ}
    (hf_m : AEStronglyMeasurable f volume) (hg_m : AEStronglyMeasurable g volume)
    (hf2 : Integrable (fun z => (f z) ^ 2) volume) (hg2 : Integrable (fun z => (g z) ^ 2) volume) :
    |∫ z, f z * g z| ≤ √(∫ z, (f z) ^ 2) * √(∫ z, (g z) ^ 2) := by
  have hfg : Integrable (fun z => f z * g z) volume :=
    ((hf2.add hg2).const_mul (1 / 2)).mono' (hf_m.mul hg_m)
      (Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, abs_mul]; dsimp only [Pi.add_apply]
        nlinarith [sq_nonneg (|f z| - |g z|), sq_abs (f z), sq_abs (g z)])
  have hA : 0 ≤ ∫ z, (f z) ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have hB : 0 ≤ ∫ z, (g z) ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have hdisc : ∀ t : ℝ, 0 ≤ t ^ 2 * (∫ z, (f z) ^ 2) + 2 * t * (∫ z, f z * g z) + ∫ z, (g z) ^ 2 := by
    intro t
    have hnn : 0 ≤ ∫ z, (t * f z + g z) ^ 2 := integral_nonneg fun _ => sq_nonneg _
    have hexp : (fun z => (t * f z + g z) ^ 2) = fun z => t ^ 2 * (f z) ^ 2 + (2 * t) * (f z * g z) + (g z) ^ 2 :=
      funext fun z => by ring
    have h12 : Integrable (fun z => t ^ 2 * (f z) ^ 2 + (2 * t) * (f z * g z)) volume :=
      (hf2.const_mul (t ^ 2)).add (hfg.const_mul (2 * t))
    rw [hexp, integral_add h12 hg2, integral_add (hf2.const_mul (t ^ 2)) (hfg.const_mul (2 * t)),
      integral_const_mul, integral_const_mul] at hnn
    linarith
  have hsq : (∫ z, f z * g z) ^ 2 ≤ (∫ z, (f z) ^ 2) * (∫ z, (g z) ^ 2) := by
    rcases eq_or_lt_of_le hA with hA0 | hApos
    · rw [← hA0, zero_mul]
      by_contra hpos
      push Not at hpos
      have hne : ∫ z, f z * g z ≠ 0 := by intro h0; rw [h0, sq, mul_zero] at hpos; exact lt_irrefl _ hpos
      have hd := hdisc (-((∫ z, (g z) ^ 2) + 1) / (2 * ∫ z, f z * g z))
      rw [← hA0, mul_zero, zero_add] at hd
      have hsimp : 2 * (-((∫ z, (g z) ^ 2) + 1) / (2 * ∫ z, f z * g z)) * (∫ z, f z * g z) = -((∫ z, (g z) ^ 2) + 1) := by
        have h2ne : 2 * ∫ z, f z * g z ≠ 0 := mul_ne_zero two_ne_zero hne
        field_simp [h2ne]
      have hhd : 0 ≤ -((∫ z, (g z) ^ 2) + 1) + ∫ z, (g z) ^ 2 := by
        have h1 : 2 * (-((∫ z, (g z) ^ 2) + 1) / (2 * ∫ z, f z * g z)) * (∫ z, f z * g z) + ∫ z, (g z) ^ 2 =
            -((∫ z, (g z) ^ 2) + 1) + ∫ z, (g z) ^ 2 := by rw [hsimp]
        linarith
      linarith
    · have hd := hdisc (-(∫ z, f z * g z) / (∫ z, (f z) ^ 2))
      have hmul := mul_nonneg hA hd
      have hsimp : (∫ z, (f z) ^ 2) * ((-(∫ z, f z * g z) / (∫ z, (f z) ^ 2)) ^ 2 * (∫ z, (f z) ^ 2) +
          2 * (-(∫ z, f z * g z) / (∫ z, (f z) ^ 2)) * (∫ z, f z * g z) + ∫ z, (g z) ^ 2) =
          (∫ z, (f z) ^ 2) * (∫ z, (g z) ^ 2) - (∫ z, f z * g z) ^ 2 := by
        field_simp [hApos.ne']; ring
      linarith
  rw [← Real.sqrt_mul hA]
  exact Real.abs_le_sqrt hsq

/-! ### Part 4: Joint Continuity Helpers for `mollifyAux` & `Kd` on `Icc t₁ t₂` -/

/-- Shifted `Icc t₁ t₂` version of `continuousOn_iteratedFDeriv_of_unif_bound`! -/
lemma continuousOn_iteratedFDeriv_Icc (n : ℕ) {t₁ t₂ B : ℝ} (hB : 0 ≤ B)
    {f : ℝ → ℝ × ℝ → ℝ}
    (hf_cont : ContinuousOn (fun a : ℝ × (ℝ × ℝ) => f a.1 a.2) (Icc t₁ t₂ ×ˢ univ))
    (hf_sm : ∀ t ∈ Icc t₁ t₂, ContDiff ℝ (n + 1 : ℕ) (f t))
    (hf_bd : ∀ t ∈ Icc t₁ t₂, ∀ k ≤ n + 1, ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ k (f t) p‖ ≤ B) :
    ContinuousOn (fun a : ℝ × (ℝ × ℝ) => iteratedFDeriv ℝ n (f a.1) a.2) (Icc t₁ t₂ ×ˢ univ) := by
  let g : ℝ → ℝ × ℝ → ℝ := fun τ => f (τ + t₁)
  have hshift1 : ContinuousOn (fun a : ℝ × (ℝ × ℝ) => (a.1 + t₁, a.2)) (Icc 0 (t₂ - t₁) ×ˢ univ) :=
    (continuous_fst.add continuous_const).prodMk continuous_snd |>.continuousOn
  have hg_cont : ContinuousOn (fun a : ℝ × (ℝ × ℝ) => g a.1 a.2) (Icc 0 (t₂ - t₁) ×ˢ univ) :=
    hf_cont.comp hshift1 fun a ha => ⟨⟨by linarith [ha.1.1], by linarith [ha.1.2]⟩, mem_univ _⟩
  have hg_n := continuousOn_iteratedFDeriv_of_unif_bound n hB hg_cont
    (fun τ hτ => hf_sm (τ + t₁) ⟨by linarith [hτ.1], by linarith [hτ.2]⟩)
    (fun τ hτ k hk p => hf_bd (τ + t₁) ⟨by linarith [hτ.1], by linarith [hτ.2]⟩ k hk p)
  have hshift2 : ContinuousOn (fun a : ℝ × (ℝ × ℝ) => (a.1 - t₁, a.2)) (Icc t₁ t₂ ×ˢ univ) :=
    (continuous_fst.sub continuous_const).prodMk continuous_snd |>.continuousOn
  refine (hg_n.comp hshift2 fun a ha => ⟨⟨by linarith [ha.1.1], by linarith [ha.1.2]⟩, mem_univ _⟩).congr fun a _ => ?_
  simp [g]

/-- Vector-valued `Icc t₁ t₂` version of `continuousOn_iteratedFDeriv_Icc`! -/
lemma continuousOn_iteratedFDeriv_vec_Icc (n : ℕ) {t₁ t₂ B : ℝ} (hB : 0 ≤ B)
    {V : ℝ → ℝ × ℝ → ℝ × ℝ}
    (hV_cont : ContinuousOn (fun a : ℝ × (ℝ × ℝ) => V a.1 a.2) (Icc t₁ t₂ ×ˢ univ))
    (hV_sm : ∀ t ∈ Icc t₁ t₂, ContDiff ℝ (n + 1 : ℕ) (V t))
    (hV_bd : ∀ t ∈ Icc t₁ t₂, ∀ k ≤ n + 1, ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ k (V t) p‖ ≤ B) :
    ContinuousOn (fun a : ℝ × (ℝ × ℝ) => iteratedFDeriv ℝ n (V a.1) a.2) (Icc t₁ t₂ ×ˢ univ) := by
  have h1_c : ContinuousOn (fun a : ℝ × (ℝ × ℝ) => iteratedFDeriv ℝ n (fun z => (V a.1 z).1) a.2) (Icc t₁ t₂ ×ˢ univ) := by
    refine continuousOn_iteratedFDeriv_Icc n hB (continuousOn_fst.comp hV_cont (fun _ _ => mem_univ _))
      (fun t ht => (ContinuousLinearMap.fst ℝ ℝ ℝ).contDiff.comp (hV_sm t ht)) (fun t ht k hk p => ?_)
    have hcomp := (ContinuousLinearMap.fst ℝ ℝ ℝ).norm_iteratedFDeriv_comp_left
      ((hV_sm t ht).contDiffAt (x := p)) (show (k : WithTop ℕ∞) ≤ (n + 1 : ℕ) by exact_mod_cast hk)
    have hfst_le : ‖ContinuousLinearMap.fst ℝ ℝ ℝ‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by rw [one_mul]; exact norm_fst_le v
    exact hcomp.trans ((mul_le_mul_of_nonneg_right hfst_le (norm_nonneg _)).trans
      (by rw [one_mul]; exact hV_bd t ht k hk p))
  have h2_c : ContinuousOn (fun a : ℝ × (ℝ × ℝ) => iteratedFDeriv ℝ n (fun z => (V a.1 z).2) a.2) (Icc t₁ t₂ ×ˢ univ) := by
    refine continuousOn_iteratedFDeriv_Icc n hB (continuousOn_snd.comp hV_cont (fun _ _ => mem_univ _))
      (fun t ht => (ContinuousLinearMap.snd ℝ ℝ ℝ).contDiff.comp (hV_sm t ht)) (fun t ht k hk p => ?_)
    have hcomp := (ContinuousLinearMap.snd ℝ ℝ ℝ).norm_iteratedFDeriv_comp_left
      ((hV_sm t ht).contDiffAt (x := p)) (show (k : WithTop ℕ∞) ≤ (n + 1 : ℕ) by exact_mod_cast hk)
    have hsnd_le : ‖ContinuousLinearMap.snd ℝ ℝ ℝ‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by rw [one_mul]; exact norm_snd_le v
    exact hcomp.trans ((mul_le_mul_of_nonneg_right hsnd_le (norm_nonneg _)).trans
      (by rw [one_mul]; exact hV_bd t ht k hk p))
  let L1 := ContinuousLinearMap.compContinuousMultilinearMapL ℝ
    (fun _ : Fin n => ℝ × ℝ) ℝ (ℝ × ℝ) (ContinuousLinearMap.inl ℝ ℝ ℝ)
  let L2 := ContinuousLinearMap.compContinuousMultilinearMapL ℝ
    (fun _ : Fin n => ℝ × ℝ) ℝ (ℝ × ℝ) (ContinuousLinearMap.inr ℝ ℝ ℝ)
  have hcongr : EqOn (fun a : ℝ × (ℝ × ℝ) => iteratedFDeriv ℝ n (V a.1) a.2)
      (fun a => L1 (iteratedFDeriv ℝ n (fun z => (V a.1 z).1) a.2) +
        L2 (iteratedFDeriv ℝ n (fun z => (V a.1 z).2) a.2)) (Icc t₁ t₂ ×ˢ univ) := by
    rintro ⟨t, p⟩ ⟨ht, -⟩
    have hsm : ContDiffAt ℝ n (V t) p := ((hV_sm t ht).contDiffAt (x := p)).of_le (by exact_mod_cast Nat.le_succ n)
    have hfst := (ContinuousLinearMap.fst ℝ ℝ ℝ).iteratedFDeriv_comp_left hsm le_rfl
    have hsnd := (ContinuousLinearMap.snd ℝ ℝ ℝ).iteratedFDeriv_comp_left hsm le_rfl
    apply ContinuousMultilinearMap.ext; intro v
    have h1v := congrFun (congrArg DFunLike.coe hfst) v
    have h2v := congrFun (congrArg DFunLike.coe hsnd) v
    change iteratedFDeriv ℝ n (V t) p v =
      ((iteratedFDeriv ℝ n ((ContinuousLinearMap.fst ℝ ℝ ℝ) ∘ V t) p v, 0) +
       (0, iteratedFDeriv ℝ n ((ContinuousLinearMap.snd ℝ ℝ ℝ) ∘ V t) p v))
    rw [h1v, h2v]; ext <;> simp
  exact ((L1.continuous.comp_continuousOn h1_c).add (L2.continuous.comp_continuousOn h2_c)).congr hcongr

/-- Joint continuity + uniform `C^N` bounds for `t, z ↦ mollifyAux ϱ ε (u t) z` on `Icc t₁ t₂ ×ˢ univ`! -/
lemma mollifyAux_joint_cont_and_Cm (ϱ : GevreyBump) {t₁ t₂ ε B M : ℝ} (hε : 0 < ε) (_hB : 0 ≤ B) (hM : 0 ≤ M)
    (N : ℕ) {u : ℝ → ℝ × ℝ → ℝ}
    (hu_cont : ContinuousOn (fun a : ℝ × (ℝ × ℝ) => u a.1 a.2) (Icc t₁ t₂ ×ˢ univ))
    (hu_bd : ∀ s ∈ Icc t₁ t₂, ∀ z, |u s z| ≤ B)
    (hu_L2 : ∀ s ∈ Icc t₁ t₂, Integrable (fun z => (u s z) ^ 2) volume ∧ ∫ z, (u s z) ^ 2 ≤ M ^ 2) :
    ∃ B_moll : ℝ, 0 ≤ B_moll ∧
      (∀ s ∈ Icc t₁ t₂, ContDiff ℝ ∞ (SQG.FinishAux.mollifyAux ϱ ε (u s))) ∧
      (∀ s ∈ Icc t₁ t₂, ∀ r ≤ N, ∀ z, ‖iteratedFDeriv ℝ r (SQG.FinishAux.mollifyAux ϱ ε (u s)) z‖ ≤ B_moll) ∧
      ContinuousOn (fun a : ℝ × (ℝ × ℝ) => SQG.FinishAux.mollifyAux ϱ ε (u a.1) a.2) (Icc t₁ t₂ ×ˢ univ) := by
  obtain ⟨C_m, hCm_nn, hCm⟩ := mollifyAux_L2_to_Cm ϱ hε N
  have hsm_bd : ∀ s ∈ Icc t₁ t₂,
      ContDiff ℝ ∞ (SQG.FinishAux.mollifyAux ϱ ε (u s)) ∧
      ∀ r ≤ N, ∀ z, ‖iteratedFDeriv ℝ r (SQG.FinishAux.mollifyAux ϱ ε (u s)) z‖ ≤ C_m * M := by
    intro s hs
    have hc : Continuous (u s) := continuousOn_univ.mp
      (hu_cont.comp (continuousOn_const.prodMk continuousOn_id) (fun _ _ => ⟨hs, mem_univ _⟩))
    obtain ⟨hsm, hbd⟩ := hCm hc (hu_bd s hs) (hu_L2 s hs).1
    refine ⟨hsm, fun r hr z => (hbd r hr z).trans ?_⟩
    have hsqrt : √(∫ w, (u s w) ^ 2) ≤ M := Real.sqrt_le_iff.mpr ⟨hM, (hu_L2 s hs).2⟩
    exact mul_le_mul_of_nonneg_left hsqrt hCm_nn
  -- Joint continuity via DCT on `∫ y, normMollKer ϱ ε y * u a.1 (a.2 - y)`!
  have hK_int : Integrable (normMollKer ϱ ε) volume := normMollKer_integrable ϱ hε
  have hK_nn : ∀ y, 0 ≤ normMollKer ϱ ε y := normMollKer_nonneg ϱ hε
  have hcont : ContinuousOn (fun a : ℝ × (ℝ × ℝ) => SQG.FinishAux.mollifyAux ϱ ε (u a.1) a.2) (Icc t₁ t₂ ×ˢ univ) := by
    have heq : ∀ a : ℝ × (ℝ × ℝ), SQG.FinishAux.mollifyAux ϱ ε (u a.1) a.2 =
        ∫ y : ℝ × ℝ, normMollKer ϱ ε y * u a.1 (a.2 - y) := fun a =>
      mollifyAux_eq_conv_normMollKer ϱ ε (u a.1) a.2
    simp_rw [heq]
    intro a₀ ha₀
    refine tendsto_integral_filter_of_dominated_convergence (fun y => normMollKer ϱ ε y * B)
      ?_ ?_ (hK_int.mul_const B) ?_
    · refine eventually_nhdsWithin_of_forall fun a ha => ?_
      have hc : Continuous (u a.1) := continuousOn_univ.mp
        (hu_cont.comp (continuousOn_const.prodMk continuousOn_id) (fun _ _ => ⟨ha.1, mem_univ _⟩))
      have hK_c : Continuous (normMollKer ϱ ε) := (contDiff_const.mul (SQG.FinishAux.mollKer_contDiff ϱ ε)).continuous
      exact (hK_c.mul (hc.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
    · refine eventually_nhdsWithin_of_forall fun a ha => Eventually.of_forall fun y => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK_nn y)]
      exact mul_le_mul_of_nonneg_left (hu_bd a.1 ha.1 _) (hK_nn y)
    · refine Eventually.of_forall fun y => ?_
      have hshift : ContinuousOn (fun a : ℝ × (ℝ × ℝ) => (a.1, a.2 - y)) (Icc t₁ t₂ ×ˢ univ) :=
        continuousOn_fst.prodMk (continuousOn_snd.sub continuousOn_const)
      exact continuousWithinAt_const.mul ((hu_cont.comp hshift (fun a ha => ⟨ha.1, mem_univ _⟩)) a₀ ha₀)
  exact ⟨C_m * M, mul_nonneg hCm_nn hM, fun s hs => (hsm_bd s hs).1, fun s hs => (hsm_bd s hs).2, hcont⟩

/-- Joint continuity + uniform `C^{N+1}` bounds for `Kd ϱ d (w ·)` on `Icc t₁ t₂ ×ˢ univ`! -/
lemma Kd_joint_cont_and_Cm (ϱ : GevreyBump) {t₁ t₂ d B_w : ℝ} (hd : 2 ≤ d) (hBw : 0 ≤ B_w)
    (N : ℕ) {w : ℝ → ℝ × ℝ → ℝ}
    (hw_cont : ContinuousOn (fun a : ℝ × (ℝ × ℝ) => w a.1 a.2) (Icc t₁ t₂ ×ˢ univ))
    (hw_sm : ∀ s ∈ Icc t₁ t₂, ContDiff ℝ (N + 2 : ℕ) (w s))
    (hw_bd : ∀ s ∈ Icc t₁ t₂, ∀ r ≤ N + 2, ∀ z, ‖iteratedFDeriv ℝ r (w s) z‖ ≤ B_w) :
    ∃ B_Kd : ℝ, 0 ≤ B_Kd ∧
      (∀ s ∈ Icc t₁ t₂, ContDiff ℝ (N + 1 : ℕ) (Kd ϱ d (w s))) ∧
      (∀ s ∈ Icc t₁ t₂, ∀ r ≤ N + 1, ∀ z, ‖iteratedFDeriv ℝ r (Kd ϱ d (w s)) z‖ ≤ B_Kd) ∧
      (∀ r ≤ N, ContinuousOn (fun a : ℝ × (ℝ × ℝ) => iteratedFDeriv ℝ r (Kd ϱ d (w a.1)) a.2) (Icc t₁ t₂ ×ˢ univ)) := by
  have hd0 : 0 < d := by linarith
  have hlog_nn : 0 ≤ 1 + log d := by linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ d)]
  obtain ⟨C_Kd, hKd_core⟩ := SQG.FinishAux.Kd_Cm_bound_core ϱ (N + 1)
  let B_Kd : ℝ := max 0 C_Kd * (1 + log d) * B_w
  have hBKd_nn : 0 ≤ B_Kd := mul_nonneg (mul_nonneg (le_max_left _ _) hlog_nn) hBw
  have hKd_sm_bd : ∀ s ∈ Icc t₁ t₂,
      ContDiff ℝ (N + 1 : ℕ) (Kd ϱ d (w s)) ∧
      ∀ r ≤ N + 1, ∀ z, ‖iteratedFDeriv ℝ r (Kd ϱ d (w s)) z‖ ≤ B_Kd := by
    intro s hs
    obtain ⟨hsm, hbd⟩ := hKd_core d B_w (w s) hd (hw_sm s hs) (hw_bd s hs)
    refine ⟨hsm, fun r hr z => (hbd r hr z).trans ?_⟩
    dsimp only [B_Kd]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hlog_nn) hBw
  have hw_fd_cont : ContinuousOn (fun a : ℝ × (ℝ × ℝ) => fderiv ℝ (w a.1) a.2) (Icc t₁ t₂ ×ˢ univ) := by
    have hD1 := continuousOn_iteratedFDeriv_Icc 1 hBw hw_cont
      (fun s hs => (hw_sm s hs).of_le (by exact_mod_cast (show 2 ≤ N + 2 by omega)))
      (fun s hs k hk z => hw_bd s hs k (by omega) z)
    have heq : (fun a : ℝ × (ℝ × ℝ) => fderiv ℝ (w a.1) a.2) =
        (continuousMultilinearCurryFin1 ℝ (ℝ × ℝ) ℝ) ∘
          (fun a : ℝ × (ℝ × ℝ) => iteratedFDeriv ℝ 1 (w a.1) a.2) := by
      funext a; apply ContinuousLinearMap.ext; intro v; simp
    rw [heq]
    exact (continuousMultilinearCurryFin1 ℝ (ℝ × ℝ) ℝ).continuous.comp_continuousOn hD1
  have hG_int : Integrable (Gcut ϱ d) volume := NearPot.Gcut_integrable ϱ hd0
  have hconv_cont : ∀ (v : ℝ × ℝ), ‖v‖ = 1 →
      ContinuousOn (fun a : ℝ × (ℝ × ℝ) => ∫ u : ℝ × ℝ, Gcut ϱ d u * fderiv ℝ (w a.1) (a.2 - u) v)
        (Icc t₁ t₂ ×ˢ univ) := by
    intro v hv a₀ ha₀
    refine tendsto_integral_filter_of_dominated_convergence (fun u => |Gcut ϱ d u| * B_w)
      ?_ ?_ (hG_int.norm.mul_const B_w) ?_
    · refine eventually_nhdsWithin_of_forall fun a ha => ?_
      have hfd_c : Continuous (fderiv ℝ (w a.1)) :=
        (((hw_sm a.1 ha.1).of_le (by exact_mod_cast (show 1 ≤ N + 2 by omega))).fderiv_right
          (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuous
      exact (hG_int.aestronglyMeasurable.mul
        (((ContinuousLinearMap.apply ℝ ℝ v).continuous.comp
          (hfd_c.comp (continuous_const.sub continuous_id))).aestronglyMeasurable))
    · refine eventually_nhdsWithin_of_forall fun a ha => Eventually.of_forall fun u => ?_
      rw [Real.norm_eq_abs, abs_mul]
      have hfd_le : |fderiv ℝ (w a.1) (a.2 - u) v| ≤ B_w := by
        have h1 : ‖fderiv ℝ (w a.1) (a.2 - u) v‖ ≤ ‖fderiv ℝ (w a.1) (a.2 - u)‖ * ‖v‖ :=
          (fderiv ℝ (w a.1) (a.2 - u)).le_opNorm v
        rw [hv, mul_one, ← norm_iteratedFDeriv_one, Real.norm_eq_abs] at h1
        exact h1.trans (hw_bd a.1 ha.1 1 (by omega) _)
      exact mul_le_mul_of_nonneg_left hfd_le (abs_nonneg _)
    · refine Eventually.of_forall fun u => ?_
      have hshift : ContinuousOn (fun a : ℝ × (ℝ × ℝ) => (a.1, a.2 - u)) (Icc t₁ t₂ ×ˢ univ) :=
        continuousOn_fst.prodMk (continuousOn_snd.sub continuousOn_const)
      have hc_fd : ContinuousWithinAt (fun a : ℝ × (ℝ × ℝ) => fderiv ℝ (w a.1) (a.2 - u) v)
          (Icc t₁ t₂ ×ˢ univ) a₀ :=
        ((ContinuousLinearMap.apply ℝ ℝ v).continuous.comp_continuousOn
          (hw_fd_cont.comp hshift (fun a ha => ⟨ha.1, mem_univ _⟩))) a₀ ha₀
      exact continuousWithinAt_const.mul hc_fd
  have hKd_cont0 : ContinuousOn (fun a : ℝ × (ℝ × ℝ) => Kd ϱ d (w a.1) a.2) (Icc t₁ t₂ ×ˢ univ) := by
    have hcongr : EqOn (fun a : ℝ × (ℝ × ℝ) => Kd ϱ d (w a.1) a.2)
        (fun a => (-(∫ u : ℝ × ℝ, Gcut ϱ d u * fderiv ℝ (w a.1) (a.2 - u) (0, 1)),
          ∫ u : ℝ × ℝ, Gcut ϱ d u * fderiv ℝ (w a.1) (a.2 - u) (1, 0)))
        (Icc t₁ t₂ ×ˢ univ) := by
      rintro ⟨s, z⟩ ⟨hs, -⟩
      have hw1 : ContDiff ℝ 1 (w s) := (hw_sm s hs).of_le (by exact_mod_cast (show 1 ≤ N + 2 by omega))
      have hwfd_c : Continuous (fderiv ℝ (w s)) :=
        (hw1.fderiv_right (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuous
      have hw0 : ∀ q, |w s q| ≤ B_w := fun q => by
        simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hw_bd s hs 0 (Nat.zero_le _) q
      have hw'0 : ∀ q, ‖fderiv ℝ (w s) q‖ ≤ B_w := fun q => by
        simpa [norm_iteratedFDeriv_one] using hw_bd s hs 1 (by omega) q
      dsimp only
      rw [NearPot.Kd_eq_integral_fderiv ϱ hd0 B_w hw1.continuous hwfd_c hw0 hw'0
        (fun q => (hw1.differentiable one_ne_zero q).hasFDerivAt) z]
      have hchg : ∀ v : ℝ × ℝ, ∫ z' : ℝ × ℝ, Gcut ϱ d (z - z') * fderiv ℝ (w s) z' v =
          ∫ u : ℝ × ℝ, Gcut ϱ d u * fderiv ℝ (w s) (z - u) v := fun v => by
        have := MeasureTheory.integral_sub_left_eq_self
          (fun u : ℝ × ℝ => Gcut ϱ d u * fderiv ℝ (w s) (z - u) v) volume z
        simpa only [sub_sub_cancel] using this
      rw [hchg (0, 1), hchg (1, 0)]
    refine (((hconv_cont (0, 1) (by simp [Prod.norm_def])).neg).prodMk
      (hconv_cont (1, 0) (by simp [Prod.norm_def]))).congr hcongr
  refine ⟨B_Kd, hBKd_nn, fun s hs => (hKd_sm_bd s hs).1, fun s hs => (hKd_sm_bd s hs).2, fun r hr => ?_⟩
  exact continuousOn_iteratedFDeriv_vec_Icc r hBKd_nn hKd_cont0
    (fun s hs => (hKd_sm_bd s hs).1.of_le (by exact_mod_cast (show r + 1 ≤ N + 1 by omega)))
    (fun s hs k hk z => (hKd_sm_bd s hs).2 k (by omega) z)

/-- Helper: `HkPlaneLe 2 (Dxy a b v)` bounded by `12 * (lv.L * exp (|K.C| * lv.l)) * W_inv * N`
whenever `a + b + 2 ≤ m`! -/
lemma HkPlaneLe_two_Dxy_of_scalarEnergy {K : OldConsts} {τ_p : ℝ} {lv : Level} {M F : ℝ → Mat2} {b0 : ℝ → ℝ}
    (hold : OldHyp K τ_p lv M F b0) (hQ1 : 1 ≤ lv.Q) (hL1 : 1 ≤ lv.L) (hl0 : 0 ≤ lv.l)
    {t0 : ℝ} (ht0 : t0 ∈ Icc 0 lv.T) {s : ℝ} (hs : s ∈ Icc 0 t0)
    {m a b : ℕ} (hab2 : a + b + 2 ≤ m) {v : ℝ × ℝ → ℝ}
    (hv_sm : ContDiff ℝ m v)
    (hv_int : ∀ p q, p + q ≤ m → Integrable (fun z => (Dxy p q v z) ^ 2) volume) :
    let W_inv : ℝ := (lv.Q ^ (610 : ℝ) * lv.L ^ 4 * exp (2 * |K.C| * lv.l)) ^ m
    HkPlaneLe 2 (Dxy a b v) (12 * (lv.L * exp (|K.C| * lv.l)) * W_inv * scalarEnergy lv F t0 m s v) := by
  intro W_inv
  have hLpos : 0 < lv.L := lt_of_lt_of_le one_pos hL1
  have hQpos : 0 < lv.Q := lt_of_lt_of_le one_pos hQ1
  have hgs_pos : 0 < Frame.g F s := hold.flow.g_pos hold.trace ⟨hs.1, hs.2.trans ht0.2⟩
  have hg_hi : Frame.g F s ≤ lv.L * exp (|K.C| * lv.l) := (frame_g_bounds hold hL1 hl0 ht0 hs).2
  have hW_inv_pos : 0 < W_inv := by dsimp [W_inv]; positivity
  set R : ℝ := scalarEnergy lv F t0 m s v
  have hR_nn : 0 ≤ R := scalarEnergy_nonneg _ _ _ _ _ _
  have hR_sq : scalarEnergySq lv F t0 m s v = R ^ 2 := (scalarEnergy_sq _ _ _ _ _ _).symm
  -- Helper: `Dxy p q (Dxy a b v) z = Dxy (a + p) (b + q) v z` for `p + q ≤ 2`!
  have hDxy_comp : ∀ p q, p + q ≤ 2 → ∀ z, Dxy p q (Dxy a b v) z = Dxy (a + p) (b + q) v z := by
    intro p q
    induction q generalizing p with
    | zero =>
      induction p with
      | zero => intro _ z; simp [Dxy_zero_zero]
      | succ p ihp =>
        intro hpq z
        rw [Dxy_succ_zero]
        have heq : Dxy p 0 (Dxy a b v) = Dxy (a + p) b v := funext fun w => by
          simpa using ihp (by omega) w
        rw [heq, congr_fun (partialX_Dxy (a + p) b (hv_sm.of_le (by exact_mod_cast (show (a + p) + b + 1 ≤ m by omega)))) z]
        simp only [Nat.add_zero, Nat.add_assoc]
    | succ q ihq =>
      intro hpq z
      rw [Dxy_succ_right]
      have heq : Dxy p q (Dxy a b v) = Dxy (a + p) (b + q) v := funext fun w => ihq p (by omega) w
      rw [heq, ← Dxy_succ_right]
      have : b + (q + 1) = b + q + 1 := by omega
      rw [this]
  -- Bound `∫ (Dxy p' q' v)² ≤ ((lv.L * exp (|K.C| * lv.l)) * W_inv * R)²` for `p' + q' ≤ m`!
  have hL2_pq : ∀ p' q', p' + q' ≤ m →
      ∫ z : ℝ × ℝ, (Dxy p' q' v z) ^ 2 ≤ ((lv.L * exp (|K.C| * lv.l)) * W_inv * R) ^ 2 := by
    intro p' q' hpq'
    have hW_ge := (SQG.FinishAux.weight_conversion_bounds hold hQ1 hL1 hl0 ht0 hs hpq').1
    have hW_inv_eq : ((lv.Q ^ (610 : ℝ) * lv.L ^ 4 * exp (2 * |K.C| * lv.l))⁻¹) ^ m = W_inv⁻¹ := by
      dsimp [W_inv]; rw [inv_pow]
    rw [hW_inv_eq] at hW_ge
    have hterm : ((Frame.g F s ^ 2)⁻¹ * (SQG.FinishAux.weightA F t0 s ^ p') ^ 2 *
        (SQG.FinishAux.weightC0 lv F t0 s ^ q') ^ 2) * ∫ z : ℝ × ℝ, (Dxy p' q' v z) ^ 2 ≤ R ^ 2 :=
      hR_sq ▸ term_le_scalarEnergySq lv F t0 hpq' s v
    have hcoeff_ge : ((lv.L * exp (|K.C| * lv.l)) * W_inv)⁻¹ ^ 2 ≤
        (Frame.g F s ^ 2)⁻¹ * (SQG.FinishAux.weightA F t0 s ^ p') ^ 2 *
          (SQG.FinishAux.weightC0 lv F t0 s ^ q') ^ 2 := by
      conv_rhs => rw [mul_assoc, ← mul_pow]
      rw [mul_inv, mul_pow, inv_pow]
      exact mul_le_mul (inv_anti₀ (sq_pos_of_pos hgs_pos) (pow_le_pow_left₀ hgs_pos.le hg_hi 2))
        (pow_le_pow_left₀ (inv_nonneg.mpr hW_inv_pos.le) hW_ge 2) (sq_nonneg _) (inv_nonneg.mpr (sq_nonneg _))
    have hmul : ((lv.L * exp (|K.C| * lv.l)) * W_inv)⁻¹ ^ 2 * ∫ z, (Dxy p' q' v z) ^ 2 ≤ R ^ 2 :=
      (mul_le_mul_of_nonneg_right hcoeff_ge (integral_nonneg fun _ => sq_nonneg _)).trans hterm
    have hpos_c : 0 < ((lv.L * exp (|K.C| * lv.l)) * W_inv) ^ 2 := by positivity
    rw [inv_pow] at hmul
    have h1 := mul_le_mul_of_nonneg_left hmul hpos_c.le
    rw [← mul_assoc, mul_inv_cancel₀ hpos_c.ne', one_mul] at h1
    exact h1.trans (by ring_nf; exact le_rfl)
  have hDab_sm : ContDiff ℝ 2 (Dxy a b v) :=
    contDiff_Dxy a b 2 (hv_sm.of_le (by exact_mod_cast (show 2 + a + b ≤ m by omega)))
  refine ⟨hDab_sm, fun r hr => ?_⟩
  have hD_int : ∀ p ∈ Finset.range (r + 1), Integrable (fun z => (Dxy p (r - p) (Dxy a b v) z) ^ 2) volume := by
    intro p hp
    have hp_le : p ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
    have heq : (fun z => (Dxy p (r - p) (Dxy a b v) z) ^ 2) = fun z => (Dxy (a + p) (b + (r - p)) v z) ^ 2 :=
      funext fun z => by rw [hDxy_comp p (r - p) (by omega) z]
    rw [heq]; exact hv_int (a + p) (b + (r - p)) (by omega)
  have hsum_int : Integrable (fun z => ∑ p ∈ Finset.range (r + 1), (Dxy p (r - p) (Dxy a b v) z) ^ 2) volume :=
    integrable_sum _ hD_int
  have hsm_r : ContDiff ℝ r (Dxy a b v) := hDab_sm.of_le (by exact_mod_cast hr)
  have hr_int : Integrable (fun z => ‖iteratedFDeriv ℝ r (Dxy a b v) z‖ ^ 2) volume :=
    (hsum_int.const_mul ((4 : ℝ) ^ r)).mono'
      (((hsm_r.continuous_iteratedFDeriv le_rfl).norm).pow 2).aestronglyMeasurable
      (Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact norm_iteratedFDeriv_sq_le_sum_Dxy_sq hsm_r z)
  refine ⟨hr_int, ?_⟩
  have h4r : (4 : ℝ) ^ r ≤ 16 := by
    calc (4 : ℝ) ^ r ≤ (4 : ℝ) ^ 2 := pow_le_pow_right₀ (by norm_num) hr
      _ = 16 := by norm_num
  have hr1 : (r : ℝ) + 1 ≤ 9 := by
    have : (r : ℝ) ≤ 2 := by exact_mod_cast hr
    linarith
  calc ∫ z, ‖iteratedFDeriv ℝ r (Dxy a b v) z‖ ^ 2
      ≤ ∫ z, (4 : ℝ) ^ r * ∑ p ∈ Finset.range (r + 1), (Dxy p (r - p) (Dxy a b v) z) ^ 2 :=
        integral_mono hr_int (hsum_int.const_mul _) (norm_iteratedFDeriv_sq_le_sum_Dxy_sq hsm_r)
    _ = (4 : ℝ) ^ r * ∑ p ∈ Finset.range (r + 1), ∫ z, (Dxy p (r - p) (Dxy a b v) z) ^ 2 := by
        rw [integral_const_mul, integral_sum _ hD_int]
    _ ≤ (4 : ℝ) ^ r * ∑ _p ∈ Finset.range (r + 1), ((lv.L * exp (|K.C| * lv.l)) * W_inv * R) ^ 2 := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p hp => ?_) (by positivity)
        have hp_le : p ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
        have heq : (fun z => (Dxy p (r - p) (Dxy a b v) z) ^ 2) = fun z => (Dxy (a + p) (b + (r - p)) v z) ^ 2 :=
          funext fun z => by rw [hDxy_comp p (r - p) (by omega) z]
        rw [heq]; exact hL2_pq (a + p) (b + (r - p)) (by omega)
    _ = ((4 : ℝ) ^ r * ((r : ℝ) + 1)) * ((lv.L * exp (|K.C| * lv.l)) * W_inv * R) ^ 2 := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
    _ ≤ (16 * 9) * ((lv.L * exp (|K.C| * lv.l)) * W_inv * R) ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul h4r hr1 (by positivity) (by positivity)) (sq_nonneg _)
    _ = (12 * (lv.L * exp (|K.C| * lv.l)) * W_inv * R) ^ 2 := by ring

/-! ### Part 5: Main Weighted Anisotropic Energy Inequality for Mollified Backward Scalar PDE -/

private lemma Dxy_comp (p q a b : ℕ) {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ (p + q + a + b : ℕ) f) (z : ℝ × ℝ) :
    Dxy a b (Dxy p q f) z = Dxy (p + a) (q + b) f z := by
  induction b generalizing a z with
  | zero =>
    induction a generalizing z with
    | zero => simp [Dxy_zero_zero]
    | succ a ih =>
      rw [Dxy_succ_zero]
      have heq : Dxy a 0 (Dxy p q f) = Dxy (p + a) q f := funext fun w => by
        simpa [Nat.add_zero] using ih (hf.of_le (by exact_mod_cast (by omega : p + q + a + 0 ≤ p + q + (a + 1) + 0))) w
      rw [heq, congr_fun (partialX_Dxy (p + a) q (hf.of_le (by exact_mod_cast (by omega : p + a + q + 1 ≤ p + q + (a + 1) + 0)))) z]
      simp only [Nat.add_zero, Nat.add_assoc]
  | succ b ih =>
    rw [Dxy_succ_right]
    have heq : Dxy a b (Dxy p q f) = Dxy (p + a) (q + b) f := funext fun w =>
      ih a (hf.of_le (by exact_mod_cast (by omega : p + q + a + b ≤ p + q + a + (b + 1)))) w
    rw [heq, ← Dxy_succ_right]
    simp only [Nat.add_assoc]

private def bsCommTerm (V : ℝ → ℝ × ℝ → ℝ × ℝ) (f : ℝ → ℝ × ℝ → ℝ) (i j : ℕ) (s : ℝ) (z : ℝ × ℝ) : ℝ :=
  ∑ p ∈ Finset.range (i + 1), ∑ q ∈ Finset.range (j + 1),
    if p = 0 ∧ q = 0 then 0
    else (Nat.choose i p : ℝ) * (Nat.choose j q : ℝ) *
      (Dxy p q (fun w => (V s w).1) z * Dxy (i - p + 1) (j - q) (f s) z +
       Dxy p q (fun w => (V s w).2) z * Dxy (i - p) (j - q + 1) (f s) z)

private def bsGij (M F : ℝ → Mat2) (V_bg V_nl : ℝ → ℝ × ℝ → ℝ × ℝ)
    (W_e F_src u : ℝ → ℝ × ℝ → ℝ) (i j : ℕ) (s : ℝ) (z : ℝ × ℝ) : ℝ :=
  -(2 * (i : ℝ) * Frame.chi M F s) * Dxy i j (u s) z -
  (if j = 0 then 0 else (j : ℝ) * Frame.bStar M F s * Dxy (i + 1) (j - 1) (u s) z) -
  bsCommTerm V_bg u i j s z - bsCommTerm V_nl u i j s z -
  Dxy i j (fun w => fderiv ℝ (W_e s) w (V_nl s w)) z + Dxy i j (F_src s) z

private def bsWi (F : ℝ → Mat2) (t0 : ℝ) (i : ℕ) (s : ℝ) : ℝ :=
  (Frame.g F s ^ 2)⁻¹ * (SQG.FinishAux.weightA F t0 s ^ i) ^ 2

private def bsEij (F : ℝ → Mat2) (t0 : ℝ) (u : ℝ → ℝ × ℝ → ℝ) (i j : ℕ) (s : ℝ) : ℝ :=
  bsWi F t0 i s * ∫ z : ℝ × ℝ, (Dxy i j (u s) z) ^ 2

private def bsRij (M F : ℝ → Mat2) (t0 : ℝ) (V_bg V_nl : ℝ → ℝ × ℝ → ℝ × ℝ)
    (W_e F_src u : ℝ → ℝ × ℝ → ℝ) (i j : ℕ) (s : ℝ) : ℝ :=
  (((4 * (i : ℝ) - 2) * Frame.chi M F s) * bsWi F t0 i s + 2 * Frame.chi M F s * bsWi F t0 i s) *
    (∫ z, (Dxy i j (u s) z) ^ 2) +
  bsWi F t0 i s * (∫ z, (partialX (fun q => (V_bg s q + V_nl s q).1) z +
    partialY (fun q => (V_bg s q + V_nl s q).2) z) * (Dxy i j (u s) z) ^ 2) +
  2 * bsWi F t0 i s * (∫ z, Dxy i j (u s) z * bsGij M F V_bg V_nl W_e F_src u i j s z)

private lemma bs_comm_L2 {m : ℕ} {t₁ t₂ M_u BV : ℝ} (_hMu : 0 ≤ M_u) (_hBV : 0 ≤ BV)
    {V : ℝ → ℝ × ℝ → ℝ × ℝ} {u : ℝ → ℝ × ℝ → ℝ}
    (hVs : ∀ s ∈ Icc t₁ t₂, ContDiff ℝ (m + 1 : ℕ) (V s))
    (hVb : ∀ s ∈ Icc t₁ t₂, ∀ r ≤ m + 1, ∀ z, ‖iteratedFDeriv ℝ r (V s) z‖ ≤ BV)
    (hu_sm : ∀ s ∈ Icc t₁ t₂, ContDiff ℝ (m + 2 : ℕ) (u s))
    (hD_u_L2 : ∀ s ∈ Icc t₁ t₂, ∀ a b, a + b ≤ m + 1 →
      Integrable (fun z => (Dxy a b (u s) z) ^ 2) volume ∧ ∫ z, (Dxy a b (u s) z) ^ 2 ≤ M_u ^ 2)
    {i j : ℕ} (hij : i + j ≤ m) {s : ℝ} (hs : s ∈ Icc t₁ t₂) :
    let K_bin : ℝ := (2 : ℝ) ^ m
    ∫ z, (bsCommTerm V u i j s z) ^ 2 ≤ (2 * K_bin * BV * M_u) ^ 2 ∧
    Integrable (fun z => (bsCommTerm V u i j s z) ^ 2) volume := by
  intro K_bin
  let commTerm := bsCommTerm
  have hbin_le : (∑ p ∈ Finset.range (i + 1), ∑ q ∈ Finset.range (j + 1), (Nat.choose i p : ℝ) * (Nat.choose j q : ℝ)) ≤ K_bin := by
    have h1 : ∑ p ∈ Finset.range (i + 1), ∑ q ∈ Finset.range (j + 1), (Nat.choose i p : ℝ) * (Nat.choose j q : ℝ) =
        (∑ p ∈ Finset.range (i + 1), (Nat.choose i p : ℝ)) * (∑ q ∈ Finset.range (j + 1), (Nat.choose j q : ℝ)) := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun p _ => (Finset.mul_sum _ _ _).symm
    rw [h1]
    have hci : ∑ p ∈ Finset.range (i + 1), (Nat.choose i p : ℝ) = (2 : ℝ) ^ i := by exact_mod_cast Nat.sum_range_choose i
    have hcj : ∑ q ∈ Finset.range (j + 1), (Nat.choose j q : ℝ) = (2 : ℝ) ^ j := by exact_mod_cast Nat.sum_range_choose j
    rw [hci, hcj, ← pow_add]; exact pow_le_pow_right₀ (by norm_num) hij
  have hfin_cs : ∀ {ι : Type} (S : Finset ι) (c : ι → ℝ) (f : ι → ℝ), (∀ x ∈ S, 0 ≤ c x) →
      (∑ x ∈ S, c x * f x) ^ 2 ≤ (∑ x ∈ S, c x) * ∑ x ∈ S, c x * (f x) ^ 2 := by
    intro ι S c f hc
    have h1 : (∑ x ∈ S, √(c x) * (√(c x) * f x)) ^ 2 ≤
        (∑ x ∈ S, (√(c x)) ^ 2) * ∑ x ∈ S, (√(c x) * f x) ^ 2 := Finset.sum_mul_sq_le_sq_mul_sq S _ _
    have hrew1 : ∀ x ∈ S, √(c x) * (√(c x) * f x) = c x * f x := fun x hx => by
      rw [← mul_assoc, Real.mul_self_sqrt (hc x hx)]
    have hrew2 : ∀ x ∈ S, (√(c x)) ^ 2 = c x := fun x hx => Real.sq_sqrt (hc x hx)
    have hrew3 : ∀ x ∈ S, (√(c x) * f x) ^ 2 = c x * (f x) ^ 2 := fun x hx => by
      rw [mul_pow, Real.sq_sqrt (hc x hx)]
    rwa [Finset.sum_congr rfl hrew1, Finset.sum_congr rfl hrew2, Finset.sum_congr rfl hrew3] at h1
  have hD_vec_bd : ∀ (V' : ℝ → ℝ × ℝ → ℝ × ℝ) (BV' : ℝ),
      (∀ s ∈ Icc t₁ t₂, ContDiff ℝ (m + 1 : ℕ) (V' s)) →
      (∀ s ∈ Icc t₁ t₂, ∀ r ≤ m + 1, ∀ z, ‖iteratedFDeriv ℝ r (V' s) z‖ ≤ BV') →
      ∀ s ∈ Icc t₁ t₂, ∀ p q, p + q ≤ m → ∀ z,
        |Dxy p q (fun w => (V' s w).1) z| ≤ BV' ∧ |Dxy p q (fun w => (V' s w).2) z| ≤ BV' := by
    intro V' BV' hVs' hVb' s hs p q hpq z
    have h1_le : ∀ (L : ℝ × ℝ →L[ℝ] ℝ), ‖L‖ ≤ 1 → |Dxy p q (fun w => L (V' s w)) z| ≤ BV' := fun L hL => by
      have hsm : ContDiff ℝ (p + q : ℕ) (fun w => L (V' s w)) :=
        L.contDiff.comp ((hVs' s hs).of_le (by exact_mod_cast (by omega : p + q ≤ m + 1)))
      refine (abs_Dxy_le_norm_iteratedFDeriv p q hsm z).trans ?_
      have hcomp := L.norm_iteratedFDeriv_comp_left
        (((hVs' s hs).contDiffAt (x := z)).of_le (by exact_mod_cast (by omega : p + q ≤ m + 1))) le_rfl
      exact hcomp.trans ((mul_le_mul_of_nonneg_right hL (norm_nonneg _)).trans (by rw [one_mul]; exact hVb' s hs (p + q) (by omega) z))
    exact ⟨h1_le (ContinuousLinearMap.fst ℝ ℝ ℝ) (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by rw [one_mul]; exact norm_fst_le v),
      h1_le (ContinuousLinearMap.snd ℝ ℝ ℝ) (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by rw [one_mul]; exact norm_snd_le v)⟩
  let P := Finset.range (i + 1) ×ˢ Finset.range (j + 1)
  have hP_sum : ∑ x ∈ P, (Nat.choose i x.1 : ℝ) * (Nat.choose j x.2 : ℝ) ≤ K_bin := by
    rw [Finset.sum_product]; exact hbin_le
  let termF : ℕ × ℕ → ℝ × ℝ → ℝ := fun x z =>
    if x.1 = 0 ∧ x.2 = 0 then 0
    else Dxy x.1 x.2 (fun w => (V s w).1) z * Dxy (i - x.1 + 1) (j - x.2) (u s) z +
         Dxy x.1 x.2 (fun w => (V s w).2) z * Dxy (i - x.1) (j - x.2 + 1) (u s) z
  have hpt : ∀ z, (commTerm V u i j s z) ^ 2 ≤
      K_bin * ∑ x ∈ P, ((Nat.choose i x.1 : ℝ) * (Nat.choose j x.2 : ℝ)) * (termF x z) ^ 2 := by
    intro z
    have hrew : commTerm V u i j s z = ∑ x ∈ P, ((Nat.choose i x.1 : ℝ) * (Nat.choose j x.2 : ℝ)) * termF x z := by
      dsimp only [commTerm, bsCommTerm]
      rw [Finset.sum_product]; refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
      dsimp [termF]; split_ifs <;> ring
    rw [hrew]
    refine (hfin_cs P (fun x : ℕ × ℕ => (Nat.choose i x.1 : ℝ) * (Nat.choose j x.2 : ℝ)) (fun x : ℕ × ℕ => termF x z)
      (fun x _ => mul_nonneg (Nat.cast_nonneg (i.choose x.1)) (Nat.cast_nonneg (j.choose x.2)))).trans
      (mul_le_mul_of_nonneg_right hP_sum
        (Finset.sum_nonneg fun x _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg (i.choose x.1)) (Nat.cast_nonneg (j.choose x.2))) (sq_nonneg (termF x z))))
  have hterm_L2 : ∀ x ∈ P, Integrable (fun z => (termF x z) ^ 2) volume ∧
      ∫ z, (termF x z) ^ 2 ≤ (2 * BV * M_u) ^ 2 := by
    intro x hx
    have hp_le : x.1 ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_product.mp hx).1)
    have hq_le : x.2 ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_product.mp hx).2)
    by_cases h00 : x.1 = 0 ∧ x.2 = 0
    · simp only [termF, h00, and_self, ite_true, zero_pow two_ne_zero]
      exact ⟨integrable_zero _ _ _, by simp; positivity⟩
    · have hVx := hD_vec_bd V BV hVs hVb s hs x.1 x.2 (by omega)
      have h1_L2 := hD_u_L2 s hs (i - x.1 + 1) (j - x.2) (by omega)
      have h2_L2 := hD_u_L2 s hs (i - x.1) (j - x.2 + 1) (by omega)
      have hpt2 : ∀ z, (termF x z) ^ 2 ≤ 2 * BV ^ 2 * ((Dxy (i - x.1 + 1) (j - x.2) (u s) z) ^ 2 +
          (Dxy (i - x.1) (j - x.2 + 1) (u s) z) ^ 2) := fun z => by
        simp only [termF, h00, ite_false]
        have h1 := pow_le_pow_left₀ (abs_nonneg _) (hVx z).1 2
        have h2 := pow_le_pow_left₀ (abs_nonneg _) (hVx z).2 2
        rw [sq_abs] at h1 h2
        nlinarith [sq_nonneg (Dxy x.1 x.2 (fun w => (V s w).1) z * Dxy (i - x.1 + 1) (j - x.2) (u s) z -
          Dxy x.1 x.2 (fun w => (V s w).2) z * Dxy (i - x.1) (j - x.2 + 1) (u s) z),
          mul_le_mul_of_nonneg_right h1 (sq_nonneg (Dxy (i - x.1 + 1) (j - x.2) (u s) z)),
          mul_le_mul_of_nonneg_right h2 (sq_nonneg (Dxy (i - x.1) (j - x.2 + 1) (u s) z))]
      have hct : Continuous (fun z => termF x z) := by
        simp only [termF, h00, ite_false]
        exact ((continuous_Dxy x.1 x.2 (contDiff_fst.comp ((hVs s hs).of_le (by exact_mod_cast (by omega : x.1 + x.2 ≤ m + 1))))).mul
          (continuous_Dxy (i - x.1 + 1) (j - x.2) ((hu_sm s hs).of_le (by exact_mod_cast (by omega : i - x.1 + 1 + (j - x.2) ≤ m + 2))))).add
          ((continuous_Dxy x.1 x.2 (contDiff_snd.comp ((hVs s hs).of_le (by exact_mod_cast (by omega : x.1 + x.2 ≤ m + 1))))).mul
          (continuous_Dxy (i - x.1) (j - x.2 + 1) ((hu_sm s hs).of_le (by exact_mod_cast (by omega : i - x.1 + (j - x.2 + 1) ≤ m + 2)))))
      have hint : Integrable (fun z => (termF x z) ^ 2) volume :=
        ((h1_L2.1.add h2_L2.1).const_mul (2 * BV ^ 2)).mono' (hct.pow 2).aestronglyMeasurable
          (Eventually.of_forall fun z => by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hpt2 z)
      refine ⟨hint, ?_⟩
      calc ∫ z, (termF x z) ^ 2
          ≤ ∫ z, 2 * BV ^ 2 * ((Dxy (i - x.1 + 1) (j - x.2) (u s) z) ^ 2 + (Dxy (i - x.1) (j - x.2 + 1) (u s) z) ^ 2) :=
            integral_mono hint ((h1_L2.1.add h2_L2.1).const_mul _) hpt2
        _ = 2 * BV ^ 2 * ((∫ z, (Dxy (i - x.1 + 1) (j - x.2) (u s) z) ^ 2) + ∫ z, (Dxy (i - x.1) (j - x.2 + 1) (u s) z) ^ 2) := by
            rw [integral_const_mul, integral_add h1_L2.1 h2_L2.1]
        _ ≤ 2 * BV ^ 2 * (M_u ^ 2 + M_u ^ 2) := mul_le_mul_of_nonneg_left (add_le_add h1_L2.2 h2_L2.2) (by positivity)
        _ = (2 * BV * M_u) ^ 2 := by ring
  have hdom_int : Integrable (fun z => K_bin * ∑ x ∈ P, ((Nat.choose i x.1 : ℝ) * (Nat.choose j x.2 : ℝ)) * (termF x z) ^ 2) volume :=
    (integrable_sum P fun x hx => (hterm_L2 x hx).1.const_mul _).const_mul K_bin
  have hc_comm : Continuous (fun z => commTerm V u i j s z) := by
    dsimp only [commTerm, bsCommTerm]
    refine continuous_sum _ fun p hp => continuous_sum _ fun q hq => ?_
    have hp_le : p ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
    have hq_le : q ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
    by_cases h00 : p = 0 ∧ q = 0
    · simp only [h00, and_self, ite_true]; exact continuous_const
    · simp only [h00, ite_false]
      refine continuous_const.mul ?_
      exact (((continuous_Dxy p q (contDiff_fst.comp ((hVs s hs).of_le (by exact_mod_cast (by omega : p + q ≤ m + 1))))).mul
        (continuous_Dxy (i - p + 1) (j - q) ((hu_sm s hs).of_le (by exact_mod_cast (by omega : i - p + 1 + (j - q) ≤ m + 2))))).add
        ((continuous_Dxy p q (contDiff_snd.comp ((hVs s hs).of_le (by exact_mod_cast (by omega : p + q ≤ m + 1))))).mul
        (continuous_Dxy (i - p) (j - q + 1) ((hu_sm s hs).of_le (by exact_mod_cast (by omega : i - p + (j - q + 1) ≤ m + 2))))))
  have hint_c : Integrable (fun z => (commTerm V u i j s z) ^ 2) volume :=
    hdom_int.mono' (hc_comm.pow 2).aestronglyMeasurable
      (Eventually.of_forall fun z => by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hpt z)
  refine ⟨?_, hint_c⟩
  calc ∫ z, (commTerm V u i j s z) ^ 2
      ≤ ∫ z, K_bin * ∑ x ∈ P, ((Nat.choose i x.1 : ℝ) * (Nat.choose j x.2 : ℝ)) * (termF x z) ^ 2 :=
        integral_mono hint_c hdom_int hpt
    _ = K_bin * ∑ x ∈ P, ((Nat.choose i x.1 : ℝ) * (Nat.choose j x.2 : ℝ)) * ∫ z, (termF x z) ^ 2 := by
        rw [integral_const_mul, integral_sum P fun x hx => (hterm_L2 x hx).1.const_mul _]
        congr 1; refine Finset.sum_congr rfl fun x _ => integral_const_mul _ _
    _ ≤ K_bin * ∑ x ∈ P, ((Nat.choose i x.1 : ℝ) * (Nat.choose j x.2 : ℝ)) * (2 * BV * M_u) ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x hx =>
          mul_le_mul_of_nonneg_left (hterm_L2 x hx).2 (by positivity)) (by positivity)
    _ ≤ K_bin * (K_bin * (2 * BV * M_u) ^ 2) := by
        rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hP_sum (sq_nonneg _)) (by positivity)
    _ = (2 * K_bin * BV * M_u) ^ 2 := by ring

private lemma bs_We_L2 {m : ℕ} {C_cz : ℝ} (_hCcz_pos : 0 < C_cz)
    {t₁ t₂ M_nu M_We M_u : ℝ} (_hMnu : 0 ≤ M_nu) (_hMWe : 0 ≤ M_We) (_hMu : 0 ≤ M_u)
    {V_nl : ℝ → ℝ × ℝ → ℝ × ℝ} {W_e u : ℝ → ℝ × ℝ → ℝ}
    (hVnl_sm : ∀ s ∈ Icc t₁ t₂, ContDiff ℝ (m + 1 : ℕ) (V_nl s))
    (hWe_sm : ∀ s ∈ Icc t₁ t₂, ContDiff ℝ (m + 2 : ℕ) (W_e s))
    (hWe_bd : ∀ s ∈ Icc t₁ t₂, ∀ r ≤ m + 1, ∀ z, ‖iteratedFDeriv ℝ r (W_e s) z‖ ≤ M_We)
    (hD_u_L2 : ∀ s ∈ Icc t₁ t₂, ∀ a b, a + b ≤ m + 1 →
      Integrable (fun z => (Dxy a b (u s) z) ^ 2) volume ∧ ∫ z, (Dxy a b (u s) z) ^ 2 ≤ M_u ^ 2)
    (hD_Vnl_L2 : ∀ s ∈ Icc t₁ t₂, ∀ p q, p + q ≤ m →
      (Integrable (fun z => (Dxy p q (fun w => (V_nl s w).1) z) ^ 2) volume ∧
       ∫ z, (Dxy p q (fun w => (V_nl s w).1) z) ^ 2 ≤ (M_nu * √C_cz) ^ 2 * ∫ z, (Dxy p q (u s) z) ^ 2) ∧
      (Integrable (fun z => (Dxy p q (fun w => (V_nl s w).2) z) ^ 2) volume ∧
       ∫ z, (Dxy p q (fun w => (V_nl s w).2) z) ^ 2 ≤ (M_nu * √C_cz) ^ 2 * ∫ z, (Dxy p q (u s) z) ^ 2))
    {i j : ℕ} (hij : i + j ≤ m) {s : ℝ} (hs : s ∈ Icc t₁ t₂) :
    let K_bin : ℝ := (2 : ℝ) ^ m
    Integrable (fun z => (Dxy i j (fun w => fderiv ℝ (W_e s) w (V_nl s w)) z) ^ 2) volume ∧
    ∫ z, (Dxy i j (fun w => fderiv ℝ (W_e s) w (V_nl s w)) z) ^ 2 ≤ (2 * K_bin * (M_nu * √C_cz) * M_We * M_u) ^ 2 := by
  intro K_bin
  have hbin_le : (∑ p ∈ Finset.range (i + 1), ∑ q ∈ Finset.range (j + 1), (Nat.choose i p : ℝ) * (Nat.choose j q : ℝ)) ≤ K_bin := by
    have h1 : ∑ p ∈ Finset.range (i + 1), ∑ q ∈ Finset.range (j + 1), (Nat.choose i p : ℝ) * (Nat.choose j q : ℝ) =
        (∑ p ∈ Finset.range (i + 1), (Nat.choose i p : ℝ)) * (∑ q ∈ Finset.range (j + 1), (Nat.choose j q : ℝ)) := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun p _ => (Finset.mul_sum _ _ _).symm
    rw [h1]
    have hci : ∑ p ∈ Finset.range (i + 1), (Nat.choose i p : ℝ) = (2 : ℝ) ^ i := by exact_mod_cast Nat.sum_range_choose i
    have hcj : ∑ q ∈ Finset.range (j + 1), (Nat.choose j q : ℝ) = (2 : ℝ) ^ j := by exact_mod_cast Nat.sum_range_choose j
    rw [hci, hcj, ← pow_add]; exact pow_le_pow_right₀ (by norm_num) hij
  have hfin_cs : ∀ {ι : Type} (S : Finset ι) (c : ι → ℝ) (f : ι → ℝ), (∀ x ∈ S, 0 ≤ c x) →
      (∑ x ∈ S, c x * f x) ^ 2 ≤ (∑ x ∈ S, c x) * ∑ x ∈ S, c x * (f x) ^ 2 := by
    intro ι S c f hc
    have h1 : (∑ x ∈ S, √(c x) * (√(c x) * f x)) ^ 2 ≤
        (∑ x ∈ S, (√(c x)) ^ 2) * ∑ x ∈ S, (√(c x) * f x) ^ 2 := Finset.sum_mul_sq_le_sq_mul_sq S _ _
    have hrew1 : ∀ x ∈ S, √(c x) * (√(c x) * f x) = c x * f x := fun x hx => by
      rw [← mul_assoc, Real.mul_self_sqrt (hc x hx)]
    have hrew2 : ∀ x ∈ S, (√(c x)) ^ 2 = c x := fun x hx => Real.sq_sqrt (hc x hx)
    have hrew3 : ∀ x ∈ S, (√(c x) * f x) ^ 2 = c x * (f x) ^ 2 := fun x hx => by
      rw [mul_pow, Real.sq_sqrt (hc x hx)]
    rwa [Finset.sum_congr rfl hrew1, Finset.sum_congr rfl hrew2, Finset.sum_congr rfl hrew3] at h1
  let P := Finset.range (i + 1) ×ˢ Finset.range (j + 1)
  have hP_sum : ∑ x ∈ P, (Nat.choose i x.1 : ℝ) * (Nat.choose j x.2 : ℝ) ≤ K_bin := by
    rw [Finset.sum_product]; exact hbin_le
  let termW : ℕ × ℕ → ℝ × ℝ → ℝ := fun x z =>
    Dxy x.1 x.2 (fun w => (V_nl s w).1) z * Dxy (i - x.1 + 1) (j - x.2) (W_e s) z +
    Dxy x.1 x.2 (fun w => (V_nl s w).2) z * Dxy (i - x.1) (j - x.2 + 1) (W_e s) z
  have hrew : ∀ z, Dxy i j (fun w => fderiv ℝ (W_e s) w (V_nl s w)) z =
      ∑ x ∈ P, ((Nat.choose i x.1 : ℝ) * (Nat.choose j x.2 : ℝ)) * termW x z := fun z => by
    rw [Dxy_transport_comm i j ((hVnl_sm s hs).of_le (by exact_mod_cast (by omega : i + j ≤ m + 1)))
      ((hWe_sm s hs).of_le (by exact_mod_cast (by omega : i + j + 1 ≤ m + 2))) z, Finset.sum_product]
    have h00_eq : fderiv ℝ (Dxy i j (W_e s)) z (V_nl s z) =
        (Nat.choose i 0 : ℝ) * (Nat.choose j 0 : ℝ) * termW (0, 0) z := by
      have hsp : V_nl s z = (V_nl s z).1 • ((1 : ℝ), (0 : ℝ)) + (V_nl s z).2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
      conv_lhs => rw [hsp]
      simp only [map_add, map_smul, smul_eq_mul, termW, Nat.choose_zero_right, Nat.cast_one, one_mul, Dxy_zero_zero, Nat.sub_zero]
      rw [← congr_fun (partialX_Dxy i j ((hWe_sm s hs).of_le (by exact_mod_cast (by omega : i + j + 1 ≤ m + 2)))) z, Dxy_succ_right]; rfl
    rw [h00_eq, ← finset_double_sum_split_zero i j (fun p q =>
      (Nat.choose i p : ℝ) * (Nat.choose j q : ℝ) * termW (p, q) z)]
  have hpt : ∀ z, (Dxy i j (fun w => fderiv ℝ (W_e s) w (V_nl s w)) z) ^ 2 ≤
      K_bin * ∑ x ∈ P, ((Nat.choose i x.1 : ℝ) * (Nat.choose j x.2 : ℝ)) * (termW x z) ^ 2 := fun z => by
    rw [hrew z]
    exact (hfin_cs P (fun x : ℕ × ℕ => (Nat.choose i x.1 : ℝ) * (Nat.choose j x.2 : ℝ)) (fun x : ℕ × ℕ => termW x z)
      (fun x _ => mul_nonneg (Nat.cast_nonneg (i.choose x.1)) (Nat.cast_nonneg (j.choose x.2)))).trans (mul_le_mul_of_nonneg_right hP_sum
        (Finset.sum_nonneg fun x _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg (i.choose x.1)) (Nat.cast_nonneg (j.choose x.2))) (sq_nonneg (termW x z))))
  have hterm_L2 : ∀ x ∈ P, Integrable (fun z => (termW x z) ^ 2) volume ∧
      ∫ z, (termW x z) ^ 2 ≤ (2 * (M_nu * √C_cz) * M_We * M_u) ^ 2 := by
    intro x hx
    have hp_le : x.1 ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_product.mp hx).1)
    have hq_le : x.2 ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_product.mp hx).2)
    have hVpq := hD_Vnl_L2 s hs x.1 x.2 (by omega)
    have hupq := hD_u_L2 s hs x.1 x.2 (by omega)
    have hpt2 : ∀ z, (termW x z) ^ 2 ≤ 2 * M_We ^ 2 * ((Dxy x.1 x.2 (fun w => (V_nl s w).1) z) ^ 2 +
        (Dxy x.1 x.2 (fun w => (V_nl s w).2) z) ^ 2) := fun z => by
      have h1 : |Dxy (i - x.1 + 1) (j - x.2) (W_e s) z| ≤ M_We :=
        (abs_Dxy_le_norm_iteratedFDeriv _ _ ((hWe_sm s hs).of_le (by exact_mod_cast (by omega : i - x.1 + 1 + (j - x.2) ≤ m + 2))) z).trans
          (hWe_bd s hs _ (by omega) z)
      have h2 : |Dxy (i - x.1) (j - x.2 + 1) (W_e s) z| ≤ M_We :=
        (abs_Dxy_le_norm_iteratedFDeriv _ _ ((hWe_sm s hs).of_le (by exact_mod_cast (by omega : i - x.1 + (j - x.2 + 1) ≤ m + 2))) z).trans
          (hWe_bd s hs _ (by omega) z)
      have h1s := pow_le_pow_left₀ (abs_nonneg _) h1 2; rw [sq_abs] at h1s
      have h2s := pow_le_pow_left₀ (abs_nonneg _) h2 2; rw [sq_abs] at h2s
      dsimp [termW]
      nlinarith [sq_nonneg (Dxy x.1 x.2 (fun w => (V_nl s w).1) z * Dxy (i - x.1 + 1) (j - x.2) (W_e s) z -
        Dxy x.1 x.2 (fun w => (V_nl s w).2) z * Dxy (i - x.1) (j - x.2 + 1) (W_e s) z),
        mul_le_mul_of_nonneg_left h1s (sq_nonneg (Dxy x.1 x.2 (fun w => (V_nl s w).1) z)),
        mul_le_mul_of_nonneg_left h2s (sq_nonneg (Dxy x.1 x.2 (fun w => (V_nl s w).2) z))]
    have hct : Continuous (fun z => termW x z) :=
      ((continuous_Dxy x.1 x.2 (contDiff_fst.comp ((hVnl_sm s hs).of_le (by exact_mod_cast (by omega : x.1 + x.2 ≤ m + 1))))).mul
        (continuous_Dxy (i - x.1 + 1) (j - x.2) ((hWe_sm s hs).of_le (by exact_mod_cast (by omega : i - x.1 + 1 + (j - x.2) ≤ m + 2))))).add
        ((continuous_Dxy x.1 x.2 (contDiff_snd.comp ((hVnl_sm s hs).of_le (by exact_mod_cast (by omega : x.1 + x.2 ≤ m + 1))))).mul
        (continuous_Dxy (i - x.1) (j - x.2 + 1) ((hWe_sm s hs).of_le (by exact_mod_cast (by omega : i - x.1 + (j - x.2 + 1) ≤ m + 2)))))
    have hint : Integrable (fun z => (termW x z) ^ 2) volume :=
      ((hVpq.1.1.add hVpq.2.1).const_mul (2 * M_We ^ 2)).mono' (hct.pow 2).aestronglyMeasurable
        (Eventually.of_forall fun z => by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hpt2 z)
    refine ⟨hint, ?_⟩
    calc ∫ z, (termW x z) ^ 2
        ≤ ∫ z, 2 * M_We ^ 2 * ((Dxy x.1 x.2 (fun w => (V_nl s w).1) z) ^ 2 + (Dxy x.1 x.2 (fun w => (V_nl s w).2) z) ^ 2) :=
          integral_mono hint ((hVpq.1.1.add hVpq.2.1).const_mul _) hpt2
      _ = 2 * M_We ^ 2 * ((∫ z, (Dxy x.1 x.2 (fun w => (V_nl s w).1) z) ^ 2) + ∫ z, (Dxy x.1 x.2 (fun w => (V_nl s w).2) z) ^ 2) := by
          rw [integral_const_mul, integral_add hVpq.1.1 hVpq.2.1]
      _ ≤ 2 * M_We ^ 2 * ((M_nu * √C_cz) ^ 2 * M_u ^ 2 + (M_nu * √C_cz) ^ 2 * M_u ^ 2) := by
          have h1 := hVpq.1.2.trans (mul_le_mul_of_nonneg_left hupq.2 (sq_nonneg _))
          have h2 := hVpq.2.2.trans (mul_le_mul_of_nonneg_left hupq.2 (sq_nonneg _))
          exact mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by positivity)
      _ = (2 * (M_nu * √C_cz) * M_We * M_u) ^ 2 := by ring
  have hdom_int : Integrable (fun z => K_bin * ∑ x ∈ P, ((Nat.choose i x.1 : ℝ) * (Nat.choose j x.2 : ℝ)) * (termW x z) ^ 2) volume :=
    (integrable_sum P fun x hx => (hterm_L2 x hx).1.const_mul _).const_mul K_bin
  have hcW : Continuous (fun z => Dxy i j (fun w => fderiv ℝ (W_e s) w (V_nl s w)) z) := by
    have hrew' : (fun z => Dxy i j (fun w => fderiv ℝ (W_e s) w (V_nl s w)) z) =
        fun z => ∑ x ∈ P, ((Nat.choose i x.1 : ℝ) * (Nat.choose j x.2 : ℝ)) * termW x z := funext hrew
    rw [hrew']
    refine continuous_sum P fun x hx => continuous_const.mul ?_
    have hp_le : x.1 ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_product.mp hx).1)
    have hq_le : x.2 ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_product.mp hx).2)
    exact ((continuous_Dxy x.1 x.2 (contDiff_fst.comp ((hVnl_sm s hs).of_le (by exact_mod_cast (by omega : x.1 + x.2 ≤ m + 1))))).mul
      (continuous_Dxy (i - x.1 + 1) (j - x.2) ((hWe_sm s hs).of_le (by exact_mod_cast (by omega : i - x.1 + 1 + (j - x.2) ≤ m + 2))))).add
      ((continuous_Dxy x.1 x.2 (contDiff_snd.comp ((hVnl_sm s hs).of_le (by exact_mod_cast (by omega : x.1 + x.2 ≤ m + 1))))).mul
      (continuous_Dxy (i - x.1) (j - x.2 + 1) ((hWe_sm s hs).of_le (by exact_mod_cast (by omega : i - x.1 + (j - x.2 + 1) ≤ m + 2)))))
  have hintW : Integrable (fun z => (Dxy i j (fun w => fderiv ℝ (W_e s) w (V_nl s w)) z) ^ 2) volume :=
    hdom_int.mono' (hcW.pow 2).aestronglyMeasurable
      (Eventually.of_forall fun z => by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hpt z)
  refine ⟨hintW, ?_⟩
  calc ∫ z, (Dxy i j (fun w => fderiv ℝ (W_e s) w (V_nl s w)) z) ^ 2
      ≤ ∫ z, K_bin * ∑ x ∈ P, ((Nat.choose i x.1 : ℝ) * (Nat.choose j x.2 : ℝ)) * (termW x z) ^ 2 :=
        integral_mono hintW hdom_int hpt
    _ = K_bin * ∑ x ∈ P, ((Nat.choose i x.1 : ℝ) * (Nat.choose j x.2 : ℝ)) * ∫ z, (termW x z) ^ 2 := by
        rw [integral_const_mul, integral_sum P fun x hx => (hterm_L2 x hx).1.const_mul _]
        congr 1; refine Finset.sum_congr rfl fun x _ => integral_const_mul _ _
    _ ≤ K_bin * (K_bin * (2 * (M_nu * √C_cz) * M_We * M_u) ^ 2) := by
        have hsum := Finset.sum_le_sum fun x hx =>
          mul_le_mul_of_nonneg_left (hterm_L2 x hx).2
            (mul_nonneg (Nat.cast_nonneg (i.choose x.1)) (Nat.cast_nonneg (j.choose x.2)))
        rw [← Finset.sum_mul] at hsum
        exact mul_le_mul_of_nonneg_left (hsum.trans (mul_le_mul_of_nonneg_right hP_sum (sq_nonneg _)))
          (show 0 ≤ K_bin by dsimp [K_bin]; positivity)
    _ = (2 * K_bin * (M_nu * √C_cz) * M_We * M_u) ^ 2 := by ring

private lemma sq_alt6_le (a b c d e f : ℝ) :
    (a - b - c - d - e + f) ^ 2 ≤ 6 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + e ^ 2 + f ^ 2) := by
  have hid : 6 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + e ^ 2 + f ^ 2) - (a - b - c - d - e + f) ^ 2 =
      (a + b) ^ 2 + (a + c) ^ 2 + (a + d) ^ 2 + (a + e) ^ 2 + (a - f) ^ 2 +
      (b - c) ^ 2 + (b - d) ^ 2 + (b - e) ^ 2 + (b + f) ^ 2 +
      (c - d) ^ 2 + (c - e) ^ 2 + (c + f) ^ 2 +
      (d - e) ^ 2 + (d + f) ^ 2 + (e + f) ^ 2 := by ring
  have hnn : 0 ≤ 6 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + e ^ 2 + f ^ 2) - (a - b - c - d - e + f) ^ 2 := by
    rw [hid]; positivity
  linarith

private lemma six_sum_sq_le (x1 x2 x3 x4 x5 x6 : ℝ)
    (h1 : 0 ≤ x1) (h2 : 0 ≤ x2) (h3 : 0 ≤ x3) (h4 : 0 ≤ x4) (h5 : 0 ≤ x5) (h6 : 0 ≤ x6) :
    6 * (x1 ^ 2 + x2 ^ 2 + x3 ^ 2 + x4 ^ 2 + x5 ^ 2 + x6 ^ 2) ≤ (6 * (x1 + x2 + x3 + x4 + x5 + x6)) ^ 2 := by
  have hid : (x1 + x2 + x3 + x4 + x5 + x6) ^ 2 - (x1 ^ 2 + x2 ^ 2 + x3 ^ 2 + x4 ^ 2 + x5 ^ 2 + x6 ^ 2) =
      2 * (x1 * x2 + x1 * x3 + x1 * x4 + x1 * x5 + x1 * x6 +
           x2 * x3 + x2 * x4 + x2 * x5 + x2 * x6 +
           x3 * x4 + x3 * x5 + x3 * x6 + x4 * x5 + x4 * x6 + x5 * x6) := by ring
  have hnn : 0 ≤ (x1 + x2 + x3 + x4 + x5 + x6) ^ 2 - (x1 ^ 2 + x2 ^ 2 + x3 ^ 2 + x4 ^ 2 + x5 ^ 2 + x6 ^ 2) := by
    rw [hid]; positivity
  have hsq : 0 ≤ (x1 + x2 + x3 + x4 + x5 + x6) ^ 2 := sq_nonneg _
  linarith

private lemma L2_alt6_le {T1 T2 T3 T4 T5 T6 : ℝ × ℝ → ℝ} {B1 B2 B3 B4 B5 B6 : ℝ}
    (hB1 : 0 ≤ B1) (hB2 : 0 ≤ B2) (hB3 : 0 ≤ B3) (hB4 : 0 ≤ B4) (hB5 : 0 ≤ B5) (hB6 : 0 ≤ B6)
    (h1 : Integrable (fun z => (T1 z) ^ 2) volume ∧ ∫ z, (T1 z) ^ 2 ≤ B1 ^ 2)
    (h2 : Integrable (fun z => (T2 z) ^ 2) volume ∧ ∫ z, (T2 z) ^ 2 ≤ B2 ^ 2)
    (h3 : Integrable (fun z => (T3 z) ^ 2) volume ∧ ∫ z, (T3 z) ^ 2 ≤ B3 ^ 2)
    (h4 : Integrable (fun z => (T4 z) ^ 2) volume ∧ ∫ z, (T4 z) ^ 2 ≤ B4 ^ 2)
    (h5 : Integrable (fun z => (T5 z) ^ 2) volume ∧ ∫ z, (T5 z) ^ 2 ≤ B5 ^ 2)
    (h6 : Integrable (fun z => (T6 z) ^ 2) volume ∧ ∫ z, (T6 z) ^ 2 ≤ B6 ^ 2)
    {g : ℝ × ℝ → ℝ} (hg_c : Continuous g)
    (hg_eq : ∀ z, g z = T1 z - T2 z - T3 z - T4 z - T5 z + T6 z) :
    Integrable (fun z => (g z) ^ 2) volume ∧
    ∫ z, (g z) ^ 2 ≤ (6 * (B1 + B2 + B3 + B4 + B5 + B6)) ^ 2 := by
  have hi12 : Integrable (fun z => (T1 z) ^ 2 + (T2 z) ^ 2) volume := h1.1.add h2.1
  have hi123 : Integrable (fun z => (T1 z) ^ 2 + (T2 z) ^ 2 + (T3 z) ^ 2) volume := hi12.add h3.1
  have hi1234 : Integrable (fun z => (T1 z) ^ 2 + (T2 z) ^ 2 + (T3 z) ^ 2 + (T4 z) ^ 2) volume := hi123.add h4.1
  have hi12345 : Integrable (fun z => (T1 z) ^ 2 + (T2 z) ^ 2 + (T3 z) ^ 2 + (T4 z) ^ 2 + (T5 z) ^ 2) volume := hi1234.add h5.1
  have hi_all : Integrable (fun z => (T1 z) ^ 2 + (T2 z) ^ 2 + (T3 z) ^ 2 + (T4 z) ^ 2 + (T5 z) ^ 2 + (T6 z) ^ 2) volume := hi12345.add h6.1
  have hdom : Integrable (fun z => 6 * ((T1 z) ^ 2 + (T2 z) ^ 2 + (T3 z) ^ 2 + (T4 z) ^ 2 + (T5 z) ^ 2 + (T6 z) ^ 2)) volume := hi_all.const_mul 6
  have hpt : ∀ z, (g z) ^ 2 ≤ 6 * ((T1 z) ^ 2 + (T2 z) ^ 2 + (T3 z) ^ 2 + (T4 z) ^ 2 + (T5 z) ^ 2 + (T6 z) ^ 2) := fun z => by
    rw [hg_eq z]; exact sq_alt6_le _ _ _ _ _ _
  have hint_g : Integrable (fun z => (g z) ^ 2) volume :=
    hdom.mono' (hg_c.pow 2).aestronglyMeasurable
      (Eventually.of_forall fun z => by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hpt z)
  refine ⟨hint_g, ?_⟩
  calc ∫ z, (g z) ^ 2
      ≤ ∫ z, 6 * ((T1 z) ^ 2 + (T2 z) ^ 2 + (T3 z) ^ 2 + (T4 z) ^ 2 + (T5 z) ^ 2 + (T6 z) ^ 2) :=
        integral_mono hint_g hdom hpt
    _ = 6 * ((∫ z, (T1 z) ^ 2) + (∫ z, (T2 z) ^ 2) + (∫ z, (T3 z) ^ 2) +
          (∫ z, (T4 z) ^ 2) + (∫ z, (T5 z) ^ 2) + (∫ z, (T6 z) ^ 2)) := by
        rw [integral_const_mul, integral_add hi12345 h6.1, integral_add hi1234 h5.1,
          integral_add hi123 h4.1, integral_add hi12 h3.1, integral_add h1.1 h2.1]
    _ ≤ 6 * (B1 ^ 2 + B2 ^ 2 + B3 ^ 2 + B4 ^ 2 + B5 ^ 2 + B6 ^ 2) :=
        mul_le_mul_of_nonneg_left (add_le_add (add_le_add (add_le_add (add_le_add
          (add_le_add h1.2 h2.2) h3.2) h4.2) h5.2) h6.2) (by norm_num)
    _ ≤ (6 * (B1 + B2 + B3 + B4 + B5 + B6)) ^ 2 := six_sum_sq_le B1 B2 B3 B4 B5 B6 hB1 hB2 hB3 hB4 hB5 hB6

private lemma bs_g_ij_L2 {m : ℕ} {C_cz : ℝ} (hCcz_pos : 0 < C_cz)
    {M F : ℝ → Mat2} {t₁ t₂ M_bS M_Vbg M_nu M_We M_Fsrc M_u B_Kd M_chi : ℝ}
    (hMbS : 0 ≤ M_bS) (hMVbg : 0 ≤ M_Vbg) (hMnu : 0 ≤ M_nu) (hMWe : 0 ≤ M_We)
    (hMFsrc : 0 ≤ M_Fsrc) (hMu : 0 ≤ M_u) (hBKd_nn : 0 ≤ B_Kd)
    (hM_chi : ∀ s ∈ Icc t₁ t₂, ‖Frame.chi M F s‖ ≤ M_chi)
    (hbS_bd : ∀ s ∈ Icc t₁ t₂, |Frame.bStar M F s| ≤ M_bS)
    {V_bg V_nl : ℝ → ℝ × ℝ → ℝ × ℝ} {W_e F_src u : ℝ → ℝ × ℝ → ℝ}
    (hVbg_sm : ∀ s ∈ Icc t₁ t₂, ContDiff ℝ (m + 1 : ℕ) (V_bg s))
    (hVbg_bd : ∀ s ∈ Icc t₁ t₂, ∀ r ≤ m + 1, ∀ z, ‖iteratedFDeriv ℝ r (V_bg s) z‖ ≤ M_Vbg)
    (hVnl_sm : ∀ s ∈ Icc t₁ t₂, ContDiff ℝ (m + 1 : ℕ) (V_nl s))
    (hVnl_bd : ∀ s ∈ Icc t₁ t₂, ∀ r ≤ m + 1, ∀ z, ‖iteratedFDeriv ℝ r (V_nl s) z‖ ≤ M_nu * B_Kd)
    (hWe_sm : ∀ s ∈ Icc t₁ t₂, ContDiff ℝ (m + 2 : ℕ) (W_e s))
    (hWe_bd : ∀ s ∈ Icc t₁ t₂, ∀ r ≤ m + 1, ∀ z, ‖iteratedFDeriv ℝ r (W_e s) z‖ ≤ M_We)
    (hFsrc_sm : ∀ s ∈ Icc t₁ t₂, ContDiff ℝ (m + 1 : ℕ) (F_src s))
    (hFsrc_Hm : ∀ s ∈ Icc t₁ t₂, HkPlaneLe m (F_src s) M_Fsrc)
    (hu_sm : ∀ s ∈ Icc t₁ t₂, ContDiff ℝ (m + 2 : ℕ) (u s))
    (_hWe_Vnl_c : ∀ i j, i + j ≤ m → ContinuousOn (fun q : ℝ × (ℝ × ℝ) => Dxy i j (fun w => fderiv ℝ (W_e q.1) w (V_nl q.1 w)) q.2) (Icc t₁ t₂ ×ˢ univ))
    (hg_c : ∀ i j, i + j ≤ m → ContinuousOn (fun q : ℝ × (ℝ × ℝ) => bsGij M F V_bg V_nl W_e F_src u i j q.1 q.2) (Icc t₁ t₂ ×ˢ univ))
    (hD_u_L2 : ∀ s ∈ Icc t₁ t₂, ∀ a b, a + b ≤ m + 1 →
      Integrable (fun z => (Dxy a b (u s) z) ^ 2) volume ∧ ∫ z, (Dxy a b (u s) z) ^ 2 ≤ M_u ^ 2)
    (hD_Vnl_L2 : ∀ s ∈ Icc t₁ t₂, ∀ p q, p + q ≤ m →
      (Integrable (fun z => (Dxy p q (fun w => (V_nl s w).1) z) ^ 2) volume ∧
       ∫ z, (Dxy p q (fun w => (V_nl s w).1) z) ^ 2 ≤ (M_nu * √C_cz) ^ 2 * ∫ z, (Dxy p q (u s) z) ^ 2) ∧
      (Integrable (fun z => (Dxy p q (fun w => (V_nl s w).2) z) ^ 2) volume ∧
       ∫ z, (Dxy p q (fun w => (V_nl s w).2) z) ^ 2 ≤ (M_nu * √C_cz) ^ 2 * ∫ z, (Dxy p q (u s) z) ^ 2))
    {i j : ℕ} (hij : i + j ≤ m) {s : ℝ} (hs : s ∈ Icc t₁ t₂) :
    let K_bin : ℝ := (2 : ℝ) ^ m
    let M_g_ij : ℝ := 6 * ((2 * (i : ℝ) * max M_chi 0 + (j : ℝ) * M_bS + 2 * K_bin * M_Vbg +
        2 * K_bin * (M_nu * B_Kd)) * M_u + 2 * K_bin * (M_nu * √C_cz) * M_We * M_u + M_Fsrc)
    Integrable (fun z => (bsGij M F V_bg V_nl W_e F_src u i j s z) ^ 2) volume ∧
    ∫ z, (bsGij M F V_bg V_nl W_e F_src u i j s z) ^ 2 ≤ M_g_ij ^ 2 := by
  intro K_bin M_g_ij
  have hT3_L2 := bs_comm_L2 hMu hMVbg hVbg_sm hVbg_bd hu_sm hD_u_L2 hij hs
  have hT4_L2 := bs_comm_L2 hMu (mul_nonneg hMnu hBKd_nn) hVnl_sm hVnl_bd hu_sm hD_u_L2 hij hs
  have hWe_L2 := bs_We_L2 hCcz_pos hMnu hMWe hMu hVnl_sm hWe_sm hWe_bd hD_u_L2 hD_Vnl_L2 hij hs
  have hFsrc_L2 : Integrable (fun z => (Dxy i j (F_src s) z) ^ 2) volume ∧ ∫ z, (Dxy i j (F_src s) z) ^ 2 ≤ M_Fsrc ^ 2 := by
    have hsm : ContDiff ℝ (i + j : ℕ) (F_src s) := (hFsrc_sm s hs).of_le (by exact_mod_cast (by omega : i + j ≤ m + 1))
    have hle : ∀ z, (Dxy i j (F_src s) z) ^ 2 ≤ ‖iteratedFDeriv ℝ (i + j) (F_src s) z‖ ^ 2 := fun z => by
      rw [← sq_abs (Dxy i j (F_src s) z)]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_Dxy_le_norm_iteratedFDeriv i j hsm z) 2
    have hint : Integrable (fun z => (Dxy i j (F_src s) z) ^ 2) volume :=
      ((hFsrc_Hm s hs).2 (i + j) hij).1.mono' ((continuous_Dxy i j hsm).pow 2).aestronglyMeasurable
        (Eventually.of_forall fun z => by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hle z)
    exact ⟨hint, (integral_mono hint ((hFsrc_Hm s hs).2 (i + j) hij).1 hle).trans ((hFsrc_Hm s hs).2 (i + j) hij).2⟩
  have hT1_L2 : Integrable (fun z => (-(2 * (i : ℝ) * Frame.chi M F s) * Dxy i j (u s) z) ^ 2) volume ∧
      ∫ z, (-(2 * (i : ℝ) * Frame.chi M F s) * Dxy i j (u s) z) ^ 2 ≤ (2 * (i : ℝ) * max M_chi 0 * M_u) ^ 2 := by
    have heq : (fun z => (-(2 * (i : ℝ) * Frame.chi M F s) * Dxy i j (u s) z) ^ 2) =
        fun z => (2 * (i : ℝ) * Frame.chi M F s) ^ 2 * (Dxy i j (u s) z) ^ 2 :=
      funext fun z => by rw [mul_pow, neg_sq]
    rw [heq]
    have hchi_le : |Frame.chi M F s| ≤ max M_chi 0 := le_trans (by simpa [Real.norm_eq_abs] using hM_chi s hs) (le_max_left _ _)
    have hcsq : (2 * (i : ℝ) * Frame.chi M F s) ^ 2 ≤ (2 * (i : ℝ) * max M_chi 0) ^ 2 := by
      rw [← sq_abs (2 * (i : ℝ) * Frame.chi M F s), abs_mul, abs_of_nonneg (mul_nonneg two_pos.le (Nat.cast_nonneg i))]
      exact pow_le_pow_left₀ (mul_nonneg (mul_nonneg two_pos.le (Nat.cast_nonneg i)) (abs_nonneg _))
        (mul_le_mul_of_nonneg_left hchi_le (mul_nonneg two_pos.le (Nat.cast_nonneg i))) 2
    have hdu := hD_u_L2 s hs i j (by omega)
    constructor
    · exact hdu.1.const_mul ((2 * (i : ℝ) * Frame.chi M F s) ^ 2)
    · rw [integral_const_mul]; conv_rhs => rw [mul_pow]
      exact mul_le_mul hcsq hdu.2 (integral_nonneg fun _ => sq_nonneg _) (sq_nonneg _)
  have hT2_L2 : Integrable (fun z => ((if j = 0 then (0 : ℝ) else (j : ℝ) * Frame.bStar M F s * Dxy (i + 1) (j - 1) (u s) z)) ^ 2) volume ∧
      ∫ z, ((if j = 0 then (0 : ℝ) else (j : ℝ) * Frame.bStar M F s * Dxy (i + 1) (j - 1) (u s) z)) ^ 2 ≤ ((j : ℝ) * M_bS * M_u) ^ 2 := by
    by_cases hj0 : j = 0
    · simp only [hj0, ite_true, zero_pow two_ne_zero, Nat.cast_zero, zero_mul]
      exact ⟨integrable_zero _ _ _, by simp⟩
    · simp only [hj0, ite_false]
      have heq : (fun z => ((j : ℝ) * Frame.bStar M F s * Dxy (i + 1) (j - 1) (u s) z) ^ 2) =
          fun z => ((j : ℝ) * Frame.bStar M F s) ^ 2 * (Dxy (i + 1) (j - 1) (u s) z) ^ 2 :=
        funext fun z => mul_pow _ _ 2
      rw [heq]
      have hbsq : ((j : ℝ) * Frame.bStar M F s) ^ 2 ≤ ((j : ℝ) * M_bS) ^ 2 := by
        rw [← sq_abs ((j : ℝ) * Frame.bStar M F s), abs_mul, abs_of_nonneg (Nat.cast_nonneg j)]
        exact pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg j) (abs_nonneg _))
          (mul_le_mul_of_nonneg_left (hbS_bd s hs) (Nat.cast_nonneg j)) 2
      have hdu := hD_u_L2 s hs (i + 1) (j - 1) (by omega)
      constructor
      · exact hdu.1.const_mul (((j : ℝ) * Frame.bStar M F s) ^ 2)
      · rw [integral_const_mul]; conv_rhs => rw [mul_pow]
        exact mul_le_mul hbsq hdu.2 (integral_nonneg fun _ => sq_nonneg _) (sq_nonneg _)
  have hmap : Continuous (fun z : ℝ × ℝ => (s, z)) := continuous_const.prodMk continuous_id
  have hgc_s := (hg_c i j hij).comp_continuous hmap fun _ => ⟨hs, mem_univ _⟩
  have hres := L2_alt6_le
    (mul_nonneg (mul_nonneg (mul_nonneg two_pos.le (Nat.cast_nonneg i)) (le_max_right M_chi 0)) hMu)
    (mul_nonneg (mul_nonneg (Nat.cast_nonneg j) hMbS) hMu)
    (mul_nonneg (mul_nonneg (mul_nonneg two_pos.le (pow_nonneg two_pos.le m)) hMVbg) hMu)
    (mul_nonneg (mul_nonneg (mul_nonneg two_pos.le (pow_nonneg two_pos.le m)) (mul_nonneg hMnu hBKd_nn)) hMu)
    (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg two_pos.le (pow_nonneg two_pos.le m)) (mul_nonneg hMnu (Real.sqrt_nonneg _))) hMWe) hMu)
    hMFsrc
    hT1_L2 hT2_L2 ⟨hT3_L2.2, hT3_L2.1⟩ ⟨hT4_L2.2, hT4_L2.1⟩ hWe_L2 hFsrc_L2
    hgc_s (fun _ => rfl)
  have hM_eq : (6 * (2 * (i : ℝ) * max M_chi 0 * M_u + (j : ℝ) * M_bS * M_u +
      2 * K_bin * M_Vbg * M_u + 2 * K_bin * (M_nu * B_Kd) * M_u +
      2 * K_bin * (M_nu * √C_cz) * M_We * M_u + M_Fsrc)) ^ 2 = M_g_ij ^ 2 := by
    dsimp only [M_g_ij]; simp only [add_mul]
  exact ⟨hres.1, hres.2.trans (le_of_eq hM_eq)⟩

private lemma bs_E_ij_id (ϱ : GevreyBump) {m : ℕ} {C_cz : ℝ} (hCcz_pos : 0 < C_cz)
    {K : OldConsts} {τ_p : ℝ} {lv : Level} {M F : ℝ → Mat2} {b0 : ℝ → ℝ}
    (hold : OldHyp K τ_p lv M F b0)
    {t0 t₁ t₂ M_bS M_Vbg M_nu M_We M_Fsrc B_u M_u B_Kd : ℝ}
    (ht0_pos : 0 < t0) (ht0_le : t0 ≤ lv.T) (ht1_nn : 0 ≤ t₁) (ht12 : t₁ < t₂) (ht2_le : t₂ ≤ t0)
    (hMbS : 0 ≤ M_bS) (hMVbg : 0 ≤ M_Vbg) (hMnu : 0 ≤ M_nu) (hMWe : 0 ≤ M_We)
    (hMFsrc : 0 ≤ M_Fsrc) (hBu : 0 ≤ B_u) (hMu : 0 ≤ M_u) (hBKd_nn : 0 ≤ B_Kd)
    (hbS_bd : ∀ s ∈ Icc t₁ t₂, |Frame.bStar M F s| ≤ M_bS)
    {V_bg V_nl : ℝ → ℝ × ℝ → ℝ × ℝ} {W_e F_src u : ℝ → ℝ × ℝ → ℝ}
    (hVbg_sm : ∀ s ∈ Icc t₁ t₂, ContDiff ℝ (m + 1 : ℕ) (V_bg s))
    (hVbg_bd : ∀ s ∈ Icc t₁ t₂, ∀ r ≤ m + 1, ∀ z, ‖iteratedFDeriv ℝ r (V_bg s) z‖ ≤ M_Vbg)
    (hVnl_sm : ∀ s ∈ Icc t₁ t₂, ContDiff ℝ (m + 1 : ℕ) (V_nl s))
    (hVnl_bd : ∀ s ∈ Icc t₁ t₂, ∀ r ≤ m + 1, ∀ z, ‖iteratedFDeriv ℝ r (V_nl s) z‖ ≤ M_nu * B_Kd)
    (hVtot_sm : ∀ s ∈ Icc t₁ t₂, ContDiff ℝ (m + 1 : ℕ) (fun q => V_bg s q + V_nl s q))
    (hVtot_jcont : ∀ r ≤ m, ContinuousOn (fun a : ℝ × (ℝ × ℝ) => iteratedFDeriv ℝ r (fun q => V_bg a.1 q + V_nl a.1 q) a.2) (Icc t₁ t₂ ×ˢ univ))
    (hVtot_bd : ∀ s ∈ Icc t₁ t₂, ∀ r ≤ m + 1, ∀ z, ‖iteratedFDeriv ℝ r (fun q => V_bg s q + V_nl s q) z‖ ≤ M_Vbg + M_nu * B_Kd)
    (hWe_sm : ∀ s ∈ Icc t₁ t₂, ContDiff ℝ (m + 2 : ℕ) (W_e s))
    (hWe_bd : ∀ s ∈ Icc t₁ t₂, ∀ r ≤ m + 1, ∀ z, ‖iteratedFDeriv ℝ r (W_e s) z‖ ≤ M_We)
    (hFsrc_sm : ∀ s ∈ Icc t₁ t₂, ContDiff ℝ (m + 1 : ℕ) (F_src s))
    (hFsrc_bd : ∀ s ∈ Icc t₁ t₂, ∀ r ≤ m, ∀ z, ‖iteratedFDeriv ℝ r (F_src s) z‖ ≤ M_Fsrc)
    (hFsrc_Hm : ∀ s ∈ Icc t₁ t₂, HkPlaneLe m (F_src s) M_Fsrc)
    (hu_sm : ∀ s ∈ Icc t₁ t₂, ContDiff ℝ (m + 2 : ℕ) (u s))
    (hu_bd : ∀ s ∈ Icc t₁ t₂, ∀ r ≤ m + 1, ∀ z, ‖iteratedFDeriv ℝ r (u s) z‖ ≤ B_u)
    (hchi_c : ContinuousOn (Frame.chi M F) (Icc t₁ t₂))
    (hD_u_c : ∀ a b, a + b ≤ m + 1 → ContinuousOn (fun q : ℝ × (ℝ × ℝ) => Dxy a b (u q.1) q.2) (Icc t₁ t₂ ×ˢ univ))
    (_hWe_Vnl_c : ∀ i j, i + j ≤ m → ContinuousOn (fun q : ℝ × (ℝ × ℝ) => Dxy i j (fun w => fderiv ℝ (W_e q.1) w (V_nl q.1 w)) q.2) (Icc t₁ t₂ ×ˢ univ))
    (hg_c : ∀ i j, i + j ≤ m → ContinuousOn (fun q : ℝ × (ℝ × ℝ) => bsGij M F V_bg V_nl W_e F_src u i j q.1 q.2) (Icc t₁ t₂ ×ˢ univ))
    (hut_sm : ∀ s ∈ Icc t₁ t₂, ContDiff ℝ m (fun z =>
      -(fderiv ℝ (u s) z (affFieldCLM M F s z + (V_bg s z + V_nl s z))) - fderiv ℝ (W_e s) z (V_nl s z) + F_src s z))
    (hut_Dcont : ∀ i j, i + j ≤ m → ContinuousOn (fun q : ℝ × (ℝ × ℝ) => Dxy i j (fun z =>
      -(fderiv ℝ (u q.1) z (affFieldCLM M F q.1 z + (V_bg q.1 z + V_nl q.1 z))) - fderiv ℝ (W_e q.1) z (V_nl q.1 z) + F_src q.1 z) q.2) (Icc t₁ t₂ ×ˢ univ))
    (hDut_eq : ∀ i j, i + j ≤ m → ∀ s ∈ Icc t₁ t₂, ∀ z : ℝ × ℝ,
      Dxy i j (fun w => -(fderiv ℝ (u s) w (affFieldCLM M F s w + (V_bg s w + V_nl s w))) - fderiv ℝ (W_e s) w (V_nl s w) + F_src s w) z =
        -(fderiv ℝ (Dxy i j (u s)) z (affFieldCLM M F s z + (V_bg s z + V_nl s z))) + bsGij M F V_bg V_nl W_e F_src u i j s z)
    (hpde : ∀ s ∈ Icc t₁ t₂, ∀ z : ℝ × ℝ,
      HasDerivWithinAt (fun σ => u σ z)
        (-(fderiv ℝ (u s) z (affFieldCLM M F s z + (V_bg s z + V_nl s z))) - fderiv ℝ (W_e s) z (V_nl s z) + F_src s z) (Icc t₁ t₂) s)
    (hD_u_L2 : ∀ s ∈ Icc t₁ t₂, ∀ a b, a + b ≤ m + 1 →
      Integrable (fun z => (Dxy a b (u s) z) ^ 2) volume ∧ ∫ z, (Dxy a b (u s) z) ^ 2 ≤ M_u ^ 2)
    (hD_Vnl_L2 : ∀ s ∈ Icc t₁ t₂, ∀ p q, p + q ≤ m →
      (Integrable (fun z => (Dxy p q (fun w => (V_nl s w).1) z) ^ 2) volume ∧
       ∫ z, (Dxy p q (fun w => (V_nl s w).1) z) ^ 2 ≤ (M_nu * √C_cz) ^ 2 * ∫ z, (Dxy p q (u s) z) ^ 2) ∧
      (Integrable (fun z => (Dxy p q (fun w => (V_nl s w).2) z) ^ 2) volume ∧
       ∫ z, (Dxy p q (fun w => (V_nl s w).2) z) ^ 2 ≤ (M_nu * √C_cz) ^ 2 * ∫ z, (Dxy p q (u s) z) ^ 2))
    {i j : ℕ} (hij : i + j ≤ m) :
    ContinuousOn (bsEij F t0 u i j) (Icc t₁ t₂) ∧
    ∀ t ∈ Icc t₁ t₂, IntervalIntegrable (bsRij M F t0 V_bg V_nl W_e F_src u i j) volume t t₂ ∧
      bsEij F t0 u i j t₂ - bsEij F t0 u i j t = ∫ s in t..t₂, bsRij M F t0 V_bg V_nl W_e F_src u i j s := by
  let K_bin : ℝ := (2 : ℝ) ^ m
  have ht0_mem : t0 ∈ Icc 0 lv.T := ⟨ht0_pos.le, ht0_le⟩
  have hsub12 : Icc t₁ t₂ ⊆ Icc 0 t0 := Icc_subset_Icc ht1_nn ht2_le
  let V_tot : ℝ → ℝ × ℝ → ℝ × ℝ := fun s q => V_bg s q + V_nl s q
  let commTerm := bsCommTerm
  let g_ij := bsGij M F V_bg V_nl W_e F_src u
  let w_i := bsWi F t0
  let E_ij := bsEij F t0 u
  let R_ij := bsRij M F t0 V_bg V_nl W_e F_src u
  have hw_d : ∀ s ∈ Icc t₁ t₂, HasDerivWithinAt (w_i i) (((4 * (i : ℝ) - 2) * Frame.chi M F s) * w_i i s) (Icc t₁ t₂) s :=
    fun s hs => (SQG.FinishAux.dilation_weight_cancel_deriv hold ht0_mem i (hsub12 hs)).mono hsub12
  have hw'_c : ContinuousOn (fun s => ((4 * (i : ℝ) - 2) * Frame.chi M F s) * w_i i s) (Icc t₁ t₂) := by
    have hw_c : ContinuousOn (w_i i) (Icc t₁ t₂) := fun s hs => (hw_d s hs).continuousWithinAt
    exact (continuousOn_const.mul hchi_c).mul hw_c
  -- `V_tot` bounds for `weighted_transport_L2_energy`:
  let B_Vtot : ℝ := M_Vbg + M_nu * B_Kd
  have hVtot_c0 : ContinuousOn (fun a : ℝ × (ℝ × ℝ) => V_tot a.1 a.2) (Icc t₁ t₂ ×ˢ univ) := by
    have h0 := hVtot_jcont 0 (Nat.zero_le _)
    have hev : Continuous (fun T : ContinuousMultilinearMap ℝ (fun _ : Fin 0 => ℝ × ℝ) (ℝ × ℝ) => T Fin.elim0) :=
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => ℝ × ℝ) (ℝ × ℝ) Fin.elim0).continuous
    exact (hev.comp_continuousOn h0).congr fun a _ => by simp [iteratedFDeriv_zero_apply, V_tot]
  -- `v s = Dxy i j (u s)` regularity, bounds, and `HkPlaneLe 1`:
  have hv_c0 : ContinuousOn (fun a : ℝ × (ℝ × ℝ) => Dxy i j (u a.1) a.2) (Icc t₁ t₂ ×ˢ univ) := hD_u_c i j (by omega)
  have hv_c1 : ContinuousOn (fun a : ℝ × (ℝ × ℝ) => fderiv ℝ (Dxy i j (u a.1)) a.2) (Icc t₁ t₂ ×ˢ univ) := by
    have hpx : ContinuousOn (fun q : ℝ × (ℝ × ℝ) => partialX (Dxy i j (u q.1)) q.2) (Icc t₁ t₂ ×ˢ univ) :=
      (hD_u_c (i + 1) j (by omega)).congr fun q hq =>
        congr_fun (partialX_Dxy i j ((hu_sm q.1 hq.1).of_le (by exact_mod_cast (by omega : i + j + 1 ≤ m + 2)))) q.2
    have hpy : ContinuousOn (fun q : ℝ × (ℝ × ℝ) => partialY (Dxy i j (u q.1)) q.2) (Icc t₁ t₂ ×ˢ univ) :=
      (hD_u_c i (j + 1) (by omega)).congr fun q _ => (congr_fun (Dxy_succ_right i j (u q.1)) q.2).symm
    let e1 : ℝ × ℝ →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ
    let e2 : ℝ × ℝ →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ ℝ ℝ
    have hcomb : ContinuousOn (fun q : ℝ × (ℝ × ℝ) =>
        partialX (Dxy i j (u q.1)) q.2 • e1 + partialY (Dxy i j (u q.1)) q.2 • e2) (Icc t₁ t₂ ×ˢ univ) :=
      (hpx.smul (continuousOn_const (c := e1))).add (hpy.smul (continuousOn_const (c := e2)))
    refine hcomb.congr fun q _ => ?_
    refine ContinuousLinearMap.ext fun w => ?_
    have hw : w = w.1 • ((1 : ℝ), (0 : ℝ)) + w.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    have hL : fderiv ℝ (Dxy i j (u q.1)) q.2 w =
        w.1 * partialX (Dxy i j (u q.1)) q.2 + w.2 * partialY (Dxy i j (u q.1)) q.2 := by
      conv_lhs => rw [hw]
      simp only [map_add, map_smul, smul_eq_mul, partialX, partialY]
    have hR : (partialX (Dxy i j (u q.1)) q.2 • e1 + partialY (Dxy i j (u q.1)) q.2 • e2) w =
        partialX (Dxy i j (u q.1)) q.2 * w.1 + partialY (Dxy i j (u q.1)) q.2 * w.2 := rfl
    rw [hL, hR]; ring
  have hv_bd : ∀ s ∈ Icc t₁ t₂, ∀ z, |Dxy i j (u s) z| ≤ 2 * B_u ∧ ‖fderiv ℝ (Dxy i j (u s)) z‖ ≤ 2 * B_u := by
    intro s hs z
    have hsm1 : ContDiff ℝ (i + j + 1 : ℕ) (u s) := (hu_sm s hs).of_le (by exact_mod_cast (by omega : i + j + 1 ≤ m + 2))
    refine ⟨(abs_Dxy_le_norm_iteratedFDeriv i j (hsm1.of_le (by exact_mod_cast Nat.le_succ _)) z).trans
        ((hu_bd s hs (i + j) (by omega) z).trans (by linarith)), ?_⟩
    refine ContinuousLinearMap.opNorm_le_bound _ (by linarith) fun w => ?_
    have hw : w = w.1 • ((1 : ℝ), (0 : ℝ)) + w.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    conv_lhs => rw [hw]
    simp only [map_add, map_smul, smul_eq_mul, Real.norm_eq_abs]
    have hpx : fderiv ℝ (Dxy i j (u s)) z (1, 0) = Dxy (i + 1) j (u s) z := congr_fun (partialX_Dxy i j hsm1) z
    have hpy : fderiv ℝ (Dxy i j (u s)) z (0, 1) = Dxy i (j + 1) (u s) z := by rw [Dxy_succ_right]; rfl
    rw [hpx, hpy]
    have hw1 : |w.1| ≤ ‖w‖ := by rw [← Real.norm_eq_abs]; exact norm_fst_le w
    have hw2 : |w.2| ≤ ‖w‖ := by rw [← Real.norm_eq_abs]; exact norm_snd_le w
    have hb1 : |Dxy (i + 1) j (u s) z| ≤ B_u :=
      (abs_Dxy_le_norm_iteratedFDeriv (i + 1) j (hsm1.of_le (by exact_mod_cast (show i + 1 + j ≤ i + j + 1 by omega))) z).trans
        (hu_bd s hs (i + 1 + j) (by omega) z)
    have hb2 : |Dxy i (j + 1) (u s) z| ≤ B_u :=
      (abs_Dxy_le_norm_iteratedFDeriv i (j + 1) (hsm1.of_le (by exact_mod_cast (show i + (j + 1) ≤ i + j + 1 by omega))) z).trans
        (hu_bd s hs (i + (j + 1)) (by omega) z)
    calc |w.1 * Dxy (i + 1) j (u s) z + w.2 * Dxy i (j + 1) (u s) z|
        ≤ |w.1| * |Dxy (i + 1) j (u s) z| + |w.2| * |Dxy i (j + 1) (u s) z| := (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
      _ ≤ ‖w‖ * B_u + ‖w‖ * B_u := add_le_add (mul_le_mul hw1 hb1 (abs_nonneg _) (norm_nonneg _))
          (mul_le_mul hw2 hb2 (abs_nonneg _) (norm_nonneg _))
      _ = 2 * B_u * ‖w‖ := by ring
  have hv_H1 : ∀ s ∈ Icc t₁ t₂, HkPlaneLe 1 (Dxy i j (u s)) (2 * √2 * M_u) := by
    intro s hs
    have hsm1 : ContDiff ℝ 1 (Dxy i j (u s)) :=
      contDiff_Dxy i j 1 ((hu_sm s hs).of_le (by exact_mod_cast (by omega : 1 + i + j ≤ m + 2)))
    refine ⟨hsm1, fun r hr => ?_⟩
    interval_cases r
    · have h0 := hD_u_L2 s hs i j (by omega)
      have heq : (fun z => ‖iteratedFDeriv ℝ 0 (Dxy i j (u s)) z‖ ^ 2) = fun z => (Dxy i j (u s) z) ^ 2 :=
        funext fun z => by simp [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
      rw [heq]; refine ⟨h0.1, h0.2.trans ?_⟩
      have : (2 * √2 * M_u) ^ 2 = 8 * M_u ^ 2 := by rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]; ring
      nlinarith [sq_nonneg M_u]
    · have hpx_int := hD_u_L2 s hs (i + 1) j (by omega)
      have hpy_int := hD_u_L2 s hs i (j + 1) (by omega)
      have hpt_le : ∀ z, ‖iteratedFDeriv ℝ 1 (Dxy i j (u s)) z‖ ^ 2 ≤
          2 * ((Dxy (i + 1) j (u s) z) ^ 2 + (Dxy i (j + 1) (u s) z) ^ 2) := fun z => by
        have h1 := norm_iteratedFDeriv_sq_le_sum_Dxy_sq hsm1 z
        rw [Finset.sum_range_succ, Finset.sum_range_one] at h1
        have h01 : Dxy 0 1 (Dxy i j (u s)) z = Dxy i (j + 1) (u s) z := by rw [Dxy_succ_right, Dxy_zero_zero, Dxy_succ_right]
        have h10 : Dxy 1 0 (Dxy i j (u s)) z = Dxy (i + 1) j (u s) z := by
          rw [Dxy_succ_zero, Dxy_zero_zero, congr_fun (partialX_Dxy i j ((hu_sm s hs).of_le (by exact_mod_cast (by omega : i + j + 1 ≤ m + 2)))) z]
        have hfd_le : ‖fderiv ℝ (Dxy i j (u s)) z‖ ≤ |Dxy (i + 1) j (u s) z| + |Dxy i (j + 1) (u s) z| := by
          refine ContinuousLinearMap.opNorm_le_bound _ (add_nonneg (abs_nonneg _) (abs_nonneg _)) fun w => ?_
          have hw : w = w.1 • ((1 : ℝ), (0 : ℝ)) + w.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
          conv_lhs => rw [hw]
          simp only [map_add, map_smul, smul_eq_mul, Real.norm_eq_abs]
          have hpx' : fderiv ℝ (Dxy i j (u s)) z (1, 0) = Dxy (i + 1) j (u s) z :=
            congr_fun (partialX_Dxy i j ((hu_sm s hs).of_le (by exact_mod_cast (by omega : i + j + 1 ≤ m + 2)))) z
          have hpy' : fderiv ℝ (Dxy i j (u s)) z (0, 1) = Dxy i (j + 1) (u s) z := by rw [Dxy_succ_right]; rfl
          rw [hpx', hpy']
          have hw1 : |w.1| ≤ ‖w‖ := by rw [← Real.norm_eq_abs]; exact norm_fst_le w
          have hw2 : |w.2| ≤ ‖w‖ := by rw [← Real.norm_eq_abs]; exact norm_snd_le w
          calc |w.1 * Dxy (i + 1) j (u s) z + w.2 * Dxy i (j + 1) (u s) z|
              ≤ |w.1| * |Dxy (i + 1) j (u s) z| + |w.2| * |Dxy i (j + 1) (u s) z| := (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
            _ ≤ ‖w‖ * |Dxy (i + 1) j (u s) z| + ‖w‖ * |Dxy i (j + 1) (u s) z| :=
                add_le_add (mul_le_mul_of_nonneg_right hw1 (abs_nonneg _)) (mul_le_mul_of_nonneg_right hw2 (abs_nonneg _))
            _ = (|Dxy (i + 1) j (u s) z| + |Dxy i (j + 1) (u s) z|) * ‖w‖ := by ring
        rw [norm_iteratedFDeriv_one]
        have hsq := pow_le_pow_left₀ (norm_nonneg _) hfd_le 2
        nlinarith [sq_nonneg (|Dxy (i + 1) j (u s) z| - |Dxy i (j + 1) (u s) z|),
          sq_abs (Dxy (i + 1) j (u s) z), sq_abs (Dxy i (j + 1) (u s) z)]
      have hr_int : Integrable (fun z => ‖iteratedFDeriv ℝ 1 (Dxy i j (u s)) z‖ ^ 2) volume :=
        ((hpx_int.1.add hpy_int.1).const_mul 2).mono'
          (((hsm1.continuous_iteratedFDeriv le_rfl).norm).pow 2).aestronglyMeasurable
          (Eventually.of_forall fun z => by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hpt_le z)
      refine ⟨hr_int, ?_⟩
      calc ∫ z, ‖iteratedFDeriv ℝ 1 (Dxy i j (u s)) z‖ ^ 2
          ≤ ∫ z, 2 * ((Dxy (i + 1) j (u s) z) ^ 2 + (Dxy i (j + 1) (u s) z) ^ 2) :=
            integral_mono hr_int ((hpx_int.1.add hpy_int.1).const_mul 2) hpt_le
        _ = 2 * ((∫ z, (Dxy (i + 1) j (u s) z) ^ 2) + ∫ z, (Dxy i (j + 1) (u s) z) ^ 2) := by
            rw [integral_const_mul, integral_add hpx_int.1 hpy_int.1]
        _ ≤ 2 * (M_u ^ 2 + M_u ^ 2) := mul_le_mul_of_nonneg_left (add_le_add hpx_int.2 hpy_int.2) (by norm_num)
        _ ≤ (2 * √2 * M_u) ^ 2 := by
            have : (2 * √2 * M_u) ^ 2 = 8 * M_u ^ 2 := by rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]; ring
            nlinarith [sq_nonneg M_u]
  -- Uniform `L^∞` and `L²` bounds on `g_ij i j s` (needed only for `weighted_transport_L2_energy` applicability!):
  obtain ⟨M_chi, hM_chi⟩ := isCompact_Icc.exists_bound_of_continuousOn hchi_c
  have hbin_le : (∑ p ∈ Finset.range (i + 1), ∑ q ∈ Finset.range (j + 1), (Nat.choose i p : ℝ) * (Nat.choose j q : ℝ)) ≤ K_bin := by
    have h1 : ∑ p ∈ Finset.range (i + 1), ∑ q ∈ Finset.range (j + 1), (Nat.choose i p : ℝ) * (Nat.choose j q : ℝ) =
        (∑ p ∈ Finset.range (i + 1), (Nat.choose i p : ℝ)) * (∑ q ∈ Finset.range (j + 1), (Nat.choose j q : ℝ)) := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun p _ => (Finset.mul_sum _ _ _).symm
    rw [h1]
    have hci : ∑ p ∈ Finset.range (i + 1), (Nat.choose i p : ℝ) = (2 : ℝ) ^ i := by exact_mod_cast Nat.sum_range_choose i
    have hcj : ∑ q ∈ Finset.range (j + 1), (Nat.choose j q : ℝ) = (2 : ℝ) ^ j := by exact_mod_cast Nat.sum_range_choose j
    rw [hci, hcj, ← pow_add]
    exact pow_le_pow_right₀ (by norm_num) hij
  let B_g_ij : ℝ := (2 * (i : ℝ) * max M_chi 0 + (j : ℝ) * M_bS + 2 * K_bin * M_Vbg +
      2 * K_bin * (M_nu * B_Kd)) * B_u + 2 * K_bin * (M_nu * B_Kd) * M_We + M_Fsrc
  have hBg_nn : 0 ≤ B_g_ij := by dsimp [B_g_ij, K_bin]; positivity
  have hD_vec_bd : ∀ (V : ℝ → ℝ × ℝ → ℝ × ℝ) (BV : ℝ),
      (∀ s ∈ Icc t₁ t₂, ContDiff ℝ (m + 1 : ℕ) (V s)) →
      (∀ s ∈ Icc t₁ t₂, ∀ r ≤ m + 1, ∀ z, ‖iteratedFDeriv ℝ r (V s) z‖ ≤ BV) →
      ∀ s ∈ Icc t₁ t₂, ∀ p q, p + q ≤ m → ∀ z,
        |Dxy p q (fun w => (V s w).1) z| ≤ BV ∧ |Dxy p q (fun w => (V s w).2) z| ≤ BV := by
    intro V BV hVs hVb s hs p q hpq z
    have h1_le : ∀ (L : ℝ × ℝ →L[ℝ] ℝ), ‖L‖ ≤ 1 → |Dxy p q (fun w => L (V s w)) z| ≤ BV := fun L hL => by
      have hsm : ContDiff ℝ (p + q : ℕ) (fun w => L (V s w)) :=
        L.contDiff.comp ((hVs s hs).of_le (by exact_mod_cast (by omega : p + q ≤ m + 1)))
      refine (abs_Dxy_le_norm_iteratedFDeriv p q hsm z).trans ?_
      have hcomp := L.norm_iteratedFDeriv_comp_left
        (((hVs s hs).contDiffAt (x := z)).of_le (by exact_mod_cast (by omega : p + q ≤ m + 1))) le_rfl
      exact hcomp.trans ((mul_le_mul_of_nonneg_right hL (norm_nonneg _)).trans (by rw [one_mul]; exact hVb s hs (p + q) (by omega) z))
    exact ⟨h1_le (ContinuousLinearMap.fst ℝ ℝ ℝ) (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by rw [one_mul]; exact norm_fst_le v),
      h1_le (ContinuousLinearMap.snd ℝ ℝ ℝ) (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by rw [one_mul]; exact norm_snd_le v)⟩
  have hg_bd : ∀ s ∈ Icc t₁ t₂, ∀ z, |g_ij i j s z| ≤ B_g_ij := by
    intro s hs z
    have hchi_le : |Frame.chi M F s| ≤ max M_chi 0 :=
      le_trans (by simpa [Real.norm_eq_abs] using hM_chi s hs) (le_max_left _ _)
    have hDu_le : ∀ a b, a + b ≤ m + 1 → |Dxy a b (u s) z| ≤ B_u := fun a b hab =>
      (abs_Dxy_le_norm_iteratedFDeriv a b ((hu_sm s hs).of_le (by exact_mod_cast (by omega : a + b ≤ m + 2))) z).trans
        (hu_bd s hs (a + b) hab z)
    have hDWe_le : ∀ a b, a + b ≤ m + 1 → |Dxy a b (W_e s) z| ≤ M_We := fun a b hab =>
      (abs_Dxy_le_norm_iteratedFDeriv a b ((hWe_sm s hs).of_le (by exact_mod_cast (by omega : a + b ≤ m + 2))) z).trans
        (hWe_bd s hs (a + b) hab z)
    have hcomm_bd : ∀ (V : ℝ → ℝ × ℝ → ℝ × ℝ) (BV : ℝ), 0 ≤ BV →
        (∀ s ∈ Icc t₁ t₂, ContDiff ℝ (m + 1 : ℕ) (V s)) →
        (∀ s ∈ Icc t₁ t₂, ∀ r ≤ m + 1, ∀ z, ‖iteratedFDeriv ℝ r (V s) z‖ ≤ BV) →
        |commTerm V u i j s z| ≤ 2 * K_bin * BV * B_u := by
      intro V BV hBV hVs hVb
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ p ∈ Finset.range (i + 1), |∑ q ∈ Finset.range (j + 1), _|
          ≤ ∑ p ∈ Finset.range (i + 1), ∑ q ∈ Finset.range (j + 1),
              ((Nat.choose i p : ℝ) * (Nat.choose j q : ℝ)) * (2 * BV * B_u) := by
            refine Finset.sum_le_sum fun p hp => (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q hq => ?_)
            have hp_le : p ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
            have hq_le : q ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
            by_cases h00 : p = 0 ∧ q = 0
            · simp only [h00, and_self, ite_true, abs_zero]; positivity
            · simp only [h00, ite_false]
              rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg (i.choose p)), abs_of_nonneg (Nat.cast_nonneg (j.choose q))]
              have hVpq := hD_vec_bd V BV hVs hVb s hs p q (by omega) z
              have h1 : |Dxy p q (fun w => (V s w).1) z * Dxy (i - p + 1) (j - q) (u s) z +
                  Dxy p q (fun w => (V s w).2) z * Dxy (i - p) (j - q + 1) (u s) z| ≤ 2 * BV * B_u := by
                refine (abs_add_le _ _).trans ?_
                rw [abs_mul, abs_mul]
                have ha := mul_le_mul hVpq.1 (hDu_le (i - p + 1) (j - q) (by omega)) (abs_nonneg _) hBV
                have hb := mul_le_mul hVpq.2 (hDu_le (i - p) (j - q + 1) (by omega)) (abs_nonneg _) hBV
                linarith
              exact mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (∑ p ∈ Finset.range (i + 1), ∑ q ∈ Finset.range (j + 1), (Nat.choose i p : ℝ) * (Nat.choose j q : ℝ)) * (2 * BV * B_u) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun p _ => (Finset.sum_mul _ _ _).symm
        _ ≤ K_bin * (2 * BV * B_u) := mul_le_mul_of_nonneg_right hbin_le (by positivity)
        _ = 2 * K_bin * BV * B_u := by ring
    have hWe_bd' : |Dxy i j (fun w => fderiv ℝ (W_e s) w (V_nl s w)) z| ≤ 2 * K_bin * (M_nu * B_Kd) * M_We := by
      rw [Dxy_transport_comm i j ((hVnl_sm s hs).of_le (by exact_mod_cast (by omega : i + j ≤ m + 1)))
        ((hWe_sm s hs).of_le (by exact_mod_cast (by omega : i + j + 1 ≤ m + 2))) z]
      have hsum_all : fderiv ℝ (Dxy i j (W_e s)) z (V_nl s z) + commTerm V_nl W_e i j s z =
          ∑ p ∈ Finset.range (i + 1), ∑ q ∈ Finset.range (j + 1),
            (Nat.choose i p : ℝ) * (Nat.choose j q : ℝ) *
              (Dxy p q (fun w => (V_nl s w).1) z * Dxy (i - p + 1) (j - q) (W_e s) z +
               Dxy p q (fun w => (V_nl s w).2) z * Dxy (i - p) (j - q + 1) (W_e s) z) := by
        have h00_eq : fderiv ℝ (Dxy i j (W_e s)) z (V_nl s z) =
            (Nat.choose i 0 : ℝ) * (Nat.choose j 0 : ℝ) *
              (Dxy 0 0 (fun w => (V_nl s w).1) z * Dxy (i - 0 + 1) (j - 0) (W_e s) z +
               Dxy 0 0 (fun w => (V_nl s w).2) z * Dxy (i - 0) (j - 0 + 1) (W_e s) z) := by
          have hsp : V_nl s z = (V_nl s z).1 • ((1 : ℝ), (0 : ℝ)) + (V_nl s z).2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
          conv_lhs => rw [hsp]
          simp only [map_add, map_smul, smul_eq_mul, Nat.choose_zero_right, Nat.cast_one, one_mul, Dxy_zero_zero, Nat.sub_zero]
          rw [← congr_fun (partialX_Dxy i j ((hWe_sm s hs).of_le (by exact_mod_cast (by omega : i + j + 1 ≤ m + 2)))) z, Dxy_succ_right]; rfl
        dsimp only [commTerm, bsCommTerm]
        rw [h00_eq, ← finset_double_sum_split_zero i j (fun p q =>
          (Nat.choose i p : ℝ) * (Nat.choose j q : ℝ) *
            (Dxy p q (fun w => (V_nl s w).1) z * Dxy (i - p + 1) (j - q) (W_e s) z +
             Dxy p q (fun w => (V_nl s w).2) z * Dxy (i - p) (j - q + 1) (W_e s) z))]
      change |fderiv ℝ (Dxy i j (W_e s)) z (V_nl s z) + commTerm V_nl W_e i j s z| ≤ _
      rw [hsum_all]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ p ∈ Finset.range (i + 1), |∑ q ∈ Finset.range (j + 1), _|
          ≤ ∑ p ∈ Finset.range (i + 1), ∑ q ∈ Finset.range (j + 1),
              ((Nat.choose i p : ℝ) * (Nat.choose j q : ℝ)) * (2 * (M_nu * B_Kd) * M_We) := by
            refine Finset.sum_le_sum fun p hp => (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q hq => ?_)
            have hp_le : p ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
            have hq_le : q ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
            rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (Nat.cast_nonneg _), mul_assoc]
            have hVpq := hD_vec_bd V_nl (M_nu * B_Kd) hVnl_sm hVnl_bd s hs p q (by omega) z
            have h1 : |Dxy p q (fun w => (V_nl s w).1) z * Dxy (i - p + 1) (j - q) (W_e s) z +
                Dxy p q (fun w => (V_nl s w).2) z * Dxy (i - p) (j - q + 1) (W_e s) z| ≤ 2 * (M_nu * B_Kd) * M_We := by
              refine (abs_add_le _ _).trans ?_
              rw [abs_mul, abs_mul]
              linarith [mul_le_mul hVpq.1 (hDWe_le (i - p + 1) (j - q) (by omega)) (abs_nonneg _) (by positivity),
                mul_le_mul hVpq.2 (hDWe_le (i - p) (j - q + 1) (by omega)) (abs_nonneg _) (by positivity)]
            rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (∑ p ∈ Finset.range (i + 1), ∑ q ∈ Finset.range (j + 1), (Nat.choose i p : ℝ) * (Nat.choose j q : ℝ)) * (2 * (M_nu * B_Kd) * M_We) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun p _ => (Finset.sum_mul _ _ _).symm
        _ ≤ K_bin * (2 * (M_nu * B_Kd) * M_We) := mul_le_mul_of_nonneg_right hbin_le (by positivity)
        _ = 2 * K_bin * (M_nu * B_Kd) * M_We := by ring
    have h1 : |-(2 * (i : ℝ) * Frame.chi M F s) * Dxy i j (u s) z| ≤ 2 * (i : ℝ) * max M_chi 0 * B_u := by
      rw [abs_mul, abs_neg, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_nonneg (Nat.cast_nonneg _)]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hchi_le (by positivity)) (hDu_le i j (by omega)) (abs_nonneg _) (by positivity)
    have h2 : |(if j = 0 then (0 : ℝ) else (j : ℝ) * Frame.bStar M F s * Dxy (i + 1) (j - 1) (u s) z)| ≤ (j : ℝ) * M_bS * B_u := by
      by_cases hj0 : j = 0
      · simp only [hj0, ite_true, abs_zero, Nat.cast_zero, zero_mul, le_rfl]
      · simp only [hj0, ite_false]
        rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg j)]
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hbS_bd s hs) (Nat.cast_nonneg j))
          (hDu_le (i + 1) (j - 1) (by omega)) (abs_nonneg _) (by positivity)
    have h6 : |Dxy i j (F_src s) z| ≤ M_Fsrc :=
      (abs_Dxy_le_norm_iteratedFDeriv i j ((hFsrc_sm s hs).of_le (by exact_mod_cast (by omega : i + j ≤ m + 1))) z).trans
        (hFsrc_bd s hs (i + j) hij z)
    have htri : ∀ a b c d e f : ℝ, |a - b - c - d - e + f| ≤ |a| + |b| + |c| + |d| + |e| + |f| := fun a b c d e f => by
      calc |a - b - c - d - e + f| ≤ |a - b - c - d - e| + |f| := abs_add_le _ _
        _ ≤ |a - b - c - d| + |e| + |f| := by linarith [abs_sub (a - b - c - d) e]
        _ ≤ |a - b - c| + |d| + |e| + |f| := by linarith [abs_sub (a - b - c) d]
        _ ≤ |a - b| + |c| + |d| + |e| + |f| := by linarith [abs_sub (a - b) c]
        _ ≤ |a| + |b| + |c| + |d| + |e| + |f| := by linarith [abs_sub a b]
    have h3 := hcomm_bd V_bg M_Vbg hMVbg hVbg_sm hVbg_bd
    have h4 := hcomm_bd V_nl (M_nu * B_Kd) (by positivity) hVnl_sm hVnl_bd
    dsimp only [g_ij, bsGij, B_g_ij, commTerm]
    refine (htri _ _ _ _ _ _).trans ?_
    linarith
  -- `L²` bound on `g_ij i j s` (via `bs_g_ij_L2`)!
  let M_g_ij : ℝ := 6 * ((2 * (i : ℝ) * max M_chi 0 + (j : ℝ) * M_bS + 2 * K_bin * M_Vbg +
      2 * K_bin * (M_nu * B_Kd)) * M_u + 2 * K_bin * (M_nu * √C_cz) * M_We * M_u + M_Fsrc)
  have hMg_nn : 0 ≤ M_g_ij := by dsimp [M_g_ij, K_bin]; positivity
  have hg_L2 : ∀ s ∈ Icc t₁ t₂, Integrable (fun z => (g_ij i j s z) ^ 2) volume ∧ ∫ z, (g_ij i j s z) ^ 2 ≤ M_g_ij ^ 2 :=
    fun s hs => bs_g_ij_L2 hCcz_pos hMbS hMVbg hMnu hMWe hMFsrc hMu hBKd_nn hM_chi hbS_bd
      hVbg_sm hVbg_bd hVnl_sm hVnl_bd hWe_sm hWe_bd hFsrc_sm hFsrc_Hm hu_sm
      _hWe_Vnl_c hg_c hD_u_L2 hD_Vnl_L2 hij hs
  -- Apply `hasDerivWithinAt_Dxy_of_pde` to get the PDE for `Dxy i j (u s)`!
  have hpde_ij : ∀ s ∈ Icc t₁ t₂, ∀ z : ℝ × ℝ,
      HasDerivWithinAt (fun σ => Dxy i j (u σ) z)
        (-(fderiv ℝ (Dxy i j (u s)) z (affFieldCLM M F s z + V_tot s z)) + g_ij i j s z) (Icc t₁ t₂) s := by
    intro s hs z
    have hd := hasDerivWithinAt_Dxy_of_pde ht12
      (fun σ hσ => (hu_sm σ hσ).of_le (by exact_mod_cast (by omega : m ≤ m + 2)))
      hut_sm hut_Dcont hpde hij s hs z
    rwa [hDut_eq i j hij s hs z] at hd
  -- Now invoke `weighted_transport_L2_energy`!
  exact weighted_transport_L2_energy ϱ hold ht0_pos ht0_le ht1_nn ht12.le ht2_le
    (show 0 ≤ B_Vtot by dsimp [B_Vtot]; positivity) (show 0 ≤ 2 * B_u by linarith)
    (show 0 ≤ 2 * √2 * M_u by positivity) hBg_nn hMg_nn
    hw_d hw'_c
    (fun s hs => (hVtot_sm s hs).of_le (by exact_mod_cast (show 1 ≤ m + 1 by omega)))
    hVtot_c0
    (fun s hs z => by simpa [norm_iteratedFDeriv_zero, V_tot] using hVtot_bd s hs 0 (Nat.zero_le _) z)
    (fun s hs z => by simpa [norm_iteratedFDeriv_one, V_tot] using hVtot_bd s hs 1 (by omega) z)
    hv_c0 hv_c1 hv_bd hv_H1 (hg_c i j hij) hg_bd hg_L2 hpde_ij

private lemma bs_R_bound_P3 (ϱ : GevreyBump) {m : ℕ} (hm4 : 4 ≤ m)
    {C_cz C_K C_sob : ℝ} (hCcz_pos : 0 < C_cz) (hCK_pos : 0 < C_K) (hCsob_pos : 0 < C_sob)
    (hKd_Linf : ∀ {d B M : ℝ}, 2 ≤ d → 0 ≤ B → 0 ≤ M → ∀ {u : ℝ × ℝ → ℝ},
      ContDiff ℝ 3 u → (∀ k ≤ 3, ∀ z, ‖iteratedFDeriv ℝ k u z‖ ≤ B) →
      HkPlaneLe 2 u M → ∀ z, ‖Kd ϱ d u z‖ ≤ C_K * M)
    (hSob_Linf : ∀ (f : ℝ × ℝ → ℝ) (M : ℝ), 0 ≤ M → HkPlaneLe 2 f M → ∀ z, |f z| ≤ C_sob * M)
    {K : OldConsts} {τ_p : ℝ} {lv : Level} {M F : ℝ → Mat2} {b0 : ℝ → ℝ}
    (hold : OldHyp K τ_p lv M F b0)
    (hQ1 : 1 ≤ lv.Q) (hL1 : 1 ≤ lv.L) (hl0 : 0 ≤ lv.l)
    {t0 t₁ t₂ d ε M_nu B_u M_u B_moll : ℝ}
    (ht0_pos : 0 < t0) (ht0_le : t0 ≤ lv.T) (ht1_nn : 0 ≤ t₁) (ht2_le : t₂ ≤ t0)
    (hd2 : 2 ≤ d) (hε : 0 < ε) (hMnu : 0 ≤ M_nu) (hBu : 0 ≤ B_u) (hMu : 0 ≤ M_u) (hBmoll_nn : 0 ≤ B_moll)
    {ν : ℝ → ℝ} {u : ℝ → ℝ × ℝ → ℝ}
    (hν_bd : ∀ s ∈ Icc t₁ t₂, |ν s| ≤ M_nu)
    (hu_sm : ∀ s ∈ Icc t₁ t₂, ContDiff ℝ (m + 2 : ℕ) (u s))
    (hu_c0 : ContinuousOn (fun a : ℝ × (ℝ × ℝ) => u a.1 a.2) (Icc t₁ t₂ ×ˢ univ))
    (hu_bd : ∀ s ∈ Icc t₁ t₂, ∀ r ≤ m + 1, ∀ z, ‖iteratedFDeriv ℝ r (u s) z‖ ≤ B_u)
    (hu_Hm1 : ∀ s ∈ Icc t₁ t₂, HkPlaneLe (m + 1) (u s) M_u)
    (huε_sm : ∀ s ∈ Icc t₁ t₂, ContDiff ℝ ∞ (SQG.FinishAux.mollifyAux ϱ ε (u s)))
    (huε_bd : ∀ s ∈ Icc t₁ t₂, ∀ r ≤ m + 2, ∀ z, ‖iteratedFDeriv ℝ r (SQG.FinishAux.mollifyAux ϱ ε (u s)) z‖ ≤ B_moll)
    (hKd_sm : ∀ s ∈ Icc t₁ t₂, ContDiff ℝ (m + 1 : ℕ) (Kd ϱ d (SQG.FinishAux.mollifyAux ϱ ε (u s))))
    (hVnl_sm : ∀ s ∈ Icc t₁ t₂, ContDiff ℝ (m + 1 : ℕ) (fun q => ν s • Kd ϱ d (SQG.FinishAux.mollifyAux ϱ ε (u s)) q))
    (hD_u_L2 : ∀ s ∈ Icc t₁ t₂, ∀ a b, a + b ≤ m + 1 →
      Integrable (fun z => (Dxy a b (u s) z) ^ 2) volume ∧ ∫ z, (Dxy a b (u s) z) ^ 2 ≤ M_u ^ 2)
    (hD_Vnl_L2 : ∀ s ∈ Icc t₁ t₂, ∀ p q, p + q ≤ m →
      (Integrable (fun z => (Dxy p q (fun w => (ν s • Kd ϱ d (SQG.FinishAux.mollifyAux ϱ ε (u s)) w).1) z) ^ 2) volume ∧
       ∫ z, (Dxy p q (fun w => (ν s • Kd ϱ d (SQG.FinishAux.mollifyAux ϱ ε (u s)) w).1) z) ^ 2 ≤ (M_nu * √C_cz) ^ 2 * ∫ z, (Dxy p q (u s) z) ^ 2) ∧
      (Integrable (fun z => (Dxy p q (fun w => (ν s • Kd ϱ d (SQG.FinishAux.mollifyAux ϱ ε (u s)) w).2) z) ^ 2) volume ∧
       ∫ z, (Dxy p q (fun w => (ν s • Kd ϱ d (SQG.FinishAux.mollifyAux ϱ ε (u s)) w).2) z) ^ 2 ≤ (M_nu * √C_cz) ^ 2 * ∫ z, (Dxy p q (u s) z) ^ 2))
    {i j : ℕ} (hij : i + j ≤ m) {s : ℝ} (hs : s ∈ Icc t₁ t₂) :
    let K_bin : ℝ := (2 : ℝ) ^ m
    let β_per : ℝ := 2 * K_bin * (12 * C_K + 12 * C_sob * √C_cz)
    let N : ℝ → ℝ := fun τ => scalarEnergy lv F t0 m τ (u τ)
    let W_inv : ℝ := (lv.Q ^ (610 : ℝ) * lv.L ^ 4 * exp (2 * |K.C| * lv.l)) ^ m
    let V_nl : ℝ → ℝ × ℝ → ℝ × ℝ := fun τ q => ν τ • Kd ϱ d (SQG.FinishAux.mollifyAux ϱ ε (u τ)) q
    let α : ℕ → ℕ → ℝ := fun a b => (Frame.g F s)⁻¹ * SQG.FinishAux.weightA F t0 s ^ a * SQG.FinishAux.weightC0 lv F t0 s ^ b
    Integrable (fun z => Dxy i j (u s) z * bsCommTerm V_nl u i j s z) volume ∧
    (α i j) ^ 2 * |∫ z, Dxy i j (u s) z * bsCommTerm V_nl u i j s z| ≤
      N s * ((β_per * M_nu * (lv.L * exp (|K.C| * lv.l)) * W_inv ^ 2) * (N s) ^ 2) := by
  intro K_bin β_per N W_inv V_nl α
  have hd : 0 < d := by linarith
  have hLpos : 0 < lv.L := lt_of_lt_of_le one_pos hL1
  have hQpos : 0 < lv.Q := lt_of_lt_of_le one_pos hQ1
  have ht0_mem : t0 ∈ Icc 0 lv.T := ⟨ht0_pos.le, ht0_le⟩
  have hsub12 : Icc t₁ t₂ ⊆ Icc 0 t0 := Icc_subset_Icc ht1_nn ht2_le
  have hs0 : s ∈ Icc 0 t0 := hsub12 hs
  have hgs_pos : 0 < Frame.g F s := hold.flow.g_pos hold.trace ⟨hs0.1, hs0.2.trans ht0_le⟩
  have hA_bds := SQG.FinishAux.weightA_bounds hold ht0_mem hs0
  have hC0_bds := (SQG.FinishAux.weightC0_props hold hQ1 ht0_mem).1 s hs0
  have hW_bds := fun {a b : ℕ} (hab : a + b ≤ m) => SQG.FinishAux.weight_conversion_bounds hold hQ1 hL1 hl0 ht0_mem hs0 hab
  have hW_inv_pos : 0 < W_inv := by dsimp [W_inv]; positivity
  have hN_nn : 0 ≤ N s := scalarEnergy_nonneg lv F t0 m s (u s)
  let uε : ℝ → ℝ × ℝ → ℝ := fun τ => SQG.FinishAux.mollifyAux ϱ ε (u τ)
  have hα_pos : ∀ a b, 0 < α a b := fun a b =>
    mul_pos (mul_pos (inv_pos.mpr hgs_pos) (pow_pos hA_bds.1 a)) (pow_pos hC0_bds.1 b)
  have hα_sq : ∀ a b, (α a b) ^ 2 = (Frame.g F s ^ 2)⁻¹ * (SQG.FinishAux.weightA F t0 s ^ a) ^ 2 *
      (SQG.FinishAux.weightC0 lv F t0 s ^ b) ^ 2 := fun a b => by
    dsimp only [α]; rw [mul_pow, mul_pow, inv_pow]
  have hα_L2_le_N : ∀ a b, a + b ≤ m → α a b * √(∫ z, (Dxy a b (u s) z) ^ 2) ≤ N s := by
    intro a b hab
    have hterm := term_le_scalarEnergySq lv F t0 hab s (u s)
    rw [← hα_sq a b] at hterm
    have h1 := Real.sqrt_le_sqrt hterm
    rwa [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (hα_pos a b).le] at h1
  have hL2_le_gWN : ∀ a b, a + b ≤ m → √(∫ z, (Dxy a b (u s) z) ^ 2) ≤ Frame.g F s * W_inv * N s := by
    intro a b hab
    have hW_ge := (hW_bds hab).1
    have hW_inv_eq : ((lv.Q ^ (610 : ℝ) * lv.L ^ 4 * exp (2 * |K.C| * lv.l))⁻¹) ^ m = W_inv⁻¹ := by
      dsimp [W_inv]; rw [inv_pow]
    rw [hW_inv_eq] at hW_ge
    have hα_ge : (Frame.g F s * W_inv)⁻¹ ≤ α a b := by
      rw [mul_inv]; dsimp only [α]; rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hW_ge (inv_nonneg.mpr hgs_pos.le)
    have h1 := (mul_le_mul_of_nonneg_right hα_ge (Real.sqrt_nonneg _)).trans (hα_L2_le_N a b hab)
    have hpos_gW : 0 < Frame.g F s * W_inv := mul_pos hgs_pos hW_inv_pos
    have h2 := mul_le_mul_of_nonneg_left h1 hpos_gW.le
    rwa [← mul_assoc, mul_inv_cancel₀ hpos_gW.ne', one_mul] at h2
  have hv_c : Continuous (Dxy i j (u s)) :=
    continuous_Dxy i j ((hu_sm s hs).of_le (by exact_mod_cast (by omega : i + j ≤ m + 2)))
  have hv_L2 := (hD_u_L2 s hs i j (by omega)).1
  have hpair : ∀ (T : ℝ × ℝ → ℝ), Continuous T → Integrable (fun z => (T z) ^ 2) volume →
      Integrable (fun z => Dxy i j (u s) z * T z) volume ∧
      (α i j) ^ 2 * |∫ z, Dxy i j (u s) z * T z| ≤ N s * (α i j * √(∫ z, (T z) ^ 2)) := by
    intro T hTc hT2
    have hint : Integrable (fun z => Dxy i j (u s) z * T z) volume :=
      ((hv_L2.add hT2).const_mul (1 / 2)).mono' (hv_c.mul hTc).aestronglyMeasurable
        (Eventually.of_forall fun z => by
          rw [Real.norm_eq_abs, abs_mul]; dsimp only [Pi.add_apply]
          nlinarith [sq_nonneg (|Dxy i j (u s) z| - |T z|), sq_abs (Dxy i j (u s) z), sq_abs (T z)])
    refine ⟨hint, ?_⟩
    have hcs := abs_integral_mul_le_L2 hv_c.aestronglyMeasurable hTc.aestronglyMeasurable hv_L2 hT2
    calc (α i j) ^ 2 * |∫ z, Dxy i j (u s) z * T z|
        ≤ (α i j) ^ 2 * (√(∫ z, (Dxy i j (u s) z) ^ 2) * √(∫ z, (T z) ^ 2)) :=
          mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
      _ = (α i j * √(∫ z, (Dxy i j (u s) z) ^ 2)) * (α i j * √(∫ z, (T z) ^ 2)) := by ring
      _ ≤ N s * (α i j * √(∫ z, (T z) ^ 2)) :=
          mul_le_mul_of_nonneg_right (hα_L2_le_N i j hij) (mul_nonneg (hα_pos i j).le (Real.sqrt_nonneg _))
  have hsum_pair : ∀ (F : ℕ → ℕ → ℝ × ℝ → ℝ) (B_pq : ℕ → ℕ → ℝ),
      (∀ p ≤ i, ∀ q ≤ j, Integrable (fun z => Dxy i j (u s) z * F p q z) volume ∧
        (α i j) ^ 2 * |∫ z, Dxy i j (u s) z * F p q z| ≤ N s * B_pq p q) →
      Integrable (fun z => Dxy i j (u s) z * ∑ p ∈ Finset.range (i + 1), ∑ q ∈ Finset.range (j + 1), F p q z) volume ∧
      (α i j) ^ 2 * |∫ z, Dxy i j (u s) z * ∑ p ∈ Finset.range (i + 1), ∑ q ∈ Finset.range (j + 1), F p q z| ≤
        N s * ∑ p ∈ Finset.range (i + 1), ∑ q ∈ Finset.range (j + 1), B_pq p q := by
    intro F B_pq hF
    have hint_s : Integrable (fun z => ∑ p ∈ Finset.range (i + 1), ∑ q ∈ Finset.range (j + 1), Dxy i j (u s) z * F p q z) volume :=
      integrable_sum _ fun p hp => integrable_sum _ fun q hq =>
        (hF p (Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)) q (Nat.lt_succ_iff.mp (Finset.mem_range.mp hq))).1
    have heq_f : (fun z => Dxy i j (u s) z * ∑ p ∈ Finset.range (i + 1), ∑ q ∈ Finset.range (j + 1), F p q z) =
        fun z => ∑ p ∈ Finset.range (i + 1), ∑ q ∈ Finset.range (j + 1), Dxy i j (u s) z * F p q z :=
      funext fun z => by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => Finset.mul_sum _ _ _
    rw [heq_f]; refine ⟨hint_s, ?_⟩
    rw [integral_sum _ fun p hp => integrable_sum _ fun q hq =>
        (hF p (Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)) q (Nat.lt_succ_iff.mp (Finset.mem_range.mp hq))).1]
    have h1 : |∑ p ∈ Finset.range (i + 1), ∫ z, ∑ q ∈ Finset.range (j + 1), Dxy i j (u s) z * F p q z| ≤
        ∑ p ∈ Finset.range (i + 1), ∑ q ∈ Finset.range (j + 1), |∫ z, Dxy i j (u s) z * F p q z| := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p hp => ?_)
      rw [integral_sum _ fun q hq =>
        (hF p (Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)) q (Nat.lt_succ_iff.mp (Finset.mem_range.mp hq))).1]
      exact Finset.abs_sum_le_sum_abs _ _
    calc (α i j) ^ 2 * |∑ p ∈ Finset.range (i + 1), ∫ z, ∑ q ∈ Finset.range (j + 1), Dxy i j (u s) z * F p q z|
        ≤ (α i j) ^ 2 * ∑ p ∈ Finset.range (i + 1), ∑ q ∈ Finset.range (j + 1), |∫ z, Dxy i j (u s) z * F p q z| :=
          mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
      _ = ∑ p ∈ Finset.range (i + 1), ∑ q ∈ Finset.range (j + 1), (α i j) ^ 2 * |∫ z, Dxy i j (u s) z * F p q z| := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => Finset.mul_sum _ _ _
      _ ≤ ∑ p ∈ Finset.range (i + 1), ∑ q ∈ Finset.range (j + 1), N s * B_pq p q :=
          Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun q hq =>
            (hF p (Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)) q (Nat.lt_succ_iff.mp (Finset.mem_range.mp hq))).2
      _ = N s * ∑ p ∈ Finset.range (i + 1), ∑ q ∈ Finset.range (j + 1), B_pq p q := by
          symm; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => Finset.mul_sum _ _ _
  have hbin_le : (∑ p ∈ Finset.range (i + 1), ∑ q ∈ Finset.range (j + 1), (Nat.choose i p : ℝ) * (Nat.choose j q : ℝ)) ≤ K_bin := by
    have h1 : ∑ p ∈ Finset.range (i + 1), ∑ q ∈ Finset.range (j + 1), (Nat.choose i p : ℝ) * (Nat.choose j q : ℝ) =
        (∑ p ∈ Finset.range (i + 1), (Nat.choose i p : ℝ)) * (∑ q ∈ Finset.range (j + 1), (Nat.choose j q : ℝ)) := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun p _ => (Finset.mul_sum _ _ _).symm
    rw [h1]
    have hci : ∑ p ∈ Finset.range (i + 1), (Nat.choose i p : ℝ) = (2 : ℝ) ^ i := by exact_mod_cast Nat.sum_range_choose i
    have hcj : ∑ q ∈ Finset.range (j + 1), (Nat.choose j q : ℝ) = (2 : ℝ) ^ j := by exact_mod_cast Nat.sum_range_choose j
    rw [hci, hcj, ← pow_add]; exact pow_le_pow_right₀ (by norm_num) hij
  let F3 : ℕ → ℕ → ℝ × ℝ → ℝ := fun p q z =>
    if p = 0 ∧ q = 0 then 0
    else (Nat.choose i p : ℝ) * (Nat.choose j q : ℝ) *
      (Dxy p q (fun w => (V_nl s w).1) z * Dxy (i - p + 1) (j - q) (u s) z +
       Dxy p q (fun w => (V_nl s w).2) z * Dxy (i - p) (j - q + 1) (u s) z)
  let B_quad : ℝ := 2 * (12 * C_K + 12 * C_sob * √C_cz) * M_nu * (lv.L * exp (|K.C| * lv.l)) * W_inv ^ 2 * (N s) ^ 2
  have hα_le_ginv : α i j ≤ (Frame.g F s)⁻¹ := by
    dsimp only [α]; rw [mul_assoc]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (hW_bds hij).2 (inv_nonneg.mpr hgs_pos.le)
  have hres := hsum_pair F3 (fun p q => (Nat.choose i p : ℝ) * (Nat.choose j q : ℝ) * B_quad)
    (fun p hp q hq => by
      by_cases h00 : p = 0 ∧ q = 0
      · have h0 : F3 p q = fun _ => 0 := funext fun z => by simp [F3, h00]
        rw [h0]; simp only [mul_zero, integral_zero, abs_zero]
        exact ⟨integrable_zero _ _ _, by dsimp [B_quad]; positivity⟩
      · have hpq1 : 1 ≤ p + q := by omega
        have hT1c : Continuous (fun z => Dxy p q (fun w => (V_nl s w).1) z * Dxy (i - p + 1) (j - q) (u s) z) :=
          (continuous_Dxy p q (contDiff_fst.comp ((hVnl_sm s hs).of_le (by exact_mod_cast (by omega : p + q ≤ m + 1))))).mul
            (continuous_Dxy (i - p + 1) (j - q) ((hu_sm s hs).of_le (by exact_mod_cast (by omega : i - p + 1 + (j - q) ≤ m + 2))))
        have hT2c : Continuous (fun z => Dxy p q (fun w => (V_nl s w).2) z * Dxy (i - p) (j - q + 1) (u s) z) :=
          (continuous_Dxy p q (contDiff_snd.comp ((hVnl_sm s hs).of_le (by exact_mod_cast (by omega : p + q ≤ m + 1))))).mul
            (continuous_Dxy (i - p) (j - q + 1) ((hu_sm s hs).of_le (by exact_mod_cast (by omega : i - p + (j - q + 1) ≤ m + 2))))
        have hL2_pair_q : (Integrable (fun z => (Dxy p q (fun w => (V_nl s w).1) z * Dxy (i - p + 1) (j - q) (u s) z) ^ 2) volume ∧
            α i j * √(∫ z, (Dxy p q (fun w => (V_nl s w).1) z * Dxy (i - p + 1) (j - q) (u s) z) ^ 2) ≤ B_quad / 2) ∧
            (Integrable (fun z => (Dxy p q (fun w => (V_nl s w).2) z * Dxy (i - p) (j - q + 1) (u s) z) ^ 2) volume ∧
            α i j * √(∫ z, (Dxy p q (fun w => (V_nl s w).2) z * Dxy (i - p) (j - q + 1) (u s) z) ^ 2) ≤ B_quad / 2) := by
          by_cases hlow : p + q + 2 ≤ m
          · -- Case A (`p + q + 2 ≤ m`): put `Dxy p q V_nl` in `L^∞` via `Kd_sobolev_Linf_le`!
            -- First show `HkPlaneLe 2 (Dxy p q (uε s)) (12 * (lv.L * exp (|K.C| * lv.l)) * W_inv * N s)`!
            have hH2_uε : HkPlaneLe 2 (Dxy p q (uε s)) (12 * (lv.L * exp (|K.C| * lv.l)) * W_inv * N s) := by
              have hE_uε_le : scalarEnergy lv F t0 m s (uε s) ≤ N s := by
                refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb => ?_)
                have hab : a + b ≤ m := by have := Finset.mem_range.mp ha; have := Finset.mem_range.mp hb; omega
                refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                have heq_ab : Dxy a b (uε s) = SQG.FinishAux.mollifyAux ϱ ε (Dxy a b (u s)) :=
                  Dxy_mollifyAux_commute ϱ hε hBu a b ((hu_sm s hs).of_le (by exact_mod_cast (by omega : a + b ≤ m + 2)))
                    (fun k hk w => hu_bd s hs k (by omega) w)
                rw [heq_ab]
                exact (mollifyAux_L2_le ϱ hε
                  (continuous_Dxy a b ((hu_sm s hs).of_le (by exact_mod_cast (by omega : a + b ≤ m + 2))))
                  (fun w => (abs_Dxy_le_norm_iteratedFDeriv a b ((hu_sm s hs).of_le (by exact_mod_cast (by omega : a + b ≤ m + 2))) w).trans
                    (hu_bd s hs (a + b) (by omega) w))
                  (hD_u_L2 s hs a b (by omega)).1).2
              have hH2_uε_raw := HkPlaneLe_two_Dxy_of_scalarEnergy hold hQ1 hL1 hl0 ht0_mem hs0 hlow
                ((huε_sm s hs).of_le (WithTop.coe_le_coe.mpr le_top))
                (fun a b hab => by
                  have heq_ab : Dxy a b (uε s) = SQG.FinishAux.mollifyAux ϱ ε (Dxy a b (u s)) :=
                    Dxy_mollifyAux_commute ϱ hε hBu a b ((hu_sm s hs).of_le (by exact_mod_cast (by omega : a + b ≤ m + 2)))
                      (fun k hk w => hu_bd s hs k (by omega) w)
                  rw [heq_ab]
                  exact (mollifyAux_L2_le ϱ hε
                    (continuous_Dxy a b ((hu_sm s hs).of_le (by exact_mod_cast (by omega : a + b ≤ m + 2))))
                    (fun w => (abs_Dxy_le_norm_iteratedFDeriv a b ((hu_sm s hs).of_le (by exact_mod_cast (by omega : a + b ≤ m + 2))) w).trans
                      (hu_bd s hs (a + b) (by omega) w))
                    (hD_u_L2 s hs a b (by omega)).1).1)
              refine ⟨hH2_uε_raw.1, fun r hr => ⟨(hH2_uε_raw.2 r hr).1, (hH2_uε_raw.2 r hr).2.trans ?_⟩⟩
              exact pow_le_pow_left₀ (mul_nonneg (by positivity) (scalarEnergy_nonneg _ _ _ _ _ _))
                (mul_le_mul_of_nonneg_left hE_uε_le (by positivity)) 2
            -- Uniform `C³` bound on `Dxy p q (uε s)` (for `Kd_sobolev_Linf_le`) from `mollifyAux_L2_to_Cm (p + q + 3)`!
            obtain ⟨B_m3, hBm3_nn, _, hBm3_bd, _⟩ := mollifyAux_joint_cont_and_Cm ϱ hε hBu hMu (m + 3) hu_c0
              (fun σ hσ z => by simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hu_bd σ hσ 0 (Nat.zero_le _) z)
              (fun σ hσ => by have h0 := (hu_Hm1 σ hσ).2 0 (Nat.zero_le _); simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs, sq_abs] using h0)
            have hD_uε_C3 : ∀ r ≤ 3, ∀ z, ‖iteratedFDeriv ℝ r (Dxy p q (uε s)) z‖ ≤ (2 : ℝ) ^ 3 * B_m3 := fun r hr z => by
              have hsm_r : ContDiff ℝ r (Dxy p q (uε s)) :=
                contDiff_Dxy p q r ((huε_sm s hs).of_le (WithTop.coe_le_coe.mpr le_top))
              refine (norm_iteratedFDeriv_le_sum_Dxy r hsm_r z).trans ?_
              have hterm : ∀ a ∈ Finset.range (r + 1), (r.choose a : ℝ) * |Dxy a (r - a) (Dxy p q (uε s)) z| ≤ (r.choose a : ℝ) * B_m3 := fun a ha => by
                have ha_le : a ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
                rw [Dxy_comp p q a (r - a) ((huε_sm s hs).of_le (WithTop.coe_le_coe.mpr le_top)) z]
                exact mul_le_mul_of_nonneg_left
                  ((abs_Dxy_le_norm_iteratedFDeriv (p + a) (q + (r - a))
                    ((huε_sm s hs).of_le (WithTop.coe_le_coe.mpr le_top)) z).trans (hBm3_bd s hs _ (by omega) z))
                  (Nat.cast_nonneg _)
              calc ∑ a ∈ Finset.range (r + 1), (r.choose a : ℝ) * |Dxy a (r - a) (Dxy p q (uε s)) z|
                  ≤ ∑ a ∈ Finset.range (r + 1), (r.choose a : ℝ) * B_m3 := Finset.sum_le_sum hterm
                _ = (∑ a ∈ Finset.range (r + 1), (r.choose a : ℝ)) * B_m3 := (Finset.sum_mul _ _ _).symm
                _ = (2 : ℝ) ^ r * B_m3 := by rw [show (∑ a ∈ Finset.range (r + 1), (r.choose a : ℝ)) = (2 : ℝ) ^ r by exact_mod_cast Nat.sum_range_choose r]
                _ ≤ (2 : ℝ) ^ 3 * B_m3 := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hr) hBm3_nn
            have hVnl_Linf : ∀ z, |Dxy p q (fun w => (V_nl s w).1) z| ≤
                M_nu * C_K * (12 * (lv.L * exp (|K.C| * lv.l)) * W_inv * N s) ∧
                |Dxy p q (fun w => (V_nl s w).2) z| ≤
                M_nu * C_K * (12 * (lv.L * exp (|K.C| * lv.l)) * W_inv * N s) := by
              intro z
              have hK := hKd_Linf hd2 (by positivity) (by positivity)
                (contDiff_Dxy p q 3 ((huε_sm s hs).of_le (WithTop.coe_le_coe.mpr le_top))) hD_uε_C3 hH2_uε z
              have hcomm := Dxy_Kd_commute ϱ hd hBmoll_nn p q ((huε_sm s hs).of_le (WithTop.coe_le_coe.mpr le_top))
                (fun k hk w => huε_bd s hs k (by omega) w)
              have h1 : |Dxy p q (fun w => (V_nl s w).1) z| = |ν s| * |(Kd ϱ d (Dxy p q (uε s)) z).1| := by
                have hf1 : ContDiff ℝ (p + q : ℕ) (fun w => (Kd ϱ d (uε s) w).1) :=
                  contDiff_fst.comp ((hKd_sm s hs).of_le (by exact_mod_cast (by omega : p + q ≤ m + 1)))
                change |Dxy p q (fun w => ν s * (Kd ϱ d (uε s) w).1) z| = _
                rw [congr_fun (Dxy_const_mul p q (ν s) hf1) z, congr_fun hcomm.1 z, abs_mul]
              have h2 : |Dxy p q (fun w => (V_nl s w).2) z| = |ν s| * |(Kd ϱ d (Dxy p q (uε s)) z).2| := by
                have hf2 : ContDiff ℝ (p + q : ℕ) (fun w => (Kd ϱ d (uε s) w).2) :=
                  contDiff_snd.comp ((hKd_sm s hs).of_le (by exact_mod_cast (by omega : p + q ≤ m + 1)))
                change |Dxy p q (fun w => ν s * (Kd ϱ d (uε s) w).2) z| = _
                rw [congr_fun (Dxy_const_mul p q (ν s) hf2) z, congr_fun hcomm.2 z, abs_mul]
              have hc1 : |(Kd ϱ d (Dxy p q (uε s)) z).1| ≤ ‖Kd ϱ d (Dxy p q (uε s)) z‖ := by
                rw [← Real.norm_eq_abs]; exact norm_fst_le _
              have hc2 : |(Kd ϱ d (Dxy p q (uε s)) z).2| ≤ ‖Kd ϱ d (Dxy p q (uε s)) z‖ := by
                rw [← Real.norm_eq_abs]; exact norm_snd_le _
              rw [h1, h2]
              exact ⟨by rw [mul_assoc]; exact mul_le_mul (hν_bd s hs) (hc1.trans hK) (abs_nonneg _) hMnu,
                by rw [mul_assoc]; exact mul_le_mul (hν_bd s hs) (hc2.trans hK) (abs_nonneg _) hMnu⟩
            set M_L : ℝ := M_nu * C_K * (12 * (lv.L * exp (|K.C| * lv.l)) * W_inv * N s)
            have hML_nn : 0 ≤ M_L := by positivity
            have hML_le : M_L * (W_inv * N s) ≤ B_quad / 2 := by
              dsimp only [M_L, B_quad]
              have : 0 ≤ 12 * C_sob * √C_cz * M_nu * (lv.L * exp (|K.C| * lv.l)) * W_inv ^ 2 * (N s) ^ 2 := by positivity
              linarith
            constructor
            · have hpt : ∀ z, (Dxy p q (fun w => (V_nl s w).1) z * Dxy (i - p + 1) (j - q) (u s) z) ^ 2 ≤
                  M_L ^ 2 * (Dxy (i - p + 1) (j - q) (u s) z) ^ 2 := fun z => by
                rw [mul_pow]; exact mul_le_mul_of_nonneg_right (by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hVnl_Linf z).1 2) (sq_nonneg _)
              have hint : Integrable (fun z => (Dxy p q (fun w => (V_nl s w).1) z * Dxy (i - p + 1) (j - q) (u s) z) ^ 2) volume :=
                ((hD_u_L2 s hs (i - p + 1) (j - q) (by omega)).1.const_mul (M_L ^ 2)).mono' (hT1c.pow 2).aestronglyMeasurable
                  (Eventually.of_forall fun z => by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hpt z)
              refine ⟨hint, ?_⟩
              have hsq := Real.sqrt_le_sqrt ((integral_mono hint ((hD_u_L2 s hs (i - p + 1) (j - q) (by omega)).1.const_mul _) hpt).trans
                (le_of_eq (integral_const_mul _ _)))
              rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hML_nn] at hsq
              calc α i j * √(∫ z, (Dxy p q (fun w => (V_nl s w).1) z * Dxy (i - p + 1) (j - q) (u s) z) ^ 2)
                  ≤ (Frame.g F s)⁻¹ * (M_L * √(∫ z, (Dxy (i - p + 1) (j - q) (u s) z) ^ 2)) :=
                    mul_le_mul hα_le_ginv hsq (Real.sqrt_nonneg _) (inv_nonneg.mpr hgs_pos.le)
                _ ≤ (Frame.g F s)⁻¹ * (M_L * (Frame.g F s * W_inv * N s)) :=
                    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hL2_le_gWN (i - p + 1) (j - q) (by omega)) hML_nn) (inv_nonneg.mpr hgs_pos.le)
                _ = M_L * (W_inv * N s) := by field_simp [hgs_pos.ne']
                _ ≤ B_quad / 2 := hML_le
            · have hpt : ∀ z, (Dxy p q (fun w => (V_nl s w).2) z * Dxy (i - p) (j - q + 1) (u s) z) ^ 2 ≤
                  M_L ^ 2 * (Dxy (i - p) (j - q + 1) (u s) z) ^ 2 := fun z => by
                rw [mul_pow]; exact mul_le_mul_of_nonneg_right (by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hVnl_Linf z).2 2) (sq_nonneg _)
              have hint : Integrable (fun z => (Dxy p q (fun w => (V_nl s w).2) z * Dxy (i - p) (j - q + 1) (u s) z) ^ 2) volume :=
                ((hD_u_L2 s hs (i - p) (j - q + 1) (by omega)).1.const_mul (M_L ^ 2)).mono' (hT2c.pow 2).aestronglyMeasurable
                  (Eventually.of_forall fun z => by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hpt z)
              refine ⟨hint, ?_⟩
              have hsq := Real.sqrt_le_sqrt ((integral_mono hint ((hD_u_L2 s hs (i - p) (j - q + 1) (by omega)).1.const_mul _) hpt).trans
                (le_of_eq (integral_const_mul _ _)))
              rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hML_nn] at hsq
              calc α i j * √(∫ z, (Dxy p q (fun w => (V_nl s w).2) z * Dxy (i - p) (j - q + 1) (u s) z) ^ 2)
                  ≤ (Frame.g F s)⁻¹ * (M_L * √(∫ z, (Dxy (i - p) (j - q + 1) (u s) z) ^ 2)) :=
                    mul_le_mul hα_le_ginv hsq (Real.sqrt_nonneg _) (inv_nonneg.mpr hgs_pos.le)
                _ ≤ (Frame.g F s)⁻¹ * (M_L * (Frame.g F s * W_inv * N s)) :=
                    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hL2_le_gWN (i - p) (j - q + 1) (by omega)) hML_nn) (inv_nonneg.mpr hgs_pos.le)
                _ = M_L * (W_inv * N s) := by field_simp [hgs_pos.ne']
                _ ≤ B_quad / 2 := hML_le
          · -- Case B (`p + q ≥ m - 1`): put `Dxy (i-p+1) (j-q) u` in `L^∞` via `sobolev2D_Linf_le` and `Dxy p q V_nl` in `L²`!
            have hhigh1 : (i - p + 1) + (j - q) + 2 ≤ m := by omega
            have hhigh2 : (i - p) + (j - q + 1) + 2 ≤ m := by omega
            have hH2_1 := HkPlaneLe_two_Dxy_of_scalarEnergy hold hQ1 hL1 hl0 ht0_mem hs0 hhigh1
              ((hu_sm s hs).of_le (by exact_mod_cast (by omega : m ≤ m + 2)))
              (fun a b hab => (hD_u_L2 s hs a b (by omega)).1)
            have hH2_2 := HkPlaneLe_two_Dxy_of_scalarEnergy hold hQ1 hL1 hl0 ht0_mem hs0 hhigh2
              ((hu_sm s hs).of_le (by exact_mod_cast (by omega : m ≤ m + 2)))
              (fun a b hab => (hD_u_L2 s hs a b (by omega)).1)
            set M_S : ℝ := C_sob * (12 * (lv.L * exp (|K.C| * lv.l)) * W_inv * N s)
            have hMS_nn : 0 ≤ M_S := by positivity
            have hLinf1 : ∀ z, |Dxy (i - p + 1) (j - q) (u s) z| ≤ M_S := fun z =>
              hSob_Linf _ _ (by positivity) hH2_1 z
            have hLinf2 : ∀ z, |Dxy (i - p) (j - q + 1) (u s) z| ≤ M_S := fun z =>
              hSob_Linf _ _ (by positivity) hH2_2 z
            have hVpq_L2 := hD_Vnl_L2 s hs p q (by omega)
            have hMS_le : M_S * ((M_nu * √C_cz) * (W_inv * N s)) ≤ B_quad / 2 := by
              dsimp only [M_S, B_quad]
              have : 0 ≤ 12 * C_K * M_nu * (lv.L * exp (|K.C| * lv.l)) * W_inv ^ 2 * (N s) ^ 2 := by positivity
              linarith
            constructor
            · have hpt : ∀ z, (Dxy p q (fun w => (V_nl s w).1) z * Dxy (i - p + 1) (j - q) (u s) z) ^ 2 ≤
                  M_S ^ 2 * (Dxy p q (fun w => (V_nl s w).1) z) ^ 2 := fun z => by
                rw [mul_pow, mul_comm]
                exact mul_le_mul_of_nonneg_right (by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hLinf1 z) 2) (sq_nonneg _)
              have hint : Integrable (fun z => (Dxy p q (fun w => (V_nl s w).1) z * Dxy (i - p + 1) (j - q) (u s) z) ^ 2) volume :=
                (hVpq_L2.1.1.const_mul (M_S ^ 2)).mono' (hT1c.pow 2).aestronglyMeasurable
                  (Eventually.of_forall fun z => by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hpt z)
              refine ⟨hint, ?_⟩
              have hsq1 := Real.sqrt_le_sqrt ((integral_mono hint (hVpq_L2.1.1.const_mul _) hpt).trans (le_of_eq (integral_const_mul _ _)))
              rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hMS_nn] at hsq1
              have hsq2 := Real.sqrt_le_sqrt hVpq_L2.1.2
              rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)] at hsq2
              calc α i j * √(∫ z, (Dxy p q (fun w => (V_nl s w).1) z * Dxy (i - p + 1) (j - q) (u s) z) ^ 2)
                  ≤ (Frame.g F s)⁻¹ * (M_S * ((M_nu * √C_cz) * √(∫ z, (Dxy p q (u s) z) ^ 2))) :=
                    mul_le_mul hα_le_ginv (hsq1.trans (mul_le_mul_of_nonneg_left hsq2 hMS_nn)) (Real.sqrt_nonneg _) (inv_nonneg.mpr hgs_pos.le)
                _ ≤ (Frame.g F s)⁻¹ * (M_S * ((M_nu * √C_cz) * (Frame.g F s * W_inv * N s))) :=
                    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hL2_le_gWN p q (by omega)) (by positivity)) hMS_nn) (inv_nonneg.mpr hgs_pos.le)
                _ = M_S * ((M_nu * √C_cz) * (W_inv * N s)) := by field_simp [hgs_pos.ne']
                _ ≤ B_quad / 2 := hMS_le
            · have hpt : ∀ z, (Dxy p q (fun w => (V_nl s w).2) z * Dxy (i - p) (j - q + 1) (u s) z) ^ 2 ≤
                  M_S ^ 2 * (Dxy p q (fun w => (V_nl s w).2) z) ^ 2 := fun z => by
                rw [mul_pow, mul_comm]
                exact mul_le_mul_of_nonneg_right (by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hLinf2 z) 2) (sq_nonneg _)
              have hint : Integrable (fun z => (Dxy p q (fun w => (V_nl s w).2) z * Dxy (i - p) (j - q + 1) (u s) z) ^ 2) volume :=
                (hVpq_L2.2.1.const_mul (M_S ^ 2)).mono' (hT2c.pow 2).aestronglyMeasurable
                  (Eventually.of_forall fun z => by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hpt z)
              refine ⟨hint, ?_⟩
              have hsq1 := Real.sqrt_le_sqrt ((integral_mono hint (hVpq_L2.2.1.const_mul _) hpt).trans (le_of_eq (integral_const_mul _ _)))
              rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hMS_nn] at hsq1
              have hsq2 := Real.sqrt_le_sqrt hVpq_L2.2.2
              rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)] at hsq2
              calc α i j * √(∫ z, (Dxy p q (fun w => (V_nl s w).2) z * Dxy (i - p) (j - q + 1) (u s) z) ^ 2)
                  ≤ (Frame.g F s)⁻¹ * (M_S * ((M_nu * √C_cz) * √(∫ z, (Dxy p q (u s) z) ^ 2))) :=
                    mul_le_mul hα_le_ginv (hsq1.trans (mul_le_mul_of_nonneg_left hsq2 hMS_nn)) (Real.sqrt_nonneg _) (inv_nonneg.mpr hgs_pos.le)
                _ ≤ (Frame.g F s)⁻¹ * (M_S * ((M_nu * √C_cz) * (Frame.g F s * W_inv * N s))) :=
                    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hL2_le_gWN p q (by omega)) (by positivity)) hMS_nn) (inv_nonneg.mpr hgs_pos.le)
                _ = M_S * ((M_nu * √C_cz) * (W_inv * N s)) := by field_simp [hgs_pos.ne']
                _ ≤ B_quad / 2 := hMS_le
        obtain ⟨hi1, hb1⟩ := hpair _ hT1c hL2_pair_q.1.1
        obtain ⟨hi2, hb2⟩ := hpair _ hT2c hL2_pair_q.2.1
        set c_pq : ℝ := (Nat.choose i p : ℝ) * (Nat.choose j q : ℝ)
        have hcpq_nn : 0 ≤ c_pq := by positivity
        have heq_F3 : (fun z => Dxy i j (u s) z * F3 p q z) = fun z =>
            c_pq * (Dxy i j (u s) z * (Dxy p q (fun w => (V_nl s w).1) z * Dxy (i - p + 1) (j - q) (u s) z) +
              Dxy i j (u s) z * (Dxy p q (fun w => (V_nl s w).2) z * Dxy (i - p) (j - q + 1) (u s) z)) :=
          funext fun z => by simp only [F3, h00, ite_false, c_pq]; ring
        rw [heq_F3]
        refine ⟨(hi1.add hi2).const_mul c_pq, ?_⟩
        rw [integral_const_mul, integral_add hi1 hi2, abs_mul, abs_of_nonneg hcpq_nn]
        have hbd1' : (α i j) ^ 2 * |∫ z, Dxy i j (u s) z * (Dxy p q (fun w => (V_nl s w).1) z * Dxy (i - p + 1) (j - q) (u s) z)| ≤
            N s * (B_quad / 2) := hb1.trans (mul_le_mul_of_nonneg_left hL2_pair_q.1.2 hN_nn)
        have hbd2' : (α i j) ^ 2 * |∫ z, Dxy i j (u s) z * (Dxy p q (fun w => (V_nl s w).2) z * Dxy (i - p) (j - q + 1) (u s) z)| ≤
            N s * (B_quad / 2) := hb2.trans (mul_le_mul_of_nonneg_left hL2_pair_q.2.2 hN_nn)
        set I1 : ℝ := ∫ z, Dxy i j (u s) z * (Dxy p q (fun w => (V_nl s w).1) z * Dxy (i - p + 1) (j - q) (u s) z)
        set I2 : ℝ := ∫ z, Dxy i j (u s) z * (Dxy p q (fun w => (V_nl s w).2) z * Dxy (i - p) (j - q + 1) (u s) z)
        calc (α i j) ^ 2 * (c_pq * |I1 + I2|)
            ≤ c_pq * ((α i j) ^ 2 * |I1| + (α i j) ^ 2 * |I2|) := by
              have htr := mul_le_mul_of_nonneg_left (abs_add_le I1 I2) (mul_nonneg (sq_nonneg (α i j)) hcpq_nn)
              linarith
          _ ≤ c_pq * (N s * (B_quad / 2) + N s * (B_quad / 2)) := mul_le_mul_of_nonneg_left (add_le_add hbd1' hbd2') hcpq_nn
          _ = N s * (c_pq * B_quad) := by ring)
  refine ⟨hres.1, hres.2.trans (mul_le_mul_of_nonneg_left ?_ hN_nn)⟩
  calc ∑ p ∈ Finset.range (i + 1), ∑ q ∈ Finset.range (j + 1), (Nat.choose i p : ℝ) * (Nat.choose j q : ℝ) * B_quad
      = (∑ p ∈ Finset.range (i + 1), ∑ q ∈ Finset.range (j + 1), (Nat.choose i p : ℝ) * (Nat.choose j q : ℝ)) * B_quad := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun p _ => (Finset.sum_mul _ _ _).symm
    _ ≤ K_bin * B_quad := mul_le_mul_of_nonneg_right hbin_le (by dsimp [B_quad]; positivity)
    _ = (β_per * M_nu * (lv.L * exp (|K.C| * lv.l)) * W_inv ^ 2) * (N s) ^ 2 := by dsimp [B_quad, β_per]; ring

private lemma bs_R_bound (ϱ : GevreyBump) {m : ℕ} (hm4 : 4 ≤ m)
    {C_cz C_K C_sob : ℝ} (hCcz_pos : 0 < C_cz) (hCK_pos : 0 < C_K) (hCsob_pos : 0 < C_sob)
    (hKd_Linf : ∀ {d B M : ℝ}, 2 ≤ d → 0 ≤ B → 0 ≤ M → ∀ {u : ℝ × ℝ → ℝ},
      ContDiff ℝ 3 u → (∀ k ≤ 3, ∀ z, ‖iteratedFDeriv ℝ k u z‖ ≤ B) →
      HkPlaneLe 2 u M → ∀ z, ‖Kd ϱ d u z‖ ≤ C_K * M)
    (hSob_Linf : ∀ (f : ℝ × ℝ → ℝ) (M : ℝ), 0 ≤ M → HkPlaneLe 2 f M → ∀ z, |f z| ≤ C_sob * M)
    {K : OldConsts} {τ_p : ℝ} {lv : Level} {M F : ℝ → Mat2} {b0 : ℝ → ℝ}
    (hold : OldHyp K τ_p lv M F b0)
    (hQ1 : 1 ≤ lv.Q) (hL1 : 1 ≤ lv.L) (hl0 : 0 ≤ lv.l) (hL2_Q610 : lv.L ^ 2 ≤ lv.Q ^ (610 : ℝ))
    {t0 t₁ t₂ d ε M_bS M_Vbg M_nu M_We M_Fsrc B_u M_u B_moll : ℝ}
    (ht0_pos : 0 < t0) (ht0_le : t0 ≤ lv.T) (ht1_nn : 0 ≤ t₁) (ht2_le : t₂ ≤ t0)
    (hd2 : 2 ≤ d) (hε : 0 < ε) (hMbS : 0 ≤ M_bS) (hMVbg : 0 ≤ M_Vbg) (hMnu : 0 ≤ M_nu)
    (hMWe : 0 ≤ M_We) (hMFsrc : 0 ≤ M_Fsrc) (hBu : 0 ≤ B_u) (hMu : 0 ≤ M_u) (hBmoll_nn : 0 ≤ B_moll)
    (hbS_bd : ∀ s ∈ Icc t₁ t₂, |Frame.bStar M F s| ≤ M_bS)
    {ν : ℝ → ℝ} {V_bg : ℝ → ℝ × ℝ → ℝ × ℝ} {W_e F_src u : ℝ → ℝ × ℝ → ℝ}
    (hν_bd : ∀ s ∈ Icc t₁ t₂, |ν s| ≤ M_nu)
    (hVbg_sm : ∀ s ∈ Icc t₁ t₂, ContDiff ℝ (m + 1 : ℕ) (V_bg s))
    (hVbg_bd : ∀ s ∈ Icc t₁ t₂, ∀ r ≤ m + 1, ∀ z, ‖iteratedFDeriv ℝ r (V_bg s) z‖ ≤ M_Vbg)
    (hWe_sm : ∀ s ∈ Icc t₁ t₂, ContDiff ℝ (m + 2 : ℕ) (W_e s))
    (hWe_bd : ∀ s ∈ Icc t₁ t₂, ∀ r ≤ m + 1, ∀ z, ‖iteratedFDeriv ℝ r (W_e s) z‖ ≤ M_We)
    (hFsrc_sm : ∀ s ∈ Icc t₁ t₂, ContDiff ℝ (m + 1 : ℕ) (F_src s))
    (hFsrc_Hm : ∀ s ∈ Icc t₁ t₂, HkPlaneLe m (F_src s) M_Fsrc)
    (hu_sm : ∀ s ∈ Icc t₁ t₂, ContDiff ℝ (m + 2 : ℕ) (u s))
    (hu_c0 : ContinuousOn (fun a : ℝ × (ℝ × ℝ) => u a.1 a.2) (Icc t₁ t₂ ×ˢ univ))
    (hu_bd : ∀ s ∈ Icc t₁ t₂, ∀ r ≤ m + 1, ∀ z, ‖iteratedFDeriv ℝ r (u s) z‖ ≤ B_u)
    (hu_Hm1 : ∀ s ∈ Icc t₁ t₂, HkPlaneLe (m + 1) (u s) M_u)
    (huε_sm : ∀ s ∈ Icc t₁ t₂, ContDiff ℝ ∞ (SQG.FinishAux.mollifyAux ϱ ε (u s)))
    (huε_bd : ∀ s ∈ Icc t₁ t₂, ∀ r ≤ m + 2, ∀ z, ‖iteratedFDeriv ℝ r (SQG.FinishAux.mollifyAux ϱ ε (u s)) z‖ ≤ B_moll)
    (hKd_sm : ∀ s ∈ Icc t₁ t₂, ContDiff ℝ (m + 1 : ℕ) (Kd ϱ d (SQG.FinishAux.mollifyAux ϱ ε (u s))))
    (hVnl_sm : ∀ s ∈ Icc t₁ t₂, ContDiff ℝ (m + 1 : ℕ) (fun q => ν s • Kd ϱ d (SQG.FinishAux.mollifyAux ϱ ε (u s)) q))
    (hD_u_L2 : ∀ s ∈ Icc t₁ t₂, ∀ a b, a + b ≤ m + 1 →
      Integrable (fun z => (Dxy a b (u s) z) ^ 2) volume ∧ ∫ z, (Dxy a b (u s) z) ^ 2 ≤ M_u ^ 2)
    (hD_Vnl_L2 : ∀ s ∈ Icc t₁ t₂, ∀ p q, p + q ≤ m →
      (Integrable (fun z => (Dxy p q (fun w => (ν s • Kd ϱ d (SQG.FinishAux.mollifyAux ϱ ε (u s)) w).1) z) ^ 2) volume ∧
       ∫ z, (Dxy p q (fun w => (ν s • Kd ϱ d (SQG.FinishAux.mollifyAux ϱ ε (u s)) w).1) z) ^ 2 ≤ (M_nu * √C_cz) ^ 2 * ∫ z, (Dxy p q (u s) z) ^ 2) ∧
      (Integrable (fun z => (Dxy p q (fun w => (ν s • Kd ϱ d (SQG.FinishAux.mollifyAux ϱ ε (u s)) w).2) z) ^ 2) volume ∧
       ∫ z, (Dxy p q (fun w => (ν s • Kd ϱ d (SQG.FinishAux.mollifyAux ϱ ε (u s)) w).2) z) ^ 2 ≤ (M_nu * √C_cz) ^ 2 * ∫ z, (Dxy p q (u s) z) ^ 2))
    {i j : ℕ} (hij : i + j ≤ m) {s : ℝ} (hs : s ∈ Icc t₁ t₂) :
    let K_bin : ℝ := (2 : ℝ) ^ m
    let a_per : ℝ := ((m : ℝ) + 1) + 1 + 6 * K_bin + 2 * K_bin * √C_cz
    let β_per : ℝ := 2 * K_bin * (12 * C_K + 12 * C_sob * √C_cz)
    let N : ℝ → ℝ := fun τ => scalarEnergy lv F t0 m τ (u τ)
    let W_inv : ℝ := (lv.Q ^ (610 : ℝ) * lv.L ^ 4 * exp (2 * |K.C| * lv.l)) ^ m
    let V_nl : ℝ → ℝ × ℝ → ℝ × ℝ := fun τ q => ν τ • Kd ϱ d (SQG.FinishAux.mollifyAux ϱ ε (u τ)) q
    let F_per : ℝ → ℝ := fun τ =>
      (a_per * (M_bS * ((lv.Q ^ (610 : ℝ))⁻¹ * lv.L ^ 2) + lv.Q ^ (610 : ℝ) * (M_Vbg + M_nu * M_We))) * N τ +
      (β_per * M_nu * (lv.L * exp (|K.C| * lv.l)) * W_inv ^ 2) * (N τ) ^ 2 +
      lv.L * M_Fsrc
    (SQG.FinishAux.weightC0 lv F t0 s ^ j) ^ 2 * (-(bsRij M F t0 V_bg V_nl W_e F_src u i j s)) ≤ 2 * N s * F_per s := by
  intro K_bin a_per β_per N W_inv V_nl F_per
  have hd : 0 < d := by linarith
  have hLpos : 0 < lv.L := lt_of_lt_of_le one_pos hL1
  have hQpos : 0 < lv.Q := lt_of_lt_of_le one_pos hQ1
  have hQ610_pos : 0 < lv.Q ^ (610 : ℝ) := Real.rpow_pos_of_pos hQpos _
  have hQ610_ge1 : 1 ≤ lv.Q ^ (610 : ℝ) := Real.one_le_rpow hQ1 (by norm_num)
  have ht0_mem : t0 ∈ Icc 0 lv.T := ⟨ht0_pos.le, ht0_le⟩
  have hsub12 : Icc t₁ t₂ ⊆ Icc 0 t0 := Icc_subset_Icc ht1_nn ht2_le
  have hW_inv_pos : 0 < W_inv := by dsimp [W_inv]; positivity
  let uε : ℝ → ℝ × ℝ → ℝ := fun τ => SQG.FinishAux.mollifyAux ϱ ε (u τ)
  let V_tot : ℝ → ℝ × ℝ → ℝ × ℝ := fun τ q => V_bg τ q + V_nl τ q
  let commTerm := bsCommTerm
  let g_ij := bsGij M F V_bg V_nl W_e F_src u
  let w_i := bsWi F t0
  let R_ij := bsRij M F t0 V_bg V_nl W_e F_src u
  have hs0 : s ∈ Icc 0 t0 := hsub12 hs
  have hgs_pos : 0 < Frame.g F s := hold.flow.g_pos hold.trace ⟨hs0.1, hs0.2.trans ht0_le⟩
  have hg_bds := frame_g_bounds hold hL1 hl0 ht0_mem hs0
  have hA_bds := SQG.FinishAux.weightA_bounds hold ht0_mem hs0
  have hC0_props := SQG.FinishAux.weightC0_props hold hQ1 ht0_mem
  have hC0_bds := hC0_props.1 s hs0
  have hW_bds := fun {a b : ℕ} (hab : a + b ≤ m) => SQG.FinishAux.weight_conversion_bounds hold hQ1 hL1 hl0 ht0_mem hs0 hab
  have hN_nn : 0 ≤ N s := scalarEnergy_nonneg lv F t0 m s (u s)
  -- `α a b := g(s)⁻¹ * A(s)^a * C₀(s)^b > 0`, and `α a b * √(∫ (Dxy a b u)²) ≤ N s`!
  let α : ℕ → ℕ → ℝ := fun a b => (Frame.g F s)⁻¹ * SQG.FinishAux.weightA F t0 s ^ a * SQG.FinishAux.weightC0 lv F t0 s ^ b
  have hα_pos : ∀ a b, 0 < α a b := fun a b =>
    mul_pos (mul_pos (inv_pos.mpr hgs_pos) (pow_pos hA_bds.1 a)) (pow_pos hC0_bds.1 b)
  have hα_sq : ∀ a b, (α a b) ^ 2 = (Frame.g F s ^ 2)⁻¹ * (SQG.FinishAux.weightA F t0 s ^ a) ^ 2 *
      (SQG.FinishAux.weightC0 lv F t0 s ^ b) ^ 2 := fun a b => by
    dsimp only [α]; rw [mul_pow, mul_pow, inv_pow]
  have hα_L2_le_N : ∀ a b, a + b ≤ m → α a b * √(∫ z, (Dxy a b (u s) z) ^ 2) ≤ N s := by
    intro a b hab
    have hterm := term_le_scalarEnergySq lv F t0 hab s (u s)
    rw [← hα_sq a b] at hterm
    have h1 := Real.sqrt_le_sqrt hterm
    rwa [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (hα_pos a b).le] at h1
  have hL2_le_gWN : ∀ a b, a + b ≤ m → √(∫ z, (Dxy a b (u s) z) ^ 2) ≤ Frame.g F s * W_inv * N s := by
    intro a b hab
    have hW_ge := (hW_bds hab).1
    have hW_inv_eq : ((lv.Q ^ (610 : ℝ) * lv.L ^ 4 * exp (2 * |K.C| * lv.l))⁻¹) ^ m = W_inv⁻¹ := by
      dsimp [W_inv]; rw [inv_pow]
    rw [hW_inv_eq] at hW_ge
    have hα_ge : (Frame.g F s * W_inv)⁻¹ ≤ α a b := by
      rw [mul_inv]; dsimp only [α]; rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hW_ge (inv_nonneg.mpr hgs_pos.le)
    have h1 := (mul_le_mul_of_nonneg_right hα_ge (Real.sqrt_nonneg _)).trans (hα_L2_le_N a b hab)
    have hpos_gW : 0 < Frame.g F s * W_inv := mul_pos hgs_pos hW_inv_pos
    have h2 := mul_le_mul_of_nonneg_left h1 hpos_gW.le
    rwa [← mul_assoc, mul_inv_cancel₀ hpos_gW.ne', one_mul] at h2
  -- 1. Exact cancellation of `(4i - 2) χ + 2 χ` against `-(2 i χ) v` inside `R_ij`!
  --    And `div V_tot = div V_bg` by `Kd_div_zero`!
  have hdiv_Vnl : ∀ z, partialX (fun q => (V_nl s q).1) z + partialY (fun q => (V_nl s q).2) z = 0 := by
    intro z
    have h1 : partialX (fun q => (V_nl s q).1) z = ν s * partialX (fun q => (Kd ϱ d (uε s) q).1) z := by
      have hf1 : ContDiff ℝ 1 (fun q => (Kd ϱ d (uε s) q).1) :=
        contDiff_fst.comp ((hKd_sm s hs).of_le (by exact_mod_cast (show 1 ≤ m + 1 by omega)))
      change partialX (fun q => ν s * (Kd ϱ d (uε s) q).1) z = _
      have := congr_fun (Dxy_const_mul 1 0 (ν s) hf1) z
      simpa [Dxy_succ_zero, Dxy_zero_zero] using this
    have h2 : partialY (fun q => (V_nl s q).2) z = ν s * partialY (fun q => (Kd ϱ d (uε s) q).2) z := by
      have hf2 : ContDiff ℝ 1 (fun q => (Kd ϱ d (uε s) q).2) :=
        contDiff_snd.comp ((hKd_sm s hs).of_le (by exact_mod_cast (show 1 ≤ m + 1 by omega)))
      change partialY (fun q => ν s * (Kd ϱ d (uε s) q).2) z = _
      have := congr_fun (Dxy_const_mul 0 1 (ν s) hf2) z
      simpa [Dxy_succ_right, Dxy_zero_zero] using this
    rw [h1, h2, ← mul_add, Kd_div_zero ϱ hd hBmoll_nn ((huε_sm s hs).of_le (WithTop.coe_le_coe.mpr le_top))
      (fun k hk q => huε_bd s hs k (by omega) q) z, mul_zero]
  have hdiv_Vtot : ∀ z, partialX (fun q => (V_tot s q).1) z + partialY (fun q => (V_tot s q).2) z =
      partialX (fun q => (V_bg s q).1) z + partialY (fun q => (V_bg s q).2) z := by
    intro z
    have h1 := congr_fun (Dxy_add 1 0 (contDiff_fst.comp ((hVbg_sm s hs).of_le (by exact_mod_cast (show 1 ≤ m + 1 by omega))))
      (contDiff_fst.comp ((hVnl_sm s hs).of_le (by exact_mod_cast (show 1 ≤ m + 1 by omega))))) z
    have h2 := congr_fun (Dxy_add 0 1 (contDiff_snd.comp ((hVbg_sm s hs).of_le (by exact_mod_cast (show 1 ≤ m + 1 by omega))))
      (contDiff_snd.comp ((hVnl_sm s hs).of_le (by exact_mod_cast (show 1 ≤ m + 1 by omega))))) z
    simp only [Dxy_succ_zero, Dxy_succ_right, Dxy_zero_zero] at h1 h2
    have h1' : partialX (fun q => (V_tot s q).1) z = partialX (fun q => (V_bg s q).1) z + partialX (fun q => (V_nl s q).1) z := h1
    have h2' : partialY (fun q => (V_tot s q).2) z = partialY (fun q => (V_bg s q).2) z + partialY (fun q => (V_nl s q).2) z := h2
    rw [h1', h2']; linarith [hdiv_Vnl z]
  -- Split `g_ij = -(2 i χ) v + g_rem` and bound each of the 5 terms of `g_rem` directly!
  let T_bS : ℝ × ℝ → ℝ := fun z => if j = 0 then 0 else (j : ℝ) * Frame.bStar M F s * Dxy (i + 1) (j - 1) (u s) z
  let T_Vbg : ℝ × ℝ → ℝ := fun z => commTerm V_bg u i j s z
  let T_Vnl : ℝ × ℝ → ℝ := fun z => commTerm V_nl u i j s z
  let T_We : ℝ × ℝ → ℝ := fun z => Dxy i j (fun w => fderiv ℝ (W_e s) w (V_nl s w)) z
  let T_Fsrc : ℝ × ℝ → ℝ := fun z => Dxy i j (F_src s) z
  let g_rem : ℝ × ℝ → ℝ := fun z => -T_bS z - T_Vbg z - T_Vnl z - T_We z + T_Fsrc z
  have hv_c : Continuous (Dxy i j (u s)) :=
    continuous_Dxy i j ((hu_sm s hs).of_le (by exact_mod_cast (by omega : i + j ≤ m + 2)))
  have hv_L2 := (hD_u_L2 s hs i j (by omega)).1
  -- Reusable pair helper: `T ∈ C⁰ ∩ L²` → `v * T ∈ L¹` and `(α i j)² |∫ v * T| ≤ N s * (α i j * √(∫ T²))`!
  have hpair : ∀ (T : ℝ × ℝ → ℝ), Continuous T → Integrable (fun z => (T z) ^ 2) volume →
      Integrable (fun z => Dxy i j (u s) z * T z) volume ∧
      (α i j) ^ 2 * |∫ z, Dxy i j (u s) z * T z| ≤ N s * (α i j * √(∫ z, (T z) ^ 2)) := by
    intro T hTc hT2
    have hint : Integrable (fun z => Dxy i j (u s) z * T z) volume :=
      ((hv_L2.add hT2).const_mul (1 / 2)).mono' (hv_c.mul hTc).aestronglyMeasurable
        (Eventually.of_forall fun z => by
          rw [Real.norm_eq_abs, abs_mul]; dsimp only [Pi.add_apply]
          nlinarith [sq_nonneg (|Dxy i j (u s) z| - |T z|), sq_abs (Dxy i j (u s) z), sq_abs (T z)])
    refine ⟨hint, ?_⟩
    have hcs := abs_integral_mul_le_L2 hv_c.aestronglyMeasurable hTc.aestronglyMeasurable hv_L2 hT2
    calc (α i j) ^ 2 * |∫ z, Dxy i j (u s) z * T z|
        ≤ (α i j) ^ 2 * (√(∫ z, (Dxy i j (u s) z) ^ 2) * √(∫ z, (T z) ^ 2)) :=
          mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
      _ = (α i j * √(∫ z, (Dxy i j (u s) z) ^ 2)) * (α i j * √(∫ z, (T z) ^ 2)) := by ring
      _ ≤ N s * (α i j * √(∫ z, (T z) ^ 2)) :=
          mul_le_mul_of_nonneg_right (hα_L2_le_N i j hij) (mul_nonneg (hα_pos i j).le (Real.sqrt_nonneg _))
  -- Helper: `C⁰` & `L²` & bound for `Dxy p q (V s).1/2`!
  have hD_vec_bd : ∀ (V : ℝ → ℝ × ℝ → ℝ × ℝ) (BV : ℝ),
      (∀ s ∈ Icc t₁ t₂, ContDiff ℝ (m + 1 : ℕ) (V s)) →
      (∀ s ∈ Icc t₁ t₂, ∀ r ≤ m + 1, ∀ z, ‖iteratedFDeriv ℝ r (V s) z‖ ≤ BV) →
      ∀ p q, p + q ≤ m → ∀ z,
        |Dxy p q (fun w => (V s w).1) z| ≤ BV ∧ |Dxy p q (fun w => (V s w).2) z| ≤ BV := by
    intro V BV hVs hVb p q hpq z
    have h1_le : ∀ (L : ℝ × ℝ →L[ℝ] ℝ), ‖L‖ ≤ 1 → |Dxy p q (fun w => L (V s w)) z| ≤ BV := fun L hL => by
      have hsm : ContDiff ℝ (p + q : ℕ) (fun w => L (V s w)) :=
        L.contDiff.comp ((hVs s hs).of_le (by exact_mod_cast (by omega : p + q ≤ m + 1)))
      refine (abs_Dxy_le_norm_iteratedFDeriv p q hsm z).trans ?_
      have hcomp := L.norm_iteratedFDeriv_comp_left
        (((hVs s hs).contDiffAt (x := z)).of_le (by exact_mod_cast (by omega : p + q ≤ m + 1))) le_rfl
      exact hcomp.trans ((mul_le_mul_of_nonneg_right hL (norm_nonneg _)).trans (by rw [one_mul]; exact hVb s hs (p + q) (by omega) z))
    exact ⟨h1_le (ContinuousLinearMap.fst ℝ ℝ ℝ) (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by rw [one_mul]; exact norm_fst_le v),
      h1_le (ContinuousLinearMap.snd ℝ ℝ ℝ) (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by rw [one_mul]; exact norm_snd_le v)⟩
  have hbin_le : (∑ p ∈ Finset.range (i + 1), ∑ q ∈ Finset.range (j + 1), (Nat.choose i p : ℝ) * (Nat.choose j q : ℝ)) ≤ K_bin := by
    have h1 : ∑ p ∈ Finset.range (i + 1), ∑ q ∈ Finset.range (j + 1), (Nat.choose i p : ℝ) * (Nat.choose j q : ℝ) =
        (∑ p ∈ Finset.range (i + 1), (Nat.choose i p : ℝ)) * (∑ q ∈ Finset.range (j + 1), (Nat.choose j q : ℝ)) := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun p _ => (Finset.mul_sum _ _ _).symm
    rw [h1]
    have hci : ∑ p ∈ Finset.range (i + 1), (Nat.choose i p : ℝ) = (2 : ℝ) ^ i := by exact_mod_cast Nat.sum_range_choose i
    have hcj : ∑ q ∈ Finset.range (j + 1), (Nat.choose j q : ℝ) = (2 : ℝ) ^ j := by exact_mod_cast Nat.sum_range_choose j
    rw [hci, hcj, ← pow_add]; exact pow_le_pow_right₀ (by norm_num) hij
  -- Piece 1: `T_bS`!
  have hP1 : Integrable (fun z => Dxy i j (u s) z * T_bS z) volume ∧
      (α i j) ^ 2 * |∫ z, Dxy i j (u s) z * T_bS z| ≤
        N s * (((m : ℝ) + 1) * (M_bS * ((lv.Q ^ (610 : ℝ))⁻¹ * lv.L ^ 2)) * N s) := by
    by_cases hj0 : j = 0
    · have h0 : T_bS = fun _ => 0 := funext fun z => by simp [T_bS, hj0]
      rw [h0]; simp only [mul_zero, integral_zero, abs_zero]
      exact ⟨integrable_zero _ _ _, by positivity⟩
    · have hTc : Continuous T_bS := by
        dsimp [T_bS]; simp only [hj0, ite_false]
        exact continuous_const.mul (continuous_Dxy (i + 1) (j - 1) ((hu_sm s hs).of_le (by exact_mod_cast (by omega : i + 1 + (j - 1) ≤ m + 2))))
      have hT2 : Integrable (fun z => (T_bS z) ^ 2) volume := by
        have heq : (fun z => (T_bS z) ^ 2) = fun z => ((j : ℝ) * Frame.bStar M F s) ^ 2 * (Dxy (i + 1) (j - 1) (u s) z) ^ 2 :=
          funext fun z => by dsimp [T_bS]; simp only [hj0, ite_false]; ring
        rw [heq]; exact (hD_u_L2 s hs (i + 1) (j - 1) (by omega)).1.const_mul _
      obtain ⟨hint, hbd⟩ := hpair T_bS hTc hT2
      refine ⟨hint, hbd.trans (mul_le_mul_of_nonneg_left ?_ hN_nn)⟩
      have hsqrt : √(∫ z, (T_bS z) ^ 2) = |(j : ℝ) * Frame.bStar M F s| * √(∫ z, (Dxy (i + 1) (j - 1) (u s) z) ^ 2) := by
        have heq : (fun z => (T_bS z) ^ 2) = fun z => ((j : ℝ) * Frame.bStar M F s) ^ 2 * (Dxy (i + 1) (j - 1) (u s) z) ^ 2 :=
          funext fun z => by dsimp [T_bS]; simp only [hj0, ite_false]; ring
        rw [heq, integral_const_mul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]
      rw [hsqrt]
      have hrat : α i j = (SQG.FinishAux.weightC0 lv F t0 s / SQG.FinishAux.weightA F t0 s) * α (i + 1) (j - 1) := by
        dsimp only [α]
        have hjj : j = (j - 1) + 1 := by omega
        conv_lhs => rw [hjj, pow_succ]
        rw [pow_succ]; field_simp [hA_bds.1.ne', hC0_bds.1.ne', hgs_pos.ne']
      have hCA := hC0_props.2.2.1 s hs0
      have hjb : |(j : ℝ) * Frame.bStar M F s| ≤ ((m : ℝ) + 1) * M_bS := by
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
        have hjle : (j : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast (show j ≤ m + 1 by omega)
        exact mul_le_mul hjle (hbS_bd s hs) (abs_nonneg _) (by positivity)
      rw [hrat]
      calc (SQG.FinishAux.weightC0 lv F t0 s / SQG.FinishAux.weightA F t0 s) * α (i + 1) (j - 1) *
            (|(j : ℝ) * Frame.bStar M F s| * √(∫ z, (Dxy (i + 1) (j - 1) (u s) z) ^ 2))
          = |(j : ℝ) * Frame.bStar M F s| * (SQG.FinishAux.weightC0 lv F t0 s / SQG.FinishAux.weightA F t0 s) *
            (α (i + 1) (j - 1) * √(∫ z, (Dxy (i + 1) (j - 1) (u s) z) ^ 2)) := by ring
        _ ≤ (((m : ℝ) + 1) * M_bS) * ((lv.Q ^ (610 : ℝ))⁻¹ * lv.L ^ 2) * N s :=
            mul_le_mul (mul_le_mul hjb hCA (div_nonneg hC0_bds.1.le hA_bds.1.le) (by positivity))
              (hα_L2_le_N (i + 1) (j - 1) (by omega)) (mul_nonneg (hα_pos _ _).le (Real.sqrt_nonneg _)) (by positivity)
        _ = ((m : ℝ) + 1) * (M_bS * ((lv.Q ^ (610 : ℝ))⁻¹ * lv.L ^ 2)) * N s := by ring
  -- Helper for bounding `∫ v * ∑_{p,q} c_{pq} * term_{pq}` term by term (no Cauchy-Schwarz loss on `K_bin`!):
  have hsum_pair : ∀ (F : ℕ → ℕ → ℝ × ℝ → ℝ) (B_pq : ℕ → ℕ → ℝ),
      (∀ p ≤ i, ∀ q ≤ j, Integrable (fun z => Dxy i j (u s) z * F p q z) volume ∧
        (α i j) ^ 2 * |∫ z, Dxy i j (u s) z * F p q z| ≤ N s * B_pq p q) →
      Integrable (fun z => Dxy i j (u s) z * ∑ p ∈ Finset.range (i + 1), ∑ q ∈ Finset.range (j + 1), F p q z) volume ∧
      (α i j) ^ 2 * |∫ z, Dxy i j (u s) z * ∑ p ∈ Finset.range (i + 1), ∑ q ∈ Finset.range (j + 1), F p q z| ≤
        N s * ∑ p ∈ Finset.range (i + 1), ∑ q ∈ Finset.range (j + 1), B_pq p q := by
    intro F B_pq hF
    have hint_s : Integrable (fun z => ∑ p ∈ Finset.range (i + 1), ∑ q ∈ Finset.range (j + 1), Dxy i j (u s) z * F p q z) volume :=
      integrable_sum _ fun p hp => integrable_sum _ fun q hq =>
        (hF p (Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)) q (Nat.lt_succ_iff.mp (Finset.mem_range.mp hq))).1
    have heq_f : (fun z => Dxy i j (u s) z * ∑ p ∈ Finset.range (i + 1), ∑ q ∈ Finset.range (j + 1), F p q z) =
        fun z => ∑ p ∈ Finset.range (i + 1), ∑ q ∈ Finset.range (j + 1), Dxy i j (u s) z * F p q z :=
      funext fun z => by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => Finset.mul_sum _ _ _
    rw [heq_f]; refine ⟨hint_s, ?_⟩
    rw [integral_sum _ fun p hp => integrable_sum _ fun q hq =>
        (hF p (Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)) q (Nat.lt_succ_iff.mp (Finset.mem_range.mp hq))).1]
    have h1 : |∑ p ∈ Finset.range (i + 1), ∫ z, ∑ q ∈ Finset.range (j + 1), Dxy i j (u s) z * F p q z| ≤
        ∑ p ∈ Finset.range (i + 1), ∑ q ∈ Finset.range (j + 1), |∫ z, Dxy i j (u s) z * F p q z| := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p hp => ?_)
      rw [integral_sum _ fun q hq =>
        (hF p (Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)) q (Nat.lt_succ_iff.mp (Finset.mem_range.mp hq))).1]
      exact Finset.abs_sum_le_sum_abs _ _
    calc (α i j) ^ 2 * |∑ p ∈ Finset.range (i + 1), ∫ z, ∑ q ∈ Finset.range (j + 1), Dxy i j (u s) z * F p q z|
        ≤ (α i j) ^ 2 * ∑ p ∈ Finset.range (i + 1), ∑ q ∈ Finset.range (j + 1), |∫ z, Dxy i j (u s) z * F p q z| :=
          mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
      _ = ∑ p ∈ Finset.range (i + 1), ∑ q ∈ Finset.range (j + 1), (α i j) ^ 2 * |∫ z, Dxy i j (u s) z * F p q z| := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => Finset.mul_sum _ _ _
      _ ≤ ∑ p ∈ Finset.range (i + 1), ∑ q ∈ Finset.range (j + 1), N s * B_pq p q :=
          Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun q hq =>
            (hF p (Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)) q (Nat.lt_succ_iff.mp (Finset.mem_range.mp hq))).2
      _ = N s * ∑ p ∈ Finset.range (i + 1), ∑ q ∈ Finset.range (j + 1), B_pq p q := by
          symm; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => Finset.mul_sum _ _ _
  -- Weight-ratio upper bound `1 + A/C₀ + C₀/A ≤ 3 * Q⁶¹⁰`!
  have hwr_le : 1 + SQG.FinishAux.weightA F t0 s / SQG.FinishAux.weightC0 lv F t0 s +
      SQG.FinishAux.weightC0 lv F t0 s / SQG.FinishAux.weightA F t0 s ≤ 3 * lv.Q ^ (610 : ℝ) := by
    have hAC := hC0_props.2.2.2 s hs0
    have hCA := hC0_props.2.2.1 s hs0
    have hCA_le1 : (lv.Q ^ (610 : ℝ))⁻¹ * lv.L ^ 2 ≤ 1 := by
      rw [← div_eq_inv_mul, div_le_one hQ610_pos]; exact hL2_Q610
    linarith
  -- Piece 2: `T_Vbg = commTerm V_bg u i j s`!
  have hP2 : Integrable (fun z => Dxy i j (u s) z * T_Vbg z) volume ∧
      (α i j) ^ 2 * |∫ z, Dxy i j (u s) z * T_Vbg z| ≤
        N s * (6 * K_bin * (lv.Q ^ (610 : ℝ) * M_Vbg) * N s) := by
    let F2 : ℕ → ℕ → ℝ × ℝ → ℝ := fun p q z =>
      if p = 0 ∧ q = 0 then 0
      else (Nat.choose i p : ℝ) * (Nat.choose j q : ℝ) *
        (Dxy p q (fun w => (V_bg s w).1) z * Dxy (i - p + 1) (j - q) (u s) z +
         Dxy p q (fun w => (V_bg s w).2) z * Dxy (i - p) (j - q + 1) (u s) z)
    have hres := hsum_pair F2 (fun p q => (Nat.choose i p : ℝ) * (Nat.choose j q : ℝ) * (6 * lv.Q ^ (610 : ℝ) * M_Vbg * N s))
      (fun p hp q hq => by
        by_cases h00 : p = 0 ∧ q = 0
        · have h0 : F2 p q = fun _ => 0 := funext fun z => by simp [F2, h00]
          rw [h0]; simp only [mul_zero, integral_zero, abs_zero]
          exact ⟨integrable_zero _ _ _, by positivity⟩
        · have hpq1 : 1 ≤ p + q := by omega
          have hwr := SQG.FinishAux.weight_ratio_commutator_le hA_bds.1 hA_bds.2 hC0_bds.1 hC0_bds.2.2 hp hq hpq1
          have hVpq := hD_vec_bd V_bg M_Vbg hVbg_sm hVbg_bd p q (by omega)
          have hT1c : Continuous (fun z => Dxy p q (fun w => (V_bg s w).1) z * Dxy (i - p + 1) (j - q) (u s) z) :=
            (continuous_Dxy p q (contDiff_fst.comp ((hVbg_sm s hs).of_le (by exact_mod_cast (by omega : p + q ≤ m + 1))))).mul
              (continuous_Dxy (i - p + 1) (j - q) ((hu_sm s hs).of_le (by exact_mod_cast (by omega : i - p + 1 + (j - q) ≤ m + 2))))
          have hT2c : Continuous (fun z => Dxy p q (fun w => (V_bg s w).2) z * Dxy (i - p) (j - q + 1) (u s) z) :=
            (continuous_Dxy p q (contDiff_snd.comp ((hVbg_sm s hs).of_le (by exact_mod_cast (by omega : p + q ≤ m + 1))))).mul
              (continuous_Dxy (i - p) (j - q + 1) ((hu_sm s hs).of_le (by exact_mod_cast (by omega : i - p + (j - q + 1) ≤ m + 2))))
          have hT1_L2 : Integrable (fun z => (Dxy p q (fun w => (V_bg s w).1) z * Dxy (i - p + 1) (j - q) (u s) z) ^ 2) volume ∧
              √(∫ z, (Dxy p q (fun w => (V_bg s w).1) z * Dxy (i - p + 1) (j - q) (u s) z) ^ 2) ≤
                M_Vbg * √(∫ z, (Dxy (i - p + 1) (j - q) (u s) z) ^ 2) := by
            have hpt : ∀ z, (Dxy p q (fun w => (V_bg s w).1) z * Dxy (i - p + 1) (j - q) (u s) z) ^ 2 ≤
                M_Vbg ^ 2 * (Dxy (i - p + 1) (j - q) (u s) z) ^ 2 := fun z => by
              rw [mul_pow]
              have h1 := pow_le_pow_left₀ (abs_nonneg _) (hVpq z).1 2; rw [sq_abs] at h1
              exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
            have hint : Integrable (fun z => (Dxy p q (fun w => (V_bg s w).1) z * Dxy (i - p + 1) (j - q) (u s) z) ^ 2) volume :=
              ((hD_u_L2 s hs (i - p + 1) (j - q) (by omega)).1.const_mul (M_Vbg ^ 2)).mono' (hT1c.pow 2).aestronglyMeasurable
                (Eventually.of_forall fun z => by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hpt z)
            refine ⟨hint, ?_⟩
            have hle := (integral_mono hint ((hD_u_L2 s hs (i - p + 1) (j - q) (by omega)).1.const_mul _) hpt).trans
              (le_of_eq (integral_const_mul _ _))
            have hsq := Real.sqrt_le_sqrt hle
            rwa [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hMVbg] at hsq
          have hT2_L2 : Integrable (fun z => (Dxy p q (fun w => (V_bg s w).2) z * Dxy (i - p) (j - q + 1) (u s) z) ^ 2) volume ∧
              √(∫ z, (Dxy p q (fun w => (V_bg s w).2) z * Dxy (i - p) (j - q + 1) (u s) z) ^ 2) ≤
                M_Vbg * √(∫ z, (Dxy (i - p) (j - q + 1) (u s) z) ^ 2) := by
            have hpt : ∀ z, (Dxy p q (fun w => (V_bg s w).2) z * Dxy (i - p) (j - q + 1) (u s) z) ^ 2 ≤
                M_Vbg ^ 2 * (Dxy (i - p) (j - q + 1) (u s) z) ^ 2 := fun z => by
              rw [mul_pow]
              have h1 := pow_le_pow_left₀ (abs_nonneg _) (hVpq z).2 2; rw [sq_abs] at h1
              exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
            have hint : Integrable (fun z => (Dxy p q (fun w => (V_bg s w).2) z * Dxy (i - p) (j - q + 1) (u s) z) ^ 2) volume :=
              ((hD_u_L2 s hs (i - p) (j - q + 1) (by omega)).1.const_mul (M_Vbg ^ 2)).mono' (hT2c.pow 2).aestronglyMeasurable
                (Eventually.of_forall fun z => by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hpt z)
            refine ⟨hint, ?_⟩
            have hle := (integral_mono hint ((hD_u_L2 s hs (i - p) (j - q + 1) (by omega)).1.const_mul _) hpt).trans
              (le_of_eq (integral_const_mul _ _))
            have hsq := Real.sqrt_le_sqrt hle
            rwa [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hMVbg] at hsq
          obtain ⟨hi1, hb1⟩ := hpair _ hT1c hT1_L2.1
          obtain ⟨hi2, hb2⟩ := hpair _ hT2c hT2_L2.1
          set c_pq : ℝ := (Nat.choose i p : ℝ) * (Nat.choose j q : ℝ)
          have hcpq_nn : 0 ≤ c_pq := by positivity
          have heq_F2 : (fun z => Dxy i j (u s) z * F2 p q z) = fun z =>
              c_pq * (Dxy i j (u s) z * (Dxy p q (fun w => (V_bg s w).1) z * Dxy (i - p + 1) (j - q) (u s) z) +
                Dxy i j (u s) z * (Dxy p q (fun w => (V_bg s w).2) z * Dxy (i - p) (j - q + 1) (u s) z)) :=
            funext fun z => by simp only [F2, h00, ite_false, c_pq]; ring
          rw [heq_F2]
          refine ⟨(hi1.add hi2).const_mul c_pq, ?_⟩
          rw [integral_const_mul, integral_add hi1 hi2, abs_mul, abs_of_nonneg hcpq_nn]
          have hrat1 : α i j ≤ (3 * lv.Q ^ (610 : ℝ)) * α (i - p + 1) (j - q) := by
            have h1 : α i j / α (i - p + 1) (j - q) =
                SQG.FinishAux.weightA F t0 s ^ i * SQG.FinishAux.weightC0 lv F t0 s ^ j /
                  (SQG.FinishAux.weightA F t0 s ^ (i - p + 1) * SQG.FinishAux.weightC0 lv F t0 s ^ (j - q)) := by
              dsimp only [α]; field_simp [hgs_pos.ne', hA_bds.1.ne', hC0_bds.1.ne']
            exact (div_le_iff₀ (hα_pos _ _)).mp (h1 ▸ hwr.1.trans hwr_le)
          have hrat2 : α i j ≤ (3 * lv.Q ^ (610 : ℝ)) * α (i - p) (j - q + 1) := by
            have h1 : α i j / α (i - p) (j - q + 1) =
                SQG.FinishAux.weightA F t0 s ^ i * SQG.FinishAux.weightC0 lv F t0 s ^ j /
                  (SQG.FinishAux.weightA F t0 s ^ (i - p) * SQG.FinishAux.weightC0 lv F t0 s ^ (j - q + 1)) := by
              dsimp only [α]; field_simp [hgs_pos.ne', hA_bds.1.ne', hC0_bds.1.ne']
            exact (div_le_iff₀ (hα_pos _ _)).mp (h1 ▸ hwr.2.trans hwr_le)
          have hbd1' : (α i j) ^ 2 * |∫ z, Dxy i j (u s) z * (Dxy p q (fun w => (V_bg s w).1) z * Dxy (i - p + 1) (j - q) (u s) z)| ≤
              N s * (3 * lv.Q ^ (610 : ℝ) * M_Vbg * N s) := by
            refine hb1.trans (mul_le_mul_of_nonneg_left ?_ hN_nn)
            calc α i j * √(∫ z, (Dxy p q (fun w => (V_bg s w).1) z * Dxy (i - p + 1) (j - q) (u s) z) ^ 2)
                ≤ α i j * (M_Vbg * √(∫ z, (Dxy (i - p + 1) (j - q) (u s) z) ^ 2)) :=
                  mul_le_mul_of_nonneg_left hT1_L2.2 (hα_pos i j).le
              _ = M_Vbg * (α i j * √(∫ z, (Dxy (i - p + 1) (j - q) (u s) z) ^ 2)) := by ring
              _ ≤ M_Vbg * ((3 * lv.Q ^ (610 : ℝ)) * (α (i - p + 1) (j - q) * √(∫ z, (Dxy (i - p + 1) (j - q) (u s) z) ^ 2))) := by
                  refine mul_le_mul_of_nonneg_left ?_ hMVbg
                  rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hrat1 (Real.sqrt_nonneg _)
              _ ≤ M_Vbg * ((3 * lv.Q ^ (610 : ℝ)) * N s) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hα_L2_le_N (i - p + 1) (j - q) (by omega)) (by positivity)) hMVbg
              _ = 3 * lv.Q ^ (610 : ℝ) * M_Vbg * N s := by ring
          have hbd2' : (α i j) ^ 2 * |∫ z, Dxy i j (u s) z * (Dxy p q (fun w => (V_bg s w).2) z * Dxy (i - p) (j - q + 1) (u s) z)| ≤
              N s * (3 * lv.Q ^ (610 : ℝ) * M_Vbg * N s) := by
            refine hb2.trans (mul_le_mul_of_nonneg_left ?_ hN_nn)
            calc α i j * √(∫ z, (Dxy p q (fun w => (V_bg s w).2) z * Dxy (i - p) (j - q + 1) (u s) z) ^ 2)
                ≤ α i j * (M_Vbg * √(∫ z, (Dxy (i - p) (j - q + 1) (u s) z) ^ 2)) :=
                  mul_le_mul_of_nonneg_left hT2_L2.2 (hα_pos i j).le
              _ = M_Vbg * (α i j * √(∫ z, (Dxy (i - p) (j - q + 1) (u s) z) ^ 2)) := by ring
              _ ≤ M_Vbg * ((3 * lv.Q ^ (610 : ℝ)) * (α (i - p) (j - q + 1) * √(∫ z, (Dxy (i - p) (j - q + 1) (u s) z) ^ 2))) := by
                  refine mul_le_mul_of_nonneg_left ?_ hMVbg
                  rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hrat2 (Real.sqrt_nonneg _)
              _ ≤ M_Vbg * ((3 * lv.Q ^ (610 : ℝ)) * N s) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hα_L2_le_N (i - p) (j - q + 1) (by omega)) (by positivity)) hMVbg
              _ = 3 * lv.Q ^ (610 : ℝ) * M_Vbg * N s := by ring
          set I1 : ℝ := ∫ z, Dxy i j (u s) z * (Dxy p q (fun w => (V_bg s w).1) z * Dxy (i - p + 1) (j - q) (u s) z)
          set I2 : ℝ := ∫ z, Dxy i j (u s) z * (Dxy p q (fun w => (V_bg s w).2) z * Dxy (i - p) (j - q + 1) (u s) z)
          calc (α i j) ^ 2 * (c_pq * |I1 + I2|)
              ≤ c_pq * ((α i j) ^ 2 * |I1| + (α i j) ^ 2 * |I2|) := by
                have htr := mul_le_mul_of_nonneg_left (abs_add_le I1 I2) (mul_nonneg (sq_nonneg (α i j)) hcpq_nn)
                linarith
            _ ≤ c_pq * (N s * (3 * lv.Q ^ (610 : ℝ) * M_Vbg * N s) + N s * (3 * lv.Q ^ (610 : ℝ) * M_Vbg * N s)) :=
                mul_le_mul_of_nonneg_left (add_le_add hbd1' hbd2') hcpq_nn
            _ = N s * (c_pq * (6 * lv.Q ^ (610 : ℝ) * M_Vbg * N s)) := by ring)
    refine ⟨hres.1, hres.2.trans (mul_le_mul_of_nonneg_left ?_ hN_nn)⟩
    calc ∑ p ∈ Finset.range (i + 1), ∑ q ∈ Finset.range (j + 1),
            (Nat.choose i p : ℝ) * (Nat.choose j q : ℝ) * (6 * lv.Q ^ (610 : ℝ) * M_Vbg * N s)
        = (∑ p ∈ Finset.range (i + 1), ∑ q ∈ Finset.range (j + 1), (Nat.choose i p : ℝ) * (Nat.choose j q : ℝ)) *
            (6 * lv.Q ^ (610 : ℝ) * M_Vbg * N s) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun p _ => (Finset.sum_mul _ _ _).symm
      _ ≤ K_bin * (6 * lv.Q ^ (610 : ℝ) * M_Vbg * N s) := mul_le_mul_of_nonneg_right hbin_le (by positivity)
      _ = 6 * K_bin * (lv.Q ^ (610 : ℝ) * M_Vbg) * N s := by ring
  -- Piece 3: `T_Vnl = commTerm V_nl u i j s` (via `bs_R_bound_P3`)!
  have hP3 : Integrable (fun z => Dxy i j (u s) z * T_Vnl z) volume ∧
      (α i j) ^ 2 * |∫ z, Dxy i j (u s) z * T_Vnl z| ≤
        N s * ((β_per * M_nu * (lv.L * exp (|K.C| * lv.l)) * W_inv ^ 2) * (N s) ^ 2) :=
    bs_R_bound_P3 ϱ hm4 hCcz_pos hCK_pos hCsob_pos hKd_Linf hSob_Linf
      hold hQ1 hL1 hl0 ht0_pos ht0_le ht1_nn ht2_le hd2 hε hMnu hBu hMu hBmoll_nn
      hν_bd hu_sm hu_c0 hu_bd hu_Hm1 huε_sm huε_bd hKd_sm hVnl_sm hD_u_L2 hD_Vnl_L2 hij hs
  -- Piece 4: `T_We = Dxy i j (fderiv W_e (V_nl))`!
  have hP4 : Integrable (fun z => Dxy i j (u s) z * T_We z) volume ∧
      (α i j) ^ 2 * |∫ z, Dxy i j (u s) z * T_We z| ≤
        N s * (2 * K_bin * √C_cz * (lv.Q ^ (610 : ℝ) * (M_nu * M_We)) * N s) := by
    let F4 : ℕ → ℕ → ℝ × ℝ → ℝ := fun p q z =>
      (Nat.choose i p : ℝ) * (Nat.choose j q : ℝ) *
        (Dxy p q (fun w => (V_nl s w).1) z * Dxy (i - p + 1) (j - q) (W_e s) z +
         Dxy p q (fun w => (V_nl s w).2) z * Dxy (i - p) (j - q + 1) (W_e s) z)
    have hTWe_eq : T_We = fun z => ∑ p ∈ Finset.range (i + 1), ∑ q ∈ Finset.range (j + 1), F4 p q z := funext fun z => by
      dsimp only [T_We, F4]
      rw [Dxy_transport_comm i j ((hVnl_sm s hs).of_le (by exact_mod_cast (by omega : i + j ≤ m + 1)))
        ((hWe_sm s hs).of_le (by exact_mod_cast (by omega : i + j + 1 ≤ m + 2))) z]
      have h00_eq : fderiv ℝ (Dxy i j (W_e s)) z (V_nl s z) =
          (Nat.choose i 0 : ℝ) * (Nat.choose j 0 : ℝ) *
            (Dxy 0 0 (fun w => (V_nl s w).1) z * Dxy (i - 0 + 1) (j - 0) (W_e s) z +
             Dxy 0 0 (fun w => (V_nl s w).2) z * Dxy (i - 0) (j - 0 + 1) (W_e s) z) := by
        have hsp : V_nl s z = (V_nl s z).1 • ((1 : ℝ), (0 : ℝ)) + (V_nl s z).2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
        conv_lhs => rw [hsp]
        simp only [map_add, map_smul, smul_eq_mul, Nat.choose_zero_right, Nat.cast_one, one_mul, Dxy_zero_zero, Nat.sub_zero]
        rw [← congr_fun (partialX_Dxy i j ((hWe_sm s hs).of_le (by exact_mod_cast (by omega : i + j + 1 ≤ m + 2)))) z, Dxy_succ_right]; rfl
      rw [h00_eq, ← finset_double_sum_split_zero i j (fun p q =>
        (Nat.choose i p : ℝ) * (Nat.choose j q : ℝ) *
          (Dxy p q (fun w => (V_nl s w).1) z * Dxy (i - p + 1) (j - q) (W_e s) z +
           Dxy p q (fun w => (V_nl s w).2) z * Dxy (i - p) (j - q + 1) (W_e s) z))]
    rw [hTWe_eq]
    have hres := hsum_pair F4 (fun p q => (Nat.choose i p : ℝ) * (Nat.choose j q : ℝ) * (2 * √C_cz * M_nu * M_We * N s))
      (fun p hp q hq => by
        have hVpq := hD_Vnl_L2 s hs p q (by omega)
        have hT1c : Continuous (fun z => Dxy p q (fun w => (V_nl s w).1) z * Dxy (i - p + 1) (j - q) (W_e s) z) :=
          (continuous_Dxy p q (contDiff_fst.comp ((hVnl_sm s hs).of_le (by exact_mod_cast (by omega : p + q ≤ m + 1))))).mul
            (continuous_Dxy (i - p + 1) (j - q) ((hWe_sm s hs).of_le (by exact_mod_cast (by omega : i - p + 1 + (j - q) ≤ m + 2))))
        have hT2c : Continuous (fun z => Dxy p q (fun w => (V_nl s w).2) z * Dxy (i - p) (j - q + 1) (W_e s) z) :=
          (continuous_Dxy p q (contDiff_snd.comp ((hVnl_sm s hs).of_le (by exact_mod_cast (by omega : p + q ≤ m + 1))))).mul
            (continuous_Dxy (i - p) (j - q + 1) ((hWe_sm s hs).of_le (by exact_mod_cast (by omega : i - p + (j - q + 1) ≤ m + 2))))
        have hWe1 : ∀ z, |Dxy (i - p + 1) (j - q) (W_e s) z| ≤ M_We := fun z =>
          (abs_Dxy_le_norm_iteratedFDeriv _ _ ((hWe_sm s hs).of_le (by exact_mod_cast (by omega : i - p + 1 + (j - q) ≤ m + 2))) z).trans
            (hWe_bd s hs _ (by omega) z)
        have hWe2 : ∀ z, |Dxy (i - p) (j - q + 1) (W_e s) z| ≤ M_We := fun z =>
          (abs_Dxy_le_norm_iteratedFDeriv _ _ ((hWe_sm s hs).of_le (by exact_mod_cast (by omega : i - p + (j - q + 1) ≤ m + 2))) z).trans
            (hWe_bd s hs _ (by omega) z)
        have hα_mono : α i j ≤ α p q := by
          dsimp only [α]
          have hA_le : SQG.FinishAux.weightA F t0 s ^ i ≤ SQG.FinishAux.weightA F t0 s ^ p := by
            rw [show i = p + (i - p) by omega, pow_add]
            exact mul_le_of_le_one_right (pow_nonneg hA_bds.1.le p) (pow_le_one₀ hA_bds.1.le hA_bds.2)
          have hC_le : SQG.FinishAux.weightC0 lv F t0 s ^ j ≤ SQG.FinishAux.weightC0 lv F t0 s ^ q := by
            rw [show j = q + (j - q) by omega, pow_add]
            exact mul_le_of_le_one_right (pow_nonneg hC0_bds.1.le q) (pow_le_one₀ hC0_bds.1.le hC0_bds.2.2)
          exact mul_le_mul (mul_le_mul_of_nonneg_left hA_le (inv_nonneg.mpr hgs_pos.le)) hC_le
            (pow_nonneg hC0_bds.1.le j) (mul_nonneg (inv_nonneg.mpr hgs_pos.le) (pow_nonneg hA_bds.1.le p))
        have hT1_L2 : Integrable (fun z => (Dxy p q (fun w => (V_nl s w).1) z * Dxy (i - p + 1) (j - q) (W_e s) z) ^ 2) volume ∧
            √(∫ z, (Dxy p q (fun w => (V_nl s w).1) z * Dxy (i - p + 1) (j - q) (W_e s) z) ^ 2) ≤
              M_We * (M_nu * √C_cz) * √(∫ z, (Dxy p q (u s) z) ^ 2) := by
          have hpt : ∀ z, (Dxy p q (fun w => (V_nl s w).1) z * Dxy (i - p + 1) (j - q) (W_e s) z) ^ 2 ≤
              M_We ^ 2 * (Dxy p q (fun w => (V_nl s w).1) z) ^ 2 := fun z => by
            rw [mul_pow, mul_comm]; exact mul_le_mul_of_nonneg_right (by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hWe1 z) 2) (sq_nonneg _)
          have hint : Integrable (fun z => (Dxy p q (fun w => (V_nl s w).1) z * Dxy (i - p + 1) (j - q) (W_e s) z) ^ 2) volume :=
            (hVpq.1.1.const_mul (M_We ^ 2)).mono' (hT1c.pow 2).aestronglyMeasurable
              (Eventually.of_forall fun z => by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hpt z)
          refine ⟨hint, ?_⟩
          have hsq1 := Real.sqrt_le_sqrt ((integral_mono hint (hVpq.1.1.const_mul _) hpt).trans (le_of_eq (integral_const_mul _ _)))
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hMWe] at hsq1
          have hsq2 := Real.sqrt_le_sqrt hVpq.1.2
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)] at hsq2
          exact hsq1.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hsq2 hMWe)
        have hT2_L2 : Integrable (fun z => (Dxy p q (fun w => (V_nl s w).2) z * Dxy (i - p) (j - q + 1) (W_e s) z) ^ 2) volume ∧
            √(∫ z, (Dxy p q (fun w => (V_nl s w).2) z * Dxy (i - p) (j - q + 1) (W_e s) z) ^ 2) ≤
              M_We * (M_nu * √C_cz) * √(∫ z, (Dxy p q (u s) z) ^ 2) := by
          have hpt : ∀ z, (Dxy p q (fun w => (V_nl s w).2) z * Dxy (i - p) (j - q + 1) (W_e s) z) ^ 2 ≤
              M_We ^ 2 * (Dxy p q (fun w => (V_nl s w).2) z) ^ 2 := fun z => by
            rw [mul_pow, mul_comm]; exact mul_le_mul_of_nonneg_right (by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hWe2 z) 2) (sq_nonneg _)
          have hint : Integrable (fun z => (Dxy p q (fun w => (V_nl s w).2) z * Dxy (i - p) (j - q + 1) (W_e s) z) ^ 2) volume :=
            (hVpq.2.1.const_mul (M_We ^ 2)).mono' (hT2c.pow 2).aestronglyMeasurable
              (Eventually.of_forall fun z => by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hpt z)
          refine ⟨hint, ?_⟩
          have hsq1 := Real.sqrt_le_sqrt ((integral_mono hint (hVpq.2.1.const_mul _) hpt).trans (le_of_eq (integral_const_mul _ _)))
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hMWe] at hsq1
          have hsq2 := Real.sqrt_le_sqrt hVpq.2.2
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)] at hsq2
          exact hsq1.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hsq2 hMWe)
        obtain ⟨hi1, hb1⟩ := hpair _ hT1c hT1_L2.1
        obtain ⟨hi2, hb2⟩ := hpair _ hT2c hT2_L2.1
        set c_pq : ℝ := (Nat.choose i p : ℝ) * (Nat.choose j q : ℝ)
        have hcpq_nn : 0 ≤ c_pq := by positivity
        have heq_F4 : (fun z => Dxy i j (u s) z * F4 p q z) = fun z =>
            c_pq * (Dxy i j (u s) z * (Dxy p q (fun w => (V_nl s w).1) z * Dxy (i - p + 1) (j - q) (W_e s) z) +
              Dxy i j (u s) z * (Dxy p q (fun w => (V_nl s w).2) z * Dxy (i - p) (j - q + 1) (W_e s) z)) :=
          funext fun z => by simp only [F4, c_pq]; ring
        rw [heq_F4]
        refine ⟨(hi1.add hi2).const_mul c_pq, ?_⟩
        rw [integral_const_mul, integral_add hi1 hi2, abs_mul, abs_of_nonneg hcpq_nn]
        have hbd_each : ∀ (A : ℝ), A ≤ M_We * (M_nu * √C_cz) * √(∫ z, (Dxy p q (u s) z) ^ 2) →
            α i j * A ≤ √C_cz * M_nu * M_We * N s := fun A hA => by
          calc α i j * A ≤ α i j * (M_We * (M_nu * √C_cz) * √(∫ z, (Dxy p q (u s) z) ^ 2)) :=
                mul_le_mul_of_nonneg_left hA (hα_pos i j).le
            _ = √C_cz * M_nu * M_We * (α i j * √(∫ z, (Dxy p q (u s) z) ^ 2)) := by ring
            _ ≤ √C_cz * M_nu * M_We * (α p q * √(∫ z, (Dxy p q (u s) z) ^ 2)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hα_mono (Real.sqrt_nonneg _)) (by positivity)
            _ ≤ √C_cz * M_nu * M_We * N s :=
                mul_le_mul_of_nonneg_left (hα_L2_le_N p q (by omega)) (by positivity)
        have hbd1' := hb1.trans (mul_le_mul_of_nonneg_left (hbd_each _ hT1_L2.2) hN_nn)
        have hbd2' := hb2.trans (mul_le_mul_of_nonneg_left (hbd_each _ hT2_L2.2) hN_nn)
        set I1 : ℝ := ∫ z, Dxy i j (u s) z * (Dxy p q (fun w => (V_nl s w).1) z * Dxy (i - p + 1) (j - q) (W_e s) z)
        set I2 : ℝ := ∫ z, Dxy i j (u s) z * (Dxy p q (fun w => (V_nl s w).2) z * Dxy (i - p) (j - q + 1) (W_e s) z)
        calc (α i j) ^ 2 * (c_pq * |I1 + I2|)
            ≤ c_pq * ((α i j) ^ 2 * |I1| + (α i j) ^ 2 * |I2|) := by
              have htr := mul_le_mul_of_nonneg_left (abs_add_le I1 I2) (mul_nonneg (sq_nonneg (α i j)) hcpq_nn)
              linarith
          _ ≤ c_pq * (N s * (√C_cz * M_nu * M_We * N s) + N s * (√C_cz * M_nu * M_We * N s)) :=
              mul_le_mul_of_nonneg_left (add_le_add hbd1' hbd2') hcpq_nn
          _ = N s * (c_pq * (2 * √C_cz * M_nu * M_We * N s)) := by ring)
    refine ⟨hres.1, hres.2.trans (mul_le_mul_of_nonneg_left ?_ hN_nn)⟩
    calc ∑ p ∈ Finset.range (i + 1), ∑ q ∈ Finset.range (j + 1),
            (Nat.choose i p : ℝ) * (Nat.choose j q : ℝ) * (2 * √C_cz * M_nu * M_We * N s)
        = (∑ p ∈ Finset.range (i + 1), ∑ q ∈ Finset.range (j + 1), (Nat.choose i p : ℝ) * (Nat.choose j q : ℝ)) *
            (2 * √C_cz * M_nu * M_We * N s) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun p _ => (Finset.sum_mul _ _ _).symm
      _ ≤ K_bin * (2 * √C_cz * M_nu * M_We * N s) := mul_le_mul_of_nonneg_right hbin_le (by positivity)
      _ ≤ 2 * K_bin * √C_cz * (lv.Q ^ (610 : ℝ) * (M_nu * M_We)) * N s := by
          have h1 : M_nu * M_We ≤ lv.Q ^ (610 : ℝ) * (M_nu * M_We) := le_mul_of_one_le_left (by positivity) hQ610_ge1
          have hfac : 0 ≤ 2 * K_bin * √C_cz * N s := by dsimp [K_bin]; positivity
          calc K_bin * (2 * √C_cz * M_nu * M_We * N s) = (2 * K_bin * √C_cz * N s) * (M_nu * M_We) := by ring
            _ ≤ (2 * K_bin * √C_cz * N s) * (lv.Q ^ (610 : ℝ) * (M_nu * M_We)) := mul_le_mul_of_nonneg_left h1 hfac
            _ = 2 * K_bin * √C_cz * (lv.Q ^ (610 : ℝ) * (M_nu * M_We)) * N s := by ring
  -- Piece 5: `T_Fsrc = Dxy i j (F_src s)`!
  have hP5 : Integrable (fun z => Dxy i j (u s) z * T_Fsrc z) volume ∧
      (α i j) ^ 2 * |∫ z, Dxy i j (u s) z * T_Fsrc z| ≤ N s * (lv.L * M_Fsrc) := by
    have hsm : ContDiff ℝ (i + j : ℕ) (F_src s) := (hFsrc_sm s hs).of_le (by exact_mod_cast (by omega : i + j ≤ m + 1))
    have hTc : Continuous T_Fsrc := continuous_Dxy i j hsm
    have hle : ∀ z, (T_Fsrc z) ^ 2 ≤ ‖iteratedFDeriv ℝ (i + j) (F_src s) z‖ ^ 2 := fun z => by
      rw [← sq_abs (T_Fsrc z)]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_Dxy_le_norm_iteratedFDeriv i j hsm z) 2
    have hT2 : Integrable (fun z => (T_Fsrc z) ^ 2) volume :=
      ((hFsrc_Hm s hs).2 (i + j) hij).1.mono' (hTc.pow 2).aestronglyMeasurable
        (Eventually.of_forall fun z => by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hle z)
    obtain ⟨hint, hbd⟩ := hpair T_Fsrc hTc hT2
    refine ⟨hint, hbd.trans (mul_le_mul_of_nonneg_left ?_ hN_nn)⟩
    have hsqrt : √(∫ z, (T_Fsrc z) ^ 2) ≤ M_Fsrc :=
      Real.sqrt_le_iff.mpr ⟨hMFsrc, (integral_mono hT2 ((hFsrc_Hm s hs).2 (i + j) hij).1 hle).trans ((hFsrc_Hm s hs).2 (i + j) hij).2⟩
    have hα_le_L : α i j ≤ lv.L := by
      have h1 : (Frame.g F s)⁻¹ ≤ lv.L := (inv_le_comm₀ hLpos hgs_pos).mp hg_bds.1
      have h2 : α i j ≤ (Frame.g F s)⁻¹ := by
        dsimp only [α]; rw [mul_assoc]
        simpa only [mul_one] using mul_le_mul_of_nonneg_left (hW_bds hij).2 (inv_nonneg.mpr hgs_pos.le)
      exact h2.trans h1
    exact mul_le_mul hα_le_L hsqrt (Real.sqrt_nonneg _) hLpos.le
  -- Combine all 5 pieces for `hvg_split` and the final bound on `-(R_ij i j s)`!
  have hg_rem_int : Integrable (fun z => Dxy i j (u s) z * g_rem z) volume := by
    have heq : (fun z => Dxy i j (u s) z * g_rem z) = fun z =>
        -(Dxy i j (u s) z * T_bS z) - Dxy i j (u s) z * T_Vbg z - Dxy i j (u s) z * T_Vnl z -
        Dxy i j (u s) z * T_We z + Dxy i j (u s) z * T_Fsrc z := funext fun z => by dsimp only [g_rem]; ring
    rw [heq]; exact (((hP1.1.neg.sub hP2.1).sub hP3.1).sub hP4.1).add hP5.1
  have hvg_split : ∫ z, Dxy i j (u s) z * g_ij i j s z =
      -(2 * (i : ℝ) * Frame.chi M F s) * (∫ z, (Dxy i j (u s) z) ^ 2) + ∫ z, Dxy i j (u s) z * g_rem z := by
    have hpt : (fun z => Dxy i j (u s) z * g_ij i j s z) =
        fun z => (-(2 * (i : ℝ) * Frame.chi M F s)) * (Dxy i j (u s) z) ^ 2 + Dxy i j (u s) z * g_rem z :=
      funext fun z => by dsimp only [g_ij, bsGij, g_rem, T_bS, T_Vbg, T_Vnl, T_We, T_Fsrc, commTerm]; ring
    rw [hpt, integral_add (hv_L2.const_mul _) hg_rem_int, integral_const_mul]
  have hR_simp : (SQG.FinishAux.weightC0 lv F t0 s ^ j) ^ 2 * (-(R_ij i j s)) =
      -(α i j) ^ 2 * (∫ z, (partialX (fun q => (V_bg s q).1) z + partialY (fun q => (V_bg s q).2) z) * (Dxy i j (u s) z) ^ 2) -
      2 * (α i j) ^ 2 * (∫ z, Dxy i j (u s) z * g_rem z) := by
    dsimp only [R_ij, bsRij]
    rw [hvg_split]
    have hdiv_eq : ∫ z, (partialX (fun q => (V_bg s q + V_nl s q).1) z + partialY (fun q => (V_bg s q + V_nl s q).2) z) * (Dxy i j (u s) z) ^ 2 =
        ∫ z, (partialX (fun q => (V_bg s q).1) z + partialY (fun q => (V_bg s q).2) z) * (Dxy i j (u s) z) ^ 2 :=
      integral_congr_ae (Eventually.of_forall fun z => congrArg (· * (Dxy i j (u s) z) ^ 2) (hdiv_Vtot z))
    rw [hdiv_eq, hα_sq i j]; dsimp only [w_i, bsWi]; ring
  rw [hR_simp]
  -- Bound the divergence term `|-(α i j)^2 * ∫ (div V_bg) v²| ≤ 2 * (lv.Q^610 * M_Vbg) * (N s)^2`!
  have hdiv_bd : |-(α i j) ^ 2 * (∫ z, (partialX (fun q => (V_bg s q).1) z + partialY (fun q => (V_bg s q).2) z) * (Dxy i j (u s) z) ^ 2)| ≤
      2 * N s * (lv.Q ^ (610 : ℝ) * M_Vbg * N s) := by
    rw [abs_mul, abs_neg, abs_of_nonneg (sq_nonneg _)]
    have hpt_div : ∀ z, |(partialX (fun q => (V_bg s q).1) z + partialY (fun q => (V_bg s q).2) z) * (Dxy i j (u s) z) ^ 2| ≤
        (2 * M_Vbg) * (Dxy i j (u s) z) ^ 2 := fun z => by
      rw [abs_mul, abs_of_nonneg (sq_nonneg (Dxy i j (u s) z))]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have hV1 := hD_vec_bd V_bg M_Vbg hVbg_sm hVbg_bd 1 0 (by omega) z
      have hV2 := hD_vec_bd V_bg M_Vbg hVbg_sm hVbg_bd 0 1 (by omega) z
      simp only [Dxy_succ_zero, Dxy_succ_right, Dxy_zero_zero] at hV1 hV2
      exact (abs_add_le _ _).trans (by linarith [hV1.1, hV2.2])
    have hint_div : Integrable (fun z => ‖(partialX (fun q => (V_bg s q).1) z + partialY (fun q => (V_bg s q).2) z) * (Dxy i j (u s) z) ^ 2‖) volume := by
      have hf1 : ContDiff ℝ 1 (fun q => (V_bg s q).1) :=
        contDiff_fst.comp ((hVbg_sm s hs).of_le (by exact_mod_cast (show 1 ≤ m + 1 by omega)))
      have hf2 : ContDiff ℝ 1 (fun q => (V_bg s q).2) :=
        contDiff_snd.comp ((hVbg_sm s hs).of_le (by exact_mod_cast (show 1 ≤ m + 1 by omega)))
      have hc1 : Continuous (partialX (fun q => (V_bg s q).1)) := by
        simpa [Dxy_succ_zero, Dxy_zero_zero] using continuous_Dxy 1 0 hf1
      have hc2 : Continuous (partialY (fun q => (V_bg s q).2)) := by
        simpa [Dxy_succ_right, Dxy_zero_zero] using continuous_Dxy 0 1 hf2
      have hc : Continuous (fun z => (partialX (fun q => (V_bg s q).1) z + partialY (fun q => (V_bg s q).2) z) * (Dxy i j (u s) z) ^ 2) :=
        (hc1.add hc2).mul (hv_c.pow 2)
      exact (hv_L2.const_mul (2 * M_Vbg)).mono' hc.norm.aestronglyMeasurable
        (Eventually.of_forall fun z => by rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), Real.norm_eq_abs]; exact hpt_div z)
    set Idiv : ℝ := ∫ z, (partialX (fun q => (V_bg s q).1) z + partialY (fun q => (V_bg s q).2) z) * (Dxy i j (u s) z) ^ 2
    have hint_le : |Idiv| ≤ 2 * M_Vbg * ∫ z, (Dxy i j (u s) z) ^ 2 := by
      calc |Idiv| ≤ ∫ z, ‖(partialX (fun q => (V_bg s q).1) z + partialY (fun q => (V_bg s q).2) z) * (Dxy i j (u s) z) ^ 2‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ z, (2 * M_Vbg) * (Dxy i j (u s) z) ^ 2 :=
            integral_mono hint_div (hv_L2.const_mul _) fun z => by rw [Real.norm_eq_abs]; exact hpt_div z
        _ = 2 * M_Vbg * ∫ z, (Dxy i j (u s) z) ^ 2 := integral_const_mul _ _
    have hαv2 : (α i j) ^ 2 * ∫ z, (Dxy i j (u s) z) ^ 2 ≤ (N s) ^ 2 := by
      rw [hα_sq i j, scalarEnergy_sq]; exact term_le_scalarEnergySq lv F t0 hij s (u s)
    calc (α i j) ^ 2 * |Idiv| ≤ (α i j) ^ 2 * (2 * M_Vbg * ∫ z, (Dxy i j (u s) z) ^ 2) :=
          mul_le_mul_of_nonneg_left hint_le (sq_nonneg _)
      _ = 2 * M_Vbg * ((α i j) ^ 2 * ∫ z, (Dxy i j (u s) z) ^ 2) := by ring
      _ ≤ 2 * M_Vbg * (N s) ^ 2 := mul_le_mul_of_nonneg_left hαv2 (by positivity)
      _ ≤ 2 * (lv.Q ^ (610 : ℝ) * M_Vbg) * (N s) ^ 2 := by
          have h1 : M_Vbg ≤ lv.Q ^ (610 : ℝ) * M_Vbg := le_mul_of_one_le_left hMVbg hQ610_ge1
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 two_pos.le) (sq_nonneg _)
      _ = 2 * N s * (lv.Q ^ (610 : ℝ) * M_Vbg * N s) := by ring
  -- Combine `∫ v * g_rem = -∫ v * T_bS - ∫ v * T_Vbg - ∫ v * T_Vnl - ∫ v * T_We + ∫ v * T_Fsrc`!
  have hg_rem_eq : ∫ z, Dxy i j (u s) z * g_rem z =
      -(∫ z, Dxy i j (u s) z * T_bS z) - (∫ z, Dxy i j (u s) z * T_Vbg z) -
      (∫ z, Dxy i j (u s) z * T_Vnl z) - (∫ z, Dxy i j (u s) z * T_We z) +
      (∫ z, Dxy i j (u s) z * T_Fsrc z) := by
    let f1 : ℝ × ℝ → ℝ := fun z => Dxy i j (u s) z * T_bS z
    let f2 : ℝ × ℝ → ℝ := fun z => Dxy i j (u s) z * T_Vbg z
    let f3 : ℝ × ℝ → ℝ := fun z => Dxy i j (u s) z * T_Vnl z
    let f4 : ℝ × ℝ → ℝ := fun z => Dxy i j (u s) z * T_We z
    let f5 : ℝ × ℝ → ℝ := fun z => Dxy i j (u s) z * T_Fsrc z
    have h1 : Integrable (fun z => -f1 z) volume := hP1.1.neg
    have h12 : Integrable (fun z => -f1 z - f2 z) volume := h1.sub hP2.1
    have h123 : Integrable (fun z => -f1 z - f2 z - f3 z) volume := h12.sub hP3.1
    have h1234 : Integrable (fun z => -f1 z - f2 z - f3 z - f4 z) volume := h123.sub hP4.1
    have heq : (fun z => Dxy i j (u s) z * g_rem z) = fun z => (-f1 z - f2 z - f3 z - f4 z) + f5 z :=
      funext fun z => by dsimp only [g_rem, f1, f2, f3, f4, f5]; ring
    rw [heq, integral_add h1234 hP5.1, integral_sub h123 hP4.1, integral_sub h12 hP3.1,
      integral_sub h1 hP2.1, integral_neg]
  have hrem_abs : (α i j) ^ 2 * |∫ z, Dxy i j (u s) z * g_rem z| ≤
      (α i j) ^ 2 * |∫ z, Dxy i j (u s) z * T_bS z| + (α i j) ^ 2 * |∫ z, Dxy i j (u s) z * T_Vbg z| +
      (α i j) ^ 2 * |∫ z, Dxy i j (u s) z * T_Vnl z| + (α i j) ^ 2 * |∫ z, Dxy i j (u s) z * T_We z| +
      (α i j) ^ 2 * |∫ z, Dxy i j (u s) z * T_Fsrc z| := by
    rw [hg_rem_eq]
    have htri : ∀ a b c d e : ℝ, |-a - b - c - d + e| ≤ |a| + |b| + |c| + |d| + |e| := fun a b c d e => by
      calc |-a - b - c - d + e| ≤ |-a - b - c - d| + |e| := abs_add_le _ _
        _ ≤ |-a - b - c| + |d| + |e| := by linarith [abs_sub (-a - b - c) d]
        _ ≤ |-a - b| + |c| + |d| + |e| := by linarith [abs_sub (-a - b) c]
        _ ≤ |-a| + |b| + |c| + |d| + |e| := by linarith [abs_sub (-a) b]
        _ = |a| + |b| + |c| + |d| + |e| := by rw [abs_neg]
    refine (mul_le_mul_of_nonneg_left (htri _ _ _ _ _) (sq_nonneg (α i j))).trans ?_
    linarith
  have hfinal_sum : -(α i j) ^ 2 * (∫ z, (partialX (fun q => (V_bg s q).1) z + partialY (fun q => (V_bg s q).2) z) * (Dxy i j (u s) z) ^ 2) -
      2 * (α i j) ^ 2 * (∫ z, Dxy i j (u s) z * g_rem z) ≤
      |-(α i j) ^ 2 * (∫ z, (partialX (fun q => (V_bg s q).1) z + partialY (fun q => (V_bg s q).2) z) * (Dxy i j (u s) z) ^ 2)| +
      2 * ((α i j) ^ 2 * |∫ z, Dxy i j (u s) z * g_rem z|) := by
    have h1 := le_abs_self (-(α i j) ^ 2 * (∫ z, (partialX (fun q => (V_bg s q).1) z + partialY (fun q => (V_bg s q).2) z) * (Dxy i j (u s) z) ^ 2))
    have h2 := mul_le_mul_of_nonneg_left (neg_le_abs (∫ z, Dxy i j (u s) z * g_rem z)) (mul_nonneg two_pos.le (sq_nonneg (α i j)))
    linarith
  -- Assemble all 6 terms into `2 * N s * F_per s`!
  have hcoeff_a : ((m : ℝ) + 1) * (M_bS * ((lv.Q ^ (610 : ℝ))⁻¹ * lv.L ^ 2)) +
      lv.Q ^ (610 : ℝ) * M_Vbg + 6 * K_bin * (lv.Q ^ (610 : ℝ) * M_Vbg) +
      2 * K_bin * √C_cz * (lv.Q ^ (610 : ℝ) * (M_nu * M_We)) ≤
      a_per * (M_bS * ((lv.Q ^ (610 : ℝ))⁻¹ * lv.L ^ 2) + lv.Q ^ (610 : ℝ) * (M_Vbg + M_nu * M_We)) := by
    set X1 : ℝ := M_bS * ((lv.Q ^ (610 : ℝ))⁻¹ * lv.L ^ 2)
    set X2 : ℝ := lv.Q ^ (610 : ℝ) * M_Vbg
    set X3 : ℝ := lv.Q ^ (610 : ℝ) * (M_nu * M_We)
    have hX1 : 0 ≤ X1 := mul_nonneg hMbS (mul_nonneg (inv_nonneg.mpr hQ610_pos.le) (sq_nonneg lv.L))
    have hX2 : 0 ≤ X2 := mul_nonneg hQ610_pos.le hMVbg
    have hX3 : 0 ≤ X3 := mul_nonneg hQ610_pos.le (mul_nonneg hMnu hMWe)
    have hK_nn : 0 ≤ K_bin := by dsimp [K_bin]; positivity
    have hcz_nn : 0 ≤ √C_cz := Real.sqrt_nonneg _
    have hm_nn : (0 : ℝ) ≤ (m : ℝ) + 1 := by positivity
    have hrew : a_per * (X1 + lv.Q ^ (610 : ℝ) * (M_Vbg + M_nu * M_We)) = a_per * (X1 + X2 + X3) := by
      dsimp only [X2, X3]; ring
    rw [hrew]
    have hc1 : (m : ℝ) + 1 ≤ a_per := by dsimp only [a_per]; linarith [mul_nonneg hK_nn hcz_nn]
    have hc2 : 1 + 6 * K_bin ≤ a_per := by dsimp only [a_per]; linarith [mul_nonneg hK_nn hcz_nn]
    have hc3 : 2 * K_bin * √C_cz ≤ a_per := by dsimp only [a_per]; linarith
    have h1 := mul_le_mul_of_nonneg_right hc1 hX1
    have h2 := mul_le_mul_of_nonneg_right hc2 hX2
    have h3 := mul_le_mul_of_nonneg_right hc3 hX3
    linarith
  have hbound_tot := hfinal_sum.trans (add_le_add hdiv_bd (mul_le_mul_of_nonneg_left
    (hrem_abs.trans (add_le_add (add_le_add (add_le_add (add_le_add hP1.2 hP2.2) hP3.2) hP4.2) hP5.2)) two_pos.le))
  refine hbound_tot.trans ?_
  have hcmul := mul_le_mul_of_nonneg_left hcoeff_a (mul_nonneg (mul_nonneg two_pos.le hN_nn) hN_nn)
  dsimp only [F_per]
  linarith


/-- **Main Weighted Anisotropic Energy Inequality (`sqg.tex` §13.2, `(e:backineq)`)**:
For any classical `H^{m+1}` (`4 ≤ m`, `0 < ε`, `2 ≤ d`) solution `u` on `[t₁, t₂] ⊆ [0, t0]` of
the mollified nonlinear backward scalar PDE:
`∂_t u + (L_aff + V_bg + ν • Kd ϱ d (J_ε u)) · ∇u = -(ν • Kd ϱ d (J_ε u)) · ∇W_e + F_src`,
let `N(s) := scalarEnergy lv F t0 m s (u s)`. Then:
1. `ContinuousOn N (Icc t₁ t₂)`, and
2. `∀ t ∈ Icc t₁ t₂, N t ≤ N t₂ + ∫ s in t..t₂, (a_m * N s + β_m * (N s) ^ 2 + ε_m)`
with explicit constants `a_m, β_m, ε_m` matching `BackScalarCore.integrated_rate_small` &
`BackScalarCore.backscalar_bootstrap_close`! -/
theorem mollified_backscalar_energy_ineq (ϱ : GevreyBump) (m : ℕ) (hm4 : 4 ≤ m) :
    ∃ (C_a C_β C_ε : ℝ), 0 < C_a ∧ 0 < C_β ∧ 0 < C_ε ∧
    ∀ {K : OldConsts} {τ_p : ℝ} {lv : Level} {M F : ℝ → Mat2} {b0 : ℝ → ℝ},
      OldHyp K τ_p lv M F b0 →
      1 ≤ lv.Q → 1 ≤ lv.L → 0 ≤ lv.l → lv.L ^ 2 ≤ lv.Q ^ (610 : ℝ) →
      ∀ {t0 t₁ t₂ d ε M_bS M_Vbg M_nu M_We M_Fsrc B_u M_u : ℝ},
      0 < t0 → t0 ≤ lv.T → 0 ≤ t₁ → t₁ < t₂ → t₂ ≤ t0 →
      2 ≤ d → 0 < ε → 0 ≤ M_bS → 0 ≤ M_Vbg → 0 ≤ M_nu → 0 ≤ M_We → 0 ≤ M_Fsrc → 0 ≤ B_u → 0 ≤ M_u →
      (∀ s ∈ Icc t₁ t₂, |Frame.bStar M F s| ≤ M_bS) →
      ∀ {ν : ℝ → ℝ} {V_bg : ℝ → ℝ × ℝ → ℝ × ℝ} {W_e F_src u : ℝ → ℝ × ℝ → ℝ},
      ContinuousOn ν (Icc t₁ t₂) →
      (∀ s ∈ Icc t₁ t₂, |ν s| ≤ M_nu) →
      (∀ s ∈ Icc t₁ t₂, ContDiff ℝ (m + 1 : ℕ) (V_bg s)) →
      (∀ r ≤ m, ContinuousOn (fun a : ℝ × (ℝ × ℝ) => iteratedFDeriv ℝ r (V_bg a.1) a.2) (Icc t₁ t₂ ×ˢ univ)) →
      (∀ s ∈ Icc t₁ t₂, ∀ r ≤ m + 1, ∀ z, ‖iteratedFDeriv ℝ r (V_bg s) z‖ ≤ M_Vbg) →
      (∀ s ∈ Icc t₁ t₂, ContDiff ℝ (m + 2 : ℕ) (W_e s)) →
      (∀ r ≤ m + 1, ContinuousOn (fun a : ℝ × (ℝ × ℝ) => iteratedFDeriv ℝ r (W_e a.1) a.2) (Icc t₁ t₂ ×ˢ univ)) →
      (∀ s ∈ Icc t₁ t₂, ∀ r ≤ m + 1, ∀ z, ‖iteratedFDeriv ℝ r (W_e s) z‖ ≤ M_We) →
      (∀ s ∈ Icc t₁ t₂, ContDiff ℝ (m + 1 : ℕ) (F_src s)) →
      (∀ r ≤ m, ContinuousOn (fun a : ℝ × (ℝ × ℝ) => iteratedFDeriv ℝ r (F_src a.1) a.2) (Icc t₁ t₂ ×ˢ univ)) →
      (∀ s ∈ Icc t₁ t₂, ∀ r ≤ m, ∀ z, ‖iteratedFDeriv ℝ r (F_src s) z‖ ≤ M_Fsrc) →
      (∀ s ∈ Icc t₁ t₂, HkPlaneLe m (F_src s) M_Fsrc) →
      (∀ s ∈ Icc t₁ t₂, ContDiff ℝ (m + 2 : ℕ) (u s)) →
      (∀ r ≤ m + 1, ContinuousOn (fun a : ℝ × (ℝ × ℝ) => iteratedFDeriv ℝ r (u a.1) a.2) (Icc t₁ t₂ ×ˢ univ)) →
      (∀ s ∈ Icc t₁ t₂, ∀ r ≤ m + 1, ∀ z, ‖iteratedFDeriv ℝ r (u s) z‖ ≤ B_u) →
      (∀ s ∈ Icc t₁ t₂, HkPlaneLe (m + 1) (u s) M_u) →
      (∀ s ∈ Icc t₁ t₂, ∀ z : ℝ × ℝ,
        let V_nl := fun q => ν s • Kd ϱ d (SQG.FinishAux.mollifyAux ϱ ε (u s)) q
        HasDerivWithinAt (fun σ => u σ z)
          (-(fderiv ℝ (u s) z (affFieldCLM M F s z + V_bg s z + V_nl z)) -
            fderiv ℝ (W_e s) z (V_nl z) + F_src s z) (Icc t₁ t₂) s) →
      let N : ℝ → ℝ := fun s => scalarEnergy lv F t0 m s (u s)
      let W_inv : ℝ := (lv.Q ^ (610 : ℝ) * lv.L ^ 4 * exp (2 * |K.C| * lv.l)) ^ m
      let a_m : ℝ := C_a * (M_bS * ((lv.Q ^ (610 : ℝ))⁻¹ * lv.L ^ 2) +
        lv.Q ^ (610 : ℝ) * (M_Vbg + M_nu * M_We))
      let β_m : ℝ := C_β * M_nu * (lv.L * exp (|K.C| * lv.l)) * W_inv ^ 2
      let ε_m : ℝ := C_ε * lv.L * M_Fsrc
      ContinuousOn N (Icc t₁ t₂) ∧
      ∀ t ∈ Icc t₁ t₂, N t ≤ N t₂ + ∫ s in t..t₂, (a_m * N s + β_m * (N s) ^ 2 + ε_m) := by
  obtain ⟨C_cz, hCcz_pos, hCZ⟩ := Kd_L2_bound_global ϱ
  obtain ⟨C_K, hCK_pos, hKd_Linf⟩ := Kd_sobolev_Linf_le ϱ
  obtain ⟨C_sob, hCsob_pos, hSob_Linf⟩ := SQG.FinishAux.sobolev2D_Linf_le ϱ
  let K_pair : ℝ := ((m : ℝ) + 1) ^ 2
  let K_bin : ℝ := (2 : ℝ) ^ m
  let a_per : ℝ := ((m : ℝ) + 1) + 1 + 6 * K_bin + 2 * K_bin * √C_cz
  let β_per : ℝ := 2 * K_bin * (12 * C_K + 12 * C_sob * √C_cz)
  let C_a : ℝ := K_pair * a_per
  let C_β : ℝ := K_pair * β_per
  let C_ε : ℝ := K_pair
  refine ⟨C_a, C_β, C_ε, by dsimp [C_a, K_pair, a_per, K_bin]; positivity,
    by dsimp [C_β, K_pair, β_per, K_bin]; positivity, by dsimp [C_ε, K_pair]; positivity, ?_⟩
  intro K τ_p lv M F b0 hold hQ1 hL1 hl0 hL2_Q610
    t0 t₁ t₂ d ε M_bS M_Vbg M_nu M_We M_Fsrc B_u M_u
    ht0_pos ht0_le ht1_nn ht12 ht2_le hd2 hε hMbS hMVbg hMnu hMWe hMFsrc hBu hMu
    hbS_bd ν V_bg W_e F_src u hν_c hν_bd
    hVbg_sm hVbg_jcont hVbg_bd hWe_sm hWe_jcont hWe_bd
    hFsrc_sm hFsrc_jcont hFsrc_bd hFsrc_Hm hu_sm hu_jcont hu_bd hu_Hm1 hpde
    N W_inv a_m β_m ε_m
  have hd : 0 < d := by linarith
  have hLpos : 0 < lv.L := lt_of_lt_of_le one_pos hL1
  have hQpos : 0 < lv.Q := lt_of_lt_of_le one_pos hQ1
  have hQ610_pos : 0 < lv.Q ^ (610 : ℝ) := Real.rpow_pos_of_pos hQpos _
  have hQ610_ge1 : 1 ≤ lv.Q ^ (610 : ℝ) := Real.one_le_rpow hQ1 (by norm_num)
  have ht0_mem : t0 ∈ Icc 0 lv.T := ⟨ht0_pos.le, ht0_le⟩
  have hsub12 : Icc t₁ t₂ ⊆ Icc 0 t0 := Icc_subset_Icc ht1_nn ht2_le
  have hsubT : Icc t₁ t₂ ⊆ Icc 0 lv.T := hsub12.trans (Icc_subset_Icc_right ht0_le)
  have hW_inv_pos : 0 < W_inv := by dsimp [W_inv]; positivity
  -- Define `uε`, `V_nl`, `V_tot`, `ut`!
  let uε : ℝ → ℝ × ℝ → ℝ := fun s => SQG.FinishAux.mollifyAux ϱ ε (u s)
  let V_nl : ℝ → ℝ × ℝ → ℝ × ℝ := fun s q => ν s • Kd ϱ d (uε s) q
  let V_tot : ℝ → ℝ × ℝ → ℝ × ℝ := fun s q => V_bg s q + V_nl s q
  let ut : ℝ → ℝ × ℝ → ℝ := fun s z =>
    -(fderiv ℝ (u s) z (affFieldCLM M F s z + V_tot s z)) - fderiv ℝ (W_e s) z (V_nl s z) + F_src s z
  -- Step 1: Smoothness, bounds, and joint continuity of `uε`, `Kd(uε)`, `V_nl`, `V_tot`!
  have hu_c0 : ContinuousOn (fun a : ℝ × (ℝ × ℝ) => u a.1 a.2) (Icc t₁ t₂ ×ˢ univ) := by
    have h0 := hu_jcont 0 (Nat.zero_le _)
    have hev : Continuous (fun T : ContinuousMultilinearMap ℝ (fun _ : Fin 0 => ℝ × ℝ) ℝ => T Fin.elim0) :=
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => ℝ × ℝ) ℝ Fin.elim0).continuous
    exact (hev.comp_continuousOn h0).congr fun a _ => by simp [iteratedFDeriv_zero_apply]
  obtain ⟨B_moll, hBmoll_nn, huε_sm, huε_bd, huε_c0⟩ := mollifyAux_joint_cont_and_Cm ϱ hε hBu hMu (m + 2) hu_c0
    (fun s hs z => by simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hu_bd s hs 0 (Nat.zero_le _) z)
    (fun s hs => by
      have h0 := (hu_Hm1 s hs).2 0 (Nat.zero_le _)
      simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs, sq_abs] using h0)
  obtain ⟨B_Kd, hBKd_nn, hKd_sm, hKd_bd, hKd_jcont⟩ := Kd_joint_cont_and_Cm ϱ hd2 hBmoll_nn m huε_c0
    (fun s hs => (huε_sm s hs).of_le (WithTop.coe_le_coe.mpr le_top)) huε_bd
  have hVnl_sm : ∀ s ∈ Icc t₁ t₂, ContDiff ℝ (m + 1 : ℕ) (V_nl s) := fun s hs =>
    (hKd_sm s hs).const_smul (ν s)
  have hVnl_bd : ∀ s ∈ Icc t₁ t₂, ∀ r ≤ m + 1, ∀ z, ‖iteratedFDeriv ℝ r (V_nl s) z‖ ≤ M_nu * B_Kd := by
    intro s hs r hr z
    change ‖iteratedFDeriv ℝ r (ν s • Kd ϱ d (uε s)) z‖ ≤ M_nu * B_Kd
    rw [iteratedFDeriv_const_smul_apply (((hKd_sm s hs).contDiffAt (x := z)).of_le (by exact_mod_cast hr)),
      norm_smul, Real.norm_eq_abs]
    exact mul_le_mul (hν_bd s hs) (hKd_bd s hs r hr z) (norm_nonneg _) hMnu
  have hVnl_jcont : ∀ r ≤ m, ContinuousOn (fun a : ℝ × (ℝ × ℝ) => iteratedFDeriv ℝ r (V_nl a.1) a.2) (Icc t₁ t₂ ×ˢ univ) := by
    intro r hr
    have hc : ContinuousOn (fun a : ℝ × (ℝ × ℝ) => ν a.1 • iteratedFDeriv ℝ r (Kd ϱ d (uε a.1)) a.2) (Icc t₁ t₂ ×ˢ univ) :=
      (hν_c.comp continuousOn_fst (fun (a : ℝ × (ℝ × ℝ)) (ha : a ∈ Icc t₁ t₂ ×ˢ univ) => ha.1)).smul (hKd_jcont r hr)
    refine hc.congr fun a ha => ?_
    change iteratedFDeriv ℝ r (ν a.1 • Kd ϱ d (uε a.1)) a.2 = _
    exact iteratedFDeriv_const_smul_apply (((hKd_sm a.1 ha.1).contDiffAt (x := a.2)).of_le (by exact_mod_cast (by omega : r ≤ m + 1)))
  have hVtot_sm : ∀ s ∈ Icc t₁ t₂, ContDiff ℝ (m + 1 : ℕ) (V_tot s) := fun s hs =>
    (hVbg_sm s hs).add (hVnl_sm s hs)
  have hVtot_bd : ∀ s ∈ Icc t₁ t₂, ∀ r ≤ m + 1, ∀ z, ‖iteratedFDeriv ℝ r (V_tot s) z‖ ≤ M_Vbg + M_nu * B_Kd := by
    intro s hs r hr z
    change ‖iteratedFDeriv ℝ r (V_bg s + V_nl s) z‖ ≤ M_Vbg + M_nu * B_Kd
    rw [iteratedFDeriv_add_apply (((hVbg_sm s hs).contDiffAt (x := z)).of_le (by exact_mod_cast hr))
      (((hVnl_sm s hs).contDiffAt (x := z)).of_le (by exact_mod_cast hr))]
    exact (norm_add_le _ _).trans (add_le_add (hVbg_bd s hs r hr z) (hVnl_bd s hs r hr z))
  have hVtot_jcont : ∀ r ≤ m, ContinuousOn (fun a : ℝ × (ℝ × ℝ) => iteratedFDeriv ℝ r (V_tot a.1) a.2) (Icc t₁ t₂ ×ˢ univ) := by
    intro r hr
    refine ((hVbg_jcont r hr).add (hVnl_jcont r hr)).congr fun a ha => ?_
    change iteratedFDeriv ℝ r (V_bg a.1 + V_nl a.1) a.2 = _
    exact iteratedFDeriv_add_apply (((hVbg_sm a.1 ha.1).contDiffAt (x := a.2)).of_le (by exact_mod_cast (by omega : r ≤ m + 1)))
      (((hVnl_sm a.1 ha.1).contDiffAt (x := a.2)).of_le (by exact_mod_cast (by omega : r ≤ m + 1)))
  -- Step 2: Smoothness and joint continuity of `ut` up to order `m`, so `hasDerivWithinAt_Dxy_of_pde` applies!
  have hut_sm : ∀ s ∈ Icc t₁ t₂, ContDiff ℝ m (ut s) := by
    intro s hs
    have haff_sm : ContDiff ℝ m (fun z : ℝ × ℝ => affFieldCLM M F s z) := (affFieldCLM M F s).contDiff
    have hu_fd : ContDiff ℝ m (fderiv ℝ (u s)) :=
      (hu_sm s hs).fderiv_right (by exact_mod_cast (show m + 1 ≤ m + 2 by omega))
    have hWe_fd : ContDiff ℝ m (fderiv ℝ (W_e s)) :=
      (hWe_sm s hs).fderiv_right (by exact_mod_cast (show m + 1 ≤ m + 2 by omega))
    have h1 : ContDiff ℝ m (fun z => fderiv ℝ (u s) z (affFieldCLM M F s z + V_tot s z)) :=
      hu_fd.clm_apply (haff_sm.add ((hVtot_sm s hs).of_le (by exact_mod_cast (Nat.le_succ m))))
    have h2 : ContDiff ℝ m (fun z => fderiv ℝ (W_e s) z (V_nl s z)) :=
      hWe_fd.clm_apply ((hVnl_sm s hs).of_le (by exact_mod_cast (Nat.le_succ m)))
    exact (h1.neg.sub h2).add ((hFsrc_sm s hs).of_le (by exact_mod_cast (Nat.le_succ m)))
  -- Joint continuity of `Dxy a b` of `u`, `W_e`, `F_src`, `V_bg.1/2`, `V_nl.1/2`!
  have hD_u_c : ∀ a b, a + b ≤ m + 1 →
      ContinuousOn (fun q : ℝ × (ℝ × ℝ) => Dxy a b (u q.1) q.2) (Icc t₁ t₂ ×ˢ univ) := fun a b hab =>
    continuousOn_Dxy_of_iteratedFDeriv a b
      (fun s hs => (hu_sm s hs).of_le (by exact_mod_cast (by omega : a + b ≤ m + 2)))
      (fun r hr => hu_jcont r (by omega))
  have hD_We_c : ∀ a b, a + b ≤ m + 1 →
      ContinuousOn (fun q : ℝ × (ℝ × ℝ) => Dxy a b (W_e q.1) q.2) (Icc t₁ t₂ ×ˢ univ) := fun a b hab =>
    continuousOn_Dxy_of_iteratedFDeriv a b
      (fun s hs => (hWe_sm s hs).of_le (by exact_mod_cast (by omega : a + b ≤ m + 2)))
      (fun r hr => hWe_jcont r (by omega))
  have hD_Fsrc_c : ∀ a b, a + b ≤ m →
      ContinuousOn (fun q : ℝ × (ℝ × ℝ) => Dxy a b (F_src q.1) q.2) (Icc t₁ t₂ ×ˢ univ) := fun a b hab =>
    continuousOn_Dxy_of_iteratedFDeriv a b
      (fun s hs => (hFsrc_sm s hs).of_le (by exact_mod_cast (by omega : a + b ≤ m + 1)))
      (fun r hr => hFsrc_jcont r (by omega))
  have hD_vec_c : ∀ (V : ℝ → ℝ × ℝ → ℝ × ℝ),
      (∀ s ∈ Icc t₁ t₂, ContDiff ℝ (m + 1 : ℕ) (V s)) →
      (∀ r ≤ m, ContinuousOn (fun a : ℝ × (ℝ × ℝ) => iteratedFDeriv ℝ r (V a.1) a.2) (Icc t₁ t₂ ×ˢ univ)) →
      ∀ a b, a + b ≤ m →
        ContinuousOn (fun q : ℝ × (ℝ × ℝ) => Dxy a b (fun w => (V q.1 w).1) q.2) (Icc t₁ t₂ ×ˢ univ) ∧
        ContinuousOn (fun q : ℝ × (ℝ × ℝ) => Dxy a b (fun w => (V q.1 w).2) q.2) (Icc t₁ t₂ ×ˢ univ) := by
    intro V hV_sm hV_jc a b hab
    have hcomp_c : ∀ (L : ℝ × ℝ →L[ℝ] ℝ) (r : ℕ), r ≤ a + b →
        ContinuousOn (fun q : ℝ × (ℝ × ℝ) => iteratedFDeriv ℝ r (fun w => L (V q.1 w)) q.2) (Icc t₁ t₂ ×ˢ univ) := by
      intro L r hr
      let Lc := ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin r => ℝ × ℝ) (ℝ × ℝ) ℝ L
      refine (Lc.continuous.comp_continuousOn (hV_jc r (by omega))).congr fun q hq => ?_
      exact L.iteratedFDeriv_comp_left (((hV_sm q.1 hq.1).contDiffAt (x := q.2)).of_le (by exact_mod_cast (by omega : r ≤ m + 1))) le_rfl
    exact ⟨continuousOn_Dxy_of_iteratedFDeriv a b
        (fun s hs => (ContinuousLinearMap.fst ℝ ℝ ℝ).contDiff.comp ((hV_sm s hs).of_le (by exact_mod_cast (by omega : a + b ≤ m + 1))))
        (hcomp_c (ContinuousLinearMap.fst ℝ ℝ ℝ)),
      continuousOn_Dxy_of_iteratedFDeriv a b
        (fun s hs => (ContinuousLinearMap.snd ℝ ℝ ℝ).contDiff.comp ((hV_sm s hs).of_le (by exact_mod_cast (by omega : a + b ≤ m + 1))))
        (hcomp_c (ContinuousLinearMap.snd ℝ ℝ ℝ))⟩
  have hD_Vbg_c := hD_vec_c V_bg hVbg_sm hVbg_jcont
  have hD_Vnl_c := hD_vec_c V_nl hVnl_sm hVnl_jcont
  have hD_Vtot_c := hD_vec_c V_tot hVtot_sm hVtot_jcont
  -- Express `Dxy i j (ut s) z` explicitly and prove its joint continuity!
  have hchi_c : ContinuousOn (Frame.chi M F) (Icc t₁ t₂) := (continuousOn_frame_chi hold).mono hsubT
  have hbS_c : ContinuousOn (Frame.bStar M F) (Icc t₁ t₂) := (continuousOn_frame_bStar hold).mono hsubT
  let commTerm := bsCommTerm
  let g_ij := bsGij M F V_bg V_nl W_e F_src u
  have hDut_eq : ∀ i j, i + j ≤ m → ∀ s ∈ Icc t₁ t₂, ∀ z : ℝ × ℝ,
      Dxy i j (ut s) z = -(fderiv ℝ (Dxy i j (u s)) z (affFieldCLM M F s z + V_tot s z)) + g_ij i j s z := by
    intro i j hij s hs z
    have hsm_aff : ContDiff ℝ (i + j : ℕ) (fun w => (2 * Frame.chi M F s * w.1 + Frame.bStar M F s * w.2) * partialX (u s) w) :=
      ((contDiff_const.mul contDiff_fst).add (contDiff_const.mul contDiff_snd)).mul
        (contDiff_partialX (n := i + j) ((hu_sm s hs).of_le (by exact_mod_cast (by omega : i + j + 1 ≤ m + 2))))
    have hu_ij1 : ContDiff ℝ (i + j + 1 : ℕ) (u s) := (hu_sm s hs).of_le (by exact_mod_cast (by omega : i + j + 1 ≤ m + 2))
    have hWe_ij1 : ContDiff ℝ (i + j + 1 : ℕ) (W_e s) := (hWe_sm s hs).of_le (by exact_mod_cast (by omega : i + j + 1 ≤ m + 2))
    have hVbg_ij : ContDiff ℝ (i + j : ℕ) (V_bg s) := (hVbg_sm s hs).of_le (by exact_mod_cast (by omega : i + j ≤ m + 1))
    have hVnl_ij : ContDiff ℝ (i + j : ℕ) (V_nl s) := (hVnl_sm s hs).of_le (by exact_mod_cast (by omega : i + j ≤ m + 1))
    have hFsrc_ij : ContDiff ℝ (i + j : ℕ) (F_src s) := (hFsrc_sm s hs).of_le (by exact_mod_cast (by omega : i + j ≤ m + 1))
    have hsm_Vbg : ContDiff ℝ (i + j : ℕ) (fun w => fderiv ℝ (u s) w (V_bg s w)) :=
      (hu_ij1.fderiv_right (by exact_mod_cast (show (i + j) + 1 ≤ i + j + 1 by omega))).clm_apply hVbg_ij
    have hsm_Vnl : ContDiff ℝ (i + j : ℕ) (fun w => fderiv ℝ (u s) w (V_nl s w)) :=
      (hu_ij1.fderiv_right (by exact_mod_cast (show (i + j) + 1 ≤ i + j + 1 by omega))).clm_apply hVnl_ij
    have hsm_We : ContDiff ℝ (i + j : ℕ) (fun w => fderiv ℝ (W_e s) w (V_nl s w)) :=
      (hWe_ij1.fderiv_right (by exact_mod_cast (show (i + j) + 1 ≤ i + j + 1 by omega))).clm_apply hVnl_ij
    have hut_split : ut s = fun w =>
        (-1 : ℝ) * ((2 * Frame.chi M F s * w.1 + Frame.bStar M F s * w.2) * partialX (u s) w) +
        ((-1 : ℝ) * fderiv ℝ (u s) w (V_bg s w) +
        ((-1 : ℝ) * fderiv ℝ (u s) w (V_nl s w) +
        ((-1 : ℝ) * fderiv ℝ (W_e s) w (V_nl s w) + F_src s w))) := by
      funext w
      dsimp only [ut, V_tot]
      have hlin : fderiv ℝ (u s) w (affFieldCLM M F s w + (V_bg s w + V_nl s w)) =
          (2 * Frame.chi M F s * w.1 + Frame.bStar M F s * w.2) * partialX (u s) w +
          fderiv ℝ (u s) w (V_bg s w) + fderiv ℝ (u s) w (V_nl s w) := by
        rw [map_add, map_add]
        have haff : affFieldCLM M F s w = (2 * Frame.chi M F s * w.1 + Frame.bStar M F s * w.2) • ((1 : ℝ), (0 : ℝ)) := by
          ext <;> simp [affFieldCLM_apply]
        rw [haff, map_smul, smul_eq_mul]; unfold partialX; ring
      rw [hlin]; ring
    rw [hut_split,
      congr_fun (Dxy_add i j (contDiff_const.mul hsm_aff) (((contDiff_const.mul hsm_Vbg).add ((contDiff_const.mul hsm_Vnl).add ((contDiff_const.mul hsm_We).add hFsrc_ij))))) z,
      congr_fun (Dxy_add i j (contDiff_const.mul hsm_Vbg) ((contDiff_const.mul hsm_Vnl).add ((contDiff_const.mul hsm_We).add hFsrc_ij))) z,
      congr_fun (Dxy_add i j (contDiff_const.mul hsm_Vnl) ((contDiff_const.mul hsm_We).add hFsrc_ij)) z,
      congr_fun (Dxy_add i j (contDiff_const.mul hsm_We) hFsrc_ij) z,
      congr_fun (Dxy_const_mul i j (-1) hsm_aff) z, congr_fun (Dxy_const_mul i j (-1) hsm_Vbg) z,
      congr_fun (Dxy_const_mul i j (-1) hsm_Vnl) z, congr_fun (Dxy_const_mul i j (-1) hsm_We) z,
      Dxy_affine_shear i j (Frame.chi M F s) (Frame.bStar M F s) hu_ij1 z,
      Dxy_transport_comm i j hVbg_ij hu_ij1 z, Dxy_transport_comm i j hVnl_ij hu_ij1 z]
    have hfd_tot : fderiv ℝ (Dxy i j (u s)) z (affFieldCLM M F s z + V_tot s z) =
        (2 * Frame.chi M F s * z.1 + Frame.bStar M F s * z.2) * partialX (Dxy i j (u s)) z +
        fderiv ℝ (Dxy i j (u s)) z (V_bg s z) + fderiv ℝ (Dxy i j (u s)) z (V_nl s z) := by
      dsimp only [V_tot]
      rw [map_add, map_add]
      have haff : affFieldCLM M F s z = (2 * Frame.chi M F s * z.1 + Frame.bStar M F s * z.2) • ((1 : ℝ), (0 : ℝ)) := by
        ext <;> simp [affFieldCLM_apply]
      rw [haff, map_smul, smul_eq_mul]; unfold partialX; ring
    rw [hfd_tot]; dsimp only [g_ij, commTerm, bsGij, bsCommTerm]; ring
  -- Joint continuity of `commTerm`, `g_ij`, and `Dxy i j (ut ·)`!
  have hcomm_c : ∀ (V : ℝ → ℝ × ℝ → ℝ × ℝ) (f : ℝ → ℝ × ℝ → ℝ),
      (∀ a b, a + b ≤ m →
        ContinuousOn (fun q : ℝ × (ℝ × ℝ) => Dxy a b (fun w => (V q.1 w).1) q.2) (Icc t₁ t₂ ×ˢ univ) ∧
        ContinuousOn (fun q : ℝ × (ℝ × ℝ) => Dxy a b (fun w => (V q.1 w).2) q.2) (Icc t₁ t₂ ×ˢ univ)) →
      (∀ a b, a + b ≤ m + 1 → ContinuousOn (fun q : ℝ × (ℝ × ℝ) => Dxy a b (f q.1) q.2) (Icc t₁ t₂ ×ˢ univ)) →
      ∀ i j, i + j ≤ m → ContinuousOn (fun q : ℝ × (ℝ × ℝ) => commTerm V f i j q.1 q.2) (Icc t₁ t₂ ×ˢ univ) := by
    intro V f hVc hfc i j hij
    refine continuousOn_sum _ fun p hp => continuousOn_sum _ fun q hq => ?_
    have hp_le : p ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
    have hq_le : q ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
    by_cases h00 : p = 0 ∧ q = 0
    · simp only [h00, and_self, ite_true]; exact continuousOn_const
    · simp only [h00, ite_false]
      exact continuousOn_const.mul
        (((hVc p q (by omega)).1.mul (hfc (i - p + 1) (j - q) (by omega))).add
         ((hVc p q (by omega)).2.mul (hfc (i - p) (j - q + 1) (by omega))))
  have hWe_Vnl_c : ∀ i j, i + j ≤ m →
      ContinuousOn (fun q : ℝ × (ℝ × ℝ) => Dxy i j (fun w => fderiv ℝ (W_e q.1) w (V_nl q.1 w)) q.2) (Icc t₁ t₂ ×ˢ univ) := by
    intro i j hij
    have hfd_We : ContinuousOn (fun q : ℝ × (ℝ × ℝ) => fderiv ℝ (Dxy i j (W_e q.1)) q.2 (V_nl q.1 q.2)) (Icc t₁ t₂ ×ˢ univ) := by
      have hpx : ContinuousOn (fun q : ℝ × (ℝ × ℝ) => partialX (Dxy i j (W_e q.1)) q.2) (Icc t₁ t₂ ×ˢ univ) :=
        (hD_We_c (i + 1) j (by omega)).congr fun q hq =>
          congr_fun (partialX_Dxy i j ((hWe_sm q.1 hq.1).of_le (by exact_mod_cast (by omega : i + j + 1 ≤ m + 2)))) q.2
      have hpy : ContinuousOn (fun q : ℝ × (ℝ × ℝ) => partialY (Dxy i j (W_e q.1)) q.2) (Icc t₁ t₂ ×ˢ univ) :=
        (hD_We_c i (j + 1) (by omega)).congr fun q _ => (congr_fun (Dxy_succ_right i j (W_e q.1)) q.2).symm
      have hV1 : ContinuousOn (fun q : ℝ × (ℝ × ℝ) => (V_nl q.1 q.2).1) (Icc t₁ t₂ ×ˢ univ) :=
        (hD_Vnl_c 0 0 (Nat.zero_le _)).1.congr fun q _ => by simp [Dxy_zero_zero]
      have hV2 : ContinuousOn (fun q : ℝ × (ℝ × ℝ) => (V_nl q.1 q.2).2) (Icc t₁ t₂ ×ˢ univ) :=
        (hD_Vnl_c 0 0 (Nat.zero_le _)).2.congr fun q _ => by simp [Dxy_zero_zero]
      refine ((hV1.mul hpx).add (hV2.mul hpy)).congr fun q _ => ?_
      have hsp : V_nl q.1 q.2 = (V_nl q.1 q.2).1 • ((1 : ℝ), (0 : ℝ)) + (V_nl q.1 q.2).2 • ((0 : ℝ), (1 : ℝ)) := by
        ext <;> simp
      conv_lhs => rw [hsp]
      simp only [map_add, map_smul, smul_eq_mul, Pi.add_apply, Pi.mul_apply, partialX, partialY]
    exact (hfd_We.add (hcomm_c V_nl W_e hD_Vnl_c hD_We_c i j hij)).congr fun q hq =>
      Dxy_transport_comm i j ((hVnl_sm q.1 hq.1).of_le (by exact_mod_cast (by omega : i + j ≤ m + 1)))
        ((hWe_sm q.1 hq.1).of_le (by exact_mod_cast (by omega : i + j + 1 ≤ m + 2))) q.2
  have hg_c : ∀ i j, i + j ≤ m → ContinuousOn (fun q : ℝ × (ℝ × ℝ) => g_ij i j q.1 q.2) (Icc t₁ t₂ ×ˢ univ) := by
    intro i j hij
    have h1 : ContinuousOn (fun q : ℝ × (ℝ × ℝ) => -(2 * (i : ℝ) * Frame.chi M F q.1) * Dxy i j (u q.1) q.2) (Icc t₁ t₂ ×ˢ univ) :=
      ((continuousOn_const.mul (hchi_c.comp continuousOn_fst (fun (q : ℝ × (ℝ × ℝ)) (h : q ∈ Icc t₁ t₂ ×ˢ univ) => h.1))).neg).mul (hD_u_c i j (by omega))
    have h2 : ContinuousOn (fun q : ℝ × (ℝ × ℝ) =>
        if j = 0 then (0 : ℝ) else (j : ℝ) * Frame.bStar M F q.1 * Dxy (i + 1) (j - 1) (u q.1) q.2) (Icc t₁ t₂ ×ˢ univ) := by
      by_cases hj0 : j = 0
      · simp only [hj0, ite_true]; exact continuousOn_const
      · simp only [hj0, ite_false]
        exact (continuousOn_const.mul (hbS_c.comp continuousOn_fst (fun (q : ℝ × (ℝ × ℝ)) (h : q ∈ Icc t₁ t₂ ×ˢ univ) => h.1))).mul (hD_u_c (i + 1) (j - 1) (by omega))
    exact ((((h1.sub h2).sub (hcomm_c V_bg u hD_Vbg_c hD_u_c i j hij)).sub
      (hcomm_c V_nl u hD_Vnl_c hD_u_c i j hij)).sub (hWe_Vnl_c i j hij)).add (hD_Fsrc_c i j hij)
  have hut_Dcont : ∀ i j, i + j ≤ m → ContinuousOn (fun q : ℝ × (ℝ × ℝ) => Dxy i j (ut q.1) q.2) (Icc t₁ t₂ ×ˢ univ) := by
    intro i j hij
    have hpx : ContinuousOn (fun q : ℝ × (ℝ × ℝ) => partialX (Dxy i j (u q.1)) q.2) (Icc t₁ t₂ ×ˢ univ) :=
      (hD_u_c (i + 1) j (by omega)).congr fun q hq =>
        congr_fun (partialX_Dxy i j ((hu_sm q.1 hq.1).of_le (by exact_mod_cast (by omega : i + j + 1 ≤ m + 2)))) q.2
    have hpy : ContinuousOn (fun q : ℝ × (ℝ × ℝ) => partialY (Dxy i j (u q.1)) q.2) (Icc t₁ t₂ ×ˢ univ) :=
      (hD_u_c i (j + 1) (by omega)).congr fun q _ => (congr_fun (Dxy_succ_right i j (u q.1)) q.2).symm
    have hV1 : ContinuousOn (fun q : ℝ × (ℝ × ℝ) => (V_tot q.1 q.2).1) (Icc t₁ t₂ ×ˢ univ) :=
      (hD_Vtot_c 0 0 (Nat.zero_le _)).1.congr fun q _ => by simp [Dxy_zero_zero]
    have hV2 : ContinuousOn (fun q : ℝ × (ℝ × ℝ) => (V_tot q.1 q.2).2) (Icc t₁ t₂ ×ˢ univ) :=
      (hD_Vtot_c 0 0 (Nat.zero_le _)).2.congr fun q _ => by simp [Dxy_zero_zero]
    have haff1 : ContinuousOn (fun q : ℝ × (ℝ × ℝ) => 2 * Frame.chi M F q.1 * q.2.1 + Frame.bStar M F q.1 * q.2.2) (Icc t₁ t₂ ×ˢ univ) :=
      ((continuousOn_const.mul (hchi_c.comp continuousOn_fst (fun (q : ℝ × (ℝ × ℝ)) (h : q ∈ Icc t₁ t₂ ×ˢ univ) => h.1))).mul (continuous_fst.comp_continuousOn continuousOn_snd)).add
        ((hbS_c.comp continuousOn_fst (fun (q : ℝ × (ℝ × ℝ)) (h : q ∈ Icc t₁ t₂ ×ˢ univ) => h.1)).mul (continuous_snd.comp_continuousOn continuousOn_snd))
    have htr : ContinuousOn (fun q : ℝ × (ℝ × ℝ) => -(fderiv ℝ (Dxy i j (u q.1)) q.2 (affFieldCLM M F q.1 q.2 + V_tot q.1 q.2)))
        (Icc t₁ t₂ ×ˢ univ) := by
      refine ((((haff1.add hV1).mul hpx).add (hV2.mul hpy)).neg).congr fun q _ => ?_
      have hsp : affFieldCLM M F q.1 q.2 + V_tot q.1 q.2 =
          ((2 * Frame.chi M F q.1 * q.2.1 + Frame.bStar M F q.1 * q.2.2) + (V_tot q.1 q.2).1) • ((1 : ℝ), (0 : ℝ)) +
          (V_tot q.1 q.2).2 • ((0 : ℝ), (1 : ℝ)) := by
        ext <;> simp [affFieldCLM_apply]
      conv_lhs => rw [hsp]
      simp only [map_add, map_smul, smul_eq_mul, Pi.add_apply, Pi.mul_apply, Pi.neg_apply, partialX, partialY]
    exact (htr.add (hg_c i j hij)).congr fun q hq => hDut_eq i j hij q.1 hq.1 q.2
  -- Basic `L²` integrability of `Dxy a b (u s)` for `a + b ≤ m + 1`!
  have hD_u_L2 : ∀ s ∈ Icc t₁ t₂, ∀ a b, a + b ≤ m + 1 →
      Integrable (fun z => (Dxy a b (u s) z) ^ 2) volume ∧ ∫ z, (Dxy a b (u s) z) ^ 2 ≤ M_u ^ 2 := by
    intro s hs a b hab
    have hsm : ContDiff ℝ (a + b : ℕ) (u s) := (hu_sm s hs).of_le (by exact_mod_cast (by omega : a + b ≤ m + 2))
    have hle : ∀ z, (Dxy a b (u s) z) ^ 2 ≤ ‖iteratedFDeriv ℝ (a + b) (u s) z‖ ^ 2 := fun z => by
      rw [← sq_abs (Dxy a b (u s) z)]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_Dxy_le_norm_iteratedFDeriv a b hsm z) 2
    have hint : Integrable (fun z => (Dxy a b (u s) z) ^ 2) volume :=
      ((hu_Hm1 s hs).2 (a + b) hab).1.mono'
        ((continuous_Dxy a b hsm).pow 2).aestronglyMeasurable
        (Eventually.of_forall fun z => by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hle z)
    exact ⟨hint, (integral_mono hint ((hu_Hm1 s hs).2 (a + b) hab).1 hle).trans ((hu_Hm1 s hs).2 (a + b) hab).2⟩
  -- `L²` bound for `Dxy p q (V_nl s)` via `Dxy_Kd_commute` + `Kd_L2_bound_global` + `Dxy_mollifyAux_commute` + `mollifyAux_L2_le`!
  have hD_Vnl_L2 : ∀ s ∈ Icc t₁ t₂, ∀ p q, p + q ≤ m →
      (Integrable (fun z => (Dxy p q (fun w => (V_nl s w).1) z) ^ 2) volume ∧
       ∫ z, (Dxy p q (fun w => (V_nl s w).1) z) ^ 2 ≤ (M_nu * √C_cz) ^ 2 * ∫ z, (Dxy p q (u s) z) ^ 2) ∧
      (Integrable (fun z => (Dxy p q (fun w => (V_nl s w).2) z) ^ 2) volume ∧
       ∫ z, (Dxy p q (fun w => (V_nl s w).2) z) ^ 2 ≤ (M_nu * √C_cz) ^ 2 * ∫ z, (Dxy p q (u s) z) ^ 2) := by
    intro s hs p q hpq
    have huε_pq_eq : Dxy p q (uε s) = SQG.FinishAux.mollifyAux ϱ ε (Dxy p q (u s)) :=
      Dxy_mollifyAux_commute ϱ hε hBu p q ((hu_sm s hs).of_le (by exact_mod_cast (by omega : p + q ≤ m + 2)))
        (fun k hk w => hu_bd s hs k (by omega) w)
    have hD_uε_sm : ContDiff ℝ 1 (Dxy p q (uε s)) :=
      contDiff_Dxy p q 1 ((huε_sm s hs).of_le (WithTop.coe_le_coe.mpr le_top))
    have hD_uε_bd : ∃ B', ∀ z, |Dxy p q (uε s) z| ≤ B' ∧ ‖fderiv ℝ (Dxy p q (uε s)) z‖ ≤ B' := by
      refine ⟨2 * B_moll, fun z => ⟨?_, ?_⟩⟩
      · have h1 := abs_Dxy_le_norm_iteratedFDeriv p q ((huε_sm s hs).of_le (WithTop.coe_le_coe.mpr le_top)) z
        exact h1.trans ((huε_bd s hs (p + q) (by omega) z).trans (by linarith))
      · have h1 : ‖fderiv ℝ (Dxy p q (uε s)) z‖ ≤ |Dxy (p + 1) q (uε s) z| + |Dxy p (q + 1) (uε s) z| := by
          refine ContinuousLinearMap.opNorm_le_bound _ (add_nonneg (abs_nonneg _) (abs_nonneg _)) fun w => ?_
          have hw : w = w.1 • ((1 : ℝ), (0 : ℝ)) + w.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
          conv_lhs => rw [hw]
          simp only [map_add, map_smul, smul_eq_mul, Real.norm_eq_abs]
          have hpx : fderiv ℝ (Dxy p q (uε s)) z (1, 0) = Dxy (p + 1) q (uε s) z :=
            congr_fun (partialX_Dxy p q ((huε_sm s hs).of_le (WithTop.coe_le_coe.mpr le_top))) z
          have hpy : fderiv ℝ (Dxy p q (uε s)) z (0, 1) = Dxy p (q + 1) (uε s) z := by rw [Dxy_succ_right]; rfl
          rw [hpx, hpy]
          have hw1 : |w.1| ≤ ‖w‖ := by rw [← Real.norm_eq_abs]; exact norm_fst_le w
          have hw2 : |w.2| ≤ ‖w‖ := by rw [← Real.norm_eq_abs]; exact norm_snd_le w
          calc |w.1 * Dxy (p + 1) q (uε s) z + w.2 * Dxy p (q + 1) (uε s) z|
              ≤ |w.1| * |Dxy (p + 1) q (uε s) z| + |w.2| * |Dxy p (q + 1) (uε s) z| :=
                (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
            _ ≤ ‖w‖ * |Dxy (p + 1) q (uε s) z| + ‖w‖ * |Dxy p (q + 1) (uε s) z| :=
                add_le_add (mul_le_mul_of_nonneg_right hw1 (abs_nonneg _)) (mul_le_mul_of_nonneg_right hw2 (abs_nonneg _))
            _ = (|Dxy (p + 1) q (uε s) z| + |Dxy p (q + 1) (uε s) z|) * ‖w‖ := by ring
        have hp1 := (abs_Dxy_le_norm_iteratedFDeriv (p + 1) q ((huε_sm s hs).of_le (WithTop.coe_le_coe.mpr le_top)) z).trans
          (huε_bd s hs (p + 1 + q) (by omega) z)
        have hq1 := (abs_Dxy_le_norm_iteratedFDeriv p (q + 1) ((huε_sm s hs).of_le (WithTop.coe_le_coe.mpr le_top)) z).trans
          (huε_bd s hs (p + (q + 1)) (by omega) z)
        linarith
    have hD_u_bd : ∀ z, |Dxy p q (u s) z| ≤ B_u := fun z =>
      (abs_Dxy_le_norm_iteratedFDeriv p q ((hu_sm s hs).of_le (by exact_mod_cast (by omega : p + q ≤ m + 2))) z).trans
        (hu_bd s hs (p + q) (by omega) z)
    have hD_uε_L2 := mollifyAux_L2_le ϱ hε
      (continuous_Dxy p q ((hu_sm s hs).of_le (by exact_mod_cast (by omega : p + q ≤ m + 2))))
      hD_u_bd (hD_u_L2 s hs p q (by omega)).1
    rw [← huε_pq_eq] at hD_uε_L2
    obtain ⟨hCZ_int, hCZ_bd⟩ := hCZ d (Dxy p q (uε s)) hd hD_uε_sm hD_uε_bd hD_uε_L2.1
    have hcomm := Dxy_Kd_commute ϱ hd hBmoll_nn p q ((huε_sm s hs).of_le (WithTop.coe_le_coe.mpr le_top))
      (fun k hk w => huε_bd s hs k (by omega) w)
    have hVnl1 : ∀ z, Dxy p q (fun w => (V_nl s w).1) z = ν s * (Kd ϱ d (Dxy p q (uε s)) z).1 := fun z => by
      have hf1 : ContDiff ℝ (p + q : ℕ) (fun w => (Kd ϱ d (uε s) w).1) :=
        contDiff_fst.comp ((hKd_sm s hs).of_le (by exact_mod_cast (by omega : p + q ≤ m + 1)))
      change Dxy p q (fun w => ν s * (Kd ϱ d (uε s) w).1) z = _
      rw [congr_fun (Dxy_const_mul p q (ν s) hf1) z, congr_fun hcomm.1 z]
    have hVnl2 : ∀ z, Dxy p q (fun w => (V_nl s w).2) z = ν s * (Kd ϱ d (Dxy p q (uε s)) z).2 := fun z => by
      have hf2 : ContDiff ℝ (p + q : ℕ) (fun w => (Kd ϱ d (uε s) w).2) :=
        contDiff_snd.comp ((hKd_sm s hs).of_le (by exact_mod_cast (by omega : p + q ≤ m + 1)))
      change Dxy p q (fun w => ν s * (Kd ϱ d (uε s) w).2) z = _
      rw [congr_fun (Dxy_const_mul p q (ν s) hf2) z, congr_fun hcomm.2 z]
    have hsq_le_norm : ∀ (x : ℝ × ℝ), x.1 ^ 2 ≤ ‖x‖ ^ 2 ∧ x.2 ^ 2 ≤ ‖x‖ ^ 2 := fun x =>
      ⟨by rw [← sq_abs x.1]; exact pow_le_pow_left₀ (abs_nonneg _) (by rw [← Real.norm_eq_abs]; exact norm_fst_le x) 2,
       by rw [← sq_abs x.2]; exact pow_le_pow_left₀ (abs_nonneg _) (by rw [← Real.norm_eq_abs]; exact norm_snd_le x) 2⟩
    have hnu_sq : (ν s) ^ 2 * C_cz ≤ (M_nu * √C_cz) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hCcz_pos.le]
      have h1 : (ν s) ^ 2 ≤ M_nu ^ 2 := by rw [← sq_abs (ν s)]; exact pow_le_pow_left₀ (abs_nonneg _) (hν_bd s hs) 2
      exact mul_le_mul_of_nonneg_right h1 hCcz_pos.le
    constructor
    · have hint1 : Integrable (fun z => (Dxy p q (fun w => (V_nl s w).1) z) ^ 2) volume := by
        refine (hCZ_int.const_mul ((ν s) ^ 2)).mono'
          ((continuous_Dxy p q (contDiff_fst.comp ((hVnl_sm s hs).of_le (by exact_mod_cast (by omega : p + q ≤ m + 1))))).pow 2).aestronglyMeasurable
          (Eventually.of_forall fun z => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), hVnl1 z, mul_pow]
        exact mul_le_mul_of_nonneg_left (hsq_le_norm _).1 (sq_nonneg _)
      refine ⟨hint1, ?_⟩
      calc ∫ z, (Dxy p q (fun w => (V_nl s w).1) z) ^ 2
          ≤ ∫ z, (ν s) ^ 2 * ‖Kd ϱ d (Dxy p q (uε s)) z‖ ^ 2 :=
            integral_mono hint1 (hCZ_int.const_mul _) fun z => by rw [hVnl1 z, mul_pow]; exact mul_le_mul_of_nonneg_left (hsq_le_norm _).1 (sq_nonneg _)
        _ = (ν s) ^ 2 * ∫ z, ‖Kd ϱ d (Dxy p q (uε s)) z‖ ^ 2 := integral_const_mul _ _
        _ ≤ (ν s) ^ 2 * (C_cz * ∫ z, (Dxy p q (uε s) z) ^ 2) := mul_le_mul_of_nonneg_left hCZ_bd (sq_nonneg _)
        _ = ((ν s) ^ 2 * C_cz) * ∫ z, (Dxy p q (uε s) z) ^ 2 := by ring
        _ ≤ (M_nu * √C_cz) ^ 2 * ∫ z, (Dxy p q (u s) z) ^ 2 :=
            mul_le_mul hnu_sq hD_uε_L2.2 (integral_nonneg fun _ => sq_nonneg _) (by positivity)
    · have hint2 : Integrable (fun z => (Dxy p q (fun w => (V_nl s w).2) z) ^ 2) volume := by
        refine (hCZ_int.const_mul ((ν s) ^ 2)).mono'
          ((continuous_Dxy p q (contDiff_snd.comp ((hVnl_sm s hs).of_le (by exact_mod_cast (by omega : p + q ≤ m + 1))))).pow 2).aestronglyMeasurable
          (Eventually.of_forall fun z => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), hVnl2 z, mul_pow]
        exact mul_le_mul_of_nonneg_left (hsq_le_norm _).2 (sq_nonneg _)
      refine ⟨hint2, ?_⟩
      calc ∫ z, (Dxy p q (fun w => (V_nl s w).2) z) ^ 2
          ≤ ∫ z, (ν s) ^ 2 * ‖Kd ϱ d (Dxy p q (uε s)) z‖ ^ 2 :=
            integral_mono hint2 (hCZ_int.const_mul _) fun z => by rw [hVnl2 z, mul_pow]; exact mul_le_mul_of_nonneg_left (hsq_le_norm _).2 (sq_nonneg _)
        _ = (ν s) ^ 2 * ∫ z, ‖Kd ϱ d (Dxy p q (uε s)) z‖ ^ 2 := integral_const_mul _ _
        _ ≤ (ν s) ^ 2 * (C_cz * ∫ z, (Dxy p q (uε s) z) ^ 2) := mul_le_mul_of_nonneg_left hCZ_bd (sq_nonneg _)
        _ = ((ν s) ^ 2 * C_cz) * ∫ z, (Dxy p q (uε s) z) ^ 2 := by ring
        _ ≤ (M_nu * √C_cz) ^ 2 * ∫ z, (Dxy p q (u s) z) ^ 2 :=
            mul_le_mul hnu_sq hD_uε_L2.2 (integral_nonneg fun _ => sq_nonneg _) (by positivity)
  -- Step 3: Apply `bs_E_ij_id` to EACH `(i, j)` with `i + j ≤ m`!
  let w_i := bsWi F t0
  let E_ij := bsEij F t0 u
  let R_ij := bsRij M F t0 V_bg V_nl W_e F_src u
  have hE_ij_id : ∀ i j, i + j ≤ m →
      ContinuousOn (E_ij i j) (Icc t₁ t₂) ∧
      ∀ t ∈ Icc t₁ t₂, IntervalIntegrable (R_ij i j) volume t t₂ ∧ E_ij i j t₂ - E_ij i j t = ∫ s in t..t₂, R_ij i j s :=
    fun i j hij => bs_E_ij_id ϱ hCcz_pos hold ht0_pos ht0_le ht1_nn ht12 ht2_le
      hMbS hMVbg hMnu hMWe hMFsrc hBu hMu hBKd_nn hbS_bd
      hVbg_sm hVbg_bd hVnl_sm hVnl_bd hVtot_sm hVtot_jcont hVtot_bd
      hWe_sm hWe_bd hFsrc_sm hFsrc_bd hFsrc_Hm hu_sm hu_bd hchi_c
      hD_u_c hWe_Vnl_c hg_c hut_sm hut_Dcont hDut_eq (fun s hs z => by simpa only [add_assoc] using hpde s hs z) hD_u_L2 hD_Vnl_L2 hij
  -- Step 4: Continuity of `N` on `Icc t₁ t₂`!
  have hC0_c : ContinuousOn (SQG.FinishAux.weightC0 lv F t0) (Icc t₁ t₂) :=
    (weightC0_continuousOn hold ht0_mem).mono hsub12
  have hN_cont : ContinuousOn N (Icc t₁ t₂) := by
    refine ContinuousOn.sqrt ?_
    have hsq_eq : (fun s => scalarEnergySq lv F t0 m s (u s)) =
        fun s => ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m + 1 - i),
          (SQG.FinishAux.weightC0 lv F t0 s ^ j) ^ 2 * E_ij i j s := by
      funext s; dsimp only [scalarEnergySq, E_ij, w_i, bsEij, bsWi]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [hsq_eq]
    refine continuousOn_sum _ fun i hi => continuousOn_sum _ fun j hj => ?_
    have hij : i + j ≤ m := by have := Finset.mem_range.mp hi; have := Finset.mem_range.mp hj; omega
    exact ((hC0_c.pow j).pow 2).mul (hE_ij_id i j hij).1
  -- Step 5: Pointwise energy bound on `C₀(s)^{2j} * (-R_ij i j s)` for every `i + j ≤ m` and `s ∈ Icc t₁ t₂`!
  let F_per : ℝ → ℝ := fun s =>
    (a_per * (M_bS * ((lv.Q ^ (610 : ℝ))⁻¹ * lv.L ^ 2) + lv.Q ^ (610 : ℝ) * (M_Vbg + M_nu * M_We))) * N s +
    (β_per * M_nu * (lv.L * exp (|K.C| * lv.l)) * W_inv ^ 2) * (N s) ^ 2 +
    lv.L * M_Fsrc
  have hF_per_cont : ContinuousOn F_per (Icc t₁ t₂) :=
    ((continuousOn_const.mul hN_cont).add (continuousOn_const.mul (hN_cont.pow 2))).add continuousOn_const
  have hF_per_nn : ∀ s ∈ Icc t₁ t₂, 0 ≤ F_per s := fun s _ => by
    have hN_nn := scalarEnergy_nonneg lv F t0 m s (u s)
    dsimp only [F_per, a_per, β_per, K_bin]; positivity
  have hR_bound : ∀ i j, i + j ≤ m → ∀ s ∈ Icc t₁ t₂,
      (SQG.FinishAux.weightC0 lv F t0 s ^ j) ^ 2 * (-(R_ij i j s)) ≤ 2 * N s * F_per s :=
    fun i j hij s hs => bs_R_bound ϱ hm4 hCcz_pos hCK_pos hCsob_pos
      (fun {d B M} hd hB hM {v} hv hbd hH2 z => hKd_Linf hd hB hM hv hbd hH2 z)
      (fun f M hM hH2 z => hSob_Linf M f hM hH2.1 hH2.2 z)
      hold hQ1 hL1 hl0 hL2_Q610 ht0_pos ht0_le ht1_nn ht2_le hd2 hε
      hMbS hMVbg hMnu hMWe hMFsrc hBu hMu hBmoll_nn hbS_bd hν_bd
      hVbg_sm hVbg_bd hWe_sm hWe_bd hFsrc_sm hFsrc_Hm hu_sm hu_c0 hu_bd hu_Hm1
      huε_sm huε_bd hKd_sm hVnl_sm hD_u_L2 hD_Vnl_L2 hij hs
  -- Step 6: Monotone `C₀(s)^{2j}` trick + sum over `i + j ≤ m` + `sqrt_integral_gronwall_le`!
  have hsq_ineq : ∀ t ∈ Icc t₁ t₂,
      (N t) ^ 2 ≤ (N t₂) ^ 2 + 2 * ∫ s in t..t₂, N s * (a_m * N s + β_m * (N s) ^ 2 + ε_m) := by
    intro t ht
    -- Per-(i, j) monotone-weight integral inequality!
    have hterm_ineq : ∀ i ∈ Finset.range (m + 1), ∀ j ∈ Finset.range (m + 1 - i),
        (SQG.FinishAux.weightC0 lv F t0 t ^ j) ^ 2 * E_ij i j t ≤
          (SQG.FinishAux.weightC0 lv F t0 t₂ ^ j) ^ 2 * E_ij i j t₂ +
          ∫ s in t..t₂, 2 * N s * F_per s := by
      intro i hi j hj
      have hij : i + j ≤ m := by have := Finset.mem_range.mp hi; have := Finset.mem_range.mp hj; omega
      have hC0_mono := (SQG.FinishAux.weightC0_props hold hQ1 ht0_mem).2.1
      have hC0_pos := fun s (hs : s ∈ Icc t₁ t₂) => ((SQG.FinishAux.weightC0_props hold hQ1 ht0_mem).1 s (hsub12 hs)).1
      have hC0_t_le_t2 : (SQG.FinishAux.weightC0 lv F t0 t ^ j) ^ 2 ≤ (SQG.FinishAux.weightC0 lv F t0 t₂ ^ j) ^ 2 :=
        pow_le_pow_left₀ (pow_nonneg (hC0_pos t ht).le j)
          (pow_le_pow_left₀ (hC0_pos t ht).le (hC0_mono (hsub12 ht) (hsub12 ⟨ht12.le, le_rfl⟩) ht.2) j) 2
      have hE_t2_nn : 0 ≤ E_ij i j t₂ := by
        dsimp only [E_ij, bsEij, bsWi]
        exact mul_nonneg (mul_nonneg (inv_nonneg.mpr (sq_nonneg _)) (sq_nonneg _)) (integral_nonneg fun _ => sq_nonneg _)
      obtain ⟨hR_ii, hE_eq⟩ := (hE_ij_id i j hij).2 t ht
      have hpt_le : ∀ s ∈ Icc t t₂, (SQG.FinishAux.weightC0 lv F t0 t ^ j) ^ 2 * (-(R_ij i j s)) ≤ 2 * N s * F_per s := by
        intro s hs
        have hs12 : s ∈ Icc t₁ t₂ := ⟨ht.1.trans hs.1, hs.2⟩
        have hCs_pos : 0 < (SQG.FinishAux.weightC0 lv F t0 s ^ j) ^ 2 := sq_pos_of_pos (pow_pos (hC0_pos s hs12) j)
        have hCt_le_Cs : (SQG.FinishAux.weightC0 lv F t0 t ^ j) ^ 2 ≤ (SQG.FinishAux.weightC0 lv F t0 s ^ j) ^ 2 :=
          pow_le_pow_left₀ (pow_nonneg (hC0_pos t ht).le j)
            (pow_le_pow_left₀ (hC0_pos t ht).le (hC0_mono (hsub12 ht) (hsub12 hs12) hs.1) j) 2
        have hrat_le : (SQG.FinishAux.weightC0 lv F t0 t ^ j) ^ 2 / (SQG.FinishAux.weightC0 lv F t0 s ^ j) ^ 2 ≤ 1 :=
          (div_le_one hCs_pos).mpr hCt_le_Cs
        have hrat_nn : 0 ≤ (SQG.FinishAux.weightC0 lv F t0 t ^ j) ^ 2 / (SQG.FinishAux.weightC0 lv F t0 s ^ j) ^ 2 :=
          div_nonneg (sq_nonneg _) hCs_pos.le
        have hrew : (SQG.FinishAux.weightC0 lv F t0 t ^ j) ^ 2 * (-(R_ij i j s)) =
            ((SQG.FinishAux.weightC0 lv F t0 t ^ j) ^ 2 / (SQG.FinishAux.weightC0 lv F t0 s ^ j) ^ 2) *
              ((SQG.FinishAux.weightC0 lv F t0 s ^ j) ^ 2 * (-(R_ij i j s))) := by
          rw [div_mul_eq_mul_div, mul_comm ((SQG.FinishAux.weightC0 lv F t0 s ^ j) ^ 2), ← mul_assoc,
            mul_div_cancel_right₀ _ hCs_pos.ne']
        rw [hrew]
        have hU_nn : 0 ≤ 2 * N s * F_per s := mul_nonneg (mul_nonneg two_pos.le (scalarEnergy_nonneg _ _ _ _ _ _)) (hF_per_nn s hs12)
        calc ((SQG.FinishAux.weightC0 lv F t0 t ^ j) ^ 2 / (SQG.FinishAux.weightC0 lv F t0 s ^ j) ^ 2) *
              ((SQG.FinishAux.weightC0 lv F t0 s ^ j) ^ 2 * (-(R_ij i j s)))
            ≤ ((SQG.FinishAux.weightC0 lv F t0 t ^ j) ^ 2 / (SQG.FinishAux.weightC0 lv F t0 s ^ j) ^ 2) * (2 * N s * F_per s) :=
              mul_le_mul_of_nonneg_left (hR_bound i j hij s hs12) hrat_nn
          _ ≤ 1 * (2 * N s * F_per s) := mul_le_mul_of_nonneg_right hrat_le hU_nn
          _ = 2 * N s * F_per s := one_mul _
      have hU_ii : IntervalIntegrable (fun s => 2 * N s * F_per s) volume t t₂ :=
        (((continuousOn_const.mul hN_cont).mul hF_per_cont).mono (Icc_subset_Icc_left ht.1)).intervalIntegrable_of_Icc ht.2
      have hint_le : (SQG.FinishAux.weightC0 lv F t0 t ^ j) ^ 2 * (E_ij i j t - E_ij i j t₂) ≤
          ∫ s in t..t₂, 2 * N s * F_per s := by
        have heq1 : E_ij i j t - E_ij i j t₂ = ∫ s in t..t₂, (-(R_ij i j s)) := by
          rw [intervalIntegral.integral_neg]; linarith
        rw [heq1, ← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_mono_on ht.2 ((hR_ii.neg).const_mul _) hU_ii hpt_le
      nlinarith [mul_le_mul_of_nonneg_right hC0_t_le_t2 hE_t2_nn]
    -- Sum `hterm_ineq` over all `i ∈ range (m + 1), j ∈ range (m + 1 - i)` (at most `(m + 1)^2 = K_pair` terms!)
    have hsum_le : scalarEnergySq lv F t0 m t (u t) ≤ scalarEnergySq lv F t0 m t₂ (u t₂) +
        K_pair * ∫ s in t..t₂, 2 * N s * F_per s := by
      have hsq_eq : ∀ τ, scalarEnergySq lv F t0 m τ (u τ) =
          ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m + 1 - i),
            (SQG.FinishAux.weightC0 lv F t0 τ ^ j) ^ 2 * E_ij i j τ := fun τ => by
        dsimp only [scalarEnergySq, E_ij, w_i, bsEij, bsWi]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      rw [hsq_eq t, hsq_eq t₂]
      have h1 := Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => hterm_ineq i hi j hj
      simp_rw [Finset.sum_add_distrib] at h1
      refine h1.trans (add_le_add le_rfl ?_)
      have hI_nn : 0 ≤ ∫ s in t..t₂, 2 * N s * F_per s :=
        intervalIntegral.integral_nonneg ht.2 fun s hs =>
          mul_nonneg (mul_nonneg two_pos.le (scalarEnergy_nonneg _ _ _ _ _ _)) (hF_per_nn s ⟨ht.1.trans hs.1, hs.2⟩)
      calc ∑ i ∈ Finset.range (m + 1), ∑ _j ∈ Finset.range (m + 1 - i), ∫ s in t..t₂, 2 * N s * F_per s
          ≤ ∑ _i ∈ Finset.range (m + 1), ∑ _j ∈ Finset.range (m + 1), ∫ s in t..t₂, 2 * N s * F_per s :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) (fun _ _ _ => hI_nn)
        _ = K_pair * ∫ s in t..t₂, 2 * N s * F_per s := by
            simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, K_pair]; push_cast; ring
    rw [scalarEnergy_sq, scalarEnergy_sq]
    refine hsum_le.trans (add_le_add le_rfl (le_of_eq ?_))
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ => ?_
    dsimp only [F_per, a_m, β_m, ε_m, C_a, C_β, C_ε]; ring
  -- Step 7: Apply `sqrt_integral_gronwall_le`!
  refine ⟨hN_cont, sqrt_integral_gronwall_le ht12.le (scalarEnergy_nonneg _ _ _ _ _ _)
    hN_cont (fun s _ => scalarEnergy_nonneg _ _ _ _ _ _)
    (((continuousOn_const.mul hN_cont).add (continuousOn_const.mul (hN_cont.pow 2))).add continuousOn_const)
    (fun s _ => by
      have hN_nn := scalarEnergy_nonneg lv F t0 m s (u s)
      dsimp only [a_m, β_m, ε_m, C_a, C_β, C_ε, K_pair, a_per, β_per, K_bin]; positivity)
    hsq_ineq⟩

/-- **Subinterval extension of `BackScalarCore.backward_riccati_bootstrap`** to ANY `[t₁, t0] ⊆ [0, t0]`:
if `N` is continuous nonneg on `[t₁, t0]` with `N t0 ≤ δT` and satisfies the Riccati inequality on
`[t₁, t0]`, and `(δT + t0 * (β * R² + ε)) * exp (∫_0^{t0} a) < R`, then `∀ t ∈ Icc t₁ t0, N t ≤ R`! -/
theorem backward_riccati_bootstrap_on {t0 t₁ δT β ε R : ℝ}
    (ht1_nn : 0 ≤ t₁) (ht1_le : t₁ ≤ t0) (hβ : 0 ≤ β) (hε : 0 ≤ ε) (hR : 0 < R)
    {N a : ℝ → ℝ}
    (hN_cont : ContinuousOn N (Icc t₁ t0)) (hN_nn : ∀ t ∈ Icc t₁ t0, 0 ≤ N t)
    (ha_cont : ContinuousOn a (Icc 0 t0)) (ha_nn : ∀ t ∈ Icc 0 t0, 0 ≤ a t)
    (hN_term : N t0 ≤ δT)
    (hric : ∀ t ∈ Icc t₁ t0, N t ≤ N t0 + ∫ u in t..t0, (a u * N u + β * N u ^ 2 + ε))
    (hboot : (δT + t0 * (β * R ^ 2 + ε)) * exp (∫ u in (0 : ℝ)..t0, a u) < R) :
    ∀ t ∈ Icc t₁ t0, N t ≤ R := by
  let Ntilde : ℝ → ℝ := fun t => if t ≤ t₁ then N t₁ else N t
  have ht0_nn : 0 ≤ t0 := ht1_nn.trans ht1_le
  have hNt_cont : ContinuousOn Ntilde (Icc 0 t0) := by
    have hL : ContinuousOn Ntilde (Icc 0 t₁) :=
      (continuousOn_const (c := N t₁)).congr fun t ht => by simp [Ntilde, ht.2]
    have hR' : ContinuousOn Ntilde (Icc t₁ t0) :=
      hN_cont.congr fun t ht => by
        dsimp [Ntilde]; by_cases hle : t ≤ t₁
        · simp only [hle, ite_true]; rw [le_antisymm hle ht.1]
        · simp only [hle, ite_false]
    have hunion : Icc 0 t₁ ∪ Icc t₁ t0 = Icc 0 t0 := Icc_union_Icc_eq_Icc ht1_nn ht1_le
    rw [← hunion]
    exact hL.union_of_isClosed hR' isClosed_Icc isClosed_Icc
  have hNt_nn : ∀ t ∈ Icc 0 t0, 0 ≤ Ntilde t := fun t ht => by
    dsimp [Ntilde]; split_ifs with hle
    · exact hN_nn t₁ ⟨le_rfl, ht1_le⟩
    · exact hN_nn t ⟨le_of_not_ge hle, ht.2⟩
  have hNt_term : Ntilde t0 ≤ δT := by
    dsimp [Ntilde]; split_ifs with hle
    · rw [le_antisymm ht1_le hle]; exact hN_term
    · exact hN_term
  have hNt_ric : ∀ t ∈ Icc 0 t0, Ntilde t ≤ Ntilde t0 + ∫ u in t..t0, (a u * Ntilde u + β * Ntilde u ^ 2 + ε) := by
    intro t ht
    have hNt_eq_R : ∀ u ∈ Icc t₁ t0, Ntilde u = N u := fun u hu => by
      dsimp [Ntilde]; split_ifs with hle
      · rw [le_antisymm hle hu.1]
      · rfl
    have hNt_t0 : Ntilde t0 = N t0 := hNt_eq_R t0 ⟨ht1_le, le_rfl⟩
    rw [hNt_t0]
    have hI_cont : ContinuousOn (fun u => a u * Ntilde u + β * Ntilde u ^ 2 + ε) (Icc 0 t0) :=
      ((ha_cont.mul hNt_cont).add (continuousOn_const.mul (hNt_cont.pow 2))).add continuousOn_const
    by_cases hle : t ≤ t₁
    · simp only [Ntilde, hle, ite_true]
      have h1 := hric t₁ ⟨le_rfl, ht1_le⟩
      have hcongr : ∫ u in t₁..t0, (a u * N u + β * N u ^ 2 + ε) =
          ∫ u in t₁..t0, (a u * Ntilde u + β * Ntilde u ^ 2 + ε) :=
        intervalIntegral.integral_congr fun u hu => by
          rw [Set.uIcc_of_le ht1_le] at hu; rw [hNt_eq_R u hu]
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        ((hI_cont.mono (Icc_subset_Icc ht.1 ht1_le)).intervalIntegrable_of_Icc (μ := volume) hle)
        ((hI_cont.mono (Icc_subset_Icc_left ht1_nn)).intervalIntegrable_of_Icc (μ := volume) ht1_le)
      have hnn : 0 ≤ ∫ u in t..t₁, (a u * Ntilde u + β * Ntilde u ^ 2 + ε) :=
        intervalIntegral.integral_nonneg hle fun u hu => by
          have hu0 : u ∈ Icc 0 t0 := ⟨ht.1.trans hu.1, hu.2.trans ht1_le⟩
          have h1' : 0 ≤ a u * Ntilde u := mul_nonneg (ha_nn u hu0) (hNt_nn u hu0)
          have h2' : 0 ≤ β * Ntilde u ^ 2 := mul_nonneg hβ (sq_nonneg _)
          linarith
      linarith
    · have hgt : t₁ < t := lt_of_not_ge hle
      have hNt_t : Ntilde t = N t := hNt_eq_R t ⟨hgt.le, ht.2⟩
      rw [hNt_t]
      have hcongr : ∫ u in t..t0, (a u * N u + β * N u ^ 2 + ε) =
          ∫ u in t..t0, (a u * Ntilde u + β * Ntilde u ^ 2 + ε) :=
        intervalIntegral.integral_congr fun u hu => by
          rw [Set.uIcc_of_le ht.2] at hu; rw [hNt_eq_R u ⟨hgt.le.trans hu.1, hu.2⟩]
      rw [← hcongr]
      exact hric t ⟨hgt.le, ht.2⟩
  have hres := SQG.FinishAux.backward_riccati_bootstrap ht0_nn hβ hε hR hNt_cont hNt_nn ha_cont ha_nn hNt_term hNt_ric hboot
  intro t ht
  have h1 := hres t ⟨ht1_nn.trans ht.1, ht.2⟩
  dsimp [Ntilde] at h1
  split_ifs at h1 with hle
  · rw [le_antisymm hle ht.1]; exact h1
  · exact h1

end SQG.BackScalar
