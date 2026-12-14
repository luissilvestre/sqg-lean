/-
Helper file for `Sqg/Strip/Wave.lean` (Batch 4b, Lemma 8.1 `SQG.series` and `SQG.series_torus`):
Complete assembly of the asymptotic wave series `Z^a = ∑_{j=1}^n r^j Z_j` for both the strip shear
(`GoodShear`) and the square-torus family (`SquareFam`):

- Section 1: `HmLe_of_CmLe` and `HmLe_congr_on_E` (converting `C^m` bounds on `ℝ × P.E` for
  `2π`-periodic functions into `H^m` bounds over one period `cylMeasure 1 P` via 1D IBP + AM-GM);
- Section 2: Shared `modeFun` / `Z1` / Fourier-coefficient / `PerX` / inductive-bound helpers
  (including the shared `wave_eigen_core` identity for both strip and torus);
- Section 3: `series_strip_core` (Lemma `l:series` in the strip, `sqg.tex` l.1533–1577);
- Section 4: `series_torus_core` (Lemma `l:series` on the square torus).
-/
import Sqg.Strip.Wave.TorusTaylor

open Real Set MeasureTheory Filter
open scoped ContDiff Topology ENNReal

noncomputable section

namespace SQG.WaveSeries

open SQG.WaveMode
open SQG.WaveTaylor
open SQG.WaveStripTaylor
open SQG.WaveStripMultiOp
open SQG.WaveStripForcing
open SQG.WaveTorusVel
open SQG.WaveTorusTaylor

/-! ### Section 1: `HmLe_of_CmLe` via 1D integration by parts and AM-GM -/

/-- Congruence for `HmLe 1 P m` when two functions agree on `univ ×ˢ P.E`. -/
lemma HmLe_congr_on_E {P : Profile} (hlo : 0 < P.lo) {m : ℕ} {f g : ℝ × ℝ → ℝ} {C : ℝ}
    (heq : ∀ q : ℝ × ℝ, q.2 ∈ P.E → f q = g q) (hf : HmLe 1 P m f C) :
    HmLe 1 P m g C := by
  have hmeasE : MeasurableSet P.E := WaveCosine.measurableSet_profile_E hlo
  have hae : f =ᵐ[cylMeasure 1 P] g := by
    unfold cylMeasure
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod hmeasE)] with q hq
    exact heq q hq.2
  refine ⟨hf.1.congr hae, ?_⟩
  have hwk : ∀ i j, weakL2 1 P i j g = weakL2 1 P i j f := fun i j => by
    unfold weakL2
    refine iSup_congr fun ψ => ?_
    congr 2
    exact integral_congr_ae (hae.symm.mono fun q hq => by simp only [hq])
  have hsq : hmSq 1 P m m g = hmSq 1 P m m f := by
    unfold hmSq
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hwk i j]
  rw [hsq]
  exact hf.2

/-- Total volume of `cylMeasure 1 P` equals `ENNReal.ofReal (4 * π * (P.hi - P.lo))`. -/
private lemma cylMeasure_one_univ {P : Profile} (hlo : 0 < P.lo) (hlt : P.lo < P.hi) :
    cylMeasure 1 P univ = ENNReal.ofReal (4 * π * (P.hi - P.lo)) := by
  unfold cylMeasure
  rw [← Set.univ_prod_univ, Measure.prod_prod, Measure.restrict_apply_univ,
    Measure.restrict_apply_univ, mul_one, Real.volume_Ioc, sub_zero]
  have hE : volume P.E = ENNReal.ofReal (2 * (P.hi - P.lo)) := by
    rw [WaveCosine.profile_E_eq_union hlo, measure_union]
    · rw [Real.volume_Icc, Real.volume_Icc, ← ENNReal.ofReal_add (by linarith) (by linarith)]
      congr 1; ring
    · rw [Set.disjoint_left]
      intro y h1 h2; linarith [h1.2, h2.1]
    · exact measurableSet_Icc
  rw [hE, ← ENNReal.ofReal_mul (by positivity)]
  congr 1; ring

/-- Directional derivative `iteratedFDeriv ℝ k g q v`. -/
private def dirDeriv (k : ℕ) (v : Fin k → ℝ × ℝ) (g : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  iteratedFDeriv ℝ k g q v

private lemma contDiffAt_dirDeriv {k m : ℕ} (v : Fin k → ℝ × ℝ) {g : ℝ × ℝ → ℝ} {q : ℝ × ℝ}
    (hg : ContDiffAt ℝ m g q) (hkm : k ≤ m) :
    ContDiffAt ℝ (m - k : ℕ) (dirDeriv k v g) q := by
  have h1 : ContDiffAt ℝ (m - k : ℕ) (iteratedFDeriv ℝ k g) q :=
    hg.iteratedFDeriv_right (by exact_mod_cast (Nat.sub_add_cancel hkm).le)
  exact ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => ℝ × ℝ) ℝ v).contDiff.contDiffAt).comp q h1

private lemma hasDerivAt_dirDeriv_x {k m : ℕ} (v : Fin k → ℝ × ℝ) {g : ℝ × ℝ → ℝ} {x y : ℝ}
    (hg : ContDiffAt ℝ m g (x, y)) (hkm : k + 1 ≤ m) :
    HasDerivAt (fun t => dirDeriv k v g (t, y))
      (dirDeriv (k + 1) (Fin.cons (α := fun _ => ℝ × ℝ) (1, 0) v) g (x, y)) x := by
  have hcd : ContDiffAt ℝ 1 (iteratedFDeriv ℝ k g) (x, y) := by
    have h1 : ContDiffAt ℝ (m - k : ℕ) (iteratedFDeriv ℝ k g) (x, y) :=
      hg.iteratedFDeriv_right (by exact_mod_cast (Nat.sub_add_cancel (by omega : k ≤ m)).le)
    exact h1.of_le (by exact_mod_cast (show 1 ≤ m - k by omega))
  have hdf : HasFDerivAt (iteratedFDeriv ℝ k g) (fderiv ℝ (iteratedFDeriv ℝ k g) (x, y)) (x, y) :=
    (hcd.differentiableAt (by simp)).hasFDerivAt
  have hpair : HasDerivAt (fun t : ℝ => (t, y)) (1, 0) x := (hasDerivAt_id x).prodMk (hasDerivAt_const x y)
  have hcomp := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => ℝ × ℝ) ℝ v).hasFDerivAt.comp (x, y) hdf
  have hder := hcomp.comp_hasDerivAt x hpair
  have hder_eq : dirDeriv (k + 1) (Fin.cons (α := fun _ => ℝ × ℝ) (1, 0) v) g (x, y) =
      ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => ℝ × ℝ) ℝ v).comp
        (fderiv ℝ (iteratedFDeriv ℝ k g) (x, y))) (1, 0) := by
    unfold dirDeriv
    rw [iteratedFDeriv_succ_apply_left]
    simp only [ContinuousLinearMap.comp_apply, ContinuousMultilinearMap.apply_apply,
      Fin.cons_zero, Fin.tail_cons]
  rw [hder_eq]
  exact hder

private lemma hasDerivAt_dirDeriv_y {k m : ℕ} (v : Fin k → ℝ × ℝ) {g : ℝ × ℝ → ℝ} {x y : ℝ}
    (hg : ContDiffAt ℝ m g (x, y)) (hkm : k + 1 ≤ m) :
    HasDerivAt (fun t => dirDeriv k v g (x, t))
      (dirDeriv (k + 1) (Fin.cons (α := fun _ => ℝ × ℝ) (0, 1) v) g (x, y)) y := by
  have hcd : ContDiffAt ℝ 1 (iteratedFDeriv ℝ k g) (x, y) := by
    have h1 : ContDiffAt ℝ (m - k : ℕ) (iteratedFDeriv ℝ k g) (x, y) :=
      hg.iteratedFDeriv_right (by exact_mod_cast (Nat.sub_add_cancel (by omega : k ≤ m)).le)
    exact h1.of_le (by exact_mod_cast (show 1 ≤ m - k by omega))
  have hdf : HasFDerivAt (iteratedFDeriv ℝ k g) (fderiv ℝ (iteratedFDeriv ℝ k g) (x, y)) (x, y) :=
    (hcd.differentiableAt (by simp)).hasFDerivAt
  have hpair : HasDerivAt (fun t : ℝ => (x, t)) (0, 1) y := (hasDerivAt_const y x).prodMk (hasDerivAt_id y)
  have hcomp := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => ℝ × ℝ) ℝ v).hasFDerivAt.comp (x, y) hdf
  have hder := hcomp.comp_hasDerivAt y hpair
  have hder_eq : dirDeriv (k + 1) (Fin.cons (α := fun _ => ℝ × ℝ) (0, 1) v) g (x, y) =
      ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => ℝ × ℝ) ℝ v).comp
        (fderiv ℝ (iteratedFDeriv ℝ k g) (x, y))) (0, 1) := by
    unfold dirDeriv
    rw [iteratedFDeriv_succ_apply_left]
    simp only [ContinuousLinearMap.comp_apply, ContinuousMultilinearMap.apply_apply,
      Fin.cons_zero, Fin.tail_cons]
  rw [hder_eq]
  exact hder

private lemma hasDerivAt_dxy_x (i j : ℕ) {ψ : ℝ × ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (x y : ℝ) :
    HasDerivAt (fun t => dxy i j ψ (t, y)) (dxy (i + 1) j ψ (x, y)) x := by
  have h := hasDerivAt_dirDeriv_x (k := i + j) (m := i + j + 1)
    (fun l : Fin (i + j) => if (l : ℕ) < i then (1, 0) else (0, 1))
    ((hψ.of_le (by simp)).contDiffAt) le_rfl (x := x) (y := y)
  have heq : dxy (i + 1) j ψ (x, y) =
      dirDeriv (i + j + 1) (Fin.cons (α := fun _ => ℝ × ℝ) (1, 0)
        (fun l : Fin (i + j) => if (l : ℕ) < i then (1, 0) else (0, 1))) ψ (x, y) := by
    dsimp only [dxy, dirDeriv]
    have hcast : ∀ (n₁ n₂ : ℕ) (hn : n₁ = n₂) (v₁ : Fin n₁ → ℝ × ℝ) (v₂ : Fin n₂ → ℝ × ℝ),
        (∀ (l : Fin n₁), v₁ l = v₂ ⟨l.1, hn ▸ l.2⟩) →
        iteratedFDeriv ℝ n₁ ψ (x, y) v₁ = iteratedFDeriv ℝ n₂ ψ (x, y) v₂ := by
      rintro n _ rfl v₁ v₂ hv
      congr 1; funext l; exact hv l
    refine hcast (i + 1 + j) (i + j + 1) (by omega) _ _ fun l => ?_
    rcases l with ⟨l, hl⟩
    cases l with
    | zero => simp
    | succ l =>
      have hiff : l + 1 < i + 1 ↔ l < i := by omega
      change (if l + 1 < i + 1 then ((1 : ℝ), (0 : ℝ)) else (0, 1)) =
        Fin.cons (α := fun _ => ℝ × ℝ) (1, 0) (fun l : Fin (i + j) => if (l : ℕ) < i then (1, 0) else (0, 1))
          (Fin.succ ⟨l, by omega⟩)
      rw [Fin.cons_succ]
      simp [hiff]
  rw [heq]
  exact h

private lemma hasDerivAt_dxy_zero_y (j : ℕ) {ψ : ℝ × ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (x y : ℝ) :
    HasDerivAt (fun t => dxy 0 j ψ (x, t)) (dxy 0 (j + 1) ψ (x, y)) y := by
  have h := hasDerivAt_dirDeriv_y (k := 0 + j) (m := 0 + j + 1)
    (fun l : Fin (0 + j) => if (l : ℕ) < 0 then (1, 0) else (0, 1))
    ((hψ.of_le (by simp)).contDiffAt) le_rfl (x := x) (y := y)
  have heq : dxy 0 (j + 1) ψ (x, y) =
      dirDeriv (0 + j + 1) (Fin.cons (α := fun _ => ℝ × ℝ) (0, 1)
        (fun l : Fin (0 + j) => if (l : ℕ) < 0 then (1, 0) else (0, 1))) ψ (x, y) := by
    dsimp only [dxy, dirDeriv]
    have hcast : ∀ (n₁ n₂ : ℕ) (hn : n₁ = n₂) (v₁ : Fin n₁ → ℝ × ℝ) (v₂ : Fin n₂ → ℝ × ℝ),
        (∀ (l : Fin n₁), v₁ l = v₂ ⟨l.1, hn ▸ l.2⟩) →
        iteratedFDeriv ℝ n₁ ψ (x, y) v₁ = iteratedFDeriv ℝ n₂ ψ (x, y) v₂ := by
      rintro n _ rfl v₁ v₂ hv
      congr 1; funext l; exact hv l
    refine hcast (0 + (j + 1)) (0 + j + 1) (by omega) _ _ fun l => ?_
    rcases l with ⟨l, hl⟩
    cases l with
    | zero => simp
    | succ l =>
      change (if l + 1 < 0 then ((1 : ℝ), (0 : ℝ)) else (0, 1)) =
        Fin.cons (α := fun _ => ℝ × ℝ) (0, 1) (fun l : Fin (0 + j) => if (l : ℕ) < 0 then (1, 0) else (0, 1))
          (Fin.succ ⟨l, by omega⟩)
      rw [Fin.cons_succ]
      simp
  rw [heq]
  exact h

private lemma perX_one_dirDeriv {k : ℕ} (v : Fin k → ℝ × ℝ) {g : ℝ × ℝ → ℝ}
    {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hg_per : ∀ q ∈ U, g (q.1 + 2 * π * 1, q.2) = g q)
    {q : ℝ × ℝ} (hq : q ∈ U) :
    dirDeriv k v g (q.1 + 2 * π * 1, q.2) = dirDeriv k v g q := by
  unfold dirDeriv
  have hT : ∀ p : ℝ × ℝ, (p.1 + 2 * π * 1, p.2) = p + (2 * π * 1, 0) := fun p => by
    ext <;> simp
  have hev : (fun p : ℝ × ℝ => g (p + ((2 * π * 1 : ℝ), (0 : ℝ)))) =ᶠ[𝓝 q] g := by
    filter_upwards [hU.mem_nhds hq] with p hp
    rw [← hT p, hg_per p hp]
  have h1 := iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := g) k ((2 * π * 1 : ℝ), (0 : ℝ)) q
  rw [hT q, ← h1]
  exact congrArg (fun M => M v) (hev.iteratedFDeriv ℝ k).eq_of_nhds

private lemma perX_one_dxy {i j : ℕ} {ψ : ℝ × ℝ → ℝ} (hper : PerX 1 ψ) :
    PerX 1 (dxy i j ψ) := fun _ =>
  perX_one_dirDeriv (v := fun l : Fin (i + j) => if (l : ℕ) < i then (1, 0) else (0, 1))
    (U := univ) isOpen_univ (fun p _ => hper p) trivial

/-- Converting `CmLe P m f M` (with `PerX 1 f` on `P.E`) into `HmLe 1 P m f C`. -/
theorem HmLe_of_CmLe {P : Profile} (hlo : 0 < P.lo) (hlt : P.lo < P.hi)
    {m : ℕ} {f : ℝ × ℝ → ℝ} {M C : ℝ} (hM : 0 ≤ M)
    (hf : CmLe P m f M)
    (hf_per : ∀ q : ℝ × ℝ, q.2 ∈ P.E → f (q.1 + 2 * π * 1, q.2) = f q)
    (hC : ((m + 1 : ℝ) * √(4 * π * (P.hi - P.lo))) * M ≤ C) :
    HmLe 1 P m f C := by
  have hmeasE : MeasurableSet P.E := WaveCosine.measurableSet_profile_E hlo
  set V : ℝ := 4 * π * (P.hi - P.lo)
  have hV_pos : 0 < V := mul_pos (mul_pos (by norm_num) pi_pos) (by linarith)
  have hcyl_univ : cylMeasure 1 P univ = ENNReal.ofReal V := cylMeasure_one_univ hlo hlt
  have hfin : IsFiniteMeasure (cylMeasure 1 P) := ⟨by rw [hcyl_univ]; exact ENNReal.ofReal_lt_top⟩
  have hCyl_real : (cylMeasure 1 P).real univ = V := by
    rw [Measure.real, hcyl_univ, ENNReal.toReal_ofReal hV_pos.le]
  have hf_int : Integrable f (cylMeasure 1 P) := by
    refine (integrable_const M).mono' ?_ ?_
    · have hmeas : AEStronglyMeasurable f (volume.restrict ((univ : Set ℝ) ×ˢ P.E)) :=
        hf.1.continuousOn.aestronglyMeasurable (MeasurableSet.univ.prod hmeasE)
      have hle : cylMeasure 1 P ≤ volume.restrict ((univ : Set ℝ) ×ˢ P.E) := by
        unfold cylMeasure
        rw [Measure.prod_restrict]
        exact Measure.restrict_mono (Set.prod_mono (subset_univ _) subset_rfl) le_rfl
      exact hmeas.mono_measure hle
    · unfold cylMeasure
      rw [Measure.prod_restrict]
      filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod hmeasE)] with q hq
      have h0 := hf.2 0 (Nat.zero_le m) q ⟨trivial, hq.2⟩
      rwa [norm_iteratedFDerivWithin_zero] at h0
  -- Bound each `weakL2 1 P i j f` for `i + j ≤ m`
  have hweak_le : ∀ i j : ℕ, i + j ≤ m → weakL2 1 P i j f ≤ ENNReal.ofReal (M * √V) := by
    intro i j hij
    unfold weakL2
    refine iSup_le fun ⟨ψ, hψ_test, hψ_L2⟩ => ENNReal.ofReal_le_ofReal ?_
    obtain ⟨hψ_sm, hψ_per, δ, hδ, hψ_van⟩ := hψ_test
    have hdxy_cont : ∀ a b : ℕ, Continuous (dxy a b ψ) := fun a b => by
      have h1 : ContDiff ℝ ∞ (iteratedFDeriv ℝ (a + b) ψ) := hψ_sm.iteratedFDeriv_right (by simp)
      exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin (a + b) => ℝ × ℝ) ℝ _).continuous.comp h1.continuous
    by_cases hδ_big : P.hi - P.lo ≤ 2 * δ
    · have hψ0 : ψ = 0 := funext fun q => by
        refine hψ_van q ?_
        by_cases h1 : |q.2| ≤ P.lo + δ
        · exact Or.inl h1
        · exact Or.inr (by linarith)
      have hdxy0 : ∀ q, dxy i j ψ q = 0 := fun q => by simp [dxy, hψ0]
      simp_rw [hdxy0, mul_zero, integral_zero, abs_zero]
      exact mul_nonneg hM (Real.sqrt_nonneg V)
    · push Not at hδ_big
      set a₁ : ℝ := P.lo + δ / 2
      set b₁ : ℝ := P.hi - δ / 2
      have ha₁_gt : P.lo < a₁ := by dsimp only [a₁]; linarith
      have hb₁_lt : b₁ < P.hi := by dsimp only [b₁]; linarith
      have hab₁ : a₁ < b₁ := by dsimp only [a₁, b₁]; linarith
      set U_open : Set (ℝ × ℝ) := univ ×ˢ (Ioo P.lo P.hi ∪ Ioo (-P.hi) (-P.lo))
      have hU_open : IsOpen U_open := isOpen_univ.prod (isOpen_Ioo.union isOpen_Ioo)
      have hU_sub : U_open ⊆ (univ : Set ℝ) ×ˢ P.E := fun q hq => by
        refine ⟨trivial, ?_⟩
        rw [WaveCosine.profile_E_eq_union hlo]
        rcases hq.2 with h | h
        · exact Or.inr ⟨h.1.le, h.2.le⟩
        · exact Or.inl ⟨h.1.le, h.2.le⟩
      have hf_at : ∀ q ∈ U_open, ContDiffAt ℝ m f q := fun q hq =>
        hf.1.contDiffAt (Filter.mem_of_superset (hU_open.mem_nhds hq) hU_sub)
      have hU_diff : UniqueDiffOn ℝ ((univ : Set ℝ) ×ˢ P.E) :=
        uniqueDiffOn_univ.prod (WaveZ1.uniqueDiffOn_profile_E hlo hlt)
      have hf_deriv_le : ∀ (k : ℕ) (v : Fin k → ℝ × ℝ), k ≤ m → (∀ l, ‖v l‖ ≤ 1) →
          ∀ q ∈ U_open, |dirDeriv k v f q| ≤ M := fun k v hkm hv q hq => by
        have heq : iteratedFDerivWithin ℝ k f (univ ×ˢ P.E) q = iteratedFDeriv ℝ k f q :=
          iteratedFDerivWithin_eq_iteratedFDeriv hU_diff ((hf_at q hq).of_le (by exact_mod_cast hkm)) (hU_sub hq)
        have hn : ‖iteratedFDeriv ℝ k f q‖ ≤ M := by
          rw [← heq]; exact hf.2 k hkm q (hU_sub hq)
        unfold dirDeriv
        rw [← Real.norm_eq_abs]
        have hprod : ∏ l : Fin k, ‖v l‖ ≤ 1 := by
          refine Finset.induction_on (Finset.univ : Finset (Fin k)) (by simp) fun a s has ih => ?_
          rw [Finset.prod_insert has]
          calc ‖v a‖ * ∏ l ∈ s, ‖v l‖
              ≤ 1 * 1 := mul_le_mul (hv a) ih (Finset.prod_nonneg fun _ _ => norm_nonneg _) zero_le_one
            _ = 1 := one_mul 1
        calc ‖iteratedFDeriv ℝ k f q v‖
            ≤ ‖iteratedFDeriv ℝ k f q‖ * ∏ l : Fin k, ‖v l‖ :=
              ContinuousMultilinearMap.le_opNorm _ v
          _ ≤ M * 1 :=
              mul_le_mul hn hprod (Finset.prod_nonneg fun _ _ => norm_nonneg _) hM
          _ = M := mul_one M
      have hdxy_van : ∀ (k l : ℕ) (q : ℝ × ℝ), (|q.2| ≤ a₁ ∨ b₁ ≤ |q.2|) → dxy k l ψ q = 0 := by
        intro k l q hq
        have hopen : IsOpen {p : ℝ × ℝ | |p.2| < P.lo + δ ∨ P.hi - δ < |p.2|} :=
          (isOpen_lt (continuous_abs.comp continuous_snd) continuous_const).union
            (isOpen_lt continuous_const (continuous_abs.comp continuous_snd))
        have hmem : q ∈ {p : ℝ × ℝ | |p.2| < P.lo + δ ∨ P.hi - δ < |p.2|} := by
          rcases hq with h | h
          · exact Or.inl (by dsimp only [a₁] at h; linarith)
          · exact Or.inr (by dsimp only [b₁] at h; linarith)
        have hev : ψ =ᶠ[𝓝 q] 0 := by
          filter_upwards [hopen.mem_nhds hmem] with p hp
          exact hψ_van p (hp.elim (fun h => Or.inl h.le) (fun h => Or.inr h.le))
        unfold dxy
        rw [(hev.iteratedFDeriv ℝ (k + l)).eq_of_nhds]
        simp
      have hIcc_pos_sub : ∀ x : ℝ, ∀ y ∈ Icc a₁ b₁, (x, y) ∈ U_open := fun x y hy =>
        ⟨trivial, Or.inl ⟨lt_of_lt_of_le ha₁_gt hy.1, lt_of_le_of_lt hy.2 hb₁_lt⟩⟩
      have hIcc_neg_sub : ∀ x : ℝ, ∀ y ∈ Icc (-b₁) (-a₁), (x, y) ∈ U_open := fun x y hy =>
        ⟨trivial, Or.inr ⟨by linarith [hy.1], by linarith [hy.2]⟩⟩
      have hcyl_eq : ∀ (a b : ℕ) (G : ℝ × ℝ → ℝ),
          ContinuousOn G U_open →
          ∫ q, G q * dxy a b ψ q ∂(cylMeasure 1 P) =
            (∫ x in (0 : ℝ)..(2 * π), ∫ y in (-b₁)..(-a₁), G (x, y) * dxy a b ψ (x, y)) +
            (∫ x in (0 : ℝ)..(2 * π), ∫ y in a₁..b₁, G (x, y) * dxy a b ψ (x, y)) := by
        intro a b G hGc
        have hcomp_pos : IsCompact (Icc (0 : ℝ) (2 * π) ×ˢ Icc a₁ b₁) := isCompact_Icc.prod isCompact_Icc
        have hcomp_neg : IsCompact (Icc (0 : ℝ) (2 * π) ×ˢ Icc (-b₁) (-a₁)) := isCompact_Icc.prod isCompact_Icc
        have hprod_cont_pos : ContinuousOn (fun q => G q * dxy a b ψ q) (Icc (0 : ℝ) (2 * π) ×ˢ Icc a₁ b₁) :=
          (hGc.mono fun (q : ℝ × ℝ) (hq : q ∈ Icc 0 (2 * π) ×ˢ Icc a₁ b₁) => hIcc_pos_sub q.1 q.2 hq.2).mul
            (hdxy_cont a b).continuousOn
        have hprod_cont_neg : ContinuousOn (fun q => G q * dxy a b ψ q) (Icc (0 : ℝ) (2 * π) ×ˢ Icc (-b₁) (-a₁)) :=
          (hGc.mono fun (q : ℝ × ℝ) (hq : q ∈ Icc 0 (2 * π) ×ˢ Icc (-b₁) (-a₁)) => hIcc_neg_sub q.1 q.2 hq.2).mul
            (hdxy_cont a b).continuousOn
        have hzero_out : ∀ q : ℝ × ℝ, q.2 ∉ Icc (-b₁) (-a₁) ∪ Icc a₁ b₁ → G q * dxy a b ψ q = 0 := fun q hq => by
          rw [hdxy_van a b q, mul_zero]
          by_contra hnot
          push Not at hnot
          apply hq
          rcases le_or_gt 0 q.2 with h0 | h0
          · rw [abs_of_nonneg h0] at hnot; exact Or.inr ⟨hnot.1.le, hnot.2.le⟩
          · rw [abs_of_neg h0] at hnot; exact Or.inl ⟨by linarith [hnot.2], by linarith [hnot.1]⟩
        have hsub_E : Icc (-b₁) (-a₁) ∪ Icc a₁ b₁ ⊆ P.E := by
          rw [WaveCosine.profile_E_eq_union hlo]
          intro y hy; rcases hy with h | h
          · exact Or.inl ⟨by linarith [h.1], by linarith [h.2]⟩
          · exact Or.inr ⟨by linarith [h.1], by linarith [h.2]⟩
        have hint_pos : IntegrableOn (fun q => G q * dxy a b ψ q) (Ioc (0 : ℝ) (2 * π) ×ˢ Icc a₁ b₁) :=
          (hprod_cont_pos.integrableOn_compact hcomp_pos).mono_set (Set.prod_mono Ioc_subset_Icc_self subset_rfl)
        have hint_neg : IntegrableOn (fun q => G q * dxy a b ψ q) (Ioc (0 : ℝ) (2 * π) ×ˢ Icc (-b₁) (-a₁)) :=
          (hprod_cont_neg.integrableOn_compact hcomp_neg).mono_set (Set.prod_mono Ioc_subset_Icc_self subset_rfl)
        have hint_cyl : Integrable (fun q => G q * dxy a b ψ q) (cylMeasure 1 P) := by
          unfold cylMeasure
          rw [Measure.prod_restrict, mul_one]
          have hsub_eq : IntegrableOn (fun q => G q * dxy a b ψ q)
              (Ioc (0 : ℝ) (2 * π) ×ˢ (Icc (-b₁) (-a₁) ∪ Icc a₁ b₁)) := by
            rw [Set.prod_union]; exact hint_neg.union hint_pos
          have hdecomp : Ioc (0 : ℝ) (2 * π) ×ˢ P.E =
              (Ioc (0 : ℝ) (2 * π) ×ˢ (Icc (-b₁) (-a₁) ∪ Icc a₁ b₁)) ∪
              (Ioc (0 : ℝ) (2 * π) ×ˢ (P.E \ (Icc (-b₁) (-a₁) ∪ Icc a₁ b₁))) := by
            rw [← Set.prod_union, Set.union_sdiff_cancel hsub_E]
          have hzero_int : IntegrableOn (fun q => G q * dxy a b ψ q)
              (Ioc (0 : ℝ) (2 * π) ×ˢ (P.E \ (Icc (-b₁) (-a₁) ∪ Icc a₁ b₁))) :=
            (integrableOn_zero (μ := volume)).congr_fun
              (fun q hq => (hzero_out q hq.2.2).symm)
              (measurableSet_Ioc.prod (hmeasE.diff (measurableSet_Icc.union measurableSet_Icc)))
          change IntegrableOn (fun q => G q * dxy a b ψ q) (Ioc (0 : ℝ) (2 * π) ×ˢ P.E) volume
          rw [hdecomp]
          exact hsub_eq.union hzero_int
        unfold cylMeasure
        rw [MeasureTheory.integral_prod _ hint_cyl, mul_one]
        rw [← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * π)]
        have hinner : ∀ x ∈ Icc (0 : ℝ) (2 * π),
            (∫ y in P.E, G (x, y) * dxy a b ψ (x, y)) =
              (∫ y in (-b₁)..(-a₁), G (x, y) * dxy a b ψ (x, y)) +
              (∫ y in a₁..b₁, G (x, y) * dxy a b ψ (x, y)) := fun x hx => by
          have h1 : IntegrableOn (fun y => G (x, y) * dxy a b ψ (x, y)) (Icc (-b₁) (-a₁)) :=
            (hprod_cont_neg.comp (continuousOn_const.prodMk continuousOn_id)
              fun y hy => ⟨hx, hy⟩).integrableOn_compact isCompact_Icc
          have h2 : IntegrableOn (fun y => G (x, y) * dxy a b ψ (x, y)) (Icc a₁ b₁) :=
            (hprod_cont_pos.comp (continuousOn_const.prodMk continuousOn_id)
              fun y hy => ⟨hx, hy⟩).integrableOn_compact isCompact_Icc
          have h3 : IntegrableOn (fun y => G (x, y) * dxy a b ψ (x, y))
              (P.E \ (Icc (-b₁) (-a₁) ∪ Icc a₁ b₁)) :=
            (integrableOn_zero).congr_fun (fun y hy => (hzero_out (x, y) hy.2).symm)
              (hmeasE.diff (measurableSet_Icc.union measurableSet_Icc))
          have hE_split : P.E = (Icc (-b₁) (-a₁) ∪ Icc a₁ b₁) ∪ (P.E \ (Icc (-b₁) (-a₁) ∪ Icc a₁ b₁)) :=
            (Set.union_sdiff_cancel hsub_E).symm
          rw [hE_split, setIntegral_union disjoint_sdiff_self_right
            (hmeasE.diff (measurableSet_Icc.union measurableSet_Icc)) (h1.union h2) h3]
          have hz3 : ∫ y in P.E \ (Icc (-b₁) (-a₁) ∪ Icc a₁ b₁), G (x, y) * dxy a b ψ (x, y) = 0 :=
            setIntegral_eq_zero_of_forall_eq_zero fun y hy => hzero_out (x, y) hy.2
          rw [hz3, add_zero, setIntegral_union (Set.disjoint_left.mpr fun y h1' h2' => by linarith [h1'.2, h2'.1])
            measurableSet_Icc h1 h2,
            intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_of_le hab₁.le,
            MeasureTheory.integral_Icc_eq_integral_Ioc, MeasureTheory.integral_Icc_eq_integral_Ioc]
        have hI_neg : IntervalIntegrable (fun x => ∫ y in (-b₁)..(-a₁), G (x, y) * dxy a b ψ (x, y)) volume 0 (2 * π) := by
          have hint_neg' : Integrable (fun q => G q * dxy a b ψ q)
              ((volume.restrict (Ioc (0 : ℝ) (2 * π))).prod (volume.restrict (Icc (-b₁) (-a₁)))) := by
            rwa [Measure.prod_restrict]
          have h1 : IntegrableOn (fun x => ∫ y in Icc (-b₁) (-a₁), G (x, y) * dxy a b ψ (x, y))
              (Ioc (0 : ℝ) (2 * π)) volume := hint_neg'.integral_prod_left
          rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)]
          refine IntegrableOn.congr_fun h1 (fun x _ => ?_) measurableSet_Ioc
          rw [intervalIntegral.integral_of_le (by linarith), MeasureTheory.integral_Icc_eq_integral_Ioc]
        have hI_pos : IntervalIntegrable (fun x => ∫ y in a₁..b₁, G (x, y) * dxy a b ψ (x, y)) volume 0 (2 * π) := by
          have hint_pos' : Integrable (fun q => G q * dxy a b ψ q)
              ((volume.restrict (Ioc (0 : ℝ) (2 * π))).prod (volume.restrict (Icc a₁ b₁))) := by
            rwa [Measure.prod_restrict]
          have h1 : IntegrableOn (fun x => ∫ y in Icc a₁ b₁, G (x, y) * dxy a b ψ (x, y))
              (Ioc (0 : ℝ) (2 * π)) volume := hint_pos'.integral_prod_left
          rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)]
          refine IntegrableOn.congr_fun h1 (fun x _ => ?_) measurableSet_Ioc
          rw [intervalIntegral.integral_of_le hab₁.le, MeasureTheory.integral_Icc_eq_integral_Ioc]
        rw [← intervalIntegral.integral_add hI_neg hI_pos]
        refine intervalIntegral.integral_congr fun x hx => ?_
        rw [uIcc_of_le (by positivity : (0 : ℝ) ≤ 2 * π)] at hx
        exact hinner x hx
      -- Step A: `i` integrations by parts in `x`!
      have hibp_x : ∀ (a : ℕ) (k : ℕ) (v : Fin k → ℝ × ℝ), a + k + j ≤ m → (∀ l, ‖v l‖ ≤ 1) →
          ∃ w : Fin (k + a) → ℝ × ℝ, (∀ l, ‖w l‖ ≤ 1) ∧
            ∫ q, dirDeriv k v f q * dxy a j ψ q ∂(cylMeasure 1 P) =
              (-1 : ℝ) ^ a * ∫ q, dirDeriv (k + a) w f q * dxy 0 j ψ q ∂(cylMeasure 1 P) := by
        intro a
        induction a with
        | zero => intro k v _ hv; refine ⟨v, hv, by simp⟩
        | succ a ih =>
          intro k v hakj hv
          have hkm : k + 1 ≤ m := by omega
          let v1 : Fin (k + 1) → ℝ × ℝ := Fin.cons (α := fun _ => ℝ × ℝ) (1, 0) v
          have h1_step : ∫ q, dirDeriv k v f q * dxy (a + 1) j ψ q ∂(cylMeasure 1 P) =
              -(∫ q, dirDeriv (k + 1) v1 f q * dxy a j ψ q ∂(cylMeasure 1 P)) := by
            have hGc0 : ContinuousOn (dirDeriv k v f) U_open := fun q hq =>
              (contDiffAt_dirDeriv v (hf_at q hq) (by omega)).continuousAt.continuousWithinAt
            have hGc1 : ContinuousOn (dirDeriv (k + 1) v1 f) U_open := fun q hq =>
              (contDiffAt_dirDeriv v1 (hf_at q hq) (by omega)).continuousAt.continuousWithinAt
            rw [hcyl_eq (a + 1) j _ hGc0, hcyl_eq a j _ hGc1]
            have hbox_ibp : ∀ (c d : ℝ), c ≤ d → (∀ x, ∀ y ∈ Icc c d, (x, y) ∈ U_open) →
                (∫ x in (0 : ℝ)..(2 * π), ∫ y in c..d, dirDeriv k v f (x, y) * dxy (a + 1) j ψ (x, y)) =
                  -(∫ x in (0 : ℝ)..(2 * π), ∫ y in c..d,
                    dirDeriv (k + 1) v1 f (x, y) * dxy a j ψ (x, y)) := by
              intro c d hcd hsub
              have hint_L : IntegrableOn (fun q : ℝ × ℝ => dirDeriv k v f q * dxy (a + 1) j ψ q)
                  (Ioc (0 : ℝ) (2 * π) ×ˢ Ioc c d) :=
                (((hGc0.mono fun (q : ℝ × ℝ) (hq : q ∈ Icc 0 (2 * π) ×ˢ Icc c d) => hsub q.1 q.2 hq.2).mul
                  (hdxy_cont (a + 1) j).continuousOn).integrableOn_compact
                  (isCompact_Icc.prod isCompact_Icc)).mono_set (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
              have hint_R : IntegrableOn (fun q : ℝ × ℝ => dirDeriv (k + 1) v1 f q * dxy a j ψ q)
                  (Ioc (0 : ℝ) (2 * π) ×ˢ Ioc c d) :=
                (((hGc1.mono fun (q : ℝ × ℝ) (hq : q ∈ Icc 0 (2 * π) ×ˢ Icc c d) => hsub q.1 q.2 hq.2).mul
                  (hdxy_cont a j).continuousOn).integrableOn_compact
                  (isCompact_Icc.prod isCompact_Icc)).mono_set (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
              have hswap_L : (∫ x in (0 : ℝ)..(2 * π), ∫ y in c..d, dirDeriv k v f (x, y) * dxy (a + 1) j ψ (x, y)) =
                  ∫ y in c..d, ∫ x in (0 : ℝ)..(2 * π), dirDeriv k v f (x, y) * dxy (a + 1) j ψ (x, y) := by
                simp_rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * π),
                  intervalIntegral.integral_of_le hcd]
                exact MeasureTheory.integral_integral_swap (by rwa [Measure.prod_restrict])
              have hswap_R : (∫ x in (0 : ℝ)..(2 * π), ∫ y in c..d,
                    dirDeriv (k + 1) v1 f (x, y) * dxy a j ψ (x, y)) =
                  ∫ y in c..d, ∫ x in (0 : ℝ)..(2 * π),
                    dirDeriv (k + 1) v1 f (x, y) * dxy a j ψ (x, y) := by
                simp_rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * π),
                  intervalIntegral.integral_of_le hcd]
                exact MeasureTheory.integral_integral_swap (by rwa [Measure.prod_restrict])
              rw [hswap_L, hswap_R, ← intervalIntegral.integral_neg]
              refine intervalIntegral.integral_congr fun y hy => ?_
              rw [uIcc_of_le hcd] at hy
              have h1d := intervalIntegral.integral_mul_deriv_eq_deriv_mul
                (u := fun x => dirDeriv k v f (x, y))
                (u' := fun x => dirDeriv (k + 1) v1 f (x, y))
                (v := fun x => dxy a j ψ (x, y))
                (v' := fun x => dxy (a + 1) j ψ (x, y))
                (a := 0) (b := 2 * π)
                (fun x _ => hasDerivAt_dirDeriv_x v (hf_at (x, y) (hsub x y hy)) hkm)
                (fun x _ => hasDerivAt_dxy_x a j hψ_sm x y)
                ((hGc1.comp (continuousOn_id.prodMk continuousOn_const) fun x _ => hsub x y hy).intervalIntegrable_of_Icc (by positivity))
                (((hdxy_cont (a + 1) j).comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _)
              have hf_per_y : dirDeriv k v f (2 * π, y) = dirDeriv k v f (0, y) := by
                have := perX_one_dirDeriv v hU_open
                  (fun q hq => hf_per q (hU_sub hq).2) (hsub 0 y hy)
                simpa using this
              have hψ_per_y : dxy a j ψ (2 * π, y) = dxy a j ψ (0, y) := by
                have := perX_one_dxy (i := a) (j := j) hψ_per (0, y)
                simpa using this
              rw [hf_per_y, hψ_per_y, sub_self, zero_sub] at h1d
              exact h1d
            rw [hbox_ibp (-b₁) (-a₁) (by linarith) hIcc_neg_sub,
              hbox_ibp a₁ b₁ hab₁.le hIcc_pos_sub]
            ring
          have hcons_norm : ∀ l : Fin (k + 1), ‖v1 l‖ ≤ 1 := by
            intro l
            refine Fin.cases ?_ (fun l' => ?_) l
            · simp [v1, Prod.norm_def]
            · simpa [v1] using hv l'
          obtain ⟨w, hw_norm, hw_eq⟩ := ih (k + 1) v1 (by omega) hcons_norm
          have hlen : k + 1 + a = k + (a + 1) := by omega
          refine ⟨fun l => w ⟨l.1, by omega⟩, fun l => hw_norm _, ?_⟩
          rw [h1_step, hw_eq, pow_succ', neg_one_mul, ← neg_mul]
          congr 1
          refine integral_congr_ae (Eventually.of_forall fun q => congrArg (· * _) ?_)
          dsimp only [dirDeriv]
          have hcast : ∀ (n₁ n₂ : ℕ) (hn : n₁ = n₂) (v₁ : Fin n₁ → ℝ × ℝ) (v₂ : Fin n₂ → ℝ × ℝ),
              (∀ l : Fin n₁, v₁ l = v₂ ⟨l.1, hn ▸ l.2⟩) →
              iteratedFDeriv ℝ n₁ f q v₁ = iteratedFDeriv ℝ n₂ f q v₂ := by
            rintro n _ rfl v₁ v₂ hv'; congr 1; funext l; exact hv' l
          exact hcast (k + 1 + a) (k + (a + 1)) hlen _ _ fun l => rfl
      -- Step B: `j` integrations by parts in `y`!
      have hibp_y : ∀ (b : ℕ) (k : ℕ) (v : Fin k → ℝ × ℝ), b + k ≤ m → (∀ l, ‖v l‖ ≤ 1) →
          ∃ w : Fin (k + b) → ℝ × ℝ, (∀ l, ‖w l‖ ≤ 1) ∧
            ∫ q, dirDeriv k v f q * dxy 0 b ψ q ∂(cylMeasure 1 P) =
              (-1 : ℝ) ^ b * ∫ q, dirDeriv (k + b) w f q * ψ q ∂(cylMeasure 1 P) := by
        intro b
        induction b with
        | zero =>
          intro k v _ hv
          refine ⟨v, hv, ?_⟩
          simp only [pow_zero, one_mul]
          refine integral_congr_ae (Eventually.of_forall fun q => ?_)
          simp [dxy]
        | succ b ih =>
          intro k v hbk hv
          have hkm : k + 1 ≤ m := by omega
          let v1 : Fin (k + 1) → ℝ × ℝ := Fin.cons (α := fun _ => ℝ × ℝ) (0, 1) v
          have h1_step : ∫ q, dirDeriv k v f q * dxy 0 (b + 1) ψ q ∂(cylMeasure 1 P) =
              -(∫ q, dirDeriv (k + 1) v1 f q * dxy 0 b ψ q ∂(cylMeasure 1 P)) := by
            have hGc0 : ContinuousOn (dirDeriv k v f) U_open := fun q hq =>
              (contDiffAt_dirDeriv v (hf_at q hq) (by omega)).continuousAt.continuousWithinAt
            have hGc1 : ContinuousOn (dirDeriv (k + 1) v1 f) U_open := fun q hq =>
              (contDiffAt_dirDeriv v1 (hf_at q hq) (by omega)).continuousAt.continuousWithinAt
            rw [hcyl_eq 0 (b + 1) _ hGc0, hcyl_eq 0 b _ hGc1]
            have hbox_ibp_y : ∀ (c d : ℝ), c ≤ d → (∀ x, ∀ y ∈ Icc c d, (x, y) ∈ U_open) →
                (∀ x, dxy 0 b ψ (x, c) = 0 ∧ dxy 0 b ψ (x, d) = 0) →
                (∫ x in (0 : ℝ)..(2 * π), ∫ y in c..d, dirDeriv k v f (x, y) * dxy 0 (b + 1) ψ (x, y)) =
                  -(∫ x in (0 : ℝ)..(2 * π), ∫ y in c..d,
                    dirDeriv (k + 1) v1 f (x, y) * dxy 0 b ψ (x, y)) := by
              intro c d hcd hsub hbdry
              rw [← intervalIntegral.integral_neg]
              refine intervalIntegral.integral_congr fun x _ => ?_
              have h1d := intervalIntegral.integral_mul_deriv_eq_deriv_mul
                (u := fun y => dirDeriv k v f (x, y))
                (u' := fun y => dirDeriv (k + 1) v1 f (x, y))
                (v := fun y => dxy 0 b ψ (x, y))
                (v' := fun y => dxy 0 (b + 1) ψ (x, y))
                (a := c) (b := d)
                (fun y hy => hasDerivAt_dirDeriv_y v (hf_at (x, y) (hsub x y (by rwa [uIcc_of_le hcd] at hy))) hkm)
                (fun y _ => hasDerivAt_dxy_zero_y b hψ_sm x y)
                ((hGc1.comp (continuousOn_const.prodMk continuousOn_id) fun y hy => hsub x y hy).intervalIntegrable_of_Icc hcd)
                (((hdxy_cont 0 (b + 1)).comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
              rw [(hbdry x).1, (hbdry x).2, mul_zero, mul_zero, sub_self, zero_sub] at h1d
              exact h1d
            have hbd_neg : ∀ x, dxy 0 b ψ (x, -b₁) = 0 ∧ dxy 0 b ψ (x, -a₁) = 0 := fun x =>
              ⟨hdxy_van 0 b (x, -b₁) (Or.inr (by rw [abs_neg, abs_of_pos (by linarith)])),
               hdxy_van 0 b (x, -a₁) (Or.inl (by rw [abs_neg, abs_of_pos (by linarith)]))⟩
            have hbd_pos : ∀ x, dxy 0 b ψ (x, a₁) = 0 ∧ dxy 0 b ψ (x, b₁) = 0 := fun x =>
              ⟨hdxy_van 0 b (x, a₁) (Or.inl (by rw [abs_of_pos (by linarith)])),
               hdxy_van 0 b (x, b₁) (Or.inr (by rw [abs_of_pos (by linarith)]))⟩
            rw [hbox_ibp_y (-b₁) (-a₁) (by linarith) hIcc_neg_sub hbd_neg,
              hbox_ibp_y a₁ b₁ hab₁.le hIcc_pos_sub hbd_pos]
            ring
          have hcons_norm : ∀ l : Fin (k + 1), ‖v1 l‖ ≤ 1 := by
            intro l
            refine Fin.cases ?_ (fun l' => ?_) l
            · simp [v1, Prod.norm_def]
            · simpa [v1] using hv l'
          obtain ⟨w, hw_norm, hw_eq⟩ := ih (k + 1) v1 (by omega) hcons_norm
          have hlen : k + 1 + b = k + (b + 1) := by omega
          refine ⟨fun l => w ⟨l.1, by omega⟩, fun l => hw_norm _, ?_⟩
          rw [h1_step, hw_eq, pow_succ', neg_one_mul, ← neg_mul]
          congr 1
          refine integral_congr_ae (Eventually.of_forall fun q => congrArg (· * _) ?_)
          dsimp only [dirDeriv]
          have hcast : ∀ (n₁ n₂ : ℕ) (hn : n₁ = n₂) (v₁ : Fin n₁ → ℝ × ℝ) (v₂ : Fin n₂ → ℝ × ℝ),
              (∀ l : Fin n₁, v₁ l = v₂ ⟨l.1, hn ▸ l.2⟩) →
              iteratedFDeriv ℝ n₁ f q v₁ = iteratedFDeriv ℝ n₂ f q v₂ := by
            rintro n _ rfl v₁ v₂ hv'; congr 1; funext l; exact hv' l
          exact hcast (k + 1 + b) (k + (b + 1)) hlen _ _ fun l => rfl
      -- Combine Step A and Step B!
      obtain ⟨w₁, hw₁_norm, hw₁_eq⟩ := hibp_x i 0 Fin.elim0 (by omega) (fun l => Fin.elim0 l)
      obtain ⟨w₂, hw₂_norm, hw₂_eq⟩ := hibp_y j (0 + i) w₁ (by omega) hw₁_norm
      have hf_eq0 : ∀ q, dirDeriv 0 Fin.elim0 f q = f q := fun q => by simp [dirDeriv]
      simp_rw [hf_eq0] at hw₁_eq
      rw [hw₁_eq, hw₂_eq, abs_mul, abs_mul, abs_pow, abs_pow, abs_neg, abs_one, one_pow, one_pow, one_mul, one_mul]
      -- Bound `|∫ dirDeriv (0 + i + j) w₂ f * ψ|` by `M * √V` via AM-GM!
      have hψ_bdd_cyl : ∃ Bψ : ℝ, ∀ q ∈ (Ioc (0 : ℝ) (2 * π) ×ˢ P.E), |ψ q| ≤ Bψ := by
        have hcomp : IsCompact (Icc (0 : ℝ) (2 * π) ×ˢ P.E) := by
          rw [WaveCosine.profile_E_eq_union hlo]
          exact isCompact_Icc.prod (isCompact_Icc.union isCompact_Icc)
        obtain ⟨Bψ, hBψ⟩ := hcomp.exists_bound_of_continuousOn hψ_sm.continuous.continuousOn
        exact ⟨Bψ, fun q hq => by simpa [Real.norm_eq_abs] using hBψ q ⟨Ioc_subset_Icc_self hq.1, hq.2⟩⟩
      obtain ⟨Bψ, hBψ⟩ := hψ_bdd_cyl
      have hψ_abs_int : Integrable (fun q => |ψ q|) (cylMeasure 1 P) := by
        refine (integrable_const (max Bψ 0)).mono' hψ_sm.continuous.abs.aestronglyMeasurable ?_
        unfold cylMeasure; rw [Measure.prod_restrict, mul_one]
        filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod hmeasE)] with q hq
        rw [Real.norm_of_nonneg (abs_nonneg _)]
        exact (hBψ q hq).trans (le_max_left _ _)
      have hψ_sq_int : Integrable (fun q => ψ q ^ 2) (cylMeasure 1 P) := by
        refine (integrable_const (max Bψ 0 ^ 2)).mono' (hψ_sm.continuous.pow 2).aestronglyMeasurable ?_
        unfold cylMeasure; rw [Measure.prod_restrict, mul_one]
        filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod hmeasE)] with q hq
        rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) ((hBψ q hq).trans (le_max_left _ _)) 2
      have hψ_L1 : ∫ q, |ψ q| ∂(cylMeasure 1 P) ≤ √V := by
        have hsV : 0 < √V := Real.sqrt_pos.mpr hV_pos
        have hpt : ∀ q, |ψ q| ≤ (√V / 2) * ψ q ^ 2 + 1 / (2 * √V) := fun q => by
          have hsq : 0 ≤ (√V * |ψ q| - 1) ^ 2 := sq_nonneg _
          have h1 : 2 * √V * |ψ q| ≤ V * ψ q ^ 2 + 1 := by
            have hsq' : (√V * |ψ q|) ^ 2 = V * ψ q ^ 2 := by
              rw [mul_pow, Real.sq_sqrt hV_pos.le, sq_abs]
            nlinarith
          have h2 := div_le_div_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 2 * √V)
          have hL : 2 * √V * |ψ q| / (2 * √V) = |ψ q| := by field_simp [hsV.ne']
          have hR : (V * ψ q ^ 2 + 1) / (2 * √V) = (√V / 2) * ψ q ^ 2 + 1 / (2 * √V) := by
            have hVv : V / (2 * √V) = √V / 2 := by
              rw [div_eq_div_iff (by positivity) (by norm_num),
                show √V * (2 * √V) = (√V * √V) * 2 by ring, Real.mul_self_sqrt hV_pos.le]
            rw [add_div, mul_div_right_comm, hVv]
          linarith
        have hterm2 : (1 / (2 * √V)) * V = √V / 2 := by
          rw [one_div, inv_mul_eq_div, div_eq_div_iff (by positivity) (by norm_num),
            show √V * (2 * √V) = (√V * √V) * 2 by ring, Real.mul_self_sqrt hV_pos.le]
        calc ∫ q, |ψ q| ∂(cylMeasure 1 P)
            ≤ ∫ q, ((√V / 2) * ψ q ^ 2 + 1 / (2 * √V)) ∂(cylMeasure 1 P) :=
              integral_mono hψ_abs_int ((hψ_sq_int.const_mul _).add (integrable_const _)) hpt
          _ = (√V / 2) * (∫ q, ψ q ^ 2 ∂(cylMeasure 1 P)) + (1 / (2 * √V)) * V := by
              rw [integral_add (hψ_sq_int.const_mul _) (integrable_const _),
                integral_const_mul, integral_const, smul_eq_mul, hCyl_real]; ring
          _ ≤ (√V / 2) * 1 + (1 / (2 * √V)) * V := by gcongr
          _ = √V := by rw [hterm2]; ring
      have hpt_bound : ∀ q : ℝ × ℝ, |dirDeriv (0 + i + j) w₂ f q * ψ q| ≤ M * |ψ q| := fun q => by
        by_cases hqU : q ∈ U_open
        · rw [abs_mul]
          exact mul_le_mul_of_nonneg_right (hf_deriv_le (0 + i + j) w₂ (by omega) hw₂_norm q hqU) (abs_nonneg _)
        · have hψq0 : ψ q = 0 := by
            refine hψ_van q ?_
            by_contra hnot
            push Not at hnot
            apply hqU
            refine ⟨trivial, ?_⟩
            rcases le_or_gt 0 q.2 with h0 | h0
            · rw [abs_of_nonneg h0] at hnot; exact Or.inl ⟨by linarith, by linarith⟩
            · rw [abs_of_neg h0] at hnot; exact Or.inr ⟨by linarith, by linarith⟩
          simp [hψq0]
      have hG_int : Integrable (fun q => dirDeriv (0 + i + j) w₂ f q * ψ q) (cylMeasure 1 P) := by
        refine (hψ_abs_int.const_mul M).mono' ?_ (Eventually.of_forall fun q => by
          simpa [Real.norm_eq_abs] using hpt_bound q)
        have hGc0 : ContinuousOn (dirDeriv (0 + i + j) w₂ f) U_open := fun q hq =>
          (contDiffAt_dirDeriv w₂ (hf_at q hq) (by omega)).continuousAt.continuousWithinAt
        have hGc : ContinuousOn (fun q => dirDeriv (0 + i + j) w₂ f q * ψ q) U_open :=
          hGc0.mul hψ_sm.continuous.continuousOn
        have hEq_ind : (fun q => dirDeriv (0 + i + j) w₂ f q * ψ q) =
            U_open.indicator (fun q => dirDeriv (0 + i + j) w₂ f q * ψ q) := funext fun q => by
          by_cases hqU : q ∈ U_open
          · simp [hqU]
          · simp only [Set.indicator_of_notMem hqU]
            have hψq0 : ψ q = 0 := by
              refine hψ_van q ?_
              by_contra hnot; push Not at hnot; apply hqU; refine ⟨trivial, ?_⟩
              rcases le_or_gt 0 q.2 with h0 | h0
              · rw [abs_of_nonneg h0] at hnot; exact Or.inl ⟨by linarith, by linarith⟩
              · rw [abs_of_neg h0] at hnot; exact Or.inr ⟨by linarith, by linarith⟩
            simp [hψq0]
        rw [hEq_ind]
        exact (aestronglyMeasurable_indicator_iff hU_open.measurableSet).mpr
          (hGc.aestronglyMeasurable hU_open.measurableSet)
      calc |∫ q, dirDeriv (0 + i + j) w₂ f q * ψ q ∂(cylMeasure 1 P)|
          ≤ ∫ q, |dirDeriv (0 + i + j) w₂ f q * ψ q| ∂(cylMeasure 1 P) :=
            abs_integral_le_integral_abs
        _ ≤ ∫ q, M * |ψ q| ∂(cylMeasure 1 P) :=
            integral_mono hG_int.abs (hψ_abs_int.const_mul M) hpt_bound
        _ = M * ∫ q, |ψ q| ∂(cylMeasure 1 P) := integral_const_mul M _
        _ ≤ M * √V := mul_le_mul_of_nonneg_left hψ_L1 hM
  -- Sum over `i` and `j`!
  refine ⟨hf_int, ?_⟩
  unfold hmSq
  have hterm : ∀ i ∈ Finset.range (m + 1),
      ∑ j ∈ Finset.range (min m (m - i) + 1), weakL2 1 P i j f ^ 2 ≤
        ((m + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal ((M * √V) ^ 2) := fun i hi => by
    have hi_le : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hcard : min m (m - i) + 1 ≤ m + 1 := by omega
    calc ∑ j ∈ Finset.range (min m (m - i) + 1), weakL2 1 P i j f ^ 2
        ≤ ∑ _j ∈ Finset.range (min m (m - i) + 1), ENNReal.ofReal ((M * √V) ^ 2) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hj_le : j ≤ min m (m - i) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          have h1 := hweak_le i j (by omega)
          have h2 : weakL2 1 P i j f ^ 2 ≤ ENNReal.ofReal (M * √V) ^ 2 := by
            rw [sq, sq]; exact mul_le_mul' h1 h1
          rwa [← ENNReal.ofReal_pow (mul_nonneg hM (Real.sqrt_nonneg V))] at h2
      _ = ((min m (m - i) + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal ((M * √V) ^ 2) := by
          simp [Finset.sum_const]
      _ ≤ ((m + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal ((M * √V) ^ 2) := by gcongr
  calc ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (min m (m - i) + 1), weakL2 1 P i j f ^ 2
      ≤ ∑ _i ∈ Finset.range (m + 1), ((m + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal ((M * √V) ^ 2) :=
        Finset.sum_le_sum hterm
    _ = ((m + 1 : ℕ) : ℝ≥0∞) * (((m + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal ((M * √V) ^ 2)) := by
        simp [Finset.sum_const]
    _ = ENNReal.ofReal (((m + 1 : ℝ) * √V * M) ^ 2) := by
        rw [← mul_assoc, ← ENNReal.ofReal_natCast (m + 1), ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1; push_cast; ring
    _ ≤ ENNReal.ofReal (C ^ 2) := by
        refine ENNReal.ofReal_le_ofReal ?_
        exact pow_le_pow_left₀ (by positivity) (by linarith) 2

/-! ### Section 2: Shared `modeFun` / `Z1` / Fourier-coefficient / `PerX` / bound helpers -/

/-- Exact `Z1` components matching `SQG.waveFre` and `SQG.waveFim`. -/
def z1Fre (S : Shear) (κ μ : ℝ) (q Pv : ℝ → ℝ) (y : ℝ) : ℝ :=
  μ * (S.Gev κ (fun t => S.P.φ t * q t) |y| * S.U y -
      μ * (Real.sign y * S.God κ (fun t => S.P.φ t * Pv t) |y|)) / (S.U y ^ 2 + μ ^ 2)

def z1Fim (S : Shear) (κ μ : ℝ) (q Pv : ℝ → ℝ) (y : ℝ) : ℝ :=
  μ * (Real.sign y * S.God κ (fun t => S.P.φ t * Pv t) |y| * S.U y +
      μ * S.Gev κ (fun t => S.P.φ t * q t) |y|) / (S.U y ^ 2 + μ ^ 2)

lemma z1_parity (S : Shear) (hU : ∀ y, S.U (-y) = -S.U y) (κ μ : ℝ) (q Pv : ℝ → ℝ) (y : ℝ) :
    z1Fre S κ μ q Pv (-y) = -z1Fre S κ μ q Pv y ∧ z1Fim S κ μ q Pv (-y) = z1Fim S κ μ q Pv y := by
  unfold z1Fre z1Fim
  rw [hU y, abs_neg, Real.sign_neg, neg_sq]
  exact ⟨by rw [← neg_div]; congr 1; ring, by congr 1; ring⟩

/-- Shared eigenvector algebra for `Z1` (both strip and square torus). -/
lemma wave_eigen_core {S : Shear} (hlo : 0 < S.P.lo) (hlt : S.P.lo < S.P.hi)
    (hU_pos : ∀ y ∈ S.P.Eplus, 0 < S.U y)
    {κ μ : ℝ} {q Pv : ℝ → ℝ} (hcrit : S.IsCritical κ 0 μ q Pv) :
    ∀ y : ℝ,
      S.U y * z1Fim S κ μ q Pv y -
        Real.sign y * S.God κ (fun t => S.P.φ t * (S.P.φ t * z1Fim S κ μ q Pv t)) |y| =
        μ * z1Fre S κ μ q Pv y ∧
      -S.U y * z1Fre S κ μ q Pv y +
        S.Gev κ (fun t => S.P.φ t * (S.P.φ t * z1Fre S κ μ q Pv t)) |y| =
        μ * z1Fim S κ μ q Pv y := by
  have hμ_pos : 0 < μ := hcrit.z_pos
  have hww : ∀ᵐ t ∂(volume.restrict S.P.Eplus),
      S.P.φ t * z1Fre S κ μ q Pv t = μ * q t ∧ S.P.φ t * z1Fim S κ μ q Pv t = μ * Pv t := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hcrit.eqD, hcrit.eqK] with t ht hD hK
    have ht_pos : 0 < t := lt_of_lt_of_le hlo ht.1
    have hUt : 0 < S.U t := hU_pos t ht
    have hUB : |S.UB 0 t| = S.U t := by simp only [Shear.UB, zero_mul, add_zero, abs_of_pos hUt]
    simp only [Shear.opD, Shear.opK, hUB] at hD hK
    set a := S.Gev κ (fun s => S.P.φ s * q s) t
    set b := S.God κ (fun s => S.P.φ s * Pv s) t
    have hφa : S.P.φ t * a = S.U t * q t + μ * Pv t := by linarith
    have hφb : S.P.φ t * b = S.U t * Pv t - μ * q t := by linarith
    have hden : S.U t ^ 2 + μ ^ 2 ≠ 0 := by positivity
    unfold z1Fre z1Fim
    rw [abs_of_pos ht_pos, Real.sign_of_pos ht_pos, one_mul]
    constructor
    · rw [mul_div_assoc', div_eq_iff hden]; linear_combination μ * S.U t * hφa - μ ^ 2 * hφb
    · rw [mul_div_assoc', div_eq_iff hden]; linear_combination μ * S.U t * hφb + μ ^ 2 * hφa
  have hGev_eq : ∀ y : ℝ,
      S.Gev κ (fun t => S.P.φ t * (S.P.φ t * z1Fre S κ μ q Pv t)) |y| =
        μ * S.Gev κ (fun t => S.P.φ t * q t) |y| := fun y => by
    unfold Shear.Gev
    rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hlt.le,
      intervalIntegral.integral_of_le hlt.le]
    refine setIntegral_congr_ae measurableSet_Ioc ((ae_restrict_iff' measurableSet_Ioc).mp ?_)
    filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self hww] with t ht
    rw [ht.1]; ring
  have hGod_eq : ∀ y : ℝ,
      S.God κ (fun t => S.P.φ t * (S.P.φ t * z1Fim S κ μ q Pv t)) |y| =
        μ * S.God κ (fun t => S.P.φ t * Pv t) |y| := fun y => by
    unfold Shear.God
    rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hlt.le,
      intervalIntegral.integral_of_le hlt.le]
    refine setIntegral_congr_ae measurableSet_Ioc ((ae_restrict_iff' measurableSet_Ioc).mp ?_)
    filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self hww] with t ht
    rw [ht.2]; ring
  intro y
  rw [hGev_eq y, hGod_eq y]
  unfold z1Fre z1Fim
  have hden : S.U y ^ 2 + μ ^ 2 ≠ 0 := by positivity
  constructor <;> (field_simp [hden]; ring)

/-- Recovering `A` and `B` from `modeFun 1 A B` via `fourierCosCoeff 1` and `fourierSinCoeff 1`. -/
lemma fourierCoeff_modeFun_one (A B : ℝ → ℝ) (y : ℝ) :
    -fourierCosCoeff 1 (modeFun 1 A B) y = A y ∧
    fourierSinCoeff 1 (modeFun 1 A B) y = B y := by
  have hcos_sq : ∫ x in (0 : ℝ)..(2 * π), cos x * cos x = π := by
    have hd : ∀ x ∈ uIcc (0 : ℝ) (2 * π),
        HasDerivAt (fun t => t / 2 + sin (2 * t) / 4) (cos x * cos x) x := fun x _ => by
      have h1 : HasDerivAt (fun t : ℝ => t / 2) (1 / 2) x := (hasDerivAt_id x).div_const 2
      have h2 : HasDerivAt (fun t : ℝ => sin (2 * t) / 4) (cos (2 * x) * (2 * 1) / 4) x :=
        ((Real.hasDerivAt_sin (2 * x)).comp x ((hasDerivAt_id x).const_mul 2)).div_const 4
      convert h1.add h2 using 1
      rw [Real.cos_two_mul]; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((Real.continuous_cos.mul Real.continuous_cos).intervalIntegrable _ _)]
    have h4pi : sin (2 * (2 * π)) = 0 := by
      rw [show 2 * (2 * π) = (4 : ℕ) * π by ring, Real.sin_nat_mul_pi]
    rw [h4pi]; simp
  have hsin_sq : ∫ x in (0 : ℝ)..(2 * π), sin x * sin x = π := by
    have hd : ∀ x ∈ uIcc (0 : ℝ) (2 * π),
        HasDerivAt (fun t => t / 2 - sin (2 * t) / 4) (sin x * sin x) x := fun x _ => by
      have h1 : HasDerivAt (fun t : ℝ => t / 2) (1 / 2) x := (hasDerivAt_id x).div_const 2
      have h2 : HasDerivAt (fun t : ℝ => sin (2 * t) / 4) (cos (2 * x) * (2 * 1) / 4) x :=
        ((Real.hasDerivAt_sin (2 * x)).comp x ((hasDerivAt_id x).const_mul 2)).div_const 4
      convert h1.sub h2 using 1
      rw [Real.cos_two_mul]; linarith [Real.sin_sq_add_cos_sq x]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((Real.continuous_sin.mul Real.continuous_sin).intervalIntegrable _ _)]
    have h4pi : sin (2 * (2 * π)) = 0 := by
      rw [show 2 * (2 * π) = (4 : ℕ) * π by ring, Real.sin_nat_mul_pi]
    rw [h4pi]; simp
  have hsc : ∫ x in (0 : ℝ)..(2 * π), sin x * cos x = 0 := by
    have hd : ∀ x ∈ uIcc (0 : ℝ) (2 * π),
        HasDerivAt (fun t => sin t ^ 2 / 2) (sin x * cos x) x := fun x _ => by
      have h1 := ((Real.hasDerivAt_sin x).pow 2).div_const 2
      convert h1 using 1; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((Real.continuous_sin.mul Real.continuous_cos).intervalIntegrable _ _)]
    simp [Real.sin_two_pi]
  have hcs : ∫ x in (0 : ℝ)..(2 * π), cos x * sin x = 0 := by
    have h : (fun x => cos x * sin x) = fun x => sin x * cos x := funext fun x => mul_comm _ _
    rw [h, hsc]
  unfold fourierCosCoeff fourierSinCoeff modeFun
  simp only [Nat.one_ne_zero, ↓reduceIte, Nat.cast_one, one_mul]
  constructor
  · have hfn : (fun x => (-(cos x * A y) + sin x * B y) * cos x) =
        fun x => (-A y) * (cos x * cos x) + B y * (sin x * cos x) := funext fun x => by ring
    have hi1 : IntervalIntegrable (fun x => (-A y) * (cos x * cos x)) volume 0 (2 * π) :=
      ((Real.continuous_cos.mul Real.continuous_cos).intervalIntegrable _ _).const_mul (-A y)
    have hi2 : IntervalIntegrable (fun x => B y * (sin x * cos x)) volume 0 (2 * π) :=
      ((Real.continuous_sin.mul Real.continuous_cos).intervalIntegrable _ _).const_mul (B y)
    rw [hfn, intervalIntegral.integral_add hi1 hi2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hcos_sq, hsc]
    field_simp [pi_pos.ne']; ring
  · have hfn : (fun x => (-(cos x * A y) + sin x * B y) * sin x) =
        fun x => (-A y) * (cos x * sin x) + B y * (sin x * sin x) := funext fun x => by ring
    have hi1 : IntervalIntegrable (fun x => (-A y) * (cos x * sin x)) volume 0 (2 * π) :=
      ((Real.continuous_cos.mul Real.continuous_sin).intervalIntegrable _ _).const_mul (-A y)
    have hi2 : IntervalIntegrable (fun x => B y * (sin x * sin x)) volume 0 (2 * π) :=
      ((Real.continuous_sin.mul Real.continuous_sin).intervalIntegrable _ _).const_mul (B y)
    rw [hfn, intervalIntegral.integral_add hi1 hi2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hcs, hsin_sq]
    field_simp [pi_pos.ne']; ring

/-- Parity of `fourierCosCoeff` and `fourierSinCoeff` for an `OddGraph` `PerX 1` function. -/
lemma fourierCoeff_oddGraph_parity {f : ℝ × ℝ → ℝ} (hodd : OddGraph f) (hper : PerX 1 f)
    (k : ℕ) (y : ℝ) :
    -fourierCosCoeff k f (-y) = -(-fourierCosCoeff k f y) ∧
    fourierSinCoeff k f (-y) = fourierSinCoeff k f y := by
  have hshift_periodic : ∀ (T : ℝ) (g : ℝ → ℝ), (∀ x, g (x + T) = g x) →
      ∫ x in (0 : ℝ)..T, g (-x) = ∫ x in (0 : ℝ)..T, g x := by
    intro T g hg
    have h1 : ∫ x in (0 : ℝ)..T, g (-x) = ∫ x in (-T)..(0 : ℝ), g x := by
      have := intervalIntegral.integral_comp_neg (f := g) (a := 0) (b := T)
      rwa [neg_zero] at this
    have h2 : ∫ x in (-T)..(0 : ℝ), g (x + T) = ∫ x in (0 : ℝ)..T, g x := by
      have := intervalIntegral.integral_comp_add_right (f := g) (a := -T) (b := 0) T
      simpa only [neg_add_cancel, zero_add] using this
    rw [h1, ← h2]
    exact intervalIntegral.integral_congr fun x _ => (hg x).symm
  have hshift_cos : ∫ x in (0 : ℝ)..(2 * π), f (x, -y) * cos ((k : ℝ) * x) =
      -(∫ x in (0 : ℝ)..(2 * π), f (x, y) * cos ((k : ℝ) * x)) := by
    have h1 : (fun x => f (x, -y) * cos ((k : ℝ) * x)) = fun x => -(f (-x, y) * cos ((k : ℝ) * (-x))) :=
      funext fun x => by
        have ho := hodd (-x, y)
        simp only [Prod.neg_mk, neg_neg] at ho
        rw [ho, mul_neg, Real.cos_neg]; ring
    rw [h1, intervalIntegral.integral_neg]
    refine congrArg Neg.neg ?_
    exact hshift_periodic (2 * π) (fun x => f (x, y) * cos ((k : ℝ) * x)) fun x => by
      have hp := hper (x, y); rw [mul_one] at hp
      have harg : (k : ℝ) * (x + 2 * π) = (k : ℝ) * x + (k : ℕ) * (2 * π) := by ring
      rw [hp, harg, Real.cos_add_nat_mul_two_pi]
  have hshift_sin : ∫ x in (0 : ℝ)..(2 * π), f (x, -y) * sin ((k : ℝ) * x) =
      ∫ x in (0 : ℝ)..(2 * π), f (x, y) * sin ((k : ℝ) * x) := by
    have h1 : (fun x => f (x, -y) * sin ((k : ℝ) * x)) = fun x => f (-x, y) * sin ((k : ℝ) * (-x)) :=
      funext fun x => by
        have ho := hodd (-x, y)
        simp only [Prod.neg_mk, neg_neg] at ho
        rw [ho, mul_neg, Real.sin_neg]; ring
    rw [h1]
    exact hshift_periodic (2 * π) (fun x => f (x, y) * sin ((k : ℝ) * x)) fun x => by
      have hp := hper (x, y); rw [mul_one] at hp
      have harg : (k : ℝ) * (x + 2 * π) = (k : ℝ) * x + (k : ℕ) * (2 * π) := by ring
      rw [hp, harg, Real.sin_add_nat_mul_two_pi]
  constructor
  · unfold fourierCosCoeff; rw [hshift_cos]; ring
  · unfold fourierSinCoeff; rw [hshift_sin]

/-- `modeFun k A B` is a trigonometric polynomial of degree at most `j` whenever `k ≤ j`. -/
lemma isTrigPolyX_modeFun {k j : ℕ} (hkj : k ≤ j) (A B : ℝ → ℝ) :
    IsTrigPolyX j (modeFun k A B) := by
  classical
  refine ⟨fun l y => if l = k then -A y else 0, fun l y => if l = k then B y else 0, fun q => ?_⟩
  have hmem : k ∈ Finset.range (j + 1) := Finset.mem_range.mpr (by omega)
  rw [Finset.sum_eq_single k]
  · simp [modeFun]; ring
  · intro l _ hlk; simp [hlk]
  · intro hk; exact absurd hmem hk

/-- Continuous function on compact `P.E` belongs to `L²(volume.restrict P.E)`. -/
lemma memLp_two_of_continuousOn_E {P : Profile} (hlo : 0 < P.lo) {f : ℝ → ℝ}
    (hf : ContinuousOn f P.E) : MemLp f 2 (volume.restrict P.E) := by
  have hE_comp : IsCompact P.E := by
    rw [WaveCosine.profile_E_eq_union hlo]; exact isCompact_Icc.union isCompact_Icc
  have hE_meas : MeasurableSet P.E := WaveCosine.measurableSet_profile_E hlo
  obtain ⟨M, hM⟩ := hE_comp.exists_bound_of_continuousOn hf
  have hfin : IsFiniteMeasure (volume.restrict P.E) := ⟨by
    rw [Measure.restrict_apply_univ]; exact hE_comp.measure_lt_top⟩
  exact MemLp.of_bound (hf.aestronglyMeasurable hE_meas) (max M 0)
    ((ae_restrict_iff' hE_meas).mpr (Eventually.of_forall fun y hy => (hM y hy).trans (le_max_left _ _)))

/-- `PerX 1` for `remOpStrip`. -/
lemma perX_one_remOpStrip {P : Profile} {lam : ℝ} {n : ℕ} {Z h : ℝ × ℝ → ℝ}
    (hZ : PerX 1 Z) (hh : PerX 1 h) : PerX 1 (remOpStrip P lam n Z h) := fun a => by
  unfold remOpStrip
  refine congrArg (fun (F : ℝ → ℝ) => ∫ y' in P.E, F y') (funext fun y' => ?_)
  have hshift := MeasureTheory.integral_add_right_eq_self (μ := (volume : Measure ℝ))
    (fun x' : ℝ => remKer n ((a.1 + 2 * π * 1 - x') / lam) (a.2 - y')
      (Z (a.1 + 2 * π * 1, a.2) - Z (x', y')) * (P.p y' * h (x', y')) / lam) (2 * π * 1)
  rw [← hshift]
  refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun x' => ?_)
  dsimp only
  rw [add_sub_add_right_eq_sub, hZ (a.1, a.2), hZ (x', y'), hh (x', y')]

/-- `PerX 1` for `deriv (fun x => f (x, y)) x`. -/
lemma perX_one_deriv_x {f : ℝ × ℝ → ℝ} (hf : PerX 1 f) :
    PerX 1 (fun q => deriv (fun x => f (x, q.2)) q.1) := fun q => by
  have hfn : (fun x => f (x + 2 * π * 1, q.2)) = fun x => f (x, q.2) :=
    funext fun x => hf (x, q.2)
  have h1 := congrArg (fun g => deriv g q.1) hfn
  rwa [deriv_comp_add_const (f := fun x => f (x, q.2)) (2 * π * 1)] at h1

/-- `PerX 1` for `stripPolyTail` and `stripRemTerm`. -/
lemma perX_one_stripTail_add_rem {P : Profile} {lam : ℝ} {n : ℕ} {Zc : ℕ → ℝ × ℝ → ℝ} {r : ℝ}
    (hZc_per : ∀ j ∈ Finset.Icc 1 n, PerX 1 (Zc j)) :
    PerX 1 (fun a => -(stripPolyTail P lam n Zc r a +
      stripRemTerm P lam n (fun q => ∑ j ∈ Finset.Icc 1 n, r ^ j * Zc j q) a)) := by
  have hZ_per : PerX 1 (fun q => ∑ j ∈ Finset.Icc 1 n, r ^ j * Zc j q) := fun q =>
    Finset.sum_congr rfl fun j hj => by rw [hZc_per j hj q]
  have hZx_per := perX_one_deriv_x hZ_per
  intro a
  refine congrArg Neg.neg (congrArg₂ (· + ·) ?_ ?_)
  · unfold stripPolyTail
    refine congrArg (lam * ·) (Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun α hα =>
      Finset.sum_congr rfl fun k hk => ?_)
    have hαi : ∀ i : Fin p, α i ∈ Finset.Icc 1 n := fun i => Fintype.mem_piFinset.mp hα i
    split_ifs
    · have hm1 := perX_one_multiOpStrip (P := P) (lam := lam)
        (fun i => hZc_per (α i) (hαi i)) (perX_one_deriv_x (hZc_per k hk)) a
      have hm2 := perX_one_multiOpStrip (P := P) (lam := lam)
        (fun i => hZc_per (α i) (hαi i)) (h := fun _ => (1 : ℝ)) (fun _ => rfl) a
      have hd := perX_one_deriv_x (hZc_per k hk) a
      dsimp only at hd
      rw [hm1, hm2, hd]
    · rfl
  · unfold stripRemTerm
    have hr1 := perX_one_remOpStrip (P := P) (lam := lam) (n := n) hZ_per hZx_per a
    have hr2 := perX_one_remOpStrip (P := P) (lam := lam) (n := n) hZ_per (h := fun _ => (1 : ℝ)) (fun _ => rfl) a
    have hd := hZx_per a
    dsimp only at hd
    rw [hr1, hr2, hd]

/-- `PerX 1` for `seriesDot - graphRHS` on the square torus. -/
lemma perX_one_torus_residual {n : ℕ} {Zc : ℕ → ℝ × ℝ → ℝ} {μ r : ℝ} {u : ℝ × ℝ → ℝ × ℝ}
    (hZc_per : ∀ j ∈ Finset.Icc 1 n, PerX 1 (Zc j))
    (hu_per : Periodic2 u) :
    PerX 1 (fun p => (∑ j ∈ Finset.Icc 1 n, (j : ℝ) * μ * r ^ j * Zc j p) -
      graphRHS 1 0 (fun _ => 0) u (fun q => ∑ j ∈ Finset.Icc 1 n, r ^ j * Zc j q) p) := by
  have hZ_per : PerX 1 (fun q => ∑ j ∈ Finset.Icc 1 n, r ^ j * Zc j q) := fun q =>
    Finset.sum_congr rfl fun j hj => by rw [hZc_per j hj q]
  have hZx_per := perX_one_deriv_x hZ_per
  intro p
  refine congrArg₂ (· - ·) (Finset.sum_congr rfl fun j hj => by rw [hZc_per j hj p]) ?_
  unfold graphRHS graphA graphC
  have hp1 : (p.1 + 2 * π * 1) / 1 = p.1 / 1 + 2 * π := by ring
  have hZp := hZ_per p
  have hZxp := hZx_per p
  dsimp only at hZp hZxp ⊢
  rw [hZp, hZxp, hp1, (hu_per (p.1 / 1) (p.2 + ∑ j ∈ Finset.Icc 1 n, r ^ j * Zc j p)).1]

/-- Cumulative inductive `C^i` bound sequence `B_lvl_aux C1 Cmode Cf K i`. -/
private def bLvl (C1 : ℕ → ℝ) (Cmode Cf : ℕ → ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | 1, i => max (C1 i) 0
  | K + 2, i => max (bLvl C1 Cmode Cf (K + 1) i)
      (((K + 2 : ℕ) : ℝ) * Cmode (K + 2) i *
        (2 * (Cf (K + 2) i * (1 + bLvl C1 Cmode Cf (K + 1) (i + 4)) ^ (K + 2))))

private lemma bLvl_nonneg (C1 : ℕ → ℝ) (Cmode Cf : ℕ → ℕ → ℝ) (K i : ℕ) :
    0 ≤ bLvl C1 Cmode Cf K i := by
  induction K generalizing i with
  | zero => exact le_rfl
  | succ K ih =>
    cases K with
    | zero => exact le_max_right _ _
    | succ K => exact (ih i).trans (le_max_left _ _)

private lemma bLvl_mono (C1 : ℕ → ℝ) (Cmode Cf : ℕ → ℕ → ℝ) {K₁ K₂ : ℕ} (hK : K₁ ≤ K₂) (i : ℕ) :
    bLvl C1 Cmode Cf K₁ i ≤ bLvl C1 Cmode Cf K₂ i := by
  induction K₂ with
  | zero =>
    have h0 : K₁ = 0 := Nat.le_zero.mp hK
    subst h0; exact le_rfl
  | succ K ih =>
    rcases Nat.eq_or_lt_of_le hK with rfl | hlt
    · exact le_rfl
    · refine (ih (Nat.lt_succ_iff.mp hlt)).trans ?_
      cases K with
      | zero => exact le_max_right _ _
      | succ K => exact le_max_left _ _

private lemma bLvl_step_ge (C1 : ℕ → ℝ) (Cmode Cf : ℕ → ℕ → ℝ) (K i : ℕ) :
    ((K + 2 : ℕ) : ℝ) * Cmode (K + 2) i *
      (2 * (Cf (K + 2) i * (1 + bLvl C1 Cmode Cf (K + 1) (i + 4)) ^ (K + 2))) ≤
    bLvl C1 Cmode Cf (K + 2) i :=
  le_max_right _ _

/-! ### Section 3: Lemma `l:series` in the strip (`series_strip_core`) -/

/-- Core proof of **Lemma `l:series`** (`SQG.series`) in the strip (`sqg.tex` l.1533–1577). -/
theorem series_strip_core (ϱ : GevreyBump) {S : Shear} {c C : ℝ} (hS : GoodShear S c C) (m A : ℕ) :
    ∃ (n : ℕ) (Cb : ℕ → ℝ) (Cm L₀ : ℝ), ∀ (L lamf : ℝ) (q Pv : ℝ → ℝ), L₀ ≤ L →
      S.IsCritical lamf 0 (L ^ 12)⁻¹ q Pv → S.lamC / 2 ≤ lamf → lamf < S.lamC →
      ∃ Zc : ℕ → ℝ × ℝ → ℝ,
        (∀ a : ℝ × ℝ, a.2 ∈ S.P.E →
          Zc 1 a = -(cos a.1 * z1Fre S lamf (L ^ 12)⁻¹ q Pv a.2) +
            sin a.1 * z1Fim S lamf (L ^ 12)⁻¹ q Pv a.2) ∧
        (∀ j, SmoothBdd S.P (Zc j) ∧ OddGraph (Zc j) ∧ IsTrigPolyX j (Zc j)) ∧
        (∀ i j : ℕ, 1 ≤ j → j ≤ n →
          CmLe S.P i (Zc j) (Cb i * (L ^ 12) ^ (2 * ((j - 1) / 2)))) ∧
        ∀ r : ℝ, 0 < r → r ≤ (L ^ 22)⁻¹ →
          CmLe S.P m (fun a => (∑ j ∈ Finset.Icc 1 n, r ^ j * Zc j a) - r * Zc 1 a)
            (Cm * (r ^ 2 + r ^ 3 * (L ^ 12) ^ 2)) ∧
          HmLe 1 S.P m (fun a => (∑ j ∈ Finset.Icc 1 n, (j : ℝ) * (lamf * (L ^ 12)⁻¹) * r ^ j * Zc j a) -
            graphF ϱ none S.P lamf 0 (fun _ => 0) (fun q => ∑ j ∈ Finset.Icc 1 n, r ^ j * Zc j q) a)
            (r / L ^ A) := by
  have hP : S.P.IsStrip := hS.strip
  have hlo : 0 < S.P.lo := hP.lo_pos
  have hlt : S.P.lo < S.P.hi := hP.lo_lt_hi
  have hlamC : 0 < S.lamC := (blocks_crossing hS 0 le_rfl).1
  have hlam1_pos : 0 < S.lamC / 2 := by positivity
  have hlam12 : S.lamC / 2 ≤ S.lamC := by linarith
  have hU_odd : ∀ y : ℝ, S.U (-y) = -S.U y := fun y => by
    rw [hS.hU]; unfold stripU
    have hp_odd : ∀ z : ℝ, S.P.p (-z) = -S.P.p z := fun z => by simp [Profile.p, Real.sign_neg, hP.φ_even]
    have h1 : ∫ z : ℝ, Real.log |-y - z| * S.P.p z = ∫ z : ℝ, -(Real.log |y - z| * S.P.p z) := by
      rw [← MeasureTheory.integral_neg_eq_self (fun z => Real.log |-y - z| * S.P.p z)]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      dsimp only; rw [show -y - -z = -(y - z) by ring, abs_neg, hp_odd z]; ring
    rw [h1, integral_neg]; ring
  set n : ℕ := max 2 (A + 2)
  have hn1 : 1 ≤ n := by omega
  have hnA : A + 2 ≤ n := le_max_right _ _
  -- Step 1: Uniform constants independent of `L, lamf, q, Pv`
  choose C1_raw hC1_raw using fun i : ℕ => WaveZ1.Z1_bounds_strip_unif hS i
  have hsm_ex : ∀ (j k : ℕ), 2 ≤ j → 1 ≤ k →
      ∃ p : ℝ × (ℕ → ℝ), 1 ≤ p.1 ∧ (∀ i, 0 < p.2 i) ∧
        ∀ (L lamf : ℝ) (q Pv : ℝ → ℝ), p.1 ≤ L →
          S.IsCritical lamf 0 (L ^ 12)⁻¹ q Pv → S.lamC / 2 ≤ lamf → lamf < S.lamC →
          ∀ (g₁ g₂ : ℝ → ℝ),
            (∀ y, g₁ (-y) = -g₁ y) → (∀ y, g₂ (-y) = g₂ y) →
            (∀ s : ℕ, ContDiffOn ℝ s g₁ S.P.E ∧ ContDiffOn ℝ s g₂ S.P.E) →
            ∃ A B : ℝ → ℝ,
              (∀ y, A (-y) = -A y) ∧ (∀ y, B (-y) = B y) ∧
              (∀ a : ℝ × ℝ, a.2 ∈ S.P.E →
                (j : ℝ) * (lamf * (L ^ 12)⁻¹) * modeFun k A B a -
                  flatL ϱ S.P lamf 0 (modeFun k A B) a = modeFun k g₁ g₂ a) ∧
              ∀ (s : ℕ) (Mg : ℝ), 0 ≤ Mg →
                (∀ i ≤ s + 3, ∀ y ∈ S.P.E,
                  |iteratedDerivWithin i g₁ S.P.E y| ≤ Mg ∧ |iteratedDerivWithin i g₂ S.P.E y| ≤ Mg) →
                let fac : ℝ := if k = 1 then (L ^ 12) ^ 2 else 1
                ContDiffOn ℝ s A S.P.E ∧ ContDiffOn ℝ s B S.P.E ∧
                (∀ i ≤ s, ∀ y ∈ S.P.E,
                  |iteratedDerivWithin i A S.P.E y| ≤ p.2 s * fac * Mg ∧
                  |iteratedDerivWithin i B S.P.E y| ≤ p.2 s * fac * Mg) ∧
                CmLe S.P s (modeFun k A B) (p.2 s * fac * Mg) := fun j k hj hk => by
    obtain ⟨L₀', Cmode', hL1, hCp, hsol⟩ := solve_mode_strip ϱ hS hj hk
    exact ⟨⟨L₀', Cmode'⟩, hL1, hCp, hsol⟩
  choose smData hsmData using fun p : {p : ℕ × ℕ // 2 ≤ p.1 ∧ 1 ≤ p.2} => hsm_ex p.1.1 p.1.2 p.2.1 p.2.2
  let smL : ℕ → ℕ → ℝ := fun j k => if h : 2 ≤ j ∧ 1 ≤ k then (smData ⟨(j, k), h⟩).1 else 0
  let smC : ℕ → ℕ → ℕ → ℝ := fun j k i => if h : 2 ≤ j ∧ 1 ≤ k then (smData ⟨(j, k), h⟩).2 i else 0
  have hsmL_nn : ∀ j k, 0 ≤ smL j k := fun j k => by
    dsimp only [smL]; split_ifs with h; exact le_trans zero_le_one (hsmData ⟨(j, k), h⟩).1; exact le_rfl
  have hsmC_nn : ∀ j k i, 0 ≤ smC j k i := fun j k i => by
    dsimp only [smC]; split_ifs with h; exact ((hsmData ⟨(j, k), h⟩).2.1 i).le; exact le_rfl
  let L_solve : ℝ := max 1 (∑ j ∈ Finset.Icc 2 n, ∑ k ∈ Finset.Icc 1 j, smL j k)
  have hL_solve_ge : ∀ j ∈ Finset.Icc 2 n, ∀ k ∈ Finset.Icc 1 j, ∀ h : 2 ≤ j ∧ 1 ≤ k,
      (smData ⟨(j, k), h⟩).1 ≤ L_solve := fun j hj k hk h => by
    have hinner : smL j k ≤ ∑ k' ∈ Finset.Icc 1 j, smL j k' :=
      Finset.single_le_sum (fun k' _ => hsmL_nn j k') hk
    have houter : (∑ k' ∈ Finset.Icc 1 j, smL j k') ≤ ∑ j' ∈ Finset.Icc 2 n, ∑ k' ∈ Finset.Icc 1 j', smL j' k' :=
      Finset.single_le_sum (fun j' _ => Finset.sum_nonneg fun k' _ => hsmL_nn j' k') hj
    have heq : smL j k = (smData ⟨(j, k), h⟩).1 := dite_eq_left h
    rw [← heq]; exact (hinner.trans houter).trans (le_max_right _ _)
  let CmodeMax : ℕ → ℕ → ℝ := fun j i => ∑ k ∈ Finset.Icc 1 j, smC j k i
  have hCmodeMax_nn : ∀ j i, 0 ≤ CmodeMax j i := fun j i => Finset.sum_nonneg fun k _ => hsmC_nn j k i
  have hCmode_le : ∀ j k i (h : 2 ≤ j ∧ 1 ≤ k), k ∈ Finset.Icc 1 j →
      (smData ⟨(j, k), h⟩).2 i ≤ CmodeMax j i := fun j k i h hk => by
    have h1 : smC j k i ≤ CmodeMax j i := Finset.single_le_sum (fun k' _ => hsmC_nn j k' i) hk
    rwa [show smC j k i = (smData ⟨(j, k), h⟩).2 i from dite_eq_left h] at h1
  choose Cf_raw hCf_raw using fun p : {p : ℕ × ℕ // 2 ≤ p.1} =>
    stripForcing_CmLe hP hlam1_pos hlam12 p.1.1 (p.1.2 + 3) p.2
  let Cf : ℕ → ℕ → ℝ := fun j i => if h : 2 ≤ j then Cf_raw ⟨(j, i), h⟩ else 0
  have hCf_nn : ∀ j i, 0 ≤ Cf j i := fun j i => by
    dsimp only [Cf]; split_ifs with h; exact (hCf_raw ⟨(j, i), h⟩).1.le; exact le_rfl
  let B_lvl : ℕ → ℕ → ℝ := bLvl C1_raw CmodeMax Cf
  have hB_nn : ∀ K i, 0 ≤ B_lvl K i := bLvl_nonneg C1_raw CmodeMax Cf
  have hB_mono : ∀ {K₁ K₂ : ℕ}, K₁ ≤ K₂ → ∀ i, B_lvl K₁ i ≤ B_lvl K₂ i := bLvl_mono C1_raw CmodeMax Cf
  set Cb : ℕ → ℝ := B_lvl n
  have hCb_nn : ∀ i, 0 ≤ Cb i := fun i => hB_nn n i
  obtain ⟨Ct, Cr, hCt_pos, hCr_pos, htr⟩ := strip_tail_rem_CmLe hP hlam1_pos hlam12 n m hn1
  set V : ℝ := 4 * π * (S.P.hi - S.P.lo)
  have hV_pos : 0 < V := mul_pos (mul_pos (by norm_num) pi_pos) (by linarith)
  set C_res : ℝ := ((m + 1 : ℝ) * √V) *
    (Ct * (1 + Cb (m + 1)) ^ (n + 1) + Cr * (1 + Cb (m + 1)) ^ (n + m + 2))
  set M_small_fac : ℝ := (n : ℝ) * Cb 1
  have hM_small_nn : 0 ≤ M_small_fac := mul_nonneg (Nat.cast_nonneg n) (hCb_nn 1)
  set L_small : ℝ := max (4 * M_small_fac / S.P.lo + 1) (4 * M_small_fac * (S.lamC + 1) + 1)
  set L₀ : ℝ := max (max L_solve L_small) (max 1 (C_res + 1))
  set Cm : ℝ := (n : ℝ) * Cb m
  refine ⟨n, Cb, Cm, L₀, fun L lamf q Pv hL hcrit hnear hlt_lam => ?_⟩
  have hL_solve : L_solve ≤ L := ((le_max_left _ _).trans (le_max_left _ _)).trans hL
  have hL_small : L_small ≤ L := ((le_max_right _ _).trans (le_max_left _ _)).trans hL
  have hL1 : 1 ≤ L := ((le_max_left _ _).trans (le_max_right _ _)).trans hL
  have hL_res : C_res + 1 ≤ L := ((le_max_right _ _).trans (le_max_right _ _)).trans hL
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one hL1
  have hL12_ge1 : (1 : ℝ) ≤ L ^ 12 := one_le_pow₀ hL1
  have hlam_pos : 0 < lamf := lt_of_lt_of_le hlam1_pos hnear
  set μ : ℝ := (L ^ 12)⁻¹
  let idx : ℕ → Finset ℕ := fun j => (Finset.Icc 1 j).filter (fun k => k % 2 = j % 2)
  -- Step 2: Construct `Zc 1..K` inductively for `1 ≤ K ≤ n`!
  have hind : ∀ K : ℕ, 1 ≤ K → K ≤ n →
      ∃ (Zc : ℕ → ℝ × ℝ → ℝ) (A B : ℕ → ℕ → ℝ → ℝ),
        (∀ a : ℝ × ℝ, a.2 ∈ S.P.E → Zc 1 a = modeFun 1 (z1Fre S lamf μ q Pv) (z1Fim S lamf μ q Pv) a) ∧
        (∀ j, 1 ≤ j → j ≤ K →
          Zc j = (fun q' => ∑ k ∈ idx j, modeFun k (A j k) (B j k) q') ∧
          (∀ k ∈ idx j, (∀ y, A j k (-y) = -A j k y) ∧ (∀ y, B j k (-y) = B j k y) ∧
            SmoothBdd S.P (modeFun k (A j k) (B j k)) ∧
            MemLp (A j k) 2 (volume.restrict S.P.E) ∧
            MemLp (B j k) 2 (volume.restrict S.P.E)) ∧
          (∀ i, CmLe S.P i (Zc j) (B_lvl K i * (L ^ 12) ^ (2 * ((j - 1) / 2))))) ∧
        (∀ j, 2 ≤ j → j ≤ K → ∀ a : ℝ × ℝ, a.2 ∈ S.P.E →
          (j : ℝ) * (lamf * μ) * Zc j a -
            (∑ k ∈ idx j, flatL ϱ S.P lamf 0 (modeFun k (A j k) (B j k)) a) =
            stripForcing S.P lamf Zc j a) := by
    intro K
    induction K with
    | zero => intro h1; omega
    | succ K ih =>
      intro hK1 hKn
      cases K with
      | zero =>
        -- Base case `K = 1`: `Zc 1 = Z1`
        set A1 : ℝ → ℝ := z1Fre S lamf μ q Pv
        set B1 : ℝ → ℝ := z1Fim S lamf μ q Pv
        have hidx1 : idx 1 = {1} := by decide
        have hZ1_cm : ∀ i, CmLe S.P i (modeFun 1 A1 B1) (B_lvl 1 i) := fun i => by
          have h1 := hC1_raw i L lamf q Pv hL1 hcrit hnear hlt_lam
          have heq : (fun a : ℝ × ℝ =>
              -(cos a.1 * (μ * (S.Gev lamf (fun t => S.P.φ t * q t) |a.2| * S.U a.2 -
                μ * (Real.sign a.2 * S.God lamf (fun t => S.P.φ t * Pv t) |a.2|)) /
                (S.U a.2 ^ 2 + μ ^ 2))) +
              sin a.1 * (μ * (Real.sign a.2 * S.God lamf (fun t => S.P.φ t * Pv t) |a.2| * S.U a.2 +
                μ * S.Gev lamf (fun t => S.P.φ t * q t) |a.2|) /
                (S.U a.2 ^ 2 + μ ^ 2))) = modeFun 1 A1 B1 := by
            funext a; unfold modeFun A1 B1 z1Fre z1Fim; simp only [Nat.cast_one, one_mul]
          rw [heq] at h1
          exact CmLe_mono (le_max_left _ _) h1
        have hAB1_cd : ContDiffOn ℝ 1 A1 S.P.E ∧ ContDiffOn ℝ 1 B1 S.P.E := by
          have hfc := contDiffOn_fourierCoeff hlo hlt 1 (hB_nn 1 1) (hZ1_cm 1)
          have hAeq : A1 = fun y => -fourierCosCoeff 1 (modeFun 1 A1 B1) y :=
            funext fun y => (fourierCoeff_modeFun_one A1 B1 y).1.symm
          have hBeq : B1 = fourierSinCoeff 1 (modeFun 1 A1 B1) :=
            funext fun y => (fourierCoeff_modeFun_one A1 B1 y).2.symm
          exact ⟨by rw [hAeq]; exact hfc.1.neg, by rw [hBeq]; exact hfc.2.1⟩
        refine ⟨fun _ => modeFun 1 A1 B1, fun _ _ => A1, fun _ _ => B1, fun _ _ => rfl, ?_, fun j hj2 hj1 => by omega⟩
        intro j hj1 hjle
        have hj : j = 1 := by omega
        subst hj
        refine ⟨by funext a; rw [hidx1, Finset.sum_singleton], ?_, fun i => by simpa using hZ1_cm i⟩
        intro k hk
        rw [hidx1, Finset.mem_singleton] at hk; subst hk
        exact ⟨fun y => (z1_parity S hU_odd lamf μ q Pv y).1,
          fun y => (z1_parity S hU_odd lamf μ q Pv y).2,
          fun i => ⟨B_lvl 1 i, hZ1_cm i⟩,
          memLp_two_of_continuousOn_E hlo hAB1_cd.1.continuousOn,
          memLp_two_of_continuousOn_E hlo hAB1_cd.2.continuousOn⟩
      | succ K =>
        -- Inductive step `K + 1 → J := K + 2` with `2 ≤ J ≤ n`
        set J : ℕ := K + 2
        have hJ2 : 2 ≤ J := by omega
        obtain ⟨Zc, A, B, hZ1_eq, hZc_prop, hZc_pde⟩ := ih (by omega) (by omega)
        have hZc_odd : ∀ j, 1 ≤ j → j < J → OddGraph (Zc j) := fun j hj1 hjJ => by
          have hp := hZc_prop j hj1 (by omega)
          rw [hp.1]; intro q'; rw [← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun k hk => oddGraph_modeFun (hp.2.1 k hk).1 (hp.2.1 k hk).2.1 q'
        have hZc_per : ∀ j, 1 ≤ j → j < J → PerX 1 (Zc j) := fun j hj1 hjJ => by
          have hp := hZc_prop j hj1 (by omega)
          rw [hp.1]; intro q'
          exact Finset.sum_congr rfl fun k _ => perX_one_modeFun k (A j k) (B j k) q'
        have hZc_half : ∀ j, 1 ≤ j → j < J → ∀ q' : ℝ × ℝ, Zc j (q'.1 + π, q'.2) = (-1 : ℝ) ^ j * Zc j q' := by
          intro j hj1 hjJ q'
          have hp := hZc_prop j hj1 (by omega)
          rw [hp.1, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k hk => ?_
          rw [half_shift_modeFun]
          have hpar : k % 2 = j % 2 := (Finset.mem_filter.mp hk).2
          have hpow : (-1 : ℝ) ^ k = (-1 : ℝ) ^ j := by
            rw [neg_one_pow_eq_pow_mod_two, hpar, ← neg_one_pow_eq_pow_mod_two]
          rw [hpow]
        have hZc_tp : ∀ j, 1 ≤ j → j < J → IsTrigPolyX j (Zc j) := fun j hj1 hjJ => by
          have hp := hZc_prop j hj1 (by omega)
          rw [hp.1]
          exact IsTrigPolyX.sum (idx j) _ _ fun k hk =>
            isTrigPolyX_modeFun (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).2 _ _
        set FJ : ℝ × ℝ → ℝ := stripForcing S.P lamf Zc J
        have hFJ_symm := stripForcing_symm hP hlam_pos hJ2
          (MZ := fun j => B_lvl (K + 1) 1 * (L ^ 12) ^ (2 * ((j - 1) / 2)))
          (fun j _ _ => mul_nonneg (hB_nn (K + 1) 1) (by positivity))
          (fun j hj1 hjJ => (hZc_prop j hj1 (by omega)).2.2 1)
          hZc_odd hZc_per hZc_half hZc_tp
        have hFJ_mean := stripForcing_zero_mean ϱ hS hlam_pos hJ2 Zc idx A B
          (fun j hj1 hjJ => (hZc_prop j hj1 (by omega)).1)
          (fun j hj1 hjJ k hk => (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).1)
          (fun j hj1 hjJ k hk => ((hZc_prop j hj1 (by omega)).2.1 k hk).1)
          (fun j hj1 hjJ k hk => ((hZc_prop j hj1 (by omega)).2.1 k hk).2.1)
          (fun j hj1 hjJ k hk => ((hZc_prop j hj1 (by omega)).2.1 k hk).2.2.1)
          (fun j hj1 hjJ k hk => ((hZc_prop j hj1 (by omega)).2.1 k hk).2.2.2.1)
          (fun j hj1 hjJ k hk => ((hZc_prop j hj1 (by omega)).2.1 k hk).2.2.2.2)
        have hFJ_cm : ∀ i : ℕ, CmLe S.P (i + 3) FJ
            (Cf J i * (1 + B_lvl (K + 1) (i + 4)) ^ J * (L ^ 12) ^ (2 * ((J - 2) / 2))) := fun i => by
          have h1 := (hCf_raw ⟨(J, i), hJ2⟩).2 hnear hlt_lam.le hL1 (hB_nn (K + 1) (i + 4))
            (fun j hj1 hjJ => by
              have hjJ' : j < J := hjJ
              exact (hZc_prop j hj1 (by omega)).2.2 (i + 4))
          have hCf_eq : Cf J i = Cf_raw ⟨(J, i), hJ2⟩ := dite_eq_left hJ2
          rw [hCf_eq]; exact h1
        have hmode_sol : ∀ k ∈ idx J, ∃ p : (ℝ → ℝ) × (ℝ → ℝ),
            (∀ y, p.1 (-y) = -p.1 y) ∧ (∀ y, p.2 (-y) = p.2 y) ∧
            (∀ a : ℝ × ℝ, a.2 ∈ S.P.E →
              (J : ℝ) * (lamf * μ) * modeFun k p.1 p.2 a -
                flatL ϱ S.P lamf 0 (modeFun k p.1 p.2) a =
                modeFun k (fun y => -fourierCosCoeff k FJ y) (fun y => fourierSinCoeff k FJ y) a) ∧
            (∀ i : ℕ, ContDiffOn ℝ i p.1 S.P.E ∧ ContDiffOn ℝ i p.2 S.P.E ∧
              CmLe S.P i (modeFun k p.1 p.2)
                (CmodeMax J i * (2 * (Cf J i * (1 + B_lvl (K + 1) (i + 4)) ^ J)) *
                  (L ^ 12) ^ (2 * ((J - 1) / 2)))) := by
          intro k hk
          have hk_Icc : k ∈ Finset.Icc 1 J := (Finset.mem_filter.mp hk).1
          have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk_Icc).1
          have hk_par : k % 2 = J % 2 := (Finset.mem_filter.mp hk).2
          have hL_jk : (smData ⟨(J, k), ⟨hJ2, hk1⟩⟩).1 ≤ L :=
            (hL_solve_ge J (Finset.mem_Icc.mpr ⟨hJ2, hKn⟩) k hk_Icc ⟨hJ2, hk1⟩).trans hL_solve
          let g₁ : ℝ → ℝ := fun y => -fourierCosCoeff k FJ y
          let g₂ : ℝ → ℝ := fun y => fourierSinCoeff k FJ y
          have hg_cd : ∀ s : ℕ, ContDiffOn ℝ s g₁ S.P.E ∧ ContDiffOn ℝ s g₂ S.P.E := fun s => by
            have hfc := contDiffOn_fourierCoeff hlo hlt k (by
              have := hCf_nn J s; have := hB_nn (K + 1) (s + 4); positivity) (hFJ_cm s)
            exact ⟨(hfc.1.of_le (by exact_mod_cast Nat.le_add_right s 3)).neg,
              hfc.2.1.of_le (by exact_mod_cast Nat.le_add_right s 3)⟩
          obtain ⟨Ak, Bk, hAk_odd, hBk_even, hAk_eq, hAk_cm⟩ :=
            (hsmData ⟨(J, k), ⟨hJ2, hk1⟩⟩).2.2 L lamf q Pv hL_jk hcrit hnear hlt_lam g₁ g₂
              (fun y => (fourierCoeff_oddGraph_parity hFJ_symm.1 hFJ_symm.2.1 k y).1)
              (fun y => (fourierCoeff_oddGraph_parity hFJ_symm.1 hFJ_symm.2.1 k y).2)
              hg_cd
          refine ⟨⟨Ak, Bk⟩, hAk_odd, hBk_even, hAk_eq, fun i => ?_⟩
          set Mg : ℝ := 2 * (Cf J i * (1 + B_lvl (K + 1) (i + 4)) ^ J * (L ^ 12) ^ (2 * ((J - 2) / 2)))
          have hMg_nn : 0 ≤ Mg := by
            have := hCf_nn J i; have := hB_nn (K + 1) (i + 4); positivity
          have hfc := contDiffOn_fourierCoeff hlo hlt k (by
            have := hCf_nn J i; have := hB_nn (K + 1) (i + 4); positivity) (hFJ_cm i)
          have hgb : ∀ s ≤ i + 3, ∀ y ∈ S.P.E,
              |iteratedDerivWithin s g₁ S.P.E y| ≤ Mg ∧ |iteratedDerivWithin s g₂ S.P.E y| ≤ Mg := by
            intro s hs y hy
            have hb := hfc.2.2 s hs y hy
            have hneg_fn : g₁ = -(fourierCosCoeff k FJ) := rfl
            have hneg_d : iteratedDerivWithin s g₁ S.P.E y = -iteratedDerivWithin s (fourierCosCoeff k FJ) S.P.E y := by
              have hU := WaveZ1.uniqueDiffOn_profile_E hlo hlt
              rw [hneg_fn, iteratedDerivWithin, iteratedFDerivWithin_neg_apply hU hy]; rfl
            rw [hneg_d, abs_neg]
            exact hb
          obtain ⟨hA_cd, hB_cd, _, hmode_cm⟩ := hAk_cm i Mg hMg_nn hgb
          refine ⟨hA_cd, hB_cd, CmLe_mono ?_ hmode_cm⟩
          have hC_le := hCmode_le J k i ⟨hJ2, hk1⟩ hk_Icc
          have hfac_pow : (if k = 1 then (L ^ 12) ^ 2 else 1) * (L ^ 12) ^ (2 * ((J - 2) / 2)) ≤
              (L ^ 12) ^ (2 * ((J - 1) / 2)) := by
            split_ifs with hk_eq1
            · subst hk_eq1; rw [← pow_add]
              have hexp : 2 + 2 * ((J - 2) / 2) = 2 * ((J - 1) / 2) := by omega
              rw [hexp]
            · rw [one_mul]; exact pow_le_pow_right₀ hL12_ge1 (by omega)
          have hrew : (smData ⟨(J, k), ⟨hJ2, hk1⟩⟩).2 i * (if k = 1 then (L ^ 12) ^ 2 else 1) * Mg =
              (smData ⟨(J, k), ⟨hJ2, hk1⟩⟩).2 i * (2 * (Cf J i * (1 + B_lvl (K + 1) (i + 4)) ^ J)) *
                ((if k = 1 then (L ^ 12) ^ 2 else 1) * (L ^ 12) ^ (2 * ((J - 2) / 2))) := by
            dsimp only [Mg]; ring
          rw [hrew]
          have hCf_b_nn : 0 ≤ 2 * (Cf J i * (1 + B_lvl (K + 1) (i + 4)) ^ J) := by
            have := hCf_nn J i; have := hB_nn (K + 1) (i + 4); positivity
          exact mul_le_mul (mul_le_mul_of_nonneg_right hC_le hCf_b_nn) hfac_pow
            (by split_ifs <;> positivity) (mul_nonneg (hCmodeMax_nn J i) hCf_b_nn)
        classical
        choose AB_new hAB_new using fun k : {k // k ∈ idx J} => hmode_sol k.1 k.2
        let A_new : ℕ → ℝ → ℝ := fun k => if hk : k ∈ idx J then (AB_new ⟨k, hk⟩).1 else fun _ => 0
        let B_new : ℕ → ℝ → ℝ := fun k => if hk : k ∈ idx J then (AB_new ⟨k, hk⟩).2 else fun _ => 0
        let Z_new : ℝ × ℝ → ℝ := fun q' => ∑ k ∈ idx J, modeFun k (A_new k) (B_new k) q'
        let Zc' : ℕ → ℝ × ℝ → ℝ := fun j => if j = J then Z_new else Zc j
        let A' : ℕ → ℕ → ℝ → ℝ := fun j => if j = J then A_new else A j
        let B' : ℕ → ℕ → ℝ → ℝ := fun j => if j = J then B_new else B j
        have hZ_new_cm : ∀ i : ℕ, CmLe S.P i Z_new (B_lvl J i * (L ^ 12) ^ (2 * ((J - 1) / 2))) := fun i => by
          have hsum := CmLe_sum hlo hlt (idx J) (fun k => modeFun k (A_new k) (B_new k))
            (fun _ => CmodeMax J i * (2 * (Cf J i * (1 + B_lvl (K + 1) (i + 4)) ^ J)) *
              (L ^ 12) ^ (2 * ((J - 1) / 2)))
            (fun k hk => by
              simp only [A_new, B_new, hk, ↓reduceDIte]
              exact ((hAB_new ⟨k, hk⟩).2.2.2 i).2.2)
          refine CmLe_mono ?_ hsum
          rw [Finset.sum_const, nsmul_eq_mul]
          have hcard : ((idx J).card : ℝ) ≤ (J : ℝ) := by
            have hc : (idx J).card ≤ J := calc (idx J).card
                ≤ (Finset.Icc 1 J).card := Finset.card_le_card (Finset.filter_subset _ _)
              _ = J := by simp
            exact_mod_cast hc
          have hB_ge : (J : ℝ) * CmodeMax J i * (2 * (Cf J i * (1 + B_lvl (K + 1) (i + 4)) ^ J)) ≤ B_lvl J i :=
            bLvl_step_ge C1_raw CmodeMax Cf K i
          have hfac_nn : 0 ≤ CmodeMax J i * (2 * (Cf J i * (1 + B_lvl (K + 1) (i + 4)) ^ J)) :=
            mul_nonneg (hCmodeMax_nn J i) (by have := hCf_nn J i; have := hB_nn (K + 1) (i + 4); positivity)
          calc ((idx J).card : ℝ) * (CmodeMax J i * (2 * (Cf J i * (1 + B_lvl (K + 1) (i + 4)) ^ J)) *
                (L ^ 12) ^ (2 * ((J - 1) / 2)))
              ≤ (J : ℝ) * (CmodeMax J i * (2 * (Cf J i * (1 + B_lvl (K + 1) (i + 4)) ^ J)) *
                (L ^ 12) ^ (2 * ((J - 1) / 2))) :=
                mul_le_mul_of_nonneg_right hcard (mul_nonneg hfac_nn (by positivity))
            _ = ((J : ℝ) * CmodeMax J i * (2 * (Cf J i * (1 + B_lvl (K + 1) (i + 4)) ^ J))) *
                (L ^ 12) ^ (2 * ((J - 1) / 2)) := by ring
            _ ≤ B_lvl J i * (L ^ 12) ^ (2 * ((J - 1) / 2)) :=
                mul_le_mul_of_nonneg_right hB_ge (by positivity)
        refine ⟨Zc', A', B', ?_, ?_, ?_⟩
        · intro a ha; simp only [Zc', show (1 : ℕ) ≠ J by omega, ↓reduceIte]; exact hZ1_eq a ha
        · intro j hj1 hjJ
          by_cases hj_eq : j = J
          · subst hj_eq
            simp only [Zc', A', B', ↓reduceIte]
            refine ⟨rfl, fun k hk => ?_, hZ_new_cm⟩
            simp only [A_new, B_new, hk, ↓reduceDIte]
            have hsol := hAB_new ⟨k, hk⟩
            exact ⟨hsol.1, hsol.2.1,
              fun i => ⟨_, (hsol.2.2.2 i).2.2⟩,
              memLp_two_of_continuousOn_E hlo (hsol.2.2.2 1).1.continuousOn,
              memLp_two_of_continuousOn_E hlo (hsol.2.2.2 1).2.1.continuousOn⟩
          · simp only [Zc', A', B', hj_eq, ↓reduceIte]
            have hp := hZc_prop j hj1 (by omega)
            refine ⟨hp.1, hp.2.1, fun i => CmLe_mono ?_ (hp.2.2 i)⟩
            exact mul_le_mul_of_nonneg_right (hB_mono (Nat.le_succ (K + 1)) i) (by positivity)
        · intro j hj2 hjJ a ha
          have hforc_eq : stripForcing S.P lamf Zc' j a = stripForcing S.P lamf Zc j a :=
            stripForcing_congr_lt (J := j) (fun l _ hlj => by
              have hne : l ≠ J := by omega
              simp only [Zc', hne, ↓reduceIte]) a
          rw [hforc_eq]
          by_cases hj_eq : j = J
          · subst hj_eq
            simp only [Zc', A', B', ↓reduceIte]
            dsimp only [Z_new]
            rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
            have hsum_eq : ∑ k ∈ idx J, ((J : ℝ) * (lamf * μ) * modeFun k (A_new k) (B_new k) a -
                  flatL ϱ S.P lamf 0 (modeFun k (A_new k) (B_new k)) a) =
                ∑ k ∈ idx J, modeFun k (fun y => -fourierCosCoeff k FJ y) (fun y => fourierSinCoeff k FJ y) a :=
              Finset.sum_congr rfl fun k hk => by
                simp only [A_new, B_new, hk, ↓reduceDIte]
                exact (hAB_new ⟨k, hk⟩).2.2.1 a ha
            rw [hsum_eq]
            have hFJ_int : IntervalIntegrable (fun x => FJ (x, a.2)) volume 0 (2 * π) :=
              ((hFJ_cm 0).1.continuousOn.comp_continuous (continuous_id.prodMk continuous_const)
                fun x => ⟨trivial, ha⟩).intervalIntegrable _ _
            have hproj := fourierProj_eq_sum_modeFun hFJ_symm.2.2.1 hFJ_int (hFJ_mean a.2 ha) a.1
            rw [← hproj]
            exact (hFJ_symm.2.2.2 a ha).symm
          · simp only [Zc', A', B', hj_eq, ↓reduceIte]
            exact hZc_pde j hj2 (by omega) a ha
  obtain ⟨Zc_raw, A_raw, B_raw, hZ1_raw, hZc_prop, hZc_pde⟩ := hind n hn1 le_rfl
  let Zc : ℕ → ℝ × ℝ → ℝ := fun j => if 1 ≤ j ∧ j ≤ n then Zc_raw j else fun _ => 0
  have hZc_eq_in : ∀ j, 1 ≤ j → j ≤ n → Zc j = Zc_raw j := fun j h1 h2 => by
    simp only [Zc, h1, h2, and_self, ↓reduceIte]
  refine ⟨Zc, ?_, ?_, ?_, ?_⟩
  · intro a ha
    rw [hZc_eq_in 1 le_rfl hn1, hZ1_raw a ha]
    unfold modeFun; simp only [Nat.cast_one, one_mul]
  · intro j
    by_cases hj : 1 ≤ j ∧ j ≤ n
    · rw [hZc_eq_in j hj.1 hj.2]
      have hp := hZc_prop j hj.1 hj.2
      refine ⟨fun i => ⟨Cb i * (L ^ 12) ^ (2 * ((j - 1) / 2)), hp.2.2 i⟩, ?_, ?_⟩
      · rw [hp.1]; intro q'; rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun k hk => oddGraph_modeFun (hp.2.1 k hk).1 (hp.2.1 k hk).2.1 q'
      · rw [hp.1]
        exact IsTrigPolyX.sum (idx j) _ _ fun k hk =>
          isTrigPolyX_modeFun (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).2 _ _
    · simp only [Zc, hj, ↓reduceIte]
      exact ⟨fun i => ⟨0, CmLe_zero i le_rfl⟩, fun _ => by simp, IsTrigPolyX.zero j⟩
  · intro i j hj1 hjn
    rw [hZc_eq_in j hj1 hjn]
    exact (hZc_prop j hj1 hjn).2.2 i
  · intro r hr0 hr_le
    have hrL12 : r * L ^ 12 ≤ (L ^ 10)⁻¹ := by
      calc r * L ^ 12 ≤ (L ^ 22)⁻¹ * L ^ 12 := mul_le_mul_of_nonneg_right hr_le (by positivity)
        _ = (L ^ 10)⁻¹ := by
            have : L ^ 22 = L ^ 10 * L ^ 12 := by rw [← pow_add]
            rw [this, mul_inv]; field_simp [hL_pos.ne']
    have hrL12_le1 : r * L ^ 12 ≤ 1 := hrL12.trans (inv_le_one_of_one_le₀ (one_le_pow₀ hL1))
    have hr_le_invL : r ≤ L⁻¹ := hr_le.trans (inv_anti₀ hL_pos (by
      calc L = L ^ 1 := (pow_one L).symm
        _ ≤ L ^ 22 := pow_le_pow_right₀ hL1 (by norm_num)))
    constructor
    · -- `(e:approxwave)`
      have hsub_eq : (fun a => (∑ j ∈ Finset.Icc 1 n, r ^ j * Zc j a) - r * Zc 1 a) =
          fun a => ∑ j ∈ Finset.Icc 2 n, r ^ j * Zc j a := funext fun a => by
        have h12 : Finset.Icc 1 n = insert 1 (Finset.Icc 2 n) := by
          ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [h12, Finset.sum_insert (by simp : (1 : ℕ) ∉ Finset.Icc 2 n), pow_one]; ring
      rw [hsub_eq]
      have hterm : ∀ j ∈ Finset.Icc 2 n,
          CmLe S.P m (fun a => r ^ j * Zc j a) (Cb m * (r ^ 2 + r ^ 3 * (L ^ 12) ^ 2)) := fun j hj => by
        have hj2 : 2 ≤ j := (Finset.mem_Icc.mp hj).1
        have hjn : j ≤ n := (Finset.mem_Icc.mp hj).2
        have hZj : CmLe S.P m (Zc j) (Cb m * (L ^ 12) ^ (2 * ((j - 1) / 2))) := by
          rw [hZc_eq_in j (by omega) hjn]; exact (hZc_prop j (by omega) hjn).2.2 m
        have h1 := CmLe_const_mul hlo hlt (r ^ j) hZj
        refine CmLe_mono ?_ h1
        rw [abs_of_pos (pow_pos hr0 j)]
        have hpow : r ^ j * (L ^ 12) ^ (2 * ((j - 1) / 2)) ≤ r ^ 2 + r ^ 3 * (L ^ 12) ^ 2 := by
          by_cases hj2' : j = 2
          · subst hj2'; simp only [show 2 * ((2 - 1) / 2) = 0 by omega, pow_zero, mul_one]
            linarith [show 0 ≤ r ^ 3 * (L ^ 12) ^ 2 by positivity]
          · have hj3 : 3 ≤ j := by omega
            have hexp : 2 * ((j - 1) / 2) ≤ 2 + (j - 3) := by omega
            calc r ^ j * (L ^ 12) ^ (2 * ((j - 1) / 2))
                ≤ r ^ j * (L ^ 12) ^ (2 + (j - 3)) :=
                  mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL12_ge1 hexp) (pow_nonneg hr0.le _)
              _ = r ^ 3 * (L ^ 12) ^ 2 * (r * L ^ 12) ^ (j - 3) := by
                  rw [mul_pow, pow_add, show r ^ j = r ^ 3 * r ^ (j - 3) by
                    rw [← pow_add, show 3 + (j - 3) = j by omega]]; ring
              _ ≤ r ^ 3 * (L ^ 12) ^ 2 * 1 :=
                  mul_le_mul_of_nonneg_left (pow_le_one₀ (by positivity) hrL12_le1) (by positivity)
              _ ≤ r ^ 2 + r ^ 3 * (L ^ 12) ^ 2 := by nlinarith [sq_nonneg r]
        calc r ^ j * (Cb m * (L ^ 12) ^ (2 * ((j - 1) / 2)))
            = Cb m * (r ^ j * (L ^ 12) ^ (2 * ((j - 1) / 2))) := by ring
          _ ≤ Cb m * (r ^ 2 + r ^ 3 * (L ^ 12) ^ 2) := mul_le_mul_of_nonneg_left hpow (hCb_nn m)
      have hsum := CmLe_sum hlo hlt (Finset.Icc 2 n) (fun j a => r ^ j * Zc j a)
        (fun _ => Cb m * (r ^ 2 + r ^ 3 * (L ^ 12) ^ 2)) hterm
      refine CmLe_mono ?_ hsum
      rw [Finset.sum_const, nsmul_eq_mul]
      have hcard : ((Finset.Icc 2 n).card : ℝ) ≤ (n : ℝ) := by
        have : (Finset.Icc 2 n).card ≤ n := by simp
        exact_mod_cast this
      calc ((Finset.Icc 2 n).card : ℝ) * (Cb m * (r ^ 2 + r ^ 3 * (L ^ 12) ^ 2))
          ≤ (n : ℝ) * (Cb m * (r ^ 2 + r ^ 3 * (L ^ 12) ^ 2)) :=
            mul_le_mul_of_nonneg_right hcard (mul_nonneg (hCb_nn m) (by positivity))
        _ = Cm * (r ^ 2 + r ^ 3 * (L ^ 12) ^ 2) := by dsimp only [Cm]; ring
    · -- `(e:approxres)`
      set Z : ℝ × ℝ → ℝ := fun q' => ∑ j ∈ Finset.Icc 1 n, r ^ j * Zc j q'
      have hZ_cm1 : CmLe S.P 1 Z (M_small_fac * r) := by
        have hterm1 : ∀ j ∈ Finset.Icc 1 n, CmLe S.P 1 (fun a => r ^ j * Zc j a) (Cb 1 * r) := fun j hj => by
          have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
          have hjn : j ≤ n := (Finset.mem_Icc.mp hj).2
          have hZj : CmLe S.P 1 (Zc j) (Cb 1 * (L ^ 12) ^ (2 * ((j - 1) / 2))) := by
            rw [hZc_eq_in j hj1 hjn]; exact (hZc_prop j hj1 hjn).2.2 1
          have h1 := CmLe_const_mul hlo hlt (r ^ j) hZj
          refine CmLe_mono ?_ h1
          rw [abs_of_pos (pow_pos hr0 j)]
          have hpow : r ^ j * (L ^ 12) ^ (2 * ((j - 1) / 2)) ≤ r := by
            calc r ^ j * (L ^ 12) ^ (2 * ((j - 1) / 2))
                ≤ r ^ j * (L ^ 12) ^ (j - 1) :=
                  mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL12_ge1 (Nat.mul_div_le _ 2)) (pow_nonneg hr0.le _)
              _ = r * (r * L ^ 12) ^ (j - 1) := by
                  rw [mul_pow, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel hj1]
              _ ≤ r * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ (by positivity) hrL12_le1) hr0.le
              _ = r := mul_one r
          calc r ^ j * (Cb 1 * (L ^ 12) ^ (2 * ((j - 1) / 2))) =
                Cb 1 * (r ^ j * (L ^ 12) ^ (2 * ((j - 1) / 2))) := by ring
            _ ≤ Cb 1 * r := mul_le_mul_of_nonneg_left hpow (hCb_nn 1)
        have hsum := CmLe_sum hlo hlt (Finset.Icc 1 n) (fun j a => r ^ j * Zc j a) (fun _ => Cb 1 * r) hterm1
        refine CmLe_mono ?_ hsum
        rw [Finset.sum_const, Nat.card_Icc, show n + 1 - 1 = n by omega, nsmul_eq_mul]
        dsimp only [M_small_fac]; exact le_of_eq (by ring)
      have hSmall : SmallZ S.P lamf (M_small_fac * r) (M_small_fac * r) Z := {
        M0_nonneg := mul_nonneg hM_small_nn hr0.le
        M1_nonneg := mul_nonneg hM_small_nn hr0.le
        bound0 := fun q' hq' => by
          have := hZ_cm1.2 0 (Nat.zero_le 1) q' hq'
          rwa [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs] at this
        bound1 := hZ_cm1
        small0 := by
          have h1 : 4 * M_small_fac / S.P.lo ≤ L := by
            have := (le_max_left _ _).trans hL_small; linarith
          have h2 : M_small_fac * r ≤ M_small_fac * L⁻¹ := mul_le_mul_of_nonneg_left hr_le_invL hM_small_nn
          have h3 : M_small_fac * L⁻¹ ≤ S.P.lo / 4 := by
            rw [← div_eq_mul_inv, div_le_iff₀ hL_pos]
            rw [div_le_iff₀ hlo] at h1; linarith
          exact h2.trans h3
        small1 := by
          have h1 : 4 * M_small_fac * (S.lamC + 1) ≤ L := by
            have := (le_max_right _ _).trans hL_small; linarith
          have h2 : M_small_fac * r * (lamf + 1) ≤ M_small_fac * L⁻¹ * (S.lamC + 1) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hr_le_invL hM_small_nn) (by linarith) (by positivity) (by positivity)
          have h3 : M_small_fac * L⁻¹ * (S.lamC + 1) ≤ 1 / 4 := by
            rw [mul_right_comm, ← div_eq_mul_inv, div_le_iff₀ hL_pos]; linarith
          exact h2.trans h3
      }
      have htaylor := (graphF_strip_taylor_eq ϱ hS hlam_pos hn1 r Zc
        (fun j => Cb 1 * (L ^ 12) ^ (2 * ((j - 1) / 2))) idx A_raw B_raw
        (fun j hj => by rw [hZc_eq_in j (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2]; exact (hZc_prop j (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2).1)
        (fun j hj k hk => (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).1)
        (fun j hj k hk => ((hZc_prop j (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2).2.1 k hk).1)
        (fun j hj k hk => ((hZc_prop j (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2).2.1 k hk).2.1)
        (fun j hj k hk => ((hZc_prop j (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2).2.1 k hk).2.2.1)
        (fun j hj k hk => ((hZc_prop j (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2).2.1 k hk).2.2.2.1)
        (fun j hj k hk => ((hZc_prop j (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2).2.1 k hk).2.2.2.2)
        (fun j _ => mul_nonneg (hCb_nn 1) (by positivity))
        (fun j hj => by rw [hZc_eq_in j (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2]; exact (hZc_prop j (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2).2.2 1)
        hSmall).1
      have hdeg1_cancel : ∀ a : ℝ × ℝ, a.2 ∈ S.P.E →
          (1 : ℝ) * (lamf * μ) * Zc 1 a -
            ∑ k ∈ idx 1, flatL ϱ S.P lamf 0 (modeFun k (A_raw 1 k) (B_raw 1 k)) a = 0 := fun a ha => by
        have hidx1 : idx 1 = {1} := by decide
        have h1m : (1 : ℕ) ∈ idx 1 := by rw [hidx1]; exact Finset.mem_singleton_self 1
        have hp1 := hZc_prop 1 le_rfl hn1
        have hZ1_m : Zc 1 = modeFun 1 (A_raw 1 1) (B_raw 1 1) := by
          rw [hZc_eq_in 1 le_rfl hn1, hp1.1]; funext q'; rw [hidx1, Finset.sum_singleton]
        have hAB1_eq : ∀ y ∈ S.P.E, A_raw 1 1 y = z1Fre S lamf μ q Pv y ∧ B_raw 1 1 y = z1Fim S lamf μ q Pv y := by
          intro y hy
          have hfn : ∀ x, modeFun 1 (A_raw 1 1) (B_raw 1 1) (x, y) =
              modeFun 1 (z1Fre S lamf μ q Pv) (z1Fim S lamf μ q Pv) (x, y) := fun x => by
            rw [← hZ1_m, hZc_eq_in 1 le_rfl hn1]; exact hZ1_raw (x, y) hy
          have hf1 := fourierCoeff_modeFun_one (A_raw 1 1) (B_raw 1 1) y
          have hf2 := fourierCoeff_modeFun_one (z1Fre S lamf μ q Pv) (z1Fim S lamf μ q Pv) y
          have hc : fourierCosCoeff 1 (modeFun 1 (A_raw 1 1) (B_raw 1 1)) y =
              fourierCosCoeff 1 (modeFun 1 (z1Fre S lamf μ q Pv) (z1Fim S lamf μ q Pv)) y := by
            unfold fourierCosCoeff; congr 1
            exact intervalIntegral.integral_congr fun x _ => by rw [hfn x]
          have hs : fourierSinCoeff 1 (modeFun 1 (A_raw 1 1) (B_raw 1 1)) y =
              fourierSinCoeff 1 (modeFun 1 (z1Fre S lamf μ q Pv) (z1Fim S lamf μ q Pv)) y := by
            unfold fourierSinCoeff; congr 1
            exact intervalIntegral.integral_congr fun x _ => by rw [hfn x]
          exact ⟨by rw [← hf1.1, hc, hf2.1], by rw [← hf1.2, hs, hf2.2]⟩
        rw [hidx1, Finset.sum_singleton, hZ1_m,
          flatL_modeFun_strip ϱ hS hlam_pos le_rfl (hp1.2.1 1 h1m).1 (hp1.2.1 1 h1m).2.1
            (hp1.2.1 1 h1m).2.2.2.1 (hp1.2.1 1 h1m).2.2.2.2 ha]
        have hGod_congr : S.God ((1 : ℕ) * lamf) (fun t => S.P.φ t * (S.P.φ t * B_raw 1 1 t)) |a.2| =
            S.God lamf (fun t => S.P.φ t * (S.P.φ t * z1Fim S lamf μ q Pv t)) |a.2| := by
          simp only [Nat.cast_one, one_mul]; unfold Shear.God
          refine intervalIntegral.integral_congr fun t ht => ?_
          rw [uIcc_of_le hlt.le] at ht
          have htE : t ∈ S.P.E := ⟨by rw [abs_of_pos (lt_of_lt_of_le hlo ht.1)]; exact ht.1,
            by rw [abs_of_pos (lt_of_lt_of_le hlo ht.1)]; exact ht.2⟩
          dsimp only; rw [(hAB1_eq t htE).2]
        have hGev_congr : S.Gev ((1 : ℕ) * lamf) (fun t => S.P.φ t * (S.P.φ t * A_raw 1 1 t)) |a.2| =
            S.Gev lamf (fun t => S.P.φ t * (S.P.φ t * z1Fre S lamf μ q Pv t)) |a.2| := by
          simp only [Nat.cast_one, one_mul]; unfold Shear.Gev
          refine intervalIntegral.integral_congr fun t ht => ?_
          rw [uIcc_of_le hlt.le] at ht
          have htE : t ∈ S.P.E := ⟨by rw [abs_of_pos (lt_of_lt_of_le hlo ht.1)]; exact ht.1,
            by rw [abs_of_pos (lt_of_lt_of_le hlo ht.1)]; exact ht.2⟩
          dsimp only; rw [(hAB1_eq t htE).1]
        have heig := wave_eigen_core hlo hlt (fun y hy => lt_of_lt_of_le hS.c_pos (hS.U_lower y hy)) hcrit a.2
        rw [hGod_congr, hGev_congr]
        simp only [Nat.cast_one, one_mul, modeFun]
        rw [(hAB1_eq a.2 ha).1, (hAB1_eq a.2 ha).2, heig.1, heig.2]
        ring
      have hres_eq : ∀ a : ℝ × ℝ, a.2 ∈ S.P.E →
          -(stripPolyTail S.P lamf n Zc r a + stripRemTerm S.P lamf n Z a) =
          (∑ j ∈ Finset.Icc 1 n, (j : ℝ) * (lamf * μ) * r ^ j * Zc j a) -
            graphF ϱ none S.P lamf 0 (fun _ => 0) Z a := fun a ha => by
        rw [htaylor a ha]
        have h12 : Finset.Icc 1 n = insert 1 (Finset.Icc 2 n) := by
          ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hcancel : (∑ j ∈ Finset.Icc 1 n, (j : ℝ) * (lamf * μ) * r ^ j * Zc j a) -
            ((∑ j ∈ Finset.Icc 1 n, r ^ j * ∑ k ∈ idx j, flatL ϱ S.P lamf 0 (modeFun k (A_raw j k) (B_raw j k)) a) +
              ∑ J ∈ Finset.Icc 2 n, r ^ J * stripForcing S.P lamf Zc J a) = 0 := by
          rw [h12, Finset.sum_insert (by simp : (1 : ℕ) ∉ Finset.Icc 2 n),
            Finset.sum_insert (by simp : (1 : ℕ) ∉ Finset.Icc 2 n)]
          have hrest : ∑ j ∈ Finset.Icc 2 n, (j : ℝ) * (lamf * μ) * r ^ j * Zc j a -
              ((∑ j ∈ Finset.Icc 2 n, r ^ j * ∑ k ∈ idx j, flatL ϱ S.P lamf 0 (modeFun k (A_raw j k) (B_raw j k)) a) +
                ∑ J ∈ Finset.Icc 2 n, r ^ J * stripForcing S.P lamf Zc J a) = 0 := by
            rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
            refine Finset.sum_eq_zero fun j hj => ?_
            have hj2 : 2 ≤ j := (Finset.mem_Icc.mp hj).1
            have hjn : j ≤ n := (Finset.mem_Icc.mp hj).2
            have hpde := hZc_pde j hj2 hjn a ha
            have hfc : stripForcing S.P lamf Zc j a = stripForcing S.P lamf Zc_raw j a :=
              stripForcing_congr_lt (J := j) (fun l hl1 hlj => hZc_eq_in l hl1 (by omega)) a
            rw [hZc_eq_in j (by omega) hjn, hfc]
            linear_combination r ^ j * hpde
          have h1 := hdeg1_cancel a ha
          simp only [Nat.cast_one, pow_one] at h1 ⊢
          linear_combination r * h1 + hrest
        linear_combination -hcancel
      obtain ⟨htail_cm, hrem_cm_fn⟩ := htr hnear hlt_lam.le hL1 hr0 hr_le (hCb_nn (m + 1)) (Zc := Zc)
        (fun j hj => by rw [hZc_eq_in j (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2]; exact (hZc_prop j (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2).2.2 (m + 1))
      have hrem_cm := hrem_cm_fn hSmall
      have hrem_cm' : CmLe S.P m (stripRemTerm S.P lamf n Z)
          (Cr * (1 + Cb (m + 1)) ^ (n + m + 2) * r * (L ^ (10 * n))⁻¹) := by
        refine CmLe_mono ?_ hrem_cm
        have hr_pow : r ^ (n + 2) ≤ r * (L ^ (10 * n))⁻¹ := by
          have hr1 : r ≤ 1 := hr_le.trans (inv_le_one_of_one_le₀ (one_le_pow₀ hL1))
          calc r ^ (n + 2) = r * r * r ^ n := by rw [pow_add, pow_two]; ring
            _ ≤ r * 1 * ((L ^ 22)⁻¹) ^ n := by
                refine mul_le_mul (mul_le_mul_of_nonneg_left hr1 hr0.le)
                  (pow_le_pow_left₀ hr0.le hr_le n) (pow_nonneg hr0.le n) (by positivity)
            _ = r * (L ^ (22 * n))⁻¹ := by rw [mul_one, inv_pow, ← pow_mul]
            _ ≤ r * (L ^ (10 * n))⁻¹ :=
                mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) (pow_le_pow_right₀ hL1 (by omega))) hr0.le
        calc Cr * (1 + Cb (m + 1)) ^ (n + m + 2) * r ^ (n + 2)
            ≤ Cr * (1 + Cb (m + 1)) ^ (n + m + 2) * (r * (L ^ (10 * n))⁻¹) :=
              mul_le_mul_of_nonneg_left hr_pow (by have := hCb_nn (m + 1); positivity)
          _ = Cr * (1 + Cb (m + 1)) ^ (n + m + 2) * r * (L ^ (10 * n))⁻¹ := by ring
      set M_tot : ℝ := (Ct * (1 + Cb (m + 1)) ^ (n + 1) + Cr * (1 + Cb (m + 1)) ^ (n + m + 2)) * r * (L ^ (10 * n))⁻¹
      have htot_cm : CmLe S.P m (fun a => -(stripPolyTail S.P lamf n Zc r a + stripRemTerm S.P lamf n Z a)) M_tot := by
        refine WaveZ1.CmLe_neg hlo hlt (CmLe_mono ?_ (CmLe_add hlo hlt htail_cm hrem_cm'))
        dsimp only [M_tot]; exact le_of_eq (by ring)
      have hZc_per_in : ∀ j ∈ Finset.Icc 1 n, PerX 1 (Zc j) := fun j hj => by
        rw [hZc_eq_in j (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2,
          (hZc_prop j (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2).1]
        intro q'; exact Finset.sum_congr rfl fun k _ => perX_one_modeFun k (A_raw j k) (B_raw j k) q'
      have hC_bound : ((m + 1 : ℝ) * √V) * M_tot ≤ r / L ^ A := by
        have hrew : ((m + 1 : ℝ) * √V) * M_tot = C_res * r * (L ^ (10 * n))⁻¹ := by
          dsimp only [C_res, M_tot]; ring
        rw [hrew, div_eq_mul_inv]
        have hpow_ge : L ^ (A + 1) ≤ L ^ (10 * n) := pow_le_pow_right₀ hL1 (by omega)
        have h1 : C_res * (L ^ (10 * n))⁻¹ ≤ (L ^ A)⁻¹ := by
          calc C_res * (L ^ (10 * n))⁻¹
              ≤ L * (L ^ (A + 1))⁻¹ :=
                mul_le_mul (by linarith) (inv_anti₀ (by positivity) hpow_ge) (by positivity) hL_pos.le
            _ = (L ^ A)⁻¹ := by rw [pow_succ, mul_inv]; field_simp [hL_pos.ne']
        calc C_res * r * (L ^ (10 * n))⁻¹ = r * (C_res * (L ^ (10 * n))⁻¹) := by ring
          _ ≤ r * (L ^ A)⁻¹ := mul_le_mul_of_nonneg_left h1 hr0.le
      have hHm_tail := HmLe_of_CmLe hlo hlt (by have := hCb_nn (m + 1); dsimp only [M_tot]; positivity)
        htot_cm (fun q' _ => perX_one_stripTail_add_rem hZc_per_in q') hC_bound
      exact HmLe_congr_on_E hlo hres_eq hHm_tail

/-! ### Section 4: Lemma `l:series` on the square torus (`series_torus_core`) -/

/-- Core proof of **Lemma `l:series` on the square torus** (`SQG.series_torus`). -/
theorem series_torus_core {a c C μ₀ : ℝ} {fam : ℝ → Profile}
    (hF : SquareFam a c C μ₀ fam) (m A : ℕ) :
    ∃ (n : ℕ) (Cb : ℕ → ℝ) (Cm L₀ : ℝ), ∀ (L : ℝ) (q Pv : ℝ → ℝ), L₀ ≤ L →
      (torusShear (fam (L ^ 12)⁻¹)).IsCritical 1 0 (L ^ 12)⁻¹ q Pv →
      ∃ Zc : ℕ → ℝ × ℝ → ℝ,
        (∀ p : ℝ × ℝ, p.2 ∈ (fam (L ^ 12)⁻¹).E →
          Zc 1 p = -(cos p.1 * z1Fre (torusShear (fam (L ^ 12)⁻¹)) 1 (L ^ 12)⁻¹ q Pv p.2) +
            sin p.1 * z1Fim (torusShear (fam (L ^ 12)⁻¹)) 1 (L ^ 12)⁻¹ q Pv p.2) ∧
        (∀ j, SmoothBdd (fam (L ^ 12)⁻¹) (Zc j) ∧ OddGraph (Zc j) ∧ IsTrigPolyX j (Zc j)) ∧
        (∀ i j : ℕ, 1 ≤ j → j ≤ n →
          CmLe (fam (L ^ 12)⁻¹) i (Zc j) (Cb i * (L ^ 12) ^ (2 * ((j - 1) / 2)))) ∧
        ∀ r : ℝ, 0 < r → r ≤ (L ^ 22)⁻¹ →
          CmLe (fam (L ^ 12)⁻¹) m (fun p => (∑ j ∈ Finset.Icc 1 n, r ^ j * Zc j p) - r * Zc 1 p)
            (Cm * (r ^ 2 + r ^ 3 * (L ^ 12) ^ 2)) ∧
          ∀ u : ℝ × ℝ → ℝ × ℝ,
            IsSQGVelocity (graphScalarT (fam (L ^ 12)⁻¹) (fun q' => ∑ j ∈ Finset.Icc 1 n, r ^ j * Zc j q')) u →
            HmLe 1 (fam (L ^ 12)⁻¹) m
              (fun p => (∑ j ∈ Finset.Icc 1 n, (j : ℝ) * (L ^ 12)⁻¹ * r ^ j * Zc j p) -
                graphRHS 1 0 (fun _ => 0) u (fun q' => ∑ j ∈ Finset.Icc 1 n, r ^ j * Zc j q') p)
              (r / L ^ A) := by
  let ϱ : GevreyBump := Classical.choice exists_gevreyBump
  have ha : 0 < a := hF.a_pos
  have ha' : a < π / 4 := hF.a_lt
  have hμ₀ : 0 < μ₀ := hF.μ₀_pos
  set d : ℝ := dT a
  obtain ⟨hd, hd', hd_fam⟩ := dT_props hF
  set n : ℕ := max 2 (A + 2)
  have hn1 : 1 ≤ n := by omega
  have hnA : A + 2 ≤ n := le_max_right _ _
  choose C1_raw hC1_raw using fun i : ℕ => WaveZ1.Z1_bounds_torus_unif hF i
  have hsm_ex : ∀ (j k : ℕ), 2 ≤ j → 1 ≤ k →
      ∃ p : ℝ × (ℕ → ℝ), 1 ≤ p.1 ∧ (∀ i, 0 < p.2 i) ∧
        ∀ (L : ℝ) (q Pv : ℝ → ℝ), p.1 ≤ L →
          (torusShear (fam (L ^ 12)⁻¹)).IsCritical 1 0 (L ^ 12)⁻¹ q Pv →
          ∀ (g₁ g₂ : ℝ → ℝ),
            (∀ y, g₁ (-y) = -g₁ y) → (∀ y, g₂ (-y) = g₂ y) →
            (∀ s : ℕ, ContDiffOn ℝ s g₁ (fam (L ^ 12)⁻¹).E ∧ ContDiffOn ℝ s g₂ (fam (L ^ 12)⁻¹).E) →
            ∃ A B : ℝ → ℝ,
              (∀ y, A (-y) = -A y) ∧ (∀ y, B (-y) = B y) ∧
              (∀ y ∈ (fam (L ^ 12)⁻¹).E,
                (j : ℝ) * (L ^ 12)⁻¹ * A y -
                  (k : ℝ) * (torusU (fam (L ^ 12)⁻¹) y * B y -
                    Real.sign y * (torusShear (fam (L ^ 12)⁻¹)).God (k : ℝ)
                      (fun t => (fam (L ^ 12)⁻¹).φ t ^ 2 * B t) |y|) = g₁ y ∧
                (j : ℝ) * (L ^ 12)⁻¹ * B y -
                  (k : ℝ) * (-torusU (fam (L ^ 12)⁻¹) y * A y +
                    (torusShear (fam (L ^ 12)⁻¹)).Gev (k : ℝ)
                      (fun t => (fam (L ^ 12)⁻¹).φ t ^ 2 * A t) |y|) = g₂ y) ∧
              ∀ (s : ℕ) (Mg : ℝ), 0 ≤ Mg →
                (∀ i ≤ s + 3, ∀ y ∈ (fam (L ^ 12)⁻¹).E,
                  |iteratedDerivWithin i g₁ (fam (L ^ 12)⁻¹).E y| ≤ Mg ∧
                  |iteratedDerivWithin i g₂ (fam (L ^ 12)⁻¹).E y| ≤ Mg) →
                ContDiffOn ℝ s A (fam (L ^ 12)⁻¹).E ∧ ContDiffOn ℝ s B (fam (L ^ 12)⁻¹).E ∧
                (∀ i ≤ s, ∀ y ∈ (fam (L ^ 12)⁻¹).E,
                  |iteratedDerivWithin i A (fam (L ^ 12)⁻¹).E y| ≤
                    p.2 s * (if k = 1 then (L ^ 12) ^ 2 else 1) * Mg ∧
                  |iteratedDerivWithin i B (fam (L ^ 12)⁻¹).E y| ≤
                    p.2 s * (if k = 1 then (L ^ 12) ^ 2 else 1) * Mg) ∧
                CmLe (fam (L ^ 12)⁻¹) s (modeFun k A B)
                  (p.2 s * (if k = 1 then (L ^ 12) ^ 2 else 1) * Mg) := fun j k hj hk => by
    obtain ⟨L₀', Cmode', hL1, hCp, hsol⟩ := solve_mode_torus hF hj hk
    exact ⟨⟨L₀', Cmode'⟩, hL1, hCp, hsol⟩
  choose smData hsmData using fun p : {p : ℕ × ℕ // 2 ≤ p.1 ∧ 1 ≤ p.2} => hsm_ex p.1.1 p.1.2 p.2.1 p.2.2
  let smL : ℕ → ℕ → ℝ := fun j k => if h : 2 ≤ j ∧ 1 ≤ k then (smData ⟨(j, k), h⟩).1 else 0
  let smC : ℕ → ℕ → ℕ → ℝ := fun j k i => if h : 2 ≤ j ∧ 1 ≤ k then (smData ⟨(j, k), h⟩).2 i else 0
  have hsmL_nn : ∀ j k, 0 ≤ smL j k := fun j k => by
    dsimp only [smL]; split_ifs with h; exact le_trans zero_le_one (hsmData ⟨(j, k), h⟩).1; exact le_rfl
  have hsmC_nn : ∀ j k i, 0 ≤ smC j k i := fun j k i => by
    dsimp only [smC]; split_ifs with h; exact ((hsmData ⟨(j, k), h⟩).2.1 i).le; exact le_rfl
  let L_solve : ℝ := max (max 1 μ₀⁻¹) (∑ j ∈ Finset.Icc 2 n, ∑ k ∈ Finset.Icc 1 j, smL j k)
  have hL_solve_ge : ∀ j ∈ Finset.Icc 2 n, ∀ k ∈ Finset.Icc 1 j, ∀ h : 2 ≤ j ∧ 1 ≤ k,
      (smData ⟨(j, k), h⟩).1 ≤ L_solve := fun j hj k hk h => by
    have hinner : smL j k ≤ ∑ k' ∈ Finset.Icc 1 j, smL j k' :=
      Finset.single_le_sum (fun k' _ => hsmL_nn j k') hk
    have houter : (∑ k' ∈ Finset.Icc 1 j, smL j k') ≤ ∑ j' ∈ Finset.Icc 2 n, ∑ k' ∈ Finset.Icc 1 j', smL j' k' :=
      Finset.single_le_sum (fun j' _ => Finset.sum_nonneg fun k' _ => hsmL_nn j' k') hj
    have heq : smL j k = (smData ⟨(j, k), h⟩).1 := dite_eq_left h
    rw [← heq]; exact (hinner.trans houter).trans (le_max_right _ _)
  let CmodeMax : ℕ → ℕ → ℝ := fun j i => ∑ k ∈ Finset.Icc 1 j, smC j k i
  have hCmodeMax_nn : ∀ j i, 0 ≤ CmodeMax j i := fun j i => Finset.sum_nonneg fun k _ => hsmC_nn j k i
  have hCmode_le : ∀ j k i (h : 2 ≤ j ∧ 1 ≤ k), k ∈ Finset.Icc 1 j →
      (smData ⟨(j, k), h⟩).2 i ≤ CmodeMax j i := fun j k i h hk => by
    have h1 : smC j k i ≤ CmodeMax j i := Finset.single_le_sum (fun k' _ => hsmC_nn j k' i) hk
    rwa [show smC j k i = (smData ⟨(j, k), h⟩).2 i from dite_eq_left h] at h1
  choose Cf_raw hCf_raw using fun p : {p : ℕ × ℕ // 2 ≤ p.1} =>
    torusForcing_CmLe ϱ hF p.1.1 (p.1.2 + 3) p.2
  let Cf : ℕ → ℕ → ℝ := fun j i => if h : 2 ≤ j then Cf_raw ⟨(j, i), h⟩ else 0
  have hCf_nn : ∀ j i, 0 ≤ Cf j i := fun j i => by
    dsimp only [Cf]; split_ifs with h; exact (hCf_raw ⟨(j, i), h⟩).1.le; exact le_rfl
  let B_lvl : ℕ → ℕ → ℝ := bLvl C1_raw CmodeMax Cf
  have hB_nn : ∀ K i, 0 ≤ B_lvl K i := bLvl_nonneg C1_raw CmodeMax Cf
  have hB_mono : ∀ {K₁ K₂ : ℕ}, K₁ ≤ K₂ → ∀ i, B_lvl K₁ i ≤ B_lvl K₂ i := bLvl_mono C1_raw CmodeMax Cf
  set Cb : ℕ → ℝ := B_lvl n
  have hCb_nn : ∀ i, 0 ≤ Cb i := fun i => hB_nn n i
  obtain ⟨Ct, Cr, hCt_pos, hCr_pos, htr⟩ := torus_tail_rem_CmLe ϱ hF n m hn1
  set V : ℝ := 4 * π * (π - 2 * a)
  have hV_pos : 0 < V := mul_pos (mul_pos (by norm_num) pi_pos) (by linarith)
  set C_res : ℝ := ((m + 1 : ℝ) * √V) *
    (Ct * (1 + Cb (m + 1)) ^ (n + 1) + Cr * (1 + Cb (m + 1)) ^ (n + m + 2))
  set M_small_fac : ℝ := (n : ℝ) * Cb 1
  have hM_small_nn : 0 ≤ M_small_fac := mul_nonneg (Nat.cast_nonneg n) (hCb_nn 1)
  set L_small : ℝ := max (max (4 * M_small_fac / a + 1) (20 * M_small_fac / d + 1)) (8 * M_small_fac + 1)
  set L₀ : ℝ := max (max L_solve L_small) (max 1 (C_res + 1))
  set Cm : ℝ := (n : ℝ) * Cb m
  refine ⟨n, Cb, Cm, L₀, fun L q Pv hL hcrit => ?_⟩
  have hL_solve : L_solve ≤ L := ((le_max_left _ _).trans (le_max_left _ _)).trans hL
  have hL_small : L_small ≤ L := ((le_max_right _ _).trans (le_max_left _ _)).trans hL
  have hL1 : 1 ≤ L := ((le_max_left _ _).trans (le_max_right _ _)).trans hL
  have hL_res : C_res + 1 ≤ L := ((le_max_right _ _).trans (le_max_right _ _)).trans hL
  have hL_max : max 1 μ₀⁻¹ ≤ L := (le_max_left _ _).trans hL_solve
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one hL1
  have hL12_ge1 : (1 : ℝ) ≤ L ^ 12 := one_le_pow₀ hL1
  set μ : ℝ := (L ^ 12)⁻¹
  have hμ_pos : 0 < μ := by positivity
  have hμ_mem : μ ∈ Ioc 0 μ₀ := by
    refine ⟨hμ_pos, (inv_anti₀ hL_pos (by
      calc L = L ^ 1 := (pow_one L).symm
        _ ≤ L ^ 12 := pow_le_pow_right₀ hL1 (by norm_num))).trans ?_⟩
    rw [inv_le_comm₀ hL_pos hμ₀]
    exact (le_max_right _ _).trans hL_max
  set P : Profile := fam μ
  set S : Shear := torusShear P
  have hP : P.IsTorus := hF.torus μ hμ_mem
  have hlo : 0 < P.lo := hP.lo_pos
  have hlt : P.lo < P.hi := hP.lo_lt_hi
  have hlo_eq : P.lo = a := hF.lo_eq μ hμ_mem
  have hhi_eq : P.hi = π - a := hF.hi_eq μ hμ_mem
  have hd_hi : d ≤ (π - P.hi) / 4 := (hd_fam μ hμ_mem).1
  have hU_odd : ∀ y : ℝ, S.U (-y) = -S.U y := hF.U_odd μ hμ_mem
  let idx : ℕ → Finset ℕ := fun j => (Finset.Icc 1 j).filter (fun k => k % 2 = j % 2)
  -- Step 2: Construct `Zc 1..K` inductively for `1 ≤ K ≤ n`!
  have hind : ∀ K : ℕ, 1 ≤ K → K ≤ n →
      ∃ (Zc : ℕ → ℝ × ℝ → ℝ) (A B : ℕ → ℕ → ℝ → ℝ),
        (∀ p : ℝ × ℝ, p.2 ∈ P.E → Zc 1 p = modeFun 1 (z1Fre S 1 μ q Pv) (z1Fim S 1 μ q Pv) p) ∧
        (∀ j, 1 ≤ j → j ≤ K →
          Zc j = (fun q' => ∑ k ∈ idx j, modeFun k (A j k) (B j k) q') ∧
          (∀ k ∈ idx j, (∀ y, A j k (-y) = -A j k y) ∧ (∀ y, B j k (-y) = B j k y) ∧
            ContDiffOn ℝ 1 (A j k) P.E ∧ ContDiffOn ℝ 1 (B j k) P.E) ∧
          (∀ i, CmLe P i (Zc j) (B_lvl K i * (L ^ 12) ^ (2 * ((j - 1) / 2))))) ∧
        (∀ j, 2 ≤ j → j ≤ K → ∀ p : ℝ × ℝ, p.2 ∈ P.E →
          (j : ℝ) * μ * Zc j p -
            (∑ k ∈ idx j, torusModeOp P k (A j k) (B j k) p) =
            torusForcing ϱ d P Zc j p) := by
    intro K
    induction K with
    | zero => intro h1; omega
    | succ K ih =>
      intro hK1 hKn
      cases K with
      | zero =>
        set A1 : ℝ → ℝ := z1Fre S 1 μ q Pv
        set B1 : ℝ → ℝ := z1Fim S 1 μ q Pv
        have hidx1 : idx 1 = {1} := by decide
        have hZ1_cm : ∀ i, CmLe P i (modeFun 1 A1 B1) (B_lvl 1 i) := fun i => by
          have h1 := hC1_raw i L q Pv hL_max hcrit
          have heq : (fun p : ℝ × ℝ =>
              -(cos p.1 * (μ * (S.Gev 1 (fun t => P.φ t * q t) |p.2| * torusU P p.2 -
                μ * (Real.sign p.2 * S.God 1 (fun t => P.φ t * Pv t) |p.2|)) /
                (torusU P p.2 ^ 2 + μ ^ 2))) +
              sin p.1 * (μ * (Real.sign p.2 * S.God 1 (fun t => P.φ t * Pv t) |p.2| * torusU P p.2 +
                μ * S.Gev 1 (fun t => P.φ t * q t) |p.2|) /
                (torusU P p.2 ^ 2 + μ ^ 2))) = modeFun 1 A1 B1 := by
            funext p; unfold modeFun A1 B1 z1Fre z1Fim; simp only [Nat.cast_one, one_mul]; rfl
          rw [heq] at h1
          exact CmLe_mono (le_max_left _ _) h1
        have hAB1_cd : ContDiffOn ℝ 1 A1 P.E ∧ ContDiffOn ℝ 1 B1 P.E := by
          have hfc := contDiffOn_fourierCoeff hlo hlt 1 (hB_nn 1 1) (hZ1_cm 1)
          have hAeq : A1 = fun y => -fourierCosCoeff 1 (modeFun 1 A1 B1) y :=
            funext fun y => (fourierCoeff_modeFun_one A1 B1 y).1.symm
          have hBeq : B1 = fourierSinCoeff 1 (modeFun 1 A1 B1) :=
            funext fun y => (fourierCoeff_modeFun_one A1 B1 y).2.symm
          exact ⟨by rw [hAeq]; exact hfc.1.neg, by rw [hBeq]; exact hfc.2.1⟩
        refine ⟨fun _ => modeFun 1 A1 B1, fun _ _ => A1, fun _ _ => B1, fun _ _ => rfl, ?_, fun j hj2 hj1 => by omega⟩
        intro j hj1 hjle
        have hj : j = 1 := by omega
        subst hj
        refine ⟨by funext p; rw [hidx1, Finset.sum_singleton], ?_, fun i => by simpa using hZ1_cm i⟩
        intro k hk
        rw [hidx1, Finset.mem_singleton] at hk; subst hk
        exact ⟨fun y => (z1_parity S hU_odd 1 μ q Pv y).1,
          fun y => (z1_parity S hU_odd 1 μ q Pv y).2, hAB1_cd.1, hAB1_cd.2⟩
      | succ K =>
        set J : ℕ := K + 2
        have hJ2 : 2 ≤ J := by omega
        obtain ⟨Zc, A, B, hZ1_eq, hZc_prop, hZc_pde⟩ := ih (by omega) (by omega)
        have hZc_odd : ∀ j, 1 ≤ j → j < J → OddGraph (Zc j) := fun j hj1 hjJ => by
          have hp := hZc_prop j hj1 (by omega)
          rw [hp.1]; intro q'; rw [← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun k hk => oddGraph_modeFun (hp.2.1 k hk).1 (hp.2.1 k hk).2.1 q'
        have hZc_per : ∀ j, 1 ≤ j → j < J → PerX 1 (Zc j) := fun j hj1 hjJ => by
          have hp := hZc_prop j hj1 (by omega)
          rw [hp.1]; intro q'
          exact Finset.sum_congr rfl fun k _ => perX_one_modeFun k (A j k) (B j k) q'
        have hZc_half : ∀ j, 1 ≤ j → j < J → ∀ q' : ℝ × ℝ, Zc j (q'.1 + π, q'.2) = (-1 : ℝ) ^ j * Zc j q' := by
          intro j hj1 hjJ q'
          have hp := hZc_prop j hj1 (by omega)
          rw [hp.1, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k hk => ?_
          rw [half_shift_modeFun]
          have hpar : k % 2 = j % 2 := (Finset.mem_filter.mp hk).2
          have hpow : (-1 : ℝ) ^ k = (-1 : ℝ) ^ j := by
            rw [neg_one_pow_eq_pow_mod_two, hpar, ← neg_one_pow_eq_pow_mod_two]
          rw [hpow]
        have hZc_tp : ∀ j, 1 ≤ j → j < J → IsTrigPolyX j (Zc j) := fun j hj1 hjJ => by
          have hp := hZc_prop j hj1 (by omega)
          rw [hp.1]
          exact IsTrigPolyX.sum (idx j) _ _ fun k hk =>
            isTrigPolyX_modeFun (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).2 _ _
        set FJ : ℝ × ℝ → ℝ := torusForcing ϱ d P Zc J
        have hFJ_symm := torusForcing_symm ϱ hd hd' hP hJ2
          (MZ := fun j => B_lvl (K + 1) 1 * (L ^ 12) ^ (2 * ((j - 1) / 2)))
          (fun j _ _ => mul_nonneg (hB_nn (K + 1) 1) (by positivity))
          (fun j hj1 hjJ => (hZc_prop j hj1 (by omega)).2.2 1)
          hZc_odd hZc_per hZc_half hZc_tp
        have hFJ_mean := torusForcing_zero_mean ϱ hF hμ_mem hJ2 Zc idx A B
          (fun j hj1 hjJ => (hZc_prop j hj1 (by omega)).1)
          (fun j hj1 hjJ k hk => (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).1)
          (fun j hj1 hjJ k hk y _ => ((hZc_prop j hj1 (by omega)).2.1 k hk).1 y)
          (fun j hj1 hjJ k hk y _ => ((hZc_prop j hj1 (by omega)).2.1 k hk).2.1 y)
          (fun j hj1 hjJ k hk => ((hZc_prop j hj1 (by omega)).2.1 k hk).2.2.1)
          (fun j hj1 hjJ k hk => ((hZc_prop j hj1 (by omega)).2.1 k hk).2.2.2)
          (fun j hj1 hjJ i => ⟨_, (hZc_prop j hj1 (by omega)).2.2 i⟩)
        have hFJ_cm : ∀ i : ℕ, CmLe P (i + 3) FJ
            (Cf J i * (1 + B_lvl (K + 1) (i + 4)) ^ J * (L ^ 12) ^ (2 * ((J - 2) / 2))) := fun i => by
          have h1 := (hCf_raw ⟨(J, i), hJ2⟩).2 μ hμ_mem hL1 (hB_nn (K + 1) (i + 4))
            (fun j hj1 hjJ => by
              have hjJ' : j < J := hjJ
              exact (hZc_prop j hj1 (by omega)).2.2 (i + 4))
          have hCf_eq : Cf J i = Cf_raw ⟨(J, i), hJ2⟩ := dite_eq_left hJ2
          rw [hCf_eq]; exact h1
        have hmode_sol : ∀ k ∈ idx J, ∃ p : (ℝ → ℝ) × (ℝ → ℝ),
            (∀ y, p.1 (-y) = -p.1 y) ∧ (∀ y, p.2 (-y) = p.2 y) ∧
            (∀ a : ℝ × ℝ, a.2 ∈ P.E →
              (J : ℝ) * μ * modeFun k p.1 p.2 a - torusModeOp P k p.1 p.2 a =
                modeFun k (fun y => -fourierCosCoeff k FJ y) (fun y => fourierSinCoeff k FJ y) a) ∧
            (∀ i : ℕ, ContDiffOn ℝ i p.1 P.E ∧ ContDiffOn ℝ i p.2 P.E ∧
              CmLe P i (modeFun k p.1 p.2)
                (CmodeMax J i * (2 * (Cf J i * (1 + B_lvl (K + 1) (i + 4)) ^ J)) *
                  (L ^ 12) ^ (2 * ((J - 1) / 2)))) := by
          intro k hk
          have hk_Icc : k ∈ Finset.Icc 1 J := (Finset.mem_filter.mp hk).1
          have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk_Icc).1
          have hk_par : k % 2 = J % 2 := (Finset.mem_filter.mp hk).2
          have hL_jk : (smData ⟨(J, k), ⟨hJ2, hk1⟩⟩).1 ≤ L :=
            (hL_solve_ge J (Finset.mem_Icc.mpr ⟨hJ2, hKn⟩) k hk_Icc ⟨hJ2, hk1⟩).trans hL_solve
          let g₁ : ℝ → ℝ := fun y => -fourierCosCoeff k FJ y
          let g₂ : ℝ → ℝ := fun y => fourierSinCoeff k FJ y
          have hg_cd : ∀ s : ℕ, ContDiffOn ℝ s g₁ P.E ∧ ContDiffOn ℝ s g₂ P.E := fun s => by
            have hfc := contDiffOn_fourierCoeff hlo hlt k (by
              have := hCf_nn J s; have := hB_nn (K + 1) (s + 4); positivity) (hFJ_cm s)
            exact ⟨(hfc.1.of_le (by exact_mod_cast Nat.le_add_right s 3)).neg,
              hfc.2.1.of_le (by exact_mod_cast Nat.le_add_right s 3)⟩
          obtain ⟨Ak, Bk, hAk_odd, hBk_even, hAk_eq, hAk_cm⟩ :=
            (hsmData ⟨(J, k), ⟨hJ2, hk1⟩⟩).2.2 L q Pv hL_jk hcrit g₁ g₂
              (fun y => (fourierCoeff_oddGraph_parity hFJ_symm.1 hFJ_symm.2.1 k y).1)
              (fun y => (fourierCoeff_oddGraph_parity hFJ_symm.1 hFJ_symm.2.1 k y).2)
              hg_cd
          refine ⟨⟨Ak, Bk⟩, hAk_odd, hBk_even, fun q' hq' => ?_, fun i => ?_⟩
          · have heq := hAk_eq q'.2 hq'
            unfold modeFun torusModeOp
            linear_combination -cos ((k : ℝ) * q'.1) * heq.1 + sin ((k : ℝ) * q'.1) * heq.2
          · set Mg : ℝ := 2 * (Cf J i * (1 + B_lvl (K + 1) (i + 4)) ^ J * (L ^ 12) ^ (2 * ((J - 2) / 2)))
            have hMg_nn : 0 ≤ Mg := by have := hCf_nn J i; have := hB_nn (K + 1) (i + 4); positivity
            have hfc := contDiffOn_fourierCoeff hlo hlt k (by
              have := hCf_nn J i; have := hB_nn (K + 1) (i + 4); positivity) (hFJ_cm i)
            have hgb : ∀ s ≤ i + 3, ∀ y ∈ P.E,
                |iteratedDerivWithin s g₁ P.E y| ≤ Mg ∧ |iteratedDerivWithin s g₂ P.E y| ≤ Mg := by
              intro s hs y hy
              have hb := hfc.2.2 s hs y hy
              have hneg_fn : g₁ = -(fourierCosCoeff k FJ) := rfl
              have hneg_d : iteratedDerivWithin s g₁ P.E y = -iteratedDerivWithin s (fourierCosCoeff k FJ) P.E y := by
                have hU := WaveZ1.uniqueDiffOn_profile_E hlo hlt
                rw [hneg_fn, iteratedDerivWithin, iteratedFDerivWithin_neg_apply hU hy]; rfl
              rw [hneg_d, abs_neg]; exact hb
            obtain ⟨hA_cd, hB_cd, _, hmode_cm⟩ := hAk_cm i Mg hMg_nn hgb
            refine ⟨hA_cd, hB_cd, CmLe_mono ?_ hmode_cm⟩
            have hC_le := hCmode_le J k i ⟨hJ2, hk1⟩ hk_Icc
            have hfac_pow : (if k = 1 then (L ^ 12) ^ 2 else 1) * (L ^ 12) ^ (2 * ((J - 2) / 2)) ≤
                (L ^ 12) ^ (2 * ((J - 1) / 2)) := by
              split_ifs with hk_eq1
              · subst hk_eq1; rw [← pow_add]
                have hexp : 2 + 2 * ((J - 2) / 2) = 2 * ((J - 1) / 2) := by omega
                rw [hexp]
              · rw [one_mul]; exact pow_le_pow_right₀ hL12_ge1 (by omega)
            have hrew : (smData ⟨(J, k), ⟨hJ2, hk1⟩⟩).2 i * (if k = 1 then (L ^ 12) ^ 2 else 1) * Mg =
                (smData ⟨(J, k), ⟨hJ2, hk1⟩⟩).2 i * (2 * (Cf J i * (1 + B_lvl (K + 1) (i + 4)) ^ J)) *
                  ((if k = 1 then (L ^ 12) ^ 2 else 1) * (L ^ 12) ^ (2 * ((J - 2) / 2))) := by
              dsimp only [Mg]; ring
            rw [hrew]
            have hCf_b_nn : 0 ≤ 2 * (Cf J i * (1 + B_lvl (K + 1) (i + 4)) ^ J) := by
              have := hCf_nn J i; have := hB_nn (K + 1) (i + 4); positivity
            exact mul_le_mul (mul_le_mul_of_nonneg_right hC_le hCf_b_nn) hfac_pow
              (by split_ifs <;> positivity) (mul_nonneg (hCmodeMax_nn J i) hCf_b_nn)
        classical
        choose AB_new hAB_new using fun k : {k // k ∈ idx J} => hmode_sol k.1 k.2
        let A_new : ℕ → ℝ → ℝ := fun k => if hk : k ∈ idx J then (AB_new ⟨k, hk⟩).1 else fun _ => 0
        let B_new : ℕ → ℝ → ℝ := fun k => if hk : k ∈ idx J then (AB_new ⟨k, hk⟩).2 else fun _ => 0
        let Z_new : ℝ × ℝ → ℝ := fun q' => ∑ k ∈ idx J, modeFun k (A_new k) (B_new k) q'
        let Zc' : ℕ → ℝ × ℝ → ℝ := fun j => if j = J then Z_new else Zc j
        let A' : ℕ → ℕ → ℝ → ℝ := fun j => if j = J then A_new else A j
        let B' : ℕ → ℕ → ℝ → ℝ := fun j => if j = J then B_new else B j
        have hZ_new_cm : ∀ i : ℕ, CmLe P i Z_new (B_lvl J i * (L ^ 12) ^ (2 * ((J - 1) / 2))) := fun i => by
          have hsum := CmLe_sum hlo hlt (idx J) (fun k => modeFun k (A_new k) (B_new k))
            (fun _ => CmodeMax J i * (2 * (Cf J i * (1 + B_lvl (K + 1) (i + 4)) ^ J)) *
              (L ^ 12) ^ (2 * ((J - 1) / 2)))
            (fun k hk => by
              simp only [A_new, B_new, hk, ↓reduceDIte]
              exact ((hAB_new ⟨k, hk⟩).2.2.2 i).2.2)
          refine CmLe_mono ?_ hsum
          rw [Finset.sum_const, nsmul_eq_mul]
          have hcard : ((idx J).card : ℝ) ≤ (J : ℝ) := by
            have hc : (idx J).card ≤ J := calc (idx J).card
                ≤ (Finset.Icc 1 J).card := Finset.card_le_card (Finset.filter_subset _ _)
              _ = J := by simp
            exact_mod_cast hc
          have hB_ge : (J : ℝ) * CmodeMax J i * (2 * (Cf J i * (1 + B_lvl (K + 1) (i + 4)) ^ J)) ≤ B_lvl J i :=
            bLvl_step_ge C1_raw CmodeMax Cf K i
          have hfac_nn : 0 ≤ CmodeMax J i * (2 * (Cf J i * (1 + B_lvl (K + 1) (i + 4)) ^ J)) :=
            mul_nonneg (hCmodeMax_nn J i) (by have := hCf_nn J i; have := hB_nn (K + 1) (i + 4); positivity)
          calc ((idx J).card : ℝ) * (CmodeMax J i * (2 * (Cf J i * (1 + B_lvl (K + 1) (i + 4)) ^ J)) *
                (L ^ 12) ^ (2 * ((J - 1) / 2)))
              ≤ (J : ℝ) * (CmodeMax J i * (2 * (Cf J i * (1 + B_lvl (K + 1) (i + 4)) ^ J)) *
                (L ^ 12) ^ (2 * ((J - 1) / 2))) :=
                mul_le_mul_of_nonneg_right hcard (mul_nonneg hfac_nn (by positivity))
            _ = ((J : ℝ) * CmodeMax J i * (2 * (Cf J i * (1 + B_lvl (K + 1) (i + 4)) ^ J))) *
                (L ^ 12) ^ (2 * ((J - 1) / 2)) := by ring
            _ ≤ B_lvl J i * (L ^ 12) ^ (2 * ((J - 1) / 2)) :=
                mul_le_mul_of_nonneg_right hB_ge (by positivity)
        refine ⟨Zc', A', B', ?_, ?_, ?_⟩
        · intro p hp; simp only [Zc', show (1 : ℕ) ≠ J by omega, ↓reduceIte]; exact hZ1_eq p hp
        · intro j hj1 hjJ
          by_cases hj_eq : j = J
          · subst hj_eq
            simp only [Zc', A', B', ↓reduceIte]
            refine ⟨rfl, fun k hk => ?_, hZ_new_cm⟩
            simp only [A_new, B_new, hk, ↓reduceDIte]
            have hsol := hAB_new ⟨k, hk⟩
            exact ⟨hsol.1, hsol.2.1, (hsol.2.2.2 1).1, (hsol.2.2.2 1).2.1⟩
          · simp only [Zc', A', B', hj_eq, ↓reduceIte]
            have hp := hZc_prop j hj1 (by omega)
            refine ⟨hp.1, hp.2.1, fun i => CmLe_mono ?_ (hp.2.2 i)⟩
            exact mul_le_mul_of_nonneg_right (hB_mono (Nat.le_succ (K + 1)) i) (by positivity)
        · intro j hj2 hjJ p hp
          have hforc_eq : torusForcing ϱ d P Zc' j p = torusForcing ϱ d P Zc j p :=
            torusForcing_congr_lt ϱ (J := j) (fun l _ hlj => by
              have hne : l ≠ J := by omega
              simp only [Zc', hne, ↓reduceIte]) p
          rw [hforc_eq]
          by_cases hj_eq : j = J
          · subst hj_eq
            simp only [Zc', A', B', ↓reduceIte]
            dsimp only [Z_new]
            rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
            have hsum_eq : ∑ k ∈ idx J, ((J : ℝ) * μ * modeFun k (A_new k) (B_new k) p -
                  torusModeOp P k (A_new k) (B_new k) p) =
                ∑ k ∈ idx J, modeFun k (fun y => -fourierCosCoeff k FJ y) (fun y => fourierSinCoeff k FJ y) p :=
              Finset.sum_congr rfl fun k hk => by
                simp only [A_new, B_new, hk, ↓reduceDIte]
                exact (hAB_new ⟨k, hk⟩).2.2.1 p hp
            rw [hsum_eq]
            have hFJ_int : IntervalIntegrable (fun x => FJ (x, p.2)) volume 0 (2 * π) :=
              ((hFJ_cm 0).1.continuousOn.comp_continuous (continuous_id.prodMk continuous_const)
                fun x => ⟨trivial, hp⟩).intervalIntegrable _ _
            have hproj := fourierProj_eq_sum_modeFun hFJ_symm.2.2.1 hFJ_int (hFJ_mean p.2 hp) p.1
            rw [← hproj]
            exact (hFJ_symm.2.2.2 p hp).symm
          · simp only [Zc', A', B', hj_eq, ↓reduceIte]
            exact hZc_pde j hj2 (by omega) p hp
  obtain ⟨Zc_raw, A_raw, B_raw, hZ1_raw, hZc_prop, hZc_pde⟩ := hind n hn1 le_rfl
  let Zc : ℕ → ℝ × ℝ → ℝ := fun j => if 1 ≤ j ∧ j ≤ n then Zc_raw j else fun _ => 0
  have hZc_eq_in : ∀ j, 1 ≤ j → j ≤ n → Zc j = Zc_raw j := fun j h1 h2 => by
    simp only [Zc, h1, h2, and_self, ↓reduceIte]
  refine ⟨Zc, ?_, ?_, ?_, ?_⟩
  · intro p hp
    rw [hZc_eq_in 1 le_rfl hn1, hZ1_raw p hp]
    unfold modeFun; simp only [Nat.cast_one, one_mul]
  · intro j
    by_cases hj : 1 ≤ j ∧ j ≤ n
    · rw [hZc_eq_in j hj.1 hj.2]
      have hp := hZc_prop j hj.1 hj.2
      refine ⟨fun i => ⟨Cb i * (L ^ 12) ^ (2 * ((j - 1) / 2)), hp.2.2 i⟩, ?_, ?_⟩
      · rw [hp.1]; intro q'; rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun k hk => oddGraph_modeFun (hp.2.1 k hk).1 (hp.2.1 k hk).2.1 q'
      · rw [hp.1]
        exact IsTrigPolyX.sum (idx j) _ _ fun k hk =>
          isTrigPolyX_modeFun (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).2 _ _
    · simp only [Zc, hj, ↓reduceIte]
      exact ⟨fun i => ⟨0, CmLe_zero i le_rfl⟩, fun _ => by simp, IsTrigPolyX.zero j⟩
  · intro i j hj1 hjn
    rw [hZc_eq_in j hj1 hjn]
    exact (hZc_prop j hj1 hjn).2.2 i
  · intro r hr0 hr_le
    have hrL12 : r * L ^ 12 ≤ (L ^ 10)⁻¹ := by
      calc r * L ^ 12 ≤ (L ^ 22)⁻¹ * L ^ 12 := mul_le_mul_of_nonneg_right hr_le (by positivity)
        _ = (L ^ 10)⁻¹ := by
            have : L ^ 22 = L ^ 10 * L ^ 12 := by rw [← pow_add]
            rw [this, mul_inv]; field_simp [hL_pos.ne']
    have hrL12_le1 : r * L ^ 12 ≤ 1 := hrL12.trans (inv_le_one_of_one_le₀ (one_le_pow₀ hL1))
    have hr_le_invL : r ≤ L⁻¹ := hr_le.trans (inv_anti₀ hL_pos (by
      calc L = L ^ 1 := (pow_one L).symm
        _ ≤ L ^ 22 := pow_le_pow_right₀ hL1 (by norm_num)))
    constructor
    · -- `(e:approxwave)`
      have hsub_eq : (fun p => (∑ j ∈ Finset.Icc 1 n, r ^ j * Zc j p) - r * Zc 1 p) =
          fun p => ∑ j ∈ Finset.Icc 2 n, r ^ j * Zc j p := funext fun p => by
        have h12 : Finset.Icc 1 n = insert 1 (Finset.Icc 2 n) := by
          ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [h12, Finset.sum_insert (by simp : (1 : ℕ) ∉ Finset.Icc 2 n), pow_one]; ring
      rw [hsub_eq]
      have hterm : ∀ j ∈ Finset.Icc 2 n,
          CmLe P m (fun p => r ^ j * Zc j p) (Cb m * (r ^ 2 + r ^ 3 * (L ^ 12) ^ 2)) := fun j hj => by
        have hj2 : 2 ≤ j := (Finset.mem_Icc.mp hj).1
        have hjn : j ≤ n := (Finset.mem_Icc.mp hj).2
        have hZj : CmLe P m (Zc j) (Cb m * (L ^ 12) ^ (2 * ((j - 1) / 2))) := by
          rw [hZc_eq_in j (by omega) hjn]; exact (hZc_prop j (by omega) hjn).2.2 m
        have h1 := CmLe_const_mul hlo hlt (r ^ j) hZj
        refine CmLe_mono ?_ h1
        rw [abs_of_pos (pow_pos hr0 j)]
        have hpow : r ^ j * (L ^ 12) ^ (2 * ((j - 1) / 2)) ≤ r ^ 2 + r ^ 3 * (L ^ 12) ^ 2 := by
          by_cases hj2' : j = 2
          · subst hj2'; simp only [show 2 * ((2 - 1) / 2) = 0 by omega, pow_zero, mul_one]
            linarith [show 0 ≤ r ^ 3 * (L ^ 12) ^ 2 by positivity]
          · have hj3 : 3 ≤ j := by omega
            have hexp : 2 * ((j - 1) / 2) ≤ 2 + (j - 3) := by omega
            calc r ^ j * (L ^ 12) ^ (2 * ((j - 1) / 2))
                ≤ r ^ j * (L ^ 12) ^ (2 + (j - 3)) :=
                  mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL12_ge1 hexp) (pow_nonneg hr0.le _)
              _ = r ^ 3 * (L ^ 12) ^ 2 * (r * L ^ 12) ^ (j - 3) := by
                  rw [mul_pow, pow_add, show r ^ j = r ^ 3 * r ^ (j - 3) by
                    rw [← pow_add, show 3 + (j - 3) = j by omega]]; ring
              _ ≤ r ^ 3 * (L ^ 12) ^ 2 * 1 :=
                  mul_le_mul_of_nonneg_left (pow_le_one₀ (by positivity) hrL12_le1) (by positivity)
              _ ≤ r ^ 2 + r ^ 3 * (L ^ 12) ^ 2 := by nlinarith [sq_nonneg r]
        calc r ^ j * (Cb m * (L ^ 12) ^ (2 * ((j - 1) / 2)))
            = Cb m * (r ^ j * (L ^ 12) ^ (2 * ((j - 1) / 2))) := by ring
          _ ≤ Cb m * (r ^ 2 + r ^ 3 * (L ^ 12) ^ 2) := mul_le_mul_of_nonneg_left hpow (hCb_nn m)
      have hsum := CmLe_sum hlo hlt (Finset.Icc 2 n) (fun j p => r ^ j * Zc j p)
        (fun _ => Cb m * (r ^ 2 + r ^ 3 * (L ^ 12) ^ 2)) hterm
      refine CmLe_mono ?_ hsum
      rw [Finset.sum_const, nsmul_eq_mul]
      have hcard : ((Finset.Icc 2 n).card : ℝ) ≤ (n : ℝ) := by
        have : (Finset.Icc 2 n).card ≤ n := by simp
        exact_mod_cast this
      calc ((Finset.Icc 2 n).card : ℝ) * (Cb m * (r ^ 2 + r ^ 3 * (L ^ 12) ^ 2))
          ≤ (n : ℝ) * (Cb m * (r ^ 2 + r ^ 3 * (L ^ 12) ^ 2)) :=
            mul_le_mul_of_nonneg_right hcard (mul_nonneg (hCb_nn m) (by positivity))
        _ = Cm * (r ^ 2 + r ^ 3 * (L ^ 12) ^ 2) := by dsimp only [Cm]; ring
    · -- `(e:approxres)` for ANY `u` with `IsSQGVelocity (graphScalarT P Z) u`
      intro u hu
      set Z : ℝ × ℝ → ℝ := fun q' => ∑ j ∈ Finset.Icc 1 n, r ^ j * Zc j q'
      have hZ_cm1 : CmLe P 1 Z (M_small_fac * r) := by
        have hterm1 : ∀ j ∈ Finset.Icc 1 n, CmLe P 1 (fun p => r ^ j * Zc j p) (Cb 1 * r) := fun j hj => by
          have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
          have hjn : j ≤ n := (Finset.mem_Icc.mp hj).2
          have hZj : CmLe P 1 (Zc j) (Cb 1 * (L ^ 12) ^ (2 * ((j - 1) / 2))) := by
            rw [hZc_eq_in j hj1 hjn]; exact (hZc_prop j hj1 hjn).2.2 1
          have h1 := CmLe_const_mul hlo hlt (r ^ j) hZj
          refine CmLe_mono ?_ h1
          rw [abs_of_pos (pow_pos hr0 j)]
          have hpow : r ^ j * (L ^ 12) ^ (2 * ((j - 1) / 2)) ≤ r := by
            calc r ^ j * (L ^ 12) ^ (2 * ((j - 1) / 2))
                ≤ r ^ j * (L ^ 12) ^ (j - 1) :=
                  mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL12_ge1 (Nat.mul_div_le _ 2)) (pow_nonneg hr0.le _)
              _ = r * (r * L ^ 12) ^ (j - 1) := by
                  rw [mul_pow, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel hj1]
              _ ≤ r * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ (by positivity) hrL12_le1) hr0.le
              _ = r := mul_one r
          calc r ^ j * (Cb 1 * (L ^ 12) ^ (2 * ((j - 1) / 2))) =
                Cb 1 * (r ^ j * (L ^ 12) ^ (2 * ((j - 1) / 2))) := by ring
            _ ≤ Cb 1 * r := mul_le_mul_of_nonneg_left hpow (hCb_nn 1)
        have hsum := CmLe_sum hlo hlt (Finset.Icc 1 n) (fun j p => r ^ j * Zc j p) (fun _ => Cb 1 * r) hterm1
        refine CmLe_mono ?_ hsum
        rw [Finset.sum_const, Nat.card_Icc, show n + 1 - 1 = n by omega, nsmul_eq_mul]
        dsimp only [M_small_fac]; exact le_of_eq (by ring)
      have hM0_d : M_small_fac * r ≤ d / 20 := by
        have h1 : 20 * M_small_fac / d ≤ L := by
          have := ((le_max_right _ _).trans (le_max_left _ _)).trans hL_small; linarith
        have h2 : M_small_fac * r ≤ M_small_fac * L⁻¹ := mul_le_mul_of_nonneg_left hr_le_invL hM_small_nn
        have h3 : M_small_fac * L⁻¹ ≤ d / 20 := by
          rw [← div_eq_mul_inv, div_le_iff₀ hL_pos]
          rw [div_le_iff₀ hd] at h1; linarith
        exact h2.trans h3
      have hSmall : SmallZ P 1 (M_small_fac * r) (M_small_fac * r) Z := {
        M0_nonneg := mul_nonneg hM_small_nn hr0.le
        M1_nonneg := mul_nonneg hM_small_nn hr0.le
        bound0 := fun q' hq' => by
          have := hZ_cm1.2 0 (Nat.zero_le 1) q' hq'
          rwa [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs] at this
        bound1 := hZ_cm1
        small0 := by
          rw [hlo_eq]
          have h1 : 4 * M_small_fac / a ≤ L := by
            have := ((le_max_left _ _).trans (le_max_left _ _)).trans hL_small; linarith
          have h2 : M_small_fac * r ≤ M_small_fac * L⁻¹ := mul_le_mul_of_nonneg_left hr_le_invL hM_small_nn
          have h3 : M_small_fac * L⁻¹ ≤ a / 4 := by
            rw [← div_eq_mul_inv, div_le_iff₀ hL_pos]
            rw [div_le_iff₀ ha] at h1; linarith
          exact h2.trans h3
        small1 := by
          have h1 : 8 * M_small_fac ≤ L := by
            have := (le_max_right _ _).trans hL_small; linarith
          have h2 : M_small_fac * r * (1 + 1) ≤ M_small_fac * L⁻¹ * 2 := by
            have := mul_le_mul_of_nonneg_left hr_le_invL hM_small_nn; linarith
          have h3 : M_small_fac * L⁻¹ * 2 ≤ 1 / 4 := by
            rw [mul_right_comm, ← div_eq_mul_inv, div_le_iff₀ hL_pos]; linarith
          exact h2.trans h3
      }
      have htaylor := graphRHS_torus_taylor_eq ϱ hd hd' hP hd_hi hn1 r Zc
        (fun j => Cb 1 * (L ^ 12) ^ (2 * ((j - 1) / 2))) idx A_raw B_raw
        (fun j hj => by rw [hZc_eq_in j (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2]; exact (hZc_prop j (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2).1)
        (fun j hj k hk => (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).1)
        (fun j hj k hk y _ => ((hZc_prop j (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2).2.1 k hk).1 y)
        (fun j hj k hk y _ => ((hZc_prop j (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2).2.1 k hk).2.1 y)
        (fun j hj k hk => ((hZc_prop j (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2).2.1 k hk).2.2.1)
        (fun j hj k hk => ((hZc_prop j (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2).2.1 k hk).2.2.2)
        (fun j hj i => ⟨_, by rw [hZc_eq_in j (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2]; exact (hZc_prop j (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2).2.2 i⟩)
        (fun j _ => mul_nonneg (hCb_nn 1) (by positivity))
        (fun j hj => by rw [hZc_eq_in j (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2]; exact (hZc_prop j (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2).2.2 1)
        hSmall hM0_d hu
      have hdeg1_cancel : ∀ p : ℝ × ℝ, p.2 ∈ P.E →
          (1 : ℝ) * μ * Zc 1 p - ∑ k ∈ idx 1, torusModeOp P k (A_raw 1 k) (B_raw 1 k) p = 0 := fun p hp => by
        have hidx1 : idx 1 = {1} := by decide
        have hp1 := hZc_prop 1 le_rfl hn1
        have hZ1_m : Zc 1 = modeFun 1 (A_raw 1 1) (B_raw 1 1) := by
          rw [hZc_eq_in 1 le_rfl hn1, hp1.1]; funext q'; rw [hidx1, Finset.sum_singleton]
        have hAB1_eq : ∀ y ∈ P.E, A_raw 1 1 y = z1Fre S 1 μ q Pv y ∧ B_raw 1 1 y = z1Fim S 1 μ q Pv y := by
          intro y hy
          have hfn : ∀ x, modeFun 1 (A_raw 1 1) (B_raw 1 1) (x, y) =
              modeFun 1 (z1Fre S 1 μ q Pv) (z1Fim S 1 μ q Pv) (x, y) := fun x => by
            rw [← hZ1_m, hZc_eq_in 1 le_rfl hn1]; exact hZ1_raw (x, y) hy
          have hf1 := fourierCoeff_modeFun_one (A_raw 1 1) (B_raw 1 1) y
          have hf2 := fourierCoeff_modeFun_one (z1Fre S 1 μ q Pv) (z1Fim S 1 μ q Pv) y
          have hc : fourierCosCoeff 1 (modeFun 1 (A_raw 1 1) (B_raw 1 1)) y =
              fourierCosCoeff 1 (modeFun 1 (z1Fre S 1 μ q Pv) (z1Fim S 1 μ q Pv)) y := by
            unfold fourierCosCoeff; congr 1
            exact intervalIntegral.integral_congr fun x _ => by rw [hfn x]
          have hs : fourierSinCoeff 1 (modeFun 1 (A_raw 1 1) (B_raw 1 1)) y =
              fourierSinCoeff 1 (modeFun 1 (z1Fre S 1 μ q Pv) (z1Fim S 1 μ q Pv)) y := by
            unfold fourierSinCoeff; congr 1
            exact intervalIntegral.integral_congr fun x _ => by rw [hfn x]
          exact ⟨by rw [← hf1.1, hc, hf2.1], by rw [← hf1.2, hs, hf2.2]⟩
        rw [hidx1, Finset.sum_singleton, hZ1_m]
        unfold torusModeOp modeFun
        have hGod_congr : S.God (1 : ℕ) (fun t => P.φ t ^ 2 * B_raw 1 1 t) |p.2| =
            S.God 1 (fun t => S.P.φ t * (S.P.φ t * z1Fim S 1 μ q Pv t)) |p.2| := by
          simp only [Nat.cast_one]; unfold Shear.God
          refine intervalIntegral.integral_congr fun t ht => ?_
          change t ∈ uIcc P.lo P.hi at ht
          rw [uIcc_of_le hlt.le] at ht
          have htE : t ∈ P.E := ⟨by rw [abs_of_pos (lt_of_lt_of_le hlo ht.1)]; exact ht.1,
            by rw [abs_of_pos (lt_of_lt_of_le hlo ht.1)]; exact ht.2⟩
          dsimp only; rw [(hAB1_eq t htE).2]; change _ * (P.φ t ^ 2 * _) = _ * (P.φ t * (P.φ t * _)); ring
        have hGev_congr : S.Gev (1 : ℕ) (fun t => P.φ t ^ 2 * A_raw 1 1 t) |p.2| =
            S.Gev 1 (fun t => S.P.φ t * (S.P.φ t * z1Fre S 1 μ q Pv t)) |p.2| := by
          simp only [Nat.cast_one]; unfold Shear.Gev
          refine intervalIntegral.integral_congr fun t ht => ?_
          change t ∈ uIcc P.lo P.hi at ht
          rw [uIcc_of_le hlt.le] at ht
          have htE : t ∈ P.E := ⟨by rw [abs_of_pos (lt_of_lt_of_le hlo ht.1)]; exact ht.1,
            by rw [abs_of_pos (lt_of_lt_of_le hlo ht.1)]; exact ht.2⟩
          dsimp only; rw [(hAB1_eq t htE).1]; change _ * (P.φ t ^ 2 * _) = _ * (P.φ t * (P.φ t * _)); ring
        have heig := wave_eigen_core hlo hlt (fun y hy => lt_of_lt_of_le hF.c_pos (hF.U_lower μ hμ_mem y hy)) hcrit p.2
        change (1 : ℝ) * μ * (-(cos ((1 : ℕ) * p.1) * A_raw 1 1 p.2) + sin ((1 : ℕ) * p.1) * B_raw 1 1 p.2) -
          (-(cos ((1 : ℕ) * p.1) * ((1 : ℕ) * (S.U p.2 * B_raw 1 1 p.2 -
              Real.sign p.2 * S.God (1 : ℕ) (fun t => P.φ t ^ 2 * B_raw 1 1 t) |p.2|))) +
            sin ((1 : ℕ) * p.1) * ((1 : ℕ) * (-S.U p.2 * A_raw 1 1 p.2 +
              S.Gev (1 : ℕ) (fun t => P.φ t ^ 2 * A_raw 1 1 t) |p.2|))) = 0
        rw [hGod_congr, hGev_congr, (hAB1_eq p.2 hp).1, (hAB1_eq p.2 hp).2]
        simp only [Nat.cast_one, one_mul]
        rw [heig.1, heig.2]
        ring
      have hres_eq : ∀ p : ℝ × ℝ, p.2 ∈ P.E →
          -(torusPolyTail ϱ d P n Zc r p + torusRemTerm ϱ d P n Z p) =
          (∑ j ∈ Finset.Icc 1 n, (j : ℝ) * μ * r ^ j * Zc j p) -
            graphRHS 1 0 (fun _ => 0) u Z p := fun p hp => by
        rw [htaylor p hp]
        have h12 : Finset.Icc 1 n = insert 1 (Finset.Icc 2 n) := by
          ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hcancel : (∑ j ∈ Finset.Icc 1 n, (j : ℝ) * μ * r ^ j * Zc j p) -
            ((∑ j ∈ Finset.Icc 1 n, r ^ j * ∑ k ∈ idx j, torusModeOp P k (A_raw j k) (B_raw j k) p) +
              ∑ J ∈ Finset.Icc 2 n, r ^ J * torusForcing ϱ d P Zc J p) = 0 := by
          rw [h12, Finset.sum_insert (by simp : (1 : ℕ) ∉ Finset.Icc 2 n),
            Finset.sum_insert (by simp : (1 : ℕ) ∉ Finset.Icc 2 n)]
          have hrest : ∑ j ∈ Finset.Icc 2 n, (j : ℝ) * μ * r ^ j * Zc j p -
              ((∑ j ∈ Finset.Icc 2 n, r ^ j * ∑ k ∈ idx j, torusModeOp P k (A_raw j k) (B_raw j k) p) +
                ∑ J ∈ Finset.Icc 2 n, r ^ J * torusForcing ϱ d P Zc J p) = 0 := by
            rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
            refine Finset.sum_eq_zero fun j hj => ?_
            have hj2 : 2 ≤ j := (Finset.mem_Icc.mp hj).1
            have hjn : j ≤ n := (Finset.mem_Icc.mp hj).2
            have hpde := hZc_pde j hj2 hjn p hp
            have hfc : torusForcing ϱ d P Zc j p = torusForcing ϱ d P Zc_raw j p :=
              torusForcing_congr_lt ϱ (J := j) (fun l hl1 hlj => hZc_eq_in l hl1 (by omega)) p
            rw [hZc_eq_in j (by omega) hjn, hfc]
            linear_combination r ^ j * hpde
          have h1 := hdeg1_cancel p hp
          simp only [Nat.cast_one, pow_one] at h1 ⊢
          linear_combination r * h1 + hrest
        linear_combination -hcancel
      obtain ⟨htail_cm, hrem_cm_fn⟩ := htr μ hμ_mem hL1 hr0 hr_le (hCb_nn (m + 1)) (Zc := Zc)
        (fun j hj => by rw [hZc_eq_in j (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2]; exact (hZc_prop j (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2).2.2 (m + 1))
      have hrem_cm := hrem_cm_fn hSmall hM0_d
      have hrem_cm' : CmLe P m (torusRemTerm ϱ d P n Z)
          (Cr * (1 + Cb (m + 1)) ^ (n + m + 2) * r * (L ^ (10 * n))⁻¹) := by
        refine CmLe_mono ?_ hrem_cm
        have hr_pow : r ^ (n + 1) ≤ r * (L ^ (10 * n))⁻¹ := by
          calc r ^ (n + 1) = r * r ^ n := by rw [pow_succ']
            _ ≤ r * ((L ^ 22)⁻¹) ^ n := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr0.le hr_le n) hr0.le
            _ = r * (L ^ (22 * n))⁻¹ := by rw [inv_pow, ← pow_mul]
            _ ≤ r * (L ^ (10 * n))⁻¹ :=
                mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) (pow_le_pow_right₀ hL1 (by omega))) hr0.le
        calc Cr * (1 + Cb (m + 1)) ^ (n + m + 2) * r ^ (n + 1)
            ≤ Cr * (1 + Cb (m + 1)) ^ (n + m + 2) * (r * (L ^ (10 * n))⁻¹) :=
              mul_le_mul_of_nonneg_left hr_pow (by have := hCb_nn (m + 1); positivity)
          _ = Cr * (1 + Cb (m + 1)) ^ (n + m + 2) * r * (L ^ (10 * n))⁻¹ := by ring
      set M_tot : ℝ := (Ct * (1 + Cb (m + 1)) ^ (n + 1) + Cr * (1 + Cb (m + 1)) ^ (n + m + 2)) * r * (L ^ (10 * n))⁻¹
      have htot_cm : CmLe P m (fun p => -(torusPolyTail ϱ d P n Zc r p + torusRemTerm ϱ d P n Z p)) M_tot := by
        refine WaveZ1.CmLe_neg hlo hlt (CmLe_mono ?_ (CmLe_add hlo hlt htail_cm hrem_cm'))
        dsimp only [M_tot]; exact le_of_eq (by ring)
      have hZc_per_in : ∀ j ∈ Finset.Icc 1 n, PerX 1 (Zc j) := fun j hj => by
        rw [hZc_eq_in j (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2,
          (hZc_prop j (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2).1]
        intro q'; exact Finset.sum_congr rfl fun k _ => perX_one_modeFun k (A_raw j k) (B_raw j k) q'
      have hres_per : ∀ p : ℝ × ℝ, p.2 ∈ P.E →
          -(torusPolyTail ϱ d P n Zc r (p.1 + 2 * π * 1, p.2) + torusRemTerm ϱ d P n Z (p.1 + 2 * π * 1, p.2)) =
          -(torusPolyTail ϱ d P n Zc r p + torusRemTerm ϱ d P n Z p) := fun p hp => by
        rw [hres_eq (p.1 + 2 * π * 1, p.2) hp, hres_eq p hp]
        exact perX_one_torus_residual hZc_per_in hu.2.1 p
      have hV_eq : 4 * π * (P.hi - P.lo) = V := by
        rw [hhi_eq, hlo_eq]; dsimp only [V]; ring
      have hC_bound : ((m + 1 : ℝ) * √(4 * π * (P.hi - P.lo))) * M_tot ≤ r / L ^ A := by
        rw [hV_eq]
        have hrew : ((m + 1 : ℝ) * √V) * M_tot = C_res * r * (L ^ (10 * n))⁻¹ := by
          dsimp only [C_res, M_tot]; ring
        rw [hrew, div_eq_mul_inv]
        have hpow_ge : L ^ (A + 1) ≤ L ^ (10 * n) := pow_le_pow_right₀ hL1 (by omega)
        have h1 : C_res * (L ^ (10 * n))⁻¹ ≤ (L ^ A)⁻¹ := by
          calc C_res * (L ^ (10 * n))⁻¹
              ≤ L * (L ^ (A + 1))⁻¹ :=
                mul_le_mul (by linarith) (inv_anti₀ (by positivity) hpow_ge) (by positivity) hL_pos.le
            _ = (L ^ A)⁻¹ := by rw [pow_succ, mul_inv]; field_simp [hL_pos.ne']
        calc C_res * r * (L ^ (10 * n))⁻¹ = r * (C_res * (L ^ (10 * n))⁻¹) := by ring
          _ ≤ r * (L ^ A)⁻¹ := mul_le_mul_of_nonneg_left h1 hr0.le
      have hHm_tail := HmLe_of_CmLe hlo hlt (by have := hCb_nn (m + 1); dsimp only [M_tot]; positivity)
        htot_cm hres_per hC_bound
      exact HmLe_congr_on_E hlo hres_eq hHm_tail

end SQG.WaveSeries
