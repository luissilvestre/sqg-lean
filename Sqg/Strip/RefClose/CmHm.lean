/-
Sobolev / `C^m` bridge and elementary `C^m` / periodicity / `ApStrict` helpers for `sqg.tex` §13.1
(`Sqg/Strip/RefClose/`).

All results here are 100% unconditional (`[propext, Classical.choice, Quot.sound]`, zero `sorry`):
1. Periodicity helpers (`PerX_one_to_nat`, `PerX_add`, `PerX_sub`, `PerX_smul`, `PerX_mul`, `PerX_dx`).
2. `HmLe_of_CmLe_N`: `C^m → H^m` embedding on the `2π N`-cylinder for arbitrary `N > 0` with the
   sharp `√N` factor (`(m + 1) * √(4 * π * N * (P.hi - P.lo)) * M`).
3. `CmLe_of_HmLe`: period-uniform `H^{k+2} ↪ C^k` Sobolev embedding wrapper around
   `SQG.Cyl.cyl_sobolev_Ck_embedding`.
4. `CmLe` / `CmLe2` / `FieldCmLe` algebra on `univ ×ˢ P.E` (add, sub, neg, smul, mul, dx,
   horizontal rescaling `scaleX`, global `ContDiff` restriction, `graphOK_of_cmLe`, smooth field
   composition `CmLe_comp_field`, and FTC difference `CmLe_comp_field_sub`).
5. `exists_ApStrict`: construction of the finite strict-supercritical frequency set `Ap : Finset ℕ`
   satisfying `ApStrict S lv lamf N Ap`.
-/
import Sqg.Strip.Slow
import Sqg.Strip.Cyl.Sobolev
import Sqg.Strip.Nonlinear.HmCalc
import Sqg.Strip.Nonlinear.PureAndFirst

set_option maxSynthPendingDepth 3

open Real Set MeasureTheory Filter
open scoped ContDiff Topology ENNReal

noncomputable section

namespace SQG.RefClose

/-! ### 1. Geometry of `P.E` and periodicity helpers -/

lemma profile_E_eq_union {P : Profile} (hlo : 0 < P.lo) :
    P.E = Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi := by
  ext y
  simp only [Profile.E, mem_ofPred_eq, mem_union, mem_Icc, abs_le]
  constructor
  · rintro ⟨h1, h2, h3⟩
    rcases le_or_gt 0 y with hy | hy
    · rw [abs_of_nonneg hy] at h1; exact Or.inr ⟨h1, h3⟩
    · rw [abs_of_neg hy] at h1; exact Or.inl ⟨h2, by linarith⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · have hy : y < 0 := by linarith
      rw [abs_of_neg hy]; exact ⟨by linarith, h1, by linarith⟩
    · have hy : 0 ≤ y := by linarith
      rw [abs_of_nonneg hy]; exact ⟨h1, by linarith, h2⟩

lemma uniqueDiffOn_univ_prod_E {P : Profile} (hP : P.IsStrip) :
    UniqueDiffOn ℝ ((univ : Set ℝ) ×ˢ P.E) := by
  have hE_ud : UniqueDiffOn ℝ P.E := by
    rw [profile_E_eq_union hP.lo_pos]
    intro y hy
    rcases hy with hy1 | hy2
    · exact (uniqueDiffOn_Icc (by linarith [hP.lo_lt_hi] : -P.hi < -P.lo) y hy1).mono subset_union_left
    · exact (uniqueDiffOn_Icc hP.lo_lt_hi y hy2).mono subset_union_right
  exact uniqueDiffOn_univ.prod hE_ud

lemma PerX_one_to_nat {α : Type*} {f : ℝ × ℝ → α} (hf : PerX 1 f) (N : ℕ) :
    PerX (N : ℝ) f := by
  intro q
  induction N generalizing q with
  | zero => simp
  | succ N ih =>
    have hrew : q.1 + 2 * π * ((N + 1 : ℕ) : ℝ) = (q.1 + 2 * π * (N : ℝ)) + 2 * π * 1 := by
      push_cast; ring
    rw [hrew, hf (q.1 + 2 * π * (N : ℝ), q.2)]
    exact ih q

lemma PerX_add {f g : ℝ × ℝ → ℝ} {N : ℝ} (hf : PerX N f) (hg : PerX N g) :
    PerX N (fun q => f q + g q) := fun q => by dsimp only; rw [hf q, hg q]

lemma PerX_add_vec {f g : ℝ × ℝ → ℝ × ℝ} {N : ℝ} (hf : PerX N f) (hg : PerX N g) :
    PerX N (fun q => f q + g q) := fun q => by dsimp only; rw [hf q, hg q]

lemma PerX_sub {f g : ℝ × ℝ → ℝ} {N : ℝ} (hf : PerX N f) (hg : PerX N g) :
    PerX N (fun q => f q - g q) := fun q => by dsimp only; rw [hf q, hg q]

lemma PerX_neg {f : ℝ × ℝ → ℝ} {N : ℝ} (hf : PerX N f) :
    PerX N (fun q => -f q) := fun q => by dsimp only; rw [hf q]

lemma PerX_smul {f : ℝ × ℝ → ℝ} {N : ℝ} (c : ℝ) (hf : PerX N f) :
    PerX N (fun q => c * f q) := fun q => by dsimp only; rw [hf q]

lemma PerX_mul {f g : ℝ × ℝ → ℝ} {N : ℝ} (hf : PerX N f) (hg : PerX N g) :
    PerX N (fun q => f q * g q) := fun q => by dsimp only; rw [hf q, hg q]

lemma PerX_dx {f : ℝ × ℝ → ℝ} {N : ℝ} (hf : PerX N f) :
    PerX N (dx f) := by
  intro q
  unfold dx
  have hshift : (fun x : ℝ => f (x + 2 * π * N, q.2)) = fun x => f (x, q.2) := by
    ext x; exact hf (x, q.2)
  have hd : deriv (fun x : ℝ => f (x + 2 * π * N, q.2)) q.1 =
      deriv (fun x : ℝ => f (x, q.2)) (q.1 + 2 * π * N) :=
    deriv_comp_add_const (f := fun x => f (x, q.2)) (2 * π * N) q.1
  rw [hshift] at hd
  exact hd.symm

lemma PerX_comp_field {Φ : ℝ × ℝ → ℝ × ℝ} {Z : ℝ × ℝ → ℝ} {N : ℝ}
    (hΦ : PerX N Φ) (hZ : PerX N Z) :
    PerX N (fun q => Φ (q.1, q.2 + Z q)) := fun q => by
  dsimp only
  rw [hZ q]
  exact hΦ (q.1, q.2 + Z q)

/-! ### 2. `C^m → H^m` embedding on the `2π N`-cylinder (sharp `√N` scaling) -/

private def dxy' (l i : ℕ) (f : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  iteratedFDeriv ℝ (l + i) f q (fun r : Fin (l + i) => if (r : ℕ) < l then (0, 1) else (1, 0))

private lemma iteratedFDeriv_cast {k₁ k₂ : ℕ} (h : k₁ = k₂) (f : ℝ × ℝ → ℝ) (q : ℝ × ℝ)
    (v : Fin k₁ → ℝ × ℝ) :
    iteratedFDeriv ℝ k₁ f q v = iteratedFDeriv ℝ k₂ f q (v ∘ Fin.cast h.symm) := by
  subst h; rfl

private lemma iteratedFDeriv_const_zero_apply (k : ℕ) (q : ℝ × ℝ) (v : Fin k → ℝ × ℝ) :
    iteratedFDeriv ℝ k (fun _ : ℝ × ℝ => (0 : ℝ)) q v = 0 := by
  cases k with
  | zero => simp
  | succ k =>
    rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k)]
    simp

private lemma hasDerivAt_dxy_fst' {i j : ℕ} {f : ℝ × ℝ → ℝ} {q : ℝ × ℝ}
    (hf : ContDiffAt ℝ ((i + j + 1 : ℕ) : WithTop ℕ∞) f q) :
    HasDerivAt (fun x => dxy i j f (x, q.2)) (dxy (i + 1) j f q) q.1 := by
  have h1 : HasFDerivAt (iteratedFDeriv ℝ (i + j) f)
      ((iteratedFDeriv ℝ (i + j + 1) f q).curryLeft) q := by
    have hcd : ContDiffAt ℝ 1 (iteratedFDeriv ℝ (i + j) f) q :=
      hf.iteratedFDeriv_right (by norm_cast; omega)
    have hfd := (hcd.differentiableAt (by simp)).hasFDerivAt
    rwa [fderiv_iteratedFDeriv] at hfd
  set v : Fin (i + j) → ℝ × ℝ := fun l => if (l : ℕ) < i then (1, 0) else (0, 1)
  have heval : HasFDerivAt (fun p => iteratedFDeriv ℝ (i + j) f p v)
      ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin (i + j) => ℝ × ℝ) ℝ v).comp
        ((iteratedFDeriv ℝ (i + j + 1) f q).curryLeft)) q :=
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin (i + j) => ℝ × ℝ) ℝ v).hasFDerivAt.comp q h1
  have hline : HasDerivAt (fun x : ℝ => (x, q.2)) ((1 : ℝ), (0 : ℝ)) q.1 :=
    (hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2)
  have hcomp := heval.comp_hasDerivAt q.1 hline
  refine hcomp.congr_deriv ?_
  simp only [ContinuousLinearMap.comp_apply, ContinuousMultilinearMap.apply_apply,
    ContinuousMultilinearMap.curryLeft_apply, dxy]
  rw [iteratedFDeriv_cast (show i + j + 1 = i + 1 + j by omega)]
  congr 1; funext r
  rcases r with ⟨rval, hrlt⟩
  cases rval with
  | zero => simp [Fin.cons]
  | succ rval => simp [Fin.cons, v]

private lemma hasDerivAt_dxy_snd_zero {j : ℕ} {f : ℝ × ℝ → ℝ} {q : ℝ × ℝ}
    (hf : ContDiffAt ℝ ((j + 1 : ℕ) : WithTop ℕ∞) f q) :
    HasDerivAt (fun y => dxy 0 j f (q.1, y)) (dxy 0 (j + 1) f q) q.2 := by
  have h1 : HasFDerivAt (iteratedFDeriv ℝ j f) ((iteratedFDeriv ℝ (j + 1) f q).curryLeft) q := by
    have hcd : ContDiffAt ℝ 1 (iteratedFDeriv ℝ j f) q :=
      hf.iteratedFDeriv_right (by norm_cast; omega)
    have hfd := (hcd.differentiableAt (by simp)).hasFDerivAt
    rwa [fderiv_iteratedFDeriv] at hfd
  set v : Fin j → ℝ × ℝ := fun _ => (0, 1)
  have heval : HasFDerivAt (fun p => iteratedFDeriv ℝ j f p v)
      ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin j => ℝ × ℝ) ℝ v).comp
        ((iteratedFDeriv ℝ (j + 1) f q).curryLeft)) q :=
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin j => ℝ × ℝ) ℝ v).hasFDerivAt.comp q h1
  have hline : HasDerivAt (fun y : ℝ => (q.1, y)) ((0 : ℝ), (1 : ℝ)) q.2 :=
    (hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2)
  have hcomp := heval.comp_hasDerivAt q.2 hline
  have hfn : (fun y => dxy 0 j f (q.1, y)) = fun y => iteratedFDeriv ℝ j f (q.1, y) v := by
    funext y; unfold dxy; rw [iteratedFDeriv_cast (zero_add j)]; congr 1
  rw [hfn]
  refine hcomp.congr_deriv ?_
  simp only [ContinuousLinearMap.comp_apply, ContinuousMultilinearMap.apply_apply,
    ContinuousMultilinearMap.curryLeft_apply, dxy]
  rw [iteratedFDeriv_cast (zero_add (j + 1)).symm]
  congr 1; funext r
  rcases r with ⟨rval, hrlt⟩
  cases rval with
  | zero => simp [Fin.cons]
  | succ rval => simp [Fin.cons, v]

private lemma hasDerivAt_dxy'_snd {l i : ℕ} {f : ℝ × ℝ → ℝ} {q : ℝ × ℝ}
    (hf : ContDiffAt ℝ ((l + i + 1 : ℕ) : WithTop ℕ∞) f q) :
    HasDerivAt (fun y => dxy' l i f (q.1, y)) (dxy' (l + 1) i f q) q.2 := by
  have h1 : HasFDerivAt (iteratedFDeriv ℝ (l + i) f)
      ((iteratedFDeriv ℝ (l + i + 1) f q).curryLeft) q := by
    have hcd : ContDiffAt ℝ 1 (iteratedFDeriv ℝ (l + i) f) q :=
      hf.iteratedFDeriv_right (by norm_cast; omega)
    have hfd := (hcd.differentiableAt (by simp)).hasFDerivAt
    rwa [fderiv_iteratedFDeriv] at hfd
  set v : Fin (l + i) → ℝ × ℝ := fun r => if (r : ℕ) < l then (0, 1) else (1, 0)
  have heval : HasFDerivAt (fun p => iteratedFDeriv ℝ (l + i) f p v)
      ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin (l + i) => ℝ × ℝ) ℝ v).comp
        ((iteratedFDeriv ℝ (l + i + 1) f q).curryLeft)) q :=
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin (l + i) => ℝ × ℝ) ℝ v).hasFDerivAt.comp q h1
  have hline : HasDerivAt (fun y : ℝ => (q.1, y)) ((0 : ℝ), (1 : ℝ)) q.2 :=
    (hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2)
  have hcomp := heval.comp_hasDerivAt q.2 hline
  refine hcomp.congr_deriv ?_
  simp only [ContinuousLinearMap.comp_apply, ContinuousMultilinearMap.apply_apply,
    ContinuousMultilinearMap.curryLeft_apply, dxy']
  rw [iteratedFDeriv_cast (show l + i + 1 = l + 1 + i by omega)]
  congr 1; funext r
  rcases r with ⟨rval, hrlt⟩
  cases rval with
  | zero => simp [Fin.cons]
  | succ rval => simp [Fin.cons, v]

private lemma dxy_perX_N {N : ℝ} {i j : ℕ} {f : ℝ × ℝ → ℝ} (hper : PerX N f) :
    PerX N (dxy i j f) := by
  intro q
  unfold dxy
  have hcomp : iteratedFDeriv ℝ (i + j) (fun p : ℝ × ℝ => f (p + (2 * π * N, 0))) q =
      iteratedFDeriv ℝ (i + j) f (q + (2 * π * N, 0)) :=
    iteratedFDeriv_comp_add_right (f := f) (i + j) (2 * π * N, 0) q
  have hfn : (fun p : ℝ × ℝ => f (p + (2 * π * N, 0))) = f := by
    funext p
    have hp : p + (2 * π * N, 0) = (p.1 + 2 * π * N, p.2) := by ext <;> simp
    rw [hp]; exact hper p
  rw [hfn] at hcomp
  have hq : q + (2 * π * N, 0) = (q.1 + 2 * π * N, q.2) := by ext <;> simp
  rw [hq] at hcomp
  rw [← hcomp]

private lemma dxy_zero_of_eq_zero_nhds {i j : ℕ} {ψ : ℝ × ℝ → ℝ} {q : ℝ × ℝ}
    (h : ψ =ᶠ[𝓝 q] fun _ => (0 : ℝ)) : dxy i j ψ q = 0 := by
  unfold dxy
  rw [(h.iteratedFDeriv ℝ (i + j)).self_of_nhds]
  exact iteratedFDeriv_const_zero_apply (i + j) q _

private lemma ibp_x_periodic_L {L : ℝ} {g h g' h' : ℝ → ℝ}
    (hg_per : g L = g 0) (hh_per : h L = h 0)
    (hg : ∀ x ∈ uIcc (0 : ℝ) L, HasDerivAt g (g' x) x)
    (hh : ∀ x ∈ uIcc (0 : ℝ) L, HasDerivAt h (h' x) x)
    (hg'_cont : ContinuousOn g' (uIcc 0 L))
    (hh'_cont : ContinuousOn h' (uIcc 0 L)) :
    ∫ x in (0 : ℝ)..L, g x * h' x = -∫ x in (0 : ℝ)..L, g' x * h x := by
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hg hh
    hg'_cont.intervalIntegrable hh'_cont.intervalIntegrable
  rw [hg_per, hh_per, sub_self] at hibp
  linarith

private lemma ibp_y_compact {a b : ℝ} {g h g' h' : ℝ → ℝ}
    (hha : h a = 0) (hhb : h b = 0)
    (hg : ∀ y ∈ uIcc a b, HasDerivAt g (g' y) y)
    (hh : ∀ y ∈ uIcc a b, HasDerivAt h (h' y) y)
    (hg'_cont : ContinuousOn g' (uIcc a b))
    (hh'_cont : ContinuousOn h' (uIcc a b)) :
    ∫ y in a..b, g y * h' y = -∫ y in a..b, g' y * h y := by
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hg hh
    hg'_cont.intervalIntegrable hh'_cont.intervalIntegrable
  rw [hha, hhb, mul_zero, mul_zero, sub_self] at hibp
  linarith

private lemma cylMeasure_univ_eq_N {P : Profile} (hlo : 0 < P.lo) (hlt : P.lo < P.hi)
    {N : ℝ} (hN : 0 < N) :
    cylMeasure N P univ = ENNReal.ofReal (4 * π * N * (P.hi - P.lo)) := by
  unfold cylMeasure
  rw [Measure.prod_apply MeasurableSet.univ]
  have h1 : ∀ x : ℝ, (volume.restrict P.E) (Prod.mk x ⁻¹' univ) =
      ENNReal.ofReal (2 * (P.hi - P.lo)) := fun _ => by
    rw [preimage_univ, Measure.restrict_apply_univ, profile_E_eq_union hlo]
    have hdisj : Disjoint (Icc (-P.hi) (-P.lo)) (Icc P.lo P.hi) :=
      Set.disjoint_left.mpr fun y h1 h2 => by linarith [h1.2, h2.1]
    rw [measure_union hdisj measurableSet_Icc, Real.volume_Icc, Real.volume_Icc,
      ← ENNReal.ofReal_add (by linarith) (by linarith)]
    congr 1; ring
  simp_rw [h1]
  have h2piN : 0 ≤ 2 * π * N := by positivity
  rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero,
    ← ENNReal.ofReal_mul (by linarith)]
  congr 1; ring

set_option maxHeartbeats 600000 in
/-- **`C^m → H^m` embedding on the `2π N`-cylinder** with sharp `√N` scaling. -/
theorem HmLe_of_CmLe_N {P : Profile} (hlo : 0 < P.lo) (hlt : P.lo < P.hi)
    {N : ℝ} (hN : 0 < N) {m : ℕ} {f : ℝ × ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hper : PerX N f) (hcm : CmLe P m f M) :
    HmLe N P m f ((m + 1 : ℝ) * √(4 * π * N * (P.hi - P.lo)) * M) := by
  have h2piN_pos : 0 < 2 * π * N := by positivity
  have hE_eq : P.E = Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi := profile_E_eq_union hlo
  have hE_meas : MeasurableSet P.E := by
    rw [hE_eq]; exact measurableSet_Icc.union measurableSet_Icc
  have hE_comp : IsCompact P.E := by rw [hE_eq]; exact isCompact_Icc.union isCompact_Icc
  have hVol : cylMeasure N P univ = ENNReal.ofReal (4 * π * N * (P.hi - P.lo)) :=
    cylMeasure_univ_eq_N hlo hlt hN
  have hFin : IsFiniteMeasure (cylMeasure N P) := ⟨by rw [hVol]; exact ENNReal.ofReal_lt_top⟩
  have hf_int : Integrable f (cylMeasure N P) := by
    have hmeas : AEStronglyMeasurable f (cylMeasure N P) := by
      have hc := hcm.1.continuousOn
      have hset : MeasurableSet (Ioc (0 : ℝ) (2 * π * N) ×ˢ P.E) := measurableSet_Ioc.prod hE_meas
      have hsub : Ioc (0 : ℝ) (2 * π * N) ×ˢ P.E ⊆ univ ×ˢ P.E := prod_mono (subset_univ _) subset_rfl
      rw [cylMeasure, Measure.prod_restrict]
      exact (hc.mono hsub).aestronglyMeasurable hset
    refine (integrable_const M).mono' hmeas ?_
    rw [cylMeasure, Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod hE_meas)] with q hq
    have h0 := hcm.2 0 (Nat.zero_le m) q ⟨mem_univ _, hq.2⟩
    simpa [norm_iteratedFDerivWithin_zero] using h0
  refine ⟨hf_int, ?_⟩
  set V : ℝ := 4 * π * N * (P.hi - P.lo)
  have hV_pos : 0 < V := by
    have hsub : 0 < P.hi - P.lo := by linarith
    positivity
  have hweak_le : ∀ i j : ℕ, i + j ≤ m →
      weakL2 N P i j f ≤ ENNReal.ofReal (√V * M) := by
    intro i j hij
    unfold weakL2
    refine iSup_le fun ⟨ψ, htest, hψL2⟩ => ?_
    rcases htest with ⟨hψ_cd, hψ_per, δ, hδ, hψ_supp⟩
    set U : Set (ℝ × ℝ) := univ ×ˢ (Ioo (-P.hi) (-P.lo) ∪ Ioo P.lo P.hi)
    have hU_open : IsOpen U := isOpen_univ.prod (isOpen_Ioo.union isOpen_Ioo)
    have hU_sub : U ⊆ univ ×ˢ P.E :=
      prod_mono subset_rfl (by rw [hE_eq]; exact union_subset_union Ioo_subset_Icc_self Ioo_subset_Icc_self)
    have hf_at : ∀ q ∈ U, ContDiffAt ℝ m f q := fun q hq =>
      (hcm.1.mono hU_sub).contDiffAt (hU_open.mem_nhds hq)
    by_cases hroom : 2 * δ < P.hi - P.lo
    · set a₁ : ℝ := P.lo + δ / 2 with ha₁_def
      set b₁ : ℝ := P.hi - δ / 2 with hb₁_def
      have hab₁ : a₁ ≤ b₁ := by linarith
      have hψ_zero_near : ∀ (k l : ℕ) (q : ℝ × ℝ),
          (|q.2| < P.lo + δ ∨ P.hi - δ < |q.2|) → dxy k l ψ q = 0 := fun k l q hq => by
        refine dxy_zero_of_eq_zero_nhds ?_
        have hopen : IsOpen {p : ℝ × ℝ | |p.2| < P.lo + δ ∨ P.hi - δ < |p.2|} :=
          (isOpen_lt (continuous_abs.comp continuous_snd) continuous_const).union
            (isOpen_lt continuous_const (continuous_abs.comp continuous_snd))
        filter_upwards [hopen.mem_nhds hq] with p hp
        exact hψ_supp p (hp.elim (fun h => Or.inl h.le) (fun h => Or.inr h.le))
      have hibp_x : ∀ y ∈ Ioo (-P.hi) (-P.lo) ∪ Ioo P.lo P.hi,
          ∫ x in (0 : ℝ)..(2 * π * N), f (x, y) * dxy i j ψ (x, y) =
            (-1 : ℝ) ^ i * ∫ x in (0 : ℝ)..(2 * π * N), dxy i 0 f (x, y) * dxy 0 j ψ (x, y) := by
        intro y hy
        have hstep : ∀ k ≤ i,
            ∫ x in (0 : ℝ)..(2 * π * N), dxy (i - k) 0 f (x, y) * dxy k j ψ (x, y) =
              (-1 : ℝ) ^ k * ∫ x in (0 : ℝ)..(2 * π * N), dxy i 0 f (x, y) * dxy 0 j ψ (x, y) := by
          intro k
          induction k with
          | zero => intro _; simp
          | succ k ih =>
            intro hk
            have hle : i - (k + 1) + 1 = i - k := by omega
            have hcd_f : ∀ x : ℝ, ContDiffAt ℝ ((i - (k + 1) + 0 + 1 : ℕ) : WithTop ℕ∞) f (x, y) := fun x =>
              (hf_at (x, y) ⟨mem_univ _, hy⟩).of_le (by norm_cast; omega)
            have hcd_ψ : ∀ x : ℝ, ContDiffAt ℝ ((k + j + 1 : ℕ) : WithTop ℕ∞) ψ (x, y) := fun x =>
              (hψ_cd.contDiffAt).of_le (by simp)
            have hcont_f' : Continuous (fun x => dxy (i - k) 0 f (x, y)) := by
              rw [continuous_iff_continuousAt]; intro x
              have hc : ContinuousAt (iteratedFDeriv ℝ (i - k + 0) f) (x, y) :=
                (hf_at (x, y) ⟨mem_univ _, hy⟩).continuousAt_iteratedFDeriv (by norm_cast; omega)
              have h2 : ContinuousAt (fun t : ℝ => (t, y)) x := (continuous_id.prodMk continuous_const).continuousAt
              exact (ContinuousMultilinearMap.apply ℝ _ ℝ _).continuous.continuousAt.comp
                (hc.comp (g := iteratedFDeriv ℝ (i - k + 0) f) (f := fun t => (t, y)) h2)
            have hcont_ψ' : Continuous (fun x => dxy (k + 1) j ψ (x, y)) := by
              have hc : Continuous (iteratedFDeriv ℝ (k + 1 + j) ψ) := hψ_cd.continuous_iteratedFDeriv (by simp)
              exact (ContinuousMultilinearMap.apply ℝ _ ℝ _).continuous.comp
                (hc.comp (continuous_id.prodMk continuous_const))
            have h1 := ibp_x_periodic_L
              (g := fun x => dxy (i - (k + 1)) 0 f (x, y)) (h := fun x => dxy k j ψ (x, y))
              (g' := fun x => dxy (i - k) 0 f (x, y)) (h' := fun x => dxy (k + 1) j ψ (x, y))
              (by simpa using dxy_perX_N (i := i - (k + 1)) (j := 0) hper (0, y))
              (by simpa using dxy_perX_N (i := k) (j := j) hψ_per (0, y))
              (fun x _ => by rw [← hle]; exact hasDerivAt_dxy_fst' (i := i - (k + 1)) (j := 0) (hcd_f x))
              (fun x _ => hasDerivAt_dxy_fst' (i := k) (j := j) (hcd_ψ x))
              hcont_f'.continuousOn hcont_ψ'.continuousOn
            rw [h1, ih (Nat.le_of_succ_le hk), pow_succ]; ring
        have h0 := hstep i le_rfl
        have hd00 : ∀ x, dxy 0 0 f (x, y) = f (x, y) := fun x => by simp [dxy]
        simpa only [Nat.sub_self, hd00] using h0
      have hibp_y_seg : ∀ (x a b : ℝ), a ≤ b → Icc a b ⊆ Ioo (-P.hi) (-P.lo) ∪ Ioo P.lo P.hi →
          (∀ l ≤ j, dxy 0 l ψ (x, a) = 0 ∧ dxy 0 l ψ (x, b) = 0) →
          ∫ y in a..b, dxy i 0 f (x, y) * dxy 0 j ψ (x, y) =
            (-1 : ℝ) ^ j * ∫ y in a..b, dxy' j i f (x, y) * ψ (x, y) := by
        intro x a b hab hsub hbdy
        have hstep : ∀ l ≤ j,
            ∫ y in a..b, dxy' (j - l) i f (x, y) * dxy 0 l ψ (x, y) =
              (-1 : ℝ) ^ l * ∫ y in a..b, dxy' j i f (x, y) * ψ (x, y) := by
          intro l
          induction l with
          | zero => intro _; simp [dxy]
          | succ l ih =>
            intro hl
            have hle : j - (l + 1) + 1 = j - l := by omega
            have hcd_f : ∀ y ∈ uIcc a b, ContDiffAt ℝ ((j - (l + 1) + i + 1 : ℕ) : WithTop ℕ∞) f (x, y) := fun y hy => by
              rw [uIcc_of_le hab] at hy
              exact (hf_at (x, y) ⟨mem_univ _, hsub hy⟩).of_le (by norm_cast; omega)
            have hcd_ψ : ∀ y : ℝ, ContDiffAt ℝ ((l + 1 : ℕ) : WithTop ℕ∞) ψ (x, y) := fun y =>
              (hψ_cd.contDiffAt).of_le (by simp)
            have hcont_f' : ContinuousOn (fun y => dxy' (j - l) i f (x, y)) (uIcc a b) := by
              rw [uIcc_of_le hab]
              intro y hy
              have hc : ContinuousAt (iteratedFDeriv ℝ (j - l + i) f) (x, y) :=
                (hf_at (x, y) ⟨mem_univ _, hsub hy⟩).continuousAt_iteratedFDeriv (by norm_cast; omega)
              have h2 : ContinuousAt (fun t : ℝ => (x, t)) y := (continuous_const.prodMk continuous_id).continuousAt
              exact ((ContinuousMultilinearMap.apply ℝ _ ℝ _).continuous.continuousAt.comp
                (hc.comp (g := iteratedFDeriv ℝ (j - l + i) f) (f := fun t => (x, t)) h2)).continuousWithinAt
            have hcont_ψ' : ContinuousOn (fun y => dxy 0 (l + 1) ψ (x, y)) (uIcc a b) := by
              have hc : Continuous (iteratedFDeriv ℝ (0 + (l + 1)) ψ) := hψ_cd.continuous_iteratedFDeriv (by simp)
              have hfn : (fun y => dxy 0 (l + 1) ψ (x, y)) =
                  fun y => iteratedFDeriv ℝ (0 + (l + 1)) ψ (x, y) (fun _ => (0, 1)) := by
                funext y; simp [dxy]
              rw [hfn]
              exact ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin (0 + (l + 1)) => ℝ × ℝ) ℝ (fun _ => (0, 1))).continuous.comp
                (hc.comp (continuous_const.prodMk continuous_id))).continuousOn
            have h1 := ibp_y_compact
              (g := fun y => dxy' (j - (l + 1)) i f (x, y)) (h := fun y => dxy 0 l ψ (x, y))
              (g' := fun y => dxy' (j - l) i f (x, y)) (h' := fun y => dxy 0 (l + 1) ψ (x, y))
              (hbdy l (Nat.le_of_succ_le hl)).1 (hbdy l (Nat.le_of_succ_le hl)).2
              (fun y hy => by rw [← hle]; exact hasDerivAt_dxy'_snd (l := j - (l + 1)) (i := i) (hcd_f y hy))
              (fun y _ => hasDerivAt_dxy_snd_zero (j := l) (hcd_ψ y))
              hcont_f' hcont_ψ'
            rw [h1, ih (Nat.le_of_succ_le hl), pow_succ]; ring
        have h0 := hstep j le_rfl
        have hd0 : ∀ y, dxy' 0 i f (x, y) = dxy i 0 f (x, y) := fun y => by
          unfold dxy' dxy
          rw [iteratedFDeriv_cast (show 0 + i = i + 0 by omega)]
          congr 1; funext r
          rcases r with ⟨rval, hrlt⟩
          have hr' : rval < i := by omega
          simp [hr']
        simpa only [Nat.sub_self, hd0] using h0
      have hK_sub : Icc (-b₁) (-a₁) ∪ Icc a₁ b₁ ⊆ Ioo (-P.hi) (-P.lo) ∪ Ioo P.lo P.hi :=
        union_subset_union (fun y hy => ⟨by linarith [hy.1], by linarith [hy.2]⟩)
          (fun y hy => ⟨by linarith [hy.1], by linarith [hy.2]⟩)
      have hK_sub_E : Icc (-b₁) (-a₁) ∪ Icc a₁ b₁ ⊆ P.E := by
        rw [hE_eq]; exact hK_sub.trans (union_subset_union Ioo_subset_Icc_self Ioo_subset_Icc_self)
      have hdisjK : Disjoint (Icc (-b₁) (-a₁)) (Icc a₁ b₁) :=
        Set.disjoint_left.mpr fun y h1 h2 => by linarith [h1.2, h2.1]
      have hK_meas : MeasurableSet (Icc (-b₁) (-a₁) ∪ Icc a₁ b₁) := measurableSet_Icc.union measurableSet_Icc
      have hdxy'_cont : ContinuousOn (dxy' j i f) U := fun q hq => by
        have hc : ContinuousAt (iteratedFDeriv ℝ (j + i) f) q :=
          (hf_at q hq).continuousAt_iteratedFDeriv (by norm_cast; omega)
        exact ((ContinuousMultilinearMap.apply ℝ _ ℝ _).continuous.continuousAt.comp hc).continuousWithinAt
      have hdxy'_le : ∀ q ∈ U, |dxy' j i f q| ≤ M := fun q hq => by
        have h1 := hcm.2 (j + i) (by omega) q (hU_sub hq)
        have heq := iteratedFDerivWithin_of_isOpen (𝕜 := ℝ) (f := f) (j + i) hU_open hq
        have heq2 : iteratedFDerivWithin ℝ (j + i) f (univ ×ˢ P.E) q = iteratedFDeriv ℝ (j + i) f q := by
          rw [← heq]
          exact iteratedFDerivWithin_congr_set (f := f) (s := univ ×ˢ P.E) (t := U)
            (Filter.eventuallyEqSet_iff.mpr
              (Filter.mem_of_superset (hU_open.mem_nhds hq) fun p hp => by simp [hp, (hU_sub hp).2])) (j + i)
        rw [heq2] at h1
        have h2 := (iteratedFDeriv ℝ (j + i) f q).le_opNorm
          (fun r : Fin (j + i) => if (r : ℕ) < j then ((0 : ℝ), (1 : ℝ)) else (1, 0))
        have hprod : ∏ r : Fin (j + i), ‖if (r : ℕ) < j then ((0 : ℝ), (1 : ℝ)) else (1, 0)‖ = 1 := by
          refine Finset.prod_eq_one fun r _ => ?_; split_ifs <;> simp [Prod.norm_def]
        rw [hprod, mul_one, Real.norm_eq_abs] at h2
        exact h2.trans h1
      obtain ⟨Mψ0, hMψ0⟩ := (isCompact_Icc.prod hE_comp).exists_bound_of_continuousOn
        (s := Icc (0 : ℝ) (2 * π * N) ×ˢ P.E) hψ_cd.continuous.continuousOn
      have hMψ0_bd : ∀ q ∈ Icc (0 : ℝ) (2 * π * N) ×ˢ P.E, |ψ q| ≤ max Mψ0 0 := fun q hq => by
        have h := hMψ0 q hq; rw [Real.norm_eq_abs] at h; exact h.trans (le_max_left _ _)
      have hψ_abs_int : Integrable (fun q => |ψ q|) (cylMeasure N P) := by
        refine (integrable_const (max Mψ0 0)).mono' hψ_cd.continuous.abs.aestronglyMeasurable ?_
        rw [cylMeasure, Measure.prod_restrict]
        filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod hE_meas)] with q hq
        rw [Real.norm_eq_abs, abs_abs]
        exact hMψ0_bd q ⟨⟨hq.1.1.le, hq.1.2⟩, hq.2⟩
      have hψ_sq_int : Integrable (fun q => ψ q ^ 2) (cylMeasure N P) := by
        refine (integrable_const ((max Mψ0 0) ^ 2)).mono' (hψ_cd.continuous.pow 2).aestronglyMeasurable ?_
        rw [cylMeasure, Measure.prod_restrict]
        filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod hE_meas)] with q hq
        rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hMψ0_bd q ⟨⟨hq.1.1.le, hq.1.2⟩, hq.2⟩) 2
      have hRHS_meas : AEStronglyMeasurable (fun q => dxy' j i f q * ψ q) (cylMeasure N P) := by
        have h1 : AEStronglyMeasurable (Set.indicator (univ ×ˢ (Icc (-b₁) (-a₁) ∪ Icc a₁ b₁))
            (fun q => dxy' j i f q * ψ q)) (cylMeasure N P) := by
          have hsub : univ ×ˢ (Icc (-b₁) (-a₁) ∪ Icc a₁ b₁) ⊆ U := prod_mono subset_rfl hK_sub
          rw [aestronglyMeasurable_indicator_iff (MeasurableSet.univ.prod hK_meas)]
          exact ((hdxy'_cont.mono hsub).mul hψ_cd.continuous.continuousOn).aestronglyMeasurable
            (MeasurableSet.univ.prod hK_meas)
        refine h1.congr (Eventually.of_forall fun q => ?_)
        by_cases hq : q ∈ univ ×ˢ (Icc (-b₁) (-a₁) ∪ Icc a₁ b₁)
        · simp only [Set.indicator_of_mem hq]
        · simp only [Set.indicator_of_notMem hq]
          have hnot : q.2 ∉ Icc (-b₁) (-a₁) ∪ Icc a₁ b₁ := fun h => hq ⟨mem_univ _, h⟩
          have hsupp : |q.2| ≤ P.lo + δ ∨ P.hi - δ ≤ |q.2| := by
            rcases le_or_gt 0 q.2 with h0 | h0
            · rw [abs_of_nonneg h0]; by_contra h; push Not at h; exact hnot (Or.inr ⟨by linarith, by linarith⟩)
            · rw [abs_of_neg h0]; by_contra h; push Not at h; exact hnot (Or.inl ⟨by linarith, by linarith⟩)
          rw [hψ_supp q hsupp, mul_zero]
      have hRHS_pw : ∀ q : ℝ × ℝ, |dxy' j i f q * ψ q| ≤ M * |ψ q| := fun q => by
        rw [abs_mul]
        by_cases hqU : q ∈ U
        · exact mul_le_mul_of_nonneg_right (hdxy'_le q hqU) (abs_nonneg _)
        · have hsupp : |q.2| ≤ P.lo + δ ∨ P.hi - δ ≤ |q.2| := by
            rcases le_or_gt 0 q.2 with h0 | h0
            · rw [abs_of_nonneg h0]; by_contra h; push Not at h; exact hqU ⟨mem_univ _, Or.inr ⟨by linarith, by linarith⟩⟩
            · rw [abs_of_neg h0]; by_contra h; push Not at h; exact hqU ⟨mem_univ _, Or.inl ⟨by linarith, by linarith⟩⟩
          rw [hψ_supp q hsupp, abs_zero, mul_zero, mul_zero]
      have hRHS_int : Integrable (fun q => dxy' j i f q * ψ q) (cylMeasure N P) :=
        (hψ_abs_int.const_mul M).mono' hRHS_meas (Eventually.of_forall fun q => by
          rw [Real.norm_eq_abs]; exact hRHS_pw q)
      have hcyl_eq : ∫ q, f q * dxy i j ψ q ∂(cylMeasure N P) =
          (-1 : ℝ) ^ (i + j) * ∫ q, dxy' j i f q * ψ q ∂(cylMeasure N P) := by
        have hψ_cont_dxy : Continuous (dxy i j ψ) := by
          have hc : Continuous (iteratedFDeriv ℝ (i + j) ψ) := hψ_cd.continuous_iteratedFDeriv (by simp)
          exact (ContinuousMultilinearMap.apply ℝ _ ℝ _).continuous.comp hc
        obtain ⟨Mψd, hMψd⟩ := (isCompact_Icc.prod hE_comp).exists_bound_of_continuousOn
          (s := Icc (0 : ℝ) (2 * π * N) ×ˢ P.E) hψ_cont_dxy.continuousOn
        have hLHS_int : Integrable (fun q => f q * dxy i j ψ q) (cylMeasure N P) := by
          refine (hf_int.norm.const_mul (max Mψd 0)).mono'
            (hf_int.aestronglyMeasurable.mul hψ_cont_dxy.aestronglyMeasurable) ?_
          rw [cylMeasure, Measure.prod_restrict]
          filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod hE_meas)] with q hq
          rw [norm_mul, mul_comm]
          exact mul_le_mul_of_nonneg_right
            ((hMψd q ⟨⟨hq.1.1.le, hq.1.2⟩, hq.2⟩).trans (le_max_left _ _)) (norm_nonneg _)
        have hLHS_fub : ∫ q, f q * dxy i j ψ q ∂(cylMeasure N P) =
            ∫ y in Icc (-b₁) (-a₁) ∪ Icc a₁ b₁, ∫ x in (0 : ℝ)..(2 * π * N), f (x, y) * dxy i j ψ (x, y) := by
          unfold cylMeasure
          rw [MeasureTheory.integral_prod_symm _ hLHS_int]
          have hzero : ∀ y ∈ P.E \ (Icc (-b₁) (-a₁) ∪ Icc a₁ b₁),
              (∫ x in Ioc (0 : ℝ) (2 * π * N), f (x, y) * dxy i j ψ (x, y)) = 0 := fun y hy => by
            refine setIntegral_eq_zero_of_forall_eq_zero fun x _ => ?_
            have hfar : |y| < P.lo + δ ∨ P.hi - δ < |y| := by
              rcases le_or_gt 0 y with h0 | h0
              · rw [abs_of_nonneg h0]; by_contra h; push Not at h; exact hy.2 (Or.inr ⟨by linarith, by linarith⟩)
              · rw [abs_of_neg h0]; by_contra h; push Not at h; exact hy.2 (Or.inl ⟨by linarith, by linarith⟩)
            rw [hψ_zero_near i j (x, y) hfar, mul_zero]
          rw [setIntegral_eq_of_subset_of_ae_sdiff_eq_zero hE_meas.nullMeasurableSet hK_sub_E (ae_of_all _ hzero)]
          refine setIntegral_congr_fun hK_meas fun y _ => ?_
          rw [← intervalIntegral.integral_of_le h2piN_pos.le]
        have hRHS_fub : ∫ q, dxy' j i f q * ψ q ∂(cylMeasure N P) =
            ∫ x in (0 : ℝ)..(2 * π * N), ∫ y in Icc (-b₁) (-a₁) ∪ Icc a₁ b₁, dxy' j i f (x, y) * ψ (x, y) := by
          unfold cylMeasure
          rw [MeasureTheory.integral_prod _ hRHS_int, ← intervalIntegral.integral_of_le h2piN_pos.le]
          refine intervalIntegral.integral_congr fun x _ => ?_
          refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero hE_meas.nullMeasurableSet hK_sub_E (ae_of_all _ fun y hy => ?_)
          have hfar : |y| ≤ P.lo + δ ∨ P.hi - δ ≤ |y| := by
            rcases le_or_gt 0 y with h0 | h0
            · rw [abs_of_nonneg h0]; by_contra h; push Not at h; exact hy.2 (Or.inr ⟨by linarith, by linarith⟩)
            · rw [abs_of_neg h0]; by_contra h; push Not at h; exact hy.2 (Or.inl ⟨by linarith, by linarith⟩)
          rw [hψ_supp (x, y) hfar, mul_zero]
        have hmid_cont_U : ContinuousOn (fun q => dxy i 0 f q * dxy 0 j ψ q) U := by
          have hc1 : ContinuousOn (dxy i 0 f) U := fun q hq => by
            have hc : ContinuousAt (iteratedFDeriv ℝ (i + 0) f) q :=
              (hf_at q hq).continuousAt_iteratedFDeriv (by norm_cast; omega)
            exact ((ContinuousMultilinearMap.apply ℝ _ ℝ _).continuous.continuousAt.comp hc).continuousWithinAt
          have hc2 : Continuous (dxy 0 j ψ) := by
            have hc : Continuous (iteratedFDeriv ℝ (0 + j) ψ) := hψ_cd.continuous_iteratedFDeriv (by simp)
            exact (ContinuousMultilinearMap.apply ℝ _ ℝ _).continuous.comp hc
          exact hc1.mul hc2.continuousOn
        have hmid_int : Integrable (fun q => dxy i 0 f q * dxy 0 j ψ q)
            ((volume.restrict (Ioc (0 : ℝ) (2 * π * N))).prod (volume.restrict (Icc (-b₁) (-a₁) ∪ Icc a₁ b₁))) := by
          rw [Measure.prod_restrict]
          exact ((hmid_cont_U.mono (prod_mono (subset_univ _) hK_sub)).integrableOn_compact
            (isCompact_Icc.prod (isCompact_Icc.union isCompact_Icc))).mono_set (prod_mono Ioc_subset_Icc_self subset_rfl)
        rw [hLHS_fub, hRHS_fub]
        have hstep1 : ∫ y in Icc (-b₁) (-a₁) ∪ Icc a₁ b₁, ∫ x in (0 : ℝ)..(2 * π * N), f (x, y) * dxy i j ψ (x, y) =
            (-1 : ℝ) ^ i * ∫ x in (0 : ℝ)..(2 * π * N),
              ∫ y in Icc (-b₁) (-a₁) ∪ Icc a₁ b₁, dxy i 0 f (x, y) * dxy 0 j ψ (x, y) := by
          rw [setIntegral_congr_fun hK_meas fun y hy => hibp_x y (hK_sub hy), integral_const_mul]
          congr 1
          have hswap := MeasureTheory.integral_prod_symm _ hmid_int
          have hprod := MeasureTheory.integral_prod _ hmid_int
          have h1 : (∫ y in Icc (-b₁) (-a₁) ∪ Icc a₁ b₁, ∫ x in (0 : ℝ)..(2 * π * N), dxy i 0 f (x, y) * dxy 0 j ψ (x, y)) =
              ∫ y in Icc (-b₁) (-a₁) ∪ Icc a₁ b₁, ∫ x in Ioc (0 : ℝ) (2 * π * N), dxy i 0 f (x, y) * dxy 0 j ψ (x, y) :=
            setIntegral_congr_fun hK_meas fun _ _ => intervalIntegral.integral_of_le h2piN_pos.le
          have h2 : (∫ x in (0 : ℝ)..(2 * π * N), ∫ y in Icc (-b₁) (-a₁) ∪ Icc a₁ b₁, dxy i 0 f (x, y) * dxy 0 j ψ (x, y)) =
              ∫ x in Ioc (0 : ℝ) (2 * π * N), ∫ y in Icc (-b₁) (-a₁) ∪ Icc a₁ b₁, dxy i 0 f (x, y) * dxy 0 j ψ (x, y) :=
            intervalIntegral.integral_of_le h2piN_pos.le
          rw [h1, h2, ← hswap, ← hprod]
        have hstep2 : ∀ x : ℝ,
            ∫ y in Icc (-b₁) (-a₁) ∪ Icc a₁ b₁, dxy i 0 f (x, y) * dxy 0 j ψ (x, y) =
              (-1 : ℝ) ^ j * ∫ y in Icc (-b₁) (-a₁) ∪ Icc a₁ b₁, dxy' j i f (x, y) * ψ (x, y) := by
          intro x
          have hcont_l : ∀ a b : ℝ, Icc a b ⊆ Ioo (-P.hi) (-P.lo) ∪ Ioo P.lo P.hi →
              IntegrableOn (fun y => dxy i 0 f (x, y) * dxy 0 j ψ (x, y)) (Icc a b) := fun a b hsub =>
            (hmid_cont_U.comp (continuous_const.prodMk continuous_id).continuousOn
              fun y hy => ⟨mem_univ _, hsub hy⟩).integrableOn_compact isCompact_Icc
          have hcont_r : ∀ a b : ℝ, Icc a b ⊆ Ioo (-P.hi) (-P.lo) ∪ Ioo P.lo P.hi →
              IntegrableOn (fun y => dxy' j i f (x, y) * ψ (x, y)) (Icc a b) := fun a b hsub =>
            ((hdxy'_cont.mul hψ_cd.continuous.continuousOn).comp (continuous_const.prodMk continuous_id).continuousOn
              fun y hy => ⟨mem_univ _, hsub hy⟩).integrableOn_compact isCompact_Icc
          have hsub_neg : Icc (-b₁) (-a₁) ⊆ Ioo (-P.hi) (-P.lo) ∪ Ioo P.lo P.hi :=
            subset_union_left.trans hK_sub
          have hsub_pos : Icc a₁ b₁ ⊆ Ioo (-P.hi) (-P.lo) ∪ Ioo P.lo P.hi :=
            subset_union_right.trans hK_sub
          rw [setIntegral_union hdisjK measurableSet_Icc (hcont_l _ _ hsub_neg) (hcont_l _ _ hsub_pos),
            setIntegral_union hdisjK measurableSet_Icc (hcont_r _ _ hsub_neg) (hcont_r _ _ hsub_pos),
            ← setIntegral_congr_set Ioc_ae_eq_Icc, ← setIntegral_congr_set Ioc_ae_eq_Icc,
            ← setIntegral_congr_set Ioc_ae_eq_Icc, ← setIntegral_congr_set Ioc_ae_eq_Icc,
            ← intervalIntegral.integral_of_le (show -b₁ ≤ -a₁ by linarith),
            ← intervalIntegral.integral_of_le hab₁,
            ← intervalIntegral.integral_of_le (show -b₁ ≤ -a₁ by linarith),
            ← intervalIntegral.integral_of_le hab₁]
          rw [hibp_y_seg x (-b₁) (-a₁) (by linarith) hsub_neg (fun l _ => ⟨
              hψ_zero_near 0 l (x, -b₁) (Or.inr (by rw [abs_neg, abs_of_pos (by linarith)]; linarith)),
              hψ_zero_near 0 l (x, -a₁) (Or.inl (by rw [abs_neg, abs_of_pos (by linarith)]; linarith))⟩),
            hibp_y_seg x a₁ b₁ hab₁ hsub_pos (fun l _ => ⟨
              hψ_zero_near 0 l (x, a₁) (Or.inl (by rw [abs_of_pos (by linarith)]; linarith)),
              hψ_zero_near 0 l (x, b₁) (Or.inr (by rw [abs_of_pos (by linarith)]; linarith))⟩)]
          ring
        rw [hstep1]
        simp_rw [hstep2]
        rw [intervalIntegral.integral_const_mul, ← mul_assoc, ← pow_add]
      -- Cauchy-Schwarz: `|∫ dxy' f * ψ| ≤ M * ∫ |ψ| ≤ M * √V * √(∫ ψ^2) ≤ √V * M`
      have habs_le : |∫ q, f q * dxy i j ψ q ∂(cylMeasure N P)| ≤ √V * M := by
        rw [hcyl_eq, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
        have h1 : |∫ q, dxy' j i f q * ψ q ∂(cylMeasure N P)| ≤ M * ∫ q, |ψ q| ∂(cylMeasure N P) := by
          calc |∫ q, dxy' j i f q * ψ q ∂(cylMeasure N P)|
              ≤ ∫ q, |dxy' j i f q * ψ q| ∂(cylMeasure N P) := abs_integral_le_integral_abs
            _ ≤ ∫ q, M * |ψ q| ∂(cylMeasure N P) :=
                integral_mono hRHS_int.abs (hψ_abs_int.const_mul M) hRHS_pw
            _ = M * ∫ q, |ψ q| ∂(cylMeasure N P) := integral_const_mul _ _
        have hcs : ∫ q, |ψ q| ∂(cylMeasure N P) ≤ √V := by
          have hsq : (∫ q, |ψ q| ∂(cylMeasure N P)) ^ 2 ≤ V := by
            have h1_nn : 0 ≤ ∫ q, |ψ q| ∂(cylMeasure N P) := integral_nonneg fun _ => abs_nonneg _
            have hcs_quad : ∀ t : ℝ, 0 ≤ t ^ 2 * V - 2 * t * (∫ q, |ψ q| ∂(cylMeasure N P)) + 1 := by
              intro t
              have hint : Integrable (fun q => (t - |ψ q|) ^ 2) (cylMeasure N P) := by
                have heq : (fun q => (t - |ψ q|) ^ 2) = fun q => t ^ 2 - 2 * t * |ψ q| + ψ q ^ 2 := by
                  ext q; rw [sub_sq, sq_abs]
                rw [heq]
                exact ((integrable_const (t ^ 2)).sub (hψ_abs_int.const_mul (2 * t))).add hψ_sq_int
              have hnn : 0 ≤ ∫ q, (t - |ψ q|) ^ 2 ∂(cylMeasure N P) := integral_nonneg fun _ => sq_nonneg _
              have hexp : ∫ q, (t - |ψ q|) ^ 2 ∂(cylMeasure N P) =
                  t ^ 2 * V - 2 * t * (∫ q, |ψ q| ∂(cylMeasure N P)) + ∫ q, ψ q ^ 2 ∂(cylMeasure N P) := by
                have heq : (fun q => (t - |ψ q|) ^ 2) = fun q => t ^ 2 - 2 * t * |ψ q| + ψ q ^ 2 := by
                  ext q; rw [sub_sq, sq_abs]
                rw [heq,
                  integral_add (f := fun q => t ^ 2 - 2 * t * |ψ q|) (g := fun q => ψ q ^ 2)
                    ((integrable_const (t ^ 2)).sub (hψ_abs_int.const_mul (2 * t))) hψ_sq_int,
                  integral_sub (f := fun _ => t ^ 2) (g := fun q => 2 * t * |ψ q|)
                    (integrable_const (t ^ 2)) (hψ_abs_int.const_mul (2 * t)),
                  integral_const_mul, integral_const, Measure.real_def, hVol,
                  ENNReal.toReal_ofReal hV_pos.le, smul_eq_mul, mul_comm V]
              linarith
            have hval := hcs_quad ((∫ q, |ψ q| ∂(cylMeasure N P)) / V)
            have hVne : V ≠ 0 := hV_pos.ne'
            have hsimp : ((∫ q, |ψ q| ∂(cylMeasure N P)) / V) ^ 2 * V -
                2 * ((∫ q, |ψ q| ∂(cylMeasure N P)) / V) * (∫ q, |ψ q| ∂(cylMeasure N P)) + 1 =
                1 - (∫ q, |ψ q| ∂(cylMeasure N P)) ^ 2 / V := by field_simp; ring
            rw [hsimp] at hval
            have : (∫ q, |ψ q| ∂(cylMeasure N P)) ^ 2 / V ≤ 1 := by linarith
            exact (div_le_one hV_pos).mp this
          rw [← Real.sqrt_sq (integral_nonneg fun _ => abs_nonneg _)]
          exact Real.sqrt_le_sqrt hsq
        calc |∫ q, dxy' j i f q * ψ q ∂(cylMeasure N P)|
            ≤ M * ∫ q, |ψ q| ∂(cylMeasure N P) := h1
          _ ≤ M * √V := mul_le_mul_of_nonneg_left hcs hM
          _ = √V * M := mul_comm _ _
      exact ENNReal.ofReal_le_ofReal habs_le
    · -- `P.hi - P.lo ≤ 2 * δ`: `ψ` vanishes identically on `ℝ × ℝ`!
      have hψ_zero : ∀ q : ℝ × ℝ, ψ q = 0 := fun q => hψ_supp q (by
        rcases le_or_gt |q.2| (P.lo + δ) with h | h
        · exact Or.inl h
        · exact Or.inr (by linarith))
      have hdxy_zero : ∀ q : ℝ × ℝ, dxy i j ψ q = 0 := fun q =>
        dxy_zero_of_eq_zero_nhds (Eventually.of_forall hψ_zero)
      simp_rw [hdxy_zero, mul_zero, integral_zero, abs_zero, ENNReal.ofReal_zero]
      exact zero_le
  -- Sum squares over `i ∈ range (m + 1)` and `j ∈ range (min m (m - i) + 1)`
  unfold hmSq
  have hterm_sq : ∀ i ∈ Finset.range (m + 1),
      ∑ j ∈ Finset.range (min m (m - i) + 1), weakL2 N P i j f ^ 2 ≤
        ((m + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal ((√V * M) ^ 2) := by
    intro i hi
    have hi_le : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hsub : Finset.range (min m (m - i) + 1) ⊆ Finset.range (m + 1) :=
      Finset.range_mono (Nat.succ_le_succ (min_le_left _ _))
    calc ∑ j ∈ Finset.range (min m (m - i) + 1), weakL2 N P i j f ^ 2
        ≤ ∑ _j ∈ Finset.range (min m (m - i) + 1), ENNReal.ofReal ((√V * M) ^ 2) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hj_le : j ≤ m - i := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)).trans (min_le_right _ _)
          have hw := hweak_le i j (by omega)
          rw [ENNReal.ofReal_pow (by positivity)]
          exact pow_le_pow_left hw 2
      _ ≤ ∑ _j ∈ Finset.range (m + 1), ENNReal.ofReal ((√V * M) ^ 2) := Finset.sum_le_sum_of_subset hsub
      _ = ((m + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal ((√V * M) ^ 2) := by simp
  calc ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (min m (m - i) + 1), weakL2 N P i j f ^ 2
      ≤ ∑ _i ∈ Finset.range (m + 1), (((m + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal ((√V * M) ^ 2)) :=
        Finset.sum_le_sum hterm_sq
    _ = ((m + 1 : ℕ) : ℝ≥0∞) * (((m + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal ((√V * M) ^ 2)) := by simp
    _ = ENNReal.ofReal (((m + 1 : ℝ) * √V * M) ^ 2) := by
        rw [← mul_assoc, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1; push_cast; ring

/-! ### 3. Period-uniform `H^{k+2} ↪ C^k` Sobolev embedding (`CmLe_of_HmLe`) -/

/-- Period-uniform 2D cylinder Sobolev embedding `H^{k+2} ↪ C^k` (`SQG.Cyl.cyl_sobolev_Ck_embedding`). -/
theorem CmLe_of_HmLe {P : Profile} (hP : P.IsStrip) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (f : ℝ × ℝ → ℝ) (A : ℝ),
      1 ≤ N → 0 ≤ A → PerX (N : ℝ) f → ContinuousOn f (univ ×ˢ P.E) →
      HmLe (N : ℝ) P (k + 2) f A → CmLe P k f (C * A) := by
  obtain ⟨C, hC_pos, hEmb⟩ := Cyl.cyl_sobolev_Ck_embedding hP.lo_pos hP.lo_lt_hi k
  exact ⟨C, hC_pos, fun N f A hN hA hper hcont hhm => hEmb N f A hN hA hper hcont hhm⟩

/-! ### 4. `CmLe`, `CmLe2`, and `FieldCmLe` algebra -/

lemma CmLe_nonneg {P : Profile} (hP : P.IsStrip) {m : ℕ} {f : ℝ × ℝ → ℝ} {B : ℝ}
    (hf : CmLe P m f B) : 0 ≤ B := by
  have hmem : ((0 : ℝ), P.lo) ∈ (univ : Set ℝ) ×ˢ P.E := by
    refine ⟨mem_univ _, ?_⟩
    simp [Profile.E, abs_of_pos hP.lo_pos, hP.lo_lt_hi.le]
  exact (norm_nonneg _).trans (hf.2 0 (Nat.zero_le m) _ hmem)

lemma CmLe_zero (P : Profile) (hP : P.IsStrip) (m : ℕ) {B : ℝ} (hB : 0 ≤ B) :
    CmLe P m (fun _ => (0 : ℝ)) B := by
  have hUD := uniqueDiffOn_univ_prod_E hP
  refine ⟨contDiffOn_const, fun i _ q hq => ?_⟩
  rcases Nat.eq_zero_or_pos i with rfl | hpos
  · simp [hB]
  · rw [iteratedFDerivWithin_eq_iteratedFDeriv hUD contDiffAt_const hq,
      congrFun (iteratedFDeriv_const_of_ne hpos.ne' (0 : ℝ)) q, Pi.zero_apply, norm_zero]
    exact hB

lemma CmLe_mono_C {P : Profile} {m : ℕ} {f : ℝ × ℝ → ℝ} {B₁ B₂ : ℝ}
    (hB : B₁ ≤ B₂) (hf : CmLe P m f B₁) : CmLe P m f B₂ :=
  ⟨hf.1, fun i hi q hq => (hf.2 i hi q hq).trans hB⟩

lemma CmLe_mono_m {P : Profile} {m₁ m₂ : ℕ} {f : ℝ × ℝ → ℝ} {B : ℝ}
    (hm : m₁ ≤ m₂) (hf : CmLe P m₂ f B) : CmLe P m₁ f B :=
  ⟨hf.1.of_le (by exact_mod_cast hm), fun i hi q hq => hf.2 i (hi.trans hm) q hq⟩

lemma CmLe_congr {P : Profile} {m : ℕ} {f g : ℝ × ℝ → ℝ} {B : ℝ}
    (heq : ∀ q ∈ (univ : Set ℝ) ×ˢ P.E, f q = g q) (hf : CmLe P m f B) :
    CmLe P m g B := by
  refine ⟨hf.1.congr (fun q hq => (heq q hq).symm), fun i hi q hq => ?_⟩
  have hiter : iteratedFDerivWithin ℝ i g (univ ×ˢ P.E) q =
      iteratedFDerivWithin ℝ i f (univ ×ˢ P.E) q :=
    iteratedFDerivWithin_congr (fun p hp => (heq p hp).symm) hq i
  rw [hiter]
  exact hf.2 i hi q hq

lemma CmLe_add {P : Profile} (hP : P.IsStrip) {m : ℕ} {f g : ℝ × ℝ → ℝ} {B₁ B₂ : ℝ}
    (hf : CmLe P m f B₁) (hg : CmLe P m g B₂) :
    CmLe P m (fun q => f q + g q) (B₁ + B₂) := by
  have hUD := uniqueDiffOn_univ_prod_E hP
  refine ⟨hf.1.add hg.1, fun i hi q hq => ?_⟩
  have hadd : iteratedFDerivWithin ℝ i (fun p => f p + g p) (univ ×ˢ P.E) q =
      iteratedFDerivWithin ℝ i f (univ ×ˢ P.E) q +
        iteratedFDerivWithin ℝ i g (univ ×ˢ P.E) q :=
    iteratedFDerivWithin_add_apply (hf.1 q hq |>.of_le (by exact_mod_cast hi))
      (hg.1 q hq |>.of_le (by exact_mod_cast hi)) hUD hq
  rw [hadd]
  exact (norm_add_le _ _).trans (add_le_add (hf.2 i hi q hq) (hg.2 i hi q hq))

lemma CmLe_neg {P : Profile} (hP : P.IsStrip) {m : ℕ} {f : ℝ × ℝ → ℝ} {B : ℝ}
    (hf : CmLe P m f B) : CmLe P m (fun q => -f q) B := by
  have hUD := uniqueDiffOn_univ_prod_E hP
  refine ⟨hf.1.neg, fun i hi q hq => ?_⟩
  have hneg : iteratedFDerivWithin ℝ i (fun p => -f p) (univ ×ˢ P.E) q =
      -(iteratedFDerivWithin ℝ i f (univ ×ˢ P.E) q) :=
    iteratedFDerivWithin_neg_apply hUD hq
  rw [hneg, norm_neg]
  exact hf.2 i hi q hq

lemma CmLe_sub {P : Profile} (hP : P.IsStrip) {m : ℕ} {f g : ℝ × ℝ → ℝ} {B₁ B₂ : ℝ}
    (hf : CmLe P m f B₁) (hg : CmLe P m g B₂) :
    CmLe P m (fun q => f q - g q) (B₁ + B₂) := by
  have h : (fun q => f q - g q) = fun q => f q + (-g q) := by ext q; ring
  rw [h]
  exact CmLe_add hP hf (CmLe_neg hP hg)

lemma CmLe_smul {P : Profile} (hP : P.IsStrip) {m : ℕ} {f : ℝ × ℝ → ℝ} {c B : ℝ}
    (hf : CmLe P m f B) : CmLe P m (fun q => c * f q) (|c| * B) := by
  have hUD := uniqueDiffOn_univ_prod_E hP
  refine ⟨contDiffOn_const.mul hf.1, fun i hi q hq => ?_⟩
  have hsm : iteratedFDerivWithin ℝ i (c • f) (univ ×ˢ P.E) q =
      c • iteratedFDerivWithin ℝ i f (univ ×ˢ P.E) q :=
    iteratedFDerivWithin_const_smul_apply (hf.1 q hq |>.of_le (by exact_mod_cast hi)) hUD hq
  change ‖iteratedFDerivWithin ℝ i (c • f) (univ ×ˢ P.E) q‖ ≤ |c| * B
  rw [hsm, norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hf.2 i hi q hq) (abs_nonneg c)

lemma CmLe_mul {P : Profile} (hP : P.IsStrip) {m : ℕ} {f g : ℝ × ℝ → ℝ} {B₁ B₂ : ℝ}
    (hf : CmLe P m f B₁) (hg : CmLe P m g B₂) :
    CmLe P m (fun q => f q * g q) ((2 : ℝ) ^ m * B₁ * B₂) := by
  have hUD := uniqueDiffOn_univ_prod_E hP
  have hB₁ : 0 ≤ B₁ := CmLe_nonneg hP hf
  have hB₂ : 0 ≤ B₂ := CmLe_nonneg hP hg
  refine ⟨hf.1.mul hg.1, fun i hi q hq => ?_⟩
  have hleib := norm_iteratedFDerivWithin_mul_le (𝕜 := ℝ) (n := i) (f := f) (g := g)
    (s := univ ×ˢ P.E) (x := q) (hf.1.of_le (by exact_mod_cast hi))
    (hg.1.of_le (by exact_mod_cast hi)) hUD hq le_rfl
  calc ‖iteratedFDerivWithin ℝ i (fun p => f p * g p) (univ ×ˢ P.E) q‖
      ≤ ∑ r ∈ Finset.range (i + 1), (i.choose r : ℝ) *
          ‖iteratedFDerivWithin ℝ r f (univ ×ˢ P.E) q‖ *
          ‖iteratedFDerivWithin ℝ (i - r) g (univ ×ˢ P.E) q‖ := hleib
    _ ≤ ∑ r ∈ Finset.range (i + 1), (i.choose r : ℝ) * B₁ * B₂ := by
        refine Finset.sum_le_sum fun r hr => ?_
        have hri : r ≤ i := Nat.le_of_lt_succ (Finset.mem_range.mp hr)
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hf.2 r (hri.trans hi) q hq) (Nat.cast_nonneg _))
          (hg.2 (i - r) ((Nat.sub_le i r).trans hi) q hq) (norm_nonneg _) (by positivity)
    _ = (∑ r ∈ Finset.range (i + 1), (i.choose r : ℝ)) * (B₁ * B₂) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => by ring
    _ = (2 : ℝ) ^ i * (B₁ * B₂) := by
        have hsum : (∑ r ∈ Finset.range (i + 1), (i.choose r : ℝ)) = (2 : ℝ) ^ i := by
          exact_mod_cast Nat.sum_range_choose i
        rw [hsum]
    _ ≤ (2 : ℝ) ^ m * (B₁ * B₂) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hi) (mul_nonneg hB₁ hB₂)
    _ = (2 : ℝ) ^ m * B₁ * B₂ := by ring

lemma CmLe_dx {P : Profile} (hP : P.IsStrip) {m : ℕ} {f : ℝ × ℝ → ℝ} {B : ℝ}
    (hf : CmLe P (m + 1) f B) : CmLe P m (dx f) B := by
  have hUD := uniqueDiffOn_univ_prod_E hP
  have hfd_cd : ContDiffOn ℝ m (fderivWithin ℝ f (univ ×ˢ P.E)) (univ ×ˢ P.E) :=
    hf.1.fderivWithin hUD (by norm_cast)
  let ev : ((ℝ × ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))
  have hev_norm : ‖ev‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun L => by
    calc ‖L ((1 : ℝ), (0 : ℝ))‖ ≤ ‖L‖ * ‖((1 : ℝ), (0 : ℝ))‖ := L.le_opNorm _
      _ = ‖L‖ := by simp [Prod.norm_def]
      _ = 1 * ‖L‖ := (one_mul _).symm
  have hdx_eq : ∀ q ∈ (univ : Set ℝ) ×ˢ P.E, dx f q = ev (fderivWithin ℝ f (univ ×ˢ P.E) q) := by
    intro q hq
    have hdiff : HasFDerivWithinAt f (fderivWithin ℝ f (univ ×ˢ P.E) q) (univ ×ˢ P.E) q :=
      (hf.1.differentiableOn (by simp) q hq).hasFDerivWithinAt
    have hline : HasDerivWithinAt (fun x : ℝ => (x, q.2)) ((1 : ℝ), (0 : ℝ)) univ q.1 :=
      (hasDerivWithinAt_id q.1 univ).prodMk (hasDerivWithinAt_const q.1 univ q.2)
    have hmaps : MapsTo (fun x : ℝ => (x, q.2)) univ ((univ : Set ℝ) ×ˢ P.E) :=
      fun _ _ => ⟨mem_univ _, hq.2⟩
    have hcomp := hdiff.comp_hasDerivWithinAt q.1 hline hmaps
    rw [hasDerivWithinAt_univ] at hcomp
    exact hcomp.deriv
  have hev_cm : CmLe P m (fun q => ev (fderivWithin ℝ f (univ ×ˢ P.E) q)) B := by
    refine ⟨ev.contDiff.comp_contDiffOn hfd_cd, fun i hi q hq => ?_⟩
    have hcomp := ev.iteratedFDerivWithin_comp_left (hfd_cd q hq) hUD hq (i := i) (by exact_mod_cast hi)
    change ‖iteratedFDerivWithin ℝ i (ev ∘ fderivWithin ℝ f (univ ×ˢ P.E)) (univ ×ˢ P.E) q‖ ≤ B
    rw [hcomp]
    have hnorm := ev.norm_compContinuousMultilinearMap_le
      (iteratedFDerivWithin ℝ i (fderivWithin ℝ f (univ ×ˢ P.E)) (univ ×ˢ P.E) q)
    have hfderiv_norm :
        ‖iteratedFDerivWithin ℝ i (fderivWithin ℝ f (univ ×ˢ P.E)) (univ ×ˢ P.E) q‖ =
        ‖iteratedFDerivWithin ℝ (i + 1) f (univ ×ˢ P.E) q‖ := by
      rw [iteratedFDerivWithin_succ_eq_comp_right hUD hq, Function.comp_apply,
        LinearIsometryEquiv.norm_map]
    calc _ ≤ ‖ev‖ * ‖iteratedFDerivWithin ℝ i (fderivWithin ℝ f (univ ×ˢ P.E)) (univ ×ˢ P.E) q‖ := hnorm
      _ ≤ 1 * ‖iteratedFDerivWithin ℝ (i + 1) f (univ ×ˢ P.E) q‖ := by
          rw [hfderiv_norm]
          exact mul_le_mul_of_nonneg_right hev_norm (norm_nonneg _)
      _ = ‖iteratedFDerivWithin ℝ (i + 1) f (univ ×ˢ P.E) q‖ := one_mul _
      _ ≤ B := hf.2 (i + 1) (Nat.succ_le_succ hi) q hq
  exact CmLe_congr (fun q hq => (hdx_eq q hq).symm) hev_cm

lemma CmLe_scaleX {P : Profile} (hP : P.IsStrip) {m : ℕ} {f : ℝ × ℝ → ℝ} {c B : ℝ}
    (_hc : c ≠ 0) (hf : CmLe P m f B) :
    CmLe P m (fun q => f (c * q.1, q.2)) ((max 1 |c|) ^ m * B) := by
  have hB : 0 ≤ B := CmLe_nonneg hP hf
  have hUD := uniqueDiffOn_univ_prod_E hP
  let S : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    (c • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hS_norm : ‖S‖ ≤ max 1 |c| :=
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => by
      change max |c * v.1| |v.2| ≤ max 1 |c| * max |v.1| |v.2|
      rw [abs_mul]
      exact max_le
        (mul_le_mul (le_max_right 1 |c|) (le_max_left _ _) (abs_nonneg _) (by positivity))
        (calc |v.2| = 1 * |v.2| := (one_mul _).symm
          _ ≤ max 1 |c| * max |v.1| |v.2| :=
              mul_le_mul (le_max_left 1 |c|) (le_max_right _ _) (abs_nonneg _) (by positivity))
  have hpre : S ⁻¹' (univ ×ˢ P.E) = univ ×ˢ P.E := by ext p; simp [S]
  have heq : (fun q : ℝ × ℝ => f (c * q.1, q.2)) = f ∘ S := rfl
  refine ⟨hf.1.comp S.contDiff.contDiffOn (fun p hp => ⟨mem_univ _, hp.2⟩), fun i hi q hq => ?_⟩
  have hcomp := S.iteratedFDerivWithin_comp_right hf.1 hUD (by rwa [hpre])
    (x := q) (show S q ∈ univ ×ˢ P.E from ⟨mem_univ _, hq.2⟩) (by exact_mod_cast hi)
  rw [hpre] at hcomp
  rw [heq, hcomp]
  have hle := (iteratedFDerivWithin ℝ i f (univ ×ˢ P.E) (S q)).norm_compContinuousLinearMap_le (fun _ => S)
  have hprod : ∏ _l : Fin i, ‖S‖ ≤ (max 1 |c|) ^ i := by
    calc ∏ _l : Fin i, ‖S‖ ≤ ∏ _l : Fin i, max 1 |c| := by
          have : ∀ s : Finset (Fin i), ∏ _l ∈ s, ‖S‖ ≤ ∏ _l ∈ s, max 1 |c| := fun s => by
            induction s using Finset.induction_on with
            | empty => simp
            | insert a s ha ih =>
              rw [Finset.prod_insert ha, Finset.prod_insert ha]
              exact mul_le_mul hS_norm ih (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by positivity)
          exact this Finset.univ
      _ = (max 1 |c|) ^ i := by simp
  calc _ ≤ ‖iteratedFDerivWithin ℝ i f (univ ×ˢ P.E) (S q)‖ * (max 1 |c|) ^ i :=
        hle.trans (mul_le_mul_of_nonneg_left hprod (norm_nonneg _))
    _ ≤ B * (max 1 |c|) ^ i := mul_le_mul_of_nonneg_right (hf.2 i hi (S q) ⟨mem_univ _, hq.2⟩) (by positivity)
    _ = (max 1 |c|) ^ i * B := mul_comm _ _
    _ ≤ (max 1 |c|) ^ m * B := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (le_max_left 1 |c|) hi) hB

lemma CmLe_of_contDiff {P : Profile} (hP : P.IsStrip) {m : ℕ} {f : ℝ × ℝ → ℝ} {B : ℝ}
    (hcd : ContDiff ℝ (m : ℕ) f)
    (hbd : ∀ i ≤ m, ∀ q ∈ (univ : Set ℝ) ×ˢ P.E, ‖iteratedFDeriv ℝ i f q‖ ≤ B) :
    CmLe P m f B := by
  have hUD := uniqueDiffOn_univ_prod_E hP
  refine ⟨hcd.contDiffOn, fun i hi q hq => ?_⟩
  rw [iteratedFDerivWithin_eq_iteratedFDeriv hUD ((hcd.of_le (by exact_mod_cast hi)).contDiffAt) hq]
  exact hbd i hi q hq

lemma FieldCmLe_mono_C {m : ℕ} {Φ : ℝ × ℝ → ℝ × ℝ} {B₁ B₂ : ℝ}
    (hB : B₁ ≤ B₂) (hΦ : FieldCmLe m Φ B₁) : FieldCmLe m Φ B₂ :=
  ⟨hΦ.1, fun i hi q => (hΦ.2 i hi q).trans hB⟩

lemma FieldCmLe_mono_m {m₁ m₂ : ℕ} {Φ : ℝ × ℝ → ℝ × ℝ} {B : ℝ}
    (hm : m₁ ≤ m₂) (hΦ : FieldCmLe m₂ Φ B) : FieldCmLe m₁ Φ B :=
  ⟨hΦ.1.of_le (by exact_mod_cast hm), fun i hi q => hΦ.2 i (hi.trans hm) q⟩

lemma FieldCmLe_add {m : ℕ} {Φ₁ Φ₂ : ℝ × ℝ → ℝ × ℝ} {B₁ B₂ : ℝ}
    (h1 : FieldCmLe m Φ₁ B₁) (h2 : FieldCmLe m Φ₂ B₂) :
    FieldCmLe m (fun q => Φ₁ q + Φ₂ q) (B₁ + B₂) := by
  refine ⟨h1.1.add h2.1, fun i hi q => ?_⟩
  have hadd : iteratedFDeriv ℝ i (fun p => Φ₁ p + Φ₂ p) q =
      iteratedFDeriv ℝ i Φ₁ q + iteratedFDeriv ℝ i Φ₂ q :=
    iteratedFDeriv_add_apply ((h1.1.of_le (by exact_mod_cast hi)).contDiffAt)
      ((h2.1.of_le (by exact_mod_cast hi)).contDiffAt)
  rw [hadd]
  exact (norm_add_le _ _).trans (add_le_add (h1.2 i hi q) (h2.2 i hi q))

lemma FieldCmLe_sub {m : ℕ} {Φ₁ Φ₂ : ℝ × ℝ → ℝ × ℝ} {B₁ B₂ : ℝ}
    (h1 : FieldCmLe m Φ₁ B₁) (h2 : FieldCmLe m Φ₂ B₂) :
    FieldCmLe m (fun q => Φ₁ q - Φ₂ q) (B₁ + B₂) := by
  refine ⟨h1.1.sub h2.1, fun i hi q => ?_⟩
  have hsub : iteratedFDeriv ℝ i (fun p => Φ₁ p - Φ₂ p) q =
      iteratedFDeriv ℝ i Φ₁ q - iteratedFDeriv ℝ i Φ₂ q :=
    iteratedFDeriv_sub_apply ((h1.1.of_le (by exact_mod_cast hi)).contDiffAt)
      ((h2.1.of_le (by exact_mod_cast hi)).contDiffAt)
  rw [hsub]
  exact (norm_sub_le _ _).trans (add_le_add (h1.2 i hi q) (h2.2 i hi q))

lemma graphOK_of_cmLe {P : Profile} (hP : P.IsStrip) {Z : ℝ × ℝ → ℝ} {B : ℝ}
    (hB_lo : B ≤ P.lo / 2) (hB_half : B ≤ 1 / 2) (hZ : CmLe P 1 Z B) :
    GraphOK P Z := by
  have hUD := uniqueDiffOn_univ_prod_E hP
  refine ⟨fun x y hy => ?_, fun x y₁ hy₁ y₂ hy₂ hsgn => ?_⟩
  · have h0 := hZ.2 0 (Nat.zero_le 1) (x, y) ⟨mem_univ _, hy⟩
    rw [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs] at h0
    exact h0.trans hB_lo
  · have hseg : segment ℝ (x, y₁) (x, y₂) ⊆ (univ : Set ℝ) ×ˢ P.E := by
      intro q hq
      rw [segment_eq_image] at hq
      obtain ⟨t, ht, rfl⟩ := hq
      refine ⟨mem_univ _, ?_⟩
      change P.lo ≤ |(1 - t) * y₁ + t * y₂| ∧ |(1 - t) * y₁ + t * y₂| ≤ P.hi
      have hy1_ne : y₁ ≠ 0 := fun h0 => by rw [h0, zero_mul] at hsgn; linarith
      rcases lt_or_gt_of_ne hy1_ne with h1n | h1p
      · have h2n : y₂ < 0 := by nlinarith
        have hneg : (1 - t) * y₁ + t * y₂ < 0 := by
          rcases eq_or_lt_of_le ht.1 with rfl | ht0
          · simpa using h1n
          · nlinarith [ht.2]
        rw [abs_of_neg hneg]
        have h1a := hy₁.1; have h1b := hy₁.2; have h2a := hy₂.1; have h2b := hy₂.2
        rw [abs_of_neg h1n] at h1a h1b; rw [abs_of_neg h2n] at h2a h2b
        exact ⟨by nlinarith [ht.1, ht.2], by nlinarith [ht.1, ht.2]⟩
      · have h2p : 0 < y₂ := by nlinarith
        have hpos : 0 < (1 - t) * y₁ + t * y₂ := by
          rcases eq_or_lt_of_le ht.1 with rfl | ht0
          · simpa using h1p
          · nlinarith [ht.2]
        rw [abs_of_pos hpos]
        have h1a := hy₁.1; have h1b := hy₁.2; have h2a := hy₂.1; have h2b := hy₂.2
        rw [abs_of_pos h1p] at h1a h1b; rw [abs_of_pos h2p] at h2a h2b
        exact ⟨by nlinarith [ht.1, ht.2], by nlinarith [ht.1, ht.2]⟩
    have hfd_bd : ∀ q ∈ segment ℝ (x, y₁) (x, y₂),
        ‖fderivWithin ℝ Z (univ ×ˢ P.E) q‖ ≤ 1 / 2 := fun q hq => by
      have h1 := hZ.2 1 le_rfl q (hseg hq)
      rw [← norm_iteratedFDerivWithin_one (𝕜 := ℝ) (f := Z) (s := univ ×ˢ P.E) (x := q) (hUD q (hseg hq))]
      exact h1.trans hB_half
    have hmvt := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := Z) (f' := fderivWithin ℝ Z (univ ×ˢ P.E)) (s := segment ℝ (x, y₁) (x, y₂))
      (fun q hq => ((hZ.1.differentiableOn (by simp) q (hseg hq)).hasFDerivWithinAt).mono hseg)
      hfd_bd (convex_segment _ _) (right_mem_segment ℝ _ _) (left_mem_segment ℝ _ _)
    rw [Real.norm_eq_abs] at hmvt
    have hdist : ‖(x, y₁) - (x, y₂)‖ = |y₁ - y₂| := by simp [Prod.norm_def, Real.norm_eq_abs]
    rw [hdist] at hmvt
    linarith

/-! ### 5. Smooth field composition `Φ(x, y + Z)` and FTC difference `Φ(x, y + Z₁ + Z₂) - Φ(x, y + Z₁)` -/

private lemma norm_iteratedFDeriv_graphLift_le {m : ℕ} {Ze : ℝ × ℝ → ℝ} {δ : ℝ} (_hδ : 0 ≤ δ)
    (hZe_cd : ContDiff ℝ (m : ℕ) Ze)
    (hZe_bd : ∀ i ≤ m, ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ i Ze q‖ ≤ δ)
    {l : ℕ} (hl1 : 1 ≤ l) (hlm : l ≤ m) (q : ℝ × ℝ) :
    ‖iteratedFDeriv ℝ l (fun p : ℝ × ℝ => (p.1, p.2 + Ze p)) q‖ ≤ 1 + δ := by
  let inrL : ℝ →L[ℝ] ℝ × ℝ := ContinuousLinearMap.inr ℝ ℝ ℝ
  have hinr_norm : ‖inrL‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun t => by
    simp [inrL, Prod.norm_def, Real.norm_eq_abs]
  have hsplit : (fun p : ℝ × ℝ => (p.1, p.2 + Ze p)) = (fun p : ℝ × ℝ => p) + (fun p => inrL (Ze p)) := by
    ext p <;> simp [inrL]
  rw [hsplit]
  have hadd := iteratedFDeriv_add_apply (f := fun p : ℝ × ℝ => p) (g := fun p => inrL (Ze p)) (x := q) (i := l)
    (contDiff_id (n := (l : ℕ))).contDiffAt
    ((inrL.contDiff.comp hZe_cd).of_le (by exact_mod_cast hlm) |>.contDiffAt)
  rw [hadd]
  have hinr_bd : ‖iteratedFDeriv ℝ l (fun p => inrL (Ze p)) q‖ ≤ δ := by
    have hcomp := inrL.iteratedFDeriv_comp_left ((hZe_cd.of_le (by exact_mod_cast hlm)).contDiffAt (x := q)) le_rfl
    change ‖iteratedFDeriv ℝ l (inrL ∘ Ze) q‖ ≤ δ
    rw [hcomp]
    calc _ ≤ ‖inrL‖ * ‖iteratedFDeriv ℝ l Ze q‖ := inrL.norm_compContinuousMultilinearMap_le _
      _ ≤ 1 * δ := mul_le_mul hinr_norm (hZe_bd l hlm q) (norm_nonneg _) zero_le_one
      _ = δ := one_mul _
  have hid_bd : ‖iteratedFDeriv ℝ l (fun p : ℝ × ℝ => p) q‖ ≤ 1 := by
    rcases eq_or_lt_of_le hl1 with rfl | hgt
    · rw [norm_iteratedFDeriv_one]
      change ‖fderiv ℝ id q‖ ≤ 1
      rw [fderiv_id]
      exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by simp
    · obtain ⟨k, rfl⟩ : ∃ k, l = k + 2 := ⟨l - 2, by omega⟩
      rw [← norm_iteratedFDeriv_fderiv]
      have hfd : fderiv ℝ (fun p : ℝ × ℝ => p) = fun _ => ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
        funext p; exact (hasFDerivAt_id p).fderiv
      rw [hfd, congrFun (iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k) _) q, Pi.zero_apply, norm_zero]
      exact zero_le_one
  exact (norm_add_le _ _).trans (add_le_add hid_bd hinr_bd)

/-- `C^m` bound on the composition `q ↦ Φ (q.1, q.2 + Z q)` for `FieldCmLe m Φ B_Φ` and `CmLe P m Z B_Z`. -/
theorem CmLe_comp_field {P : Profile} (hP : P.IsStrip) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Φ : ℝ × ℝ → ℝ × ℝ) (Z : ℝ × ℝ → ℝ) (BΦ BZ : ℝ),
      0 ≤ BΦ → 0 ≤ BZ → FieldCmLe m Φ BΦ → CmLe P m Z BZ →
      CmLe2 P m (fun q => Φ (q.1, q.2 + Z q)) (C * BΦ * (1 + BZ) ^ m) := by
  obtain ⟨C_ext, hC_ext_pos, hExt⟩ := StripExt.stripExtOp_contDiff_and_bound hP.lo_pos hP.lo_lt_hi m
  let C : ℝ := (m.factorial : ℝ) * (max 1 C_ext) ^ m
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun Φ Z BΦ BZ hBΦ hBZ hΦ hZ => ?_⟩
  have hE_eq := profile_E_eq_union hP.lo_pos
  have hZ_cd' : ContDiffOn ℝ (m : ℕ) Z ((univ : Set ℝ) ×ˢ (Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi)) := by
    rw [← hE_eq]; exact hZ.1
  have hZ_bd' : ∀ i ≤ m, ∀ q ∈ (univ : Set ℝ) ×ˢ (Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi),
      ‖iteratedFDerivWithin ℝ i Z ((univ : Set ℝ) ×ˢ (Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi)) q‖ ≤ BZ := by
    rw [← hE_eq]; exact hZ.2
  let Ze : ℝ × ℝ → ℝ := StripExt.stripExtOp P.lo P.hi hP.lo_pos hP.lo_lt_hi m Z
  obtain ⟨hZe_cd, hZe_bd⟩ := hExt Z BZ hBZ hZ_cd' hZ_bd'
  have hZe_eq : ∀ q ∈ (univ : Set ℝ) ×ˢ P.E, Ze q = Z q := fun q hq =>
    StripExt.stripExtOp_eq_of_mem hP.lo_pos hP.lo_lt_hi m Z (by rw [← hE_eq]; exact hq.2)
  let g : ℝ × ℝ → ℝ × ℝ := fun q => (q.1, q.2 + Ze q)
  have hg_cd : ContDiff ℝ (m : ℕ) g := contDiff_fst.prodMk (contDiff_snd.add hZe_cd)
  have h1C : 1 + C_ext * BZ ≤ max 1 C_ext * (1 + BZ) := by
    have h1 : 1 ≤ max 1 C_ext := le_max_left 1 C_ext
    have h2 : C_ext ≤ max 1 C_ext := le_max_right 1 C_ext
    nlinarith
  have hge1 : 1 ≤ max 1 C_ext * (1 + BZ) := by
    have h1 : 1 ≤ max 1 C_ext := le_max_left 1 C_ext
    nlinarith
  have hcomp_bd : ∀ i ≤ m, ∀ q : ℝ × ℝ,
      ‖iteratedFDeriv ℝ i (Φ ∘ g) q‖ ≤ C * BΦ * (1 + BZ) ^ m := by
    intro i hi q
    have hle := norm_iteratedFDeriv_comp_le (𝕜 := ℝ) (n := i) (N := (m : ℕ))
      hΦ.1 hg_cd (by exact_mod_cast hi) q
      (fun l hl => hΦ.2 l (hl.trans hi) (g q))
      (fun l hl1 hli => ((norm_iteratedFDeriv_graphLift_le (mul_nonneg hC_ext_pos.le hBZ)
        hZe_cd hZe_bd hl1 (hli.trans hi) q).trans h1C).trans (le_self_pow₀ hge1 (by omega)))
    have hfac : (i.factorial : ℝ) ≤ (m.factorial : ℝ) := Nat.cast_le.mpr (Nat.factorial_le hi)
    have hpow : (max 1 C_ext * (1 + BZ)) ^ i ≤ (max 1 C_ext * (1 + BZ)) ^ m :=
      pow_le_pow_right₀ hge1 hi
    calc ‖iteratedFDeriv ℝ i (Φ ∘ g) q‖
        ≤ (i.factorial : ℝ) * BΦ * (max 1 C_ext * (1 + BZ)) ^ i := hle
      _ ≤ (m.factorial : ℝ) * BΦ * (max 1 C_ext * (1 + BZ)) ^ m :=
          mul_le_mul (mul_le_mul_of_nonneg_right hfac hBΦ) hpow (by positivity) (by positivity)
      _ = C * BΦ * (1 + BZ) ^ m := by dsimp only [C]; rw [mul_pow]; ring
  let fstL : ℝ × ℝ →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ
  let sndL : ℝ × ℝ →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ ℝ ℝ
  have hfst_n : ‖fstL‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p => by
    rw [one_mul]; exact norm_fst_le p
  have hsnd_n : ‖sndL‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p => by
    rw [one_mul]; exact norm_snd_le p
  constructor
  · refine CmLe_congr (fun q hq => by simp [g, fstL, hZe_eq q hq])
      (CmLe_of_contDiff hP (fstL.contDiff.comp (hΦ.1.comp hg_cd)) fun i hi q _ => ?_)
    have h1 := fstL.iteratedFDeriv_comp_left (f := Φ ∘ g)
      (((hΦ.1.comp hg_cd).of_le (by exact_mod_cast hi)).contDiffAt (x := q)) le_rfl
    change ‖iteratedFDeriv ℝ i (fstL ∘ (Φ ∘ g)) q‖ ≤ _
    rw [h1]
    calc _ ≤ ‖fstL‖ * ‖iteratedFDeriv ℝ i (Φ ∘ g) q‖ := fstL.norm_compContinuousMultilinearMap_le _
      _ ≤ 1 * (C * BΦ * (1 + BZ) ^ m) := mul_le_mul hfst_n (hcomp_bd i hi q) (norm_nonneg _) zero_le_one
      _ = C * BΦ * (1 + BZ) ^ m := one_mul _
  · refine CmLe_congr (fun q hq => by simp [g, sndL, hZe_eq q hq])
      (CmLe_of_contDiff hP (sndL.contDiff.comp (hΦ.1.comp hg_cd)) fun i hi q _ => ?_)
    have h1 := sndL.iteratedFDeriv_comp_left (f := Φ ∘ g)
      (((hΦ.1.comp hg_cd).of_le (by exact_mod_cast hi)).contDiffAt (x := q)) le_rfl
    change ‖iteratedFDeriv ℝ i (sndL ∘ (Φ ∘ g)) q‖ ≤ _
    rw [h1]
    calc _ ≤ ‖sndL‖ * ‖iteratedFDeriv ℝ i (Φ ∘ g) q‖ := sndL.norm_compContinuousMultilinearMap_le _
      _ ≤ 1 * (C * BΦ * (1 + BZ) ^ m) := mul_le_mul hsnd_n (hcomp_bd i hi q) (norm_nonneg _) zero_le_one
      _ = C * BΦ * (1 + BZ) ^ m := one_mul _

/-- 1D parameter dominated differentiation on `Icc 0 1` for `ℝ × ℝ → ℝ × ℝ`. -/
private lemma contDiff_integral_Icc01_of_dominated {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {M : ℝ} (_hM : 0 ≤ M) :
    ∀ (k : ℕ) (F : (ℝ × ℝ) → ℝ → E),
      (∀ t ∈ Icc (0 : ℝ) 1, ContDiff ℝ (k : ℕ) (fun a => F a t)) →
      (∀ i ≤ k, ContinuousOn (fun p : (ℝ × ℝ) × ℝ => iteratedFDeriv ℝ i (fun x => F x p.2) p.1)
        (univ ×ˢ Icc (0 : ℝ) 1)) →
      (∀ i ≤ k, ∀ t ∈ Icc (0 : ℝ) 1, ∀ a : ℝ × ℝ, ‖iteratedFDeriv ℝ i (fun x => F x t) a‖ ≤ M) →
      ContDiff ℝ (k : ℕ) (fun a => ∫ t in Icc (0 : ℝ) 1, F a t) ∧
      ∀ i ≤ k, ∀ a : ℝ × ℝ, ‖iteratedFDeriv ℝ i (fun x => ∫ t in Icc (0 : ℝ) 1, F x t) a‖ ≤ M := by
  let μ : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
  have hμ_fin : IsFiniteMeasure μ := ⟨by rw [Measure.restrict_apply_univ]; exact measure_Icc_lt_top⟩
  have hμ_univ : μ.real univ = 1 := by
    rw [Measure.real_def, Measure.restrict_apply_univ, Real.volume_Icc, sub_zero,
      ENNReal.toReal_ofReal zero_le_one]
  intro k
  induction k generalizing E with
  | zero =>
    intro F hF_cd hF_cont hF_bd
    have hcont0 : ContinuousOn (fun p : (ℝ × ℝ) × ℝ => F p.1 p.2) (univ ×ˢ Icc (0 : ℝ) 1) := by
      have heq : (fun p : (ℝ × ℝ) × ℝ => F p.1 p.2) =
          fun p => iteratedFDeriv ℝ 0 (fun x => F x p.2) p.1 Fin.elim0 := by
        ext p; simp [iteratedFDeriv_zero_apply]
      rw [heq]
      exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => ℝ × ℝ) E Fin.elim0).continuous.comp_continuousOn
        (hF_cont 0 le_rfl)
    have hmeas0 : ∀ a, AEStronglyMeasurable (fun t => F a t) μ := fun a =>
      (hcont0.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun t ht => ⟨mem_univ _, ht⟩)).aestronglyMeasurable measurableSet_Icc
    have hbd0 : ∀ a, ∀ᵐ t ∂μ, ‖F a t‖ ≤ M := fun a => by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      simpa [norm_iteratedFDeriv_zero] using hF_bd 0 le_rfl t ht a
    have hcont : Continuous (fun a => ∫ t, F a t ∂μ) :=
      continuous_of_dominated hmeas0 hbd0 (integrable_const M)
        (by filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
            exact contDiff_zero.mp (hF_cd t ht))
    refine ⟨contDiff_zero.mpr hcont, fun i hi a => ?_⟩
    have hi0 : i = 0 := Nat.eq_zero_of_le_zero hi
    subst hi0
    rw [norm_iteratedFDeriv_zero]
    calc ‖∫ t, F a t ∂μ‖ ≤ ∫ t, ‖F a t‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ _t, M ∂μ := integral_mono_ae ((integrable_const M).mono' (hmeas0 a) (hbd0 a)).norm
          (integrable_const M) (hbd0 a)
      _ = M := by rw [integral_const, hμ_univ, one_smul]
  | succ k ih =>
    intro F hF_cd hF_cont hF_bd
    let G : (ℝ × ℝ) → ℝ → ((ℝ × ℝ) →L[ℝ] E) := fun a t => fderiv ℝ (fun x => F x t) a
    have hG_cd : ∀ t ∈ Icc (0 : ℝ) 1, ContDiff ℝ (k : ℕ) (fun a => G a t) := fun t ht =>
      (contDiff_succ_iff_fderiv.mp (by simpa [Nat.cast_succ] using hF_cd t ht)).2.2
    have hG_eq : ∀ j (p : (ℝ × ℝ) × ℝ),
        iteratedFDeriv ℝ j (fun x => G x p.2) p.1 =
          (continuousMultilinearCurryRightEquiv' ℝ j (ℝ × ℝ) E)
            (iteratedFDeriv ℝ (j + 1) (fun x => F x p.2) p.1) := fun j p => by
      change iteratedFDeriv ℝ j (fderiv ℝ (fun x => F x p.2)) p.1 = _
      rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply, LinearIsometryEquiv.apply_symm_apply]
    have hG_cont : ∀ j ≤ k, ContinuousOn (fun p : (ℝ × ℝ) × ℝ => iteratedFDeriv ℝ j (fun x => G x p.2) p.1)
        (univ ×ˢ Icc (0 : ℝ) 1) := fun j hj => by
      have heq : (fun p : (ℝ × ℝ) × ℝ => iteratedFDeriv ℝ j (fun x => G x p.2) p.1) =
          fun p => (continuousMultilinearCurryRightEquiv' ℝ j (ℝ × ℝ) E)
            (iteratedFDeriv ℝ (j + 1) (fun x => F x p.2) p.1) := funext (hG_eq j)
      rw [heq]
      exact (continuousMultilinearCurryRightEquiv' ℝ j (ℝ × ℝ) E).continuous.comp_continuousOn
        (hF_cont (j + 1) (Nat.succ_le_succ hj))
    have hG_bd : ∀ j ≤ k, ∀ t ∈ Icc (0 : ℝ) 1, ∀ a : ℝ × ℝ,
        ‖iteratedFDeriv ℝ j (fun x => G x t) a‖ ≤ M := fun j hj t ht a => by
      dsimp only [G]; rw [norm_iteratedFDeriv_fderiv]
      exact hF_bd (j + 1) (Nat.succ_le_succ hj) t ht a
    obtain ⟨hG_int_cd, hG_int_bd⟩ := ih G hG_cd hG_cont hG_bd
    -- Differentiate under the integral at every `a : ℝ × ℝ`
    have hhas : ∀ a : ℝ × ℝ, HasFDerivAt (fun x => ∫ t, F x t ∂μ) (∫ t, G a t ∂μ) a := by
      intro a
      have hmeasF : ∀ᶠ x in 𝓝 a, AEStronglyMeasurable (fun t => F x t) μ :=
        Eventually.of_forall fun x => by
          have heq : (fun p : (ℝ × ℝ) × ℝ => F p.1 p.2) =
              fun p => iteratedFDeriv ℝ 0 (fun y => F y p.2) p.1 Fin.elim0 := by
            ext p; simp [iteratedFDeriv_zero_apply]
          have hcont0 : ContinuousOn (fun p : (ℝ × ℝ) × ℝ => F p.1 p.2) (univ ×ˢ Icc (0 : ℝ) 1) := by
            rw [heq]
            exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => ℝ × ℝ) E Fin.elim0).continuous.comp_continuousOn
              (hF_cont 0 (Nat.zero_le _))
          exact (hcont0.comp (continuous_const.prodMk continuous_id).continuousOn
            (fun t ht => ⟨mem_univ _, ht⟩)).aestronglyMeasurable measurableSet_Icc
      have hintF : Integrable (fun t => F a t) μ :=
        (integrable_const M).mono' hmeasF.self_of_nhds
          (by filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
              simpa [norm_iteratedFDeriv_zero] using hF_bd 0 (Nat.zero_le _) t ht a)
      have hmeasG : AEStronglyMeasurable (fun t => G a t) μ := by
        have heq : (fun p : (ℝ × ℝ) × ℝ => G p.1 p.2) =
            fun p => iteratedFDeriv ℝ 0 (fun y => G y p.2) p.1 Fin.elim0 := by
          funext p; simp [iteratedFDeriv_zero_apply]
        have hcont0 : ContinuousOn (fun p : (ℝ × ℝ) × ℝ => G p.1 p.2) (univ ×ˢ Icc (0 : ℝ) 1) := by
          rw [heq]
          exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => ℝ × ℝ) _ Fin.elim0).continuous.comp_continuousOn
            (hG_cont 0 (Nat.zero_le _))
        exact (hcont0.comp (continuous_const.prodMk continuous_id).continuousOn
          (fun t ht => ⟨mem_univ _, ht⟩)).aestronglyMeasurable measurableSet_Icc
      have hdiff : ∀ᵐ t ∂μ, ∀ x ∈ Metric.ball a 1, HasFDerivAt (fun y => F y t) (G x t) x := by
        filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht x _
        exact ((hF_cd t ht).differentiable (by norm_cast) x).hasFDerivAt
      have hbdG : ∀ᵐ t ∂μ, ∀ x ∈ Metric.ball a 1, ‖G x t‖ ≤ M := by
        filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht x _
        simpa [norm_iteratedFDeriv_zero] using hG_bd 0 (Nat.zero_le _) t ht x
      exact hasFDerivAt_integral_of_dominated_of_fderiv_le (Metric.ball_mem_nhds a zero_lt_one)
        hmeasF hintF hmeasG hbdG (integrable_const M) hdiff
    have hfd_eq : fderiv ℝ (fun x => ∫ t, F x t ∂μ) = fun a => ∫ t, G a t ∂μ := by
      funext a; exact (hhas a).fderiv
    have hcd_succ : ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) (fun x => ∫ t, F x t ∂μ) := by
      rw [show ((k + 1 : ℕ) : WithTop ℕ∞) = (k : WithTop ℕ∞) + 1 by norm_cast, contDiff_succ_iff_fderiv]
      exact ⟨fun a => (hhas a).differentiableAt, by simp, by rwa [hfd_eq]⟩
    refine ⟨hcd_succ, fun i hi a => ?_⟩
    cases i with
    | zero =>
      rw [norm_iteratedFDeriv_zero]
      have hmeas0 : AEStronglyMeasurable (fun t => F a t) μ := by
        have heq : (fun p : (ℝ × ℝ) × ℝ => F p.1 p.2) =
            fun p => iteratedFDeriv ℝ 0 (fun y => F y p.2) p.1 Fin.elim0 := by
          ext p; simp [iteratedFDeriv_zero_apply]
        have hcont0 : ContinuousOn (fun p : (ℝ × ℝ) × ℝ => F p.1 p.2) (univ ×ˢ Icc (0 : ℝ) 1) := by
          rw [heq]
          exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => ℝ × ℝ) E Fin.elim0).continuous.comp_continuousOn
            (hF_cont 0 (Nat.zero_le _))
        exact (hcont0.comp (continuous_const.prodMk continuous_id).continuousOn
          (fun t ht => ⟨mem_univ _, ht⟩)).aestronglyMeasurable measurableSet_Icc
      have hbd0 : ∀ᵐ t ∂μ, ‖F a t‖ ≤ M := by
        filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
        simpa [norm_iteratedFDeriv_zero] using hF_bd 0 (Nat.zero_le _) t ht a
      calc ‖∫ t, F a t ∂μ‖ ≤ ∫ t, ‖F a t‖ ∂μ := norm_integral_le_integral_norm _
        _ ≤ ∫ _t, M ∂μ := integral_mono_ae ((integrable_const M).mono' hmeas0 hbd0).norm
            (integrable_const M) hbd0
        _ = M := by rw [integral_const, hμ_univ, one_smul]
    | succ j =>
      rw [← norm_iteratedFDeriv_fderiv, hfd_eq]
      exact hG_int_bd j (Nat.le_of_succ_le_succ hi) a

/-- FTC `C^m` difference bound on `q ↦ Φ (q.1, q.2 + Z₁ q + Z₂ q) - Φ (q.1, q.2 + Z₁ q)`:
for `FieldCmLe (m + 1) Φ BΦ`, `CmLe P m Z₁ B₁`, `CmLe P m Z₂ B₂`, bounded by
`C * BΦ * (1 + B₁ + B₂) ^ m * B₂`. -/
theorem CmLe_comp_field_sub {P : Profile} (hP : P.IsStrip) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Φ : ℝ × ℝ → ℝ × ℝ) (Z₁ Z₂ : ℝ × ℝ → ℝ) (BΦ B₁ B₂ : ℝ),
      0 ≤ BΦ → 0 ≤ B₁ → 0 ≤ B₂ → FieldCmLe (m + 1) Φ BΦ → CmLe P m Z₁ B₁ → CmLe P m Z₂ B₂ →
      CmLe2 P m (fun q => Φ (q.1, q.2 + Z₁ q + Z₂ q) - Φ (q.1, q.2 + Z₁ q))
        (C * BΦ * (1 + B₁ + B₂) ^ m * B₂) := by
  obtain ⟨C_ext, hC_ext_pos, hExt⟩ := StripExt.stripExtOp_contDiff_and_bound hP.lo_pos hP.lo_lt_hi m
  let C : ℝ := (2 : ℝ) ^ m * (m.factorial : ℝ) * (max 1 C_ext) ^ m
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun Φ Z₁ Z₂ BΦ B₁ B₂ hBΦ hB₁ hB₂ hΦ hZ₁ hZ₂ => ?_⟩
  have hE_eq := profile_E_eq_union hP.lo_pos
  have hZ₁_cd' : ContDiffOn ℝ (m : ℕ) Z₁ ((univ : Set ℝ) ×ˢ (Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi)) := by
    rw [← hE_eq]; exact hZ₁.1
  have hZ₁_bd' : ∀ i ≤ m, ∀ q ∈ (univ : Set ℝ) ×ˢ (Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi),
      ‖iteratedFDerivWithin ℝ i Z₁ ((univ : Set ℝ) ×ˢ (Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi)) q‖ ≤ B₁ := by
    rw [← hE_eq]; exact hZ₁.2
  have hZ₂_cd' : ContDiffOn ℝ (m : ℕ) Z₂ ((univ : Set ℝ) ×ˢ (Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi)) := by
    rw [← hE_eq]; exact hZ₂.1
  have hZ₂_bd' : ∀ i ≤ m, ∀ q ∈ (univ : Set ℝ) ×ˢ (Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi),
      ‖iteratedFDerivWithin ℝ i Z₂ ((univ : Set ℝ) ×ˢ (Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi)) q‖ ≤ B₂ := by
    rw [← hE_eq]; exact hZ₂.2
  let Ze₁ : ℝ × ℝ → ℝ := StripExt.stripExtOp P.lo P.hi hP.lo_pos hP.lo_lt_hi m Z₁
  let Ze₂ : ℝ × ℝ → ℝ := StripExt.stripExtOp P.lo P.hi hP.lo_pos hP.lo_lt_hi m Z₂
  obtain ⟨hZe₁_cd, hZe₁_bd⟩ := hExt Z₁ B₁ hB₁ hZ₁_cd' hZ₁_bd'
  obtain ⟨hZe₂_cd, hZe₂_bd⟩ := hExt Z₂ B₂ hB₂ hZ₂_cd' hZ₂_bd'
  have hZe₁_eq : ∀ q ∈ (univ : Set ℝ) ×ˢ P.E, Ze₁ q = Z₁ q := fun q hq =>
    StripExt.stripExtOp_eq_of_mem hP.lo_pos hP.lo_lt_hi m Z₁ (by rw [← hE_eq]; exact hq.2)
  have hZe₂_eq : ∀ q ∈ (univ : Set ℝ) ×ˢ P.E, Ze₂ q = Z₂ q := fun q hq =>
    StripExt.stripExtOp_eq_of_mem hP.lo_pos hP.lo_lt_hi m Z₂ (by rw [← hE_eq]; exact hq.2)
  -- Vertical partial derivative `Φ_Y(p) := fderiv ℝ Φ p (0, 1)` is `FieldCmLe m Φ_Y BΦ`
  let evY : ((ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) →L[ℝ] (ℝ × ℝ) :=
    ContinuousLinearMap.apply ℝ (ℝ × ℝ) ((0 : ℝ), (1 : ℝ))
  have hevY_n : ‖evY‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun L => by
    calc ‖L ((0 : ℝ), (1 : ℝ))‖ ≤ ‖L‖ * ‖((0 : ℝ), (1 : ℝ))‖ := L.le_opNorm _
      _ = ‖L‖ := by simp [Prod.norm_def]
      _ = 1 * ‖L‖ := (one_mul _).symm
  let ΦY : ℝ × ℝ → ℝ × ℝ := fun p => evY (fderiv ℝ Φ p)
  have hΦfd_cd : ContDiff ℝ (m : ℕ) (fderiv ℝ Φ) :=
    (contDiff_succ_iff_fderiv.mp (by simpa [Nat.cast_succ] using hΦ.1)).2.2
  have hΦY_cd : ContDiff ℝ (m : ℕ) ΦY := evY.contDiff.comp hΦfd_cd
  have hΦY_bd : ∀ i ≤ m, ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ i ΦY p‖ ≤ BΦ := fun i hi p => by
    have h1 := evY.iteratedFDeriv_comp_left ((hΦfd_cd.of_le (by exact_mod_cast hi)).contDiffAt (x := p)) le_rfl
    change ‖iteratedFDeriv ℝ i (evY ∘ fderiv ℝ Φ) p‖ ≤ BΦ
    rw [h1]
    calc _ ≤ ‖evY‖ * ‖iteratedFDeriv ℝ i (fderiv ℝ Φ) p‖ := evY.norm_compContinuousMultilinearMap_le _
      _ ≤ 1 * ‖iteratedFDeriv ℝ (i + 1) Φ p‖ := by
          rw [norm_iteratedFDeriv_fderiv]
          exact mul_le_mul_of_nonneg_right hevY_n (norm_nonneg _)
      _ = ‖iteratedFDeriv ℝ (i + 1) Φ p‖ := one_mul _
      _ ≤ BΦ := hΦ.2 (i + 1) (Nat.succ_le_succ hi) p
  -- Family `F(a, t) := ΦY (a.1, a.2 + Ze₁ a + t * Ze₂ a)` for `t ∈ [0, 1]`
  let F : (ℝ × ℝ) → ℝ → ℝ × ℝ := fun a t => ΦY (a.1, a.2 + (Ze₁ a + t * Ze₂ a))
  let M : ℝ := (m.factorial : ℝ) * (max 1 C_ext) ^ m * BΦ * (1 + B₁ + B₂) ^ m
  have hM_nn : 0 ≤ M := by positivity
  have hF_cd : ∀ t ∈ Icc (0 : ℝ) 1, ContDiff ℝ (m : ℕ) (fun a => F a t) := fun t _ =>
    hΦY_cd.comp (contDiff_fst.prodMk (contDiff_snd.add (hZe₁_cd.add (contDiff_const.mul hZe₂_cd))))
  have hF_cont : ∀ i ≤ m, ContinuousOn (fun p : (ℝ × ℝ) × ℝ => iteratedFDeriv ℝ i (fun x => F x p.2) p.1)
      (univ ×ˢ Icc (0 : ℝ) 1) := by
    intro i hi
    let H : (ℝ × ℝ) × ℝ → ℝ × ℝ := fun p => ΦY (p.1.1, p.1.2 + (Ze₁ p.1 + p.2 * Ze₂ p.1))
    have hH_cd : ContDiff ℝ (m : ℕ) H :=
      hΦY_cd.comp ((contDiff_fst.comp contDiff_fst).prodMk
        ((contDiff_snd.comp contDiff_fst).add
          ((hZe₁_cd.comp contDiff_fst).add (contDiff_snd.mul (hZe₂_cd.comp contDiff_fst)))))
    let inlL : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) × ℝ := ContinuousLinearMap.inl ℝ (ℝ × ℝ) ℝ
    have hslice : ∀ p : (ℝ × ℝ) × ℝ,
        iteratedFDeriv ℝ i (fun x => F x p.2) p.1 =
          (iteratedFDeriv ℝ i H p).compContinuousLinearMap (fun _ => inlL) := fun p => by
      have heq : (fun x : ℝ × ℝ => F x p.2) = (fun q => H (q + ((0 : ℝ × ℝ), p.2))) ∘ ⇑inlL := by
        funext x; simp [F, H, inlL]
      rw [heq]
      have h1 := inlL.iteratedFDeriv_comp_right (f := fun q => H (q + ((0 : ℝ × ℝ), p.2)))
        ((hH_cd.comp (contDiff_id.add contDiff_const)).of_le (by exact_mod_cast hi)) p.1 (i := i) le_rfl
      rw [h1, iteratedFDeriv_comp_add_right (𝕜 := ℝ) i (f := H) ((0 : ℝ × ℝ), p.2) (inlL p.1)]
      have hpair : inlL p.1 + ((0 : ℝ × ℝ), p.2) = p := by ext <;> simp [inlL]
      rw [hpair]
    have hcont : Continuous (fun p : (ℝ × ℝ) × ℝ => iteratedFDeriv ℝ i (fun x => F x p.2) p.1) := by
      simp_rw [hslice]
      exact (ContinuousMultilinearMap.compContinuousLinearMapL (fun _ : Fin i => inlL)).continuous.comp
        (hH_cd.continuous_iteratedFDeriv (by exact_mod_cast hi))
    exact hcont.continuousOn
  have hF_bd : ∀ i ≤ m, ∀ t ∈ Icc (0 : ℝ) 1, ∀ a : ℝ × ℝ,
      ‖iteratedFDeriv ℝ i (fun x => F x t) a‖ ≤ M := by
    intro i hi t ht a
    let Zt : ℝ × ℝ → ℝ := fun q => Ze₁ q + t * Ze₂ q
    have hZt_cd : ContDiff ℝ (m : ℕ) Zt := hZe₁_cd.add (contDiff_const.mul hZe₂_cd)
    have hZt_bd : ∀ j ≤ m, ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ j Zt q‖ ≤ C_ext * (B₁ + B₂) := fun j hj q => by
      have hZt_eq : Zt = Ze₁ + t • Ze₂ := by ext p; simp [Zt]
      have h1 := iteratedFDeriv_add_apply (f := Ze₁) (g := t • Ze₂) (x := q) (i := j)
        ((hZe₁_cd.of_le (by exact_mod_cast hj)).contDiffAt)
        (((contDiff_const.smul hZe₂_cd).of_le (by exact_mod_cast hj)).contDiffAt)
      have h2 := iteratedFDeriv_const_smul_apply (f := Ze₂) (a := t) (x := q) (i := j)
        ((hZe₂_cd.of_le (by exact_mod_cast hj)).contDiffAt)
      rw [hZt_eq, h1, h2]
      calc ‖iteratedFDeriv ℝ j Ze₁ q + t • iteratedFDeriv ℝ j Ze₂ q‖
          ≤ ‖iteratedFDeriv ℝ j Ze₁ q‖ + |t| * ‖iteratedFDeriv ℝ j Ze₂ q‖ := by
            refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
            rw [norm_smul, Real.norm_eq_abs]
        _ ≤ C_ext * B₁ + 1 * (C_ext * B₂) := by
            have ht1 : |t| ≤ 1 := by rw [abs_of_nonneg ht.1]; exact ht.2
            exact add_le_add (hZe₁_bd j hj q)
              (mul_le_mul ht1 (hZe₂_bd j hj q) (norm_nonneg _) zero_le_one)
        _ = C_ext * (B₁ + B₂) := by ring
    have h1C : 1 + C_ext * (B₁ + B₂) ≤ max 1 C_ext * (1 + B₁ + B₂) := by
      have h1 : 1 ≤ max 1 C_ext := le_max_left 1 C_ext
      have h2 : C_ext ≤ max 1 C_ext := le_max_right 1 C_ext
      nlinarith
    have hge1 : 1 ≤ max 1 C_ext * (1 + B₁ + B₂) := by
      have h1 : 1 ≤ max 1 C_ext := le_max_left 1 C_ext
      nlinarith
    let gt : ℝ × ℝ → ℝ × ℝ := fun q => (q.1, q.2 + Zt q)
    have hgt_cd : ContDiff ℝ (m : ℕ) gt := contDiff_fst.prodMk (contDiff_snd.add hZt_cd)
    have hle := norm_iteratedFDeriv_comp_le (𝕜 := ℝ) (n := i) (N := (m : ℕ))
      hΦY_cd hgt_cd (by exact_mod_cast hi) a
      (fun l hl => hΦY_bd l (hl.trans hi) (gt a))
      (fun l hl1 hli => ((norm_iteratedFDeriv_graphLift_le (by positivity) hZt_cd hZt_bd hl1 (hli.trans hi) a).trans h1C).trans
        (le_self_pow₀ hge1 (by omega)))
    have hfac : (i.factorial : ℝ) ≤ (m.factorial : ℝ) := Nat.cast_le.mpr (Nat.factorial_le hi)
    have hpow : (max 1 C_ext * (1 + B₁ + B₂)) ^ i ≤ (max 1 C_ext * (1 + B₁ + B₂)) ^ m :=
      pow_le_pow_right₀ hge1 hi
    calc ‖iteratedFDeriv ℝ i (ΦY ∘ gt) a‖
        ≤ (i.factorial : ℝ) * BΦ * (max 1 C_ext * (1 + B₁ + B₂)) ^ i := hle
      _ ≤ (m.factorial : ℝ) * BΦ * (max 1 C_ext * (1 + B₁ + B₂)) ^ m :=
          mul_le_mul (mul_le_mul_of_nonneg_right hfac hBΦ) hpow (by positivity) (by positivity)
      _ = M := by dsimp only [M]; rw [mul_pow]; ring
  obtain ⟨hInt_cd, hInt_bd⟩ := contDiff_integral_Icc01_of_dominated hM_nn m F hF_cd hF_cont hF_bd
  -- FTC identity: `Φ(x, y + Z₁ + Z₂) - Φ(x, y + Z₁) = Z₂ * ∫_{t ∈ [0, 1]} F(q, t)` on `univ ×ˢ P.E`
  have hftc : ∀ q ∈ (univ : Set ℝ) ×ˢ P.E,
      Φ (q.1, q.2 + Z₁ q + Z₂ q) - Φ (q.1, q.2 + Z₁ q) =
        Z₂ q • ∫ t in Icc (0 : ℝ) 1, F q t := by
    intro q hq
    let γ : ℝ → ℝ × ℝ := fun t => (q.1, q.2 + Z₁ q + t * Z₂ q)
    have hγ : ∀ t : ℝ, HasDerivAt γ (Z₂ q • ((0 : ℝ), (1 : ℝ))) t := fun t => by
      have h1 : HasDerivAt (fun s : ℝ => q.2 + Z₁ q + s * Z₂ q) (0 + 1 * Z₂ q) t :=
        (hasDerivAt_const t (q.2 + Z₁ q)).add ((hasDerivAt_id t).mul_const (Z₂ q))
      have h1' : HasDerivAt (fun s : ℝ => q.2 + Z₁ q + s * Z₂ q) (Z₂ q) t :=
        h1.congr_deriv (by ring)
      have h2 := (hasDerivAt_const t q.1).prodMk h1'
      exact h2.congr_deriv (by ext <;> simp)
    have hcomp : ∀ t : ℝ, HasDerivAt (fun s => Φ (γ s)) (Z₂ q • F q t) t := fun t => by
      have hΦd := (hΦ.1.differentiable (by norm_cast) (γ t)).hasFDerivAt
      have hc := hΦd.comp_hasDerivAt t (hγ t)
      refine hc.congr_deriv ?_
      dsimp only [F, ΦY, evY, γ]
      rw [hZe₁_eq q hq, hZe₂_eq q hq, map_smul]
      simp [add_assoc]
    have hcont : ContinuousOn (fun t => Z₂ q • F q t) (Icc (0 : ℝ) 1) := by
      have h1 : Continuous (fun t : ℝ => F q t) :=
        hΦY_cd.continuous.comp (continuous_const.prodMk
          (continuous_const.add (continuous_const.add (continuous_id.mul continuous_const))))
      exact ((continuous_const_smul (Z₂ q)).comp h1).continuousOn
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
      (fun t _ => hcomp t) (hcont.intervalIntegrable_of_Icc zero_le_one)
    rw [intervalIntegral.integral_of_le zero_le_one, Measure.restrict_congr_set Ioc_ae_eq_Icc,
      integral_smul] at hint
    have hγ1 : γ 1 = (q.1, q.2 + Z₁ q + Z₂ q) := by simp [γ]
    have hγ0 : γ 0 = (q.1, q.2 + Z₁ q) := by simp [γ]
    rw [hγ1, hγ0] at hint
    exact hint.symm
  -- Combine `CmLe` of `∫ F` (components) with `CmLe P m Z₂ B₂` via `CmLe_mul`!
  let fstL : ℝ × ℝ →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ
  let sndL : ℝ × ℝ →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ ℝ ℝ
  have hfst_n : ‖fstL‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p => by
    rw [one_mul]; exact norm_fst_le p
  have hsnd_n : ‖sndL‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p => by
    rw [one_mul]; exact norm_snd_le p
  have hInt1 : CmLe P m (fun q => (∫ t in Icc (0 : ℝ) 1, F q t).1) M := by
    refine CmLe_of_contDiff hP (fstL.contDiff.comp hInt_cd) fun i hi q _ => ?_
    have h1 := fstL.iteratedFDeriv_comp_left (f := fun x => ∫ t in Icc (0 : ℝ) 1, F x t)
      ((hInt_cd.of_le (by exact_mod_cast hi)).contDiffAt (x := q)) le_rfl
    change ‖iteratedFDeriv ℝ i (fstL ∘ fun x => ∫ t in Icc (0 : ℝ) 1, F x t) q‖ ≤ M
    rw [h1]
    calc _ ≤ ‖fstL‖ * ‖iteratedFDeriv ℝ i (fun x => ∫ t in Icc (0 : ℝ) 1, F x t) q‖ :=
          fstL.norm_compContinuousMultilinearMap_le _
      _ ≤ 1 * M := mul_le_mul hfst_n (hInt_bd i hi q) (norm_nonneg _) zero_le_one
      _ = M := one_mul _
  have hInt2 : CmLe P m (fun q => (∫ t in Icc (0 : ℝ) 1, F q t).2) M := by
    refine CmLe_of_contDiff hP (sndL.contDiff.comp hInt_cd) fun i hi q _ => ?_
    have h1 := sndL.iteratedFDeriv_comp_left (f := fun x => ∫ t in Icc (0 : ℝ) 1, F x t)
      ((hInt_cd.of_le (by exact_mod_cast hi)).contDiffAt (x := q)) le_rfl
    change ‖iteratedFDeriv ℝ i (sndL ∘ fun x => ∫ t in Icc (0 : ℝ) 1, F x t) q‖ ≤ M
    rw [h1]
    calc _ ≤ ‖sndL‖ * ‖iteratedFDeriv ℝ i (fun x => ∫ t in Icc (0 : ℝ) 1, F x t) q‖ :=
          sndL.norm_compContinuousMultilinearMap_le _
      _ ≤ 1 * M := mul_le_mul hsnd_n (hInt_bd i hi q) (norm_nonneg _) zero_le_one
      _ = M := one_mul _
  have hC_eq : (2 : ℝ) ^ m * M * B₂ = C * BΦ * (1 + B₁ + B₂) ^ m * B₂ := by
    dsimp only [C, M]; ring
  constructor
  · rw [← hC_eq]
    refine CmLe_congr (f := fun q => (∫ t in Icc (0 : ℝ) 1, F q t).1 * Z₂ q)
      (fun q hq => by dsimp only; rw [hftc q hq]; simp [mul_comm]) (CmLe_mul hP hInt1 hZ₂)
  · rw [← hC_eq]
    refine CmLe_congr (f := fun q => (∫ t in Icc (0 : ℝ) 1, F q t).2 * Z₂ q)
      (fun q hq => by dsimp only; rw [hftc q hq]; simp [mul_comm]) (CmLe_mul hP hInt2 hZ₂)

/-! ### 6. Existence of `Ap : Finset ℕ` with `ApStrict S lv lamf N Ap` -/

/-- For every `GoodShear S`, `lv.L > 0`, `lamf > 0`, and `N ≥ 1`, there exists a finite set
`Ap : Finset ℕ` satisfying `ApStrict S lv lamf N Ap`. -/
theorem exists_ApStrict {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    (lv : Level) (lamf : ℝ) (N : ℕ) (hL : 0 < lv.L) (hlamf : 0 < lamf) (hN : 1 ≤ N) :
    ∃ Ap : Finset ℕ, ApStrict S lv lamf N Ap := by
  classical
  have hlc_pos : 0 < S.lamC := (blocks_crossing hS 0 le_rfl).1
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  let M : ℕ := ⌈S.lamC * (N : ℝ) / lamf⌉₊ + 1
  refine ⟨(Finset.range M).filter (fun n => 1 ≤ n ∧ lv.h lamf < S.sigma (lamf * (n : ℝ) / (N : ℝ)) 0), ?_⟩
  intro n
  simp only [Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
  rintro ⟨hn1, hsig⟩
  by_contra hge
  push Not at hge
  have hκ_gt : S.lamC < lamf * (n : ℝ) / (N : ℝ) := by
    have h1 : S.lamC * (N : ℝ) / lamf ≤ (⌈S.lamC * (N : ℝ) / lamf⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈S.lamC * (N : ℝ) / lamf⌉₊ : ℝ) < (n : ℝ) := by
      have : ⌈S.lamC * (N : ℝ) / lamf⌉₊ < n := by omega
      exact_mod_cast this
    have h3 : S.lamC * (N : ℝ) / lamf < (n : ℝ) := lt_of_le_of_lt h1 h2
    rw [div_lt_iff₀ hlamf] at h3
    rw [lt_div_iff₀ hNpos]
    linarith
  have hκ_pos : 0 < lamf * (n : ℝ) / (N : ℝ) := lt_trans hlc_pos hκ_gt
  have hΔ_pos : 0 < S.Delta (lamf * (n : ℝ) / (N : ℝ)) 0 :=
    (blocks_crossing hS 0 le_rfl).2.2.2.2.2 _ hκ_gt
  have hno : ¬ ∃ z q Pv, S.IsCritical (lamf * (n : ℝ) / (N : ℝ)) 0 z q Pv := by
    rw [critical_iff hS _ 0 hκ_pos le_rfl]
    linarith
  have hz0 : S.zOf (lamf * (n : ℝ) / (N : ℝ)) 0 = 0 := by
    unfold Shear.zOf; simp [hno]
  have hsig0 : S.sigma (lamf * (n : ℝ) / (N : ℝ)) 0 = 0 := by
    unfold Shear.sigma; rw [hz0, mul_zero]
  have hh_pos : 0 < lv.h lamf := by unfold Level.h; positivity
  linarith

end SQG.RefClose
