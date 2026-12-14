/-
Helper module for `SQG.series` and `SQG.series_torus` (`sqg.tex` Lemma `l:series`, lines 1533–1577):
- Part 1: `HmLe_of_CmLe` (`C^m` → `H^m` embedding on the cylinder `ℝ/(2π) × E`, both strip and torus)
  and the 1D smooth kernel expansion `phiKer c s = (1 + 2 c s + s²)^{-1/2} - 1 = ∑_{p=1}^n a_p(c) s^p + s^{n+1} R_n(c, s)`.
- Part 2: Exact strip graph operator decomposition `graphF = flatL + nonlinear ΔT` and its finite
  Taylor expansion + `(n+1)`-th remainder in `C^m`.
- Part 3: Exact torus graph operator decomposition via `far_repr` + `Tcut` + `farKernel` and its
  finite Taylor expansion + `(n+1)`-th remainder in `C^m`.
-/
import Sqg.Strip.Wave.ModeSolve
import Sqg.Choice.Kernel

open Real Set MeasureTheory Filter
open scoped ContDiff Topology ENNReal

noncomputable section

namespace SQG.WaveTaylor

/-! ### Part 1a: `C^m` → `H^m` embedding on the cylinder (`HmLe_of_CmLe`) -/

/-- Mixed partial derivative with `l` copies of `(0, 1)` followed by `i` copies of `(1, 0)`. -/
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

private lemma dxy_perX {i j : ℕ} {f : ℝ × ℝ → ℝ} (hper : PerX 1 f) : PerX 1 (dxy i j f) := by
  intro q
  unfold dxy
  have hcomp : iteratedFDeriv ℝ (i + j) (fun p : ℝ × ℝ => f (p + (2 * π * 1, 0))) q =
      iteratedFDeriv ℝ (i + j) f (q + (2 * π * 1, 0)) :=
    iteratedFDeriv_comp_add_right (f := f) (i + j) (2 * π * 1, 0) q
  have hfn : (fun p : ℝ × ℝ => f (p + (2 * π * 1, 0))) = f := by
    funext p
    have hp : p + (2 * π * 1, 0) = (p.1 + 2 * π * 1, p.2) := by ext <;> simp
    rw [hp]; exact hper p
  rw [hfn] at hcomp
  have hq : q + (2 * π * 1, 0) = (q.1 + 2 * π * 1, q.2) := by ext <;> simp
  rw [hq] at hcomp
  rw [← hcomp]

private lemma dxy_zero_of_eq_zero_nhds {i j : ℕ} {ψ : ℝ × ℝ → ℝ} {q : ℝ × ℝ}
    (h : ψ =ᶠ[𝓝 q] fun _ => (0 : ℝ)) : dxy i j ψ q = 0 := by
  unfold dxy
  rw [(h.iteratedFDeriv ℝ (i + j)).self_of_nhds]
  exact iteratedFDeriv_const_zero_apply (i + j) q _

private lemma ibp_x_periodic {g h g' h' : ℝ → ℝ}
    (hg_per : g (2 * π) = g 0) (hh_per : h (2 * π) = h 0)
    (hg : ∀ x ∈ uIcc (0 : ℝ) (2 * π), HasDerivAt g (g' x) x)
    (hh : ∀ x ∈ uIcc (0 : ℝ) (2 * π), HasDerivAt h (h' x) x)
    (hg'_cont : ContinuousOn g' (uIcc 0 (2 * π)))
    (hh'_cont : ContinuousOn h' (uIcc 0 (2 * π))) :
    ∫ x in (0 : ℝ)..(2 * π), g x * h' x = -∫ x in (0 : ℝ)..(2 * π), g' x * h x := by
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

private lemma cylMeasure_univ_eq {P : Profile} (hlo : 0 < P.lo) (hlt : P.lo < P.hi) :
    cylMeasure 1 P univ = ENNReal.ofReal (4 * π * (P.hi - P.lo)) := by
  unfold cylMeasure
  rw [Measure.prod_apply MeasurableSet.univ]
  have h1 : ∀ x : ℝ, (volume.restrict P.E) (Prod.mk x ⁻¹' univ) = ENNReal.ofReal (2 * (P.hi - P.lo)) := fun _ => by
    rw [preimage_univ, Measure.restrict_apply_univ, WaveCosine.profile_E_eq_union hlo]
    have hdisj : Disjoint (Icc (-P.hi) (-P.lo)) (Icc P.lo P.hi) :=
      Set.disjoint_left.mpr fun y h1 h2 => by linarith [h1.2, h2.1]
    rw [measure_union hdisj measurableSet_Icc, Real.volume_Icc, Real.volume_Icc,
      ← ENNReal.ofReal_add (by linarith) (by linarith)]
    congr 1; ring
  simp_rw [h1]
  rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioc, mul_one, sub_zero,
    ← ENNReal.ofReal_mul (by linarith)]
  congr 1; ring

set_option maxHeartbeats 600000 in
/-- **`C^m` → `H^m` embedding on the cylinder `ℝ/(2π) × E`** (works for both strip and torus profiles). -/
theorem HmLe_of_CmLe {P : Profile} (hlo : 0 < P.lo) (hlt : P.lo < P.hi)
    {m : ℕ} {f : ℝ × ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hper : PerX 1 f) (hcm : CmLe P m f M) :
    HmLe 1 P m f ((m + 1 : ℝ) * √(4 * π * (P.hi - P.lo)) * M) := by
  have hE_eq : P.E = Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi := WaveCosine.profile_E_eq_union hlo
  have hE_meas : MeasurableSet P.E := WaveCosine.measurableSet_profile_E hlo
  have hE_comp : IsCompact P.E := by rw [hE_eq]; exact isCompact_Icc.union isCompact_Icc
  have hVol : cylMeasure 1 P univ = ENNReal.ofReal (4 * π * (P.hi - P.lo)) := cylMeasure_univ_eq hlo hlt
  have hFin : IsFiniteMeasure (cylMeasure 1 P) := ⟨by rw [hVol]; exact ENNReal.ofReal_lt_top⟩
  have hf_int : Integrable f (cylMeasure 1 P) := by
    have hmeas : AEStronglyMeasurable f (cylMeasure 1 P) := by
      have hc := hcm.1.continuousOn
      have hset : MeasurableSet (Ioc (0 : ℝ) (2 * π * 1) ×ˢ P.E) := measurableSet_Ioc.prod hE_meas
      have hsub : Ioc (0 : ℝ) (2 * π * 1) ×ˢ P.E ⊆ univ ×ˢ P.E := prod_mono (subset_univ _) subset_rfl
      rw [cylMeasure, Measure.prod_restrict]
      exact (hc.mono hsub).aestronglyMeasurable hset
    refine (integrable_const M).mono' hmeas ?_
    rw [cylMeasure, Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod hE_meas)] with q hq
    have h0 := hcm.2 0 (Nat.zero_le m) q ⟨mem_univ _, hq.2⟩
    simpa [norm_iteratedFDerivWithin_zero] using h0
  refine ⟨hf_int, ?_⟩
  set V : ℝ := 4 * π * (P.hi - P.lo)
  have hV_pos : 0 < V := by
    have hsub : 0 < P.hi - P.lo := by linarith
    positivity
  have hweak_le : ∀ i j : ℕ, i + j ≤ m →
      weakL2 1 P i j f ≤ ENNReal.ofReal (√V * M) := by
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
      have ha₁_gt : P.lo < a₁ := by linarith
      have hb₁_lt : b₁ < P.hi := by linarith
      have hψ_zero_near : ∀ (k l : ℕ) (q : ℝ × ℝ),
          (|q.2| < P.lo + δ ∨ P.hi - δ < |q.2|) → dxy k l ψ q = 0 := fun k l q hq => by
        refine dxy_zero_of_eq_zero_nhds ?_
        have hopen : IsOpen {p : ℝ × ℝ | |p.2| < P.lo + δ ∨ P.hi - δ < |p.2|} :=
          (isOpen_lt (continuous_abs.comp continuous_snd) continuous_const).union
            (isOpen_lt continuous_const (continuous_abs.comp continuous_snd))
        filter_upwards [hopen.mem_nhds hq] with p hp
        exact hψ_supp p (hp.elim (fun h => Or.inl h.le) (fun h => Or.inr h.le))
      have hibp_x : ∀ y ∈ Ioo (-P.hi) (-P.lo) ∪ Ioo P.lo P.hi,
          ∫ x in (0 : ℝ)..(2 * π), f (x, y) * dxy i j ψ (x, y) =
            (-1 : ℝ) ^ i * ∫ x in (0 : ℝ)..(2 * π), dxy i 0 f (x, y) * dxy 0 j ψ (x, y) := by
        intro y hy
        have hstep : ∀ k ≤ i,
            ∫ x in (0 : ℝ)..(2 * π), dxy (i - k) 0 f (x, y) * dxy k j ψ (x, y) =
              (-1 : ℝ) ^ k * ∫ x in (0 : ℝ)..(2 * π), dxy i 0 f (x, y) * dxy 0 j ψ (x, y) := by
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
              exact (ContinuousMultilinearMap.apply ℝ _ ℝ _).continuous.continuousAt.comp (hc.comp (g := iteratedFDeriv ℝ (i - k + 0) f) (f := fun t => (t, y)) h2)
            have hcont_ψ' : Continuous (fun x => dxy (k + 1) j ψ (x, y)) := by
              have hc : Continuous (iteratedFDeriv ℝ (k + 1 + j) ψ) := hψ_cd.continuous_iteratedFDeriv (by simp)
              exact (ContinuousMultilinearMap.apply ℝ _ ℝ _).continuous.comp
                (hc.comp (continuous_id.prodMk continuous_const))
            have h1 := ibp_x_periodic
              (g := fun x => dxy (i - (k + 1)) 0 f (x, y)) (h := fun x => dxy k j ψ (x, y))
              (g' := fun x => dxy (i - k) 0 f (x, y)) (h' := fun x => dxy (k + 1) j ψ (x, y))
              (by simpa [mul_one] using dxy_perX (i := i - (k + 1)) (j := 0) hper (0, y))
              (by simpa [mul_one] using dxy_perX (i := k) (j := j) hψ_per (0, y))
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
      have hψ_bdd_box : ∃ Mψ0 : ℝ, 0 ≤ Mψ0 ∧ ∀ q ∈ Icc (0 : ℝ) (2 * π) ×ˢ P.E, |ψ q| ≤ Mψ0 := by
        obtain ⟨M0, hM0⟩ := (isCompact_Icc.prod hE_comp).exists_bound_of_continuousOn hψ_cd.continuous.continuousOn
        refine ⟨max M0 0, le_max_right _ _, fun q hq => ?_⟩
        have h := hM0 q hq
        rw [Real.norm_eq_abs] at h
        exact h.trans (le_max_left _ _)
      obtain ⟨Mψ0, hMψ0_nn, hMψ0⟩ := hψ_bdd_box
      have hψ_abs_int : Integrable (fun q => |ψ q|) (cylMeasure 1 P) := by
        refine (integrable_const Mψ0).mono' hψ_cd.continuous.abs.aestronglyMeasurable ?_
        rw [cylMeasure, Measure.prod_restrict]
        filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod hE_meas)] with q hq
        rw [Real.norm_eq_abs, abs_abs]
        exact hMψ0 q ⟨⟨hq.1.1.le, by simpa [mul_one] using hq.1.2⟩, hq.2⟩
      have hψ_sq_int : Integrable (fun q => ψ q ^ 2) (cylMeasure 1 P) := by
        refine (integrable_const (Mψ0 ^ 2)).mono' (hψ_cd.continuous.pow 2).aestronglyMeasurable ?_
        rw [cylMeasure, Measure.prod_restrict]
        filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod hE_meas)] with q hq
        rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hMψ0 q ⟨⟨hq.1.1.le, by simpa [mul_one] using hq.1.2⟩, hq.2⟩) 2
      have hRHS_meas : AEStronglyMeasurable (fun q => dxy' j i f q * ψ q) (cylMeasure 1 P) := by
        have h1 : AEStronglyMeasurable (Set.indicator (univ ×ˢ (Icc (-b₁) (-a₁) ∪ Icc a₁ b₁))
            (fun q => dxy' j i f q * ψ q)) (cylMeasure 1 P) := by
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
      have hRHS_int : Integrable (fun q => dxy' j i f q * ψ q) (cylMeasure 1 P) :=
        (hψ_abs_int.const_mul M).mono' hRHS_meas (Eventually.of_forall fun q => by
          rw [Real.norm_eq_abs]; exact hRHS_pw q)
      have hcyl_eq : ∫ q, f q * dxy i j ψ q ∂(cylMeasure 1 P) =
          (-1 : ℝ) ^ (i + j) * ∫ q, dxy' j i f q * ψ q ∂(cylMeasure 1 P) := by
        have hψ_cont_dxy : Continuous (dxy i j ψ) := by
          have hc : Continuous (iteratedFDeriv ℝ (i + j) ψ) := hψ_cd.continuous_iteratedFDeriv (by simp)
          exact (ContinuousMultilinearMap.apply ℝ _ ℝ _).continuous.comp hc
        obtain ⟨Mψd, hMψd⟩ := (isCompact_Icc.prod hE_comp).exists_bound_of_continuousOn hψ_cont_dxy.continuousOn
        have hLHS_int : Integrable (fun q => f q * dxy i j ψ q) (cylMeasure 1 P) := by
          refine (hf_int.norm.const_mul (max Mψd 0)).mono'
            (hf_int.aestronglyMeasurable.mul hψ_cont_dxy.aestronglyMeasurable) ?_
          rw [cylMeasure, Measure.prod_restrict]
          filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod hE_meas)] with q hq
          rw [norm_mul, mul_comm]
          exact mul_le_mul_of_nonneg_right
            ((hMψd q ⟨⟨hq.1.1.le, by simpa [mul_one] using hq.1.2⟩, hq.2⟩).trans (le_max_left _ _)) (norm_nonneg _)
        have hLHS_fub : ∫ q, f q * dxy i j ψ q ∂(cylMeasure 1 P) =
            ∫ y in Icc (-b₁) (-a₁) ∪ Icc a₁ b₁, ∫ x in (0 : ℝ)..(2 * π), f (x, y) * dxy i j ψ (x, y) := by
          unfold cylMeasure
          rw [MeasureTheory.integral_prod_symm _ hLHS_int]
          have hzero : ∀ y ∈ P.E \ (Icc (-b₁) (-a₁) ∪ Icc a₁ b₁),
              (∫ x in Ioc (0 : ℝ) (2 * π * 1), f (x, y) * dxy i j ψ (x, y)) = 0 := fun y hy => by
            refine setIntegral_eq_zero_of_forall_eq_zero fun x _ => ?_
            have hfar : |y| < P.lo + δ ∨ P.hi - δ < |y| := by
              rcases le_or_gt 0 y with h0 | h0
              · rw [abs_of_nonneg h0]; by_contra h; push Not at h; exact hy.2 (Or.inr ⟨by linarith, by linarith⟩)
              · rw [abs_of_neg h0]; by_contra h; push Not at h; exact hy.2 (Or.inl ⟨by linarith, by linarith⟩)
            rw [hψ_zero_near i j (x, y) hfar, mul_zero]
          rw [setIntegral_eq_of_subset_of_ae_sdiff_eq_zero hE_meas.nullMeasurableSet hK_sub_E (ae_of_all _ hzero)]
          refine setIntegral_congr_fun hK_meas fun y _ => ?_
          rw [mul_one, ← intervalIntegral.integral_of_le Real.two_pi_pos.le]
        have hRHS_fub : ∫ q, dxy' j i f q * ψ q ∂(cylMeasure 1 P) =
            ∫ x in (0 : ℝ)..(2 * π), ∫ y in Icc (-b₁) (-a₁) ∪ Icc a₁ b₁, dxy' j i f (x, y) * ψ (x, y) := by
          unfold cylMeasure
          rw [MeasureTheory.integral_prod _ hRHS_int, mul_one, ← intervalIntegral.integral_of_le Real.two_pi_pos.le]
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
            ((volume.restrict (Ioc (0 : ℝ) (2 * π))).prod (volume.restrict (Icc (-b₁) (-a₁) ∪ Icc a₁ b₁))) := by
          rw [Measure.prod_restrict]
          exact ((hmid_cont_U.mono (prod_mono (subset_univ _) hK_sub)).integrableOn_compact
            (isCompact_Icc.prod (isCompact_Icc.union isCompact_Icc))).mono_set (prod_mono Ioc_subset_Icc_self subset_rfl)
        rw [hLHS_fub, hRHS_fub]
        have hstep1 : ∫ y in Icc (-b₁) (-a₁) ∪ Icc a₁ b₁, ∫ x in (0 : ℝ)..(2 * π), f (x, y) * dxy i j ψ (x, y) =
            (-1 : ℝ) ^ i * ∫ x in (0 : ℝ)..(2 * π),
              ∫ y in Icc (-b₁) (-a₁) ∪ Icc a₁ b₁, dxy i 0 f (x, y) * dxy 0 j ψ (x, y) := by
          rw [setIntegral_congr_fun hK_meas fun y hy => hibp_x y (hK_sub hy), integral_const_mul]
          congr 1
          have hswap := MeasureTheory.integral_prod_symm _ hmid_int
          have hprod := MeasureTheory.integral_prod _ hmid_int
          have h1 : (∫ y in Icc (-b₁) (-a₁) ∪ Icc a₁ b₁, ∫ x in (0 : ℝ)..(2 * π), dxy i 0 f (x, y) * dxy 0 j ψ (x, y)) =
              ∫ y in Icc (-b₁) (-a₁) ∪ Icc a₁ b₁, ∫ x in Ioc (0 : ℝ) (2 * π), dxy i 0 f (x, y) * dxy 0 j ψ (x, y) :=
            setIntegral_congr_fun hK_meas fun y _ => intervalIntegral.integral_of_le Real.two_pi_pos.le
          have h2 : (∫ x in (0 : ℝ)..(2 * π), ∫ y in Icc (-b₁) (-a₁) ∪ Icc a₁ b₁, dxy i 0 f (x, y) * dxy 0 j ψ (x, y)) =
              ∫ x in Ioc (0 : ℝ) (2 * π), ∫ y in Icc (-b₁) (-a₁) ∪ Icc a₁ b₁, dxy i 0 f (x, y) * dxy 0 j ψ (x, y) :=
            intervalIntegral.integral_of_le Real.two_pi_pos.le
          rw [h1, h2, ← hswap, hprod]
        rw [hstep1, pow_add, mul_assoc]
        congr 1
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun x _ => ?_
        have hi1 : IntegrableOn (fun y => dxy i 0 f (x, y) * dxy 0 j ψ (x, y)) (Icc (-b₁) (-a₁)) :=
          (hmid_cont_U.comp (continuousOn_const.prodMk continuousOn_id) fun y hy => ⟨mem_univ _, hK_sub (Or.inl hy)⟩).integrableOn_Icc
        have hi2 : IntegrableOn (fun y => dxy i 0 f (x, y) * dxy 0 j ψ (x, y)) (Icc a₁ b₁) :=
          (hmid_cont_U.comp (continuousOn_const.prodMk continuousOn_id) fun y hy => ⟨mem_univ _, hK_sub (Or.inr hy)⟩).integrableOn_Icc
        have hr1 : IntegrableOn (fun y => dxy' j i f (x, y) * ψ (x, y)) (Icc (-b₁) (-a₁)) :=
          ((hdxy'_cont.comp (continuousOn_const.prodMk continuousOn_id) fun y hy => ⟨mem_univ _, hK_sub (Or.inl hy)⟩).mul
            (hψ_cd.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn).integrableOn_Icc
        have hr2 : IntegrableOn (fun y => dxy' j i f (x, y) * ψ (x, y)) (Icc a₁ b₁) :=
          ((hdxy'_cont.comp (continuousOn_const.prodMk continuousOn_id) fun y hy => ⟨mem_univ _, hK_sub (Or.inr hy)⟩).mul
            (hψ_cd.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn).integrableOn_Icc
        have ha₁_pos : 0 < a₁ := by linarith
        have hb₁_pos : 0 < b₁ := by linarith
        rw [setIntegral_union hdisjK measurableSet_Icc hi1 hi2,
          setIntegral_union hdisjK measurableSet_Icc hr1 hr2,
          ← setIntegral_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le (by linarith),
          ← setIntegral_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le hab₁,
          ← setIntegral_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le (by linarith),
          ← setIntegral_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le hab₁,
          hibp_y_seg x (-b₁) (-a₁) (by linarith) (fun y hy => hK_sub (Or.inl hy))
            (fun l _ => ⟨hψ_zero_near 0 l (x, -b₁) (Or.inr (by rw [abs_neg, abs_of_pos hb₁_pos]; dsimp only [b₁]; linarith)),
              hψ_zero_near 0 l (x, -a₁) (Or.inl (by rw [abs_neg, abs_of_pos ha₁_pos]; dsimp only [a₁]; linarith))⟩),
          hibp_y_seg x a₁ b₁ hab₁ (fun y hy => hK_sub (Or.inr hy))
            (fun l _ => ⟨hψ_zero_near 0 l (x, a₁) (Or.inl (by rw [abs_of_pos ha₁_pos]; dsimp only [a₁]; linarith)),
              hψ_zero_near 0 l (x, b₁) (Or.inr (by rw [abs_of_pos hb₁_pos]; dsimp only [b₁]; linarith))⟩)]
        ring
      rw [hcyl_eq, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : |∫ q, dxy' j i f q * ψ q ∂(cylMeasure 1 P)| ≤ ∫ q, |dxy' j i f q * ψ q| ∂(cylMeasure 1 P) :=
        MeasureTheory.abs_integral_le_integral_abs
      have h2 : ∫ q, |dxy' j i f q * ψ q| ∂(cylMeasure 1 P) ≤ M * ∫ q, |ψ q| ∂(cylMeasure 1 P) := by
        rw [← integral_const_mul]
        exact integral_mono hRHS_int.abs (hψ_abs_int.const_mul M) hRHS_pw
      have h3 : ∫ q, |ψ q| ∂(cylMeasure 1 P) ≤ √V := by
        have hsV : 0 < √V := Real.sqrt_pos.mpr hV_pos
        have hamgm : ∫ q, (2 / √V) * |ψ q| ∂(cylMeasure 1 P) ≤ ∫ q, (V⁻¹ + ψ q ^ 2) ∂(cylMeasure 1 P) := by
          refine integral_mono (hψ_abs_int.const_mul _) ((integrable_const _).add hψ_sq_int) fun q => ?_
          have hsq : 0 ≤ (1 / √V - |ψ q|) ^ 2 := sq_nonneg _
          have hinv : (1 / √V) ^ 2 = V⁻¹ := by rw [one_div, inv_pow, Real.sq_sqrt hV_pos.le]
          have h2a : 2 * (1 / √V) * |ψ q| = (2 / √V) * |ψ q| := by ring
          nlinarith [sq_abs (ψ q)]
        rw [integral_const_mul, integral_add (integrable_const _) hψ_sq_int, integral_const, smul_eq_mul,
          Measure.real, hVol, ENNReal.toReal_ofReal hV_pos.le, mul_inv_cancel₀ hV_pos.ne'] at hamgm
        have hle2 : (2 / √V) * ∫ q, |ψ q| ∂(cylMeasure 1 P) ≤ 2 := hamgm.trans (by linarith)
        have hmul := mul_le_mul_of_nonneg_left hle2 (show 0 ≤ √V / 2 by positivity)
        have hL : √V / 2 * ((2 / √V) * ∫ q, |ψ q| ∂(cylMeasure 1 P)) = ∫ q, |ψ q| ∂(cylMeasure 1 P) := by
          field_simp [hsV.ne']
        linarith
      calc |∫ q, dxy' j i f q * ψ q ∂(cylMeasure 1 P)|
          ≤ M * ∫ q, |ψ q| ∂(cylMeasure 1 P) := h1.trans h2
        _ ≤ M * √V := mul_le_mul_of_nonneg_left h3 hM
        _ = √V * M := mul_comm _ _
    · have hψ0 : ψ = fun _ => 0 := funext fun q => hψ_supp q (by
        by_cases h : |q.2| ≤ P.lo + δ
        · exact Or.inl h
        · exact Or.inr (by linarith))
      have hd0 : ∀ q, dxy i j ψ q = 0 := fun q => by
        rw [hψ0]; exact dxy_zero_of_eq_zero_nhds EventuallyEq.rfl
      simp [hd0]
  unfold hmSq
  have hterm_le : ∀ i ∈ Finset.range (m + 1),
      ∑ j ∈ Finset.range (min m (m - i) + 1), weakL2 1 P i j f ^ 2 ≤
        (m + 1 : ℕ) * ENNReal.ofReal (√V * M) ^ 2 := by
    intro i hi
    have hi_le : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    calc ∑ j ∈ Finset.range (min m (m - i) + 1), weakL2 1 P i j f ^ 2
        ≤ ∑ _j ∈ Finset.range (min m (m - i) + 1), ENNReal.ofReal (√V * M) ^ 2 := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hj_le : j ≤ m - i := by have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj); omega
          exact pow_le_pow_left (hweak_le i j (by omega)) 2
      _ = ((min m (m - i) + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (√V * M) ^ 2 := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ((m + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (√V * M) ^ 2 := by
          have hle : min m (m - i) + 1 ≤ m + 1 := by omega
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hle) (by positivity)
  calc ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (min m (m - i) + 1), weakL2 1 P i j f ^ 2
      ≤ ∑ _i ∈ Finset.range (m + 1), ((m + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (√V * M) ^ 2 :=
        Finset.sum_le_sum hterm_le
    _ = ((m + 1 : ℕ) : ℝ≥0∞) * (((m + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (√V * M) ^ 2) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ = ENNReal.ofReal (((m + 1 : ℝ) * √V * M) ^ 2) := by
        rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_natCast (m + 1),
          ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1; push_cast; ring

/-! ### Part 1b: 1D kernel expansion `phiKer c s = (1 + 2 c s + s²)^{-1/2} - 1` -/

/-- The smooth normalized kernel perturbation `Φ(c, s) = (1 + 2 c s + s²)^{-1/2} - 1`. -/
def phiKer (c s : ℝ) : ℝ := (1 + 2 * c * s + s ^ 2) ^ (-(1 / 2 : ℝ)) - 1

/-- The `p`-th Taylor coefficient `a_p(c) = ∂_s^p Φ(c, 0) / p!`. -/
def phiCoeff (p : ℕ) (c : ℝ) : ℝ := iteratedDeriv p (phiKer c) 0 / (p.factorial : ℝ)

/-- The `n`-th Taylor remainder factor `Ψ_n(c, s) = (1 / n!) ∫_0^1 (1 - θ)^n ∂_s^{n+1} Φ(c, θ s) dθ`. -/
def phiRem (n : ℕ) (c s : ℝ) : ℝ :=
  (n.factorial : ℝ)⁻¹ * ∫ θ in (0 : ℝ)..1, (1 - θ) ^ n * iteratedDeriv (n + 1) (phiKer c) (θ * s)

lemma phiKer_quad_pos {c s : ℝ} (hc : |c| ≤ 1) (hs : |s| ≤ 1 / 4) :
    1 / 2 ≤ 1 + 2 * c * s + s ^ 2 := by
  have h1 : |c * s| ≤ 1 / 4 := by
    rw [abs_mul]; calc |c| * |s| ≤ 1 * (1 / 4) := mul_le_mul hc hs (abs_nonneg _) zero_le_one
      _ = 1 / 4 := one_mul _
  have h2 := (abs_le.mp h1).1
  nlinarith [sq_nonneg s]

lemma phiKer_zero (c : ℝ) : phiKer c 0 = 0 := by simp [phiKer]

lemma phiKer_neg (c s : ℝ) : phiKer (-c) s = phiKer c (-s) := by unfold phiKer; ring_nf

lemma contDiffOn_phiKer_pair :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => phiKer p.1 p.2) {p : ℝ × ℝ | 0 < 1 + 2 * p.1 * p.2 + p.2 ^ 2} := by
  intro p hp
  have hq : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => 1 + 2 * q.1 * q.2 + q.2 ^ 2) p := by fun_prop
  have hr : ContDiffAt ℝ ∞ (fun t : ℝ => t ^ (-(1 / 2 : ℝ))) (1 + 2 * p.1 * p.2 + p.2 ^ 2) :=
    contDiffAt_infty.mpr fun _ => contDiffAt_rpow_const (Or.inl (ne_of_gt hp))
  exact ((hr.comp p hq).sub contDiffAt_const).contDiffWithinAt

lemma contDiffAt_phiKer {c s : ℝ} (hc : |c| ≤ 1) (hs : |s| ≤ 1 / 4) :
    ContDiffAt ℝ ∞ (phiKer c) s := by
  have hopen : IsOpen {p : ℝ × ℝ | 0 < 1 + 2 * p.1 * p.2 + p.2 ^ 2} :=
    isOpen_lt continuous_const (by fun_prop)
  have hmem : (c, s) ∈ {p : ℝ × ℝ | 0 < 1 + 2 * p.1 * p.2 + p.2 ^ 2} :=
    lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) (phiKer_quad_pos hc hs)
  have hpair := contDiffOn_phiKer_pair.contDiffAt (hopen.mem_nhds hmem)
  exact hpair.comp s (contDiffAt_const.prodMk contDiffAt_id)

private lemma contDiffAt_iteratedDeriv_one {f : ℝ → ℝ} {s : ℝ} (hf : ContDiffAt ℝ ∞ f s) (k : ℕ) :
    ContDiffAt ℝ 1 (iteratedDeriv k f) s := by
  have h1 : ContDiffAt ℝ 1 (iteratedFDeriv ℝ k f) s := hf.iteratedFDeriv_right (by simp)
  have heq : iteratedDeriv k f = fun t => iteratedFDeriv ℝ k f t (fun _ => 1) :=
    funext fun t => iteratedDeriv_eq_iteratedFDeriv (f := f) (x := t)
  rw [heq]
  exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => ℝ) ℝ (fun _ => 1)).contDiff.contDiffAt.comp s h1

lemma phiCoeff_one (c : ℝ) : phiCoeff 1 c = -c := by
  unfold phiCoeff
  rw [iteratedDeriv_one, Nat.factorial_one, Nat.cast_one, div_one]
  have hq : HasDerivAt (fun s : ℝ => 1 + 2 * c * s + s ^ 2) (2 * c) 0 := by
    have h1 : HasDerivAt (fun s : ℝ => 1 + 2 * c * s) (2 * c) 0 := by
      have := ((hasDerivAt_id (0 : ℝ)).const_mul (2 * c)).const_add 1
      simpa only [mul_one, id_eq] using this
    have h2 : HasDerivAt (fun s : ℝ => s ^ 2) 0 0 := by
      have := hasDerivAt_pow 2 (0 : ℝ)
      norm_num at this; exact this
    have h3 := h1.add h2
    rw [add_zero] at h3
    exact h3
  have hr := (hq.rpow_const (p := -(1 / 2 : ℝ)) (Or.inl (by norm_num))).sub_const 1
  have hcomp : HasDerivAt (phiKer c) (-(1 / 2 : ℝ) * (2 * c)) 0 := by
    refine hr.congr_deriv ?_
    have hval : (1 : ℝ) + 2 * c * 0 + 0 ^ 2 = 1 := by ring
    rw [hval, Real.one_rpow]; ring
  rw [hcomp.deriv]; ring

lemma phiCoeff_neg (p : ℕ) (c : ℝ) : phiCoeff p (-c) = (-1 : ℝ) ^ p * phiCoeff p c := by
  unfold phiCoeff
  have heq : phiKer (-c) = fun s => phiKer c (-s) := funext (phiKer_neg c)
  rw [heq, iteratedDeriv_comp_neg, neg_zero, smul_eq_mul, mul_div_assoc]

/-- Uniform bound on `|iteratedDeriv k (phiKer c) s|` for `|c| ≤ 1` and `|s| ≤ 1/4`. -/
lemma phiKer_deriv_bound (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ c s : ℝ, |c| ≤ 1 → |s| ≤ 1 / 4 → |iteratedDeriv k (phiKer c) s| ≤ C := by
  set K : Set (ℝ × ℝ) := Icc (-1 : ℝ) 1 ×ˢ Icc (-(1 / 4 : ℝ)) (1 / 4)
  set U : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < 1 + 2 * p.1 * p.2 + p.2 ^ 2}
  have hU_open : IsOpen U := isOpen_lt continuous_const (by fun_prop)
  have hK_sub : K ⊆ U := fun p hp =>
    lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) (phiKer_quad_pos (abs_le.mpr hp.1) (abs_le.mpr hp.2))
  have hcd_eq : ∀ p ∈ U, iteratedDeriv k (phiKer p.1) p.2 =
      iteratedFDeriv ℝ k (fun q : ℝ × ℝ => phiKer q.1 q.2) p (fun _ => ((0 : ℝ), (1 : ℝ))) := by
    intro p hp
    clear hK_sub K
    induction k generalizing p with
    | zero => simp
    | succ k ih =>
      rw [iteratedDeriv_succ]
      have hev : iteratedDeriv k (phiKer p.1) =ᶠ[𝓝 p.2]
          fun s => iteratedFDeriv ℝ k (fun q : ℝ × ℝ => phiKer q.1 q.2) (p.1, s) (fun _ => (0, 1)) := by
        have hcont : Continuous (fun s : ℝ => (p.1, s)) := continuous_const.prodMk continuous_id
        filter_upwards [(hU_open.preimage hcont).mem_nhds hp] with s hs
        exact ih (p.1, s) hs
      rw [hev.deriv_eq]
      have hpair := contDiffOn_phiKer_pair.contDiffAt (hU_open.mem_nhds hp)
      have h1 : HasFDerivAt (iteratedFDeriv ℝ k (fun q : ℝ × ℝ => phiKer q.1 q.2))
          ((iteratedFDeriv ℝ (k + 1) (fun q : ℝ × ℝ => phiKer q.1 q.2) p).curryLeft) p := by
        have hcd : ContDiffAt ℝ 1 (iteratedFDeriv ℝ k (fun q : ℝ × ℝ => phiKer q.1 q.2)) p :=
          hpair.iteratedFDeriv_right (by simp)
        have hfd := (hcd.differentiableAt (by simp)).hasFDerivAt
        rwa [fderiv_iteratedFDeriv] at hfd
      have heval := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => ℝ × ℝ) ℝ (fun _ => (0, 1))).hasFDerivAt.comp p h1
      have hder := heval.comp_hasDerivAt p.2 ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))
      change HasDerivAt (fun s => iteratedFDeriv ℝ k (fun q : ℝ × ℝ => phiKer q.1 q.2) (p.1, s) (fun _ => (0, 1))) _ p.2 at hder
      rw [hder.deriv]
      simp only [ContinuousLinearMap.comp_apply, ContinuousMultilinearMap.apply_apply,
        ContinuousMultilinearMap.curryLeft_apply]
      congr 1; funext r; refine Fin.cases rfl (fun _ => rfl) r
  have hcont : ContinuousOn (fun p : ℝ × ℝ => iteratedFDeriv ℝ k (fun q : ℝ × ℝ => phiKer q.1 q.2) p (fun _ => (0, 1))) K := by
    have hc : ContinuousOn (iteratedFDeriv ℝ k (fun q : ℝ × ℝ => phiKer q.1 q.2)) U := fun p hp =>
      ((contDiffOn_phiKer_pair.contDiffAt (hU_open.mem_nhds hp)).continuousAt_iteratedFDeriv (by simp)).continuousWithinAt
    exact (ContinuousMultilinearMap.apply ℝ _ ℝ _).continuous.comp_continuousOn (hc.mono hK_sub)
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hcont
  refine ⟨max M 0, le_max_right _ _, fun c s hc hs => ?_⟩
  have hmem : (c, s) ∈ K := ⟨abs_le.mp hc, abs_le.mp hs⟩
  rw [hcd_eq (c, s) (hK_sub hmem)]
  have hMb : ‖iteratedFDeriv ℝ k (fun q : ℝ × ℝ => phiKer q.1 q.2) (c, s) (fun _ => (0, 1))‖ ≤ M := hM (c, s) hmem
  rw [Real.norm_eq_abs] at hMb
  exact hMb.trans (le_max_left _ _)

/-- Exact 1D Taylor formula with integral remainder for `phiKer c`:
`phiKer c s = ∑_{p=1}^n phiCoeff p c * s^p + s^{n+1} * phiRem n c s` for `|c| ≤ 1, |s| ≤ 1/4`. -/
lemma phiKer_eq_sum_add_rem (n : ℕ) {c s : ℝ} (hc : |c| ≤ 1) (hs : |s| ≤ 1 / 4) :
    phiKer c s = (∑ p ∈ Finset.Icc 1 n, phiCoeff p c * s ^ p) + s ^ (n + 1) * phiRem n c s := by
  have hsm : ∀ t ∈ Icc (-(1 / 4 : ℝ)) (1 / 4), ContDiffAt ℝ ∞ (phiKer c) t := fun t ht =>
    contDiffAt_phiKer hc (abs_le.mpr ht)
  have hsub : ∀ θ ∈ uIcc (0 : ℝ) 1, θ * s ∈ Icc (-(1 / 4 : ℝ)) (1 / 4) := fun θ hθ => by
    rw [uIcc_of_le zero_le_one] at hθ
    have h1 : |θ * s| ≤ 1 / 4 := by
      rw [abs_mul, abs_of_nonneg hθ.1]
      exact (mul_le_mul hθ.2 hs (abs_nonneg _) zero_le_one).trans (by rw [one_mul])
    exact abs_le.mp h1
  have hcd_all : ∀ k : ℕ, ContinuousOn (fun θ : ℝ => iteratedDeriv k (phiKer c) (θ * s)) (uIcc 0 1) := fun k θ hθ =>
    ((contDiffAt_iteratedDeriv_one (hsm (θ * s) (hsub θ hθ)) k).continuousAt.comp
      (g := iteratedDeriv k (phiKer c)) (f := fun τ : ℝ => τ * s)
      (continuous_id.mul continuous_const).continuousAt).continuousWithinAt
  have hder_all : ∀ k : ℕ, ∀ θ ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun τ : ℝ => iteratedDeriv k (phiKer c) (τ * s))
        (s * iteratedDeriv (k + 1) (phiKer c) (θ * s)) θ := fun k θ hθ => by
    have h1 : HasDerivAt (iteratedDeriv k (phiKer c)) (iteratedDeriv (k + 1) (phiKer c) (θ * s)) (θ * s) := by
      rw [iteratedDeriv_succ]
      exact ((contDiffAt_iteratedDeriv_one (hsm (θ * s) (hsub θ hθ)) k).differentiableAt (by simp)).hasDerivAt
    have h2 : HasDerivAt (fun τ : ℝ => τ * s) s θ := by simpa using (hasDerivAt_id θ).mul_const s
    have h3 := h1.comp θ h2
    exact h3.congr_deriv (mul_comm _ _)
  induction n with
  | zero =>
    simp only [Finset.Icc_eq_empty_of_lt (by norm_num : 0 < 1), Finset.sum_empty, zero_add,
      pow_one, phiRem, Nat.factorial_zero, Nat.cast_one, inv_one, one_mul, pow_zero]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun θ => phiKer c (θ * s)) (f' := fun θ => s * iteratedDeriv 1 (phiKer c) (θ * s))
      (fun θ hθ => by simpa [iteratedDeriv_zero] using hder_all 0 θ hθ)
      ((continuousOn_const.mul (hcd_all 1)).intervalIntegrable)
    rw [intervalIntegral.integral_const_mul] at hftc
    simp only [one_mul, zero_mul, phiKer_zero, sub_zero] at hftc
    linarith
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1), ih, add_assoc]
    congr 1
    have hu : ∀ θ ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun τ : ℝ => -((1 - τ) ^ (k + 1) / ((k + 1 : ℕ) : ℝ))) ((1 - θ) ^ k) θ := fun θ _ => by
      have h1 : HasDerivAt (fun τ : ℝ => 1 - τ) (-1) θ := by simpa using (hasDerivAt_id θ).const_sub 1
      have h2 := (hasDerivAt_pow (k + 1) (1 - θ)).comp θ h1
      have h3 := (h2.div_const ((k + 1 : ℕ) : ℝ)).neg
      refine h3.congr_deriv ?_
      have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
      push_cast; field_simp [hk1]
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (u := fun τ => -((1 - τ) ^ (k + 1) / ((k + 1 : ℕ) : ℝ)))
      (u' := fun τ => (1 - τ) ^ k)
      (v := fun τ => iteratedDeriv (k + 1) (phiKer c) (τ * s))
      (v' := fun τ => s * iteratedDeriv (k + 2) (phiKer c) (τ * s))
      hu (hder_all (k + 1))
      ((continuousOn_const.sub continuousOn_id).pow k).intervalIntegrable
      (continuousOn_const.mul (hcd_all (k + 2))).intervalIntegrable
    have h01 : -((1 - (1 : ℝ)) ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) = 0 := by simp
    have h00 : -((1 - (0 : ℝ)) ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) = -(((k + 1 : ℕ) : ℝ)⁻¹) := by simp
    rw [h01, h00, zero_mul, zero_sub, neg_mul, neg_neg] at hibp
    rw [zero_mul] at hibp
    have hrem_eq : ∫ θ in (0 : ℝ)..1, (1 - θ) ^ k * iteratedDeriv (k + 1) (phiKer c) (θ * s) =
        ((k + 1 : ℕ) : ℝ)⁻¹ * iteratedDeriv (k + 1) (phiKer c) 0 +
        s * ((k + 1 : ℕ) : ℝ)⁻¹ * ∫ θ in (0 : ℝ)..1, (1 - θ) ^ (k + 1) * iteratedDeriv (k + 2) (phiKer c) (θ * s) := by
      have hrew : ∫ θ in (0 : ℝ)..1,
            -((1 - θ) ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) * (s * iteratedDeriv (k + 2) (phiKer c) (θ * s)) =
          -(s * ((k + 1 : ℕ) : ℝ)⁻¹ * ∫ θ in (0 : ℝ)..1, (1 - θ) ^ (k + 1) * iteratedDeriv (k + 2) (phiKer c) (θ * s)) := by
        rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
        refine intervalIntegral.integral_congr fun θ _ => by ring
      rw [hrew] at hibp
      linarith
    unfold phiRem phiCoeff
    rw [hrem_eq]
    have hfac : ((k + 1).factorial : ℝ) = ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
    rw [hfac]
    have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    field_simp [hk1, hkf]; ring

private lemma hasDerivAt_integral_param_mul {f f' w : ℝ → ℝ} {s r Md : ℝ}
    (hr : 0 < r) (hw : ContinuousOn w (Icc 0 1)) (hw_le : ∀ θ ∈ Icc (0 : ℝ) 1, |w θ| ≤ 1)
    (hf_cont : ∀ t ∈ Metric.ball s r, ContinuousOn (fun θ => f (θ * t)) (Icc 0 1))
    (hf'_cont : ContinuousOn (fun θ => f' (θ * s)) (Icc 0 1))
    (hMd : ∀ t ∈ Metric.ball s r, ∀ θ ∈ Icc (0 : ℝ) 1, |f' (θ * t)| ≤ Md)
    (hder : ∀ t ∈ Metric.ball s r, ∀ θ ∈ Icc (0 : ℝ) 1, HasDerivAt f (f' (θ * t)) (θ * t)) :
    HasDerivAt (fun t => ∫ θ in (0 : ℝ)..1, w θ * f (θ * t))
      (∫ θ in (0 : ℝ)..1, (w θ * θ) * f' (θ * s)) s := by
  have hF_meas : ∀ᶠ t in 𝓝 s, AEStronglyMeasurable (fun θ => w θ * f (θ * t))
      (volume.restrict (uIoc 0 1)) := by
    filter_upwards [Metric.ball_mem_nhds s hr] with t ht
    exact ((hw.mul (hf_cont t ht)).mono (by rw [uIoc_of_le zero_le_one]; exact Ioc_subset_Icc_self)).aestronglyMeasurable
      measurableSet_uIoc
  have hF_int : IntervalIntegrable (fun θ => w θ * f (θ * s)) volume 0 1 :=
    ((hw.mul (hf_cont s (Metric.mem_ball_self hr))).mono (by rw [uIcc_of_le zero_le_one])).intervalIntegrable
  have hF'_meas : AEStronglyMeasurable (fun θ => (w θ * θ) * f' (θ * s))
      (volume.restrict (uIoc 0 1)) :=
    (((hw.mul continuousOn_id).mul hf'_cont).mono
      (by rw [uIoc_of_le zero_le_one]; exact Ioc_subset_Icc_self)).aestronglyMeasurable measurableSet_uIoc
  have hbound : ∀ᵐ θ ∂volume, θ ∈ uIoc (0 : ℝ) 1 → ∀ t ∈ Metric.ball s r,
      ‖(w θ * θ) * f' (θ * t)‖ ≤ max Md 0 := by
    refine Eventually.of_forall fun θ hθ t ht => ?_
    rw [uIoc_of_le zero_le_one] at hθ
    have hmem : θ ∈ Icc (0 : ℝ) 1 := ⟨hθ.1.le, hθ.2⟩
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hmem.1]
    calc |w θ| * θ * |f' (θ * t)|
        ≤ 1 * 1 * max Md 0 :=
          mul_le_mul (mul_le_mul (hw_le θ hmem) hmem.2 hmem.1 zero_le_one)
            ((hMd t ht θ hmem).trans (le_max_left _ _)) (abs_nonneg _) (by norm_num)
      _ = max Md 0 := by ring
  have hderiv_pt : ∀ᵐ θ ∂volume, θ ∈ uIoc (0 : ℝ) 1 → ∀ t ∈ Metric.ball s r,
      HasDerivAt (fun τ => w θ * f (θ * τ)) ((w θ * θ) * f' (θ * t)) t := by
    refine Eventually.of_forall fun θ hθ t ht => ?_
    rw [uIoc_of_le zero_le_one] at hθ
    have hmem : θ ∈ Icc (0 : ℝ) 1 := ⟨hθ.1.le, hθ.2⟩
    have h2 : HasDerivAt (fun τ => θ * τ) θ t := by simpa using (hasDerivAt_id t).const_mul θ
    have h3 := ((hder t ht θ hmem).scomp t h2).const_mul (w θ)
    refine h3.congr_deriv ?_; ring
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds s hr)
    hF_meas hF_int hF'_meas hbound intervalIntegrable_const hderiv_pt).2

private lemma hasDerivAt_phiRem_step (n j : ℕ) {c s : ℝ} (hc : |c| ≤ 1) (hs : |s| < 3 / 8) :
    HasDerivAt (fun t : ℝ => ∫ θ in (0 : ℝ)..1, (1 - θ) ^ n * θ ^ j * iteratedDeriv (n + 1 + j) (phiKer c) (θ * t))
      (∫ θ in (0 : ℝ)..1, (1 - θ) ^ n * θ ^ (j + 1) * iteratedDeriv (n + 1 + j + 1) (phiKer c) (θ * s)) s := by
  have hquad_pos : ∀ t : ℝ, |t| < 3 / 8 → ∀ θ ∈ Icc (0 : ℝ) 1,
      0 < 1 + 2 * c * (θ * t) + (θ * t) ^ 2 := fun t ht θ hθ => by
    have h1 : |c * (θ * t)| < 3 / 8 := by
      rw [abs_mul, abs_mul, abs_of_nonneg hθ.1]
      have hθt : θ * |t| ≤ 1 * |t| := mul_le_mul_of_nonneg_right hθ.2 (abs_nonneg t)
      have hct : |c| * (θ * |t|) ≤ 1 * (1 * |t|) := mul_le_mul hc hθt (mul_nonneg hθ.1 (abs_nonneg t)) zero_le_one
      linarith
    nlinarith [(abs_lt.mp h1).1, sq_nonneg (θ * t)]
  have hcd_loc : ∀ t : ℝ, |t| < 3 / 8 → ∀ θ ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ (phiKer c) (θ * t) := fun t ht θ hθ => by
    have hopen : IsOpen {p : ℝ × ℝ | 0 < 1 + 2 * p.1 * p.2 + p.2 ^ 2} := isOpen_lt continuous_const (by fun_prop)
    simpa only [Function.comp_def, id_eq] using
      (contDiffOn_phiKer_pair.contDiffAt (hopen.mem_nhds (hquad_pos t ht θ hθ))).comp (θ * t)
        (contDiffAt_const.prodMk contDiffAt_id)
  set r : ℝ := (3 / 8 - |s|) / 2
  have hr : 0 < r := by dsimp only [r]; linarith
  have hball : ∀ t ∈ Metric.ball s r, |t| ≤ |s| + r := fun t ht => by
    rw [Metric.mem_ball, Real.dist_eq] at ht
    have := abs_sub_abs_le_abs_sub t s; linarith
  have hsr : |s| + r < 3 / 8 := by dsimp only [r]; linarith
  have hcont_d : ContinuousOn (iteratedDeriv (n + 1 + j + 1) (phiKer c)) (Icc (-(|s| + r)) (|s| + r)) := fun u hu => by
    have hu' : |u| < 3 / 8 := lt_of_le_of_lt (abs_le.mpr hu) hsr
    have h1 := hcd_loc u hu' 1 ⟨zero_le_one, le_rfl⟩
    rw [one_mul] at h1
    exact (contDiffAt_iteratedDeriv_one h1 (n + 1 + j + 1)).continuousAt.continuousWithinAt
  obtain ⟨Md, hMd⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_d
  have hmain := hasDerivAt_integral_param_mul
    (f := iteratedDeriv (n + 1 + j) (phiKer c))
    (f' := iteratedDeriv (n + 1 + j + 1) (phiKer c))
    (w := fun θ => (1 - θ) ^ n * θ ^ j) (s := s) (r := r) (Md := max Md 0) hr
    (((continuousOn_const.sub continuousOn_id).pow n).mul (continuousOn_id.pow j))
    (fun θ hθ => by
      rw [abs_mul, abs_of_nonneg (pow_nonneg (by linarith [hθ.2]) _), abs_of_nonneg (pow_nonneg hθ.1 _)]
      calc (1 - θ) ^ n * θ ^ j ≤ 1 * 1 :=
            mul_le_mul (pow_le_one₀ (by linarith [hθ.2]) (by linarith [hθ.1]))
              (pow_le_one₀ hθ.1 hθ.2) (pow_nonneg hθ.1 _) zero_le_one
        _ = 1 := one_mul 1)
    (fun t ht θ hθ =>
      ((contDiffAt_iteratedDeriv_one (hcd_loc t (lt_of_le_of_lt (hball t ht) hsr) θ hθ) (n + 1 + j)).continuousAt.comp
        (g := iteratedDeriv (n + 1 + j) (phiKer c)) (f := fun τ : ℝ => τ * t)
        (continuous_id.mul continuous_const).continuousAt).continuousWithinAt)
    (fun θ hθ =>
      ((contDiffAt_iteratedDeriv_one (hcd_loc s hs θ hθ) (n + 1 + j + 1)).continuousAt.comp
        (g := iteratedDeriv (n + 1 + j + 1) (phiKer c)) (f := fun τ : ℝ => τ * s)
        (continuous_id.mul continuous_const).continuousAt).continuousWithinAt)
    (fun t ht θ hθ => by
      have hmem : θ * t ∈ Icc (-(|s| + r)) (|s| + r) := by
        apply abs_le.mp; rw [abs_mul, abs_of_nonneg hθ.1]
        exact (mul_le_mul_of_nonneg_right hθ.2 (abs_nonneg t)).trans (by rw [one_mul]; exact hball t ht)
      have h1 := hMd (θ * t) hmem; rw [Real.norm_eq_abs] at h1
      exact h1.trans (le_max_left _ _))
    (fun t ht θ hθ => by
      rw [iteratedDeriv_succ]
      exact ((contDiffAt_iteratedDeriv_one
        (hcd_loc t (lt_of_le_of_lt (hball t ht) hsr) θ hθ) (n + 1 + j)).differentiableAt (by simp)).hasDerivAt)
  refine hmain.congr_deriv ?_
  refine intervalIntegral.integral_congr fun θ _ => by rw [pow_succ]; ring

/-- Smoothness and uniform `s`-derivative bounds for `phiRem n c s` on `|c| ≤ 1, |s| ≤ 1/4`. -/
lemma phiRem_contDiff_and_bound (n m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ c : ℝ, |c| ≤ 1 →
      ContDiffOn ℝ m (phiRem n c) (Ioo (-(3 / 8 : ℝ)) (3 / 8)) ∧
      ∀ j ≤ m, ∀ s ∈ Icc (-(1 / 4 : ℝ)) (1 / 4),
        |iteratedDeriv j (phiRem n c) s| ≤ C := by
  have hbd_all : ∀ j : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ c t : ℝ, |c| ≤ 1 → |t| ≤ 1 / 4 →
      |iteratedDeriv (n + 1 + j) (phiKer c) t| ≤ B := fun j => phiKer_deriv_bound (n + 1 + j)
  choose B hB_nn hB_le using hbd_all
  let C : ℝ := (n.factorial : ℝ)⁻¹ * ∑ j ∈ Finset.range (m + 1), B j
  have hC_nn : 0 ≤ C := mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun j _ => hB_nn j)
  refine ⟨C, hC_nn, fun c hc => ?_⟩
  have hopen : IsOpen {s : ℝ | |s| < 3 / 8} := isOpen_lt continuous_abs continuous_const
  have hiter : ∀ j : ℕ, ∀ s : ℝ, |s| < 3 / 8 →
      iteratedDeriv j (phiRem n c) s =
        (n.factorial : ℝ)⁻¹ * ∫ θ in (0 : ℝ)..1, (1 - θ) ^ n * θ ^ j * iteratedDeriv (n + 1 + j) (phiKer c) (θ * s) := by
    intro j
    induction j with
    | zero => intro s _; simp [phiRem]
    | succ j ih =>
      intro s hs
      rw [iteratedDeriv_succ]
      have hev : iteratedDeriv j (phiRem n c) =ᶠ[𝓝 s] fun t =>
          (n.factorial : ℝ)⁻¹ * ∫ θ in (0 : ℝ)..1, (1 - θ) ^ n * θ ^ j * iteratedDeriv (n + 1 + j) (phiKer c) (θ * t) := by
        filter_upwards [hopen.mem_nhds hs] with t ht using ih t ht
      rw [hev.deriv_eq, ((hasDerivAt_phiRem_step n j hc hs).const_mul (n.factorial : ℝ)⁻¹).deriv]
      rfl
  have hgen : ∀ l j : ℕ,
      ContDiffOn ℝ l (fun u : ℝ => ∫ θ in (0 : ℝ)..1, (1 - θ) ^ n * θ ^ j * iteratedDeriv (n + 1 + j) (phiKer c) (θ * u))
        {s : ℝ | |s| < 3 / 8} := by
    intro l
    induction l with
    | zero =>
      intro j
      exact contDiffOn_zero.mpr fun t ht => (hasDerivAt_phiRem_step n j hc ht).continuousAt.continuousWithinAt
    | succ l ihl =>
      intro j
      rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_deriv_of_isOpen hopen]
      refine ⟨fun t ht => (hasDerivAt_phiRem_step n j hc ht).differentiableAt.differentiableWithinAt,
        fun h => absurd h (by simp), ?_⟩
      refine (ihl (j + 1)).congr fun t ht => (hasDerivAt_phiRem_step n j hc ht).deriv
  have hcd_Ioo : ContDiffOn ℝ m (phiRem n c) (Ioo (-(3 / 8 : ℝ)) (3 / 8)) := by
    have h1 : ContDiffOn ℝ m (phiRem n c) {s : ℝ | |s| < 3 / 8} :=
      ((contDiffOn_const (c := (n.factorial : ℝ)⁻¹)).mul (hgen m 0)).congr fun s _ => by simp [phiRem]
    exact h1.mono fun s hs => abs_lt.mpr hs
  refine ⟨hcd_Ioo, fun j hj s hs => ?_⟩
  have hs_abs : |s| ≤ 1 / 4 := abs_le.mpr hs
  have hs_lt : |s| < 3 / 8 := by linarith
  rw [hiter j s hs_lt, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
  have hint_le : |∫ θ in (0 : ℝ)..1, (1 - θ) ^ n * θ ^ j * iteratedDeriv (n + 1 + j) (phiKer c) (θ * s)| ≤ B j := by
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1) (C := B j)
      (f := fun θ => (1 - θ) ^ n * θ ^ j * iteratedDeriv (n + 1 + j) (phiKer c) (θ * s)) fun θ hθ => by
        rw [uIoc_of_le zero_le_one] at hθ
        have hθ0 : 0 ≤ θ := hθ.1.le
        have hθ1 : θ ≤ 1 := hθ.2
        have hpow1 : |(1 - θ) ^ n| ≤ 1 := by rw [abs_of_nonneg (pow_nonneg (by linarith) _)]; exact pow_le_one₀ (by linarith) (by linarith)
        have hpow2 : |θ ^ j| ≤ 1 := by rw [abs_of_nonneg (pow_nonneg hθ0 _)]; exact pow_le_one₀ hθ0 hθ1
        have hθs : |θ * s| ≤ 1 / 4 := by
          rw [abs_mul, abs_of_nonneg hθ0]
          exact (mul_le_mul_of_nonneg_right hθ1 (abs_nonneg s)).trans (by rw [one_mul]; exact hs_abs)
        rw [Real.norm_eq_abs, abs_mul, abs_mul]
        calc |(1 - θ) ^ n| * |θ ^ j| * |iteratedDeriv (n + 1 + j) (phiKer c) (θ * s)|
            ≤ 1 * 1 * B j := mul_le_mul (mul_le_mul hpow1 hpow2 (abs_nonneg _) zero_le_one)
              (hB_le j c (θ * s) hc hθs) (abs_nonneg _) (by norm_num)
          _ = B j := by ring
    simpa [Real.norm_eq_abs] using h1
  have hB_le_sum : B j ≤ ∑ l ∈ Finset.range (m + 1), B l :=
    Finset.single_le_sum (fun l _ => hB_nn l) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
  exact mul_le_mul_of_nonneg_left (hint_le.trans hB_le_sum) (inv_nonneg.mpr (Nat.cast_nonneg _))

/-! ### Part 1c: General `C^m` tools on closed strips (`univ ×ˢ Icc a b`) -/

lemma uniqueDiffOn_strip {a b : ℝ} (hab : a < b) :
    UniqueDiffOn ℝ ((univ : Set ℝ) ×ˢ Icc a b) :=
  uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hab)

lemma convex_strip (a b : ℝ) : Convex ℝ ((univ : Set ℝ) ×ˢ Icc a b) :=
  convex_univ.prod (convex_Icc a b)

/-- Differentiating a parameter-dependent Bochner integral on a convex set `S ⊆ ℝ × ℝ` via MVT
and Dominated Convergence — no open-set extension needed! -/
lemma hasFDerivWithinAt_integral_of_dominated_convex
    {Ω F : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {S : Set (ℝ × ℝ)} (hS : Convex ℝ S)
    {G : Ω → (ℝ × ℝ) → F} {D : Ω → (ℝ × ℝ) → ((ℝ × ℝ) →L[ℝ] F)} {B : Ω → ℝ}
    (hG_int : ∀ q ∈ S, Integrable (fun w => G w q) μ)
    (hD_meas : ∀ q ∈ S, AEStronglyMeasurable (fun w => D w q) μ)
    (hder : ∀ᵐ w ∂μ, ∀ q ∈ S, HasFDerivWithinAt (G w) (D w q) S q)
    (hD_le : ∀ᵐ w ∂μ, ∀ q ∈ S, ‖D w q‖ ≤ B w)
    (hB_int : Integrable B μ)
    {q : ℝ × ℝ} (hq : q ∈ S) :
    HasFDerivWithinAt (fun p => ∫ w, G w p ∂μ) (∫ w, D w q ∂μ) S q := by
  have hD_int : Integrable (fun w => D w q) μ :=
    hB_int.mono' (hD_meas q hq) (hD_le.mono fun w hw => hw q hq)
  rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  set E : (ℝ × ℝ) → Ω → ℝ := fun p w => ‖G w p - G w q - D w q (p - q)‖ / ‖p - q‖
  have hE_meas : ∀ᶠ p in 𝓝[S] q, AEStronglyMeasurable (E p) μ := by
    filter_upwards [self_mem_nhdsWithin] with p hp
    have h1 := (hG_int p hp).aestronglyMeasurable
    have h2 := (hG_int q hq).aestronglyMeasurable
    have h3 : AEStronglyMeasurable (fun w => D w q (p - q)) μ :=
      (ContinuousLinearMap.apply ℝ F (p - q)).continuous.comp_aestronglyMeasurable (hD_meas q hq)
    have h4 : AEStronglyMeasurable (fun w => ‖G w p - G w q - D w q (p - q)‖ * ‖p - q‖⁻¹) μ :=
      ((h1.sub h2).sub h3).norm.mul_const (‖p - q‖⁻¹)
    simpa only [E, div_eq_mul_inv] using h4
  have hE_le : ∀ᶠ p in 𝓝[S] q, ∀ᵐ w ∂μ, ‖E p w‖ ≤ 2 * B w := by
    filter_upwards [self_mem_nhdsWithin] with p hp
    filter_upwards [hder, hD_le] with w hw_der hw_le
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (norm_nonneg _) (norm_nonneg _))]
    by_cases hpq : p = q
    · subst hpq
      simp only [sub_self, norm_zero, div_zero]
      have h0 : 0 ≤ B w := (norm_nonneg _).trans (hw_le p hp)
      linarith
    · have hpos : 0 < ‖p - q‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hpq)
      rw [div_le_iff₀ hpos]
      have hsub_der : ∀ z ∈ S, HasFDerivWithinAt (fun x => G w x - D w q x) (D w z - D w q) S z :=
        fun z hz => (hw_der z hz).sub (D w q).hasFDerivWithinAt
      have hsub_bd : ∀ z ∈ S, ‖D w z - D w q‖ ≤ 2 * B w := fun z hz =>
        (norm_sub_le _ _).trans (by linarith [hw_le z hz, hw_le q hq])
      have hmvt := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le hsub_der hsub_bd hS hq hp
      have heq : (G w p - D w q p) - (G w q - D w q q) = G w p - G w q - D w q (p - q) := by
        rw [map_sub]; abel
      rwa [heq] at hmvt
  have hE_lim : ∀ᵐ w ∂μ, Tendsto (fun p => E p w) (𝓝[S] q) (𝓝 0) := by
    filter_upwards [hder] with w hw_der
    have hlo := hasFDerivWithinAt_iff_isLittleO.mp (hw_der q hq)
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [Asymptotics.isLittleO_iff.mp hlo (half_pos hε)] with p hp
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (norm_nonneg _) (norm_nonneg _))]
    by_cases hpq : p = q
    · subst hpq; simp [hε]
    · have hpos : 0 < ‖p - q‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hpq)
      exact (div_le_iff₀ hpos).mpr hp |>.trans_lt (half_lt_self hε)
  have htend : Tendsto (fun p => ∫ w, E p w ∂μ) (𝓝[S] q) (𝓝 (∫ _ : Ω, (0 : ℝ) ∂μ)) :=
    tendsto_integral_filter_of_dominated_convergence (fun w => 2 * B w)
      hE_meas hE_le (hB_int.const_mul 2) hE_lim
  rw [integral_zero] at htend
  have hev : ∀ᶠ p in 𝓝[S] q, ∫ w, E p w ∂μ < c :=
    htend.eventually (Iio_mem_nhds hc)
  filter_upwards [hev, self_mem_nhdsWithin] with p hp_lt hp
  have hsub_eq : (∫ w, G w p ∂μ) - (∫ w, G w q ∂μ) - (∫ w, D w q ∂μ) (p - q) =
      ∫ w, (G w p - G w q - D w q (p - q)) ∂μ := by
    rw [ContinuousLinearMap.integral_apply hD_int (p - q)]
    have h3 : Integrable (fun w => D w q (p - q)) μ :=
      (ContinuousLinearMap.apply ℝ F (p - q)).integrable_comp hD_int
    have h12_int : Integrable (fun w => G w p - G w q) μ := (hG_int p hp).sub (hG_int q hq)
    have h12 : (∫ w, G w p ∂μ) - (∫ w, G w q ∂μ) = ∫ w, (G w p - G w q) ∂μ :=
      (integral_sub (hG_int p hp) (hG_int q hq)).symm
    rw [h12, ← integral_sub h12_int h3]
  rw [hsub_eq]
  by_cases hpq : p = q
  · subst hpq; simp
  · have hpos : 0 < ‖p - q‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hpq)
    have hnorm_le : ‖∫ w, (G w p - G w q - D w q (p - q)) ∂μ‖ ≤
        ∫ w, ‖G w p - G w q - D w q (p - q)‖ ∂μ := norm_integral_le_integral_norm _
    have hmul : ∫ w, ‖G w p - G w q - D w q (p - q)‖ ∂μ = ‖p - q‖ * ∫ w, E p w ∂μ := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun w => ?_)
      simp only [E]; field_simp [hpos.ne']
    rw [hmul] at hnorm_le
    calc ‖∫ w, (G w p - G w q - D w q (p - q)) ∂μ‖
        ≤ ‖p - q‖ * ∫ w, E p w ∂μ := hnorm_le
      _ ≤ ‖p - q‖ * c := mul_le_mul_of_nonneg_left hp_lt.le (norm_nonneg _)
      _ = c * ‖p - q‖ := mul_comm _ _

/-- `C^m` smoothness and uniform derivative bounds for a parameter-dependent Bochner integral
on a closed strip `S = univ ×ˢ Icc a b` (`a < b`). -/
lemma contDiffOn_integral_of_dominated
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {a b : ℝ} (hab : a < b) :
    ∀ (m : ℕ) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
      (G : Ω → (ℝ × ℝ) → F) (B : Ω → ℝ),
      (∀ᵐ w ∂μ, ContDiffOn ℝ m (G w) (univ ×ˢ Icc a b)) →
      (∀ k ≤ m, ∀ q ∈ univ ×ˢ Icc a b,
        AEStronglyMeasurable (fun w => iteratedFDerivWithin ℝ k (G w) (univ ×ˢ Icc a b) q) μ) →
      (∀ k ≤ m, ∀ᵐ w ∂μ, ∀ q ∈ univ ×ˢ Icc a b,
        ‖iteratedFDerivWithin ℝ k (G w) (univ ×ˢ Icc a b) q‖ ≤ B w) →
      Integrable B μ →
      ContDiffOn ℝ m (fun q => ∫ w, G w q ∂μ) (univ ×ˢ Icc a b) ∧
        ∀ k ≤ m, ∀ q ∈ univ ×ˢ Icc a b,
          iteratedFDerivWithin ℝ k (fun q => ∫ w, G w q ∂μ) (univ ×ˢ Icc a b) q =
            ∫ w, iteratedFDerivWithin ℝ k (G w) (univ ×ˢ Icc a b) q ∂μ ∧
          ‖iteratedFDerivWithin ℝ k (fun q => ∫ w, G w q ∂μ) (univ ×ˢ Icc a b) q‖ ≤
            ∫ w, B w ∂μ := by
  set S : Set (ℝ × ℝ) := univ ×ˢ Icc a b
  have hU : UniqueDiffOn ℝ S := uniqueDiffOn_strip hab
  have hConv : Convex ℝ S := convex_strip a b
  intro m
  induction m with
  | zero =>
    intro F _ _ _ G B hcd hmeas hle hB
    have h0_meas : ∀ q ∈ S, AEStronglyMeasurable (fun w => G w q) μ := fun q hq => by
      have h := hmeas 0 le_rfl q hq
      have heq : (fun w => G w q) =
          (fun w => (continuousMultilinearCurryFin0 ℝ (ℝ × ℝ) F)
            (iteratedFDerivWithin ℝ 0 (G w) S q)) := by
        funext w; simp [continuousMultilinearCurryFin0_apply]
      rw [heq]
      exact (continuousMultilinearCurryFin0 ℝ (ℝ × ℝ) F).continuous.comp_aestronglyMeasurable h
    have h0_le : ∀ q ∈ S, ∀ᵐ w ∂μ, ‖G w q‖ ≤ B w := fun q hq =>
      (hle 0 le_rfl).mono fun w hw => by
        simpa [norm_iteratedFDerivWithin_zero] using hw q hq
    have hcont : ContinuousOn (fun q => ∫ w, G w q ∂μ) S :=
      continuousOn_of_dominated h0_meas h0_le hB (hcd.mono fun w hw => hw.continuousOn)
    refine ⟨contDiffOn_zero.mpr hcont, fun k hk q hq => ?_⟩
    have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
    subst hk0
    have hG_int : Integrable (fun w => G w q) μ := hB.mono' (h0_meas q hq) (h0_le q hq)
    have hL_eq : iteratedFDerivWithin ℝ 0 (fun p => ∫ w, G w p ∂μ) S q =
        ∫ w, iteratedFDerivWithin ℝ 0 (G w) S q ∂μ := by
      have h1 : ∫ w, (continuousMultilinearCurryFin0 ℝ (ℝ × ℝ) F).symm (G w q) ∂μ =
          (continuousMultilinearCurryFin0 ℝ (ℝ × ℝ) F).symm (∫ w, G w q ∂μ) :=
        ((continuousMultilinearCurryFin0 ℝ (ℝ × ℝ) F).symm.toContinuousLinearMap).integral_comp_comm hG_int
      have h2 : (fun w => (continuousMultilinearCurryFin0 ℝ (ℝ × ℝ) F).symm (G w q)) =
          fun w => iteratedFDerivWithin ℝ 0 (G w) S q := by
        funext w; ext v; simp [continuousMultilinearCurryFin0_symm_apply]
      rw [h2] at h1
      rw [h1]
      ext v; simp [continuousMultilinearCurryFin0_symm_apply]
    refine ⟨hL_eq, ?_⟩
    rw [norm_iteratedFDerivWithin_zero]
    exact (norm_integral_le_integral_norm _).trans (integral_mono_ae hG_int.norm hB (h0_le q hq))
  | succ m ih =>
    intro F _ _ _ G B hcd hmeas hle hB
    set D : Ω → (ℝ × ℝ) → ((ℝ × ℝ) →L[ℝ] F) := fun w => fderivWithin ℝ (G w) S
    have hG_meas : ∀ q ∈ S, AEStronglyMeasurable (fun w => G w q) μ := fun q hq => by
      have h := hmeas 0 (Nat.zero_le _) q hq
      have heq : (fun w => G w q) =
          (fun w => (continuousMultilinearCurryFin0 ℝ (ℝ × ℝ) F)
            (iteratedFDerivWithin ℝ 0 (G w) S q)) := by
        funext w; simp [continuousMultilinearCurryFin0_apply]
      rw [heq]
      exact (continuousMultilinearCurryFin0 ℝ (ℝ × ℝ) F).continuous.comp_aestronglyMeasurable h
    have hG_le : ∀ q ∈ S, ∀ᵐ w ∂μ, ‖G w q‖ ≤ B w := fun q hq =>
      (hle 0 (Nat.zero_le _)).mono fun w hw => by
        simpa [norm_iteratedFDerivWithin_zero] using hw q hq
    have hG_int : ∀ q ∈ S, Integrable (fun w => G w q) μ := fun q hq =>
      hB.mono' (hG_meas q hq) (hG_le q hq)
    have hD_meas : ∀ q ∈ S, AEStronglyMeasurable (fun w => D w q) μ := fun q hq => by
      have h := hmeas 1 (by omega) q hq
      have heq : (fun w => D w q) =
          (fun w => (continuousMultilinearCurryFin1 ℝ (ℝ × ℝ) F)
            (iteratedFDerivWithin ℝ 1 (G w) S q)) := by
        funext w
        exact ContinuousLinearMap.ext fun v => by
          simp [D, continuousMultilinearCurryFin1_apply, iteratedFDerivWithin_one_apply (hU q hq)]
      rw [heq]
      exact (continuousMultilinearCurryFin1 ℝ (ℝ × ℝ) F).continuous.comp_aestronglyMeasurable h
    have hD_le : ∀ᵐ w ∂μ, ∀ q ∈ S, ‖D w q‖ ≤ B w :=
      (hle 1 (by omega)).mono fun w hw q hq => by
        have hEq : D w q = (continuousMultilinearCurryFin1 ℝ (ℝ × ℝ) F)
            (iteratedFDerivWithin ℝ 1 (G w) S q) :=
          ContinuousLinearMap.ext fun v => by
            simp [D, continuousMultilinearCurryFin1_apply, iteratedFDerivWithin_one_apply (hU q hq)]
        rw [hEq, LinearIsometryEquiv.norm_map]
        exact hw q hq
    have hder_ae : ∀ᵐ w ∂μ, ∀ q ∈ S, HasFDerivWithinAt (G w) (D w q) S q :=
      hcd.mono fun w hw q hq =>
        ((hw.differentiableOn (by simp)) q hq).hasFDerivWithinAt
    have hF_hasDeriv : ∀ q ∈ S, HasFDerivWithinAt (fun p => ∫ w, G w p ∂μ) (∫ w, D w q ∂μ) S q :=
      fun q hq => hasFDerivWithinAt_integral_of_dominated_convex hConv hG_int hD_meas hder_ae hD_le hB hq
    have hF_fderiv : ∀ q ∈ S, fderivWithin ℝ (fun p => ∫ w, G w p ∂μ) S q = ∫ w, D w q ∂μ :=
      fun q hq => (hF_hasDeriv q hq).fderivWithin (hU q hq)
    -- Apply induction hypothesis to `D`
    have hD_cd : ∀ᵐ w ∂μ, ContDiffOn ℝ m (D w) S :=
      hcd.mono fun w hw => hw.fderivWithin hU (by norm_cast)
    have hD_k_meas : ∀ k ≤ m, ∀ q ∈ S,
        AEStronglyMeasurable (fun w => iteratedFDerivWithin ℝ k (D w) S q) μ := fun k hk q hq => by
      have h := hmeas (k + 1) (by omega) q hq
      have heq : (fun w => iteratedFDerivWithin ℝ k (D w) S q) =
          fun w => (continuousMultilinearCurryRightEquiv' ℝ k (ℝ × ℝ) F)
            (iteratedFDerivWithin ℝ (k + 1) (G w) S q) := by
        funext w
        rw [iteratedFDerivWithin_succ_eq_comp_right hU hq]
        simp [D]
      rw [heq]
      exact (continuousMultilinearCurryRightEquiv' ℝ k (ℝ × ℝ) F).continuous.comp_aestronglyMeasurable h
    have hD_k_le : ∀ k ≤ m, ∀ᵐ w ∂μ, ∀ q ∈ S, ‖iteratedFDerivWithin ℝ k (D w) S q‖ ≤ B w :=
      fun k hk => (hle (k + 1) (by omega)).mono fun w hw q hq => by
        have h1 := hw q hq
        rw [iteratedFDerivWithin_succ_eq_comp_right hU hq, Function.comp_apply,
          LinearIsometryEquiv.norm_map] at h1
        exact h1
    obtain ⟨hD_int_cd, hD_int_iter⟩ := ih D B hD_cd hD_k_meas hD_k_le hB
    have hF_cd : ContDiffOn ℝ (m + 1 : ℕ) (fun p => ∫ w, G w p ∂μ) S := by
      rw [show ((m + 1 : ℕ) : WithTop ℕ∞) = (m : WithTop ℕ∞) + 1 by norm_cast,
        contDiffOn_succ_iff_fderivWithin hU]
      refine ⟨fun q hq => (hF_hasDeriv q hq).differentiableWithinAt, fun h => absurd h (by simp), ?_⟩
      exact hD_int_cd.congr hF_fderiv
    refine ⟨hF_cd, fun k hk q hq => ?_⟩
    cases k with
    | zero =>
      have hL_eq : iteratedFDerivWithin ℝ 0 (fun p => ∫ w, G w p ∂μ) S q =
          ∫ w, iteratedFDerivWithin ℝ 0 (G w) S q ∂μ := by
        have h1 : ∫ w, (continuousMultilinearCurryFin0 ℝ (ℝ × ℝ) F).symm (G w q) ∂μ =
            (continuousMultilinearCurryFin0 ℝ (ℝ × ℝ) F).symm (∫ w, G w q ∂μ) :=
          ((continuousMultilinearCurryFin0 ℝ (ℝ × ℝ) F).symm.toContinuousLinearMap).integral_comp_comm
            (hG_int q hq)
        have h2 : (fun w => (continuousMultilinearCurryFin0 ℝ (ℝ × ℝ) F).symm (G w q)) =
            fun w => iteratedFDerivWithin ℝ 0 (G w) S q := by
          funext w; ext v; simp [continuousMultilinearCurryFin0_symm_apply]
        rw [h2] at h1
        rw [h1]
        ext v; simp [continuousMultilinearCurryFin0_symm_apply]
      refine ⟨hL_eq, ?_⟩
      rw [norm_iteratedFDerivWithin_zero]
      exact (norm_integral_le_integral_norm _).trans
        (integral_mono_ae (hG_int q hq).norm hB (hG_le q hq))
    | succ j =>
      have hj : j ≤ m := by omega
      obtain ⟨hDj_eq, hDj_le⟩ := hD_int_iter j hj q hq
      have hcongr : iteratedFDerivWithin ℝ j (fderivWithin ℝ (fun p => ∫ w, G w p ∂μ) S) S q =
          iteratedFDerivWithin ℝ j (fun p => ∫ w, D w p ∂μ) S q :=
        iteratedFDerivWithin_congr hF_fderiv hq j
      rw [iteratedFDerivWithin_succ_eq_comp_right hU hq, Function.comp_apply, hcongr, hDj_eq]
      have hDj_int : Integrable (fun w => iteratedFDerivWithin ℝ j (D w) S q) μ :=
        hB.mono' (hD_k_meas j hj q hq) ((hD_k_le j hj).mono fun w hw => hw q hq)
      have hcomm : ∫ w, (continuousMultilinearCurryRightEquiv' ℝ j (ℝ × ℝ) F).symm
            (iteratedFDerivWithin ℝ j (D w) S q) ∂μ =
          (continuousMultilinearCurryRightEquiv' ℝ j (ℝ × ℝ) F).symm
            (∫ w, iteratedFDerivWithin ℝ j (D w) S q ∂μ) :=
        ((continuousMultilinearCurryRightEquiv' ℝ j (ℝ × ℝ) F).symm.toContinuousLinearMap).integral_comp_comm hDj_int
      have hrew : (fun w => (continuousMultilinearCurryRightEquiv' ℝ j (ℝ × ℝ) F).symm
            (iteratedFDerivWithin ℝ j (D w) S q)) =
          fun w => iteratedFDerivWithin ℝ (j + 1) (G w) S q := by
        funext w
        rw [iteratedFDerivWithin_succ_eq_comp_right hU hq, Function.comp_apply]
      rw [hrew] at hcomm
      refine ⟨hcomm.symm, ?_⟩
      rw [LinearIsometryEquiv.norm_map, ← hDj_eq]
      exact hDj_le

/-- A smooth 1D function vanishing outside `Ioo a b` has all derivatives vanishing outside `Ioo a b`. -/
lemma iteratedDeriv_eq_zero_of_not_mem_Ioo {a b : ℝ} {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hzero : ∀ t, t ∉ Ioo a b → ψ t = 0) :
    ∀ (k : ℕ) (t : ℝ), t ∉ Ioo a b → iteratedDeriv k ψ t = 0 := by
  intro k
  induction k with
  | zero => intro t ht; simp [hzero t ht]
  | succ k ih =>
    intro t ht
    rw [iteratedDeriv_succ]
    have hdiff : DifferentiableAt ℝ (iteratedDeriv k ψ) t :=
      (contDiffAt_iteratedDeriv_one hψ.contDiffAt k).differentiableAt (by simp)
    rcases le_or_gt t a with hta | hta
    · -- `iteratedDeriv k ψ = 0` on `(-∞, a]`, so left derivative at `t` is `0`
      have hev : iteratedDeriv k ψ =ᶠ[𝓝[Iic t] t] fun _ => (0 : ℝ) := by
        filter_upwards [self_mem_nhdsWithin] with s hs
        exact ih s fun h => by linarith [h.1, show s ≤ t from hs]
      have h1 : HasDerivWithinAt (iteratedDeriv k ψ) 0 (Iic t) t :=
        (hasDerivWithinAt_const t (Iic t) (0 : ℝ)).congr_of_eventuallyEq hev (ih t ht)
      rw [← hdiff.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic t),
        h1.derivWithin (uniqueDiffWithinAt_Iic t)]
    · have htb : b ≤ t := by
        by_contra hlt; push Not at hlt; exact ht ⟨hta, hlt⟩
      have hev : iteratedDeriv k ψ =ᶠ[𝓝[Ici t] t] fun _ => (0 : ℝ) := by
        filter_upwards [self_mem_nhdsWithin] with s hs
        exact ih s fun h => by linarith [h.2, show t ≤ s from hs]
      have h1 : HasDerivWithinAt (iteratedDeriv k ψ) 0 (Ici t) t :=
        (hasDerivWithinAt_const t (Ici t) (0 : ℝ)).congr_of_eventuallyEq hev (ih t ht)
      rw [← hdiff.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici t),
        h1.derivWithin (uniqueDiffWithinAt_Ici t)]

/-- Zero-extension gluing against a flat profile `ψ(y - v)`: if `ψ ∈ C^∞(ℝ)` vanishes outside
`Ioo a b` and `A` is `C^m` on the overlap `S' = univ ×ˢ Icc (max a (a + v)) (min b (b + v))`,
then `G(q) = if q.2 - v ∈ Icc a b then ψ(q.2 - v) • A q else 0` is `C^m` on all of
`S = univ ×ˢ Icc a b`, with `iteratedFDerivWithin` vanishing when `q.2 - v ∉ Ioo a b` and
agreeing with `ψ(· - v) • A` on `S'` when `q.2 - v ∈ Ioo a b`. -/
lemma contDiffOn_zeroExt_smul {a b v : ℝ} (hab : a < b) (hv : |v| < b - a) :
    ∀ (m : ℕ) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
      (A : ℝ × ℝ → F) (ψ : ℝ → ℝ),
      ContDiffOn ℝ m A (univ ×ˢ Icc (max a (a + v)) (min b (b + v))) →
      ContDiff ℝ ∞ ψ →
      (∀ t, t ∉ Ioo a b → ψ t = 0) →
      ContDiffOn ℝ m (fun q : ℝ × ℝ => if q.2 - v ∈ Icc a b then ψ (q.2 - v) • A q else 0)
        (univ ×ˢ Icc a b) ∧
      ∀ k ≤ m, ∀ q ∈ univ ×ˢ Icc a b,
        iteratedFDerivWithin ℝ k
          (fun p : ℝ × ℝ => if p.2 - v ∈ Icc a b then ψ (p.2 - v) • A p else 0)
          (univ ×ˢ Icc a b) q =
        if q.2 - v ∈ Ioo a b then
          iteratedFDerivWithin ℝ k (fun p : ℝ × ℝ => ψ (p.2 - v) • A p)
            (univ ×ˢ Icc (max a (a + v)) (min b (b + v))) q
        else 0 := by
  set a' : ℝ := max a (a + v)
  set b' : ℝ := min b (b + v)
  have hab' : a' < b' := by
    have hv1 := (abs_lt.mp hv).1
    have hv2 := (abs_lt.mp hv).2
    simp only [a', b', max_lt_iff, lt_min_iff]
    exact ⟨⟨hab, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  set S : Set (ℝ × ℝ) := univ ×ˢ Icc a b
  set S' : Set (ℝ × ℝ) := univ ×ˢ Icc a' b'
  have hS'_sub : S' ⊆ S := prod_mono Subset.rfl fun y hy =>
    ⟨le_trans (le_max_left a (a + v)) hy.1, le_trans hy.2 (min_le_left b (b + v))⟩
  have hmem_S' : ∀ q ∈ S, q.2 - v ∈ Icc a b ↔ q ∈ S' := fun q hq => by
    simp only [S, S', a', b', mem_prod, mem_univ, true_and, mem_Icc, max_le_iff, le_min_iff] at hq ⊢
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨⟨hq.1, by linarith⟩, ⟨hq.2, by linarith⟩⟩
    · rintro ⟨⟨_, h1⟩, ⟨_, h2⟩⟩; exact ⟨by linarith, by linarith⟩
  have hU : UniqueDiffOn ℝ S := uniqueDiffOn_strip hab
  have hU' : UniqueDiffOn ℝ S' := uniqueDiffOn_strip hab'
  intro m
  induction m with
  | zero =>
    intro F _ _ A ψ hA hψ hψ0
    set G : ℝ × ℝ → F := fun q => if q.2 - v ∈ Icc a b then ψ (q.2 - v) • A q else 0
    have hcont : ContinuousOn G S := fun q hq => by
      by_cases hIoo : q.2 - v ∈ Ioo a b
      · have hopen : IsOpen {p : ℝ × ℝ | p.2 - v ∈ Ioo a b} :=
          isOpen_Ioo.preimage (continuous_snd.sub continuous_const)
        have hsub : S ∩ {p : ℝ × ℝ | p.2 - v ∈ Ioo a b} ⊆ S' := fun p ⟨hpS, hpI⟩ =>
          (hmem_S' p hpS).mp (Ioo_subset_Icc_self hpI)
        have hq' : q ∈ S' := hsub ⟨hq, hIoo⟩
        have hc1 : ContinuousWithinAt (fun p : ℝ × ℝ => ψ (p.2 - v) • A p) S' q :=
          ((hψ.continuous.comp (continuous_snd.sub continuous_const)).continuousWithinAt).smul (hA.continuousOn q hq')
        have hc2 : ContinuousWithinAt (fun p : ℝ × ℝ => ψ (p.2 - v) • A p)
            (S ∩ {p : ℝ × ℝ | p.2 - v ∈ Ioo a b}) q := hc1.mono hsub
        have hev : G =ᶠ[𝓝[S ∩ {p : ℝ × ℝ | p.2 - v ∈ Ioo a b}] q] fun p => ψ (p.2 - v) • A p := by
          filter_upwards [self_mem_nhdsWithin] with p hp
          simp only [G, ite_eq_left_iff]; intro h; exact absurd (Ioo_subset_Icc_self hp.2) h
        have hGq_eq : G q = ψ (q.2 - v) • A q := by
          simp only [G, ite_eq_left_iff]; intro h; exact absurd (Ioo_subset_Icc_self hIoo) h
        exact (hc2.congr_of_eventuallyEq hev hGq_eq).mono_of_mem_nhdsWithin
          (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (hopen.mem_nhds hIoo)))
      · have hGq : G q = 0 := by
          simp only [G]; split_ifs with h
          · rw [hψ0 _ hIoo, zero_smul]
          · rfl
        rw [ContinuousWithinAt, hGq, Metric.tendsto_nhds]
        intro ε hε
        have hK : IsCompact (Icc (q.1 - 1) (q.1 + 1) ×ˢ Icc a' b') := isCompact_Icc.prod isCompact_Icc
        have hK_sub : Icc (q.1 - 1) (q.1 + 1) ×ˢ Icc a' b' ⊆ S' := prod_mono (subset_univ _) Subset.rfl
        obtain ⟨MA, hMA⟩ := hK.exists_bound_of_continuousOn (hA.continuousOn.mono hK_sub)
        set M : ℝ := max MA 0 + 1
        have hM : 0 < M := by positivity
        have hψ_lim : Tendsto (fun p : ℝ × ℝ => ψ (p.2 - v)) (𝓝 q) (𝓝 0) := by
          rw [← hψ0 (q.2 - v) hIoo]
          exact (hψ.continuous.comp (continuous_snd.sub continuous_const)).continuousAt.tendsto
        have hball : Metric.ball q 1 ∈ 𝓝 q := Metric.ball_mem_nhds q zero_lt_one
        have hsmall : {p : ℝ × ℝ | |ψ (p.2 - v)| < ε / M} ∈ 𝓝 q := by
          have := hψ_lim (Metric.ball_mem_nhds (0 : ℝ) (div_pos hε hM))
          filter_upwards [this] with p hp
          simpa [Metric.mem_ball, Real.dist_eq] using hp
        filter_upwards [nhdsWithin_le_nhds (Filter.inter_mem hball hsmall), self_mem_nhdsWithin] with p ⟨hpB, hpS⟩ hpMem
        rw [dist_zero_right]
        simp only [G]; split_ifs with hIcc
        · have hpS' : p ∈ S' := (hmem_S' p hpMem).mp hIcc
          have hp1 : p.1 ∈ Icc (q.1 - 1) (q.1 + 1) := by
            rw [Metric.mem_ball, Prod.dist_eq] at hpB
            have h1 : |p.1 - q.1| < 1 := (le_max_left _ _).trans_lt hpB
            exact ⟨by linarith [(abs_lt.mp h1).1], by linarith [(abs_lt.mp h1).2]⟩
          have hAp : ‖A p‖ ≤ M := (hMA p ⟨hp1, hpS'.2⟩).trans (by dsimp only [M]; linarith [le_max_left MA 0])
          rw [norm_smul, Real.norm_eq_abs]
          calc |ψ (p.2 - v)| * ‖A p‖ ≤ |ψ (p.2 - v)| * M := mul_le_mul_of_nonneg_left hAp (abs_nonneg _)
            _ < (ε / M) * M := mul_lt_mul_of_pos_right hpS hM
            _ = ε := div_mul_cancel₀ ε hM.ne'
        · simpa using hε
    refine ⟨contDiffOn_zero.mpr hcont, fun k hk q hq => ?_⟩
    have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
    subst hk0
    ext w
    simp only [iteratedFDerivWithin_zero_apply, G]
    by_cases hIoo : q.2 - v ∈ Ioo a b
    · have hIcc : q.2 - v ∈ Icc a b := Ioo_subset_Icc_self hIoo
      simp [hIoo, hIcc]
    · by_cases hIcc : q.2 - v ∈ Icc a b
      · simp [hIoo, hIcc, hψ0 _ hIoo]
      · simp [hIoo, hIcc]
  | succ m ih =>
    intro F _ _ A ψ hA hψ hψ0
    set G : ℝ × ℝ → F := fun q => if q.2 - v ∈ Icc a b then ψ (q.2 - v) • A q else 0
    set A1 : ℝ × ℝ → ((ℝ × ℝ) →L[ℝ] F) := fderivWithin ℝ A S'
    set A2 : ℝ × ℝ → ((ℝ × ℝ) →L[ℝ] F) := fun q => (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (A q)
    set D : ℝ × ℝ → ((ℝ × ℝ) →L[ℝ] F) := fun q =>
      (if q.2 - v ∈ Icc a b then ψ (q.2 - v) • A1 q else 0) +
      (if q.2 - v ∈ Icc a b then deriv ψ (q.2 - v) • A2 q else 0)
    have hder : ∀ q ∈ S, HasFDerivWithinAt G (D q) S q := fun q hq => by
      by_cases hIoo : q.2 - v ∈ Ioo a b
      · have hopen : IsOpen {p : ℝ × ℝ | p.2 - v ∈ Ioo a b} :=
          isOpen_Ioo.preimage (continuous_snd.sub continuous_const)
        have hsub : S ∩ {p : ℝ × ℝ | p.2 - v ∈ Ioo a b} ⊆ S' := fun p ⟨hpS, hpI⟩ =>
          (hmem_S' p hpS).mp (Ioo_subset_Icc_self hpI)
        have hq' : q ∈ S' := hsub ⟨hq, hIoo⟩
        have hA_der : HasFDerivWithinAt A (A1 q) S' q :=
          ((hA.differentiableOn (by simp)) q hq').hasFDerivWithinAt
        have hψ_der : HasFDerivWithinAt (fun p : ℝ × ℝ => ψ (p.2 - v))
            (deriv ψ (q.2 - v) • ContinuousLinearMap.snd ℝ ℝ ℝ) S' q := by
          have h1 : HasDerivAt ψ (deriv ψ (q.2 - v)) (q.2 - v) :=
            (hψ.differentiable (by simp) _).hasDerivAt
          have h2 : HasFDerivAt (fun p : ℝ × ℝ => p.2 - v) (ContinuousLinearMap.snd ℝ ℝ ℝ) q :=
            (hasFDerivAt_snd (𝕜 := ℝ) (p := q)).sub_const v
          exact (h1.comp_hasFDerivAt q h2).hasFDerivWithinAt
        have hmul : HasFDerivWithinAt (fun p : ℝ × ℝ => ψ (p.2 - v) • A p) (D q) S' q := by
          have h1 := hψ_der.smul hA_der
          refine h1.congr_fderiv ?_
          refine ContinuousLinearMap.ext fun p => ?_
          have hIcc : q.2 - v ∈ Icc a b := Ioo_subset_Icc_self hIoo
          simp only [D, A1, A2, hIcc, ↓reduceIte]
          simp [mul_smul, add_comm]
        have hev : G =ᶠ[𝓝[S ∩ {p : ℝ × ℝ | p.2 - v ∈ Ioo a b}] q] fun p => ψ (p.2 - v) • A p := by
          filter_upwards [self_mem_nhdsWithin] with p hp
          have hIcc : p.2 - v ∈ Icc a b := Ioo_subset_Icc_self hp.2
          simp only [G, hIcc, ↓reduceIte]
        have hGq_eq : G q = ψ (q.2 - v) • A q := by
          have hIcc : q.2 - v ∈ Icc a b := Ioo_subset_Icc_self hIoo
          simp only [G, hIcc, ↓reduceIte]
        have hG_inter : HasFDerivWithinAt G (D q) (S ∩ {p : ℝ × ℝ | p.2 - v ∈ Ioo a b}) q :=
          (hmul.mono hsub).congr_of_eventuallyEq hev hGq_eq
        exact hG_inter.mono_of_mem_nhdsWithin
          (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (hopen.mem_nhds hIoo)))
      · have hψq : ψ (q.2 - v) = 0 := hψ0 _ hIoo
        have hdψq : deriv ψ (q.2 - v) = 0 := by
          simpa [iteratedDeriv_one] using iteratedDeriv_eq_zero_of_not_mem_Ioo hψ hψ0 1 (q.2 - v) hIoo
        have hGq : G q = 0 := by
          simp only [G]; split_ifs with h
          · rw [hψq, zero_smul]
          · rfl
        have hDq : D q = 0 := by
          simp only [D]; split_ifs <;> simp [hψq, hdψq]
        rw [hDq, hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
        intro c hc
        have hK : IsCompact (Icc (q.1 - 1) (q.1 + 1) ×ˢ Icc a' b') := isCompact_Icc.prod isCompact_Icc
        have hK_sub : Icc (q.1 - 1) (q.1 + 1) ×ˢ Icc a' b' ⊆ S' := prod_mono (subset_univ _) Subset.rfl
        obtain ⟨MA, hMA⟩ := hK.exists_bound_of_continuousOn (hA.continuousOn.mono hK_sub)
        set M : ℝ := max MA 0 + 1
        have hM : 0 < M := by positivity
        have hψ_o : (fun t : ℝ => ψ t - ψ (q.2 - v) - deriv ψ (q.2 - v) * (t - (q.2 - v))) =o[𝓝 (q.2 - v)]
            fun t => t - (q.2 - v) := by
          have hd := ((hψ.differentiable (by simp) (q.2 - v)).hasDerivAt).hasFDerivAt
          simpa [hasFDerivAt_iff_isLittleO, smul_eq_mul, mul_comm] using hd
        have hψ_ev := Asymptotics.isLittleO_iff.mp hψ_o (div_pos hc hM)
        have hpre : {p : ℝ × ℝ | |ψ (p.2 - v)| ≤ (c / M) * |p.2 - q.2|} ∈ 𝓝 q := by
          have h1 := ((continuous_snd.sub continuous_const).continuousAt.tendsto) hψ_ev
          filter_upwards [h1] with p hp
          simpa [hψq, hdψq, Real.norm_eq_abs, sub_sub_sub_cancel_right] using hp
        filter_upwards [nhdsWithin_le_nhds (Filter.inter_mem (Metric.ball_mem_nhds q zero_lt_one) hpre),
          self_mem_nhdsWithin] with p ⟨hpB, hpψ⟩ hpMem
        rw [hGq, sub_zero]
        simp only [zero_apply, sub_zero]
        simp only [G]; split_ifs with hIcc
        · have hpS' : p ∈ S' := (hmem_S' p hpMem).mp hIcc
          have hp1 : p.1 ∈ Icc (q.1 - 1) (q.1 + 1) := by
            rw [Metric.mem_ball, Prod.dist_eq] at hpB
            have h1 : |p.1 - q.1| < 1 := (le_max_left _ _).trans_lt hpB
            exact ⟨by linarith [(abs_lt.mp h1).1], by linarith [(abs_lt.mp h1).2]⟩
          have hAp : ‖A p‖ ≤ M := (hMA p ⟨hp1, hpS'.2⟩).trans (by dsimp only [M]; linarith [le_max_left MA 0])
          have h2 : |p.2 - q.2| ≤ ‖p - q‖ := by
            simpa [Real.norm_eq_abs] using norm_snd_le (p - q)
          rw [norm_smul, Real.norm_eq_abs]
          calc |ψ (p.2 - v)| * ‖A p‖
              ≤ ((c / M) * |p.2 - q.2|) * M := mul_le_mul hpψ hAp (norm_nonneg _) (by positivity)
            _ = c * |p.2 - q.2| := by field_simp [hM.ne']
            _ ≤ c * ‖p - q‖ := mul_le_mul_of_nonneg_left h2 hc.le
        · rw [norm_zero]; exact mul_nonneg hc.le (norm_nonneg _)
    have hfderiv_eq : ∀ q ∈ S, fderivWithin ℝ G S q = D q :=
      fun q hq => (hder q hq).fderivWithin (hU q hq)
    have hA1_cd : ContDiffOn ℝ m A1 S' := hA.fderivWithin hU' (by norm_cast)
    have hA2_cd : ContDiffOn ℝ m A2 S' := by
      let L : F →L[ℝ] ((ℝ × ℝ) →L[ℝ] F) :=
        LinearMap.mkContinuous
          { toFun := fun y => (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight y
            map_add' := fun y₁ y₂ => ContinuousLinearMap.ext fun p => by simp [smul_add]
            map_smul' := fun c y => ContinuousLinearMap.ext fun p => by
              change p.2 • (c • y) = c • (p.2 • y); rw [smul_comm] }
          1 fun y => ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun p => by
            simp only [LinearMap.coe_mk, AddHom.coe_mk, ContinuousLinearMap.smulRight_apply,
              ContinuousLinearMap.coe_snd', norm_smul, Real.norm_eq_abs, one_mul]
            rw [mul_comm ‖y‖ ‖p‖]
            exact mul_le_mul_of_nonneg_right (by simpa [Real.norm_eq_abs] using norm_snd_le p) (norm_nonneg y)
      have heq : A2 = fun q => L (A q) := by
        funext q; exact ContinuousLinearMap.ext fun p => by simp [A2, L]
      rw [heq]
      exact L.contDiff.comp_contDiffOn (hA.of_le (by norm_cast; omega))
    have hdψ : ContDiff ℝ ∞ (deriv ψ) :=
      contDiffOn_univ.mp (hψ.contDiffOn.deriv_of_isOpen isOpen_univ (by simp))
    have hdψ0 : ∀ t, t ∉ Ioo a b → deriv ψ t = 0 := fun t ht => by
      simpa [iteratedDeriv_one] using iteratedDeriv_eq_zero_of_not_mem_Ioo hψ hψ0 1 t ht
    obtain ⟨hD1_cd, hD1_iter⟩ := ih A1 ψ hA1_cd hψ hψ0
    obtain ⟨hD2_cd, hD2_iter⟩ := ih A2 (deriv ψ) hA2_cd hdψ hdψ0
    have hD_cd : ContDiffOn ℝ m D S := hD1_cd.add hD2_cd
    have hG_cd : ContDiffOn ℝ (m + 1 : ℕ) G S := by
      rw [show ((m + 1 : ℕ) : WithTop ℕ∞) = (m : WithTop ℕ∞) + 1 by norm_cast,
        contDiffOn_succ_iff_fderivWithin hU]
      refine ⟨fun q hq => (hder q hq).differentiableWithinAt, fun h => absurd h (by simp), ?_⟩
      exact hD_cd.congr hfderiv_eq
    refine ⟨hG_cd, fun k hk q hq => ?_⟩
    cases k with
    | zero =>
      ext w
      simp only [iteratedFDerivWithin_zero_apply, G]
      by_cases hIoo : q.2 - v ∈ Ioo a b
      · have hIcc : q.2 - v ∈ Icc a b := Ioo_subset_Icc_self hIoo
        simp [hIoo, hIcc]
      · by_cases hIcc : q.2 - v ∈ Icc a b
        · simp [hIoo, hIcc, hψ0 _ hIoo]
        · simp [hIoo, hIcc]
    | succ j =>
      have hj : j ≤ m := by omega
      rw [iteratedFDerivWithin_succ_eq_comp_right hU hq, Function.comp_apply,
        iteratedFDerivWithin_congr hfderiv_eq hq j]
      have hadd : iteratedFDerivWithin ℝ j D S q =
          iteratedFDerivWithin ℝ j (fun p => if p.2 - v ∈ Icc a b then ψ (p.2 - v) • A1 p else 0) S q +
          iteratedFDerivWithin ℝ j (fun p => if p.2 - v ∈ Icc a b then deriv ψ (p.2 - v) • A2 p else 0) S q :=
        iteratedFDerivWithin_add_apply ((hD1_cd q hq).of_le (by norm_cast))
          ((hD2_cd q hq).of_le (by norm_cast)) hU hq
      rw [hadd, hD1_iter j hj q hq, hD2_iter j hj q hq]
      split_ifs with hIoo
      · have hq' : q ∈ S' := (hmem_S' q hq).mp (Ioo_subset_Icc_self hIoo)
        rw [iteratedFDerivWithin_succ_eq_comp_right hU' hq', Function.comp_apply]
        congr 1
        have hfd' : ∀ p ∈ S', fderivWithin ℝ (fun r : ℝ × ℝ => ψ (r.2 - v) • A r) S' p =
            ψ (p.2 - v) • A1 p + deriv ψ (p.2 - v) • A2 p := fun p hp => by
          have hA_der : HasFDerivWithinAt A (A1 p) S' p :=
            ((hA.differentiableOn (by simp)) p hp).hasFDerivWithinAt
          have hψ_der : HasFDerivWithinAt (fun r : ℝ × ℝ => ψ (r.2 - v))
              (deriv ψ (p.2 - v) • ContinuousLinearMap.snd ℝ ℝ ℝ) S' p := by
            have h1 : HasDerivAt ψ (deriv ψ (p.2 - v)) (p.2 - v) :=
              (hψ.differentiable (by simp) _).hasDerivAt
            have h2 : HasFDerivAt (fun r : ℝ × ℝ => r.2 - v) (ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
              (hasFDerivAt_snd (𝕜 := ℝ) (p := p)).sub_const v
            exact (h1.comp_hasFDerivAt p h2).hasFDerivWithinAt
          have h1 : HasFDerivWithinAt (fun r : ℝ × ℝ => ψ (r.2 - v) • A r)
              (ψ (p.2 - v) • A1 p + (deriv ψ (p.2 - v) • ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (A p)) S' p :=
            hψ_der.smul hA_der
          rw [h1.fderivWithin (hU' p hp)]
          refine ContinuousLinearMap.ext fun r => ?_
          simp [A1, A2, ContinuousLinearMap.smulRight_apply, mul_smul, add_comm]
        rw [iteratedFDerivWithin_congr hfd' hq' j]
        have hc1 : ContDiffOn ℝ j (fun p : ℝ × ℝ => ψ (p.2 - v) • A1 p) S' :=
          ((hψ.comp (contDiff_snd.sub contDiff_const)).contDiffOn.of_le (by simp)).smul
            (hA1_cd.of_le (by norm_cast))
        have hc2 : ContDiffOn ℝ j (fun p : ℝ × ℝ => deriv ψ (p.2 - v) • A2 p) S' :=
          ((hdψ.comp (contDiff_snd.sub contDiff_const)).contDiffOn.of_le (by simp)).smul
            (hA2_cd.of_le (by norm_cast))
        exact (iteratedFDerivWithin_add_apply (hc1 q hq') (hc2 q hq') hU' hq').symm
      · simp

/-! ### Part 1d: `CmLe` algebra, chain rule, and polynomial vanishing helpers -/

/-- `univ ×ˢ P.E` splits into two disjoint closed strips `univ ×ˢ Icc (-P.hi) (-P.lo)` and
`univ ×ˢ Icc P.lo P.hi`. -/
lemma CmLe_iff_two_strips {P : Profile} (hlo : 0 < P.lo) (_hlt : P.lo < P.hi)
    {m : ℕ} {f : ℝ × ℝ → ℝ} {C : ℝ} :
    CmLe P m f C ↔
      (ContDiffOn ℝ m f (univ ×ˢ Icc P.lo P.hi) ∧
        ∀ k ≤ m, ∀ q ∈ univ ×ˢ Icc P.lo P.hi,
          ‖iteratedFDerivWithin ℝ k f (univ ×ˢ Icc P.lo P.hi) q‖ ≤ C) ∧
      (ContDiffOn ℝ m f (univ ×ˢ Icc (-P.hi) (-P.lo)) ∧
        ∀ k ≤ m, ∀ q ∈ univ ×ˢ Icc (-P.hi) (-P.lo),
          ‖iteratedFDerivWithin ℝ k f (univ ×ˢ Icc (-P.hi) (-P.lo)) q‖ ≤ C) := by
  set Sp : Set (ℝ × ℝ) := univ ×ˢ Icc P.lo P.hi
  set Sm : Set (ℝ × ℝ) := univ ×ˢ Icc (-P.hi) (-P.lo)
  have hE_eq : P.E = Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi := by
    ext y; simp only [Profile.E, mem_ofPred_eq, mem_union, mem_Icc]
    constructor
    · rintro ⟨h1, h2⟩
      rcases le_total 0 y with hy | hy
      · right; rw [abs_of_nonneg hy] at h1 h2; exact ⟨h1, h2⟩
      · left; rw [abs_of_nonpos hy] at h1 h2; exact ⟨by linarith, by linarith⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · have hy : y ≤ 0 := by linarith
        rw [abs_of_nonpos hy]; exact ⟨by linarith, by linarith⟩
      · have hy : 0 ≤ y := by linarith
        rw [abs_of_nonneg hy]; exact ⟨h1, h2⟩
  have hSE : univ ×ˢ P.E = Sm ∪ Sp := by
    rw [hE_eq, prod_union]
  have hcongr_p : ∀ q ∈ Sp, (univ ×ˢ P.E : Set (ℝ × ℝ)) =ᶠ[𝓝 q] Sp := fun q hq => by
    have hopen : IsOpen {p : ℝ × ℝ | 0 < p.2} := isOpen_lt continuous_const continuous_snd
    have hq_pos : 0 < q.2 := lt_of_lt_of_le hlo hq.2.1
    rw [Filter.eventuallyEqSet_iff]
    filter_upwards [hopen.mem_nhds hq_pos] with p hp
    rw [hSE]
    simp only [mem_union, Sm, Sp, mem_prod, mem_univ, true_and, mem_Icc]
    constructor
    · rintro (⟨_, h2⟩ | h); · linarith
      · exact h
    · intro h; exact Or.inr h
  have hcongr_m : ∀ q ∈ Sm, (univ ×ˢ P.E : Set (ℝ × ℝ)) =ᶠ[𝓝 q] Sm := fun q hq => by
    have hopen : IsOpen {p : ℝ × ℝ | p.2 < 0} := isOpen_lt continuous_snd continuous_const
    have hq_neg : q.2 < 0 := lt_of_le_of_lt hq.2.2 (neg_lt_zero.mpr hlo)
    rw [Filter.eventuallyEqSet_iff]
    filter_upwards [hopen.mem_nhds hq_neg] with p hp
    rw [hSE]
    simp only [mem_union, Sm, Sp, mem_prod, mem_univ, true_and, mem_Icc]
    constructor
    · rintro (h | ⟨h1, _⟩); · exact h
      · linarith
    · intro h; exact Or.inl h
  constructor
  · rintro ⟨hcd, hbd⟩
    refine ⟨⟨hcd.mono (by rw [hSE]; exact subset_union_right), fun k hk q hq => ?_⟩,
      ⟨hcd.mono (by rw [hSE]; exact subset_union_left), fun k hk q hq => ?_⟩⟩
    · rw [← iteratedFDerivWithin_congr_set (hcongr_p q hq) k]
      exact hbd k hk q (by rw [hSE]; exact Or.inr hq)
    · rw [← iteratedFDerivWithin_congr_set (hcongr_m q hq) k]
      exact hbd k hk q (by rw [hSE]; exact Or.inl hq)
  · rintro ⟨⟨hcdp, hbdp⟩, ⟨hcdm, hbdm⟩⟩
    refine ⟨fun q hq => ?_, fun k hk q hq => ?_⟩
    · rw [hSE] at hq
      rcases hq with hm | hp
      · exact (hcdm q hm).congr_set (hcongr_m q hm).symm
      · exact (hcdp q hp).congr_set (hcongr_p q hp).symm
    · rw [hSE] at hq
      rcases hq with hm | hp
      · rw [iteratedFDerivWithin_congr_set (hcongr_m q hm) k]; exact hbdm k hk q hm
      · rw [iteratedFDerivWithin_congr_set (hcongr_p q hp) k]; exact hbdp k hk q hp

lemma uniqueDiffOn_E {P : Profile} (hlo : 0 < P.lo) (hlt : P.lo < P.hi) :
    UniqueDiffOn ℝ ((univ : Set ℝ) ×ˢ P.E) := by
  have hE_eq : P.E = Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi := by
    ext y; change (P.lo ≤ |y| ∧ |y| ≤ P.hi) ↔ y ∈ Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi
    simp only [mem_union, mem_Icc]
    constructor
    · rintro ⟨h1, h2⟩
      rcases le_total 0 y with hy | hy
      · right; rw [abs_of_nonneg hy] at h1 h2; exact ⟨h1, h2⟩
      · left; rw [abs_of_nonpos hy] at h1 h2; exact ⟨by linarith, by linarith⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · have hy : y ≤ 0 := by linarith
        rw [abs_of_nonpos hy]; exact ⟨by linarith, by linarith⟩
      · have hy : 0 ≤ y := by linarith
        rw [abs_of_nonneg hy]; exact ⟨h1, h2⟩
  intro q hq
  rw [hE_eq, prod_union] at hq ⊢
  rcases hq with hm | hp
  · exact (uniqueDiffOn_strip (by linarith : -P.hi < -P.lo) q hm).mono subset_union_left
  · exact (uniqueDiffOn_strip hlt q hp).mono subset_union_right

lemma CmLe_of_le {P : Profile} {m m' : ℕ} {f : ℝ × ℝ → ℝ} {C : ℝ}
    (hm : m' ≤ m) (h : CmLe P m f C) : CmLe P m' f C :=
  ⟨h.1.of_le (by norm_cast), fun k hk q hq => h.2 k (hk.trans hm) q hq⟩

lemma CmLe_mono {P : Profile} {m : ℕ} {f : ℝ × ℝ → ℝ} {C C' : ℝ}
    (hCC' : C ≤ C') (h : CmLe P m f C) : CmLe P m f C' :=
  ⟨h.1, fun k hk q hq => (h.2 k hk q hq).trans hCC'⟩

lemma CmLe_zero {P : Profile} (m : ℕ) {C : ℝ} (hC : 0 ≤ C) : CmLe P m (fun _ => 0) C :=
  ⟨contDiffOn_const, fun k _ q _ => by
    rcases k with _ | k
    · simp [hC]
    · rw [iteratedFDerivWithin_const_of_ne (Nat.succ_ne_zero k)]; simpa using hC⟩

lemma CmLe_add {P : Profile} (hlo : 0 < P.lo) (hlt : P.lo < P.hi) {m : ℕ}
    {f g : ℝ × ℝ → ℝ} {Cf Cg : ℝ} (hf : CmLe P m f Cf) (hg : CmLe P m g Cg) :
    CmLe P m (fun q => f q + g q) (Cf + Cg) := by
  have hU := uniqueDiffOn_E hlo hlt
  refine ⟨hf.1.add hg.1, fun k hk q hq => ?_⟩
  change ‖iteratedFDerivWithin ℝ k (f + g) (univ ×ˢ P.E) q‖ ≤ Cf + Cg
  rw [iteratedFDerivWithin_add_apply ((hf.1 q hq).of_le (by norm_cast))
    ((hg.1 q hq).of_le (by norm_cast)) hU hq]
  exact (norm_add_le _ _).trans (add_le_add (hf.2 k hk q hq) (hg.2 k hk q hq))

lemma CmLe_sub {P : Profile} (hlo : 0 < P.lo) (hlt : P.lo < P.hi) {m : ℕ}
    {f g : ℝ × ℝ → ℝ} {Cf Cg : ℝ} (hf : CmLe P m f Cf) (hg : CmLe P m g Cg) :
    CmLe P m (fun q => f q - g q) (Cf + Cg) := by
  have hU := uniqueDiffOn_E hlo hlt
  refine ⟨hf.1.sub hg.1, fun k hk q hq => ?_⟩
  change ‖iteratedFDerivWithin ℝ k (f - g) (univ ×ˢ P.E) q‖ ≤ Cf + Cg
  rw [iteratedFDerivWithin_sub_apply ((hf.1 q hq).of_le (by norm_cast))
    ((hg.1 q hq).of_le (by norm_cast)) hU hq]
  exact (norm_sub_le _ _).trans (add_le_add (hf.2 k hk q hq) (hg.2 k hk q hq))

lemma CmLe_const_mul {P : Profile} (hlo : 0 < P.lo) (hlt : P.lo < P.hi) {m : ℕ}
    (c : ℝ) {f : ℝ × ℝ → ℝ} {Cf : ℝ} (hf : CmLe P m f Cf) :
    CmLe P m (fun q => c * f q) (|c| * Cf) := by
  have hU := uniqueDiffOn_E hlo hlt
  refine ⟨contDiffOn_const.mul hf.1, fun k hk q hq => ?_⟩
  change ‖iteratedFDerivWithin ℝ k (c • f) (univ ×ˢ P.E) q‖ ≤ |c| * Cf
  rw [iteratedFDerivWithin_const_smul_apply ((hf.1 q hq).of_le (by norm_cast)) hU hq,
    norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hf.2 k hk q hq) (abs_nonneg c)

lemma CmLe_mul {P : Profile} (hlo : 0 < P.lo) (hlt : P.lo < P.hi) {m : ℕ}
    {f g : ℝ × ℝ → ℝ} {Cf Cg : ℝ} (hCf : 0 ≤ Cf) (hCg : 0 ≤ Cg)
    (hf : CmLe P m f Cf) (hg : CmLe P m g Cg) :
    CmLe P m (fun q => f q * g q) (2 ^ m * Cf * Cg) := by
  have hU := uniqueDiffOn_E hlo hlt
  refine ⟨hf.1.mul hg.1, fun k hk q hq => ?_⟩
  have hle := norm_iteratedFDerivWithin_mul_le hf.1 hg.1 hU hq (by norm_cast : (k : WithTop ℕ∞) ≤ m)
  calc ‖iteratedFDerivWithin ℝ k (fun y => f y * g y) (univ ×ˢ P.E) q‖
      ≤ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) *
          ‖iteratedFDerivWithin ℝ i f (univ ×ˢ P.E) q‖ *
          ‖iteratedFDerivWithin ℝ (k - i) g (univ ×ˢ P.E) q‖ := hle
    _ ≤ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * Cf * Cg := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        exact mul_le_mul
          (mul_le_mul_of_nonneg_left (hf.2 i (hik.trans hk) q hq) (Nat.cast_nonneg _))
          (hg.2 (k - i) (by omega) q hq) (norm_nonneg _) (by positivity)
    _ = (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ)) * Cf * Cg := by
        rw [Finset.sum_mul, Finset.sum_mul]
    _ = (2 : ℝ) ^ k * Cf * Cg := by
        have hsum : (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ)) = 2 ^ k := by
          exact_mod_cast Nat.sum_range_choose k
        rw [hsum]
    _ ≤ (2 : ℝ) ^ m * Cf * Cg := by
        have hpow : (2 : ℝ) ^ k ≤ 2 ^ m := pow_le_pow_right₀ (by norm_num) hk
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpow hCf) hCg

lemma CmLe_sum {ι : Type*} {P : Profile} (hlo : 0 < P.lo) (hlt : P.lo < P.hi) {m : ℕ}
    (s : Finset ι) (f : ι → ℝ × ℝ → ℝ) (C : ι → ℝ)
    (hf : ∀ i ∈ s, CmLe P m (f i) (C i)) :
    CmLe P m (fun q => ∑ i ∈ s, f i q) (∑ i ∈ s, C i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact CmLe_zero m le_rfl
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact CmLe_add hlo hlt (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- `∂_x f` loses at most 1 derivative order and preserves the `C^m` bound. -/
lemma CmLe_deriv_x {P : Profile} (hlo : 0 < P.lo) (hlt : P.lo < P.hi) {m : ℕ}
    {f : ℝ × ℝ → ℝ} {C : ℝ} (hf : CmLe P (m + 1) f C) :
    CmLe P m (fun q => deriv (fun x => f (x, q.2)) q.1) C := by
  have hU := uniqueDiffOn_E hlo hlt
  have heq : ∀ q ∈ univ ×ˢ P.E, deriv (fun x => f (x, q.2)) q.1 =
      fderivWithin ℝ f (univ ×ˢ P.E) q (1, 0) := fun q hq => by
    have hfd : HasFDerivWithinAt f (fderivWithin ℝ f (univ ×ˢ P.E) q) (univ ×ˢ P.E) q :=
      ((hf.1.differentiableOn (by simp)) q hq).hasFDerivWithinAt
    have hline : HasDerivAt (fun x : ℝ => (x, q.2)) (1, 0) q.1 :=
      (hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2)
    have hmaps : MapsTo (fun x : ℝ => (x, q.2)) univ (univ ×ˢ P.E) := fun x _ => ⟨trivial, hq.2⟩
    have hcomp := (hfd.comp_hasDerivWithinAt q.1 hline.hasDerivWithinAt hmaps)
    rw [hasDerivWithinAt_univ] at hcomp
    exact hcomp.deriv
  let ev : ((ℝ × ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))
  have hev_norm : ‖ev‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun L => ?_
    calc ‖L (1, 0)‖ ≤ ‖L‖ * ‖((1 : ℝ), (0 : ℝ))‖ := L.le_opNorm _
      _ = ‖L‖ * 1 := by simp [Prod.norm_def]
      _ = 1 * ‖L‖ := by ring
  have hfd_cd : ContDiffOn ℝ m (fderivWithin ℝ f (univ ×ˢ P.E)) (univ ×ˢ P.E) :=
    hf.1.fderivWithin hU (by norm_cast)
  have hcomp_cd : ContDiffOn ℝ m (fun q => ev (fderivWithin ℝ f (univ ×ˢ P.E) q)) (univ ×ˢ P.E) :=
    ev.contDiff.comp_contDiffOn hfd_cd
  refine ⟨hcomp_cd.congr heq, fun k hk q hq => ?_⟩
  rw [iteratedFDerivWithin_congr heq hq k]
  have h1 := ev.iteratedFDerivWithin_comp_left (hfd_cd q hq) hU hq (i := k) (by norm_cast)
  rw [show (fun x => (fderivWithin ℝ f (univ ×ˢ P.E) x) (1, 0)) = ev ∘ fderivWithin ℝ f (univ ×ˢ P.E) from rfl, h1]
  have h2 := ev.norm_compContinuousMultilinearMap_le (iteratedFDerivWithin ℝ k (fderivWithin ℝ f (univ ×ˢ P.E)) (univ ×ˢ P.E) q)
  have h3 : ‖iteratedFDerivWithin ℝ k (fderivWithin ℝ f (univ ×ˢ P.E)) (univ ×ˢ P.E) q‖ =
      ‖iteratedFDerivWithin ℝ (k + 1) f (univ ×ˢ P.E) q‖ := by
    rw [iteratedFDerivWithin_succ_eq_comp_right hU hq, Function.comp_apply, LinearIsometryEquiv.norm_map]
  rw [h3] at h2
  calc ‖ev.compContinuousMultilinearMap _‖
      ≤ ‖ev‖ * ‖iteratedFDerivWithin ℝ (k + 1) f (univ ×ˢ P.E) q‖ := h2
    _ ≤ 1 * C := mul_le_mul hev_norm (hf.2 (k + 1) (by omega) q hq) (norm_nonneg _) zero_le_one
    _ = C := one_mul C

/-- 1D composition `C^m` bound on a closed strip `S = univ ×ˢ Icc a b` (`a < b`) when `g` is `C^m`
on an open interval `Ioo (-R') R'` containing `Icc (-R) R`. -/
lemma contDiffOn_comp_1d_bound {a b : ℝ} (hab : a < b) :
    ∀ m : ℕ, ∃ Ccomp : ℝ, 1 ≤ Ccomp ∧
      ∀ {R R' Mg Ms : ℝ} {g : ℝ → ℝ} {s : ℝ × ℝ → ℝ},
        0 < R → R < R' → 0 ≤ Mg → 0 ≤ Ms →
        ContDiffOn ℝ m g (Ioo (-R') R') →
        (∀ j ≤ m, ∀ t ∈ Icc (-R) R, |iteratedDeriv j g t| ≤ Mg) →
        ContDiffOn ℝ m s (univ ×ˢ Icc a b) →
        (∀ q ∈ univ ×ˢ Icc a b, s q ∈ Icc (-R) R) →
        (∀ k ≤ m, ∀ q ∈ univ ×ˢ Icc a b, ‖iteratedFDerivWithin ℝ k s (univ ×ˢ Icc a b) q‖ ≤ Ms) →
        ContDiffOn ℝ m (fun q => g (s q)) (univ ×ˢ Icc a b) ∧
        ∀ k ≤ m, ∀ q ∈ univ ×ˢ Icc a b,
          ‖iteratedFDerivWithin ℝ k (fun p => g (s p)) (univ ×ˢ Icc a b) q‖ ≤
            Ccomp * Mg * (1 + Ms) ^ m := by
  set S : Set (ℝ × ℝ) := univ ×ˢ Icc a b
  have hU : UniqueDiffOn ℝ S := uniqueDiffOn_strip hab
  intro m
  induction m with
  | zero =>
    refine ⟨1, le_rfl, fun {R R' Mg Ms g s} hR hRR' _ hMs hg hg_bd hs hs_maps _ => ?_⟩
    have hmaps' : MapsTo s S (Ioo (-R') R') := fun q hq =>
      ⟨by linarith [(hs_maps q hq).1], by linarith [(hs_maps q hq).2]⟩
    refine ⟨hg.comp hs hmaps', fun k hk q hq => ?_⟩
    have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
    subst hk0
    rw [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs, pow_zero, one_mul, mul_one]
    simpa using hg_bd 0 le_rfl (s q) (hs_maps q hq)
  | succ m ih =>
    obtain ⟨Cm, hCm1, hCm⟩ := ih
    refine ⟨2 ^ m * Cm, by have : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num); nlinarith,
      fun {R R' Mg Ms g s} hR hRR' hMg hMs hg hg_bd hs hs_maps hs_bd => ?_⟩
    have hmaps' : MapsTo s S (Ioo (-R') R') := fun q hq =>
      ⟨by linarith [(hs_maps q hq).1], by linarith [(hs_maps q hq).2]⟩
    have hcd : ContDiffOn ℝ (m + 1 : ℕ) (fun q => g (s q)) S := hg.comp hs hmaps'
    have hg'_cd : ContDiffOn ℝ m (deriv g) (Ioo (-R') R') := by
      have h1 : ContDiffOn ℝ (m + 1 : ℕ) g (Ioo (-R') R') := hg
      rw [show ((m + 1 : ℕ) : WithTop ℕ∞) = (m : WithTop ℕ∞) + 1 by norm_cast,
        contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo] at h1
      exact h1.2.2
    have hg'_bd : ∀ j ≤ m, ∀ t ∈ Icc (-R) R, |iteratedDeriv j (deriv g) t| ≤ Mg := fun j hj t ht => by
      rw [← iteratedDeriv_succ']
      exact hg_bd (j + 1) (by omega) t ht
    obtain ⟨hg's_cd, hg's_bd⟩ := hCm hR hRR' hMg hMs hg'_cd hg'_bd (hs.of_le (by norm_cast; omega))
      hs_maps (fun k hk q hq => hs_bd k (by omega) q hq)
    have hfd_eq : ∀ q ∈ S, fderivWithin ℝ (fun p => g (s p)) S q =
        deriv g (s q) • fderivWithin ℝ s S q := fun q hq => by
      have hg_at : HasDerivAt g (deriv g (s q)) (s q) :=
        ((hg.contDiffAt (isOpen_Ioo.mem_nhds (hmaps' hq))).differentiableAt (by simp)).hasDerivAt
      have hs_at : HasFDerivWithinAt s (fderivWithin ℝ s S q) S q :=
        ((hs.differentiableOn (by simp)) q hq).hasFDerivWithinAt
      have hcomp := hg_at.comp_hasFDerivWithinAt q hs_at
      exact hcomp.fderivWithin (hU q hq)
    refine ⟨hcd, fun k hk q hq => ?_⟩
    cases k with
    | zero =>
      rw [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs]
      have h0 : |g (s q)| ≤ Mg := by simpa using hg_bd 0 (Nat.zero_le _) (s q) (hs_maps q hq)
      have h1 : (1 : ℝ) ≤ (1 + Ms) ^ (m + 1) := one_le_pow₀ (by linarith)
      have h2 : (1 : ℝ) ≤ 2 ^ m * Cm := by
        have : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num); nlinarith
      calc |g (s q)| ≤ Mg := h0
        _ = 1 * Mg * 1 := by ring
        _ ≤ (2 ^ m * Cm) * Mg * (1 + Ms) ^ (m + 1) :=
            mul_le_mul (mul_le_mul_of_nonneg_right h2 hMg) h1 zero_le_one (by positivity)
    | succ j =>
      have hj : j ≤ m := by omega
      rw [iteratedFDerivWithin_succ_eq_comp_right hU hq, Function.comp_apply,
        LinearIsometryEquiv.norm_map, iteratedFDerivWithin_congr hfd_eq hq j]
      have hfs_cd : ContDiffOn ℝ m (fderivWithin ℝ s S) S := hs.fderivWithin hU (by norm_cast)
      have hle := norm_iteratedFDerivWithin_smul_le hg's_cd hfs_cd hU hq (by norm_cast : (j : WithTop ℕ∞) ≤ m)
      have hfs_bd : ∀ i ≤ m, ‖iteratedFDerivWithin ℝ i (fderivWithin ℝ s S) S q‖ ≤ Ms := fun i hi => by
        have h1 := hs_bd (i + 1) (by omega) q hq
        rw [iteratedFDerivWithin_succ_eq_comp_right hU hq, Function.comp_apply,
          LinearIsometryEquiv.norm_map] at h1
        exact h1
      calc ‖iteratedFDerivWithin ℝ j (fun p => deriv g (s p) • fderivWithin ℝ s S p) S q‖
          ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) *
              ‖iteratedFDerivWithin ℝ i (fun p => deriv g (s p)) S q‖ *
              ‖iteratedFDerivWithin ℝ (j - i) (fderivWithin ℝ s S) S q‖ := hle
        _ ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * (Cm * Mg * (1 + Ms) ^ m) * Ms := by
            refine Finset.sum_le_sum fun i hi => ?_
            have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            exact mul_le_mul
              (mul_le_mul_of_nonneg_left (hg's_bd i (hij.trans hj) q hq) (Nat.cast_nonneg _))
              (hfs_bd (j - i) (by omega)) (norm_nonneg _) (by positivity)
        _ = (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ)) * (Cm * Mg * (1 + Ms) ^ m) * Ms := by
            rw [Finset.sum_mul, Finset.sum_mul]
        _ = (2 : ℝ) ^ j * (Cm * Mg * (1 + Ms) ^ m) * Ms := by
            have hsum : (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ)) = 2 ^ j := by
              exact_mod_cast Nat.sum_range_choose j
            rw [hsum]
        _ ≤ (2 : ℝ) ^ m * (Cm * Mg * (1 + Ms) ^ m) * (1 + Ms) := by
            have hpow : (2 : ℝ) ^ j ≤ 2 ^ m := pow_le_pow_right₀ (by norm_num) hj
            exact mul_le_mul (mul_le_mul_of_nonneg_right hpow (by positivity))
              (by linarith) hMs (by positivity)
        _ = (2 ^ m * Cm) * Mg * (1 + Ms) ^ (m + 1) := by rw [pow_succ]; ring

/-- If `|∑_{k=1}^n c_k r^k| ≤ M r^{n+1}` for all `r ∈ (0, r₀]`, then `c_k = 0` for all `1 ≤ k ≤ n`. -/
lemma poly_coeffs_eq_zero_of_bigO {n : ℕ} {c : ℕ → ℝ} {r₀ M : ℝ} (hr₀ : 0 < r₀)
    (h : ∀ r : ℝ, 0 < r → r ≤ r₀ → |∑ k ∈ Finset.Icc 1 n, c k * r ^ k| ≤ M * r ^ (n + 1)) :
    ∀ k ∈ Finset.Icc 1 n, c k = 0 := by
  intro k hk
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  have hkn : k ≤ n := (Finset.mem_Icc.mp hk).2
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_contra hne
    have hpos : 0 < |c k| := abs_pos.mpr hne
    -- Split sum into `< k`, `= k`, `> k`; terms `< k` vanish by IH
    have hsplit : ∀ r : ℝ, 0 < r →
        ∑ j ∈ Finset.Icc 1 n, c j * r ^ j =
          c k * r ^ k + ∑ j ∈ Finset.Icc (k + 1) n, c j * r ^ j := fun r _ => by
      have h1 : Finset.Icc 1 n = (Finset.Icc 1 (k - 1) ∪ {k}) ∪ Finset.Icc (k + 1) n := by
        ext j; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_singleton]; omega
      have hd1 : Disjoint (Finset.Icc 1 (k - 1)) {k} := by
        simp only [Finset.disjoint_singleton_right, Finset.mem_Icc]; omega
      have hd2 : Disjoint (Finset.Icc 1 (k - 1) ∪ {k}) (Finset.Icc (k + 1) n) := by
        rw [Finset.disjoint_left]; intro j hj1 hj2
        simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_singleton] at hj1 hj2; omega
      rw [h1, Finset.sum_union hd2, Finset.sum_union hd1, Finset.sum_singleton]
      have h0 : ∑ j ∈ Finset.Icc 1 (k - 1), c j * r ^ j = 0 :=
        Finset.sum_eq_zero fun j hj => by
          have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
          have hjk : j < k := by have := (Finset.mem_Icc.mp hj).2; omega
          rw [ih j hjk (Finset.mem_Icc.mpr ⟨hj1, by omega⟩) hj1 (by omega), zero_mul]
      rw [h0, zero_add]
    set S : ℝ := (∑ j ∈ Finset.Icc (k + 1) n, |c j|) + max M 0 + 1
    have hS : 0 < S := by
      have h1 : 0 ≤ ∑ j ∈ Finset.Icc (k + 1) n, |c j| := Finset.sum_nonneg fun _ _ => abs_nonneg _
      have h2 : 0 ≤ max M 0 := le_max_right _ _
      linarith
    set r : ℝ := min (min r₀ 1) (|c k| / (2 * S))
    have hr_pos : 0 < r := lt_min (lt_min hr₀ zero_lt_one) (by positivity)
    have hr_le : r ≤ r₀ := (min_le_left _ _).trans (min_le_left _ _)
    have hr_le1 : r ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
    have hr_small : r ≤ |c k| / (2 * S) := min_le_right _ _
    have hbd := h r hr_pos hr_le
    rw [hsplit r hr_pos] at hbd
    have htail : |∑ j ∈ Finset.Icc (k + 1) n, c j * r ^ j| ≤
        (∑ j ∈ Finset.Icc (k + 1) n, |c j|) * r ^ (k + 1) := by
      calc |∑ j ∈ Finset.Icc (k + 1) n, c j * r ^ j|
          ≤ ∑ j ∈ Finset.Icc (k + 1) n, |c j * r ^ j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j ∈ Finset.Icc (k + 1) n, |c j| * r ^ (k + 1) := by
            refine Finset.sum_le_sum fun j hj => ?_
            rw [abs_mul, abs_of_nonneg (pow_nonneg hr_pos.le _)]
            have hj1 : k + 1 ≤ j := (Finset.mem_Icc.mp hj).1
            exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr_pos.le hr_le1 hj1) (abs_nonneg _)
        _ = (∑ j ∈ Finset.Icc (k + 1) n, |c j|) * r ^ (k + 1) := (Finset.sum_mul _ _ _).symm
    have hM_le : M * r ^ (n + 1) ≤ max M 0 * r ^ (k + 1) := by
      have hpow : r ^ (n + 1) ≤ r ^ (k + 1) := pow_le_pow_of_le_one hr_pos.le hr_le1 (by omega)
      calc M * r ^ (n + 1) ≤ max M 0 * r ^ (n + 1) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hr_pos.le _)
        _ ≤ max M 0 * r ^ (k + 1) := mul_le_mul_of_nonneg_left hpow (le_max_right _ _)
    have hck_le : |c k| * r ^ k ≤ S * r ^ (k + 1) := by
      have h1 : |c k * r ^ k| ≤ |c k * r ^ k + ∑ j ∈ Finset.Icc (k + 1) n, c j * r ^ j| +
          |∑ j ∈ Finset.Icc (k + 1) n, c j * r ^ j| := by
        have htri := abs_add_le (c k * r ^ k + ∑ j ∈ Finset.Icc (k + 1) n, c j * r ^ j)
          (-(∑ j ∈ Finset.Icc (k + 1) n, c j * r ^ j))
        simpa [add_neg_cancel_right, abs_neg] using htri
      rw [abs_mul, abs_of_nonneg (pow_nonneg hr_pos.le _)] at h1
      have h2 : |c k| * r ^ k ≤ (max M 0 + ∑ j ∈ Finset.Icc (k + 1) n, |c j|) * r ^ (k + 1) := by
        linarith
      have h3 : (max M 0 + ∑ j ∈ Finset.Icc (k + 1) n, |c j|) ≤ S := by dsimp only [S]; linarith
      exact h2.trans (mul_le_mul_of_nonneg_right h3 (pow_nonneg hr_pos.le _))
    rw [pow_succ, ← mul_assoc] at hck_le
    have hck_r : |c k| ≤ S * r := by
      have hpow_pos : 0 < r ^ k := pow_pos hr_pos k
      nlinarith
    have hSr : S * r ≤ |c k| / 2 := by
      calc S * r ≤ S * (|c k| / (2 * S)) := mul_le_mul_of_nonneg_left hr_small hS.le
        _ = |c k| / 2 := by field_simp [hS.ne']
    linarith

end SQG.WaveTaylor
