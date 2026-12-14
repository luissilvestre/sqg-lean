/-
Canonical infinite-mode high-frequency solver `earlyHighSol` (`R = 0`) for Lemma 10.1 (`SQG.earlyall`):
- Section 1: Exact reflection operators `l2eNegCLM`, `h1dNegCLM`, `galReflCLM` and commutation with
  `galSynth`, `galProj`, `galFlatOp`, `dxRaw`.
- Section 2: Canonical finite-`K` Galerkin solution `galHighSolOf` (at `R = 0`), order compatibility
  `galInclCLM`, linearity, and reflection covariance.
- Section 3: Direct `K → ∞` Cauchy convergence (`O(N / K₁)` in `H^{r-2}`), canonical `earlyHighSol`,
  `WHmLe` bounds at BOTH `m - 1` and `m`, exact projected `MildSol`, and `HmContOn (m - 1)` via
  Steklov vertical smoothing + horizontal truncation.

All proofs here are 100% unconditional (`[propext, Classical.choice, Quot.sound]`, zero `sorry`).
-/
import Sqg.Strip.Cyl.EarlyAllHigh

set_option maxSynthPendingDepth 3

open Real Set MeasureTheory Filter
open scoped ContDiff Topology ENNReal BigOperators Classical

noncomputable section

namespace SQG.Cyl

open SQG SQG.PassageAux

/-! ### Section 1: Exact Reflection Operators on `L2E`, `H1D`, and `GalH` -/

/-- Simultaneous reflection `(x, y) ↦ -f (-x, -y)` (defeq to `NonlinClose.reflFn`). -/
def reflFnRaw (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := -f (-p)

lemma perXRaw_reflFnRaw {N : ℝ} {f : ℝ × ℝ → ℝ} (hf : PerXRaw N f) : PerXRaw N (reflFnRaw f) := by
  rintro ⟨x, y⟩
  simp only [reflFnRaw, Prod.neg_mk]
  have hper := hf (-x - 2 * π * N, -y)
  have h1 : -(x + 2 * π * N) = -x - 2 * π * N := by ring
  have h2 : (-x - 2 * π * N) + 2 * π * N = -x := by ring
  dsimp only at hper
  rw [h2] at hper
  rw [h1, hper]

lemma continuousOn_reflFnRaw {lo hi : ℝ} {f : ℝ × ℝ → ℝ}
    (hf : ContinuousOn f (univ ×ˢ symE lo hi)) :
    ContinuousOn (reflFnRaw f) (univ ×ˢ symE lo hi) := by
  refine (hf.comp continuous_neg.continuousOn ?_).neg
  intro q hq
  exact ⟨mem_univ _, by simpa [symE] using hq.2⟩

lemma dxRaw_reflFnRaw (f : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    dxRaw (reflFnRaw f) q = dxRaw f (-q) := by
  rcases q with ⟨x, y⟩
  unfold dxRaw reflFnRaw
  simp only [Prod.neg_mk]
  have hfun : (fun t : ℝ => -f (-t, -y)) = fun t => -(fun s => f (s, -y)) (-t) := rfl
  rw [hfun]
  by_cases hd : DifferentiableAt ℝ (fun s => f (s, -y)) (-x)
  · have hneg := (hd.hasDerivAt.comp x (hasDerivAt_neg x)).neg
    have h1 : HasDerivAt (fun t : ℝ => -(fun s => f (s, -y)) (-t)) (deriv (fun s => f (s, -y)) (-x)) x := by
      have h2 : HasDerivAt (fun t : ℝ => -(fun s => f (s, -y)) (-t)) (-(deriv (fun s => f (s, -y)) (-x) * -1)) x := hneg
      exact h2.congr_deriv (by ring)
    exact h1.deriv
  · have hnd : ¬DifferentiableAt ℝ (fun t : ℝ => -(fun s => f (s, -y)) (-t)) x := by
      intro hd'
      have hd'' : DifferentiableAt ℝ (fun t : ℝ => -(fun s => f (s, -y)) (-t)) (-(-x)) := by simpa using hd'
      have hcomp := (hd''.neg.comp (-x) (hasDerivAt_neg (-x)).differentiableAt)
      have hfn : (fun s : ℝ => -(-(fun u => f (u, -y)) (-(-s)))) = fun s => f (s, -y) := by
        funext s; simp
      change DifferentiableAt ℝ (fun s => -(-(fun u => f (u, -y)) (-(-s)))) (-x) at hcomp
      rw [hfn] at hcomp
      exact hd hcomp
    rw [deriv_zero_of_not_differentiableAt hd, deriv_zero_of_not_differentiableAt hnd]

lemma symE_neg_mem {lo hi y : ℝ} (hy : y ∈ symE lo hi) : -y ∈ symE lo hi := by
  simpa [symE] using hy

lemma measurePreserving_neg_symE {lo hi : ℝ} :
    MeasurePreserving Neg.neg (volume.restrict (symE lo hi)) (volume.restrict (symE lo hi)) := by
  have hmp0 : MeasurePreserving (fun y : ℝ => -y) volume volume := Measure.measurePreserving_neg volume
  have hpre : (fun y : ℝ => -y) ⁻¹' symE lo hi = symE lo hi := by ext y; simp [symE]
  have hres := hmp0.restrict_preimage_emb (MeasurableEquiv.neg ℝ).measurableEmbedding (symE lo hi)
  rwa [hpre] at hres

private lemma cylReflRawEquiv_mp {N lo hi : ℝ} :
    MeasurePreserving ((MeasurableEquiv.subLeft (2 * π * N)).prodCongr (MeasurableEquiv.neg ℝ))
      (cylMeas N lo hi) (cylMeas N lo hi) := by
  have hmp_x : MeasurePreserving (fun x : ℝ => 2 * π * N - x)
      (volume.restrict (Ioc 0 (2 * π * N))) (volume.restrict (Ioc 0 (2 * π * N))) := by
    have hmp0 : MeasurePreserving (fun x : ℝ => 2 * π * N - x) volume volume :=
      Measure.measurePreserving_sub_left volume (2 * π * N)
    have hpre : (fun x : ℝ => 2 * π * N - x) ⁻¹' Ioo 0 (2 * π * N) = Ioo 0 (2 * π * N) := by
      ext x; simp only [mem_preimage, mem_Ioo]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
    have hres := hmp0.restrict_preimage_emb (MeasurableEquiv.subLeft (2 * π * N)).measurableEmbedding
      (Ioo 0 (2 * π * N))
    rw [hpre] at hres
    rwa [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
  exact hmp_x.prod (measurePreserving_neg_symE (lo := lo) (hi := hi))

private lemma fderiv_comp_neg_raw {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (g : E → F) (z : E) :
    fderiv ℝ (fun w => g (-w)) z = -(fderiv ℝ g (-z)) := by
  by_cases hd : DifferentiableAt ℝ g (-z)
  · have hcomp : HasFDerivAt (fun w => g (-w)) ((fderiv ℝ g (-z)).comp (-ContinuousLinearMap.id ℝ E)) z :=
      hd.hasFDerivAt.comp z (hasFDerivAt_id z).neg
    rw [hcomp.fderiv]; ext v; simp
  · have hnd : ¬DifferentiableAt ℝ (fun w => g (-w)) z := by
      intro hd'
      have h1 : DifferentiableAt ℝ (fun w => (fun u => g (-u)) (-w)) (-z) :=
        (by simpa using hd' : DifferentiableAt ℝ (fun w => g (-w)) (-(-z))).comp (-z)
          (hasFDerivAt_id (-z)).neg.differentiableAt
      have hfn : (fun w => (fun u => g (-u)) (-w)) = g := funext fun w => by simp
      rw [hfn] at h1; exact hd h1
    rw [fderiv_zero_of_not_differentiableAt hd, fderiv_zero_of_not_differentiableAt hnd, neg_zero]

private lemma iteratedFDeriv_comp_neg_raw {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {g : E → F} (hg : ContDiff ℝ ∞ g) :
    ∀ (k : ℕ) (z : E) (v : Fin k → E),
      iteratedFDeriv ℝ k (fun w => g (-w)) z v = (-1 : ℝ) ^ k • iteratedFDeriv ℝ k g (-z) v := by
  intro k
  induction k with
  | zero => intro z v; simp [iteratedFDeriv_zero_apply]
  | succ k ih =>
    intro z v
    rw [iteratedFDeriv_succ_apply_left, iteratedFDeriv_succ_apply_left]
    have hfun : iteratedFDeriv ℝ k (fun w => g (-w)) =
        fun w => (-1 : ℝ) ^ k • iteratedFDeriv ℝ k g (-w) := by ext w u; exact ih w u
    rw [hfun]
    have hdiff : DifferentiableAt ℝ (fun w => iteratedFDeriv ℝ k g (-w)) z := by
      have h1 : ContDiff ℝ (1 : WithTop ℕ∞) (iteratedFDeriv ℝ k g) := hg.iteratedFDeriv_right (by simp)
      exact (h1.differentiable one_ne_zero (-z)).comp z (hasFDerivAt_id z).neg.differentiableAt
    change ((fderiv ℝ (((-1 : ℝ) ^ k) • fun w => iteratedFDeriv ℝ k g (-w)) z) (v 0)) (Fin.tail v) = _
    rw [fderiv_const_smul hdiff, fderiv_comp_neg_raw]
    simp only [smul_apply, neg_apply, pow_succ', neg_one_mul, neg_smul, smul_neg]

lemma hmLeRaw_reflFnRaw {N lo hi : ℝ} {m : ℕ} {f : ℝ × ℝ → ℝ} {A : ℝ}
    (hper : PerXRaw N f) (hf : HmLeRaw N lo hi m f A) :
    HmLeRaw N lo hi m (reflFnRaw f) A := by
  set e := (MeasurableEquiv.subLeft (2 * π * N)).prodCongr (MeasurableEquiv.neg ℝ)
  have hmp := cylReflRawEquiv_mp (N := N) (lo := lo) (hi := hi)
  have hper_e : ∀ (g : ℝ × ℝ → ℝ), PerXRaw N g → (fun q => g (-q)) = g ∘ e := fun g hg =>
    funext fun q => by
      change g (-q) = g (2 * π * N - q.1, -q.2)
      have h1 : 2 * π * N - q.1 = -q.1 + 2 * π * N := by ring
      rw [h1]; exact (hg (-q)).symm
  have hint_neg : ∀ (g : ℝ × ℝ → ℝ), PerXRaw N g →
      (∫ q, g (-q) ∂(cylMeas N lo hi)) = ∫ q, g q ∂(cylMeas N lo hi) := fun g hg => by
    rw [hper_e g hg]; exact hmp.integral_comp' g
  have hint_rf : Integrable (reflFnRaw f) (cylMeas N lo hi) := by
    have h1 : Integrable (fun q => f (-q)) (cylMeas N lo hi) := by
      rw [hper_e f hper]; exact (hmp.integrable_comp_emb e.measurableEmbedding).2 hf.1
    exact h1.neg
  have htest_rf : ∀ {ψ : ℝ × ℝ → ℝ}, IsCylTest N lo hi ψ → IsCylTest N lo hi (reflFnRaw ψ) := by
    rintro ψ ⟨hcd, hperψ, δ, hδ, hzero⟩
    refine ⟨(hcd.comp contDiff_neg).neg, perXRaw_reflFnRaw hperψ, δ, hδ, fun q hq => ?_⟩
    simp only [reflFnRaw]
    have hq' : |(-q).2| ≤ lo + δ ∨ hi - δ ≤ |(-q).2| := by simpa using hq
    rw [hzero (-q) hq', neg_zero]
  have hdxy_rf : ∀ (i j : ℕ) {ψ : ℝ × ℝ → ℝ}, ContDiff ℝ ∞ ψ → ∀ q,
      dxyRaw i j (reflFnRaw ψ) q = -((-1 : ℝ) ^ (i + j) * dxyRaw i j ψ (-q)) := fun i j ψ hψ q => by
    unfold dxyRaw reflFnRaw
    change iteratedFDeriv ℝ (i + j) (-(fun p => ψ (-p))) q _ = _
    rw [iteratedFDeriv_neg_apply, neg_apply, iteratedFDeriv_comp_neg_raw hψ (i + j) q]
    simp only [smul_eq_mul]
  have hweak_le : ∀ i j : ℕ, weakL2Raw N lo hi i j (reflFnRaw f) ≤ weakL2Raw N lo hi i j f := by
    intro i j
    unfold weakL2Raw
    refine iSup_le fun ⟨ψ, hψ, hψL2⟩ => ?_
    have hψ' : IsCylTest N lo hi (reflFnRaw ψ) := htest_rf hψ
    have hψ'L2 : ∫ q, (reflFnRaw ψ q) ^ 2 ∂(cylMeas N lo hi) ≤ 1 := by
      have hper2 : PerXRaw N (fun q => ψ q ^ 2) := fun q => by simp [hψ.2.1 q]
      have heq : (fun q => (reflFnRaw ψ q) ^ 2) = fun q => (fun p => ψ p ^ 2) (-q) :=
        funext fun q => by simp [reflFnRaw]
      rw [heq, hint_neg _ hper2]; exact hψL2
    have hper_dxy : PerXRaw N (dxyRaw i j (reflFnRaw ψ)) := fun q => by
      have hsh : (fun p : ℝ × ℝ => reflFnRaw ψ (p + (2 * π * N, 0))) = reflFnRaw ψ :=
        funext fun ⟨x, y⟩ => by
          change reflFnRaw ψ (x + 2 * π * N, y + 0) = reflFnRaw ψ (x, y)
          rw [add_zero]; exact hψ'.2.1 (x, y)
      unfold dxyRaw
      have h1 : iteratedFDeriv ℝ (i + j) (fun p : ℝ × ℝ => reflFnRaw ψ (p + (2 * π * N, 0))) q =
          iteratedFDeriv ℝ (i + j) (reflFnRaw ψ) (q + (2 * π * N, 0)) :=
        iteratedFDeriv_comp_add_right (i + j) (2 * π * N, (0 : ℝ)) q
      rw [hsh] at h1
      have hqadd : q + (2 * π * N, 0) = (q.1 + 2 * π * N, q.2) := Prod.ext rfl (add_zero _)
      rw [hqadd] at h1
      exact (congrFun (congrArg DFunLike.coe h1)
        (fun k : Fin (i + j) => if (k : ℕ) < i then ((1 : ℝ), (0 : ℝ)) else ((0 : ℝ), (1 : ℝ)))).symm
    have hper_prod : PerXRaw N (fun q => f q * dxyRaw i j (reflFnRaw ψ) q) :=
      fun q => by simp [hper q, hper_dxy q]
    have hint_eq : |∫ q, reflFnRaw f q * dxyRaw i j ψ q ∂(cylMeas N lo hi)| =
        |∫ q, f q * dxyRaw i j (reflFnRaw ψ) q ∂(cylMeas N lo hi)| := by
      have hfn : (fun q => reflFnRaw f q * dxyRaw i j ψ q) =
          fun q => (-1 : ℝ) ^ (i + j) * ((fun p => f p * dxyRaw i j (reflFnRaw ψ) p) (-q)) := by
        funext q
        have h1 := hdxy_rf i j hψ'.1 q
        have hr2 : reflFnRaw (reflFnRaw ψ) = ψ := funext fun p => by simp [reflFnRaw]
        rw [hr2] at h1
        simp only [reflFnRaw]
        calc -f (-q) * dxyRaw i j ψ q
            = -f (-q) * (-((-1 : ℝ) ^ (i + j) * dxyRaw i j (reflFnRaw ψ) (-q))) := by rw [h1]
          _ = (-1 : ℝ) ^ (i + j) * (f (-q) * dxyRaw i j (reflFnRaw ψ) (-q)) := by ring
      rw [hfn, integral_const_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        hint_neg _ hper_prod]
    rw [hint_eq]
    exact le_iSup (fun t : {ψ : ℝ × ℝ → ℝ // IsCylTest N lo hi ψ ∧ ∫ q, (ψ q) ^ 2 ∂(cylMeas N lo hi) ≤ 1} =>
      ENNReal.ofReal |∫ q, f q * dxyRaw i j t.1 q ∂(cylMeas N lo hi)|) ⟨reflFnRaw ψ, hψ', hψ'L2⟩
  refine ⟨hint_rf, ?_⟩
  have hsq_le : hmSqRaw N lo hi m m (reflFnRaw f) ≤ hmSqRaw N lo hi m m f := by
    unfold hmSqRaw
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    rw [sq, sq]; exact mul_le_mul' (hweak_le i j) (hweak_le i j)
  exact hsq_le.trans hf.2

private lemma l2eNeg_memLp {lo hi : ℝ} (u : L2E lo hi) :
    MemLp (fun y : ℝ => (u : ℝ → ℝ) (-y)) 2 (volume.restrict (symE lo hi)) :=
  (Lp.memLp u).comp_measurePreserving measurePreserving_neg_symE

private lemma l2eNeg_norm_eq {lo hi : ℝ} (u : L2E lo hi) :
    ‖(l2eNeg_memLp u).toLp (fun y => (u : ℝ → ℝ) (-y))‖ = ‖u‖ := by
  have hsq : ‖(l2eNeg_memLp u).toLp (fun y => (u : ℝ → ℝ) (-y))‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, L2.inner_def (𝕜 := ℝ), L2.inner_def (𝕜 := ℝ)]
    have h1 : (∫ y in symE lo hi, inner ℝ (((l2eNeg_memLp u).toLp (fun t => (u : ℝ → ℝ) (-t)) : ℝ → ℝ) y)
          (((l2eNeg_memLp u).toLp (fun t => (u : ℝ → ℝ) (-t)) : ℝ → ℝ) y)) =
        ∫ y in symE lo hi, inner ℝ ((u : ℝ → ℝ) (-y)) ((u : ℝ → ℝ) (-y)) := by
      refine integral_congr_ae ?_
      filter_upwards [(l2eNeg_memLp u).coeFn_toLp] with y hy; rw [hy]
    rw [h1]
    exact measurePreserving_neg_symE.integral_comp (MeasurableEquiv.neg ℝ).measurableEmbedding
      (fun y => inner ℝ ((u : ℝ → ℝ) y) ((u : ℝ → ℝ) y))
  have h2 := congrArg Real.sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at h2

/-- Reflection CLM `u ↦ (y ↦ u (-y))` on `L2E lo hi` (exact isometry). -/
def l2eNegCLM (lo hi : ℝ) : L2E lo hi →L[ℝ] L2E lo hi :=
  LinearMap.mkContinuous
    { toFun := fun u => (l2eNeg_memLp u).toLp (fun y => (u : ℝ → ℝ) (-y))
      map_add' := fun u v => by
        have hadd : ∀ᵐ y ∂(volume.restrict (symE lo hi)), ((u + v : L2E lo hi) : ℝ → ℝ) (-y) =
            (u : ℝ → ℝ) (-y) + (v : ℝ → ℝ) (-y) :=
          measurePreserving_neg_symE.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_add u v)
        refine Lp.ext ?_
        filter_upwards [(l2eNeg_memLp (u + v)).coeFn_toLp,
          Lp.coeFn_add ((l2eNeg_memLp u).toLp _) ((l2eNeg_memLp v).toLp _),
          (l2eNeg_memLp u).coeFn_toLp, (l2eNeg_memLp v).coeFn_toLp, hadd] with y hy1 hy2 hy3 hy4 ha
        rw [hy1, hy2, Pi.add_apply, hy3, hy4, ha]
      map_smul' := fun c u => by
        have hsm : ∀ᵐ y ∂(volume.restrict (symE lo hi)), ((c • u : L2E lo hi) : ℝ → ℝ) (-y) =
            c * (u : ℝ → ℝ) (-y) := by
          have h1 := measurePreserving_neg_symE.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_smul c u)
          exact h1.mono fun y hy => by simpa [Pi.smul_apply, smul_eq_mul] using hy
        refine Lp.ext ?_
        filter_upwards [(l2eNeg_memLp (c • u)).coeFn_toLp,
          Lp.coeFn_smul c ((l2eNeg_memLp u).toLp _),
          (l2eNeg_memLp u).coeFn_toLp, hsm] with y hy1 hy2 hy3 hs
        simp only [RingHom.id_apply] at *
        rw [hy1, hy2, Pi.smul_apply, smul_eq_mul, hy3, hs] }
    1 fun u => by rw [one_mul]; exact (l2eNeg_norm_eq u).le

lemma l2eNegCLM_coeFn {lo hi : ℝ} (u : L2E lo hi) :
    ((l2eNegCLM lo hi u : L2E lo hi) : ℝ → ℝ) =ᵐ[volume.restrict (symE lo hi)] fun y => (u : ℝ → ℝ) (-y) :=
  (l2eNeg_memLp u).coeFn_toLp

/-- Reflection CLM `u ↦ (y ↦ u (-y))` on `H1D lo hi r`. -/
def h1dNegCLM (lo hi : ℝ) (r : ℕ) : H1D lo hi r →L[ℝ] H1D lo hi r :=
  (((((-1 : ℝ) ^ r) • l2eNegCLM lo hi).comp (ContinuousLinearMap.fst ℝ (L2E lo hi) (Fin r → ℝ × ℝ)))).prod
    (ContinuousLinearMap.pi fun k : Fin r =>
      (((((-1 : ℝ) ^ k.1) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        (((-1 : ℝ) ^ k.1) • ContinuousLinearMap.fst ℝ ℝ ℝ)).comp
        ((ContinuousLinearMap.proj k).comp (ContinuousLinearMap.snd ℝ (L2E lo hi) (Fin r → ℝ × ℝ)))))

/-- Exact derivative formula for `h1dNegCLM`:
`derivRep (h1dNegCLM u) j y = (-1)^j * derivRep u j (-y)` (a.e. for `j = r`, pointwise for `j < r`). -/
lemma h1dNegCLM_derivRep {lo hi : ℝ} (hlo : 0 < lo) (r : ℕ) (u : H1D lo hi r) :
    ∀ j ≤ r,
      (H1D.derivRep lo hi r (h1dNegCLM lo hi r u) j =ᵐ[volume.restrict (symE lo hi)]
        fun y => (-1 : ℝ) ^ j * H1D.derivRep lo hi r u j (-y)) ∧
      (j < r → ∀ y ∈ symE lo hi,
        H1D.derivRep lo hi r (h1dNegCLM lo hi r u) j y = (-1 : ℝ) ^ j * H1D.derivRep lo hi r u j (-y)) := by
  suffices hdown : ∀ d ≤ r,
      (H1D.derivRep lo hi r (h1dNegCLM lo hi r u) (r - d) =ᵐ[volume.restrict (symE lo hi)]
        fun y => (-1 : ℝ) ^ (r - d) * H1D.derivRep lo hi r u (r - d) (-y)) ∧
      (1 ≤ d → ∀ y ∈ symE lo hi,
        H1D.derivRep lo hi r (h1dNegCLM lo hi r u) (r - d) y = (-1 : ℝ) ^ (r - d) * H1D.derivRep lo hi r u (r - d) (-y)) by
    intro j hj
    have hd := hdown (r - j) (Nat.sub_le r j)
    rw [Nat.sub_sub_self hj] at hd
    exact ⟨hd.1, fun hlt => hd.2 (by omega)⟩
  intro d
  induction d with
  | zero =>
    intro _
    refine ⟨?_, fun h => by omega⟩
    simp only [Nat.sub_zero, H1D.derivRep_top]
    change (((((-1 : ℝ) ^ r) • l2eNegCLM lo hi u.1 : L2E lo hi) : ℝ → ℝ)) =ᵐ[volume.restrict (symE lo hi)] _
    filter_upwards [Lp.coeFn_smul ((-1 : ℝ) ^ r) (l2eNegCLM lo hi u.1), l2eNegCLM_coeFn u.1] with y h1 h2
    rw [h1, Pi.smul_apply, smul_eq_mul, h2]
  | succ d ih =>
    intro hd
    set j := r - (d + 1)
    have hj_lt : j < r := by omega
    have hj1 : j + 1 = r - d := by omega
    have ih' := ih (by omega)
    rw [← hj1] at ih'
    have hpt : ∀ y ∈ symE lo hi,
        H1D.derivRep lo hi r (h1dNegCLM lo hi r u) j y = (-1 : ℝ) ^ j * H1D.derivRep lo hi r u j (-y) := by
      intro y hy
      rw [H1D.derivRep_step lo hi r (h1dNegCLM lo hi r u) hj_lt, H1D.derivRep_step lo hi r u hj_lt]
      unfold H1D.antiderivStep
      have hbdry : (h1dNegCLM lo hi r u).2 ⟨j, hj_lt⟩ =
          ((-1 : ℝ) ^ j * (u.2 ⟨j, hj_lt⟩).2, (-1 : ℝ) ^ j * (u.2 ⟨j, hj_lt⟩).1) := by
        simp [h1dNegCLM]
      rw [hbdry]
      have hy_union := hy; rw [symE_eq_union hlo] at hy_union
      rcases hy_union with ⟨hy_lo, hy_hi⟩ | ⟨hy_lo, hy_hi⟩
      · have hy_neg : ¬(0 ≤ y) := by linarith
        have hny_pos : 0 ≤ -y := by linarith
        simp only [hy_neg, hny_pos, ↓reduceIte]
        rw [(intervalIntegral_congr_ae_symE hlo ih'.1 hy).2 (by linarith)]
        rw [intervalIntegral.integral_const_mul,
          intervalIntegral.integral_comp_neg (a := -lo) (b := y) (f := fun t => H1D.derivRep lo hi r u (j + 1) t)]
        rw [neg_neg, intervalIntegral.integral_symm lo (-y), pow_succ]; ring
      · have hy_pos : 0 ≤ y := by linarith
        have hny_neg : ¬(0 ≤ -y) := by linarith
        simp only [hy_pos, hny_neg, ↓reduceIte]
        rw [(intervalIntegral_congr_ae_symE hlo ih'.1 hy).1 hy_pos]
        rw [intervalIntegral.integral_const_mul,
          intervalIntegral.integral_comp_neg (a := lo) (b := y) (f := fun t => H1D.derivRep lo hi r u (j + 1) t)]
        rw [intervalIntegral.integral_symm (-lo) (-y), pow_succ]; ring
    refine ⟨?_, fun _ => hpt⟩
    filter_upwards [ae_restrict_mem (measurableSet_symE hlo)] with y hy
    exact hpt y hy

/-- Reflection CLM on `GalH lo hi N K r`: `(a_n, b_n) ↦ (-h1dNegCLM a_n, h1dNegCLM b_n)`. -/
def galReflCLM (lo hi : ℝ) (N K r : ℕ) : GalH lo hi N K r →L[ℝ] GalH lo hi N K r :=
  ContinuousLinearMap.pi fun n =>
    (((-h1dNegCLM lo hi r).comp (ContinuousLinearMap.fst ℝ _ _)).prod
      ((h1dNegCLM lo hi r).comp (ContinuousLinearMap.snd ℝ _ _))).comp
      (ContinuousLinearMap.proj n)

lemma galSynth_galReflCLM {lo hi : ℝ} (hlo : 0 < lo) {N K r : ℕ} (hr : 1 ≤ r)
    (U : GalH lo hi N K r) {q : ℝ × ℝ} (hq : q.2 ∈ symE lo hi) :
    galSynth N K r (galReflCLM lo hi N K r U) q = reflFnRaw (galSynth N K r U) q := by
  rcases q with ⟨x, y⟩
  have hny : -y ∈ symE lo hi := symE_neg_mem hq
  unfold galSynth reflFnRaw
  simp only [Prod.neg_mk, hq, hny, ↓reduceIte, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  have h1 : (galReflCLM lo hi N K r U n).1 = -(h1dNegCLM lo hi r (U n).1) := rfl
  have h2 : (galReflCLM lo hi N K r U n).2 = h1dNegCLM lo hi r (U n).2 := rfl
  rw [h1, h2]
  have ha : H1D.derivRep lo hi r (-(h1dNegCLM lo hi r (U n).1)) 0 y =
      -H1D.derivRep lo hi r (U n).1 0 (-y) := by
    have hsm := H1D.derivRep_smul_pt hlo r (-1 : ℝ) (h1dNegCLM lo hi r (U n).1) (r := 0) (by omega) hq
    rw [neg_one_smul] at hsm
    rw [hsm, (h1dNegCLM_derivRep hlo r (U n).1 0 (Nat.zero_le r)).2 (by omega) y hq]; simp
  have hb : H1D.derivRep lo hi r (h1dNegCLM lo hi r (U n).2) 0 y =
      H1D.derivRep lo hi r (U n).2 0 (-y) := by
    rw [(h1dNegCLM_derivRep hlo r (U n).2 0 (Nat.zero_le r)).2 (by omega) y hq]; simp
  rw [ha, hb]
  have harg : (n.1 : ℝ) * -x / N = -((n.1 : ℝ) * x / N) := by ring
  rw [harg, Real.cos_neg, Real.sin_neg]; ring

lemma galProj_reflFnRaw_per {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi)
    {N K r : ℕ} (hN : 1 ≤ N) (hr : 1 ≤ r) {f : ℝ × ℝ → ℝ} {A : ℝ} (hA : 0 ≤ A)
    (hper : PerXRaw (N : ℝ) f) (hf_cont : ContinuousOn f (univ ×ˢ symE lo hi))
    (hf_hm : HmLeRaw (N : ℝ) lo hi r f A) :
    galProj N K r (reflFnRaw f) = galReflCLM lo hi N K r (galProj N K r f) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  have hrf_cont := continuousOn_reflFnRaw hf_cont
  have hrf_hm := hmLeRaw_reflFnRaw hper hf_hm
  funext n
  have hn1 : 1 ≤ n.1 := (highFinset_pos hN n.2).1
  refine Prod.ext (H1D.eq_of_derivRep_zero_eq hlo hlt r fun y hy => ?_)
    (H1D.eq_of_derivRep_zero_eq hlo hlt r fun y hy => ?_)
  · -- Cosine mode: `cylModeC N (reflFnRaw f) n y = -cylModeC N f n (-y)`
    rw [(galProj_derivRep_zero hlo hlt hN hr hA hrf_cont hrf_hm n hy).1]
    have hsm := H1D.derivRep_smul_pt hlo r (-1 : ℝ) (h1dNegCLM lo hi r (galProj N K r f n).1) (r := 0) (by omega) hy
    rw [neg_one_smul] at hsm
    change cylModeC N (reflFnRaw f) n y = H1D.derivRep lo hi r (-(h1dNegCLM lo hi r (galProj N K r f n).1)) 0 y
    rw [hsm, (h1dNegCLM_derivRep hlo r _ 0 (Nat.zero_le r)).2 (by omega) y hy, pow_zero, one_mul,
      (galProj_derivRep_zero hlo hlt hN hr hA hf_cont hf_hm n (symE_neg_mem hy)).1]
    unfold cylModeC reflFnRaw
    simp only [Prod.neg_mk]
    have hrew : (fun x : ℝ => -f (-x, -y) * cos ((n.1 : ℝ) * x / N)) =
        fun x => -(f (2 * π * N - x, -y) * cos ((n.1 : ℝ) * (2 * π * N - x) / N)) := by
      funext x
      have hp1 : f (2 * π * N - x, -y) = f (-x, -y) := by
        rw [show 2 * π * N - x = -x + 2 * π * N by ring]; exact hper (-x, -y)
      have hc1 : cos ((n.1 : ℝ) * (2 * π * N - x) / N) = cos ((n.1 : ℝ) * x / N) := by
        have harg : (n.1 : ℝ) * (2 * π * N - x) / N = -((n.1 : ℝ) * x / N) + (n.1 : ℝ) * (2 * π) := by
          field_simp [hNpos.ne']; ring
        rw [harg, Real.cos_add_nat_mul_two_pi, Real.cos_neg]
      rw [hp1, hc1]; ring
    rw [hrew, intervalIntegral.integral_neg,
      intervalIntegral.integral_comp_sub_left (fun t => f (t, -y) * cos ((n.1 : ℝ) * t / N)) (2 * π * N),
      sub_self, sub_zero]; ring
  · -- Sine mode: `cylModeS N (reflFnRaw f) n y = cylModeS N f n (-y)`
    rw [(galProj_derivRep_zero hlo hlt hN hr hA hrf_cont hrf_hm n hy).2]
    change cylModeS N (reflFnRaw f) n y = H1D.derivRep lo hi r (h1dNegCLM lo hi r (galProj N K r f n).2) 0 y
    rw [(h1dNegCLM_derivRep hlo r _ 0 (Nat.zero_le r)).2 (by omega) y hy, pow_zero, one_mul,
      (galProj_derivRep_zero hlo hlt hN hr hA hf_cont hf_hm n (symE_neg_mem hy)).2]
    unfold cylModeS reflFnRaw
    simp only [Prod.neg_mk]
    have hrew : (fun x : ℝ => -f (-x, -y) * sin ((n.1 : ℝ) * x / N)) =
        fun x => f (2 * π * N - x, -y) * sin ((n.1 : ℝ) * (2 * π * N - x) / N) := by
      funext x
      have hp1 : f (2 * π * N - x, -y) = f (-x, -y) := by
        rw [show 2 * π * N - x = -x + 2 * π * N by ring]; exact hper (-x, -y)
      have hs1 : sin ((n.1 : ℝ) * (2 * π * N - x) / N) = -sin ((n.1 : ℝ) * x / N) := by
        have harg : (n.1 : ℝ) * (2 * π * N - x) / N = -((n.1 : ℝ) * x / N) + (n.1 : ℝ) * (2 * π) := by
          field_simp [hNpos.ne']; ring
        rw [harg, Real.sin_add_nat_mul_two_pi, Real.sin_neg]
      rw [hp1, hs1]; ring
    rw [hrew, intervalIntegral.integral_comp_sub_left (fun t => f (t, -y) * sin ((n.1 : ℝ) * t / N)) (2 * π * N),
      sub_self, sub_zero]

lemma galFlatOp_galReflCLM {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    {N K r : ℕ} (hN : 1 ≤ N) (hr : 1 ≤ r) {lam : ℝ} (hlam : 0 < lam) (B : ℝ)
    (U : GalH S.P.lo S.P.hi N K r) :
    galFlatOp hS N K r hN hlam B (galReflCLM S.P.lo S.P.hi N K r U) =
      galReflCLM S.P.lo S.P.hi N K r (galFlatOp hS N K r hN hlam B U) := by
  have hlo := hS.strip.lo_pos
  have hlt := hS.strip.lo_lt_hi
  have hp_cd := profileP_contDiff hS.strip
  have hp_z := profileP_zero_outside hS.strip
  have hp_odd : ∀ y : ℝ, S.P.p (-y) = -S.P.p y := fun y => by
    unfold Profile.p; rw [Real.sign_neg, hS.strip.φ_even]; ring
  -- Helper: `graphOpSingle (h1dNegCLM u) = -(h1dNegCLM (graphOpSingle u))` (since `UB` and `p` are odd, `gkerRaw` is even!)
  have hmode_neg : ∀ (κ : ℝ) (hκ : 0 < κ) (u : H1D S.P.lo S.P.hi r),
      graphOpSingle hS r hκ B (h1dNegCLM S.P.lo S.P.hi r u) =
        -(h1dNegCLM S.P.lo S.P.hi r (graphOpSingle hS r hκ B u)) := by
    intro κ hκ u
    refine H1D.eq_of_derivRep_zero_eq hlo hlt r fun y hy => ?_
    have hny : -y ∈ symE S.P.lo S.P.hi := symE_neg_mem hy
    have hLHS : H1D.derivRep S.P.lo S.P.hi r (graphOpSingle hS r hκ B (h1dNegCLM S.P.lo S.P.hi r u)) 0 y =
        S.UB B y * H1D.derivRep S.P.lo S.P.hi r (h1dNegCLM S.P.lo S.P.hi r u) 0 y -
        ∫ t in symE S.P.lo S.P.hi, gkerRaw κ (y - t) *
          (S.P.p t * H1D.derivRep S.P.lo S.P.hi r (h1dNegCLM S.P.lo S.P.hi r u) 0 t) := by
      have hsub_eq : graphOpSingle hS r hκ B (h1dNegCLM S.P.lo S.P.hi r u) =
          H1D.mulSmoothCLM hlo hlt r (S.UB B) (stripUB_contDiff hS B) (h1dNegCLM S.P.lo S.P.hi r u) +
          (-1 : ℝ) • gkerConvH1D hlo hlt r hκ S.P.p hp_cd (h1dNegCLM S.P.lo S.P.hi r u) := by
        rw [neg_one_smul, ← sub_eq_add_neg]; rfl
      rw [hsub_eq, H1D.derivRep_add_pt hlo hlt r _ _ (r := 0) (by omega) hy,
        H1D.derivRep_smul_pt hlo r (-1 : ℝ) _ (r := 0) (by omega) hy,
        (H1D.mulSmoothCLM_derivRep hlo hlt r (S.UB B) (stripUB_contDiff hS B) _ 0 (Nat.zero_le r)).2 (by omega) y hy,
        (gkerConvH1D_derivRep hlo hlt r hκ S.P.p hp_cd hp_z _ 0 (Nat.zero_le r)).2 (by omega) y hy,
        Finset.sum_range_one, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_zero, iteratedDeriv_zero,
        neg_one_mul, ← sub_eq_add_neg]
      congr 1
      refine setIntegral_congr_fun (measurableSet_symE hlo) fun t ht => ?_
      rw [(H1D.mulSmoothCLM_derivRep hlo hlt r S.P.p hp_cd _ 0 (Nat.zero_le r)).2 (by omega) t ht,
        Finset.sum_range_one, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_zero, iteratedDeriv_zero]
    have hRHS : H1D.derivRep S.P.lo S.P.hi r (-(h1dNegCLM S.P.lo S.P.hi r (graphOpSingle hS r hκ B u))) 0 y =
        -(S.UB B (-y) * H1D.derivRep S.P.lo S.P.hi r u 0 (-y) -
          ∫ t in symE S.P.lo S.P.hi, gkerRaw κ (-y - t) * (S.P.p t * H1D.derivRep S.P.lo S.P.hi r u 0 t)) := by
      have hsm := H1D.derivRep_smul_pt hlo r (-1 : ℝ) (h1dNegCLM S.P.lo S.P.hi r (graphOpSingle hS r hκ B u))
        (r := 0) (by omega) hy
      rw [neg_one_smul] at hsm
      rw [hsm, (h1dNegCLM_derivRep hlo r _ 0 (Nat.zero_le r)).2 (by omega) y hy, pow_zero, one_mul]
      have hsub_eq : graphOpSingle hS r hκ B u =
          H1D.mulSmoothCLM hlo hlt r (S.UB B) (stripUB_contDiff hS B) u +
          (-1 : ℝ) • gkerConvH1D hlo hlt r hκ S.P.p hp_cd u := by
        rw [neg_one_smul, ← sub_eq_add_neg]; rfl
      rw [hsub_eq, H1D.derivRep_add_pt hlo hlt r _ _ (r := 0) (by omega) hny,
        H1D.derivRep_smul_pt hlo r (-1 : ℝ) _ (r := 0) (by omega) hny,
        (H1D.mulSmoothCLM_derivRep hlo hlt r (S.UB B) (stripUB_contDiff hS B) _ 0 (Nat.zero_le r)).2 (by omega) (-y) hny,
        (gkerConvH1D_derivRep hlo hlt r hκ S.P.p hp_cd hp_z _ 0 (Nat.zero_le r)).2 (by omega) (-y) hny,
        Finset.sum_range_one, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_zero, iteratedDeriv_zero,
        neg_one_mul, neg_one_mul, ← sub_eq_add_neg]
      congr 2
      refine setIntegral_congr_fun (measurableSet_symE hlo) fun t ht => ?_
      rw [(H1D.mulSmoothCLM_derivRep hlo hlt r S.P.p hp_cd _ 0 (Nat.zero_le r)).2 (by omega) t ht,
        Finset.sum_range_one, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_zero, iteratedDeriv_zero]
    rw [hLHS, hRHS, (h1dNegCLM_derivRep hlo r u 0 (Nat.zero_le r)).2 (by omega) y hy, pow_zero, one_mul]
    have hUB : S.UB B (-y) = -S.UB B y := stripUB_odd hS B y
    have hint_eq : (∫ t in symE S.P.lo S.P.hi, gkerRaw κ (y - t) *
          (S.P.p t * H1D.derivRep S.P.lo S.P.hi r (h1dNegCLM S.P.lo S.P.hi r u) 0 t)) =
        -(∫ t in symE S.P.lo S.P.hi, gkerRaw κ (-y - t) * (S.P.p t * H1D.derivRep S.P.lo S.P.hi r u 0 t)) := by
      have hcongr : (∫ t in symE S.P.lo S.P.hi, gkerRaw κ (y - t) *
            (S.P.p t * H1D.derivRep S.P.lo S.P.hi r (h1dNegCLM S.P.lo S.P.hi r u) 0 t)) =
          ∫ t in symE S.P.lo S.P.hi, -(gkerRaw κ (-y - (-t)) * (S.P.p (-t) * H1D.derivRep S.P.lo S.P.hi r u 0 (-t))) := by
        refine setIntegral_congr_fun (measurableSet_symE hlo) fun t ht => ?_
        rw [(h1dNegCLM_derivRep hlo r u 0 (Nat.zero_le r)).2 (by omega) t ht, pow_zero, one_mul, hp_odd t]
        have hg : gkerRaw κ (-y - -t) = gkerRaw κ (y - t) := by
          rw [show -y - -t = -(y - t) by ring]; exact gkerRaw_neg κ (y - t)
        rw [hg]; ring
      rw [hcongr, integral_neg,
        measurePreserving_neg_symE.integral_comp (MeasurableEquiv.neg ℝ).measurableEmbedding
          (fun s => gkerRaw κ (-y - s) * (S.P.p s * H1D.derivRep S.P.lo S.P.hi r u 0 s))]
    rw [hUB, hint_eq]; ring
  funext n
  have hκ : 0 < lam * (n.1 : ℝ) / N := by have := (highFinset_pos hN n.2).1; positivity
  have h1 : (galFlatOp hS N K r hN hlam B (galReflCLM S.P.lo S.P.hi N K r U) n).1 =
      -(lam * (n.1 : ℝ) / N) • graphOpSingle hS r hκ B (h1dNegCLM S.P.lo S.P.hi r (U n).2) := by
    rw [galFlatOp_apply]; rfl
  have h2 : (galReflCLM S.P.lo S.P.hi N K r (galFlatOp hS N K r hN hlam B U) n).1 =
      -(h1dNegCLM S.P.lo S.P.hi r (-(lam * (n.1 : ℝ) / N) • graphOpSingle hS r hκ B (U n).2)) := rfl
  have h3 : (galFlatOp hS N K r hN hlam B (galReflCLM S.P.lo S.P.hi N K r U) n).2 =
      (lam * (n.1 : ℝ) / N) • graphOpSingle hS r hκ B (-(h1dNegCLM S.P.lo S.P.hi r (U n).1)) := by
    rw [galFlatOp_apply]; rfl
  have h4 : (galReflCLM S.P.lo S.P.hi N K r (galFlatOp hS N K r hN hlam B U) n).2 =
      h1dNegCLM S.P.lo S.P.hi r ((lam * (n.1 : ℝ) / N) • graphOpSingle hS r hκ B (U n).1) := rfl
  refine Prod.ext ?_ ?_
  · rw [h1, h2, hmode_neg _ hκ (U n).2, smul_neg, neg_smul, neg_neg, neg_smul,
      ContinuousLinearMap.map_neg, ContinuousLinearMap.map_smul, neg_neg]
  · rw [h3, h4, ContinuousLinearMap.map_neg, hmode_neg _ hκ (U n).1, neg_neg, ContinuousLinearMap.map_smul]

/-! ### Section 2: Canonical Finite-`K` Galerkin Solution `galHighSolOf` (`R = 0`) -/

/-- Canonical finite-`K` Galerkin mild solution (`R = 0`) on `Icc s₀ s_e` with `U(s₀) = 0`. -/
def galHighSolOf (ϱ : GevreyBump) {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    {N : ℕ} (K : ℕ) {r : ℕ} (hN : 1 ≤ N) (hr : 3 ≤ r) {s₀ s_e : ℝ} (hs : s₀ ≤ s_e)
    {lam B : ℝ → ℝ} (hlam_cont : ContinuousOn lam (Icc s₀ s_e))
    (hB_cont : ContinuousOn B (Icc s₀ s_e)) (hlam_pos : ∀ s ∈ Icc s₀ s_e, 0 < lam s)
    {ε : ℝ} {csm cr : ℝ → ℝ × ℝ → ℝ}
    (hpt : RawPertOK S.P.lo S.P.hi N r (Icc s₀ s_e) ε csm cr (fun _ _ _ => 0))
    {F : ℝ → ℝ × ℝ → ℝ} {AF : ℝ} (hAF : 0 ≤ AF)
    (hF_cont : ∀ s ∈ Icc s₀ s_e, ContinuousOn (F s) (univ ×ˢ S.P.E))
    (hF_hm : ∀ s ∈ Icc s₀ s_e, HmLeRaw (N : ℝ) S.P.lo S.P.hi r (F s) AF)
    (hF_meas : ∀ q : ℝ × ℝ, q.2 ∈ S.P.E → AEStronglyMeasurable (fun s => F s q) (volume.restrict (Icc s₀ s_e))) :
    C(Icc s₀ s_e, GalH S.P.lo S.P.hi N K r) :=
  (galHighSol_exists_unique ϱ hS (K := K) hN hr hs hlam_cont hB_cont hlam_pos hpt hAF hF_cont hF_hm hF_meas).choose

lemma galHighSolOf_zero (ϱ : GevreyBump) {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    {N : ℕ} (K : ℕ) {r : ℕ} (hN : 1 ≤ N) (hr : 3 ≤ r) {s₀ s_e : ℝ} (hs : s₀ ≤ s_e)
    {lam B : ℝ → ℝ} (hlam_cont : ContinuousOn lam (Icc s₀ s_e))
    (hB_cont : ContinuousOn B (Icc s₀ s_e)) (hlam_pos : ∀ s ∈ Icc s₀ s_e, 0 < lam s)
    {ε : ℝ} {csm cr : ℝ → ℝ × ℝ → ℝ}
    (hpt : RawPertOK S.P.lo S.P.hi N r (Icc s₀ s_e) ε csm cr (fun _ _ _ => 0))
    {F : ℝ → ℝ × ℝ → ℝ} {AF : ℝ} (hAF : 0 ≤ AF)
    (hF_cont : ∀ s ∈ Icc s₀ s_e, ContinuousOn (F s) (univ ×ˢ S.P.E))
    (hF_hm : ∀ s ∈ Icc s₀ s_e, HmLeRaw (N : ℝ) S.P.lo S.P.hi r (F s) AF)
    (hF_meas : ∀ q : ℝ × ℝ, q.2 ∈ S.P.E → AEStronglyMeasurable (fun s => F s q) (volume.restrict (Icc s₀ s_e))) :
    galHighSolOf ϱ hS K hN hr hs hlam_cont hB_cont hlam_pos hpt hAF hF_cont hF_hm hF_meas ⟨s₀, left_mem_Icc.2 hs⟩ = 0 :=
  (galHighSol_exists_unique ϱ hS (K := K) hN hr hs hlam_cont hB_cont hlam_pos hpt hAF hF_cont hF_hm hF_meas).choose_spec.1.1

lemma galHighSolOf_eq (ϱ : GevreyBump) {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    {N : ℕ} (K : ℕ) {r : ℕ} (hN : 1 ≤ N) (hr : 3 ≤ r) {s₀ s_e : ℝ} (hs : s₀ ≤ s_e)
    {lam B : ℝ → ℝ} (hlam_cont : ContinuousOn lam (Icc s₀ s_e))
    (hB_cont : ContinuousOn B (Icc s₀ s_e)) (hlam_pos : ∀ s ∈ Icc s₀ s_e, 0 < lam s)
    {ε : ℝ} {csm cr : ℝ → ℝ × ℝ → ℝ}
    (hpt : RawPertOK S.P.lo S.P.hi N r (Icc s₀ s_e) ε csm cr (fun _ _ _ => 0))
    {F : ℝ → ℝ × ℝ → ℝ} {AF : ℝ} (hAF : 0 ≤ AF)
    (hF_cont : ∀ s ∈ Icc s₀ s_e, ContinuousOn (F s) (univ ×ˢ S.P.E))
    (hF_hm : ∀ s ∈ Icc s₀ s_e, HmLeRaw (N : ℝ) S.P.lo S.P.hi r (F s) AF)
    (hF_meas : ∀ q : ℝ × ℝ, q.2 ∈ S.P.E → AEStronglyMeasurable (fun s => F s q) (volume.restrict (Icc s₀ s_e)))
    (t : Icc s₀ s_e) :
    galHighSolOf ϱ hS K hN hr hs hlam_cont hB_cont hlam_pos hpt hAF hF_cont hF_hm hF_meas t =
      ∫ τ in s₀..(t : ℝ),
        ((if h : 0 < lam τ then galFlatOp hS N K r hN h (B τ) else 0)
          (galHighSolOf ϱ hS K hN hr hs hlam_cont hB_cont hlam_pos hpt hAF hF_cont hF_hm hF_meas
            (Set.projIcc s₀ s_e hs τ)) +
         galProj N K r (fun q =>
           -((csm τ q + cr τ q) * dxRaw (galSynth N K r
             (galHighSolOf ϱ hS K hN hr hs hlam_cont hB_cont hlam_pos hpt hAF hF_cont hF_hm hF_meas
               (Set.projIcc s₀ s_e hs τ))) q)) +
         galProj N K r (F τ)) := by
  have h := (galHighSol_exists_unique ϱ hS (K := K) hN hr hs hlam_cont hB_cont hlam_pos hpt hAF hF_cont hF_hm hF_meas).choose_spec.1.2 t
  unfold galHighSolOf
  simpa only [add_zero] using h

lemma galHighSolOf_unique (ϱ : GevreyBump) {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    {N : ℕ} (K : ℕ) {r : ℕ} (hN : 1 ≤ N) (hr : 3 ≤ r) {s₀ s_e : ℝ} (hs : s₀ ≤ s_e)
    {lam B : ℝ → ℝ} (hlam_cont : ContinuousOn lam (Icc s₀ s_e))
    (hB_cont : ContinuousOn B (Icc s₀ s_e)) (hlam_pos : ∀ s ∈ Icc s₀ s_e, 0 < lam s)
    {ε : ℝ} {csm cr : ℝ → ℝ × ℝ → ℝ}
    (hpt : RawPertOK S.P.lo S.P.hi N r (Icc s₀ s_e) ε csm cr (fun _ _ _ => 0))
    {F : ℝ → ℝ × ℝ → ℝ} {AF : ℝ} (hAF : 0 ≤ AF)
    (hF_cont : ∀ s ∈ Icc s₀ s_e, ContinuousOn (F s) (univ ×ˢ S.P.E))
    (hF_hm : ∀ s ∈ Icc s₀ s_e, HmLeRaw (N : ℝ) S.P.lo S.P.hi r (F s) AF)
    (hF_meas : ∀ q : ℝ × ℝ, q.2 ∈ S.P.E → AEStronglyMeasurable (fun s => F s q) (volume.restrict (Icc s₀ s_e)))
    (V : C(Icc s₀ s_e, GalH S.P.lo S.P.hi N K r))
    (hV0 : V ⟨s₀, left_mem_Icc.2 hs⟩ = 0)
    (hV_eq : ∀ t : Icc s₀ s_e,
      V t = ∫ τ in s₀..(t : ℝ),
        ((if h : 0 < lam τ then galFlatOp hS N K r hN h (B τ) else 0) (V (Set.projIcc s₀ s_e hs τ)) +
         galProj N K r (fun q => -((csm τ q + cr τ q) * dxRaw (galSynth N K r (V (Set.projIcc s₀ s_e hs τ))) q)) +
         galProj N K r (F τ))) :
    V = galHighSolOf ϱ hS K hN hr hs hlam_cont hB_cont hlam_pos hpt hAF hF_cont hF_hm hF_meas :=
  (galHighSol_exists_unique ϱ hS (K := K) hN hr hs hlam_cont hB_cont hlam_pos hpt hAF hF_cont hF_hm hF_meas).choose_spec.2
    V ⟨hV0, fun t => by simpa only [add_zero] using hV_eq t⟩

/-- Clean order monotonicity for `RawPertOK` at `R = 0`. -/
lemma rawPertOK_zero_mono {lo hi : ℝ} {N r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) {I : Set ℝ} {ε : ℝ}
    {csm cr : ℝ → ℝ × ℝ → ℝ}
    (hpt : RawPertOK lo hi N r₂ I ε csm cr (fun _ _ _ => 0)) :
    RawPertOK lo hi N r₁ I ε csm cr (fun _ _ _ => 0) where
  ε_nn := hpt.ε_nn
  csm_per := hpt.csm_per
  csm_cd := fun s hs => (hpt.csm_cd s hs).of_le (by exact_mod_cast hr)
  csm_bd := fun s hs k hk q hq => hpt.csm_bd s hs k (hk.trans hr) q hq
  cr_per := hpt.cr_per
  cr_cont := hpt.cr_cont
  cr_hm := fun s hs => hmLeRaw_mono_order hr (hpt.cr_hm s hs)
  R_lin := fun _ _ _ _ _ _ _ => by simp
  R_bd := fun _ _ _ _ _ _ _ _ => by
    refine ⟨fun _ => rfl, continuousOn_const, ⟨integrable_zero _ _ _, ?_⟩⟩
    unfold hmSqRaw
    have hzero : ∀ i j, weakL2Raw (N : ℝ) lo hi i j (fun _ => 0) = 0 := fun i j => by
      unfold weakL2Raw; simp
    simp [hzero]
  meas := hpt.meas

/-- Reusable Bochner interval-integrability of the Galerkin RHS for any continuous curve `U`. -/
lemma galHighRHS_intervalIntegrable {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    {N K r : ℕ} (hN : 1 ≤ N) (hr : 3 ≤ r) {s₀ s_e : ℝ} (hs : s₀ ≤ s_e)
    {lam B : ℝ → ℝ} (hlam_cont : ContinuousOn lam (Icc s₀ s_e))
    (hB_cont : ContinuousOn B (Icc s₀ s_e)) (hlam_pos : ∀ s ∈ Icc s₀ s_e, 0 < lam s)
    {ε : ℝ} {csm cr : ℝ → ℝ × ℝ → ℝ}
    (hpt : RawPertOK S.P.lo S.P.hi N r (Icc s₀ s_e) ε csm cr (fun _ _ _ => 0))
    {F : ℝ → ℝ × ℝ → ℝ} {AF : ℝ} (hAF : 0 ≤ AF)
    (hF_cont : ∀ s ∈ Icc s₀ s_e, ContinuousOn (F s) (univ ×ˢ S.P.E))
    (hF_hm : ∀ s ∈ Icc s₀ s_e, HmLeRaw (N : ℝ) S.P.lo S.P.hi r (F s) AF)
    (hF_meas : ∀ q : ℝ × ℝ, q.2 ∈ S.P.E → AEStronglyMeasurable (fun s => F s q) (volume.restrict (Icc s₀ s_e)))
    (U : C(Icc s₀ s_e, GalH S.P.lo S.P.hi N K r)) (t : Icc s₀ s_e) :
    IntervalIntegrable (fun τ =>
      (if h : 0 < lam τ then galFlatOp hS N K r hN h (B τ) else 0) (U (Set.projIcc s₀ s_e hs τ)) +
      galProj N K r (fun q => -((csm τ q + cr τ q) * dxRaw (galSynth N K r (U (Set.projIcc s₀ s_e hs τ))) q)) +
      galProj N K r (F τ)) volume s₀ (t : ℝ) := by
  have hlo := hS.strip.lo_pos
  have hlt := hS.strip.lo_lt_hi
  obtain ⟨M_flat, hMf_nn, hMf_bd, hMf_sot⟩ := galFlatOp_norm_and_sot hS N K r hN hs hlam_cont hB_cont hlam_pos
  obtain ⟨Pop, M_P, hMp_nn, hMp_bd, hPop_eq, hPop_sot⟩ := exists_galPertOp hlo hlt hN hr measurableSet_Icc hpt
  obtain ⟨C_p, hCp_pos, hCp⟩ := exists_galProj_norm_bound hlo hlt (by omega : 1 ≤ r)
  obtain ⟨MU, hMU⟩ := (isCompact_Icc (a := s₀) (b := s_e)).exists_bound_of_continuousOn
    (U.continuous.comp continuous_projIcc).continuousOn
  set MU0 : ℝ := max MU 0
  let A_op : ℝ → (GalH S.P.lo S.P.hi N K r →L[ℝ] GalH S.P.lo S.P.hi N K r) :=
    fun τ => (if h : 0 < lam τ then galFlatOp hS N K r hN h (B τ) else 0) + Pop τ
  have hA_bd : ∀ τ ∈ Icc s₀ s_e, ‖A_op τ‖ ≤ M_flat + M_P := fun τ hτ =>
    (norm_add_le _ _).trans (add_le_add (hMf_bd τ hτ) (hMp_bd τ hτ))
  have hmeas_A : AEStronglyMeasurable (fun τ => A_op τ (U (Set.projIcc s₀ s_e hs τ))) (volume.restrict (Icc s₀ s_e)) :=
    aestronglyMeasurable_sot_apply hs (add_nonneg hMf_nn hMp_nn) A_op
      (fun v => (hMf_sot v).add (hPop_sot v)) hA_bd U
  have hmeas_F : AEStronglyMeasurable (fun τ => galProj N K r (F τ)) (volume.restrict (Icc s₀ s_e)) :=
    aestronglyMeasurable_galProj hlo hlt hN (by omega : 1 ≤ r) measurableSet_Icc
      (fun τ hτ => ⟨AF, hAF, hF_cont τ hτ, hF_hm τ hτ⟩) hF_meas
  have hae : (fun τ =>
      (if h : 0 < lam τ then galFlatOp hS N K r hN h (B τ) else 0) (U (Set.projIcc s₀ s_e hs τ)) +
      galProj N K r (fun q => -((csm τ q + cr τ q) * dxRaw (galSynth N K r (U (Set.projIcc s₀ s_e hs τ))) q)) +
      galProj N K r (F τ)) =ᵐ[volume.restrict (Icc s₀ s_e)]
      fun τ => A_op τ (U (Set.projIcc s₀ s_e hs τ)) + galProj N K r (F τ) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
    have hpeq := hPop_eq τ hτ (U (Set.projIcc s₀ s_e hs τ)); simp only [add_zero] at hpeq
    change ((if h : 0 < lam τ then galFlatOp hS N K r hN h (B τ) else 0) (U (Set.projIcc s₀ s_e hs τ)) +
      galProj N K r (fun q => -((csm τ q + cr τ q) * dxRaw (galSynth N K r (U (Set.projIcc s₀ s_e hs τ))) q))) +
      galProj N K r (F τ) =
      ((if h : 0 < lam τ then galFlatOp hS N K r hN h (B τ) else 0) (U (Set.projIcc s₀ s_e hs τ)) +
      Pop τ (U (Set.projIcc s₀ s_e hs τ))) + galProj N K r (F τ)
    rw [hpeq]
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le t.2.1]
  have hsub : Ioc s₀ (t : ℝ) ⊆ Icc s₀ s_e := fun τ hτ => ⟨hτ.1.le, hτ.2.trans t.2.2⟩
  refine (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := (M_flat + M_P) * MU0 + C_p * AF / √(π * N))).mono'
    (((hmeas_A.add hmeas_F).congr hae.symm).mono_measure (Measure.restrict_mono hsub le_rfl)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
  have hτE : τ ∈ Icc s₀ s_e := hsub hτ
  have hpeq := hPop_eq τ hτE (U (Set.projIcc s₀ s_e hs τ)); simp only [add_zero] at hpeq
  have heq : (if h : 0 < lam τ then galFlatOp hS N K r hN h (B τ) else 0) (U (Set.projIcc s₀ s_e hs τ)) +
      galProj N K r (fun q => -((csm τ q + cr τ q) * dxRaw (galSynth N K r (U (Set.projIcc s₀ s_e hs τ))) q)) +
      galProj N K r (F τ) = A_op τ (U (Set.projIcc s₀ s_e hs τ)) + galProj N K r (F τ) := by
    change ((if h : 0 < lam τ then galFlatOp hS N K r hN h (B τ) else 0) (U (Set.projIcc s₀ s_e hs τ)) +
      galProj N K r (fun q => -((csm τ q + cr τ q) * dxRaw (galSynth N K r (U (Set.projIcc s₀ s_e hs τ))) q))) +
      galProj N K r (F τ) =
      ((if h : 0 < lam τ then galFlatOp hS N K r hN h (B τ) else 0) (U (Set.projIcc s₀ s_e hs τ)) +
      Pop τ (U (Set.projIcc s₀ s_e hs τ))) + galProj N K r (F τ)
    rw [hpeq]
  rw [heq]
  refine (norm_add_le _ _).trans (add_le_add ?_ (hCp hN hAF (hF_cont τ hτE) (hF_hm τ hτE)))
  exact ((A_op τ).le_opNorm _).trans (mul_le_mul (hA_bd τ hτE)
    ((hMU τ hτE).trans (le_max_left MU 0)) (norm_nonneg _) (add_nonneg hMf_nn hMp_nn))

/-- Reusable transport regularity at order `r ≥ 3` for any `U : GalH lo hi N K r`. -/
lemma galTransport_hmLeRaw {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi)
    {N K r : ℕ} (hN : 1 ≤ N) (hr : 3 ≤ r) {I : Set ℝ} {ε : ℝ} {csm cr : ℝ → ℝ × ℝ → ℝ}
    (hpt : RawPertOK lo hi N r I ε csm cr (fun _ _ _ => 0))
    {τ : ℝ} (hτ : τ ∈ I) (U : GalH lo hi N K r) :
    ∃ A ≥ 0,
      PerXRaw (N : ℝ) (fun q => -((csm τ q + cr τ q) * dxRaw (galSynth N K r U) q)) ∧
      ContinuousOn (fun q => -((csm τ q + cr τ q) * dxRaw (galSynth N K r U) q)) (univ ×ˢ symE lo hi) ∧
      HmLeRaw (N : ℝ) lo hi r (fun q => -((csm τ q + cr τ q) * dxRaw (galSynth N K r U) q)) A := by
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.2 hN
  have hε0 := hpt.ε_nn
  obtain ⟨C_s, hCs_nn, hCs⟩ := exists_galSynth_hmLeRaw_bound hlo hlt (N := N) (K := K) hN (by omega : 1 ≤ r)
  obtain ⟨C_hm, hChm_pos, hmul_hm⟩ := hmLeRaw_mul_hm hlo hlt (m := r) hr
  set fx := galSynth N K r (galDxCLM N K r U)
  have hfx_eq : ∀ q : ℝ × ℝ, q.2 ∈ symE lo hi → dxRaw (galSynth N K r U) q = fx q :=
    fun q _ => dxRaw_galSynth hlo N K (by omega) U q
  have hfx_hm := hCs (galDxCLM N K r U)
  have hfx_cont : ContinuousOn fx (univ ×ˢ symE lo hi) := continuousOn_galSynth hlo hlt N K (by omega) _
  have hfx_per : PerXRaw (N : ℝ) fx := perXRaw_galSynth hN _
  have hmeas_eq : cylMeas (N : ℝ) lo hi = volume.restrict (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi) := by
    rw [cylMeas, Measure.prod_restrict, Measure.volume_eq_prod]
  have hfx_int : IntegrableOn fx (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi) volume := by
    show Integrable _ (volume.restrict _); rw [← hmeas_eq]; exact hfx_hm.1
  have hsm := hmLeRaw_mul_cm hN1 hlo hlt hε0 (mul_nonneg hCs_nn (norm_nonneg _))
    (hpt.csm_per τ hτ) (hpt.csm_cd τ hτ) (hpt.csm_bd τ hτ) hfx_int hfx_hm
  have hcr := hmul_hm N hN (cr τ) fx ε (C_s * ‖galDxCLM N K r U‖) hε0 (mul_nonneg hCs_nn (norm_nonneg _))
    (hpt.cr_per τ hτ) (hpt.cr_cont τ hτ) (hpt.cr_hm τ hτ) hfx_per hfx_cont hfx_hm
  have hsm_i : IntegrableOn (fun q => csm τ q * fx q) (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi) volume := by
    show Integrable _ (volume.restrict _); rw [← hmeas_eq]; exact hsm.1
  have hcr_i : IntegrableOn (fun q => cr τ q * fx q) (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi) volume := by
    show Integrable _ (volume.restrict _); rw [← hmeas_eq]; exact hcr.1
  have hprod := hmLeRaw_smul (-1 : ℝ) (by positivity)
    (hmLeRaw_add hlo (by positivity) (by positivity) hsm_i hcr_i hsm hcr)
  have hae : (fun q => -((csm τ q + cr τ q) * dxRaw (galSynth N K r U) q)) =ᵐ[cylMeas (N : ℝ) lo hi]
      fun q => (-1 : ℝ) * (csm τ q * fx q + cr τ q * fx q) := by
    have hmem : ∀ᵐ q ∂(cylMeas (N : ℝ) lo hi), q ∈ Ioc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi := by
      rw [hmeas_eq]; exact ae_restrict_mem (measurableSet_Ioc.prod (measurableSet_symE hlo))
    filter_upwards [hmem] with q hq; rw [hfx_eq q hq.2]; ring
  have hper_dx : PerXRaw (N : ℝ) (dxRaw (galSynth N K r U)) := fun ⟨x, y⟩ => by
    unfold dxRaw
    have hsh : (fun t : ℝ => galSynth N K r U (t + 2 * π * N, y)) = fun t => galSynth N K r U (t, y) :=
      funext fun t => perXRaw_galSynth hN U (t, y)
    have h1 := deriv_comp_add_const (f := fun t => galSynth N K r U (t, y)) (2 * π * N) x
    change deriv (fun t => galSynth N K r U (t + 2 * π * N, y)) x = deriv (fun t => galSynth N K r U (t, y)) (x + 2 * π * N) at h1
    rw [hsh] at h1; exact h1.symm
  refine ⟨|-1| * (((r + 1 : ℕ) : ℝ) *
      (((r + 1 : ℕ) : ℝ) * (2 : ℝ) ^ r * ε * (C_s * ‖galDxCLM N K r U‖) + C_hm * ε * (C_s * ‖galDxCLM N K r U‖))),
    by positivity, fun q => by dsimp only; rw [hpt.csm_per τ hτ q, hpt.cr_per τ hτ q, hper_dx q],
    (((hpt.csm_cd τ hτ).continuousOn.add (hpt.cr_cont τ hτ)).mul hfx_cont).neg.congr
      fun q hq => by rw [hfx_eq q hq.2]; rfl, ⟨hprod.1.congr hae.symm, ?_⟩⟩
  have hsq : hmSqRaw (N : ℝ) lo hi r r (fun q => -((csm τ q + cr τ q) * dxRaw (galSynth N K r U) q)) =
      hmSqRaw (N : ℝ) lo hi r r (fun q => (-1 : ℝ) * (csm τ q * fx q + cr τ q * fx q)) := by
    unfold hmSqRaw; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    congr 1; unfold weakL2Raw; refine iSup_congr fun ψ => ?_; congr 2
    refine integral_congr_ae ?_; filter_upwards [hae] with q hq; rw [hq]
  rw [hsq]; exact hprod.2

/-- Compatibility of `galHighSolOf` with `galInclCLM` across vertical regularity orders `3 ≤ r₁ ≤ r₂`. -/
lemma galHighSolOf_inclCLM (ϱ : GevreyBump) {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    {N : ℕ} (K : ℕ) {r₁ r₂ : ℕ} (hN : 1 ≤ N) (hr₁ : 3 ≤ r₁) (hr : r₁ ≤ r₂) {s₀ s_e : ℝ} (hs : s₀ ≤ s_e)
    {lam B : ℝ → ℝ} (hlam_cont : ContinuousOn lam (Icc s₀ s_e))
    (hB_cont : ContinuousOn B (Icc s₀ s_e)) (hlam_pos : ∀ s ∈ Icc s₀ s_e, 0 < lam s)
    {ε : ℝ} {csm cr : ℝ → ℝ × ℝ → ℝ}
    (hpt : RawPertOK S.P.lo S.P.hi N r₂ (Icc s₀ s_e) ε csm cr (fun _ _ _ => 0))
    {F : ℝ → ℝ × ℝ → ℝ} {AF : ℝ} (hAF : 0 ≤ AF)
    (hF_cont : ∀ s ∈ Icc s₀ s_e, ContinuousOn (F s) (univ ×ˢ S.P.E))
    (hF_hm : ∀ s ∈ Icc s₀ s_e, HmLeRaw (N : ℝ) S.P.lo S.P.hi r₂ (F s) AF)
    (hF_meas : ∀ q : ℝ × ℝ, q.2 ∈ S.P.E → AEStronglyMeasurable (fun s => F s q) (volume.restrict (Icc s₀ s_e)))
    (t : Icc s₀ s_e) :
    galInclCLM hS.strip.lo_pos hS.strip.lo_lt_hi N K hr
      (galHighSolOf ϱ hS K hN (by omega) hs hlam_cont hB_cont hlam_pos hpt hAF hF_cont hF_hm hF_meas t) =
    galHighSolOf ϱ hS K hN hr₁ hs hlam_cont hB_cont hlam_pos (rawPertOK_zero_mono hr hpt) hAF hF_cont
      (fun s hm => hmLeRaw_mono_order hr (hF_hm s hm)) hF_meas t := by
  have hlo := hS.strip.lo_pos
  have hlt := hS.strip.lo_lt_hi
  set U₂ := galHighSolOf ϱ hS K hN (by omega) hs hlam_cont hB_cont hlam_pos hpt hAF hF_cont hF_hm hF_meas
  set incl := galInclCLM hlo hlt N K hr
  let V : C(Icc s₀ s_e, GalH S.P.lo S.P.hi N K r₁) :=
    ⟨fun s => incl (U₂ s), incl.continuous.comp U₂.continuous⟩
  have hV_eq_sol : V = galHighSolOf ϱ hS K hN hr₁ hs hlam_cont hB_cont hlam_pos
      (rawPertOK_zero_mono hr hpt) hAF hF_cont (fun s hm => hmLeRaw_mono_order hr (hF_hm s hm)) hF_meas := by
    refine galHighSolOf_unique ϱ hS K hN hr₁ hs hlam_cont hB_cont hlam_pos (rawPertOK_zero_mono hr hpt) hAF
      hF_cont (fun s hm => hmLeRaw_mono_order hr (hF_hm s hm)) hF_meas V ?_ ?_
    · change incl (U₂ ⟨s₀, left_mem_Icc.2 hs⟩) = 0
      rw [galHighSolOf_zero]; exact ContinuousLinearMap.map_zero incl
    · intro s
      have hw_int := galHighRHS_intervalIntegrable hS hN (by omega) hs hlam_cont hB_cont hlam_pos hpt hAF hF_cont hF_hm hF_meas U₂ s
      change incl (U₂ s) = _
      rw [galHighSolOf_eq ϱ hS K hN (by omega) hs hlam_cont hB_cont hlam_pos hpt hAF hF_cont hF_hm hF_meas s,
        ← incl.intervalIntegral_comp_comm hw_int]
      refine intervalIntegral.integral_congr fun τ hτ => ?_
      have hτE : τ ∈ Icc s₀ s_e := uIcc_subset_Icc (left_mem_Icc.2 hs) s.2 hτ
      have hlamτ := hlam_pos τ hτE
      simp only [hlamτ, ↓reduceDIte, ContinuousLinearMap.map_add]
      congr 1
      · congr 1
        · exact galFlatOp_inclCLM hS N K hN hr hlamτ (B τ) _
        · have hsynth_eq : galSynth N K r₂ (U₂ (Set.projIcc s₀ s_e hs τ)) =
              galSynth N K r₁ (V (Set.projIcc s₀ s_e hs τ)) :=
            funext fun q => (galSynth_inclCLM hlo hlt N K (by omega) hr _ q).symm
          rw [← hsynth_eq]
          obtain ⟨A_tr, hAtr_nn, _, hAtr_c, hAtr_h⟩ :=
            galTransport_hmLeRaw hlo hlt hN (by omega) hpt hτE (U₂ (Set.projIcc s₀ s_e hs τ))
          exact galProj_inclCLM hlo hlt hN (by omega) hr hAtr_nn hAtr_c hAtr_h
      · exact galProj_inclCLM hlo hlt hN (by omega) hr hAF (hF_cont τ hτE) (hF_hm τ hτE)
  exact congrArg (fun f : C(Icc s₀ s_e, GalH S.P.lo S.P.hi N K r₁) => f t) hV_eq_sol

/-- Linearity of `galHighSolOf` in the source `F`. -/
lemma galHighSolOf_linear (ϱ : GevreyBump) {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    {N : ℕ} (K : ℕ) {r : ℕ} (hN : 1 ≤ N) (hr : 3 ≤ r) {s₀ s_e : ℝ} (hs : s₀ ≤ s_e)
    {lam B : ℝ → ℝ} (hlam_cont : ContinuousOn lam (Icc s₀ s_e))
    (hB_cont : ContinuousOn B (Icc s₀ s_e)) (hlam_pos : ∀ s ∈ Icc s₀ s_e, 0 < lam s)
    {ε : ℝ} {csm cr : ℝ → ℝ × ℝ → ℝ}
    (hpt : RawPertOK S.P.lo S.P.hi N r (Icc s₀ s_e) ε csm cr (fun _ _ _ => 0))
    {F₁ F₂ F₃ : ℝ → ℝ × ℝ → ℝ} {A₁ A₂ A₃ : ℝ} (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂) (hA₃ : 0 ≤ A₃)
    (hF₁_c : ∀ s ∈ Icc s₀ s_e, ContinuousOn (F₁ s) (univ ×ˢ S.P.E))
    (hF₁_h : ∀ s ∈ Icc s₀ s_e, HmLeRaw (N : ℝ) S.P.lo S.P.hi r (F₁ s) A₁)
    (hF₁_m : ∀ q : ℝ × ℝ, q.2 ∈ S.P.E → AEStronglyMeasurable (fun s => F₁ s q) (volume.restrict (Icc s₀ s_e)))
    (hF₂_c : ∀ s ∈ Icc s₀ s_e, ContinuousOn (F₂ s) (univ ×ˢ S.P.E))
    (hF₂_h : ∀ s ∈ Icc s₀ s_e, HmLeRaw (N : ℝ) S.P.lo S.P.hi r (F₂ s) A₂)
    (hF₂_m : ∀ q : ℝ × ℝ, q.2 ∈ S.P.E → AEStronglyMeasurable (fun s => F₂ s q) (volume.restrict (Icc s₀ s_e)))
    (hF₃_c : ∀ s ∈ Icc s₀ s_e, ContinuousOn (F₃ s) (univ ×ˢ S.P.E))
    (hF₃_h : ∀ s ∈ Icc s₀ s_e, HmLeRaw (N : ℝ) S.P.lo S.P.hi r (F₃ s) A₃)
    (hF₃_m : ∀ q : ℝ × ℝ, q.2 ∈ S.P.E → AEStronglyMeasurable (fun s => F₃ s q) (volume.restrict (Icc s₀ s_e)))
    (α : ℝ) (hF₃_eq : ∀ s ∈ Icc s₀ s_e, ∀ q : ℝ × ℝ, q.2 ∈ S.P.E → F₃ s q = F₁ s q + α * F₂ s q)
    (t : Icc s₀ s_e) :
    galHighSolOf ϱ hS K hN hr hs hlam_cont hB_cont hlam_pos hpt hA₃ hF₃_c hF₃_h hF₃_m t =
      galHighSolOf ϱ hS K hN hr hs hlam_cont hB_cont hlam_pos hpt hA₁ hF₁_c hF₁_h hF₁_m t +
      α • galHighSolOf ϱ hS K hN hr hs hlam_cont hB_cont hlam_pos hpt hA₂ hF₂_c hF₂_h hF₂_m t := by
  have hlo := hS.strip.lo_pos
  have hlt := hS.strip.lo_lt_hi
  set U₁ := galHighSolOf ϱ hS K hN hr hs hlam_cont hB_cont hlam_pos hpt hA₁ hF₁_c hF₁_h hF₁_m
  set U₂ := galHighSolOf ϱ hS K hN hr hs hlam_cont hB_cont hlam_pos hpt hA₂ hF₂_c hF₂_h hF₂_m
  let V : C(Icc s₀ s_e, GalH S.P.lo S.P.hi N K r) :=
    ⟨fun s => U₁ s + α • U₂ s, U₁.continuous.add (U₂.continuous.const_smul α)⟩
  have hV_eq : V = galHighSolOf ϱ hS K hN hr hs hlam_cont hB_cont hlam_pos hpt hA₃ hF₃_c hF₃_h hF₃_m := by
    refine galHighSolOf_unique ϱ hS K hN hr hs hlam_cont hB_cont hlam_pos hpt hA₃ hF₃_c hF₃_h hF₃_m V ?_ ?_
    · change U₁ ⟨s₀, left_mem_Icc.2 hs⟩ + α • U₂ ⟨s₀, left_mem_Icc.2 hs⟩ = 0
      rw [galHighSolOf_zero, galHighSolOf_zero, smul_zero, add_zero]
    · intro s
      obtain ⟨Pop, _, _, _, hPop_eq, _⟩ := exists_galPertOp hlo hlt (K := K) hN hr measurableSet_Icc hpt
      have hw1 := galHighRHS_intervalIntegrable hS hN hr hs hlam_cont hB_cont hlam_pos hpt hA₁ hF₁_c hF₁_h hF₁_m U₁ s
      have hw2 := galHighRHS_intervalIntegrable hS hN hr hs hlam_cont hB_cont hlam_pos hpt hA₂ hF₂_c hF₂_h hF₂_m U₂ s
      change U₁ s + α • U₂ s = _
      have hU1_eq := galHighSolOf_eq ϱ hS K hN hr hs hlam_cont hB_cont hlam_pos hpt hA₁ hF₁_c hF₁_h hF₁_m s
      have hU2_eq := galHighSolOf_eq ϱ hS K hN hr hs hlam_cont hB_cont hlam_pos hpt hA₂ hF₂_c hF₂_h hF₂_m s
      change U₁ s = _ at hU1_eq
      change U₂ s = _ at hU2_eq
      have hw2s : IntervalIntegrable (fun τ => α •
          ((if h : 0 < lam τ then galFlatOp hS N K r hN h (B τ) else 0) (U₂ (Set.projIcc s₀ s_e hs τ)) +
           galProj N K r (fun q => -((csm τ q + cr τ q) * dxRaw (galSynth N K r (U₂ (Set.projIcc s₀ s_e hs τ))) q)) +
           galProj N K r (F₂ τ))) volume s₀ (s : ℝ) := hw2.smul α
      rw [hU1_eq, hU2_eq, ← intervalIntegral.integral_smul, ← intervalIntegral.integral_add hw1 hw2s]
      refine intervalIntegral.integral_congr fun τ hτ => ?_
      have hτE : τ ∈ Icc s₀ s_e := uIcc_subset_Icc (left_mem_Icc.2 hs) s.2 hτ
      have hlamτ := hlam_pos τ hτE
      have hV_tau : V (Set.projIcc s₀ s_e hs τ) = U₁ (Set.projIcc s₀ s_e hs τ) + α • U₂ (Set.projIcc s₀ s_e hs τ) := rfl
      have hproj_F3 : galProj (lo := S.P.lo) (hi := S.P.hi) N K r (F₃ τ) =
          galProj (lo := S.P.lo) (hi := S.P.hi) N K r (F₁ τ) + α • galProj (lo := S.P.lo) (hi := S.P.hi) N K r (F₂ τ) := by
        have hF_congr : galProj (lo := S.P.lo) (hi := S.P.hi) N K r (F₃ τ) =
            galProj (lo := S.P.lo) (hi := S.P.hi) N K r (fun q => F₁ τ q + α * F₂ τ q) := by
          have hadd_c : ContinuousOn (fun q => F₁ τ q + α * F₂ τ q) (univ ×ˢ S.P.E) :=
            (hF₁_c τ hτE).add (continuousOn_const.mul (hF₂_c τ hτE))
          have hmeas_eq : cylMeas (N : ℝ) S.P.lo S.P.hi = volume.restrict (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE S.P.lo S.P.hi) := by
            rw [cylMeas, Measure.prod_restrict, Measure.volume_eq_prod]
          have h1i : IntegrableOn (F₁ τ) (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE S.P.lo S.P.hi) volume := by
            show Integrable _ (volume.restrict _); rw [← hmeas_eq]; exact (hF₁_h τ hτE).1
          have h2i : IntegrableOn (fun q => α * F₂ τ q) (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE S.P.lo S.P.hi) volume := by
            show Integrable _ (volume.restrict _); rw [← hmeas_eq]; exact (hF₂_h τ hτE).1.const_mul α
          have hadd_hm := hmLeRaw_add hlo hA₁ (mul_nonneg (abs_nonneg α) hA₂) h1i h2i (hF₁_h τ hτE)
            (hmLeRaw_smul α hA₂ (hF₂_h τ hτE))
          funext n
          refine Prod.ext (H1D.eq_of_derivRep_zero_eq hlo hlt r fun y hy => ?_)
            (H1D.eq_of_derivRep_zero_eq hlo hlt r fun y hy => ?_)
          · rw [(galProj_derivRep_zero hlo hlt hN (by omega) hA₃ (hF₃_c τ hτE) (hF₃_h τ hτE) n hy).1,
              (galProj_derivRep_zero hlo hlt hN (by omega) (by positivity) hadd_c hadd_hm n hy).1]
            unfold cylModeC; congr 1
            exact intervalIntegral.integral_congr fun x _ => by rw [hF₃_eq τ hτE (x, y) hy]
          · rw [(galProj_derivRep_zero hlo hlt hN (by omega) hA₃ (hF₃_c τ hτE) (hF₃_h τ hτE) n hy).2,
              (galProj_derivRep_zero hlo hlt hN (by omega) (by positivity) hadd_c hadd_hm n hy).2]
            unfold cylModeS; congr 1
            exact intervalIntegral.integral_congr fun x _ => by rw [hF₃_eq τ hτE (x, y) hy]
        rw [hF_congr, galProj_add hlo hlt hN (by omega) hA₁ (mul_nonneg (abs_nonneg α) hA₂)
          (hF₁_c τ hτE) (hF₁_h τ hτE)
          (show ContinuousOn (fun q => α * F₂ τ q) (univ ×ˢ S.P.E) from continuousOn_const.mul (hF₂_c τ hτE))
          (hmLeRaw_smul α hA₂ (hF₂_h τ hτE)),
          galProj_smul hlo hlt hN (by omega) α hA₂ (hF₂_c τ hτE) (hF₂_h τ hτE)]
      have hPop1 : galProj N K r (fun q => -((csm τ q + cr τ q) * dxRaw (galSynth N K r (U₁ (Set.projIcc s₀ s_e hs τ))) q)) =
          Pop τ (U₁ (Set.projIcc s₀ s_e hs τ)) := by simpa only [add_zero] using (hPop_eq τ hτE (U₁ (Set.projIcc s₀ s_e hs τ))).symm
      have hPop2 : galProj N K r (fun q => -((csm τ q + cr τ q) * dxRaw (galSynth N K r (U₂ (Set.projIcc s₀ s_e hs τ))) q)) =
          Pop τ (U₂ (Set.projIcc s₀ s_e hs τ)) := by simpa only [add_zero] using (hPop_eq τ hτE (U₂ (Set.projIcc s₀ s_e hs τ))).symm
      have hPopV : galProj N K r (fun q => -((csm τ q + cr τ q) * dxRaw (galSynth N K r (V (Set.projIcc s₀ s_e hs τ))) q)) =
          Pop τ (V (Set.projIcc s₀ s_e hs τ)) := by simpa only [add_zero] using (hPop_eq τ hτE (V (Set.projIcc s₀ s_e hs τ))).symm
      rw [hPop1, hPop2, hPopV, hV_tau, hproj_F3]
      simp only [hlamτ, ↓reduceDIte, map_add, map_smul, smul_add]
      abel
  exact (congrArg (fun f : C(Icc s₀ s_e, GalH S.P.lo S.P.hi N K r) => f t) hV_eq).symm

/-- Reflection covariance of `galHighSolOf` when `csm, cr` are odd under `p ↦ -p`. -/
lemma galHighSolOf_refl (ϱ : GevreyBump) {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    {N : ℕ} (K : ℕ) {r : ℕ} (hN : 1 ≤ N) (hr : 3 ≤ r) {s₀ s_e : ℝ} (hs : s₀ ≤ s_e)
    {lam B : ℝ → ℝ} (hlam_cont : ContinuousOn lam (Icc s₀ s_e))
    (hB_cont : ContinuousOn B (Icc s₀ s_e)) (hlam_pos : ∀ s ∈ Icc s₀ s_e, 0 < lam s)
    {ε : ℝ} {csm cr : ℝ → ℝ × ℝ → ℝ}
    (hpt : RawPertOK S.P.lo S.P.hi N r (Icc s₀ s_e) ε csm cr (fun _ _ _ => 0))
    (hc_odd : ∀ s ∈ Icc s₀ s_e, ∀ p : ℝ × ℝ, csm s (-p) = -csm s p ∧ cr s (-p) = -cr s p)
    {F : ℝ → ℝ × ℝ → ℝ} {AF : ℝ} (hAF : 0 ≤ AF)
    (hF_per : ∀ s ∈ Icc s₀ s_e, PerXRaw (N : ℝ) (F s))
    (hF_cont : ∀ s ∈ Icc s₀ s_e, ContinuousOn (F s) (univ ×ˢ S.P.E))
    (hF_hm : ∀ s ∈ Icc s₀ s_e, HmLeRaw (N : ℝ) S.P.lo S.P.hi r (F s) AF)
    (hF_meas : ∀ q : ℝ × ℝ, q.2 ∈ S.P.E → AEStronglyMeasurable (fun s => F s q) (volume.restrict (Icc s₀ s_e)))
    (t : Icc s₀ s_e) :
    galReflCLM S.P.lo S.P.hi N K r
      (galHighSolOf ϱ hS K hN hr hs hlam_cont hB_cont hlam_pos hpt hAF hF_cont hF_hm hF_meas t) =
    galHighSolOf ϱ hS K hN hr hs hlam_cont hB_cont hlam_pos hpt hAF
      (fun s hm => continuousOn_reflFnRaw (hF_cont s hm))
      (fun s hm => hmLeRaw_reflFnRaw (hF_per s hm) (hF_hm s hm))
      (fun q hq => (hF_meas (-q) (symE_neg_mem hq)).neg) t := by
  have hlo := hS.strip.lo_pos
  have hlt := hS.strip.lo_lt_hi
  set U := galHighSolOf ϱ hS K hN hr hs hlam_cont hB_cont hlam_pos hpt hAF hF_cont hF_hm hF_meas
  set refl := galReflCLM S.P.lo S.P.hi N K r
  let V : C(Icc s₀ s_e, GalH S.P.lo S.P.hi N K r) := ⟨fun s => refl (U s), refl.continuous.comp U.continuous⟩
  have hV_eq : V = galHighSolOf ϱ hS K hN hr hs hlam_cont hB_cont hlam_pos hpt hAF
      (fun s hm => continuousOn_reflFnRaw (hF_cont s hm))
      (fun s hm => hmLeRaw_reflFnRaw (hF_per s hm) (hF_hm s hm))
      (fun q hq => (hF_meas (-q) (symE_neg_mem hq)).neg) := by
    refine galHighSolOf_unique ϱ hS K hN hr hs hlam_cont hB_cont hlam_pos hpt hAF
      (fun s hm => continuousOn_reflFnRaw (hF_cont s hm))
      (fun s hm => hmLeRaw_reflFnRaw (hF_per s hm) (hF_hm s hm))
      (fun q hq => (hF_meas (-q) (symE_neg_mem hq)).neg) V ?_ ?_
    · change refl (U ⟨s₀, left_mem_Icc.2 hs⟩) = 0; rw [galHighSolOf_zero]; exact ContinuousLinearMap.map_zero refl
    · intro s
      have hw_int := galHighRHS_intervalIntegrable hS hN hr hs hlam_cont hB_cont hlam_pos hpt hAF hF_cont hF_hm hF_meas U s
      change refl (U s) = _
      rw [galHighSolOf_eq ϱ hS K hN hr hs hlam_cont hB_cont hlam_pos hpt hAF hF_cont hF_hm hF_meas s,
        ← refl.intervalIntegral_comp_comm hw_int]
      refine intervalIntegral.integral_congr fun τ hτ => ?_
      have hτE : τ ∈ Icc s₀ s_e := uIcc_subset_Icc (left_mem_Icc.2 hs) s.2 hτ
      have hlamτ := hlam_pos τ hτE
      simp only [hlamτ, ↓reduceDIte, ContinuousLinearMap.map_add]
      congr 1
      · congr 1
        · exact (galFlatOp_galReflCLM hS hN (by omega) hlamτ (B τ) _).symm
        · set Uτ := U (Set.projIcc s₀ s_e hs τ)
          obtain ⟨A_tr, hAtr_nn, hAtr_per, hAtr_c, hAtr_h⟩ := galTransport_hmLeRaw hlo hlt hN hr hpt hτE Uτ
          obtain ⟨A_tr2, hAtr2_nn, _, hAtr2_c, hAtr2_h⟩ := galTransport_hmLeRaw hlo hlt hN hr hpt hτE (refl Uτ)
          have htr_rf : ∀ q : ℝ × ℝ, q.2 ∈ S.P.E →
              -((csm τ q + cr τ q) * dxRaw (galSynth N K r (refl Uτ)) q) =
                reflFnRaw (fun p => -((csm τ p + cr τ p) * dxRaw (galSynth N K r Uτ) p)) q := fun q hq => by
            have hsyn_eq : (fun x : ℝ => galSynth N K r (refl Uτ) (x, q.2)) =
                fun x => reflFnRaw (galSynth N K r Uτ) (x, q.2) :=
              funext fun x => galSynth_galReflCLM hlo (by omega) Uτ hq
            have hdx_eq : dxRaw (galSynth N K r (refl Uτ)) q = dxRaw (galSynth N K r Uτ) (-q) := by
              change deriv (fun x => galSynth N K r (refl Uτ) (x, q.2)) q.1 = _
              rw [hsyn_eq]; exact dxRaw_reflFnRaw (galSynth N K r Uτ) q
            rw [hdx_eq]
            change -((csm τ q + cr τ q) * dxRaw (galSynth N K r Uτ) (-q)) =
              -(-((csm τ (-q) + cr τ (-q)) * dxRaw (galSynth N K r Uτ) (-q)))
            have ho := hc_odd τ hτE q
            rw [ho.1, ho.2]; ring
          have hcongr : galProj (lo := S.P.lo) (hi := S.P.hi) N K r
              (fun q => -((csm τ q + cr τ q) * dxRaw (galSynth N K r (refl Uτ)) q)) =
              galProj (lo := S.P.lo) (hi := S.P.hi) N K r
                (reflFnRaw (fun p => -((csm τ p + cr τ p) * dxRaw (galSynth N K r Uτ) p))) := by
            funext n
            refine Prod.ext (H1D.eq_of_derivRep_zero_eq hlo hlt r fun y hy => ?_)
              (H1D.eq_of_derivRep_zero_eq hlo hlt r fun y hy => ?_)
            · rw [(galProj_derivRep_zero hlo hlt hN (by omega) hAtr2_nn hAtr2_c hAtr2_h n hy).1,
                (galProj_derivRep_zero hlo hlt hN (by omega) hAtr_nn (continuousOn_reflFnRaw hAtr_c)
                  (hmLeRaw_reflFnRaw hAtr_per hAtr_h) n hy).1]
              unfold cylModeC; congr 1
              exact intervalIntegral.integral_congr fun x _ => by dsimp only; rw [htr_rf (x, y) hy]
            · rw [(galProj_derivRep_zero hlo hlt hN (by omega) hAtr2_nn hAtr2_c hAtr2_h n hy).2,
                (galProj_derivRep_zero hlo hlt hN (by omega) hAtr_nn (continuousOn_reflFnRaw hAtr_c)
                  (hmLeRaw_reflFnRaw hAtr_per hAtr_h) n hy).2]
              unfold cylModeS; congr 1
              exact intervalIntegral.integral_congr fun x _ => by dsimp only; rw [htr_rf (x, y) hy]
          change refl (galProj N K r (fun q => -((csm τ q + cr τ q) * dxRaw (galSynth N K r Uτ) q))) =
            galProj N K r (fun q => -((csm τ q + cr τ q) * dxRaw (galSynth N K r (refl Uτ)) q))
          rw [hcongr]
          exact (galProj_reflFnRaw_per hlo hlt hN (by omega) hAtr_nn hAtr_per hAtr_c hAtr_h).symm
      · exact (galProj_reflFnRaw_per hlo hlt hN (by omega) hAF (hF_per τ hτE) (hF_cont τ hτE) (hF_hm τ hτE)).symm
  exact congrArg (fun f : C(Icc s₀ s_e, GalH S.P.lo S.P.hi N K r) => f t) hV_eq

/-! ### Section 3: Direct Cauchy `K → ∞` Convergence & Canonical `earlyHighSol` -/

/-- **`O(N / K₁)` Cauchy estimate in `H^{r-2}` (`r ≥ 6`):**
for `2 * N ≤ K₁ ≤ K₂`, the zero-padded difference
`W(s) = galInclCLM (U_{K₂}(s) - galPadCLM (U_{K₁}(s)))` at order `r - 2 ≥ 4` satisfies
`√(galNormSq_{r-2} W(s)) ≤ Q^{C_c} * (N / K₁) * AF * wt s`. -/
theorem galHighSolOf_cauchy (ϱ : GevreyBump) {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    {r : ℕ} (hr : 6 ≤ r) {C_lam_pow C_B_pow : ℝ} (hCLp : 0 ≤ C_lam_pow) (hCBp : 0 ≤ C_B_pow) :
    ∃ P_min C_c Q_min : ℝ, 2 ≤ Q_min ∧ 0 ≤ C_c ∧
      ∀ {N K₁ K₂ : ℕ} (hN : 1 ≤ N) (hK₁ : 2 * N ≤ K₁) (hK : K₁ ≤ K₂) {Q P s₀ s_e : ℝ},
        Q_min ≤ Q → P_min ≤ P → ∀ (hs : s₀ ≤ s_e), s_e - s₀ ≤ Q ^ 2 →
        ∀ {lam B wt : ℝ → ℝ},
          AntitoneOn lam (Icc s₀ s_e) → AntitoneOn B (Icc s₀ s_e) →
          (∀ s ∈ Icc s₀ s_e, 0 < lam s ∧ (5 / 4 : ℝ) * S.lamC ≤ (3 / 2 : ℝ) * lam s ∧ lam s ≤ Q ^ C_lam_pow) →
          (∀ s ∈ Icc s₀ s_e, 0 ≤ B s ∧ B s ≤ Q ^ C_B_pow) →
          (∀ s ∈ Icc s₀ s_e, 0 ≤ wt s) → MonotoneOn wt (Icc s₀ s_e) →
          ∀ {csm cr : ℝ → ℝ × ℝ → ℝ}
            (hpt : RawPertOK S.P.lo S.P.hi N r (Icc s₀ s_e) (Q ^ (-P)) csm cr (fun _ _ _ => 0))
            {F : ℝ → ℝ × ℝ → ℝ} {AF : ℝ} (_hAF : 0 ≤ AF)
            (hF_cont : ∀ s ∈ Icc s₀ s_e, ContinuousOn (F s) (univ ×ˢ S.P.E))
            (_hF_hm : ∀ s ∈ Icc s₀ s_e, HmLeRaw (N : ℝ) S.P.lo S.P.hi r (F s) (AF * wt s))
            (hF_meas : ∀ q : ℝ × ℝ, q.2 ∈ S.P.E → AEStronglyMeasurable (fun s => F s q) (volume.restrict (Icc s₀ s_e)))
            (hlam_cont : ContinuousOn lam (Icc s₀ s_e)) (hB_cont : ContinuousOn B (Icc s₀ s_e))
            (hlam_pos : ∀ s ∈ Icc s₀ s_e, 0 < lam s)
            (hF_unif : ∀ s ∈ Icc s₀ s_e, HmLeRaw (N : ℝ) S.P.lo S.P.hi r (F s) (AF * wt s_e))
            (hAF_unif : 0 ≤ AF * wt s_e),
            ∀ s (hs_m : s ∈ Icc s₀ s_e),
              √(galNormSq hS.strip.lo_pos hS.strip.lo_lt_hi N K₂ (r - 2)
                (galInclCLM hS.strip.lo_pos hS.strip.lo_lt_hi N K₂ (Nat.sub_le r 2)
                  (galHighSolOf ϱ hS K₂ hN (by omega) hs hlam_cont hB_cont hlam_pos hpt hAF_unif hF_cont hF_unif hF_meas ⟨s, hs_m⟩ -
                   galPadCLM (lo := S.P.lo) (hi := S.P.hi) (N := N) (r := r) hK
                    (galHighSolOf ϱ hS K₁ hN (by omega) hs hlam_cont hB_cont hlam_pos hpt hAF_unif hF_cont hF_unif hF_meas ⟨s, hs_m⟩)))) ≤
              Q ^ C_c * ((N : ℝ) / K₁) * AF * wt s := by
  have hlo := hS.strip.lo_pos
  have hlt := hS.strip.lo_lt_hi
  obtain ⟨P1, CE1, Q1, hQ1_2, hCE1_nn, hbd1⟩ := galHighSol_weighted_bound hS (r := r) (by omega) hCLp hCBp
  obtain ⟨P2, CE2, Q2, hQ2_2, hCE2_nn, hbd2⟩ := galHighSol_weighted_bound hS (r := r - 2) (by omega) hCLp hCBp
  obtain ⟨C_hm, hChm_pos, hmul_hm⟩ := hmLeRaw_mul_hm hlo hlt (m := r - 1) (by omega)
  set C_tr : ℝ := (r : ℝ) * (((r : ℝ) * (2 : ℝ) ^ (r - 1) + C_hm))
  set K_tail : ℝ := (r : ℝ) * ((r : ℝ) * (C_tr + 1)) + 1
  set C_k : ℝ := max (Real.log K_tail / Real.log 2) 0 + 1
  set P_min : ℝ := max (max P1 P2) 0
  set Q_min : ℝ := max Q1 Q2
  set C_c : ℝ := CE2 + CE1 + C_k
  refine ⟨P_min, C_c, Q_min, hQ1_2.trans (le_max_left _ _), by positivity, ?_⟩
  intro N K₁ K₂ hN hK₁ hK Q P s₀ s_e hQ hP hs hlen lam B wt hlam_anti hB_anti
    hlam_all hB_all hwt_nn hwt_mono csm cr hpt F AF _hAF hF_cont _hF_hm hF_meas hlam_cont hB_cont hlam_pos
    hF_unif hAF_unif s hs_m
  have hQ1 : Q1 ≤ Q := (le_max_left _ _).trans hQ
  have hQ2 : Q2 ≤ Q := (le_max_right _ _).trans hQ
  have hQ_ge2 : 2 ≤ Q := hQ1_2.trans hQ1
  have hQ_ge1 : 1 ≤ Q := by linarith
  have hQpos : 0 < Q := by linarith
  have hP1 : P1 ≤ P := ((le_max_left _ _).trans (le_max_left _ _)).trans hP
  have hP2 : P2 ≤ P := ((le_max_right _ _).trans (le_max_left _ _)).trans hP
  have hP0 : 0 ≤ P := (le_max_right _ _).trans hP
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.2 hN
  have hK₁pos : (0 : ℝ) < K₁ := Nat.cast_pos.2 (by omega)
  have hε1 : Q ^ (-P) ≤ 1 := by
    rw [← Real.rpow_zero Q]; exact Real.rpow_le_rpow_of_exponent_le hQ_ge1 (by linarith)
  have hε0 : 0 ≤ Q ^ (-P) := (Real.rpow_pos_of_pos hQpos _).le
  set U₁ := galHighSolOf ϱ hS K₁ hN (by omega) hs hlam_cont hB_cont hlam_pos hpt hAF_unif hF_cont hF_unif hF_meas
  set U₂ := galHighSolOf ϱ hS K₂ hN (by omega) hs hlam_cont hB_cont hlam_pos hpt hAF_unif hF_cont hF_unif hF_meas
  have hU₁_bd : ∀ τ (hτ : τ ∈ Icc s₀ s_e),
      √(galNormSq hlo hlt N K₁ r (U₁ ⟨τ, hτ⟩)) ≤ Q ^ CE1 * AF * wt τ := fun τ hτ =>
    hbd1 hN hQ1 hP1 hs hlen hlam_cont hB_cont hlam_anti hB_anti hlam_all hB_all hwt_nn hwt_mono hpt
      _hAF hF_cont _hF_hm hF_meas U₁ (galHighSolOf_zero _ _ _ _ _ _ _ _ _ _ _ _ _ _)
      (galHighSolOf_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _) τ hτ
  set incl := galInclCLM hlo hlt N K₂ (Nat.sub_le r 2)
  set pad_r := galPadCLM (lo := S.P.lo) (hi := S.P.hi) (N := N) (r := r) hK
  set pad_r2 := galPadCLM (lo := S.P.lo) (hi := S.P.hi) (N := N) (r := r - 2) hK
  let W : C(Icc s₀ s_e, GalH S.P.lo S.P.hi N K₂ (r - 2)) :=
    ⟨fun t => incl (U₂ t - pad_r (U₁ t)), incl.continuous.comp (U₂.continuous.sub (pad_r.continuous.comp U₁.continuous))⟩
  let g_rhs : ℝ → ℝ × ℝ → ℝ := fun τ q =>
    -((csm τ q + cr τ q) * dxRaw (galSynth N K₁ r (U₁ (Set.projIcc s₀ s_e hs τ))) q) + F τ q
  let tailGal : ℝ → GalH S.P.lo S.P.hi N K₂ (r - 2) := fun τ =>
    galProj N K₂ (r - 2) (g_rhs τ) - pad_r2 (galProj N K₁ (r - 2) (g_rhs τ))
  let G_tail : ℝ → ℝ × ℝ → ℝ := fun τ => galSynth N K₂ (r - 2) (tailGal τ)
  have hg_props : ∀ τ (hτ : τ ∈ Icc s₀ s_e),
      ContinuousOn (g_rhs τ) (univ ×ˢ S.P.E) ∧
      HmLeRaw (N : ℝ) S.P.lo S.P.hi (r - 1) (g_rhs τ) ((r : ℝ) * (C_tr + 1) * Q ^ CE1 * AF * wt τ) := by
    intro τ hτ
    have hwtτ : 0 ≤ wt τ := hwt_nn τ hτ
    set U1τ := U₁ (Set.projIcc s₀ s_e hs τ)
    have hU1τ_eq : U1τ = U₁ ⟨τ, hτ⟩ := by dsimp [U1τ]; rw [Set.projIcc_of_mem hs hτ]
    set fx := galSynth N K₁ r (galDxCLM N K₁ r U1τ)
    have hfx_eq : ∀ q, q.2 ∈ S.P.E → dxRaw (galSynth N K₁ r U1τ) q = fx q :=
      fun q _ => dxRaw_galSynth hlo N K₁ (by omega) U1τ q
    have hfx_hm : HmLeRaw (N : ℝ) S.P.lo S.P.hi (r - 1) fx (Q ^ CE1 * AF * wt τ) := by
      have hrew : fx = galSynth N K₁ (r - 1) (galInclCLM hlo hlt N K₁ (Nat.sub_le r 1) (galDxCLM N K₁ r U1τ)) :=
        funext fun q => (galSynth_inclCLM hlo hlt N K₁ (by omega) (Nat.sub_le r 1) _ q).symm
      rw [hrew]
      have h1 := hmLeRaw_galSynth_galNormSq hlo hlt hN (by omega : 1 ≤ r - 1)
        (galInclCLM hlo hlt N K₁ (Nat.sub_le r 1) (galDxCLM N K₁ r U1τ))
      have hsq : √(galNormSq hlo hlt N K₁ (r - 1) (galInclCLM hlo hlt N K₁ (Nat.sub_le r 1) (galDxCLM N K₁ r U1τ))) ≤
          Q ^ CE1 * AF * wt τ := by
        calc _ ≤ √(galNormSq hlo hlt N K₁ r U1τ) := Real.sqrt_le_sqrt (galNormSq_incl_galDx_le hlo hlt (by omega) U1τ)
          _ ≤ Q ^ CE1 * AF * wt τ := by rw [hU1τ_eq]; exact hU₁_bd τ hτ
      exact hmLeRaw_mono_bound (Real.sqrt_nonneg _) hsq h1
    have hfx_cont : ContinuousOn fx (univ ×ˢ S.P.E) := continuousOn_galSynth hlo hlt N K₁ (by omega) _
    have hfx_per : PerXRaw (N : ℝ) fx := perXRaw_galSynth hN _
    have hmeas_eq : cylMeas (N : ℝ) S.P.lo S.P.hi = volume.restrict (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE S.P.lo S.P.hi) := by
      rw [cylMeas, Measure.prod_restrict, Measure.volume_eq_prod]
    have hfx_int : IntegrableOn fx (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE S.P.lo S.P.hi) volume := by
      show Integrable _ (volume.restrict _); rw [← hmeas_eq]; exact hfx_hm.1
    set M1 : ℝ := Q ^ CE1 * AF * wt τ
    have hM1_nn : 0 ≤ M1 := by positivity
    have hcsm_hm := hmLeRaw_mul_cm hN1 hlo hlt hε0 hM1_nn (hpt.csm_per τ hτ)
      ((hpt.csm_cd τ hτ).of_le (by exact_mod_cast Nat.sub_le r 1))
      (fun k hk q hq => hpt.csm_bd τ hτ k (hk.trans (Nat.sub_le r 1)) q hq) hfx_int hfx_hm
    have hcr_hm := hmul_hm N hN (cr τ) fx (Q ^ (-P)) M1 hε0 hM1_nn (hpt.cr_per τ hτ) (hpt.cr_cont τ hτ)
      (hmLeRaw_mono_order (Nat.sub_le r 1) (hpt.cr_hm τ hτ)) hfx_per hfx_cont hfx_hm
    have hsm_i : IntegrableOn (fun q => csm τ q * fx q) (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE S.P.lo S.P.hi) volume := by
      show Integrable _ (volume.restrict _); rw [← hmeas_eq]; exact hcsm_hm.1
    have hcr_i : IntegrableOn (fun q => cr τ q * fx q) (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE S.P.lo S.P.hi) volume := by
      show Integrable _ (volume.restrict _); rw [← hmeas_eq]; exact hcr_hm.1
    have htr_hm0 := hmLeRaw_smul (-1 : ℝ) (by positivity)
      (hmLeRaw_add hlo (by positivity) (by positivity) hsm_i hcr_i hcsm_hm hcr_hm)
    have htr_bd_le : |-1| * (((r - 1 + 1 : ℕ) : ℝ) *
        (((r - 1 + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (r - 1) * Q ^ (-P) * M1 + C_hm * Q ^ (-P) * M1)) ≤ C_tr * M1 := by
      rw [abs_neg, abs_one, one_mul, show r - 1 + 1 = r by omega]
      have h1 : (r : ℝ) * ((r : ℝ) * (2 : ℝ) ^ (r - 1) * Q ^ (-P) * M1 + C_hm * Q ^ (-P) * M1) =
          Q ^ (-P) * (C_tr * M1) := by dsimp [C_tr]; ring
      rw [h1]; exact (mul_le_mul_of_nonneg_right hε1 (by positivity)).trans_eq (one_mul _)
    have htr_hm : HmLeRaw (N : ℝ) S.P.lo S.P.hi (r - 1) (fun q => (-1 : ℝ) * (csm τ q * fx q + cr τ q * fx q)) (C_tr * M1) :=
      hmLeRaw_mono_bound (by positivity) htr_bd_le htr_hm0
    have hF_r1 : HmLeRaw (N : ℝ) S.P.lo S.P.hi (r - 1) (F τ) M1 :=
      hmLeRaw_mono_bound (mul_nonneg _hAF hwtτ)
        (by
          have h1 : (1 : ℝ) ≤ Q ^ CE1 := Real.one_le_rpow hQ_ge1 hCE1_nn
          calc AF * wt τ = 1 * (AF * wt τ) := (one_mul _).symm
            _ ≤ Q ^ CE1 * (AF * wt τ) := mul_le_mul_of_nonneg_right h1 (mul_nonneg _hAF hwtτ)
            _ = M1 := by dsimp [M1]; ring)
        (hmLeRaw_mono_order (Nat.sub_le r 1) (_hF_hm τ hτ))
    have htr_i : IntegrableOn (fun q => (-1 : ℝ) * (csm τ q * fx q + cr τ q * fx q))
        (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE S.P.lo S.P.hi) volume := by
      show Integrable _ (volume.restrict _); rw [← hmeas_eq]; exact htr_hm.1
    have hFi : IntegrableOn (F τ) (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE S.P.lo S.P.hi) volume := by
      show Integrable _ (volume.restrict _); rw [← hmeas_eq]; exact hF_r1.1
    have hsum_hm := hmLeRaw_add hlo (by positivity) hM1_nn htr_i hFi htr_hm hF_r1
    have hae : g_rhs τ =ᵐ[cylMeas (N : ℝ) S.P.lo S.P.hi]
        fun q => (-1 : ℝ) * (csm τ q * fx q + cr τ q * fx q) + F τ q := by
      have hmem : ∀ᵐ q ∂(cylMeas (N : ℝ) S.P.lo S.P.hi), q ∈ Ioc (0 : ℝ) (2 * π * N) ×ˢ S.P.E := by
        rw [hmeas_eq]; exact ae_restrict_mem (measurableSet_Ioc.prod (measurableSet_symE hlo))
      filter_upwards [hmem] with q hq; dsimp only [g_rhs]; rw [hfx_eq q hq.2]; ring
    refine ⟨((((hpt.csm_cd τ hτ).continuousOn.add (hpt.cr_cont τ hτ)).mul hfx_cont).neg.add (hF_cont τ hτ)).congr
        fun q hq => by dsimp only [g_rhs]; rw [hfx_eq q hq.2]; rfl, ?_⟩
    refine ⟨hsum_hm.1.congr hae.symm, ?_⟩
    have hsq_eq : hmSqRaw (N : ℝ) S.P.lo S.P.hi (r - 1) (r - 1) (g_rhs τ) =
        hmSqRaw (N : ℝ) S.P.lo S.P.hi (r - 1) (r - 1) (fun q => (-1 : ℝ) * (csm τ q * fx q + cr τ q * fx q) + F τ q) := by
      unfold hmSqRaw; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      congr 1; unfold weakL2Raw; refine iSup_congr fun ψ => ?_; congr 2
      refine integral_congr_ae ?_; filter_upwards [hae] with q hq; rw [hq]
    rw [hsq_eq]
    have hbd_eq : ((r - 1 + 1 : ℕ) : ℝ) * (C_tr * M1 + M1) = (r : ℝ) * (C_tr + 1) * Q ^ CE1 * AF * wt τ := by
      rw [show r - 1 + 1 = r by omega]; dsimp [M1]; ring
    have hsum2 := hsum_hm.2
    rwa [hbd_eq] at hsum2
  have hG_hm : ∀ τ ∈ Icc s₀ s_e,
      HmLeRaw (N : ℝ) S.P.lo S.P.hi (r - 2) (G_tail τ) ((K_tail * Q ^ CE1 * ((N : ℝ) / K₁) * AF) * wt τ) := by
    intro τ hτ
    have hwtτ : 0 ≤ wt τ := hwt_nn τ hτ
    obtain ⟨hgc, hghm⟩ := hg_props τ hτ
    have h1 := hmLeRaw_galSynth_galNormSq hlo hlt hN (by omega : 1 ≤ r - 2) (tailGal τ)
    have hghm' : HmLeRaw (N : ℝ) S.P.lo S.P.hi (r - 2 + 1) (g_rhs τ) ((r : ℝ) * (C_tr + 1) * Q ^ CE1 * AF * wt τ) := by
      rwa [show r - 2 + 1 = r - 1 by omega]
    have htail_sq := galNormSq_tail_proj_le hlo hlt hN (by omega : 1 ≤ r - 2) (by omega : 1 ≤ K₁) hK (by positivity) hgc hghm'
    rw [show r - 2 + 2 = r by omega] at htail_sq
    have hsq_le : galNormSq hlo hlt N K₂ (r - 2) (tailGal τ) ≤
        ((K_tail * Q ^ CE1 * ((N : ℝ) / K₁) * AF) * wt τ) ^ 2 := by
      have hK_ge : (r : ℝ) * ((r : ℝ) * (C_tr + 1)) ≤ K_tail := by dsimp [K_tail]; linarith
      calc galNormSq hlo hlt N K₂ (r - 2) (tailGal τ)
          ≤ ((N : ℝ) / K₁) ^ 2 * (r : ℝ) ^ 2 * ((r : ℝ) * (C_tr + 1) * Q ^ CE1 * AF * wt τ) ^ 2 := htail_sq
        _ = ((r : ℝ) * ((r : ℝ) * (C_tr + 1)) * (Q ^ CE1 * ((N : ℝ) / K₁) * AF * wt τ)) ^ 2 := by ring
        _ ≤ (K_tail * (Q ^ CE1 * ((N : ℝ) / K₁) * AF * wt τ)) ^ 2 :=
            pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hK_ge (by positivity)) 2
        _ = ((K_tail * Q ^ CE1 * ((N : ℝ) / K₁) * AF) * wt τ) ^ 2 := by ring
    exact hmLeRaw_mono_bound (Real.sqrt_nonneg _)
      ((Real.sqrt_le_sqrt hsq_le).trans_eq (Real.sqrt_sq (by positivity))) h1
  have hG_cont : ∀ τ ∈ Icc s₀ s_e, ContinuousOn (G_tail τ) (univ ×ˢ S.P.E) := fun τ _ =>
    continuousOn_galSynth hlo hlt N K₂ (by omega) (tailGal τ)
  have hG_meas : ∀ q : ℝ × ℝ, q.2 ∈ S.P.E → AEStronglyMeasurable (fun τ => G_tail τ q) (volume.restrict (Icc s₀ s_e)) := by
    intro q hq
    have hgt_meas : ∀ p : ℝ × ℝ, p.2 ∈ S.P.E →
        AEStronglyMeasurable (fun τ => g_rhs τ p) (volume.restrict (Icc s₀ s_e)) := fun p hp => by
      have hdx_cont : Continuous (fun τ : ℝ => dxRaw (galSynth N K₁ r (U₁ (Set.projIcc s₀ s_e hs τ))) p) := by
        have hfn : (fun τ : ℝ => dxRaw (galSynth N K₁ r (U₁ (Set.projIcc s₀ s_e hs τ))) p) =
            fun τ => galSynth_evalCLM hlo hlt N K₁ (by omega) p hp (galDxCLM N K₁ r (U₁ (Set.projIcc s₀ s_e hs τ))) :=
          funext fun τ => by
            rw [dxRaw_galSynth hlo N K₁ (by omega) _ p, ← galSynth_evalCLM_apply hlo hlt N K₁ (by omega) p hp]
        rw [hfn]
        exact (galSynth_evalCLM hlo hlt N K₁ (by omega) p hp).continuous.comp
          ((galDxCLM N K₁ r).continuous.comp (U₁.continuous.comp continuous_projIcc))
      exact ((((hpt.meas p hp).1.add (hpt.meas p hp).2.1).mul hdx_cont.aestronglyMeasurable).neg).add (hF_meas p hp)
    have hM_g : ∀ τ ∈ Icc s₀ s_e, ∃ A ≥ 0, ContinuousOn (g_rhs τ) (univ ×ˢ S.P.E) ∧
        HmLeRaw (N : ℝ) S.P.lo S.P.hi (r - 2) (g_rhs τ) A := fun τ hτ =>
      ⟨_, by have := hwt_nn τ hτ; positivity, (hg_props τ hτ).1,
        hmLeRaw_mono_order (Nat.sub_le_sub_left (by omega : 1 ≤ 2) r) (hg_props τ hτ).2⟩
    have ht_meas : AEStronglyMeasurable tailGal (volume.restrict (Icc s₀ s_e)) :=
      (aestronglyMeasurable_galProj hlo hlt hN (by omega) measurableSet_Icc hM_g hgt_meas).sub
        (pad_r2.continuous.comp_aestronglyMeasurable
          (aestronglyMeasurable_galProj hlo hlt hN (by omega) measurableSet_Icc hM_g hgt_meas))
    have heval : (fun τ => G_tail τ q) = fun τ => galSynth_evalCLM hlo hlt N K₂ (by omega) q hq (tailGal τ) :=
      funext fun τ => (galSynth_evalCLM_apply hlo hlt N K₂ (by omega) q hq (tailGal τ)).symm
    rw [heval]
    exact (galSynth_evalCLM hlo hlt N K₂ (by omega) q hq).continuous.comp_aestronglyMeasurable ht_meas
  have hW_zero : W ⟨s₀, left_mem_Icc.2 hs⟩ = 0 := by
    change incl (U₂ ⟨s₀, left_mem_Icc.2 hs⟩ - pad_r (U₁ ⟨s₀, left_mem_Icc.2 hs⟩)) = 0
    rw [galHighSolOf_zero, galHighSolOf_zero, ContinuousLinearMap.map_zero pad_r, sub_zero,
      ContinuousLinearMap.map_zero incl]
  have hW_eq : ∀ t : Icc s₀ s_e,
      W t = ∫ τ in s₀..(t : ℝ),
        ((if h : 0 < lam τ then galFlatOp hS N K₂ (r - 2) hN h (B τ) else 0) (W (Set.projIcc s₀ s_e hs τ)) +
         galProj N K₂ (r - 2) (fun q => -((csm τ q + cr τ q) * dxRaw (galSynth N K₂ (r - 2) (W (Set.projIcc s₀ s_e hs τ))) q)) +
         galProj N K₂ (r - 2) (G_tail τ)) := by
    intro t
    have hw1 := galHighRHS_intervalIntegrable hS hN (by omega) hs hlam_cont hB_cont hlam_pos hpt hAF_unif hF_cont hF_unif hF_meas U₁ t
    have hw2 := galHighRHS_intervalIntegrable hS hN (by omega) hs hlam_cont hB_cont hlam_pos hpt hAF_unif hF_cont hF_unif hF_meas U₂ t
    have h2 := galHighSolOf_eq ϱ hS K₂ hN (by omega) hs hlam_cont hB_cont hlam_pos hpt hAF_unif hF_cont hF_unif hF_meas t
    have h1 := galHighSolOf_eq ϱ hS K₁ hN (by omega) hs hlam_cont hB_cont hlam_pos hpt hAF_unif hF_cont hF_unif hF_meas t
    change U₂ t = _ at h2
    change U₁ t = _ at h1
    have hpad_hw1 : IntervalIntegrable (fun τ => pad_r _) volume s₀ (t : ℝ) :=
      ⟨pad_r.integrable_comp hw1.1, pad_r.integrable_comp hw1.2⟩
    have hincl_hw2 : IntervalIntegrable (fun τ => incl _) volume s₀ (t : ℝ) :=
      ⟨incl.integrable_comp hw2.1, incl.integrable_comp hw2.2⟩
    have hincl_hw1 : IntervalIntegrable (fun τ => incl (pad_r _)) volume s₀ (t : ℝ) :=
      ⟨incl.integrable_comp hpad_hw1.1, incl.integrable_comp hpad_hw1.2⟩
    change incl (U₂ t - pad_r (U₁ t)) = _
    rw [ContinuousLinearMap.map_sub incl, h2, h1, ← pad_r.intervalIntegral_comp_comm hw1,
      ← incl.intervalIntegral_comp_comm hw2, ← incl.intervalIntegral_comp_comm hpad_hw1,
      ← intervalIntegral.integral_sub hincl_hw2 hincl_hw1]
    refine intervalIntegral.integral_congr fun τ hτ => ?_
    have hτE : τ ∈ Icc s₀ s_e := uIcc_subset_Icc (left_mem_Icc.2 hs) t.2 hτ
    have hlamτ := hlam_pos τ hτE
    simp only [hlamτ, ↓reduceDIte, ContinuousLinearMap.map_add]
    set U1τ := U₁ (Set.projIcc s₀ s_e hs τ)
    set U2τ := U₂ (Set.projIcc s₀ s_e hs τ)
    have hflat_eq : incl (galFlatOp hS N K₂ r hN hlamτ (B τ) U2τ) -
        incl (pad_r (galFlatOp hS N K₁ r hN hlamτ (B τ) U1τ)) =
        galFlatOp hS N K₂ (r - 2) hN hlamτ (B τ) (W (Set.projIcc s₀ s_e hs τ)) := by
      rw [← galFlatOp_galPadCLM hS hN hlamτ (B τ) hK U1τ,
        ← ContinuousLinearMap.map_sub incl,
        ← ContinuousLinearMap.map_sub (galFlatOp hS N K₂ r hN hlamτ (B τ)),
        galFlatOp_inclCLM hS N K₂ hN (Nat.sub_le r 2) hlamτ (B τ)]; rfl
    have hproj_G : galProj N K₂ (r - 2) (G_tail τ) = tailGal τ :=
      galProj_galSynth hlo hlt hN (by omega) (tailGal τ)
    obtain ⟨A_t1, hAt1_nn, _, hAt1_c, hAt1_h⟩ := galTransport_hmLeRaw hlo hlt hN (by omega) hpt hτE U1τ
    obtain ⟨A_t2, hAt2_nn, _, hAt2_c, hAt2_h⟩ := galTransport_hmLeRaw hlo hlt hN (by omega) hpt hτE U2τ
    have htr2_eq : incl (galProj N K₂ r (fun q => -((csm τ q + cr τ q) * dxRaw (galSynth N K₂ r U2τ) q))) =
        galProj N K₂ (r - 2) (fun q => -((csm τ q + cr τ q) * dxRaw (galSynth N K₂ r U2τ) q)) :=
      galProj_inclCLM hlo hlt hN (by omega) (Nat.sub_le r 2) hAt2_nn hAt2_c hAt2_h
    have hF2_eq : incl (galProj N K₂ r (F τ)) = galProj N K₂ (r - 2) (F τ) :=
      galProj_inclCLM hlo hlt hN (by omega) (Nat.sub_le r 2) hAF_unif (hF_cont τ hτE) (hF_unif τ hτE)
    have htr1_eq : incl (pad_r (galProj N K₁ r (fun q => -((csm τ q + cr τ q) * dxRaw (galSynth N K₁ r U1τ) q)))) =
        pad_r2 (galProj N K₁ (r - 2) (fun q => -((csm τ q + cr τ q) * dxRaw (galSynth N K₁ r U1τ) q))) := by
      rw [galInclCLM_galPadCLM hlo hlt (Nat.sub_le r 2) hK,
        galProj_inclCLM hlo hlt hN (by omega) (Nat.sub_le r 2) hAt1_nn hAt1_c hAt1_h]
    have hF1_eq : incl (pad_r (galProj N K₁ r (F τ))) = pad_r2 (galProj N K₁ (r - 2) (F τ)) := by
      rw [galInclCLM_galPadCLM hlo hlt (Nat.sub_le r 2) hK,
        galProj_inclCLM hlo hlt hN (by omega) (Nat.sub_le r 2) hAF_unif (hF_cont τ hτE) (hF_unif τ hτE)]
    have hg_proj : ∀ (K : ℕ), galProj (lo := S.P.lo) (hi := S.P.hi) N K (r - 2) (g_rhs τ) =
        galProj N K (r - 2) (fun q => -((csm τ q + cr τ q) * dxRaw (galSynth N K₁ r U1τ) q)) +
        galProj N K (r - 2) (F τ) := fun K =>
      galProj_add hlo hlt hN (by omega) hAt1_nn hAF_unif hAt1_c (hmLeRaw_mono_order (Nat.sub_le r 2) hAt1_h)
        (hF_cont τ hτE) (hmLeRaw_mono_order (Nat.sub_le r 2) (hF_unif τ hτE))
    have htr_diff : galProj (lo := S.P.lo) (hi := S.P.hi) N K₂ (r - 2) (fun q => -((csm τ q + cr τ q) * dxRaw (galSynth N K₂ r U2τ) q)) -
        galProj (lo := S.P.lo) (hi := S.P.hi) N K₂ (r - 2) (fun q => -((csm τ q + cr τ q) * dxRaw (galSynth N K₁ r U1τ) q)) =
        galProj (lo := S.P.lo) (hi := S.P.hi) N K₂ (r - 2) (fun q => -((csm τ q + cr τ q) * dxRaw (galSynth N K₂ (r - 2) (W (Set.projIcc s₀ s_e hs τ))) q)) := by
      obtain ⟨Pop2, _, _, _, hPop2_eq, _⟩ := exists_galPertOp hlo hlt (K := K₂) hN (by omega : 3 ≤ r - 2) measurableSet_Icc
        (rawPertOK_zero_mono (Nat.sub_le r 2) hpt)
      have h1 : galProj (lo := S.P.lo) (hi := S.P.hi) N K₂ (r - 2) (fun q => -((csm τ q + cr τ q) * dxRaw (galSynth N K₂ r U2τ) q)) =
          Pop2 τ (incl U2τ) := by
        have hsyn : galSynth N K₂ r U2τ = galSynth N K₂ (r - 2) (incl U2τ) :=
          funext fun q => (galSynth_inclCLM hlo hlt N K₂ (by omega) (Nat.sub_le r 2) U2τ q).symm
        rw [hsyn]; simpa only [add_zero] using (hPop2_eq τ hτE (incl U2τ)).symm
      have h2 : galProj (lo := S.P.lo) (hi := S.P.hi) N K₂ (r - 2) (fun q => -((csm τ q + cr τ q) * dxRaw (galSynth N K₁ r U1τ) q)) =
          Pop2 τ (incl (pad_r U1τ)) := by
        have hsyn : galSynth N K₁ r U1τ = galSynth N K₂ (r - 2) (incl (pad_r U1τ)) := funext fun q => by
          rw [← galSynth_galPadCLM hlo (by omega) hK U1τ q, ← galSynth_inclCLM hlo hlt N K₂ (by omega) (Nat.sub_le r 2)]
        rw [hsyn]; simpa only [add_zero] using (hPop2_eq τ hτE (incl (pad_r U1τ))).symm
      have h3 : galProj (lo := S.P.lo) (hi := S.P.hi) N K₂ (r - 2) (fun q => -((csm τ q + cr τ q) * dxRaw (galSynth N K₂ (r - 2) (W (Set.projIcc s₀ s_e hs τ))) q)) =
          Pop2 τ (W (Set.projIcc s₀ s_e hs τ)) := by
        simpa only [add_zero] using (hPop2_eq τ hτE (W (Set.projIcc s₀ s_e hs τ))).symm
      rw [h1, h2, h3, ← ContinuousLinearMap.map_sub (Pop2 τ), ← ContinuousLinearMap.map_sub incl]; rfl
    rw [htr2_eq, hF2_eq, htr1_eq, hF1_eq, hproj_G]
    dsimp only [tailGal]
    rw [hg_proj K₂, hg_proj K₁, map_add]
    calc (incl (galFlatOp hS N K₂ r hN hlamτ (B τ) U2τ) +
            galProj N K₂ (r - 2) (fun q => -((csm τ q + cr τ q) * dxRaw (galSynth N K₂ r U2τ) q)) +
            galProj N K₂ (r - 2) (F τ)) -
          (incl (pad_r (galFlatOp hS N K₁ r hN hlamτ (B τ) U1τ)) +
            pad_r2 (galProj N K₁ (r - 2) (fun q => -((csm τ q + cr τ q) * dxRaw (galSynth N K₁ r U1τ) q))) +
            pad_r2 (galProj N K₁ (r - 2) (F τ)))
        = (incl (galFlatOp hS N K₂ r hN hlamτ (B τ) U2τ) -
            incl (pad_r (galFlatOp hS N K₁ r hN hlamτ (B τ) U1τ))) +
          (galProj N K₂ (r - 2) (fun q => -((csm τ q + cr τ q) * dxRaw (galSynth N K₂ r U2τ) q)) -
            galProj N K₂ (r - 2) (fun q => -((csm τ q + cr τ q) * dxRaw (galSynth N K₁ r U1τ) q))) +
          ((galProj N K₂ (r - 2) (fun q => -((csm τ q + cr τ q) * dxRaw (galSynth N K₁ r U1τ) q)) +
              galProj N K₂ (r - 2) (F τ)) -
            (pad_r2 (galProj N K₁ (r - 2) (fun q => -((csm τ q + cr τ q) * dxRaw (galSynth N K₁ r U1τ) q))) +
              pad_r2 (galProj N K₁ (r - 2) (F τ)))) := by abel
      _ = _ := by rw [hflat_eq, htr_diff]
  have hW_bd := hbd2 hN hQ2 hP2 hs hlen hlam_cont hB_cont hlam_anti hB_anti hlam_all hB_all hwt_nn hwt_mono
    (rawPertOK_zero_mono (Nat.sub_le r 2) hpt) (by positivity) hG_cont hG_hm hG_meas W hW_zero hW_eq s hs_m
  have hK_Q : K_tail ≤ Q ^ C_k := by
    have hKpos : 0 < K_tail := by positivity
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hlog_le : Real.log K_tail ≤ Real.log Q * max (Real.log K_tail / Real.log 2) 0 := by
      have hlogQ : Real.log 2 ≤ Real.log Q := Real.log_le_log (by norm_num) hQ_ge2
      have h1 : Real.log K_tail / Real.log 2 ≤ max (Real.log K_tail / Real.log 2) 0 := le_max_left _ _
      have h2 := mul_le_mul_of_nonneg_right hlogQ (le_max_right (Real.log K_tail / Real.log 2) 0)
      have h3 : Real.log K_tail = Real.log 2 * (Real.log K_tail / Real.log 2) := by field_simp [hlog2.ne']
      nlinarith
    calc K_tail = Real.exp (Real.log K_tail) := (Real.exp_log hKpos).symm
      _ ≤ Real.exp (Real.log Q * max (Real.log K_tail / Real.log 2) 0) := Real.exp_le_exp.2 hlog_le
      _ = Q ^ (max (Real.log K_tail / Real.log 2) 0) := (Real.rpow_def_of_pos hQpos _).symm
      _ ≤ Q ^ C_k := Real.rpow_le_rpow_of_exponent_le hQ_ge1 (by dsimp [C_k]; linarith)
  have hwt_s : 0 ≤ wt s := hwt_nn s hs_m
  calc √(galNormSq hlo hlt N K₂ (r - 2) (W ⟨s, hs_m⟩))
      ≤ Q ^ CE2 * (K_tail * Q ^ CE1 * ((N : ℝ) / K₁) * AF) * wt s := hW_bd
    _ = (Q ^ CE2 * Q ^ CE1 * K_tail) * (((N : ℝ) / K₁) * AF * wt s) := by ring
    _ ≤ (Q ^ CE2 * Q ^ CE1 * Q ^ C_k) * (((N : ℝ) / K₁) * AF * wt s) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hK_Q (by positivity)) (by positivity)
    _ = Q ^ C_c * ((N : ℝ) / K₁) * AF * wt s := by
        rw [← Real.rpow_add hQpos, ← Real.rpow_add hQpos]; dsimp [C_c]; ring

/-! ### Section 3b: Canonical `earlyHighSol` and All Structural / Regularity / `MildSol` / `HmContOn` Properties -/

/-- Canonical infinite-mode high-frequency solution (`R = 0`) defined as the pointwise limit
as `K → ∞` of `galSynth N K r (galHighSolOf K)`. -/
def earlyHighSol (ϱ : GevreyBump) {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    {N r : ℕ} (hN : 1 ≤ N) (hr : 3 ≤ r) {s₀ s_e : ℝ} (hs : s₀ ≤ s_e)
    {lam B : ℝ → ℝ} (hlam_cont : ContinuousOn lam (Icc s₀ s_e))
    (hB_cont : ContinuousOn B (Icc s₀ s_e)) (hlam_pos : ∀ s ∈ Icc s₀ s_e, 0 < lam s)
    {ε : ℝ} {csm cr : ℝ → ℝ × ℝ → ℝ}
    (hpt : RawPertOK S.P.lo S.P.hi N r (Icc s₀ s_e) ε csm cr (fun _ _ _ => 0))
    {F : ℝ → ℝ × ℝ → ℝ} {AF : ℝ} (hAF : 0 ≤ AF)
    (hF_cont : ∀ s ∈ Icc s₀ s_e, ContinuousOn (F s) (univ ×ˢ S.P.E))
    (hF_hm : ∀ s ∈ Icc s₀ s_e, HmLeRaw (N : ℝ) S.P.lo S.P.hi r (F s) AF)
    (hF_meas : ∀ q : ℝ × ℝ, q.2 ∈ S.P.E → AEStronglyMeasurable (fun s => F s q) (volume.restrict (Icc s₀ s_e))) :
    ℝ → ℝ × ℝ → ℝ :=
  fun s q =>
    if h : s ∈ Icc s₀ s_e then
      limUnder atTop (fun K : ℕ =>
        galSynth N K r (galHighSolOf ϱ hS K hN hr hs hlam_cont hB_cont hlam_pos hpt hAF hF_cont hF_hm hF_meas ⟨s, h⟩) q)
    else 0

/-- `earlyHighSol` is independent of the regularity order `3 ≤ r₁ ≤ r₂`! -/
lemma earlyHighSol_order_eq (ϱ : GevreyBump) {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    {N r₁ r₂ : ℕ} (hN : 1 ≤ N) (hr₁ : 3 ≤ r₁) (hr : r₁ ≤ r₂) {s₀ s_e : ℝ} (hs : s₀ ≤ s_e)
    {lam B : ℝ → ℝ} (hlam_cont : ContinuousOn lam (Icc s₀ s_e))
    (hB_cont : ContinuousOn B (Icc s₀ s_e)) (hlam_pos : ∀ s ∈ Icc s₀ s_e, 0 < lam s)
    {ε : ℝ} {csm cr : ℝ → ℝ × ℝ → ℝ}
    (hpt : RawPertOK S.P.lo S.P.hi N r₂ (Icc s₀ s_e) ε csm cr (fun _ _ _ => 0))
    {F : ℝ → ℝ × ℝ → ℝ} {AF : ℝ} (hAF : 0 ≤ AF)
    (hF_cont : ∀ s ∈ Icc s₀ s_e, ContinuousOn (F s) (univ ×ˢ S.P.E))
    (hF_hm : ∀ s ∈ Icc s₀ s_e, HmLeRaw (N : ℝ) S.P.lo S.P.hi r₂ (F s) AF)
    (hF_meas : ∀ q : ℝ × ℝ, q.2 ∈ S.P.E → AEStronglyMeasurable (fun s => F s q) (volume.restrict (Icc s₀ s_e))) :
    earlyHighSol ϱ hS hN (by omega) hs hlam_cont hB_cont hlam_pos hpt hAF hF_cont hF_hm hF_meas =
    earlyHighSol ϱ hS hN hr₁ hs hlam_cont hB_cont hlam_pos (rawPertOK_zero_mono hr hpt) hAF hF_cont
      (fun s hm => hmLeRaw_mono_order hr (hF_hm s hm)) hF_meas := by
  funext s q
  unfold earlyHighSol
  by_cases hs_m : s ∈ Icc s₀ s_e
  · simp only [hs_m, ↓reduceDIte]
    congr 1; funext K
    rw [← galHighSolOf_inclCLM ϱ hS K hN hr₁ hr hs hlam_cont hB_cont hlam_pos hpt hAF hF_cont hF_hm hF_meas ⟨s, hs_m⟩,
      galSynth_inclCLM hS.strip.lo_pos hS.strip.lo_lt_hi N K (by omega) hr]
  · simp only [hs_m, ↓reduceDIte]

/-- `earlyHighSol` is independent of the choice of bound `AF` for the same `F`. -/
lemma earlyHighSol_bound_indep (ϱ : GevreyBump) {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    {N r : ℕ} (hN : 1 ≤ N) (hr : 3 ≤ r) {s₀ s_e : ℝ} (hs : s₀ ≤ s_e)
    {lam B : ℝ → ℝ} (hlam_cont : ContinuousOn lam (Icc s₀ s_e))
    (hB_cont : ContinuousOn B (Icc s₀ s_e)) (hlam_pos : ∀ s ∈ Icc s₀ s_e, 0 < lam s)
    {ε : ℝ} {csm cr : ℝ → ℝ × ℝ → ℝ}
    (hpt : RawPertOK S.P.lo S.P.hi N r (Icc s₀ s_e) ε csm cr (fun _ _ _ => 0))
    {F : ℝ → ℝ × ℝ → ℝ} {A₁ A₂ : ℝ} (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂)
    (hF_cont : ∀ s ∈ Icc s₀ s_e, ContinuousOn (F s) (univ ×ˢ S.P.E))
    (hF_hm₁ : ∀ s ∈ Icc s₀ s_e, HmLeRaw (N : ℝ) S.P.lo S.P.hi r (F s) A₁)
    (hF_hm₂ : ∀ s ∈ Icc s₀ s_e, HmLeRaw (N : ℝ) S.P.lo S.P.hi r (F s) A₂)
    (hF_meas : ∀ q : ℝ × ℝ, q.2 ∈ S.P.E → AEStronglyMeasurable (fun s => F s q) (volume.restrict (Icc s₀ s_e))) :
    earlyHighSol ϱ hS hN hr hs hlam_cont hB_cont hlam_pos hpt hA₁ hF_cont hF_hm₁ hF_meas =
    earlyHighSol ϱ hS hN hr hs hlam_cont hB_cont hlam_pos hpt hA₂ hF_cont hF_hm₂ hF_meas := by
  funext s q
  unfold earlyHighSol
  by_cases hs_m : s ∈ Icc s₀ s_e
  · simp only [hs_m, ↓reduceDIte]
    refine congrArg (limUnder atTop) (funext fun K => ?_)
    have hU : galHighSolOf ϱ hS K hN hr hs hlam_cont hB_cont hlam_pos hpt hA₁ hF_cont hF_hm₁ hF_meas =
        galHighSolOf ϱ hS K hN hr hs hlam_cont hB_cont hlam_pos hpt hA₂ hF_cont hF_hm₂ hF_meas :=
      galHighSolOf_unique ϱ hS K hN hr hs hlam_cont hB_cont hlam_pos hpt hA₂ hF_cont hF_hm₂ hF_meas _
        (galHighSolOf_zero _ _ _ _ _ _ _ _ _ _ _ _ _ _) (galHighSolOf_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _)
    rw [hU]
  · simp only [hs_m, ↓reduceDIte]

/-- Pointwise `L^∞` bound from `HmLeRaw N lo hi 2` via `cyl_sobolev_Ck_embedding` at `k = 0`. -/
lemma abs_le_of_hmLeRaw_two {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi) :
    ∃ C_0 : ℝ, 0 < C_0 ∧ ∀ {N : ℕ} (_hN : 1 ≤ N) {f : ℝ × ℝ → ℝ} {A : ℝ} (_hA : 0 ≤ A),
      PerXRaw (N : ℝ) f → ContinuousOn f (univ ×ˢ symE lo hi) → HmLeRaw (N : ℝ) lo hi 2 f A →
      ∀ q ∈ (univ : Set ℝ) ×ˢ symE lo hi, |f q| ≤ C_0 * A := by
  obtain ⟨C_0, hC0_pos, hC0⟩ := cyl_sobolev_Ck_embedding hlo hlt 0
  refine ⟨C_0, hC0_pos, fun hN f A hA hper hfc hfh q hq => ?_⟩
  have h1 := (hC0 _ f A hN hA hper hfc hfh).2 0 le_rfl q hq
  rwa [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs] at h1

lemma hasDerivAt_galSynth_x {lo hi : ℝ} (hlo : 0 < lo) (N K : ℕ) {r : ℕ} (hr : 1 ≤ r)
    (U : GalH lo hi N K r) (x y : ℝ) :
    HasDerivAt (fun z => galSynth N K r U (z, y)) (galSynth N K r (galDxCLM N K r U) (x, y)) x := by
  by_cases hy : y ∈ symE lo hi
  · rw [galSynth_of_mem N K r (galDxCLM N K r U) hy]
    have hfun : (fun z => galSynth N K r U (z, y)) = fun z =>
        ∑ n : {n : ℕ // n ∈ highFinset N K},
          (H1D.derivRep lo hi r (U n).1 0 y * cos ((n.1 : ℝ) * z / N) +
           H1D.derivRep lo hi r (U n).2 0 y * sin ((n.1 : ℝ) * z / N)) :=
      funext fun z => galSynth_of_mem N K r U hy
    rw [hfun]
    refine HasDerivAt.fun_sum fun n _ => ?_
    have harg : ∀ z : ℝ, (n.1 : ℝ) * z / N = ((n.1 : ℝ) / N) * z := fun z => by ring
    simp_rw [harg]
    have hd := hasDerivAt_trigPair ((n.1 : ℝ) / N)
      (H1D.derivRep lo hi r (U n).1 0 y) (H1D.derivRep lo hi r (U n).2 0 y) x
    rw [galDxCLM_apply, H1D.derivRep_smul_pt hlo r _ (U n).2 (by omega) hy,
      H1D.derivRep_smul_pt hlo r _ (U n).1 (by omega) hy]
    convert hd using 1; ring
  · have hfun : (fun z => galSynth N K r U (z, y)) = fun _ => (0 : ℝ) :=
      funext fun z => by unfold galSynth; simp [hy]
    rw [hfun]; unfold galSynth; simp only [hy, ↓reduceIte]; exact hasDerivAt_const x 0

/-- Uniform convergence of `galSynth N K r (U_K s)` to `earlyHighSol s` AND of `dxRaw (galSynth U_K s)`
to `dxRaw (earlyHighSol s)` at rate `O(N / K)`, plus `HmLeRaw (r - 2)` rate `O(N / K)` (`r ≥ 6`)! -/
theorem earlyHighSol_approx_rates (ϱ : GevreyBump) {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    {r : ℕ} (hr : 6 ≤ r) {C_lam_pow C_B_pow : ℝ} (hCLp : 0 ≤ C_lam_pow) (hCBp : 0 ≤ C_B_pow) :
    ∃ P_min C_c C_0 Q_min : ℝ, 2 ≤ Q_min ∧ 0 ≤ C_c ∧ 0 < C_0 ∧
      ∀ {N : ℕ} (hN : 1 ≤ N) {Q P s₀ s_e : ℝ},
        Q_min ≤ Q → P_min ≤ P → ∀ (hs : s₀ ≤ s_e), s_e - s₀ ≤ Q ^ 2 →
        ∀ {lam B wt : ℝ → ℝ},
          AntitoneOn lam (Icc s₀ s_e) → AntitoneOn B (Icc s₀ s_e) →
          (∀ s ∈ Icc s₀ s_e, 0 < lam s ∧ (5 / 4 : ℝ) * S.lamC ≤ (3 / 2 : ℝ) * lam s ∧ lam s ≤ Q ^ C_lam_pow) →
          (∀ s ∈ Icc s₀ s_e, 0 ≤ B s ∧ B s ≤ Q ^ C_B_pow) →
          (∀ s ∈ Icc s₀ s_e, 0 ≤ wt s) → MonotoneOn wt (Icc s₀ s_e) →
          ∀ {csm cr : ℝ → ℝ × ℝ → ℝ}
            (hpt : RawPertOK S.P.lo S.P.hi N r (Icc s₀ s_e) (Q ^ (-P)) csm cr (fun _ _ _ => 0))
            {F : ℝ → ℝ × ℝ → ℝ} {AF : ℝ} (_hAF : 0 ≤ AF)
            (hF_cont : ∀ s ∈ Icc s₀ s_e, ContinuousOn (F s) (univ ×ˢ S.P.E))
            (_hF_hm : ∀ s ∈ Icc s₀ s_e, HmLeRaw (N : ℝ) S.P.lo S.P.hi r (F s) (AF * wt s))
            (hF_meas : ∀ q : ℝ × ℝ, q.2 ∈ S.P.E → AEStronglyMeasurable (fun s => F s q) (volume.restrict (Icc s₀ s_e)))
            (hlam_cont : ContinuousOn lam (Icc s₀ s_e)) (hB_cont : ContinuousOn B (Icc s₀ s_e))
            (hlam_pos : ∀ s ∈ Icc s₀ s_e, 0 < lam s)
            (hF_unif : ∀ s ∈ Icc s₀ s_e, HmLeRaw (N : ℝ) S.P.lo S.P.hi r (F s) (AF * wt s_e))
            (hAF_unif : 0 ≤ AF * wt s_e),
            let f := earlyHighSol ϱ hS hN (by omega) hs hlam_cont hB_cont hlam_pos hpt hAF_unif hF_cont hF_unif hF_meas
            let fK : ℕ → ℝ → ℝ × ℝ → ℝ := fun K s q =>
              if h : s ∈ Icc s₀ s_e then
                galSynth N K r (galHighSolOf ϱ hS K hN (by omega) hs hlam_cont hB_cont hlam_pos hpt hAF_unif hF_cont hF_unif hF_meas ⟨s, h⟩) q
              else 0
            -- (1) Pointwise limit `fK K s q → f s q`
            (∀ s ∈ Icc s₀ s_e, ∀ q : ℝ × ℝ, Tendsto (fun K => fK K s q) atTop (𝓝 (f s q))) ∧
            -- (2) Uniform `L^∞` convergence rate `O(N / K)`
            (∀ K ≥ 2 * N, ∀ s ∈ Icc s₀ s_e, ∀ q ∈ (univ : Set ℝ) ×ˢ S.P.E,
              |fK K s q - f s q| ≤ C_0 * Q ^ C_c * ((N : ℝ) / K) * AF * wt s) ∧
            -- (3) Continuity, periodicity, and `f s₀ = 0`
            (∀ s ∈ Icc s₀ s_e, ContinuousOn (f s) (univ ×ˢ S.P.E) ∧ PerXRaw (N : ℝ) (f s)) ∧
            (∀ q : ℝ × ℝ, f s₀ q = 0) ∧
            -- (4) `HmLeRaw (r - 2)` convergence rate `O(N / K)`
            (∀ K ≥ 2 * N, ∀ s ∈ Icc s₀ s_e,
              HmLeRaw (N : ℝ) S.P.lo S.P.hi (r - 2) (fun q => fK K s q - f s q) (Q ^ C_c * ((N : ℝ) / K) * AF * wt s)) ∧
            -- (5) Uniform `dxRaw` convergence rate `O(N / K)` and `HmLeRaw (r - 3)` rate `O(N / K)`
            (∀ K ≥ 2 * N, ∀ s ∈ Icc s₀ s_e, ∀ q ∈ (univ : Set ℝ) ×ˢ S.P.E,
              |dxRaw (fK K s) q - dxRaw (f s) q| ≤ C_0 * Q ^ C_c * ((N : ℝ) / K) * AF * wt s) ∧
            (∀ K ≥ 2 * N, ∀ s ∈ Icc s₀ s_e,
              ContinuousOn (dxRaw (f s)) (univ ×ˢ S.P.E) ∧
              HmLeRaw (N : ℝ) S.P.lo S.P.hi (r - 3) (fun q => dxRaw (fK K s) q - dxRaw (f s) q)
                (Q ^ C_c * ((N : ℝ) / K) * AF * wt s)) := by
  have hlo := hS.strip.lo_pos
  have hlt := hS.strip.lo_lt_hi
  obtain ⟨P_min, C_c, Q_min, hQmin2, hCc_nn, hcauchy⟩ := galHighSolOf_cauchy ϱ hS hr hCLp hCBp
  obtain ⟨C_0, hC0_pos, hC0⟩ := abs_le_of_hmLeRaw_two hlo hlt
  refine ⟨P_min, C_c, C_0, Q_min, hQmin2, hCc_nn, hC0_pos, ?_⟩
  intro N hN Q P s₀ s_e hQ hP hs hlen lam B wt hlam_anti hB_anti hlam_all hB_all hwt_nn hwt_mono
    csm cr hpt F AF hAF hF_cont hF_hm hF_meas hlam_cont hB_cont hlam_pos hF_unif hAF_unif
  have hQpos : 0 < Q := by linarith
  set f := earlyHighSol ϱ hS hN (by omega) hs hlam_cont hB_cont hlam_pos hpt hAF_unif hF_cont hF_unif hF_meas
  set fK : ℕ → ℝ → ℝ × ℝ → ℝ := fun K s q =>
    if h : s ∈ Icc s₀ s_e then
      galSynth N K r (galHighSolOf ϱ hS K hN (by omega) hs hlam_cont hB_cont hlam_pos hpt hAF_unif hF_cont hF_unif hF_meas ⟨s, h⟩) q
    else 0
  have hfK_eq_fn : ∀ K s (hs_m : s ∈ Icc s₀ s_e), fK K s =
      galSynth N K r (galHighSolOf ϱ hS K hN (by omega) hs hlam_cont hB_cont hlam_pos hpt hAF_unif hF_cont hF_unif hF_meas ⟨s, hs_m⟩) :=
    fun K s hs_m => funext fun p => by dsimp only [fK]; simp only [hs_m, ↓reduceDIte]
  have hfK_eq_fn : ∀ K s (hs_m : s ∈ Icc s₀ s_e), fK K s =
      galSynth N K r (galHighSolOf ϱ hS K hN (by omega) hs hlam_cont hB_cont hlam_pos hpt hAF_unif hF_cont hF_unif hF_meas ⟨s, hs_m⟩) :=
    fun K s hs_m => funext fun p => by dsimp only [fK]; simp only [hs_m, ↓reduceDIte]
  -- Pairwise Cauchy bounds in `HmLeRaw (r - 2)`, `L^∞`, `dxRaw` `HmLeRaw (r - 3)`, and `dxRaw` `L^∞`
  have hdiff_hm : ∀ K₁ K₂ : ℕ, 2 * N ≤ K₁ → K₁ ≤ K₂ → ∀ s ∈ Icc s₀ s_e,
      HmLeRaw (N : ℝ) S.P.lo S.P.hi (r - 2) (fun q => fK K₂ s q - fK K₁ s q) (Q ^ C_c * ((N : ℝ) / K₁) * AF * wt s) ∧
      HmLeRaw (N : ℝ) S.P.lo S.P.hi (r - 3) (fun q => dxRaw (fK K₂ s) q - dxRaw (fK K₁ s) q)
        (Q ^ C_c * ((N : ℝ) / K₁) * AF * wt s) := by
    intro K₁ K₂ hK₁ hK s hs_m
    set U₁ := galHighSolOf ϱ hS K₁ hN (by omega) hs hlam_cont hB_cont hlam_pos hpt hAF_unif hF_cont hF_unif hF_meas ⟨s, hs_m⟩
    set U₂ := galHighSolOf ϱ hS K₂ hN (by omega) hs hlam_cont hB_cont hlam_pos hpt hAF_unif hF_cont hF_unif hF_meas ⟨s, hs_m⟩
    set W := galInclCLM hlo hlt N K₂ (Nat.sub_le r 2) (U₂ - galPadCLM hK U₁)
    have hW_bd := hcauchy hN hK₁ hK hQ hP hs hlen hlam_anti hB_anti hlam_all hB_all hwt_nn hwt_mono hpt
      hAF hF_cont hF_hm hF_meas hlam_cont hB_cont hlam_pos hF_unif hAF_unif s hs_m
    have hsyn_W : (fun q => fK K₂ s q - fK K₁ s q) = galSynth N K₂ (r - 2) W := funext fun q => by
      dsimp only [fK, W]; simp only [hs_m, ↓reduceDIte]
      rw [galSynth_inclCLM hlo hlt N K₂ (by omega) (Nat.sub_le r 2),
        galSynth_sub hlo hlt N K₂ (by omega), galSynth_galPadCLM hlo (by omega) hK U₁ q]
    have hdx_W : (fun q => dxRaw (fK K₂ s) q - dxRaw (fK K₁ s) q) =
        galSynth N K₂ (r - 3) (galInclCLM hlo hlt N K₂ (show r - 3 ≤ r - 2 by omega) (galDxCLM N K₂ (r - 2) W)) := by
      funext q
      have h1 : fK K₂ s = galSynth N K₂ r U₂ := hfK_eq_fn K₂ s hs_m
      have h2 : fK K₁ s = galSynth N K₁ r U₁ := hfK_eq_fn K₁ s hs_m
      rw [h1, h2, dxRaw_galSynth hlo N K₂ (by omega) U₂ q, dxRaw_galSynth hlo N K₁ (by omega) U₁ q,
        galSynth_inclCLM hlo hlt N K₂ (by omega) (show r - 3 ≤ r - 2 by omega)]
      have hdx_sub : galSynth N K₂ (r - 2) (galDxCLM N K₂ (r - 2) W) q =
          galSynth N K₂ r (galDxCLM N K₂ r U₂) q - galSynth N K₁ r (galDxCLM N K₁ r U₁) q := by
        have hcomm : galDxCLM N K₂ (r - 2) W =
            galInclCLM hlo hlt N K₂ (Nat.sub_le r 2) (galDxCLM N K₂ r (U₂ - galPadCLM hK U₁)) := by
          funext n; refine Prod.ext ?_ ?_ <;> simp [galDxCLM, galInclCLM, W, map_smul, map_neg]
        rw [hcomm, galSynth_inclCLM hlo hlt N K₂ (by omega) (Nat.sub_le r 2), ContinuousLinearMap.map_sub,
          galSynth_sub hlo hlt N K₂ (by omega)]
        congr 1
        have hdp : galDxCLM N K₂ r (galPadCLM hK U₁) = galPadCLM hK (galDxCLM N K₁ r U₁) := by
          funext n; by_cases hn : n.1 ∈ highFinset N K₁ <;> simp [galDxCLM, galPadCLM, hn]
        rw [hdp, galSynth_galPadCLM hlo (by omega) hK]
      exact hdx_sub.symm
    refine ⟨?_, ?_⟩
    · rw [hsyn_W]
      exact hmLeRaw_mono_bound (Real.sqrt_nonneg _) hW_bd
        (hmLeRaw_galSynth_galNormSq hlo hlt hN (by omega : 1 ≤ r - 2) W)
    · rw [hdx_W]
      have hdx_sq : √(galNormSq hlo hlt N K₂ (r - 3)
          (galInclCLM hlo hlt N K₂ (show r - 3 ≤ r - 2 by omega) (galDxCLM N K₂ (r - 2) W))) ≤
          √(galNormSq hlo hlt N K₂ (r - 2) W) := by
        have hidx : r - 2 - 1 = r - 3 := by omega
        have hg := galNormSq_incl_galDx_le hlo hlt (by omega : 1 ≤ r - 2) W
        exact Real.sqrt_le_sqrt (by convert hg using 2)
      exact hmLeRaw_mono_bound (Real.sqrt_nonneg _) (hdx_sq.trans hW_bd)
        (hmLeRaw_galSynth_galNormSq hlo hlt hN (by omega : 1 ≤ r - 3) _)
  have hdiff_unif : ∀ K₁ K₂ : ℕ, 2 * N ≤ K₁ → K₁ ≤ K₂ → ∀ s ∈ Icc s₀ s_e, ∀ q ∈ (univ : Set ℝ) ×ˢ S.P.E,
      |fK K₂ s q - fK K₁ s q| ≤ C_0 * Q ^ C_c * ((N : ℝ) / K₁) * AF * wt s ∧
      |dxRaw (fK K₂ s) q - dxRaw (fK K₁ s) q| ≤ C_0 * Q ^ C_c * ((N : ℝ) / K₁) * AF * wt s := by
    intro K₁ K₂ hK₁ hK s hs_m q hq
    have hwt_s := hwt_nn s hs_m
    obtain ⟨hhm1, hhm2⟩ := hdiff_hm K₁ K₂ hK₁ hK s hs_m
    have hf1_eq := hfK_eq_fn K₁ s hs_m
    have hf2_eq := hfK_eq_fn K₂ s hs_m
    have hper1 : PerXRaw (N : ℝ) (fun p => fK K₂ s p - fK K₁ s p) := fun p => by
      change fK K₂ s (p.1 + 2 * π * N, p.2) - fK K₁ s (p.1 + 2 * π * N, p.2) = fK K₂ s p - fK K₁ s p
      rw [hf1_eq, hf2_eq, perXRaw_galSynth hN _ p, perXRaw_galSynth hN _ p]
    have hc1 : ContinuousOn (fun p => fK K₂ s p - fK K₁ s p) (univ ×ˢ S.P.E) := by
      rw [hf1_eq, hf2_eq]
      exact (continuousOn_galSynth hlo hlt N K₂ (by omega) _).sub (continuousOn_galSynth hlo hlt N K₁ (by omega) _)
    have hdx_per : PerXRaw (N : ℝ) (fun p => dxRaw (fK K₂ s) p - dxRaw (fK K₁ s) p) := fun p => by
      change dxRaw (fK K₂ s) (p.1 + 2 * π * N, p.2) - dxRaw (fK K₁ s) (p.1 + 2 * π * N, p.2) =
        dxRaw (fK K₂ s) p - dxRaw (fK K₁ s) p
      rw [hf1_eq, hf2_eq, dxRaw_galSynth hlo N K₂ (by omega), dxRaw_galSynth hlo N K₁ (by omega),
        dxRaw_galSynth hlo N K₂ (by omega), dxRaw_galSynth hlo N K₁ (by omega),
        perXRaw_galSynth hN _ p, perXRaw_galSynth hN _ p]
    have hdx_c : ContinuousOn (fun p => dxRaw (fK K₂ s) p - dxRaw (fK K₁ s) p) (univ ×ˢ S.P.E) := by
      have heq : (fun p => dxRaw (fK K₂ s) p - dxRaw (fK K₁ s) p) =
          fun p => galSynth N K₂ r (galDxCLM N K₂ r _) p - galSynth N K₁ r (galDxCLM N K₁ r _) p := funext fun p => by
        rw [hf1_eq, hf2_eq, dxRaw_galSynth hlo N K₂ (by omega), dxRaw_galSynth hlo N K₁ (by omega)]
      rw [heq]
      exact (continuousOn_galSynth hlo hlt N K₂ (by omega) _).sub (continuousOn_galSynth hlo hlt N K₁ (by omega) _)
    refine ⟨(hC0 hN (by positivity) hper1 hc1 (hmLeRaw_mono_order (by omega) hhm1) q hq).trans_eq (by ring),
      (hC0 hN (by positivity) hdx_per hdx_c (hmLeRaw_mono_order (by omega) hhm2) q hq).trans_eq (by ring)⟩
  -- Pointwise Cauchy & convergence for `fK`
  have hlim_f : ∀ s ∈ Icc s₀ s_e, ∀ q : ℝ × ℝ, Tendsto (fun K => fK K s q) atTop (𝓝 (f s q)) := by
    intro s hs_m q
    by_cases hq : q.2 ∈ S.P.E
    · have hcauchy_pt : CauchySeq (fun K => fK K s q) := by
        rw [Metric.cauchySeq_iff]
        intro ε hε
        have hwt_s := hwt_nn s hs_m
        set M_pt : ℝ := C_0 * Q ^ C_c * (N : ℝ) * AF * wt s
        obtain ⟨K₀, hK₀⟩ := exists_nat_gt (max (2 * (N : ℝ)) (M_pt / ε))
        refine ⟨max (2 * N) K₀, fun K₁ h1 K₂ h2 => ?_⟩
        rw [Real.dist_eq]
        have hle_min : ∀ a b : ℕ, max (2 * N) K₀ ≤ a → a ≤ b → |fK b s q - fK a s q| < ε := fun a b ha hab => by
          have ha2N : 2 * N ≤ a := (le_max_left _ _).trans ha
          have haK0 : K₀ ≤ a := (le_max_right _ _).trans ha
          have hapos : (0 : ℝ) < a := Nat.cast_pos.2 (by omega)
          have hba := (hdiff_unif a b ha2N hab s hs_m q ⟨mem_univ _, hq⟩).1
          have hM_lt : M_pt / (a : ℝ) < ε := by
            rw [div_lt_iff₀ hapos]
            have hK0_gt : M_pt / ε < (a : ℝ) :=
              lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hK₀ (Nat.cast_le.2 haK0))
            have h1' := (div_lt_iff₀ hε).1 hK0_gt
            nlinarith
          have hrew : C_0 * Q ^ C_c * ((N : ℝ) / a) * AF * wt s = M_pt / (a : ℝ) := by dsimp [M_pt]; ring
          linarith
        rcases le_total K₁ K₂ with h12 | h21
        · rw [abs_sub_comm]; exact hle_min K₁ K₂ h1 h12
        · exact hle_min K₂ K₁ h2 h21
      obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete hcauchy_pt
      have hlim_eq : f s q = limUnder atTop (fun K => fK K s q) := by
        dsimp only [f, earlyHighSol, fK]; simp only [hs_m, ↓reduceDIte]
      rw [hlim_eq, hl.limUnder_eq]; exact hl
    · have hzero : ∀ K, fK K s q = 0 := fun K => by
        rw [hfK_eq_fn K s hs_m]; unfold galSynth; exact ite_eq_right_iff.2 fun h => (hq h).elim
      have hlim0 : Tendsto (fun K => fK K s q) atTop (𝓝 0) := by
        simp only [hzero]; exact tendsto_const_nhds
      have hf0 : f s q = 0 := by
        have h1 : f s q = limUnder atTop (fun K => fK K s q) := by
          dsimp only [f, earlyHighSol, fK]; simp only [hs_m, ↓reduceDIte]
        rw [h1]; exact hlim0.limUnder_eq
      rw [hf0]; exact hlim0
  -- Uniform convergence rate `|fK K s q - f s q| ≤ C_0 * Q^C_c * (N/K) * AF * wt s`
  have hunif_f : ∀ K ≥ 2 * N, ∀ s ∈ Icc s₀ s_e, ∀ q ∈ (univ : Set ℝ) ×ˢ S.P.E,
      |fK K s q - f s q| ≤ C_0 * Q ^ C_c * ((N : ℝ) / K) * AF * wt s := by
    intro K hK s hs_m q hq
    have hlim : Tendsto (fun K₂ => |fK K₂ s q - fK K s q|) atTop (𝓝 |f s q - fK K s q|) :=
      ((hlim_f s hs_m q).sub_const _).abs
    rw [abs_sub_comm]
    refine le_of_tendsto hlim ?_
    filter_upwards [eventually_ge_atTop K] with K₂ hK₂
    exact (hdiff_unif K K₂ hK hK₂ s hs_m q hq).1
  -- Continuity, periodicity, and `f s₀ = 0`
  have hcont_per : ∀ s ∈ Icc s₀ s_e, ContinuousOn (f s) (univ ×ˢ S.P.E) ∧ PerXRaw (N : ℝ) (f s) := by
    intro s hs_m
    refine ⟨?_, ?_⟩
    · rw [Metric.continuousOn_iff]
      intro q hq ε hε
      have hwt_s := hwt_nn s hs_m
      set M_pt : ℝ := C_0 * Q ^ C_c * (N : ℝ) * AF * wt s
      obtain ⟨K, hK⟩ := exists_nat_gt (max (2 * (N : ℝ)) (3 * M_pt / ε))
      have hK2N : 2 * N ≤ K := by
        have : (2 * (N : ℝ)) < (K : ℝ) := lt_of_le_of_lt (le_max_left _ _) hK
        exact_mod_cast this.le
      have hKpos : (0 : ℝ) < K := Nat.cast_pos.2 (by omega)
      have hbd_K : C_0 * Q ^ C_c * ((N : ℝ) / K) * AF * wt s < ε / 3 := by
        have h1 : 3 * M_pt / ε < (K : ℝ) := lt_of_le_of_lt (le_max_right _ _) hK
        have h2 := (div_lt_iff₀ hε).1 h1
        have hrew : C_0 * Q ^ C_c * ((N : ℝ) / K) * AF * wt s = M_pt / (K : ℝ) := by dsimp [M_pt]; ring
        rw [hrew, div_lt_iff₀ hKpos]; linarith
      have hKc : ContinuousOn (fK K s) (univ ×ˢ S.P.E) := by
        rw [hfK_eq_fn K s hs_m]; exact continuousOn_galSynth hlo hlt N K (by omega) _
      obtain ⟨δ, hδ, hδ_c⟩ := Metric.continuousOn_iff.1 hKc q hq (ε / 3) (by linarith)
      refine ⟨δ, hδ, fun p hp hdist => ?_⟩
      rw [Real.dist_eq]
      have h1 := hunif_f K hK2N s hs_m p hp
      have h2 := hunif_f K hK2N s hs_m q hq
      have h3 := hδ_c p hp hdist; rw [Real.dist_eq] at h3
      have htri : |f s p - f s q| ≤ |fK K s p - f s p| + |fK K s p - fK K s q| + |fK K s q - f s q| := by
        calc |f s p - f s q| = |-(fK K s p - f s p) + (fK K s p - fK K s q) + (fK K s q - f s q)| := by ring_nf
          _ ≤ |-(fK K s p - f s p) + (fK K s p - fK K s q)| + |fK K s q - f s q| := abs_add_le _ _
          _ ≤ |-(fK K s p - f s p)| + |fK K s p - fK K s q| + |fK K s q - f s q| := by linarith [abs_add_le (-(fK K s p - f s p)) (fK K s p - fK K s q)]
          _ = _ := by rw [abs_neg]
      linarith
    · intro q
      have hperK : ∀ K, fK K s (q.1 + 2 * π * N, q.2) = fK K s q := fun K => by
        dsimp only [fK]; simp only [hs_m, ↓reduceDIte]; exact perXRaw_galSynth hN _ q
      exact tendsto_nhds_unique ((hlim_f s hs_m (q.1 + 2 * π * N, q.2)).congr fun K => hperK K) (hlim_f s hs_m q)
  have hf0 : ∀ q : ℝ × ℝ, f s₀ q = 0 := fun q => by
    have hK0 : ∀ K, fK K s₀ q = 0 := fun K => by
      dsimp only [fK]; simp only [left_mem_Icc.2 hs, ↓reduceDIte, galHighSolOf_zero]
      exact galSynth_zero hlo hlt N K (by omega) q
    exact tendsto_nhds_unique (hlim_f s₀ (left_mem_Icc.2 hs) q) (by simpa only [hK0] using tendsto_const_nhds)
  -- `HmLeRaw (r - 2)` rate via `hmLeRaw_of_tendsto_uniform`!
  have hhm_rate : ∀ K ≥ 2 * N, ∀ s ∈ Icc s₀ s_e,
      HmLeRaw (N : ℝ) S.P.lo S.P.hi (r - 2) (fun q => fK K s q - f s q) (Q ^ C_c * ((N : ℝ) / K) * AF * wt s) := by
    intro K hK s hs_m
    have hwt_s := hwt_nn s hs_m
    have hfc_diff : ContinuousOn (fun q => fK K s q - f s q) (univ ×ˢ S.P.E) := by
      have hKc : ContinuousOn (fK K s) (univ ×ˢ S.P.E) := by
        rw [hfK_eq_fn K s hs_m]; exact continuousOn_galSynth hlo hlt N K (by omega) _
      exact hKc.sub (hcont_per s hs_m).1
    refine hmLeRaw_of_tendsto_uniform (Nat.cast_pos.2 (by omega)) hlo hlt (by positivity)
      (Cn := fun _ => Q ^ C_c * ((N : ℝ) / K) * AF * wt s) tendsto_const_nhds hfc_diff
      (fn := fun k q => fK K s q - fK (K + k) s q)
      (fun k => by
        have h1 := (hdiff_hm K (K + k) hK (Nat.le_add_right K k) s hs_m).1
        have hneg := hmLeRaw_smul (-1 : ℝ) (by positivity) h1
        rw [abs_neg, abs_one, one_mul] at hneg
        have hfn : (fun q => fK K s q - fK (K + k) s q) = fun q => (-1 : ℝ) * (fK (K + k) s q - fK K s q) :=
          funext fun q => by ring
        rwa [hfn])
      (fun ε hε => by
        set M_pt : ℝ := C_0 * Q ^ C_c * (N : ℝ) * AF * wt s
        obtain ⟨k₀, hk₀⟩ := exists_nat_gt (M_pt / ε)
        refine ⟨k₀, fun k hk q hq => ?_⟩
        have hrew : (fK K s q - fK (K + k) s q) - (fK K s q - f s q) = -(fK (K + k) s q - f s q) := by ring
        rw [hrew, abs_neg]
        refine (hunif_f (K + k) (by omega) s hs_m q hq).trans ?_
        have hKk_pos : (0 : ℝ) < (K + k : ℕ) := Nat.cast_pos.2 (by omega)
        have hrew2 : C_0 * Q ^ C_c * ((N : ℝ) / (K + k : ℕ)) * AF * wt s = M_pt / (K + k : ℕ) := by dsimp [M_pt]; ring
        rw [hrew2, div_le_iff₀ hKk_pos]
        have h1 : M_pt / ε < (K + k : ℕ) := lt_of_lt_of_le hk₀ (by exact_mod_cast (hk.trans (Nat.le_add_left k K)))
        have h2 := (div_lt_iff₀ hε).1 h1; linarith)
  -- Uniform convergence of `dxRaw (fK K s)` to `dxRaw (f s)` via FTC!
  have hdx_all : ∀ s ∈ Icc s₀ s_e,
      ContinuousOn (dxRaw (f s)) (univ ×ˢ S.P.E) ∧
      (∀ K ≥ 2 * N, ∀ q ∈ (univ : Set ℝ) ×ˢ S.P.E,
        |dxRaw (fK K s) q - dxRaw (f s) q| ≤ C_0 * Q ^ C_c * ((N : ℝ) / K) * AF * wt s) ∧
      (∀ K ≥ 2 * N, HmLeRaw (N : ℝ) S.P.lo S.P.hi (r - 3) (fun q => dxRaw (fK K s) q - dxRaw (f s) q)
        (Q ^ C_c * ((N : ℝ) / K) * AF * wt s)) := by
    intro s hs_m
    have hwt_s := hwt_nn s hs_m
    let g : ℝ × ℝ → ℝ := fun q => limUnder atTop (fun K => dxRaw (fK K s) q)
    have hg_lim : ∀ q ∈ (univ : Set ℝ) ×ˢ S.P.E, Tendsto (fun K => dxRaw (fK K s) q) atTop (𝓝 (g q)) := by
      intro q hq
      have hcauchy_pt : CauchySeq (fun K => dxRaw (fK K s) q) := by
        rw [Metric.cauchySeq_iff]
        intro ε hε
        set M_pt : ℝ := C_0 * Q ^ C_c * (N : ℝ) * AF * wt s
        obtain ⟨K₀, hK₀⟩ := exists_nat_gt (max (2 * (N : ℝ)) (M_pt / ε))
        refine ⟨max (2 * N) K₀, fun K₁ h1 K₂ h2 => ?_⟩
        rw [Real.dist_eq]
        have hle_min : ∀ a b : ℕ, max (2 * N) K₀ ≤ a → a ≤ b → |dxRaw (fK b s) q - dxRaw (fK a s) q| < ε := fun a b ha hab => by
          have ha2N : 2 * N ≤ a := (le_max_left _ _).trans ha
          have haK0 : K₀ ≤ a := (le_max_right _ _).trans ha
          have hapos : (0 : ℝ) < a := Nat.cast_pos.2 (by omega)
          have hba := (hdiff_unif a b ha2N hab s hs_m q hq).2
          have hM_lt : M_pt / (a : ℝ) < ε := by
            rw [div_lt_iff₀ hapos]
            have hK0_gt : M_pt / ε < (a : ℝ) :=
              lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hK₀ (Nat.cast_le.2 haK0))
            have h1' := (div_lt_iff₀ hε).1 hK0_gt; nlinarith
          have hrew : C_0 * Q ^ C_c * ((N : ℝ) / a) * AF * wt s = M_pt / (a : ℝ) := by dsimp [M_pt]; ring
          linarith
        rcases le_total K₁ K₂ with h12 | h21
        · rw [abs_sub_comm]; exact hle_min K₁ K₂ h1 h12
        · exact hle_min K₂ K₁ h2 h21
      obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete hcauchy_pt
      change Tendsto (fun K => dxRaw (fK K s) q) atTop (𝓝 (limUnder atTop (fun K => dxRaw (fK K s) q)))
      rw [hl.limUnder_eq]; exact hl
    have hg_unif : ∀ K ≥ 2 * N, ∀ q ∈ (univ : Set ℝ) ×ˢ S.P.E,
        |dxRaw (fK K s) q - g q| ≤ C_0 * Q ^ C_c * ((N : ℝ) / K) * AF * wt s := fun K hK q hq => by
      rw [abs_sub_comm]
      refine le_of_tendsto (((hg_lim q hq).sub_const _).abs) ?_
      filter_upwards [eventually_ge_atTop K] with K₂ hK₂
      exact (hdiff_unif K K₂ hK hK₂ s hs_m q hq).2
    have hg_cont : ContinuousOn g (univ ×ˢ S.P.E) := by
      rw [Metric.continuousOn_iff]
      intro q hq ε hε
      set M_pt : ℝ := C_0 * Q ^ C_c * (N : ℝ) * AF * wt s
      obtain ⟨K, hK⟩ := exists_nat_gt (max (2 * (N : ℝ)) (3 * M_pt / ε))
      have hK2N : 2 * N ≤ K := by
        have : (2 * (N : ℝ)) < (K : ℝ) := lt_of_le_of_lt (le_max_left _ _) hK
        exact_mod_cast this.le
      have hKpos : (0 : ℝ) < K := Nat.cast_pos.2 (by omega)
      have hbd_K : C_0 * Q ^ C_c * ((N : ℝ) / K) * AF * wt s < ε / 3 := by
        have h1 : 3 * M_pt / ε < (K : ℝ) := lt_of_le_of_lt (le_max_right _ _) hK
        have h2 := (div_lt_iff₀ hε).1 h1
        have hrew : C_0 * Q ^ C_c * ((N : ℝ) / K) * AF * wt s = M_pt / (K : ℝ) := by dsimp [M_pt]; ring
        rw [hrew, div_lt_iff₀ hKpos]; linarith
      have hKc : ContinuousOn (dxRaw (fK K s)) (univ ×ˢ S.P.E) := by
        have heq : dxRaw (fK K s) = galSynth N K r (galDxCLM N K r _) := funext fun p => by
          rw [hfK_eq_fn K s hs_m]; exact dxRaw_galSynth hlo N K (by omega) _ p
        rw [heq]; exact continuousOn_galSynth hlo hlt N K (by omega) _
      obtain ⟨δ, hδ, hδ_c⟩ := Metric.continuousOn_iff.1 hKc q hq (ε / 3) (by linarith)
      refine ⟨δ, hδ, fun p hp hdist => ?_⟩
      rw [Real.dist_eq]
      have h1 := hg_unif K hK2N p hp
      have h2 := hg_unif K hK2N q hq
      have h3 := hδ_c p hp hdist; rw [Real.dist_eq] at h3
      have htri : |g p - g q| ≤ |dxRaw (fK K s) p - g p| + |dxRaw (fK K s) p - dxRaw (fK K s) q| + |dxRaw (fK K s) q - g q| := by
        calc |g p - g q| = |-(dxRaw (fK K s) p - g p) + (dxRaw (fK K s) p - dxRaw (fK K s) q) + (dxRaw (fK K s) q - g q)| := by ring_nf
          _ ≤ |-(dxRaw (fK K s) p - g p) + (dxRaw (fK K s) p - dxRaw (fK K s) q)| + |dxRaw (fK K s) q - g q| := abs_add_le _ _
          _ ≤ |-(dxRaw (fK K s) p - g p)| + |dxRaw (fK K s) p - dxRaw (fK K s) q| + |dxRaw (fK K s) q - g q| := by
              linarith [abs_add_le (-(dxRaw (fK K s) p - g p)) (dxRaw (fK K s) p - dxRaw (fK K s) q)]
          _ = _ := by rw [abs_neg]
      linarith
    -- Identify `dxRaw (f s) q = g q` for all `q.2 ∈ S.P.E` by passing FTC `fK(x, y) - fK(0, y) = ∫_0^x dxRaw fK` as `K → ∞`!
    have hdx_eq_g : ∀ q : ℝ × ℝ, q.2 ∈ S.P.E → dxRaw (f s) q = g q := by
      rintro ⟨x, y⟩ hy
      have hftc_f : ∀ t : ℝ, f s (t, y) - f s (0, y) = ∫ u in (0 : ℝ)..t, g (u, y) := fun t => by
        have hftc_K : ∀ K : ℕ, fK K s (t, y) - fK K s (0, y) = ∫ u in (0 : ℝ)..t, dxRaw (fK K s) (u, y) := fun K => by
          have hfK_eq := hfK_eq_fn K s hs_m
          have hderiv : ∀ u ∈ uIcc (0 : ℝ) t, HasDerivAt (fun z => fK K s (z, y)) (dxRaw (fK K s) (u, y)) u := fun u _ => by
            rw [hfK_eq]
            have h1 := hasDerivAt_galSynth_x hlo N K (by omega)
              (galHighSolOf ϱ hS K hN (by omega) hs hlam_cont hB_cont hlam_pos hpt hAF_unif hF_cont hF_unif hF_meas ⟨s, hs_m⟩) u y
            rwa [dxRaw_galSynth hlo N K (by omega)]
          have hcont_dx : Continuous (fun u => dxRaw (fK K s) (u, y)) := by
            have heq : (fun u => dxRaw (fK K s) (u, y)) = fun u => galSynth N K r (galDxCLM N K r _) (u, y) :=
              funext fun u => by rw [hfK_eq, dxRaw_galSynth hlo N K (by omega)]
            rw [heq]
            exact continuousOn_univ.1 ((continuousOn_galSynth hlo hlt N K (by omega) _).comp
              (continuous_id.prodMk continuous_const).continuousOn fun _ _ => ⟨mem_univ _, hy⟩)
          exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont_dx.intervalIntegrable 0 t)).symm
        have hlim_lhs : Tendsto (fun K => fK K s (t, y) - fK K s (0, y)) atTop (𝓝 (f s (t, y) - f s (0, y))) :=
          (hlim_f s hs_m (t, y)).sub (hlim_f s hs_m (0, y))
        have hlim_rhs : Tendsto (fun K => ∫ u in (0 : ℝ)..t, dxRaw (fK K s) (u, y)) atTop
            (𝓝 (∫ u in (0 : ℝ)..t, g (u, y))) := by
          have hcont_g : Continuous (fun u => g (u, y)) :=
            continuousOn_univ.1 (hg_cont.comp (continuous_id.prodMk continuous_const).continuousOn fun _ _ => ⟨mem_univ _, hy⟩)
          obtain ⟨M_g, hMg⟩ := (isCompact_uIcc (a := (0 : ℝ)) (b := t)).exists_bound_of_continuousOn hcont_g.continuousOn
          set B_dom : ℝ := max M_g 0 + C_0 * Q ^ C_c * ((N : ℝ) / (2 * N)) * AF * wt s + 1
          have htail : Tendsto (fun k : ℕ => ∫ u in (0 : ℝ)..t, dxRaw (fK (k + 2 * N) s) (u, y)) atTop
              (𝓝 (∫ u in (0 : ℝ)..t, g (u, y))) := by
            refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => B_dom) ?_ ?_
              intervalIntegrable_const ?_
            · exact Eventually.of_forall fun k => by
                have hfK_eq := hfK_eq_fn (k + 2 * N) s hs_m
                have hc : Continuous (fun u => dxRaw (fK (k + 2 * N) s) (u, y)) := by
                  have heq : (fun u => dxRaw (fK (k + 2 * N) s) (u, y)) =
                      fun u => galSynth N (k + 2 * N) r (galDxCLM N (k + 2 * N) r _) (u, y) :=
                    funext fun u => by rw [hfK_eq, dxRaw_galSynth hlo N (k + 2 * N) (by omega)]
                  rw [heq]
                  exact continuousOn_univ.1 ((continuousOn_galSynth hlo hlt N (k + 2 * N) (by omega) _).comp
                    (continuous_id.prodMk continuous_const).continuousOn fun _ _ => ⟨mem_univ _, hy⟩)
                exact hc.aestronglyMeasurable
            · exact Eventually.of_forall fun k => Eventually.of_forall fun u hu => by
                rw [Real.norm_eq_abs]
                have h1 := hg_unif (k + 2 * N) (Nat.le_add_left _ _) (u, y) ⟨mem_univ _, hy⟩
                have h2 : |g (u, y)| ≤ max M_g 0 :=
                  (Real.norm_eq_abs _ ▸ hMg u (uIoc_subset_uIcc hu)).trans (le_max_left _ _)
                have h3 : (N : ℝ) / (k + 2 * N : ℕ) ≤ (N : ℝ) / (2 * N : ℕ) := by
                  have hpos : (0 : ℝ) < (2 * N : ℕ) := Nat.cast_pos.2 (by omega)
                  exact div_le_div_of_nonneg_left (Nat.cast_nonneg N) hpos (by exact_mod_cast Nat.le_add_left (2 * N) k)
                have h4 : C_0 * Q ^ C_c * ((N : ℝ) / (k + 2 * N : ℕ)) * AF * wt s ≤
                    C_0 * Q ^ C_c * ((N : ℝ) / (2 * N)) * AF * wt s := by
                  have hle' : (N : ℝ) / (k + 2 * N : ℕ) ≤ (N : ℝ) / (2 * N) := by simpa using h3
                  have hnn : 0 ≤ C_0 * Q ^ C_c := by positivity
                  have hnn2 : 0 ≤ AF * wt s := by positivity
                  calc C_0 * Q ^ C_c * ((N : ℝ) / (k + 2 * N : ℕ)) * AF * wt s
                      = (C_0 * Q ^ C_c) * ((N : ℝ) / (k + 2 * N : ℕ)) * (AF * wt s) := by ring
                    _ ≤ (C_0 * Q ^ C_c) * ((N : ℝ) / (2 * N)) * (AF * wt s) :=
                        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle' hnn) hnn2
                    _ = _ := by ring
                have habs : |dxRaw (fK (k + 2 * N) s) (u, y)| ≤ |dxRaw (fK (k + 2 * N) s) (u, y) - g (u, y)| + |g (u, y)| := by
                  calc |dxRaw (fK (k + 2 * N) s) (u, y)| = |(dxRaw (fK (k + 2 * N) s) (u, y) - g (u, y)) + g (u, y)| := by ring_nf
                    _ ≤ _ := abs_add_le _ _
                dsimp [B_dom]; linarith
            · exact Eventually.of_forall fun u _ => (hg_lim (u, y) ⟨mem_univ _, hy⟩).comp (tendsto_add_atTop_nat (2 * N))
          exact (tendsto_add_atTop_iff_nat (2 * N)).1 htail
        exact tendsto_nhds_unique (hlim_lhs.congr hftc_K) hlim_rhs
      have hcont_g : Continuous (fun u => g (u, y)) :=
        continuousOn_univ.1 (hg_cont.comp (continuous_id.prodMk continuous_const).continuousOn fun _ _ => ⟨mem_univ _, hy⟩)
      have hhd_int := intervalIntegral.integral_hasDerivAt_right (hcont_g.intervalIntegrable 0 x)
        (hcont_g.stronglyMeasurableAtFilter volume (𝓝 x)) hcont_g.continuousAt
      have hfn : (fun t => f s (t, y)) = fun t => (∫ u in (0 : ℝ)..t, g (u, y)) + f s (0, y) :=
        funext fun t => by linarith [hftc_f t]
      unfold dxRaw; rw [hfn]
      exact (hhd_int.add_const (f s (0, y))).deriv
    refine ⟨hg_cont.congr fun q hq => hdx_eq_g q hq.2,
      fun K hK q hq => by rw [hdx_eq_g q hq.2]; exact hg_unif K hK q hq,
      fun K hK => ?_⟩
    have hKc : ContinuousOn (dxRaw (fK K s)) (univ ×ˢ S.P.E) := by
      have heq : dxRaw (fK K s) = galSynth N K r (galDxCLM N K r _) :=
        funext fun p => by rw [hfK_eq_fn K s hs_m, dxRaw_galSynth hlo N K (by omega)]
      rw [heq]; exact continuousOn_galSynth hlo hlt N K (by omega) _
    refine hmLeRaw_of_tendsto_uniform (Nat.cast_pos.2 (by omega)) hlo hlt (by positivity)
      (Cn := fun _ => Q ^ C_c * ((N : ℝ) / K) * AF * wt s) tendsto_const_nhds
      (hKc.sub (hg_cont.congr fun q hq => hdx_eq_g q hq.2))
      (fn := fun k q => dxRaw (fK K s) q - dxRaw (fK (K + k) s) q)
      (fun k => by
        have h1 := (hdiff_hm K (K + k) hK (Nat.le_add_right K k) s hs_m).2
        have hneg := hmLeRaw_smul (-1 : ℝ) (by positivity) h1
        rw [abs_neg, abs_one, one_mul] at hneg
        have hfn : (fun q => dxRaw (fK K s) q - dxRaw (fK (K + k) s) q) =
            fun q => (-1 : ℝ) * (dxRaw (fK (K + k) s) q - dxRaw (fK K s) q) := funext fun q => by ring
        rwa [hfn])
      (fun ε hε => by
        set M_pt : ℝ := C_0 * Q ^ C_c * (N : ℝ) * AF * wt s
        obtain ⟨k₀, hk₀⟩ := exists_nat_gt (M_pt / ε)
        refine ⟨k₀, fun k hk q hq => ?_⟩
        have hrew : (dxRaw (fK K s) q - dxRaw (fK (K + k) s) q) - (dxRaw (fK K s) q - dxRaw (f s) q) =
            -(dxRaw (fK (K + k) s) q - dxRaw (f s) q) := by ring
        rw [hrew, abs_neg, hdx_eq_g q hq.2]
        refine (hg_unif (K + k) (by omega) q hq).trans ?_
        have hKk_pos : (0 : ℝ) < (K + k : ℕ) := Nat.cast_pos.2 (by omega)
        have hrew2 : C_0 * Q ^ C_c * ((N : ℝ) / (K + k : ℕ)) * AF * wt s = M_pt / (K + k : ℕ) := by dsimp [M_pt]; ring
        rw [hrew2, div_le_iff₀ hKk_pos]
        have h1 : M_pt / ε < (K + k : ℕ) := lt_of_lt_of_le hk₀ (by exact_mod_cast (hk.trans (Nat.le_add_left k K)))
        have h2 := (div_lt_iff₀ hε).1 h1; linarith)
  exact ⟨hlim_f, hunif_f, hcont_per, hf0, hhm_rate,
    fun K hK s hs_m q hq => (hdx_all s hs_m).2.1 K hK q hq,
    fun K hK s hs_m => ⟨(hdx_all s hs_m).1, (hdx_all s hs_m).2.2 K hK⟩⟩

/-- **Weighted `H^r` bound for `earlyHighSol`** (passes `galHighSol_weighted_bound` as `K → ∞`
via `hmLeRaw_of_tendsto_uniform`, with ZERO constant loss!). -/
theorem earlyHighSol_weighted_bound (ϱ : GevreyBump) {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    {r : ℕ} (hr : 6 ≤ r) {C_lam_pow C_B_pow : ℝ} (hCLp : 0 ≤ C_lam_pow) (hCBp : 0 ≤ C_B_pow) :
    ∃ P_min C_E Q_min : ℝ, 2 ≤ Q_min ∧ 0 ≤ C_E ∧
      ∀ {N : ℕ} (hN : 1 ≤ N) {Q P s₀ s_e : ℝ},
        Q_min ≤ Q → P_min ≤ P → ∀ (hs : s₀ ≤ s_e), s_e - s₀ ≤ Q ^ 2 →
        ∀ {lam B wt : ℝ → ℝ},
          AntitoneOn lam (Icc s₀ s_e) → AntitoneOn B (Icc s₀ s_e) →
          (∀ s ∈ Icc s₀ s_e, 0 < lam s ∧ (5 / 4 : ℝ) * S.lamC ≤ (3 / 2 : ℝ) * lam s ∧ lam s ≤ Q ^ C_lam_pow) →
          (∀ s ∈ Icc s₀ s_e, 0 ≤ B s ∧ B s ≤ Q ^ C_B_pow) →
          (∀ s ∈ Icc s₀ s_e, 0 ≤ wt s) → MonotoneOn wt (Icc s₀ s_e) →
          ∀ {csm cr : ℝ → ℝ × ℝ → ℝ}
            (hpt : RawPertOK S.P.lo S.P.hi N r (Icc s₀ s_e) (Q ^ (-P)) csm cr (fun _ _ _ => 0))
            {F : ℝ → ℝ × ℝ → ℝ} {AF : ℝ} (_hAF : 0 ≤ AF)
            (hF_cont : ∀ s ∈ Icc s₀ s_e, ContinuousOn (F s) (univ ×ˢ S.P.E))
            (_hF_hm : ∀ s ∈ Icc s₀ s_e, HmLeRaw (N : ℝ) S.P.lo S.P.hi r (F s) (AF * wt s))
            (hF_meas : ∀ q : ℝ × ℝ, q.2 ∈ S.P.E → AEStronglyMeasurable (fun s => F s q) (volume.restrict (Icc s₀ s_e)))
            (hlam_cont : ContinuousOn lam (Icc s₀ s_e)) (hB_cont : ContinuousOn B (Icc s₀ s_e))
            (hlam_pos : ∀ s ∈ Icc s₀ s_e, 0 < lam s)
            (hF_unif : ∀ s ∈ Icc s₀ s_e, HmLeRaw (N : ℝ) S.P.lo S.P.hi r (F s) (AF * wt s_e))
            (hAF_unif : 0 ≤ AF * wt s_e),
            ∀ s ∈ Icc s₀ s_e,
              HmLeRaw (N : ℝ) S.P.lo S.P.hi r
                (earlyHighSol ϱ hS hN (by omega) hs hlam_cont hB_cont hlam_pos hpt hAF_unif hF_cont hF_unif hF_meas s)
                (Q ^ C_E * AF * wt s) := by
  have hlo := hS.strip.lo_pos
  have hlt := hS.strip.lo_lt_hi
  obtain ⟨P1, C_E, Q1, hQ1_2, hCE_nn, hbd⟩ := galHighSol_weighted_bound hS (r := r) (by omega) hCLp hCBp
  obtain ⟨P2, C_c, C_0, Q2, hQ2_2, hCc_nn, hC0_pos, happ⟩ := earlyHighSol_approx_rates ϱ hS hr hCLp hCBp
  refine ⟨max P1 P2, C_E, max Q1 Q2, hQ1_2.trans (le_max_left _ _), hCE_nn, ?_⟩
  intro N hN Q P s₀ s_e hQ hP hs hlen lam B wt hlam_anti hB_anti hlam_all hB_all hwt_nn hwt_mono
    csm cr hpt F AF hAF hF_cont hF_hm hF_meas hlam_cont hB_cont hlam_pos hF_unif hAF_unif s hs_m
  have hQpos : 0 < Q := by linarith [hQ1_2.trans ((le_max_left _ _).trans hQ)]
  have hwt_s := hwt_nn s hs_m
  obtain ⟨_, hunif, hcp, _, _, _, _⟩ := happ hN ((le_max_right _ _).trans hQ) ((le_max_right _ _).trans hP) hs hlen
    hlam_anti hB_anti hlam_all hB_all hwt_nn hwt_mono hpt hAF hF_cont hF_hm hF_meas hlam_cont hB_cont hlam_pos hF_unif hAF_unif
  refine hmLeRaw_of_tendsto_uniform (Nat.cast_pos.2 (by omega)) hlo hlt (by positivity)
    (Cn := fun _ => Q ^ C_E * AF * wt s) tendsto_const_nhds (hcp s hs_m).1
    (fn := fun k => galSynth N (2 * N + k) r
      (galHighSolOf ϱ hS (2 * N + k) hN (by omega) hs hlam_cont hB_cont hlam_pos hpt hAF_unif hF_cont hF_unif hF_meas ⟨s, hs_m⟩))
    (fun k => hmLeRaw_mono_bound (Real.sqrt_nonneg _)
      (hbd hN ((le_max_left _ _).trans hQ) ((le_max_left _ _).trans hP) hs hlen hlam_cont hB_cont hlam_anti hB_anti
        hlam_all hB_all hwt_nn hwt_mono hpt hAF hF_cont hF_hm hF_meas _
        (galHighSolOf_zero _ _ _ _ _ _ _ _ _ _ _ _ _ _) (galHighSolOf_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _) s hs_m)
      (hmLeRaw_galSynth_galNormSq hlo hlt hN (by omega) _))
    (fun ε hε => by
      set M_pt : ℝ := C_0 * Q ^ C_c * (N : ℝ) * AF * wt s
      obtain ⟨k₀, hk₀⟩ := exists_nat_gt (M_pt / ε)
      refine ⟨k₀, fun k hk q hq => ?_⟩
      have h1 := hunif (2 * N + k) (Nat.le_add_right _ _) s hs_m q hq
      simp only [hs_m, ↓reduceDIte] at h1
      refine h1.trans ?_
      have hpos : (0 : ℝ) < (2 * N + k : ℕ) := Nat.cast_pos.2 (by omega)
      have hrew : C_0 * Q ^ C_c * ((N : ℝ) / (2 * N + k : ℕ)) * AF * wt s = M_pt / (2 * N + k : ℕ) := by dsimp [M_pt]; ring
      rw [hrew, div_le_iff₀ hpos]
      have hlt' : M_pt / ε < (2 * N + k : ℕ) := lt_of_lt_of_le hk₀ (by exact_mod_cast (hk.trans (Nat.le_add_left k (2 * N))))
      have h2 := (div_lt_iff₀ hε).1 hlt'; linarith)

/-- Exact projected high-frequency `MildSol`, `AEStronglyMeasurable`, `HighFreq`, linearity,
and reflection covariance for `earlyHighSol` (`r ≥ 7`). -/
theorem earlyHighSol_mildSol_and_algebra (ϱ : GevreyBump) {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    {r : ℕ} (hr : 7 ≤ r) {C_lam_pow C_B_pow : ℝ} (hCLp : 0 ≤ C_lam_pow) (hCBp : 0 ≤ C_B_pow) :
    ∃ P_min Q_min : ℝ, 2 ≤ Q_min ∧
      ∀ {N : ℕ} (hN : 1 ≤ N) {Q P s₀ s_e : ℝ},
        Q_min ≤ Q → P_min ≤ P → ∀ (hs : s₀ ≤ s_e), s_e - s₀ ≤ Q ^ 2 →
        ∀ {lam B wt : ℝ → ℝ},
          AntitoneOn lam (Icc s₀ s_e) → AntitoneOn B (Icc s₀ s_e) →
          (∀ s ∈ Icc s₀ s_e, 0 < lam s ∧ (5 / 4 : ℝ) * S.lamC ≤ (3 / 2 : ℝ) * lam s ∧ lam s ≤ Q ^ C_lam_pow) →
          (∀ s ∈ Icc s₀ s_e, 0 ≤ B s ∧ B s ≤ Q ^ C_B_pow) →
          (∀ s ∈ Icc s₀ s_e, 0 ≤ wt s) → MonotoneOn wt (Icc s₀ s_e) →
          ∀ {csm cr : ℝ → ℝ × ℝ → ℝ}
            (hpt : RawPertOK S.P.lo S.P.hi N r (Icc s₀ s_e) (Q ^ (-P)) csm cr (fun _ _ _ => 0))
            {F : ℝ → ℝ × ℝ → ℝ} {AF : ℝ} (_hAF : 0 ≤ AF)
            (_hF_per : ∀ s ∈ Icc s₀ s_e, PerXRaw (N : ℝ) (F s))
            (hF_cont : ∀ s ∈ Icc s₀ s_e, ContinuousOn (F s) (univ ×ˢ S.P.E))
            (_hF_hm : ∀ s ∈ Icc s₀ s_e, HmLeRaw (N : ℝ) S.P.lo S.P.hi r (F s) (AF * wt s))
            (hF_meas : ∀ q : ℝ × ℝ, q.2 ∈ S.P.E → AEStronglyMeasurable (fun s => F s q) (volume.restrict (Icc s₀ s_e)))
            (hlam_cont : ContinuousOn lam (Icc s₀ s_e)) (hB_cont : ContinuousOn B (Icc s₀ s_e))
            (hlam_pos : ∀ s ∈ Icc s₀ s_e, 0 < lam s)
            (hF_unif : ∀ s ∈ Icc s₀ s_e, HmLeRaw (N : ℝ) S.P.lo S.P.hi r (F s) (AF * wt s_e))
            (hAF_unif : 0 ≤ AF * wt s_e),
            let f := earlyHighSol ϱ hS hN (by omega) hs hlam_cont hB_cont hlam_pos hpt hAF_unif hF_cont hF_unif hF_meas
            -- (1) Time measurability
            (∀ q : ℝ × ℝ, q.2 ∈ S.P.E → AEStronglyMeasurable (fun s => f s q) (volume.restrict (Icc s₀ s_e))) ∧
            -- (2) High-frequency support (`cylMode0 = 0` and `cylModeC/S n = 0` for `1 ≤ n` with `2 * n ≤ 3 * N`)
            (∀ s ∈ Icc s₀ s_e, ∀ y ∈ S.P.E,
              cylMode0 N (f s) y = 0 ∧
              ∀ n : ℕ, 1 ≤ n → 2 * n ≤ 3 * N → cylModeC N (f s) n y = 0 ∧ cylModeS N (f s) n y = 0) ∧
            -- (3) Exact projected high-frequency mild equation!
            (∀ s ∈ Icc s₀ s_e, ∀ q : ℝ × ℝ, q.2 ∈ S.P.E →
              f s q = ∫ τ in s₀..s,
                (flatL ϱ S.P (lam τ) (B τ) (f τ) q +
                 cylProj N {n : ℕ | 3 * N < 2 * n}
                   (fun p => -((csm τ p + cr τ p) * dxRaw (f τ) p) + F τ p) q)) := by
  have hlo := hS.strip.lo_pos
  have hlt := hS.strip.lo_lt_hi
  obtain ⟨P1, C_c, C_0, Q1, hQ1_2, hCc_nn, hC0_pos, happ⟩ := earlyHighSol_approx_rates ϱ hS (r := r) (by omega) hCLp hCBp
  obtain ⟨P2, C_E, Q2, hQ2_2, hCE_nn, hwb⟩ := earlyHighSol_weighted_bound ϱ hS (r := r) (by omega) hCLp hCBp
  obtain ⟨C_fl, hCfl_pos, hfl_bd⟩ := flatL_abs_le_of_hm4 ϱ hS
  obtain ⟨C_m, hCm_pos, hCm⟩ := cylModes_weighted_l1_of_hm4 hlo hlt
  obtain ⟨C_tail, hCtail_pos, htail_bd⟩ := cylProj_high_tail_unif_bound hlo hlt
  obtain ⟨C_hm4, hChm4_pos, hmul4⟩ := hmLeRaw_mul_hm hlo hlt (m := 4) (by omega)
  refine ⟨max (max P1 P2) 0, max Q1 Q2, hQ1_2.trans (le_max_left _ _), ?_⟩
  intro N hN Q P s₀ s_e hQ hP hs hlen lam B wt hlam_anti hB_anti hlam_all hB_all hwt_nn hwt_mono
    csm cr hpt F AF hAF hF_per hF_cont hF_hm hF_meas hlam_cont hB_cont hlam_pos hF_unif hAF_unif
  have hQ1 : Q1 ≤ Q := (le_max_left _ _).trans hQ
  have hQ2 : Q2 ≤ Q := (le_max_right _ _).trans hQ
  have hQpos : 0 < Q := by linarith [hQ1_2.trans hQ1]
  have hQ1_ge : 1 ≤ Q := by linarith [hQ1_2.trans hQ1]
  have hP1 : P1 ≤ P := ((le_max_left _ _).trans (le_max_left _ _)).trans hP
  have hP2 : P2 ≤ P := ((le_max_right _ _).trans (le_max_left _ _)).trans hP
  have hP0 : 0 ≤ P := (le_max_right _ _).trans hP
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.2 hN
  have hNpos : (0 : ℝ) < N := by linarith
  have hε0 : 0 ≤ Q ^ (-P) := (Real.rpow_pos_of_pos hQpos _).le
  have hε_le1 : Q ^ (-P) ≤ 1 := by
    rw [Real.rpow_neg hQpos.le]
    exact inv_le_one_of_one_le₀ (Real.one_le_rpow hQ1_ge hP0)
  set f := earlyHighSol ϱ hS hN (by omega) hs hlam_cont hB_cont hlam_pos hpt hAF_unif hF_cont hF_unif hF_meas
  set fK : ℕ → ℝ → ℝ × ℝ → ℝ := fun K s q =>
    if h : s ∈ Icc s₀ s_e then
      galSynth N K r (galHighSolOf ϱ hS K hN (by omega) hs hlam_cont hB_cont hlam_pos hpt hAF_unif hF_cont hF_unif hF_meas ⟨s, h⟩) q
    else 0
  have hfK_eq_fn : ∀ K s (hs_m : s ∈ Icc s₀ s_e), fK K s =
      galSynth N K r (galHighSolOf ϱ hS K hN (by omega) hs hlam_cont hB_cont hlam_pos hpt hAF_unif hF_cont hF_unif hF_meas ⟨s, hs_m⟩) :=
    fun K s hs_m => funext fun p => by dsimp only [fK]; simp only [hs_m, ↓reduceDIte]
  obtain ⟨hlim_f, hunif_f, hcp_f, _, hhm_rate, hdx_unif, hdx_hm_rate⟩ :=
    happ hN hQ1 hP1 hs hlen hlam_anti hB_anti hlam_all hB_all hwt_nn hwt_mono hpt hAF hF_cont hF_hm hF_meas
      hlam_cont hB_cont hlam_pos hF_unif hAF_unif
  have hf_hm_r : ∀ τ ∈ Icc s₀ s_e, HmLeRaw (N : ℝ) S.P.lo S.P.hi r (f τ) (Q ^ C_E * AF * wt τ) :=
    hwb hN hQ2 hP2 hs hlen hlam_anti hB_anti hlam_all hB_all hwt_nn hwt_mono hpt hAF hF_cont hF_hm hF_meas
      hlam_cont hB_cont hlam_pos hF_unif hAF_unif
  -- (1) Time measurability: pointwise limit of continuous `s ↦ fK K s q`
  have hmeas_f : ∀ q : ℝ × ℝ, q.2 ∈ S.P.E → AEStronglyMeasurable (fun s => f s q) (volume.restrict (Icc s₀ s_e)) := by
    intro q hq
    refine aestronglyMeasurable_of_tendsto_ae atTop (f := fun K s => fK K s q) (fun K => ?_) ?_
    · have hcontK : ContinuousOn (fun s => fK K s q) (Icc s₀ s_e) := by
        have hcont_c : Continuous (fun s => galSynth_evalCLM hlo hlt N K (by omega) q hq
            (galHighSolOf ϱ hS K hN (by omega) hs hlam_cont hB_cont hlam_pos hpt hAF_unif hF_cont hF_unif hF_meas
              (Set.projIcc s₀ s_e hs s))) :=
          (galSynth_evalCLM hlo hlt N K (by omega) q hq).continuous.comp
            ((galHighSolOf ϱ hS K hN (by omega) hs hlam_cont hB_cont hlam_pos hpt hAF_unif hF_cont hF_unif hF_meas).continuous.comp
              continuous_projIcc)
        exact hcont_c.continuousOn.congr fun s hs_m => by
          change fK K s q = galSynth_evalCLM hlo hlt N K (by omega) q hq _
          rw [Set.projIcc_of_mem hs hs_m, galSynth_evalCLM_apply hlo hlt N K (by omega) q hq]
          exact congrFun (hfK_eq_fn K s hs_m) q
      exact hcontK.aestronglyMeasurable measurableSet_Icc
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs_m
      exact hlim_f s hs_m q
  -- (2) High-frequency support: pass `galSynth_modes` as `K → ∞`!
  have hhigh_f : ∀ s ∈ Icc s₀ s_e, ∀ y ∈ S.P.E,
      cylMode0 N (f s) y = 0 ∧
      ∀ n : ℕ, 1 ≤ n → 2 * n ≤ 3 * N → cylModeC N (f s) n y = 0 ∧ cylModeS N (f s) n y = 0 := by
    intro s hs_m y hy
    have hwt_s := hwt_nn s hs_m
    have hf_slice : Continuous (fun x => f s (x, y)) :=
      continuousOn_univ.1 ((hcp_f s hs_m).1.comp (continuous_id.prodMk continuous_const).continuousOn
        fun _ _ => ⟨mem_univ _, hy⟩)
    have hmode_zero : ∀ (trig : ℝ → ℝ), Continuous trig → (∀ x, |trig x| ≤ 1) →
        (∀ K ≥ 2 * N, (∫ x in (0 : ℝ)..(2 * π * N), fK K s (x, y) * trig x) = 0) →
        (∫ x in (0 : ℝ)..(2 * π * N), f s (x, y) * trig x) = 0 := by
      intro trig htrig_c htrig hK0
      have h0 : ∀ ε > 0, |∫ x in (0 : ℝ)..(2 * π * N), f s (x, y) * trig x| ≤ ε := fun ε hε => by
        set M_pt : ℝ := C_0 * Q ^ C_c * (N : ℝ) * AF * wt s
        obtain ⟨K, hK⟩ := exists_nat_gt (max (2 * (N : ℝ)) (2 * π * N * M_pt / ε))
        have hK2N : 2 * N ≤ K := by
          have : (2 * (N : ℝ)) < (K : ℝ) := lt_of_le_of_lt (le_max_left _ _) hK
          exact_mod_cast this.le
        have hKpos : (0 : ℝ) < K := Nat.cast_pos.2 (by omega)
        have hfK_slice : Continuous (fun x => fK K s (x, y)) := by
          simp_rw [hfK_eq_fn K s hs_m]
          exact continuousOn_univ.1 ((continuousOn_galSynth hlo hlt N K (by omega) _).comp
            (continuous_id.prodMk continuous_const).continuousOn fun _ _ => ⟨mem_univ _, hy⟩)
        have hdiff_eq : (∫ x in (0 : ℝ)..(2 * π * N), f s (x, y) * trig x) =
            ∫ x in (0 : ℝ)..(2 * π * N), (f s (x, y) - fK K s (x, y)) * trig x := by
          have hsub_fn : (fun x => (f s (x, y) - fK K s (x, y)) * trig x) =
              fun x => f s (x, y) * trig x - fK K s (x, y) * trig x := funext fun x => by ring
          have h1 : (∫ x in (0 : ℝ)..(2 * π * N), (f s (x, y) - fK K s (x, y)) * trig x) =
              (∫ x in (0 : ℝ)..(2 * π * N), f s (x, y) * trig x) -
              (∫ x in (0 : ℝ)..(2 * π * N), fK K s (x, y) * trig x) := by
            rw [hsub_fn]
            exact intervalIntegral.integral_sub ((hf_slice.mul htrig_c).intervalIntegrable 0 (2 * π * N))
              ((hfK_slice.mul htrig_c).intervalIntegrable 0 (2 * π * N))
          linarith [hK0 K hK2N]
        rw [hdiff_eq]
        have hbd : |∫ x in (0 : ℝ)..(2 * π * N), (f s (x, y) - fK K s (x, y)) * trig x| ≤
            (C_0 * Q ^ C_c * ((N : ℝ) / K) * AF * wt s) * |(2 * π * N) - 0| := by
          simpa only [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_of_norm_le_const
            (f := fun x => (f s (x, y) - fK K s (x, y)) * trig x)
            (C := C_0 * Q ^ C_c * ((N : ℝ) / K) * AF * wt s) fun x _ => by
              rw [Real.norm_eq_abs, abs_mul, abs_sub_comm (f s (x, y))]
              have hle1 : |fK K s (x, y) - f s (x, y)| * |trig x| ≤ |fK K s (x, y) - f s (x, y)| :=
                (mul_le_mul_of_nonneg_left (htrig x) (abs_nonneg _)).trans_eq (mul_one _)
              have hle2 : |fK K s (x, y) - f s (x, y)| ≤ C_0 * Q ^ C_c * ((N : ℝ) / K) * AF * wt s :=
                hunif_f K hK2N s hs_m (x, y) ⟨mem_univ _, hy⟩
              exact hle1.trans hle2
        rw [sub_zero, abs_of_pos (by positivity : (0 : ℝ) < 2 * π * N)] at hbd
        refine hbd.trans ?_
        have hrew : (C_0 * Q ^ C_c * ((N : ℝ) / K) * AF * wt s) * (2 * π * N) = (2 * π * N * M_pt) / (K : ℝ) := by
          dsimp [M_pt]; ring
        rw [hrew, div_le_iff₀ hKpos]
        have h1 : 2 * π * N * M_pt / ε < (K : ℝ) := lt_of_le_of_lt (le_max_right _ _) hK
        have h2 := (div_lt_iff₀ hε).1 h1; linarith
      by_contra hne
      have hpos : 0 < |∫ x in (0 : ℝ)..(2 * π * N), f s (x, y) * trig x| := abs_pos.2 hne
      linarith [h0 (|∫ x in (0 : ℝ)..(2 * π * N), f s (x, y) * trig x| / 2) (by linarith)]
    refine ⟨?_, fun n hn1 hnle => ⟨?_, ?_⟩⟩
    · unfold cylMode0
      have h0 := hmode_zero (fun _ => 1) continuous_const (fun _ => by simp) fun K _ => by
        have hgm := (galSynth_modes hN (galHighSolOf ϱ hS K hN (by omega) hs hlam_cont hB_cont hlam_pos hpt
          hAF_unif hF_cont hF_unif hF_meas ⟨s, hs_m⟩) hy).1
        unfold cylMode0 at hgm
        have hmul0 : (∫ x in (0 : ℝ)..(2 * π * N), galSynth N K r
            (galHighSolOf ϱ hS K hN (by omega) hs hlam_cont hB_cont hlam_pos hpt hAF_unif hF_cont hF_unif hF_meas ⟨s, hs_m⟩)
            (x, y)) = 0 := by
          have hne : (2 * π * (N : ℝ))⁻¹ ≠ 0 := inv_ne_zero (by positivity)
          exact (mul_eq_zero.1 hgm).resolve_left hne
        simp_rw [hfK_eq_fn K s hs_m, mul_one]
        exact hmul0
      simp only [mul_one] at h0; rw [h0, mul_zero]
    · unfold cylModeC
      have hnot : ∀ K, n ∉ highFinset N K := fun K hmem => by
        have := (mem_highFinset.1 hmem).2; omega
      have h0 := hmode_zero (fun x => cos ((n : ℝ) * x / N)) (by fun_prop) (fun x => abs_cos_le_one _) fun K _ => by
        have hgm := ((galSynth_modes hN (galHighSolOf ϱ hS K hN (by omega) hs hlam_cont hB_cont hlam_pos hpt
          hAF_unif hF_cont hF_unif hF_meas ⟨s, hs_m⟩) hy).2 n hn1).1
        simp only [hnot K, ↓reduceDIte] at hgm
        unfold cylModeC at hgm
        have hne : (π * (N : ℝ))⁻¹ ≠ 0 := inv_ne_zero (by positivity)
        have hint0 := (mul_eq_zero.1 hgm).resolve_left hne
        simp_rw [hfK_eq_fn K s hs_m]; exact hint0
      rw [h0, mul_zero]
    · unfold cylModeS
      have hnot : ∀ K, n ∉ highFinset N K := fun K hmem => by
        have := (mem_highFinset.1 hmem).2; omega
      have h0 := hmode_zero (fun x => sin ((n : ℝ) * x / N)) (by fun_prop) (fun x => abs_sin_le_one _) fun K _ => by
        have hgm := ((galSynth_modes hN (galHighSolOf ϱ hS K hN (by omega) hs hlam_cont hB_cont hlam_pos hpt
          hAF_unif hF_cont hF_unif hF_meas ⟨s, hs_m⟩) hy).2 n hn1).2
        simp only [hnot K, ↓reduceDIte] at hgm
        unfold cylModeS at hgm
        have hne : (π * (N : ℝ))⁻¹ ≠ 0 := inv_ne_zero (by positivity)
        have hint0 := (mul_eq_zero.1 hgm).resolve_left hne
        simp_rw [hfK_eq_fn K s hs_m]; exact hint0
      rw [h0, mul_zero]
  -- (3) Exact projected high-frequency mild equation!
  have hmild_f : ∀ s ∈ Icc s₀ s_e, ∀ q : ℝ × ℝ, q.2 ∈ S.P.E →
      f s q = ∫ τ in s₀..s,
        (flatL ϱ S.P (lam τ) (B τ) (f τ) q +
         cylProj N {n : ℕ | 3 * N < 2 * n}
           (fun p => -((csm τ p + cr τ p) * dxRaw (f τ) p) + F τ p) q) := by
    intro s hs_m q hq
    have hwt_se : 0 ≤ wt s_e := hwt_nn s_e (right_mem_Icc.2 hs)
    have hwt_le_se : ∀ τ ∈ Icc s₀ s_e, wt τ ≤ wt s_e := fun τ hτ => hwt_mono hτ (right_mem_Icc.2 hs) hτ.2
    -- Helper: `|cylProj N S h q| ≤ C_m * A` for any `S : Set ℕ` and `h ∈ H^4`
    have hcylProj_abs : ∀ (Sset : Set ℕ) {h : ℝ × ℝ → ℝ} {A : ℝ}, 0 ≤ A →
        PerXRaw (N : ℝ) h → ContinuousOn h (univ ×ˢ S.P.E) → HmLeRaw (N : ℝ) S.P.lo S.P.hi 4 h A →
        |cylProj N Sset h q| ≤ C_m * A := by
      intro Sset h A hA hper hhc hhh
      obtain ⟨M, hM_nn, hM_sum, hM_bd⟩ := hCm hN hA hper hhc hhh
      have hM0 := hM_sum 0 (by omega)
      have hM0_sum : Summable M := by simpa using hM0.1
      have hM0_le : (∑' n : ℕ, M n) ≤ C_m * A := by simpa using hM0.2
      let term : ℕ → ℝ := fun n =>
        if n ∈ Sset then
          if n = 0 then cylMode0 N h q.2
          else cylModeC N h n q.2 * cos ((n : ℝ) * q.1 / N) + cylModeS N h n q.2 * sin ((n : ℝ) * q.1 / N)
        else 0
      have htle : ∀ n, |term n| ≤ M n := fun n => by
        dsimp only [term]
        split_ifs with h1 h2
        · subst h2; exact (hM_bd q.2 hq).1
        · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero h2
          calc |cylModeC N h n q.2 * cos ((n : ℝ) * q.1 / N) + cylModeS N h n q.2 * sin ((n : ℝ) * q.1 / N)|
              ≤ |cylModeC N h n q.2 * cos _| + |cylModeS N h n q.2 * sin _| := abs_add_le _ _
            _ ≤ |cylModeC N h n q.2| + |cylModeS N h n q.2| := by
                refine add_le_add ?_ ?_ <;> rw [abs_mul]
                · exact (mul_le_mul_of_nonneg_left (abs_cos_le_one _) (abs_nonneg _)).trans_eq (mul_one _)
                · exact (mul_le_mul_of_nonneg_left (abs_sin_le_one _) (abs_nonneg _)).trans_eq (mul_one _)
            _ ≤ M n := (hM_bd q.2 hq).2 n hn1
        · rw [abs_zero]; exact hM_nn n
      have hts : Summable term := Summable.of_norm_bounded hM0_sum fun n => by simpa [Real.norm_eq_abs] using htle n
      unfold cylProj
      calc |∑' n, term n| ≤ ∑' n, |term n| := by simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hts.norm
        _ ≤ ∑' n, M n := hts.abs.tsum_le_tsum htle hM0_sum
        _ ≤ C_m * A := hM0_le
    -- Helper: `HmLeRaw 4` for `(csm τ + cr τ) * h` from `HmLeRaw 4 h A`
    set C_tr4 : ℝ := 5 * (5 * (2 : ℝ) ^ 4 + C_hm4)
    have hCtr4_pos : 0 < C_tr4 := by dsimp [C_tr4]; positivity
    have htr4 : ∀ τ ∈ Icc s₀ s_e, ∀ {h : ℝ × ℝ → ℝ} {A : ℝ}, 0 ≤ A →
        PerXRaw (N : ℝ) h → ContinuousOn h (univ ×ˢ S.P.E) → HmLeRaw (N : ℝ) S.P.lo S.P.hi 4 h A →
        HmLeRaw (N : ℝ) S.P.lo S.P.hi 4 (fun p => -((csm τ p + cr τ p) * h p)) (C_tr4 * A) := by
      intro τ hτ h A hA hper hhc hhh
      have hmeas_eq : cylMeas (N : ℝ) S.P.lo S.P.hi =
          volume.restrict (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE S.P.lo S.P.hi) := by
        rw [cylMeas, Measure.prod_restrict, Measure.volume_eq_prod]
      have hcr4 : HmLeRaw (N : ℝ) S.P.lo S.P.hi 4 (cr τ) (Q ^ (-P)) :=
        hmLeRaw_mono_order (by omega) (hpt.cr_hm τ hτ)
      have hh_int : IntegrableOn h (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE S.P.lo S.P.hi) volume := by
        show Integrable _ (volume.restrict _); rw [← hmeas_eq]; exact hhh.1
      have h1 := hmLeRaw_mul_cm hN1 hlo hlt hε0 hA (hpt.csm_per τ hτ)
        ((hpt.csm_cd τ hτ).of_le (by exact_mod_cast (show 4 ≤ r by omega)))
        (fun k hk p hp => hpt.csm_bd τ hτ k (by omega) p hp) hh_int hhh
      have h2 := hmul4 N hN (cr τ) h (Q ^ (-P)) A hε0 hA (hpt.cr_per τ hτ) (hpt.cr_cont τ hτ) hcr4 hper hhc hhh
      have hsum := hmLeRaw_add hlo (by positivity) (by positivity)
        (by show Integrable _ (volume.restrict _); rw [← hmeas_eq]; exact h1.1)
        (by show Integrable _ (volume.restrict _); rw [← hmeas_eq]; exact h2.1) h1 h2
      have hneg := hmLeRaw_smul (-1 : ℝ) (by positivity) hsum
      rw [abs_neg, abs_one, one_mul] at hneg
      have heq : (fun p => -((csm τ p + cr τ p) * h p)) = fun p => (-1 : ℝ) * (csm τ p * h p + cr τ p * h p) :=
        funext fun p => by ring
      rw [heq]
      refine hmLeRaw_mono_bound (by positivity) ?_ hneg
      have h5 : ((4 + 1 : ℕ) : ℝ) = 5 := by norm_num
      have hrew : ((4 + 1 : ℕ) : ℝ) * (((4 + 1 : ℕ) : ℝ) * (2 : ℝ) ^ 4 * Q ^ (-P) * A + C_hm4 * Q ^ (-P) * A) =
          C_tr4 * Q ^ (-P) * A := by rw [h5]; dsimp only [C_tr4]; ring
      rw [hrew]
      have hle : C_tr4 * Q ^ (-P) ≤ C_tr4 := (mul_le_mul_of_nonneg_left hε_le1 hCtr4_pos.le).trans_eq (mul_one _)
      exact mul_le_mul_of_nonneg_right hle hA
    -- For each `K`, rewrite `fK K s q` as an exact `intervalIntegral` via `galSynth_evalCLM`!
    let gK : ℕ → ℝ → ℝ × ℝ → ℝ := fun K τ p =>
      -((csm τ p + cr τ p) * dxRaw (fK K τ) p) + F τ p
    let gInf : ℝ → ℝ × ℝ → ℝ := fun τ p =>
      -((csm τ p + cr τ p) * dxRaw (f τ) p) + F τ p
    let intK : ℕ → ℝ → ℝ := fun K τ =>
      flatL ϱ S.P (lam τ) (B τ) (fK K τ) q + cylProj N (highFinset N K : Set ℕ) (gK K τ) q
    let intInf : ℝ → ℝ := fun τ =>
      flatL ϱ S.P (lam τ) (B τ) (f τ) q + cylProj N {n : ℕ | 3 * N < 2 * n} (gInf τ) q
    have hK_pt_eq : ∀ K : ℕ, ∀ τ (hτ_m : τ ∈ Icc s₀ s_e),
        let U := galHighSolOf ϱ hS K hN (by omega) hs hlam_cont hB_cont hlam_pos hpt hAF_unif hF_cont hF_unif hF_meas
        galSynth_evalCLM hlo hlt N K (by omega) q hq
          ((if h : 0 < lam τ then galFlatOp hS N K r hN h (B τ) else 0) (U (Set.projIcc s₀ s_e hs τ)) +
           galProj N K r (fun p => -((csm τ p + cr τ p) * dxRaw (galSynth N K r (U (Set.projIcc s₀ s_e hs τ))) p)) +
           galProj N K r (F τ)) = intK K τ := by
      intro K τ hτ_m U
      have hlam_τ := hlam_pos τ hτ_m
      have hproj_τ : Set.projIcc s₀ s_e hs τ = ⟨τ, hτ_m⟩ := Set.projIcc_of_mem hs hτ_m
      have hfK_τ := hfK_eq_fn K τ hτ_m
      obtain ⟨At, hAt, _, htr_c, hhm_t⟩ := galTransport_hmLeRaw hlo hlt hN (by omega) hpt hτ_m (U ⟨τ, hτ_m⟩)
      have hadd_proj : galProj (lo := S.P.lo) (hi := S.P.hi) N K r
            (fun p => -((csm τ p + cr τ p) * dxRaw (galSynth N K r (U ⟨τ, hτ_m⟩)) p)) +
          galProj (lo := S.P.lo) (hi := S.P.hi) N K r (F τ) =
          galProj (lo := S.P.lo) (hi := S.P.hi) N K r (gK K τ) := by
        have hg_eq : gK K τ = fun p => (-((csm τ p + cr τ p) * dxRaw (galSynth N K r (U ⟨τ, hτ_m⟩)) p)) + F τ p :=
          funext fun p => by dsimp only [gK]; rw [hfK_τ]
        rw [hg_eq]
        exact (galProj_add hlo hlt hN (by omega) hAt hAF_unif htr_c hhm_t
          (hF_cont τ hτ_m) (hF_unif τ hτ_m)).symm
      have hg_hm : HmLeRaw (N : ℝ) S.P.lo S.P.hi r (gK K τ) (((r + 1 : ℕ) : ℝ) * (At + AF * wt s_e)) := by
        have hmeas_eq : cylMeas (N : ℝ) S.P.lo S.P.hi =
            volume.restrict (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE S.P.lo S.P.hi) := by
          rw [cylMeas, Measure.prod_restrict, Measure.volume_eq_prod]
        have hg_eq : gK K τ = fun p => (-((csm τ p + cr τ p) * dxRaw (galSynth N K r (U ⟨τ, hτ_m⟩)) p)) + F τ p :=
          funext fun p => by dsimp only [gK]; rw [hfK_τ]
        rw [hg_eq]
        exact hmLeRaw_add hlo hAt hAF_unif
          (by show Integrable _ (volume.restrict _); rw [← hmeas_eq]; exact hhm_t.1)
          (by show Integrable _ (volume.restrict _); rw [← hmeas_eq]; exact (hF_unif τ hτ_m).1)
          hhm_t (hF_unif τ hτ_m)
      have hg_c : ContinuousOn (gK K τ) (univ ×ˢ S.P.E) := by
        have hg_eq : gK K τ = fun p => (-((csm τ p + cr τ p) * dxRaw (galSynth N K r (U ⟨τ, hτ_m⟩)) p)) + F τ p :=
          funext fun p => by dsimp only [gK]; rw [hfK_τ]
        rw [hg_eq]; exact htr_c.add (hF_cont τ hτ_m)
      rw [hproj_τ, show (if h : 0 < lam τ then galFlatOp hS N K r hN h (B τ) else 0) =
          galFlatOp hS N K r hN hlam_τ (B τ) from by simp only [hlam_τ, ↓reduceDIte], add_assoc, hadd_proj,
        ContinuousLinearMap.map_add, galSynth_evalCLM_apply hlo hlt N K (by omega) q hq,
        galSynth_evalCLM_apply hlo hlt N K (by omega) q hq,
        ← flatL_galSynth ϱ hS hN (by omega) hlam_τ (B τ) (U ⟨τ, hτ_m⟩) hq, ← hfK_τ,
        galSynth_galProj hlo hlt hN (by omega) (by positivity) hg_c hg_hm hq]
    have hK_eq_int : ∀ K : ℕ, fK K s q = ∫ τ in s₀..s, intK K τ := fun K => by
      set U := galHighSolOf ϱ hS K hN (by omega) hs hlam_cont hB_cont hlam_pos hpt hAF_unif hF_cont hF_unif hF_meas
      have hUeq := galHighSolOf_eq ϱ hS K hN (by omega) hs hlam_cont hB_cont hlam_pos hpt hAF_unif hF_cont hF_unif hF_meas ⟨s, hs_m⟩
      have hint_U := galHighRHS_intervalIntegrable hS hN (by omega) hs hlam_cont hB_cont hlam_pos hpt hAF_unif
        hF_cont hF_unif hF_meas U ⟨s, hs_m⟩
      have happly := congrArg (galSynth_evalCLM hlo hlt N K (by omega) q hq) hUeq
      have hcomm := (galSynth_evalCLM hlo hlt N K (by omega) q hq).intervalIntegral_comp_comm hint_U
      have hlhs : fK K s q = galSynth_evalCLM hlo hlt N K (by omega) q hq (U ⟨s, hs_m⟩) := by
        rw [galSynth_evalCLM_apply hlo hlt N K (by omega) q hq]; exact congrFun (hfK_eq_fn K s hs_m) q
      rw [hlhs, happly, ← hcomm]
      refine intervalIntegral.integral_congr fun τ hτ => ?_
      have hτ_m : τ ∈ Icc s₀ s_e := by
        rw [Set.uIcc_of_le hs_m.1] at hτ
        exact ⟨hτ.1, hτ.2.trans hs_m.2⟩
      exact hK_pt_eq K τ hτ_m
    -- Uniform `O(N / K)` bound on `|intK K τ - intInf τ|` for `K ≥ 2 * N` and `τ ∈ Icc s₀ s_e`!
    -- First bound `gInf τ` uniformly in `HmLeRaw 4` across `τ ∈ Icc s₀ s_e`
    have hgInf_ok : ∃ A_g : ℝ, 0 ≤ A_g ∧ ∀ τ ∈ Icc s₀ s_e,
        PerXRaw (N : ℝ) (gInf τ) ∧ ContinuousOn (gInf τ) (univ ×ˢ S.P.E) ∧
        HmLeRaw (N : ℝ) S.P.lo S.P.hi 4 (gInf τ) A_g := by
      -- Bound `dxRaw (f τ)` in `H^4` via `dxRaw (fK (2*N) τ) - (dxRaw (fK (2*N) τ) - dxRaw (f τ))`!
      have hU2N_bd : ∃ M2N : ℝ, 0 ≤ M2N ∧ ∀ τ ∈ Icc s₀ s_e,
          HmLeRaw (N : ℝ) S.P.lo S.P.hi 4 (dxRaw (fK (2 * N) τ)) M2N := by
        set U2N := galHighSolOf ϱ hS (2 * N) hN (by omega) hs hlam_cont hB_cont hlam_pos hpt hAF_unif hF_cont hF_unif hF_meas
        have hcont_gn : ContinuousOn (fun τ => √(galNormSq hlo hlt N (2 * N) r (U2N (Set.projIcc s₀ s_e hs τ)))) (Icc s₀ s_e) := by
          have hcsum : ∀ {ι : Type} (s : Finset ι) (g : ι → ℝ → ℝ), (∀ i ∈ s, Continuous (g i)) →
              Continuous (fun τ => ∑ i ∈ s, g i τ) := by
            intro ι s g hg
            induction s using Finset.cons_induction with
            | empty => simpa using continuous_const
            | cons a t ha ih =>
              simp_rw [Finset.sum_cons]
              exact (hg a (Finset.mem_cons_self a t)).add (ih fun i hi => hg i (Finset.mem_cons_of_mem hi))
          refine Continuous.continuousOn ?_
          refine Real.continuous_sqrt.comp ?_
          unfold galNormSq
          refine hcsum (Finset.range (r + 1)) _ fun j _ => ?_
          refine hcsum (Finset.range (r + 1 - j)) _ fun i _ => ?_
          refine continuous_const.mul ?_
          refine hcsum (Finset.univ : Finset {n : ℕ // n ∈ highFinset N (2 * N)}) _ fun n _ => ?_
          refine continuous_const.mul ?_
          have hc1 : Continuous (fun τ => H1D.derivL2CLM hlo hlt r j (U2N (Set.projIcc s₀ s_e hs τ) n).1) :=
            (H1D.derivL2CLM hlo hlt r j).continuous.comp
              (continuous_fst.comp ((continuous_apply n).comp (U2N.continuous.comp continuous_projIcc)))
          have hc2 : Continuous (fun τ => H1D.derivL2CLM hlo hlt r j (U2N (Set.projIcc s₀ s_e hs τ) n).2) :=
            (H1D.derivL2CLM hlo hlt r j).continuous.comp
              (continuous_snd.comp ((continuous_apply n).comp (U2N.continuous.comp continuous_projIcc)))
          exact (hc1.norm.pow 2).add (hc2.norm.pow 2)
        obtain ⟨M_g, hMg⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_gn
        refine ⟨max M_g 0, le_max_right _ _, fun τ hτ => ?_⟩
        have hfK_eq := hfK_eq_fn (2 * N) τ hτ
        have hdx_eq : dxRaw (fK (2 * N) τ) =
            galSynth N (2 * N) (r - 1) (galInclCLM hlo hlt N (2 * N) (Nat.sub_le r 1) (galDxCLM N (2 * N) r (U2N ⟨τ, hτ⟩))) := by
          funext p; rw [hfK_eq, dxRaw_galSynth hlo N (2 * N) (by omega), galSynth_inclCLM hlo hlt N (2 * N) (by omega) (Nat.sub_le r 1)]
        have hsq : √(galNormSq hlo hlt N (2 * N) (r - 1)
            (galInclCLM hlo hlt N (2 * N) (Nat.sub_le r 1) (galDxCLM N (2 * N) r (U2N ⟨τ, hτ⟩)))) ≤ max M_g 0 := by
          calc _ ≤ √(galNormSq hlo hlt N (2 * N) r (U2N ⟨τ, hτ⟩)) :=
                Real.sqrt_le_sqrt (galNormSq_incl_galDx_le hlo hlt (by omega) _)
            _ = |√(galNormSq hlo hlt N (2 * N) r (U2N (Set.projIcc s₀ s_e hs τ)))| := by
                rw [Set.projIcc_of_mem hs hτ, abs_of_nonneg (Real.sqrt_nonneg _)]
            _ ≤ M_g := by simpa [Real.norm_eq_abs] using hMg τ hτ
            _ ≤ max M_g 0 := le_max_left _ _
        rw [hdx_eq]
        exact hmLeRaw_mono_order (by omega) (hmLeRaw_mono_bound (Real.sqrt_nonneg _) hsq
          (hmLeRaw_galSynth_galNormSq hlo hlt hN (by omega) _))
      obtain ⟨M2N, hM2N, hdx2N⟩ := hU2N_bd
      set A_dx : ℝ := ((4 + 1 : ℕ) : ℝ) * (M2N + Q ^ C_c * ((N : ℝ) / (2 * N : ℕ)) * AF * wt s_e)
      have hAdx_nn : 0 ≤ A_dx := by dsimp [A_dx]; positivity
      refine ⟨((4 + 1 : ℕ) : ℝ) * (C_tr4 * A_dx + AF * wt s_e), by positivity, fun τ hτ => ?_⟩
      have hwt_τ := hwt_nn τ hτ
      have hmeas_eq : cylMeas (N : ℝ) S.P.lo S.P.hi =
          volume.restrict (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE S.P.lo S.P.hi) := by
        rw [cylMeas, Measure.prod_restrict, Measure.volume_eq_prod]
      have hdx_per : PerXRaw (N : ℝ) (dxRaw (f τ)) := fun p => by
        have hfn : (fun t => f τ (t, p.2)) = fun t => f τ (t + 2 * π * N, p.2) :=
          funext fun t => ((hcp_f τ hτ).2 (t, p.2)).symm
        unfold dxRaw
        have h1 : deriv (fun t => f τ (t, p.2)) (p.1 + 2 * π * N) =
            deriv (fun t => f τ (t + 2 * π * N, p.2)) p.1 := (deriv_comp_add_const (fun t => f τ (t, p.2)) (2 * π * N) p.1).symm
        rw [h1, ← hfn]
      have hdx_hm4 : HmLeRaw (N : ℝ) S.P.lo S.P.hi 4 (dxRaw (f τ)) A_dx := by
        have hdiff4 : HmLeRaw (N : ℝ) S.P.lo S.P.hi 4 (fun p => dxRaw (fK (2 * N) τ) p - dxRaw (f τ) p)
            (Q ^ C_c * ((N : ℝ) / (2 * N : ℕ)) * AF * wt s_e) :=
          hmLeRaw_mono_bound (by positivity)
            (mul_le_mul_of_nonneg_left (hwt_le_se τ hτ) (by positivity))
            (hmLeRaw_mono_order (by omega) (hdx_hm_rate (2 * N) le_rfl τ hτ).2)
        have hneg4 := hmLeRaw_smul (-1 : ℝ) (by positivity) hdiff4
        rw [abs_neg, abs_one, one_mul] at hneg4
        have hadd := hmLeRaw_add hlo hM2N (by positivity)
          (by show Integrable _ (volume.restrict _); rw [← hmeas_eq]; exact (hdx2N τ hτ).1)
          (by show Integrable _ (volume.restrict _); rw [← hmeas_eq]; exact hneg4.1)
          (hdx2N τ hτ) hneg4
        have heq : dxRaw (f τ) = fun p => dxRaw (fK (2 * N) τ) p + (-1 : ℝ) * (dxRaw (fK (2 * N) τ) p - dxRaw (f τ) p) :=
          funext fun p => by ring
        rw [heq]; exact hadd
      have htr_hm := htr4 τ hτ hAdx_nn hdx_per (hdx_hm_rate (2 * N) le_rfl τ hτ).1 hdx_hm4
      have hF_per_τ : PerXRaw (N : ℝ) (F τ) := hF_per τ hτ
      have hF4 : HmLeRaw (N : ℝ) S.P.lo S.P.hi 4 (F τ) (AF * wt s_e) := hmLeRaw_mono_order (by omega) (hF_unif τ hτ)
      refine ⟨?_, ?_, ?_⟩
      · intro p
        change -((csm τ (p.1 + 2 * π * N, p.2) + cr τ (p.1 + 2 * π * N, p.2)) * dxRaw (f τ) (p.1 + 2 * π * N, p.2)) +
          F τ (p.1 + 2 * π * N, p.2) = _
        rw [hpt.csm_per τ hτ p, hpt.cr_per τ hτ p, hdx_per p, hF_per_τ p]
      · exact ((((hpt.csm_cd τ hτ).continuousOn).add (hpt.cr_cont τ hτ)).mul (hdx_hm_rate (2 * N) le_rfl τ hτ).1).neg.add (hF_cont τ hτ)
      · exact hmLeRaw_add hlo (mul_nonneg hCtr4_pos.le hAdx_nn) hAF_unif
          (by show Integrable _ (volume.restrict _); rw [← hmeas_eq]; exact htr_hm.1)
          (by show Integrable _ (volume.restrict _); rw [← hmeas_eq]; exact hF4.1)
          htr_hm hF4
    obtain ⟨A_g, hAg_nn, hgInf⟩ := hgInf_ok
    -- Uniform `O(N / K)` rate on `|intK K τ - intInf τ|`!
    set M_rate : ℝ := (C_fl * (Q ^ C_lam_pow * (1 + Q ^ C_B_pow) + 1) + C_m * C_tr4) * (Q ^ C_c * AF * wt s_e) + C_tail * A_g
    have hMrate_nn : 0 ≤ M_rate := by dsimp [M_rate]; positivity
    have hint_diff : ∀ K ≥ 2 * N, ∀ τ ∈ Icc s₀ s_e, |intK K τ - intInf τ| ≤ M_rate * ((N : ℝ) / K) := by
      intro K hK τ hτ
      have hwt_τ := hwt_nn τ hτ
      have hlam_τ := hlam_all τ hτ
      have hB_τ := hB_all τ hτ
      have hfK_eq := hfK_eq_fn K τ hτ
      have hfK_per : PerXRaw (N : ℝ) (fK K τ) := by rw [hfK_eq]; exact perXRaw_galSynth hN _
      have hfK_cont : ContinuousOn (fK K τ) (univ ×ˢ S.P.E) := by rw [hfK_eq]; exact continuousOn_galSynth hlo hlt N K (by omega) _
      have hfK_hm4 : HmLeRaw (N : ℝ) S.P.lo S.P.hi 4 (fK K τ)
          (((4 + 1 : ℕ) : ℝ) * (Q ^ C_c * ((N : ℝ) / K) * AF * wt τ + Q ^ C_E * AF * wt τ)) := by
        have hmeas_eq : cylMeas (N : ℝ) S.P.lo S.P.hi =
            volume.restrict (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE S.P.lo S.P.hi) := by
          rw [cylMeas, Measure.prod_restrict, Measure.volume_eq_prod]
        have h1 := hmLeRaw_mono_order (by omega : 4 ≤ r - 2) (hhm_rate K hK τ hτ)
        have h2 := hmLeRaw_mono_order (by omega : 4 ≤ r) (hf_hm_r τ hτ)
        have hadd := hmLeRaw_add hlo (by positivity) (by positivity)
          (by show Integrable _ (volume.restrict _); rw [← hmeas_eq]; exact h1.1)
          (by show Integrable _ (volume.restrict _); rw [← hmeas_eq]; exact h2.1) h1 h2
        have heq : fK K τ = fun p => (fK K τ p - f τ p) + f τ p := funext fun p => by ring
        rwa [heq]
      -- Part A: `|flatL (fK K τ) q - flatL (f τ) q|`
      have hpartA : |flatL ϱ S.P (lam τ) (B τ) (fK K τ) q - flatL ϱ S.P (lam τ) (B τ) (f τ) q| ≤
          C_fl * (Q ^ C_lam_pow * (1 + Q ^ C_B_pow) + 1) * (Q ^ C_c * AF * wt s_e) * ((N : ℝ) / K) := by
        have hlin := flatL_linear_of_hm4 ϱ hS hN hlam_τ.1 (B τ) (by positivity) (by positivity)
          hfK_per hfK_cont hfK_hm4 (hcp_f τ hτ).2 (hcp_f τ hτ).1 (hmLeRaw_mono_order (by omega) (hf_hm_r τ hτ)) (-1) hq
        have hsub_eq : (fun p => fK K τ p + (-1 : ℝ) * f τ p) = fun p => fK K τ p - f τ p := funext fun p => by ring
        rw [hsub_eq] at hlin
        have hfl_diff : flatL ϱ S.P (lam τ) (B τ) (fK K τ) q - flatL ϱ S.P (lam τ) (B τ) (f τ) q =
            flatL ϱ S.P (lam τ) (B τ) (fun p => fK K τ p - f τ p) q := by linarith
        rw [hfl_diff]
        have hdiff_per : PerXRaw (N : ℝ) (fun p => fK K τ p - f τ p) := fun p => by
          have hp1 : fK K τ (p.1 + 2 * π * N, p.2) = fK K τ p := hfK_per p
          have hp2 : f τ (p.1 + 2 * π * N, p.2) = f τ p := (hcp_f τ hτ).2 p
          change fK K τ (p.1 + 2 * π * N, p.2) - f τ (p.1 + 2 * π * N, p.2) = fK K τ p - f τ p
          rw [hp1, hp2]
        have hbd := (hfl_bd hN hlam_τ.1 (B τ) (by positivity) hdiff_per (hfK_cont.sub (hcp_f τ hτ).1)
          (hmLeRaw_mono_order (by omega) (hhm_rate K hK τ hτ)) hq).2
        have hlamB_le : lam τ * (1 + |B τ|) + 1 ≤ Q ^ C_lam_pow * (1 + Q ^ C_B_pow) + 1 := by
          rw [abs_of_nonneg hB_τ.1]
          have h1 : lam τ * (1 + B τ) ≤ Q ^ C_lam_pow * (1 + Q ^ C_B_pow) :=
            mul_le_mul hlam_τ.2.2 (add_le_add le_rfl hB_τ.2) (by linarith) (by positivity)
          linarith
        have hrew : Q ^ C_c * ((N : ℝ) / K) * AF * wt τ ≤ Q ^ C_c * AF * wt s_e * ((N : ℝ) / K) := by
          have : Q ^ C_c * ((N : ℝ) / K) * AF * wt τ = (Q ^ C_c * AF * ((N : ℝ) / K)) * wt τ := by ring
          rw [this]
          exact (mul_le_mul_of_nonneg_left (hwt_le_se τ hτ) (by positivity)).trans_eq (by ring)
        calc |flatL ϱ S.P (lam τ) (B τ) (fun p => fK K τ p - f τ p) q|
            ≤ C_fl * (lam τ * (1 + |B τ|) + 1) * (Q ^ C_c * ((N : ℝ) / K) * AF * wt τ) := hbd
          _ ≤ C_fl * (Q ^ C_lam_pow * (1 + Q ^ C_B_pow) + 1) * (Q ^ C_c * AF * wt s_e * ((N : ℝ) / K)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hlamB_le hCfl_pos.le) hrew (by positivity) (by positivity)
          _ = _ := by ring
      -- Part B: `|cylProj (highFinset N K) (gK K τ) q - cylProj {3N < 2n} (gInf τ) q|`
      have hpartB : |cylProj N (highFinset N K : Set ℕ) (gK K τ) q - cylProj N {n : ℕ | 3 * N < 2 * n} (gInf τ) q| ≤
          (C_m * C_tr4 * (Q ^ C_c * AF * wt s_e) + C_tail * A_g) * ((N : ℝ) / K) := by
        have hg_sub_eq : (fun p => gK K τ p - gInf τ p) =
            fun p => -((csm τ p + cr τ p) * (dxRaw (fK K τ) p - dxRaw (f τ) p)) := funext fun p => by
          dsimp only [gK, gInf]; ring
        have hproj_sub : cylProj N (highFinset N K : Set ℕ) (gK K τ) q - cylProj N (highFinset N K : Set ℕ) (gInf τ) q =
            cylProj N (highFinset N K : Set ℕ) (fun p => gK K τ p - gInf τ p) q := by
          unfold cylProj
          rw [tsum_eq_sum (s := highFinset N K) fun n hn => by simp [hn],
            tsum_eq_sum (s := highFinset N K) fun n hn => by simp [hn],
            tsum_eq_sum (s := highFinset N K) fun n hn => by simp [hn],
            ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun n hn => ?_
          have hn1 : 1 ≤ n := (highFinset_pos hN hn).1
          have hn0 : n ≠ 0 := by omega
          simp only [Finset.mem_coe, hn, ↓reduceIte, hn0]
          have hgK_c : Continuous (fun x => gK K τ (x, q.2)) := by
            have hdx_c : ContinuousOn (dxRaw (fK K τ)) (univ ×ˢ S.P.E) := by
              have heq : dxRaw (fK K τ) = galSynth N K r (galDxCLM N K r _) :=
                funext fun p => by rw [hfK_eq, dxRaw_galSynth hlo N K (by omega)]
              rw [heq]; exact continuousOn_galSynth hlo hlt N K (by omega) _
            exact continuousOn_univ.1 ((((((hpt.csm_cd τ hτ).continuousOn).add (hpt.cr_cont τ hτ)).mul hdx_c).neg.add (hF_cont τ hτ)).comp
              (continuous_id.prodMk continuous_const).continuousOn fun _ _ => ⟨mem_univ _, hq⟩)
          have hgI_c : Continuous (fun x => gInf τ (x, q.2)) :=
            continuousOn_univ.1 ((hgInf τ hτ).2.1.comp (continuous_id.prodMk continuous_const).continuousOn
              fun _ _ => ⟨mem_univ _, hq⟩)
          have hcos_c : Continuous (fun x : ℝ => cos ((n : ℝ) * x / N)) := by fun_prop
          have hsin_c : Continuous (fun x : ℝ => sin ((n : ℝ) * x / N)) := by fun_prop
          have hC : cylModeC N (fun p => gK K τ p - gInf τ p) n q.2 =
              cylModeC N (gK K τ) n q.2 - cylModeC N (gInf τ) n q.2 := by
            unfold cylModeC
            have hrew : (fun x => (gK K τ (x, q.2) - gInf τ (x, q.2)) * cos ((n : ℝ) * x / N)) =
                fun x => gK K τ (x, q.2) * cos ((n : ℝ) * x / N) - gInf τ (x, q.2) * cos ((n : ℝ) * x / N) :=
              funext fun x => by ring
            have hsub := intervalIntegral.integral_sub (μ := volume)
              ((hgK_c.mul hcos_c).intervalIntegrable 0 (2 * π * N))
              ((hgI_c.mul hcos_c).intervalIntegrable 0 (2 * π * N))
            dsimp only [Pi.mul_apply] at hsub
            rw [hrew, hsub]; ring
          have hS' : cylModeS N (fun p => gK K τ p - gInf τ p) n q.2 =
              cylModeS N (gK K τ) n q.2 - cylModeS N (gInf τ) n q.2 := by
            unfold cylModeS
            have hrew : (fun x => (gK K τ (x, q.2) - gInf τ (x, q.2)) * sin ((n : ℝ) * x / N)) =
                fun x => gK K τ (x, q.2) * sin ((n : ℝ) * x / N) - gInf τ (x, q.2) * sin ((n : ℝ) * x / N) :=
              funext fun x => by ring
            have hsub := intervalIntegral.integral_sub (μ := volume)
              ((hgK_c.mul hsin_c).intervalIntegrable 0 (2 * π * N))
              ((hgI_c.mul hsin_c).intervalIntegrable 0 (2 * π * N))
            dsimp only [Pi.mul_apply] at hsub
            rw [hrew, hsub]; ring
          rw [hC, hS']; ring
        have hdx_diff_per : PerXRaw (N : ℝ) (fun p => dxRaw (fK K τ) p - dxRaw (f τ) p) := fun p => by
          have h1 : PerXRaw (N : ℝ) (dxRaw (fK K τ)) := fun a => by
            rw [hfK_eq, dxRaw_galSynth hlo N K (by omega), dxRaw_galSynth hlo N K (by omega)]
            exact perXRaw_galSynth hN _ a
          have h2 : PerXRaw (N : ℝ) (dxRaw (f τ)) := fun a => by
            have hfn : (fun t => f τ (t, a.2)) = fun t => f τ (t + 2 * π * N, a.2) :=
              funext fun t => ((hcp_f τ hτ).2 (t, a.2)).symm
            unfold dxRaw
            rw [(deriv_comp_add_const (fun t => f τ (t, a.2)) (2 * π * N) a.1).symm, ← hfn]
          change dxRaw (fK K τ) (p.1 + 2 * π * N, p.2) - dxRaw (f τ) (p.1 + 2 * π * N, p.2) = _
          rw [h1 p, h2 p]
        have hdx_diff_c : ContinuousOn (fun p => dxRaw (fK K τ) p - dxRaw (f τ) p) (univ ×ˢ S.P.E) := by
          have h1 : ContinuousOn (dxRaw (fK K τ)) (univ ×ˢ S.P.E) := by
            have heq : dxRaw (fK K τ) = galSynth N K r (galDxCLM N K r _) :=
              funext fun p => by rw [hfK_eq, dxRaw_galSynth hlo N K (by omega)]
            rw [heq]; exact continuousOn_galSynth hlo hlt N K (by omega) _
          exact h1.sub (hdx_hm_rate K hK τ hτ).1
        have hgsub_per : PerXRaw (N : ℝ) (fun p => gK K τ p - gInf τ p) := by
          rw [hg_sub_eq]; intro p
          have hp1 : csm τ (p.1 + 2 * π * N, p.2) = csm τ p := hpt.csm_per τ hτ p
          have hp2 : cr τ (p.1 + 2 * π * N, p.2) = cr τ p := hpt.cr_per τ hτ p
          have hp3 : dxRaw (fK K τ) (p.1 + 2 * π * N, p.2) - dxRaw (f τ) (p.1 + 2 * π * N, p.2) =
              dxRaw (fK K τ) p - dxRaw (f τ) p := hdx_diff_per p
          change -((csm τ (p.1 + 2 * π * N, p.2) + cr τ (p.1 + 2 * π * N, p.2)) *
              (dxRaw (fK K τ) (p.1 + 2 * π * N, p.2) - dxRaw (f τ) (p.1 + 2 * π * N, p.2))) = _
          rw [hp1, hp2, hp3]
        have hgsub_c : ContinuousOn (fun p => gK K τ p - gInf τ p) (univ ×ˢ S.P.E) := by
          rw [hg_sub_eq]
          exact ((((hpt.csm_cd τ hτ).continuousOn).add (hpt.cr_cont τ hτ)).mul hdx_diff_c).neg
        have hgsub_hm4 : HmLeRaw (N : ℝ) S.P.lo S.P.hi 4 (fun p => gK K τ p - gInf τ p)
            (C_tr4 * (Q ^ C_c * ((N : ℝ) / K) * AF * wt τ)) := by
          rw [hg_sub_eq]
          exact htr4 τ hτ (by positivity) hdx_diff_per hdx_diff_c (hmLeRaw_mono_order (by omega) (hdx_hm_rate K hK τ hτ).2)
        have hB1 : |cylProj N (highFinset N K : Set ℕ) (fun p => gK K τ p - gInf τ p) q| ≤
            C_m * C_tr4 * (Q ^ C_c * AF * wt s_e) * ((N : ℝ) / K) := by
          refine (hcylProj_abs _ (by positivity) hgsub_per hgsub_c hgsub_hm4).trans ?_
          have hrew : C_m * (C_tr4 * (Q ^ C_c * ((N : ℝ) / K) * AF * wt τ)) =
              (C_m * C_tr4 * Q ^ C_c * AF * ((N : ℝ) / K)) * wt τ := by ring
          rw [hrew]
          exact (mul_le_mul_of_nonneg_left (hwt_le_se τ hτ) (by positivity)).trans_eq (by ring)
        have hB2 : |cylProj N (highFinset N K : Set ℕ) (gInf τ) q - cylProj N {n : ℕ | 3 * N < 2 * n} (gInf τ) q| ≤
            C_tail * A_g * ((N : ℝ) / K) := by
          rw [abs_sub_comm]
          exact (htail_bd hN (by omega : 1 ≤ K) hAg_nn (hgInf τ hτ).1 (hgInf τ hτ).2.1 (hgInf τ hτ).2.2 q hq).trans_eq (by ring)
        have htri : |cylProj N (highFinset N K : Set ℕ) (gK K τ) q - cylProj N {n : ℕ | 3 * N < 2 * n} (gInf τ) q| ≤
            |cylProj N (highFinset N K : Set ℕ) (gK K τ) q - cylProj N (highFinset N K : Set ℕ) (gInf τ) q| +
            |cylProj N (highFinset N K : Set ℕ) (gInf τ) q - cylProj N {n : ℕ | 3 * N < 2 * n} (gInf τ) q| := by
          calc |cylProj N (highFinset N K : Set ℕ) (gK K τ) q - cylProj N {n : ℕ | 3 * N < 2 * n} (gInf τ) q|
              = |(cylProj N (highFinset N K : Set ℕ) (gK K τ) q - cylProj N (highFinset N K : Set ℕ) (gInf τ) q) +
                 (cylProj N (highFinset N K : Set ℕ) (gInf τ) q - cylProj N {n : ℕ | 3 * N < 2 * n} (gInf τ) q)| := by ring_nf
            _ ≤ _ := abs_add_le _ _
        rw [hproj_sub] at htri
        calc _ ≤ C_m * C_tr4 * (Q ^ C_c * AF * wt s_e) * ((N : ℝ) / K) + C_tail * A_g * ((N : ℝ) / K) :=
              htri.trans (add_le_add hB1 hB2)
          _ = _ := by ring
      have htri_all : |intK K τ - intInf τ| ≤
          |flatL ϱ S.P (lam τ) (B τ) (fK K τ) q - flatL ϱ S.P (lam τ) (B τ) (f τ) q| +
          |cylProj N (highFinset N K : Set ℕ) (gK K τ) q - cylProj N {n : ℕ | 3 * N < 2 * n} (gInf τ) q| := by
        dsimp only [intK, intInf]
        calc |(flatL ϱ S.P (lam τ) (B τ) (fK K τ) q + cylProj N (highFinset N K : Set ℕ) (gK K τ) q) -
              (flatL ϱ S.P (lam τ) (B τ) (f τ) q + cylProj N {n : ℕ | 3 * N < 2 * n} (gInf τ) q)|
            = |(flatL ϱ S.P (lam τ) (B τ) (fK K τ) q - flatL ϱ S.P (lam τ) (B τ) (f τ) q) +
               (cylProj N (highFinset N K : Set ℕ) (gK K τ) q - cylProj N {n : ℕ | 3 * N < 2 * n} (gInf τ) q)| := by ring_nf
          _ ≤ _ := abs_add_le _ _
      calc |intK K τ - intInf τ| ≤ _ := htri_all.trans (add_le_add hpartA hpartB)
        _ = M_rate * ((N : ℝ) / K) := by dsimp [M_rate]; ring
    -- Uniform bound on `|intInf τ|` so `|intK (2N + k) τ|` is dominated by a constant!
    have hintInf_bd : ∃ M_inf : ℝ, 0 ≤ M_inf ∧ ∀ τ ∈ Icc s₀ s_e, |intInf τ| ≤ M_inf := by
      refine ⟨C_fl * (Q ^ C_lam_pow * (1 + Q ^ C_B_pow) + 1) * (Q ^ C_E * AF * wt s_e) + C_m * A_g,
        by positivity, fun τ hτ => ?_⟩
      have hlam_τ := hlam_all τ hτ
      have hB_τ := hB_all τ hτ
      have hwt_τ := hwt_nn τ hτ
      have h1 := (hfl_bd hN hlam_τ.1 (B τ) (by positivity) (hcp_f τ hτ).2 (hcp_f τ hτ).1
        (hmLeRaw_mono_order (by omega) (hf_hm_r τ hτ)) hq).2
      have hlamB_le : lam τ * (1 + |B τ|) + 1 ≤ Q ^ C_lam_pow * (1 + Q ^ C_B_pow) + 1 := by
        rw [abs_of_nonneg hB_τ.1]
        have h1 : lam τ * (1 + B τ) ≤ Q ^ C_lam_pow * (1 + Q ^ C_B_pow) :=
          mul_le_mul hlam_τ.2.2 (add_le_add le_rfl hB_τ.2) (by linarith [hB_τ.1]) (by positivity)
        linarith
      have h1' : |flatL ϱ S.P (lam τ) (B τ) (f τ) q| ≤
          C_fl * (Q ^ C_lam_pow * (1 + Q ^ C_B_pow) + 1) * (Q ^ C_E * AF * wt s_e) :=
        h1.trans (mul_le_mul (mul_le_mul_of_nonneg_left hlamB_le hCfl_pos.le)
          (mul_le_mul_of_nonneg_left (hwt_le_se τ hτ) (by positivity)) (by positivity) (by positivity))
      have h2 := hcylProj_abs {n : ℕ | 3 * N < 2 * n} hAg_nn (hgInf τ hτ).1 (hgInf τ hτ).2.1 (hgInf τ hτ).2.2
      exact (abs_add_le _ _).trans (add_le_add h1' h2)
    obtain ⟨M_inf, hMinf_nn, hMinf⟩ := hintInf_bd
    -- Pass `K → ∞` in `fK K s q = ∫ τ in s₀..s, intK K τ` by Dominated Convergence!
    have hlim_int : Tendsto (fun k : ℕ => ∫ τ in s₀..s, intK (k + 2 * N) τ) atTop (𝓝 (∫ τ in s₀..s, intInf τ)) := by
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => M_inf + M_rate + 1) ?_ ?_
        intervalIntegrable_const ?_
      · refine Eventually.of_forall fun k => ?_
        set K := k + 2 * N
        set U := galHighSolOf ϱ hS K hN (by omega) hs hlam_cont hB_cont hlam_pos hpt hAF_unif hF_cont hF_unif hF_meas
        have hint_U := galHighRHS_intervalIntegrable hS hN (by omega) hs hlam_cont hB_cont hlam_pos hpt hAF_unif
          hF_cont hF_unif hF_meas U ⟨s, hs_m⟩
        have hcomp_m : AEStronglyMeasurable (fun τ => galSynth_evalCLM hlo hlt N K (by omega) q hq
            ((if h : 0 < lam τ then galFlatOp hS N K r hN h (B τ) else 0) (U (Set.projIcc s₀ s_e hs τ)) +
             galProj N K r (fun p => -((csm τ p + cr τ p) * dxRaw (galSynth N K r (U (Set.projIcc s₀ s_e hs τ))) p)) +
             galProj N K r (F τ))) (volume.restrict (uIoc s₀ s)) := by
          have hint1 : IntegrableOn _ (Ioc s₀ s) volume := hint_U.1
          rw [Set.uIoc_of_le hs_m.1]
          exact ((galSynth_evalCLM hlo hlt N K (by omega) q hq).integrable_comp hint1).aestronglyMeasurable
        refine hcomp_m.congr ?_
        filter_upwards [ae_restrict_mem measurableSet_uIoc] with τ hτ
        have hτ_m : τ ∈ Icc s₀ s_e := by
          rw [Set.uIoc_of_le hs_m.1] at hτ
          exact ⟨hτ.1.le, hτ.2.trans hs_m.2⟩
        exact hK_pt_eq K τ hτ_m
      · refine Eventually.of_forall fun k => Eventually.of_forall fun τ hτ => ?_
        have hτ_m : τ ∈ Icc s₀ s_e := by
          rw [Set.uIoc_of_le hs_m.1] at hτ
          exact ⟨hτ.1.le, hτ.2.trans hs_m.2⟩
        rw [Real.norm_eq_abs]
        have h1 := hint_diff (k + 2 * N) (Nat.le_add_left _ _) τ hτ_m
        have h2 := hMinf τ hτ_m
        have hdiv : (N : ℝ) / (k + 2 * N : ℕ) ≤ 1 := by
          rw [div_le_one (Nat.cast_pos.2 (by omega))]; exact_mod_cast (show N ≤ k + 2 * N by omega)
        have h3 : M_rate * ((N : ℝ) / (k + 2 * N : ℕ)) ≤ M_rate :=
          (mul_le_mul_of_nonneg_left hdiv hMrate_nn).trans_eq (mul_one _)
        have htri : |intK (k + 2 * N) τ| ≤ |intK (k + 2 * N) τ - intInf τ| + |intInf τ| := by
          calc |intK (k + 2 * N) τ| = |(intK (k + 2 * N) τ - intInf τ) + intInf τ| := by ring_nf
            _ ≤ _ := abs_add_le _ _
        linarith
      · refine Eventually.of_forall fun τ hτ => ?_
        have hτ_m : τ ∈ Icc s₀ s_e := by
          rw [Set.uIoc_of_le hs_m.1] at hτ
          exact ⟨hτ.1.le, hτ.2.trans hs_m.2⟩
        rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨k₀, hk₀⟩ := exists_nat_gt (M_rate * (N : ℝ) / ε)
        refine ⟨k₀, fun k hk => ?_⟩
        rw [Real.dist_eq]
        refine (hint_diff (k + 2 * N) (Nat.le_add_left _ _) τ hτ_m).trans_lt ?_
        have hpos : (0 : ℝ) < (k + 2 * N : ℕ) := Nat.cast_pos.2 (by omega)
        have hrew : M_rate * ((N : ℝ) / (k + 2 * N : ℕ)) = (M_rate * (N : ℝ)) / (k + 2 * N : ℕ) := by ring
        rw [hrew, div_lt_iff₀ hpos]
        have hlt' : M_rate * (N : ℝ) / ε < (k + 2 * N : ℕ) :=
          lt_of_lt_of_le hk₀ (by exact_mod_cast (hk.trans (Nat.le_add_right k (2 * N))))
        have h2 := (div_lt_iff₀ hε).1 hlt'; linarith
    have hlim_lhs : Tendsto (fun k : ℕ => fK (k + 2 * N) s q) atTop (𝓝 (f s q)) :=
      (hlim_f s hs_m q).comp (tendsto_add_atTop_nat (2 * N))
    exact tendsto_nhds_unique (hlim_lhs.congr fun k => hK_eq_int (k + 2 * N)) hlim_int
  exact ⟨hmeas_f, hhigh_f, hmild_f⟩

/-- Linearity of `earlyHighSol` in the forcing `F` (`r ≥ 6`). -/
theorem earlyHighSol_linear (ϱ : GevreyBump) {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    {r : ℕ} (hr : 6 ≤ r) {C_lam_pow C_B_pow : ℝ} (hCLp : 0 ≤ C_lam_pow) (hCBp : 0 ≤ C_B_pow) :
    ∃ P_min Q_min : ℝ, 2 ≤ Q_min ∧
      ∀ {N : ℕ} (hN : 1 ≤ N) {Q P s₀ s_e : ℝ},
        Q_min ≤ Q → P_min ≤ P → ∀ (hs : s₀ ≤ s_e), s_e - s₀ ≤ Q ^ 2 →
        ∀ {lam B : ℝ → ℝ},
          AntitoneOn lam (Icc s₀ s_e) → AntitoneOn B (Icc s₀ s_e) →
          (∀ s ∈ Icc s₀ s_e, 0 < lam s ∧ (5 / 4 : ℝ) * S.lamC ≤ (3 / 2 : ℝ) * lam s ∧ lam s ≤ Q ^ C_lam_pow) →
          (∀ s ∈ Icc s₀ s_e, 0 ≤ B s ∧ B s ≤ Q ^ C_B_pow) →
          (hlam_cont : ContinuousOn lam (Icc s₀ s_e)) → (hB_cont : ContinuousOn B (Icc s₀ s_e)) →
          (hlam_pos : ∀ s ∈ Icc s₀ s_e, 0 < lam s) →
          ∀ {csm cr : ℝ → ℝ × ℝ → ℝ}
            (hpt : RawPertOK S.P.lo S.P.hi N r (Icc s₀ s_e) (Q ^ (-P)) csm cr (fun _ _ _ => 0))
            {F₁ F₂ : ℝ → ℝ × ℝ → ℝ} {A₁ A₂ : ℝ} (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂)
            (hF₁_c : ∀ s ∈ Icc s₀ s_e, ContinuousOn (F₁ s) (univ ×ˢ S.P.E))
            (hF₁_hm : ∀ s ∈ Icc s₀ s_e, HmLeRaw (N : ℝ) S.P.lo S.P.hi r (F₁ s) A₁)
            (hF₁_m : ∀ q : ℝ × ℝ, q.2 ∈ S.P.E → AEStronglyMeasurable (fun s => F₁ s q) (volume.restrict (Icc s₀ s_e)))
            (hF₂_c : ∀ s ∈ Icc s₀ s_e, ContinuousOn (F₂ s) (univ ×ˢ S.P.E))
            (hF₂_hm : ∀ s ∈ Icc s₀ s_e, HmLeRaw (N : ℝ) S.P.lo S.P.hi r (F₂ s) A₂)
            (hF₂_m : ∀ q : ℝ × ℝ, q.2 ∈ S.P.E → AEStronglyMeasurable (fun s => F₂ s q) (volume.restrict (Icc s₀ s_e)))
            (t : ℝ) {A₁₂ : ℝ} (hA₁₂ : 0 ≤ A₁₂)
            (hF₁₂_c : ∀ s ∈ Icc s₀ s_e, ContinuousOn (fun p => F₁ s p + t * F₂ s p) (univ ×ˢ S.P.E))
            (hF₁₂_hm : ∀ s ∈ Icc s₀ s_e, HmLeRaw (N : ℝ) S.P.lo S.P.hi r (fun p => F₁ s p + t * F₂ s p) A₁₂)
            (hF₁₂_m : ∀ q : ℝ × ℝ, q.2 ∈ S.P.E → AEStronglyMeasurable (fun s => F₁ s q + t * F₂ s q) (volume.restrict (Icc s₀ s_e))),
            ∀ s ∈ Icc s₀ s_e, ∀ q : ℝ × ℝ,
              earlyHighSol ϱ hS hN (by omega) hs hlam_cont hB_cont hlam_pos hpt hA₁₂ hF₁₂_c hF₁₂_hm hF₁₂_m s q =
                earlyHighSol ϱ hS hN (by omega) hs hlam_cont hB_cont hlam_pos hpt hA₁ hF₁_c hF₁_hm hF₁_m s q +
                t * earlyHighSol ϱ hS hN (by omega) hs hlam_cont hB_cont hlam_pos hpt hA₂ hF₂_c hF₂_hm hF₂_m s q := by
  have hlo := hS.strip.lo_pos
  have hlt := hS.strip.lo_lt_hi
  obtain ⟨P_min, _, _, Q_min, hQmin2, _, _, happ⟩ := earlyHighSol_approx_rates ϱ hS hr hCLp hCBp
  refine ⟨P_min, Q_min, hQmin2, ?_⟩
  intro N hN Q P s₀ s_e hQ hP hs hlen lam B hlam_anti hB_anti hlam_all hB_all hlam_cont hB_cont hlam_pos
    csm cr hpt F₁ F₂ A₁ A₂ hA₁ hA₂ hF₁_c hF₁_hm hF₁_m hF₂_c hF₂_hm hF₂_m t A₁₂ hA₁₂ hF₁₂_c hF₁₂_hm hF₁₂_m s hs_m q
  have hwt1_nn : ∀ τ ∈ Icc s₀ s_e, (0 : ℝ) ≤ (fun _ => (1 : ℝ)) τ := fun _ _ => zero_le_one
  have hwt1_mono : MonotoneOn (fun _ : ℝ => (1 : ℝ)) (Icc s₀ s_e) := fun _ _ _ _ _ => le_rfl
  have hA1' : 0 ≤ A₁ * 1 := by simpa only [mul_one] using hA₁
  have hA2' : 0 ≤ A₂ * 1 := by simpa only [mul_one] using hA₂
  have hA12' : 0 ≤ A₁₂ * 1 := by simpa only [mul_one] using hA₁₂
  have hhm1' : ∀ τ ∈ Icc s₀ s_e, HmLeRaw (N : ℝ) S.P.lo S.P.hi r (F₁ τ) (A₁ * 1) :=
    fun τ hτ => by simpa only [mul_one] using hF₁_hm τ hτ
  have hhm2' : ∀ τ ∈ Icc s₀ s_e, HmLeRaw (N : ℝ) S.P.lo S.P.hi r (F₂ τ) (A₂ * 1) :=
    fun τ hτ => by simpa only [mul_one] using hF₂_hm τ hτ
  have hhm12' : ∀ τ ∈ Icc s₀ s_e, HmLeRaw (N : ℝ) S.P.lo S.P.hi r (fun p => F₁ τ p + t * F₂ τ p) (A₁₂ * 1) :=
    fun τ hτ => by simpa only [mul_one] using hF₁₂_hm τ hτ
  have hlim1 := (happ hN hQ hP hs hlen hlam_anti hB_anti hlam_all hB_all hwt1_nn hwt1_mono hpt hA₁ hF₁_c
    hhm1' hF₁_m hlam_cont hB_cont hlam_pos hhm1' hA1').1 s hs_m q
  have hlim2 := (happ hN hQ hP hs hlen hlam_anti hB_anti hlam_all hB_all hwt1_nn hwt1_mono hpt hA₂ hF₂_c
    hhm2' hF₂_m hlam_cont hB_cont hlam_pos hhm2' hA2').1 s hs_m q
  have hlim12 := (happ hN hQ hP hs hlen hlam_anti hB_anti hlam_all hB_all hwt1_nn hwt1_mono hpt hA₁₂ hF₁₂_c
    hhm12' hF₁₂_m hlam_cont hB_cont hlam_pos hhm12' hA12').1 s hs_m q
  have hptK : ∀ K : ℕ,
      (if h : s ∈ Icc s₀ s_e then
        galSynth N K r (galHighSolOf ϱ hS K hN (by omega) hs hlam_cont hB_cont hlam_pos hpt
          hA12' hF₁₂_c hhm12' hF₁₂_m ⟨s, h⟩) q
      else 0) =
      (if h : s ∈ Icc s₀ s_e then
        galSynth N K r (galHighSolOf ϱ hS K hN (by omega) hs hlam_cont hB_cont hlam_pos hpt
          hA1' hF₁_c hhm1' hF₁_m ⟨s, h⟩) q
      else 0) +
      t * (if h : s ∈ Icc s₀ s_e then
        galSynth N K r (galHighSolOf ϱ hS K hN (by omega) hs hlam_cont hB_cont hlam_pos hpt
          hA2' hF₂_c hhm2' hF₂_m ⟨s, h⟩) q
      else 0) := fun K => by
    simp only [hs_m, ↓reduceDIte]
    rw [galHighSolOf_linear ϱ hS K hN (by omega) hs hlam_cont hB_cont hlam_pos hpt
      hA1' hA2' hA12' hF₁_c hhm1' hF₁_m hF₂_c hhm2' hF₂_m hF₁₂_c hhm12' hF₁₂_m
      t (fun _ _ _ _ => rfl) ⟨s, hs_m⟩,
      galSynth_add hlo hlt N K (by omega), galSynth_smul hlo N K (by omega)]
  dsimp only at hlim1 hlim2 hlim12
  have heq_f1 : earlyHighSol ϱ hS hN (by omega) hs hlam_cont hB_cont hlam_pos hpt hA1' hF₁_c hhm1' hF₁_m =
      earlyHighSol ϱ hS hN (by omega) hs hlam_cont hB_cont hlam_pos hpt hA₁ hF₁_c hF₁_hm hF₁_m :=
    earlyHighSol_bound_indep _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  have heq_f2 : earlyHighSol ϱ hS hN (by omega) hs hlam_cont hB_cont hlam_pos hpt hA2' hF₂_c hhm2' hF₂_m =
      earlyHighSol ϱ hS hN (by omega) hs hlam_cont hB_cont hlam_pos hpt hA₂ hF₂_c hF₂_hm hF₂_m :=
    earlyHighSol_bound_indep _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  have heq_f12 : earlyHighSol ϱ hS hN (by omega) hs hlam_cont hB_cont hlam_pos hpt hA12' hF₁₂_c hhm12' hF₁₂_m =
      earlyHighSol ϱ hS hN (by omega) hs hlam_cont hB_cont hlam_pos hpt hA₁₂ hF₁₂_c hF₁₂_hm hF₁₂_m :=
    earlyHighSol_bound_indep _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  rw [heq_f1] at hlim1; rw [heq_f2] at hlim2; rw [heq_f12] at hlim12
  exact tendsto_nhds_unique (hlim12.congr hptK) (hlim1.add (hlim2.const_mul t))

/-- Exact reflection covariance of `earlyHighSol` (`reflFnRaw (earlyHighSol F s) = earlyHighSol (reflFnRaw F) s`)
when `csm` and `cr` are odd under `p ↦ -p` (`r ≥ 6`). -/
theorem earlyHighSol_refl (ϱ : GevreyBump) {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    {r : ℕ} (hr : 6 ≤ r) {C_lam_pow C_B_pow : ℝ} (hCLp : 0 ≤ C_lam_pow) (hCBp : 0 ≤ C_B_pow) :
    ∃ P_min Q_min : ℝ, 2 ≤ Q_min ∧
      ∀ {N : ℕ} (hN : 1 ≤ N) {Q P s₀ s_e : ℝ},
        Q_min ≤ Q → P_min ≤ P → ∀ (hs : s₀ ≤ s_e), s_e - s₀ ≤ Q ^ 2 →
        ∀ {lam B : ℝ → ℝ},
          AntitoneOn lam (Icc s₀ s_e) → AntitoneOn B (Icc s₀ s_e) →
          (∀ s ∈ Icc s₀ s_e, 0 < lam s ∧ (5 / 4 : ℝ) * S.lamC ≤ (3 / 2 : ℝ) * lam s ∧ lam s ≤ Q ^ C_lam_pow) →
          (∀ s ∈ Icc s₀ s_e, 0 ≤ B s ∧ B s ≤ Q ^ C_B_pow) →
          (hlam_cont : ContinuousOn lam (Icc s₀ s_e)) → (hB_cont : ContinuousOn B (Icc s₀ s_e)) →
          (hlam_pos : ∀ s ∈ Icc s₀ s_e, 0 < lam s) →
          ∀ {csm cr : ℝ → ℝ × ℝ → ℝ}
            (hpt : RawPertOK S.P.lo S.P.hi N r (Icc s₀ s_e) (Q ^ (-P)) csm cr (fun _ _ _ => 0))
            (_hc_odd : ∀ s ∈ Icc s₀ s_e, ∀ p : ℝ × ℝ, csm s (-p) = -csm s p ∧ cr s (-p) = -cr s p)
            {F : ℝ → ℝ × ℝ → ℝ} {AF : ℝ} (hAF : 0 ≤ AF)
            (hF_per : ∀ s ∈ Icc s₀ s_e, PerXRaw (N : ℝ) (F s))
            (hF_cont : ∀ s ∈ Icc s₀ s_e, ContinuousOn (F s) (univ ×ˢ S.P.E))
            (hF_hm : ∀ s ∈ Icc s₀ s_e, HmLeRaw (N : ℝ) S.P.lo S.P.hi r (F s) AF)
            (hF_meas : ∀ q : ℝ × ℝ, q.2 ∈ S.P.E → AEStronglyMeasurable (fun s => F s q) (volume.restrict (Icc s₀ s_e))),
            ∀ s ∈ Icc s₀ s_e, ∀ q : ℝ × ℝ,
              earlyHighSol ϱ hS hN (by omega) hs hlam_cont hB_cont hlam_pos hpt hAF
                (fun τ hτ => continuousOn_reflFnRaw (hF_cont τ hτ))
                (fun τ hτ => hmLeRaw_reflFnRaw (hF_per τ hτ) (hF_hm τ hτ))
                (fun p hp => (hF_meas (-p) (symE_neg_mem hp)).neg) s q =
              reflFnRaw (earlyHighSol ϱ hS hN (by omega) hs hlam_cont hB_cont hlam_pos hpt hAF hF_cont hF_hm hF_meas s) q := by
  have hlo := hS.strip.lo_pos
  have hlt := hS.strip.lo_lt_hi
  obtain ⟨P_min, _, _, Q_min, hQmin2, _, _, happ⟩ := earlyHighSol_approx_rates ϱ hS hr hCLp hCBp
  refine ⟨P_min, Q_min, hQmin2, ?_⟩
  intro N hN Q P s₀ s_e hQ hP hs hlen lam B hlam_anti hB_anti hlam_all hB_all hlam_cont hB_cont hlam_pos
    csm cr hpt hc_odd F AF hAF hF_per hF_cont hF_hm hF_meas s hs_m q
  have hwt1_nn : ∀ τ ∈ Icc s₀ s_e, (0 : ℝ) ≤ (fun _ => (1 : ℝ)) τ := fun _ _ => zero_le_one
  have hwt1_mono : MonotoneOn (fun _ : ℝ => (1 : ℝ)) (Icc s₀ s_e) := fun _ _ _ _ _ => le_rfl
  have hAF' : 0 ≤ AF * 1 := by simpa only [mul_one] using hAF
  have hhm' : ∀ τ ∈ Icc s₀ s_e, HmLeRaw (N : ℝ) S.P.lo S.P.hi r (F τ) (AF * 1) :=
    fun τ hτ => by simpa only [mul_one] using hF_hm τ hτ
  have hhm_r' : ∀ τ ∈ Icc s₀ s_e, HmLeRaw (N : ℝ) S.P.lo S.P.hi r (reflFnRaw (F τ)) (AF * 1) :=
    fun τ hτ => by simpa only [mul_one] using hmLeRaw_reflFnRaw (hF_per τ hτ) (hF_hm τ hτ)
  have hmeas_r : ∀ p : ℝ × ℝ, p.2 ∈ S.P.E →
      AEStronglyMeasurable (fun τ => reflFnRaw (F τ) p) (volume.restrict (Icc s₀ s_e)) :=
    fun p hp => (hF_meas (-p) (symE_neg_mem hp)).neg
  have hlim_orig := ((happ hN hQ hP hs hlen hlam_anti hB_anti hlam_all hB_all hwt1_nn hwt1_mono hpt hAF hF_cont
    hhm' hF_meas hlam_cont hB_cont hlam_pos hhm' hAF').1 s hs_m (-q)).neg
  have hlim_refl := (happ hN hQ hP hs hlen hlam_anti hB_anti hlam_all hB_all hwt1_nn hwt1_mono hpt hAF
    (fun τ hτ => continuousOn_reflFnRaw (hF_cont τ hτ)) hhm_r' hmeas_r
    hlam_cont hB_cont hlam_pos hhm_r' hAF').1 s hs_m q
  dsimp only at hlim_orig hlim_refl
  have hptK : ∀ K : ℕ,
      (if h : s ∈ Icc s₀ s_e then
        galSynth N K r (galHighSolOf ϱ hS K hN (by omega) hs hlam_cont hB_cont hlam_pos hpt
          hAF' (fun τ hτ => continuousOn_reflFnRaw (hF_cont τ hτ)) hhm_r' hmeas_r ⟨s, h⟩) q
      else 0) =
      -(if h : s ∈ Icc s₀ s_e then
        galSynth N K r (galHighSolOf ϱ hS K hN (by omega) hs hlam_cont hB_cont hlam_pos hpt
          hAF' hF_cont hhm' hF_meas ⟨s, h⟩) (-q)
      else 0) := fun K => by
    simp only [hs_m, ↓reduceDIte]
    have hUr := galHighSolOf_refl ϱ hS K hN (by omega) hs hlam_cont hB_cont hlam_pos hpt
      hc_odd hAF' hF_per hF_cont hhm' hF_meas ⟨s, hs_m⟩
    rw [← hUr]
    by_cases hq : q.2 ∈ S.P.E
    · exact galSynth_galReflCLM hlo (by omega) _ hq
    · have hq' : q.2 ∉ symE S.P.lo S.P.hi := hq
      have hnq' : (-q).2 ∉ symE S.P.lo S.P.hi := fun h => hq' (by
        have h1 : -((-q).2) ∈ symE S.P.lo S.P.hi := symE_neg_mem h
        simpa only [Prod.snd_neg, neg_neg] using h1)
      unfold galSynth
      simp only [hq', hnq', ↓reduceIte, neg_zero]
  have heq1 : earlyHighSol ϱ hS hN (by omega) hs hlam_cont hB_cont hlam_pos hpt hAF' hF_cont hhm' hF_meas =
      earlyHighSol ϱ hS hN (by omega) hs hlam_cont hB_cont hlam_pos hpt hAF hF_cont hF_hm hF_meas :=
    earlyHighSol_bound_indep _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  have heq2 : earlyHighSol ϱ hS hN (by omega) hs hlam_cont hB_cont hlam_pos hpt hAF'
      (fun τ hτ => continuousOn_reflFnRaw (hF_cont τ hτ)) hhm_r' hmeas_r =
      earlyHighSol ϱ hS hN (by omega) hs hlam_cont hB_cont hlam_pos hpt hAF
        (fun τ hτ => continuousOn_reflFnRaw (hF_cont τ hτ))
        (fun τ hτ => hmLeRaw_reflFnRaw (hF_per τ hτ) (hF_hm τ hτ))
        (fun p hp => (hF_meas (-p) (symE_neg_mem hp)).neg) :=
    earlyHighSol_bound_indep _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  rw [heq1] at hlim_orig; rw [heq2] at hlim_refl
  exact tendsto_nhds_unique (hlim_refl.congr hptK) hlim_orig

/-- **Uniform `HmContOn` at order `r` (`r ≥ 6`) for `earlyHighSol`**, using `hpt` at order `r + 1`
(which matches `EarlyPert.OK` at `m` when `r = m - 1`)!
Proved via `iSup` horizontal truncation + Steklov `galLiftCLM` vertical smoothing +
`galHighSol_L2time_bound` + `galHighSol_lip_lower` at `r + 1` + Dominated Convergence. -/
theorem earlyHighSol_hmContOn (ϱ : GevreyBump) {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    {r : ℕ} (hr : 6 ≤ r) {C_lam_pow C_B_pow : ℝ} (hCLp : 0 ≤ C_lam_pow) (hCBp : 0 ≤ C_B_pow) :
    ∃ P_min Q_min : ℝ, 2 ≤ Q_min ∧
      ∀ {N : ℕ} (hN : 1 ≤ N) {Q P s₀ s_e : ℝ},
        Q_min ≤ Q → P_min ≤ P → ∀ (hs : s₀ ≤ s_e), s_e - s₀ ≤ Q ^ 2 →
        ∀ {lam B wt : ℝ → ℝ},
          AntitoneOn lam (Icc s₀ s_e) → AntitoneOn B (Icc s₀ s_e) →
          (∀ s ∈ Icc s₀ s_e, 0 < lam s ∧ (5 / 4 : ℝ) * S.lamC ≤ (3 / 2 : ℝ) * lam s ∧ lam s ≤ Q ^ C_lam_pow) →
          (∀ s ∈ Icc s₀ s_e, 0 ≤ B s ∧ B s ≤ Q ^ C_B_pow) →
          (∀ s ∈ Icc s₀ s_e, 0 ≤ wt s) → MonotoneOn wt (Icc s₀ s_e) →
          ∀ {csm cr : ℝ → ℝ × ℝ → ℝ}
            (hpt : RawPertOK S.P.lo S.P.hi N (r + 1) (Icc s₀ s_e) (Q ^ (-P)) csm cr (fun _ _ _ => 0))
            {F : ℝ → ℝ × ℝ → ℝ} {AF : ℝ} (hAF : 0 ≤ AF)
            (hF_cont : ∀ s ∈ Icc s₀ s_e, ContinuousOn (F s) (univ ×ˢ S.P.E))
            (hF_hm : ∀ s ∈ Icc s₀ s_e, HmLeRaw (N : ℝ) S.P.lo S.P.hi r (F s) (AF * wt s))
            (hF_meas : ∀ q : ℝ × ℝ, q.2 ∈ S.P.E → AEStronglyMeasurable (fun s => F s q) (volume.restrict (Icc s₀ s_e)))
            (hlam_cont : ContinuousOn lam (Icc s₀ s_e)) (hB_cont : ContinuousOn B (Icc s₀ s_e))
            (hlam_pos : ∀ s ∈ Icc s₀ s_e, 0 < lam s)
            (hF_unif : ∀ s ∈ Icc s₀ s_e, HmLeRaw (N : ℝ) S.P.lo S.P.hi r (F s) (AF * wt s_e))
            (hAF_unif : 0 ≤ AF * wt s_e),
            let f := earlyHighSol ϱ hS hN (by omega) hs hlam_cont hB_cont hlam_pos
              (rawPertOK_zero_mono (Nat.le_succ r) hpt) hAF_unif hF_cont hF_unif hF_meas
            ∀ ε > 0, ∃ δ > 0, ∀ s₁ ∈ Icc s₀ s_e, ∀ s₂ ∈ Icc s₀ s_e, |s₁ - s₂| < δ →
              HmLeRaw (N : ℝ) S.P.lo S.P.hi r (fun q => f s₁ q - f s₂ q) ε := by
  have hlo := hS.strip.lo_pos
  have hlt := hS.strip.lo_lt_hi
  obtain ⟨P1, C_int, Q1, hQ1_2, hCint_nn, hL2t⟩ := galHighSol_L2time_bound hS (r := r) (by omega) hCLp hCBp
  obtain ⟨P2, C_E1, Q2, hQ2_2, hCE1_nn, hwb1⟩ := galHighSol_weighted_bound hS (r := r + 1) (by omega) hCLp hCBp
  obtain ⟨C_L, hCL_nn, hlip⟩ := galHighSol_lip_lower hS (r := r + 1) (by omega) hCLp hCBp
  obtain ⟨P3, C_c, C_0, Q3, hQ3_2, hCc_nn, hC0_pos, happ⟩ := earlyHighSol_approx_rates ϱ hS hr hCLp hCBp
  obtain ⟨C_p, hCp_pos, hCp⟩ := exists_galProj_norm_bound hlo hlt (r := r) (by omega)
  refine ⟨max (max (max P1 P2) P3) 0, max (max Q1 Q2) Q3,
    hQ1_2.trans ((le_max_left _ _).trans (le_max_left _ _)), ?_⟩
  intro N hN Q P s₀ s_e hQ hP hs hlen lam B wt hlam_anti hB_anti hlam_all hB_all hwt_nn hwt_mono
    csm cr hpt F AF hAF hF_cont hF_hm hF_meas hlam_cont hB_cont hlam_pos hF_unif hAF_unif
  have hQ1 : Q1 ≤ Q := ((le_max_left _ _).trans (le_max_left _ _)).trans hQ
  have hQ2 : Q2 ≤ Q := ((le_max_right _ _).trans (le_max_left _ _)).trans hQ
  have hQ3 : Q3 ≤ Q := (le_max_right _ _).trans hQ
  have hQ2_ge : 2 ≤ Q := hQ1_2.trans hQ1
  have hQpos : 0 < Q := by linarith
  have hP1 : P1 ≤ P := (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hP
  have hP2 : P2 ≤ P := (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hP
  have hP3 : P3 ≤ P := ((le_max_right _ _).trans (le_max_left _ _)).trans hP
  have hP0 : 0 ≤ P := (le_max_right _ _).trans hP
  have hpt_r : RawPertOK S.P.lo S.P.hi N r (Icc s₀ s_e) (Q ^ (-P)) csm cr (fun _ _ _ => 0) :=
    rawPertOK_zero_mono (Nat.le_succ r) hpt
  set f := earlyHighSol ϱ hS hN (by omega) hs hlam_cont hB_cont hlam_pos hpt_r hAF_unif hF_cont hF_unif hF_meas
  set fK : ℕ → ℝ → ℝ × ℝ → ℝ := fun K s q =>
    if h : s ∈ Icc s₀ s_e then
      galSynth N K r (galHighSolOf ϱ hS K hN (by omega) hs hlam_cont hB_cont hlam_pos hpt_r hAF_unif hF_cont hF_unif hF_meas ⟨s, h⟩) q
    else 0
  have hfK_eq_fn : ∀ K s (hs_m : s ∈ Icc s₀ s_e), fK K s =
      galSynth N K r (galHighSolOf ϱ hS K hN (by omega) hs hlam_cont hB_cont hlam_pos hpt_r hAF_unif hF_cont hF_unif hF_meas ⟨s, hs_m⟩) :=
    fun K s hs_m => funext fun p => by dsimp only [fK]; simp only [hs_m, ↓reduceDIte]
  obtain ⟨_, hunif_f, hcp_f, _, _, _, _⟩ :=
    happ hN hQ3 hP3 hs hlen hlam_anti hB_anti hlam_all hB_all hwt_nn hwt_mono hpt_r hAF hF_cont hF_hm hF_meas
      hlam_cont hB_cont hlam_pos hF_unif hAF_unif
  set A₀ : ℝ := AF * wt s_e
  have hA₀ : 0 ≤ A₀ := hAF_unif
  -- Helper: `galNormSq` is continuous on `GalH lo hi N M r`
  have hgn_cont : ∀ M : ℕ, Continuous (fun U : GalH S.P.lo S.P.hi N M r => galNormSq hlo hlt N M r U) := fun M => by
    have hcsum : ∀ {ι : Type} (s : Finset ι) (g : ι → GalH S.P.lo S.P.hi N M r → ℝ),
        (∀ i ∈ s, Continuous (g i)) → Continuous (fun U => ∑ i ∈ s, g i U) := by
      intro ι s g hg
      induction s using Finset.cons_induction with
      | empty => simpa using continuous_const
      | cons a t ha ih =>
        simp_rw [Finset.sum_cons]
        exact (hg a (Finset.mem_cons_self a t)).add (ih fun i hi => hg i (Finset.mem_cons_of_mem hi))
    unfold galNormSq
    refine hcsum (Finset.range (r + 1)) _ fun j _ => ?_
    refine hcsum (Finset.range (r + 1 - j)) _ fun i _ => ?_
    refine continuous_const.mul ?_
    refine hcsum (Finset.univ : Finset {n : ℕ // n ∈ highFinset N M}) _ fun n _ => ?_
    refine continuous_const.mul ?_
    have hc1 : Continuous (fun U : GalH S.P.lo S.P.hi N M r => H1D.derivL2CLM hlo hlt r j (U n).1) :=
      (H1D.derivL2CLM hlo hlt r j).continuous.comp (continuous_fst.comp (continuous_apply n))
    have hc2 : Continuous (fun U : GalH S.P.lo S.P.hi N M r => H1D.derivL2CLM hlo hlt r j (U n).2) :=
      (H1D.derivL2CLM hlo hlt r j).continuous.comp (continuous_snd.comp (continuous_apply n))
    exact (hc1.norm.pow 2).add (hc2.norm.pow 2)
  -- Step 1: Horizontal truncation energy `eM M τ := galNormSq_r (galProj N M r (F τ))`
  let eM : ℕ → ℝ → ℝ := fun M τ => galNormSq hlo hlt N M r (galProj N M r (F τ))
  have heM_nn : ∀ M τ, 0 ≤ eM M τ := fun M τ => galNormSq_nonneg hlo hlt N M r _
  have heM_bd : ∀ M τ, τ ∈ Icc s₀ s_e → eM M τ ≤ ((r + 1 : ℕ) : ℝ) ^ 2 * A₀ ^ 2 := fun M τ hτ =>
    galNormSq_galProj_le hlo hlt hN (by omega) hA₀ (hF_cont τ hτ) (hF_unif τ hτ)
  have heM_mono : ∀ {M₁ M₂ : ℕ}, M₁ ≤ M₂ → ∀ τ ∈ Icc s₀ s_e, eM M₁ τ ≤ eM M₂ τ := by
    intro M₁ M₂ hM τ hτ
    -- Rewrite `eM M₁ τ = galNormSq_r (galPadCLM hM (galProj N M₁ r (F τ)))` and compare termwise!
    rw [show eM M₁ τ = galNormSq hlo hlt N M₂ r (galPadCLM hM (galProj N M₁ r (F τ))) from
      (galNormSq_galPadCLM hlo hlt hM _).symm]
    unfold galNormSq
    refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ => mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity)
    by_cases hn : n.1 ∈ highFinset N M₁
    · have heq : galPadCLM hM (galProj (lo := S.P.lo) (hi := S.P.hi) N M₁ r (F τ)) n =
          galProj (lo := S.P.lo) (hi := S.P.hi) N M₂ r (F τ) n := by
        simp only [galPadCLM_apply, hn, ↓reduceDIte]
        exact Prod.ext
          (H1D.eq_of_derivRep_zero_eq hlo hlt r fun y hy =>
            (galProj_derivRep_zero hlo hlt hN (by omega : 1 ≤ r) hA₀ (hF_cont τ hτ) (hF_unif τ hτ) ⟨n.1, hn⟩ hy).1.trans
              (galProj_derivRep_zero hlo hlt hN (by omega : 1 ≤ r) hA₀ (hF_cont τ hτ) (hF_unif τ hτ) n hy).1.symm)
          (H1D.eq_of_derivRep_zero_eq hlo hlt r fun y hy =>
            (galProj_derivRep_zero hlo hlt hN (by omega : 1 ≤ r) hA₀ (hF_cont τ hτ) (hF_unif τ hτ) ⟨n.1, hn⟩ hy).2.trans
              (galProj_derivRep_zero hlo hlt hN (by omega : 1 ≤ r) hA₀ (hF_cont τ hτ) (hF_unif τ hτ) n hy).2.symm)
      rw [heq]
    · simp only [galPadCLM_apply, hn, ↓reduceDIte, Prod.fst_zero, Prod.snd_zero, map_zero, norm_zero, sq, mul_zero, add_zero]
      positivity
  have heM_meas : ∀ M, AEStronglyMeasurable (eM M) (volume.restrict (Icc s₀ s_e)) := fun M =>
    (hgn_cont M).comp_aestronglyMeasurable
      (aestronglyMeasurable_galProj hlo hlt hN (by omega) measurableSet_Icc
        (fun τ hτ => ⟨A₀, hA₀, hF_cont τ hτ, hF_unif τ hτ⟩) hF_meas)
  let Esup : ℝ → ℝ := fun τ => ⨆ M : ℕ, eM M τ
  have hEsup_ge : ∀ M τ, τ ∈ Icc s₀ s_e → eM M τ ≤ Esup τ := fun M τ hτ =>
    le_ciSup ⟨((r + 1 : ℕ) : ℝ) ^ 2 * A₀ ^ 2, fun x hx => by obtain ⟨M', rfl⟩ := hx; exact heM_bd M' τ hτ⟩ M
  have hEsup_le : ∀ τ ∈ Icc s₀ s_e, Esup τ ≤ ((r + 1 : ℕ) : ℝ) ^ 2 * A₀ ^ 2 := fun τ hτ =>
    ciSup_le fun M => heM_bd M τ hτ
  have hEsup_tendsto : ∀ τ ∈ Icc s₀ s_e, Tendsto (fun M => eM M τ) atTop (𝓝 (Esup τ)) := fun τ hτ =>
    tendsto_atTop_ciSup (fun M₁ M₂ hM => heM_mono hM τ hτ)
      ⟨((r + 1 : ℕ) : ℝ) ^ 2 * A₀ ^ 2, fun x hx => by obtain ⟨M', rfl⟩ := hx; exact heM_bd M' τ hτ⟩
  have hEsup_meas : AEStronglyMeasurable Esup (volume.restrict (Icc s₀ s_e)) :=
    aestronglyMeasurable_of_tendsto_ae atTop heM_meas
      (by filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ; exact hEsup_tendsto τ hτ)
  have hEsup_lim : Tendsto (fun M : ℕ => ∫ τ in s₀..s_e, (Esup τ - eM M τ)) atTop (𝓝 0) := by
    have h0 : (∫ _ in s₀..s_e, (0 : ℝ)) = 0 := by simp
    rw [← h0]
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ => ((r + 1 : ℕ) : ℝ) ^ 2 * A₀ ^ 2 + 1) ?_ ?_ intervalIntegrable_const ?_
    · exact Eventually.of_forall fun M =>
        (hEsup_meas.sub (heM_meas M)).mono_measure (Measure.restrict_mono (by rw [Set.uIoc_of_le hs]; exact Set.Ioc_subset_Icc_self) le_rfl)
    · refine Eventually.of_forall fun M => Eventually.of_forall fun τ hτ => ?_
      have hτ_m : τ ∈ Icc s₀ s_e := by rw [Set.uIoc_of_le hs] at hτ; exact ⟨hτ.1.le, hτ.2⟩
      rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 (hEsup_ge M τ hτ_m))]
      linarith [hEsup_le τ hτ_m, heM_nn M τ]
    · refine Eventually.of_forall fun τ hτ => ?_
      have hτ_m : τ ∈ Icc s₀ s_e := by rw [Set.uIoc_of_le hs] at hτ; exact ⟨hτ.1.le, hτ.2⟩
      have hsub := tendsto_const_nhds (x := Esup τ).sub (hEsup_tendsto τ hτ_m)
      simpa only [sub_self] using hsub
  -- Now prove uniform `HmContOn` for any `ε > 0`!
  dsimp only
  intro ε hε
  have hQint_pos : 0 < Q ^ C_int := Real.rpow_pos_of_pos hQpos C_int
  -- Step 2: Choose horizontal truncation `M`
  obtain ⟨M, hM_int⟩ : ∃ M : ℕ, Q ^ C_int * ∫ τ in s₀..s_e, (Esup τ - eM M τ) < (ε / 6) ^ 2 := by
    have hlim := (hEsup_lim.const_mul (Q ^ C_int))
    rw [mul_zero] at hlim
    obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.1 hlim ((ε / 6) ^ 2) (by positivity))
    refine ⟨M, ?_⟩
    have h1 := hM M le_rfl
    rw [Real.dist_eq, sub_zero] at h1
    exact (le_abs_self _).trans_lt h1
  -- Step 3: For this fixed `M`, Steklov vertical smoothing `F_{M,k}` and choose `k`
  obtain ⟨C_sm, hCsm_nn, hCsm⟩ := galNormSq_galInclCLM_galLiftCLM_sub_le hlo hlt N M r
  let eVert : ℕ → ℝ → ℝ := fun k τ =>
    galNormSq hlo hlt N M r
      (galInclCLM hlo hlt N M (Nat.le_succ r)
        (galLiftCLM hlo hlt N M r ((k + 1 : ℝ)⁻¹) (by positivity) (galProj N M r (F τ))) -
       galProj N M r (F τ))
  have heVert_lim : Tendsto (fun k : ℕ => ∫ τ in s₀..s_e, eVert k τ) atTop (𝓝 0) := by
    have h0 : (∫ _ in s₀..s_e, (0 : ℝ)) = 0 := by simp
    rw [← h0]
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ => C_sm * (C_p * A₀ / √(π * N)) ^ 2 + 1) ?_ ?_ intervalIntegrable_const ?_
    · refine Eventually.of_forall fun k => ?_
      have hmeas_p := aestronglyMeasurable_galProj hlo hlt (K := M) hN (by omega : 1 ≤ r) measurableSet_Icc
        (fun τ hτ => ⟨A₀, hA₀, hF_cont τ hτ, hF_unif τ hτ⟩) hF_meas
      have hT : Continuous (fun U : GalH S.P.lo S.P.hi N M r =>
          galInclCLM hlo hlt N M (Nat.le_succ r) (galLiftCLM hlo hlt N M r ((k + 1 : ℝ)⁻¹) (by positivity) U) - U) :=
        ((galInclCLM hlo hlt N M (Nat.le_succ r)).continuous.comp
          (galLiftCLM hlo hlt N M r ((k + 1 : ℝ)⁻¹) (by positivity)).continuous).sub continuous_id
      exact ((hgn_cont M).comp hT).comp_aestronglyMeasurable hmeas_p |>.mono_measure
        (Measure.restrict_mono (by rw [Set.uIoc_of_le hs]; exact Set.Ioc_subset_Icc_self) le_rfl)
    · refine Eventually.of_forall fun k => Eventually.of_forall fun τ hτ => ?_
      have hτ_m : τ ∈ Icc s₀ s_e := by rw [Set.uIoc_of_le hs] at hτ; exact ⟨hτ.1.le, hτ.2⟩
      rw [Real.norm_eq_abs, abs_of_nonneg (galNormSq_nonneg hlo hlt N M r _)]
      have h1 := hCsm ((k + 1 : ℝ)⁻¹) (by positivity) (galProj N M r (F τ))
      have h2 := hCp (K := M) hN hA₀ (hF_cont τ hτ_m) (hF_unif τ hτ_m)
      have h3 : ‖galProj (lo := S.P.lo) (hi := S.P.hi) N M r (F τ)‖ ^ 2 ≤ (C_p * A₀ / √(π * N)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h2 2
      linarith [mul_le_mul_of_nonneg_left h3 hCsm_nn]
    · refine Eventually.of_forall fun τ _ => ?_
      have hlim_U := tendsto_galInclCLM_galLiftCLM hlo hlt N M r (galProj N M r (F τ))
      have hlim_sub : Tendsto (fun k : ℕ => galInclCLM hlo hlt N M (Nat.le_succ r)
          (galLiftCLM hlo hlt N M r ((k + 1 : ℝ)⁻¹) (by positivity) (galProj N M r (F τ))) - galProj N M r (F τ))
          atTop (𝓝 0) := by
        simpa only [sub_self] using hlim_U.sub_const (galProj N M r (F τ))
      have hgn0 : galNormSq hlo hlt N M r (0 : GalH S.P.lo S.P.hi N M r) = 0 := by
        unfold galNormSq; simp
      have hlim_gn := ((hgn_cont M).tendsto 0).comp hlim_sub
      rw [hgn0] at hlim_gn; exact hlim_gn
  obtain ⟨k, hk_int⟩ : ∃ k : ℕ, Q ^ C_int * ∫ τ in s₀..s_e, eVert k τ < (ε / 6) ^ 2 := by
    have hlim := heVert_lim.const_mul (Q ^ C_int)
    rw [mul_zero] at hlim
    obtain ⟨k, hk⟩ := (Metric.tendsto_atTop.1 hlim ((ε / 6) ^ 2) (by positivity))
    refine ⟨k, ?_⟩
    have h1 := hk k le_rfl
    rw [Real.dist_eq, sub_zero] at h1
    exact (le_abs_self _).trans_lt h1
  -- Step 4: Construct smooth forcing `Fsm τ := galSynth N M (r + 1) (galLiftCLM_{h_k} (galProj N M r (F τ)))`
  let L_sm := galLiftCLM hlo hlt N M r ((k + 1 : ℝ)⁻¹) (by positivity)
  let Fsm : ℝ → ℝ × ℝ → ℝ := fun τ => galSynth N M (r + 1) (L_sm (galProj N M r (F τ)))
  obtain ⟨C_s, hCs_nn, hCs⟩ := exists_galSynth_hmLeRaw_bound hlo hlt (N := N) (K := M) hN (by omega : 1 ≤ r + 1)
  set Asm : ℝ := C_s * (‖L_sm‖ * (C_p * A₀ / √(π * N)))
  have hAsm_nn : 0 ≤ Asm := by dsimp [Asm]; positivity
  have hFsm_cont : ∀ τ ∈ Icc s₀ s_e, ContinuousOn (Fsm τ) (univ ×ˢ S.P.E) := fun τ _ =>
    continuousOn_galSynth hlo hlt N M (by omega) _
  have hFsm_hm1 : ∀ τ ∈ Icc s₀ s_e, HmLeRaw (N : ℝ) S.P.lo S.P.hi (r + 1) (Fsm τ) Asm := fun τ hτ => by
    have h1 := hCs (L_sm (galProj N M r (F τ)))
    have h2 : ‖L_sm (galProj N M r (F τ))‖ ≤ ‖L_sm‖ * (C_p * A₀ / √(π * N)) :=
      (L_sm.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hCp hN hA₀ (hF_cont τ hτ) (hF_unif τ hτ)) (norm_nonneg _))
    exact hmLeRaw_mono_bound (by positivity) (mul_le_mul_of_nonneg_left h2 hCs_nn) h1
  have hFsm_hm : ∀ τ ∈ Icc s₀ s_e, HmLeRaw (N : ℝ) S.P.lo S.P.hi r (Fsm τ) Asm := fun τ hτ =>
    hmLeRaw_mono_order (Nat.le_succ r) (hFsm_hm1 τ hτ)
  have hFsm_meas : ∀ q : ℝ × ℝ, q.2 ∈ S.P.E → AEStronglyMeasurable (fun τ => Fsm τ q) (volume.restrict (Icc s₀ s_e)) :=
    fun q hq => by
      have hmeas_p := aestronglyMeasurable_galProj hlo hlt (K := M) hN (by omega : 1 ≤ r) measurableSet_Icc
        (fun τ hτ => ⟨A₀, hA₀, hF_cont τ hτ, hF_unif τ hτ⟩) hF_meas
      have hclm : Continuous (fun U : GalH S.P.lo S.P.hi N M r =>
          galSynth_evalCLM hlo hlt N M (by omega : 1 ≤ r + 1) q hq (L_sm U)) :=
        (galSynth_evalCLM hlo hlt N M (by omega) q hq).continuous.comp L_sm.continuous
      refine (hclm.comp_aestronglyMeasurable hmeas_p).congr ?_
      exact Eventually.of_forall fun τ => galSynth_evalCLM_apply hlo hlt N M (by omega) q hq (L_sm (galProj N M r (F τ)))
  -- Exact decomposition of `galNormSq_r (galProj N K r (F τ - Fsm τ))` for ALL `K ≥ M`!
  have hproj_diff_bd : ∀ K ≥ M, ∀ τ ∈ Icc s₀ s_e,
      galNormSq hlo hlt N K r (galProj N K r (fun q => F τ q + (-1 : ℝ) * Fsm τ q)) ≤
        eVert k τ + (Esup τ - eM M τ) := by
    intro K hK τ hτ
    -- First identify `galProj N K r (Fsm τ) = galPadCLM hK (galInclCLM (L_sm (galProj N M r (F τ))))`!
    have hFsm_eq : Fsm τ = galSynth N K r (galPadCLM hK (galInclCLM hlo hlt N M (Nat.le_succ r) (L_sm (galProj N M r (F τ))))) := by
      funext p
      rw [galSynth_galPadCLM hlo (by omega) hK, galSynth_inclCLM hlo hlt N M (by omega) (Nat.le_succ r)]
    have hproj_Fsm : galProj (lo := S.P.lo) (hi := S.P.hi) N K r (Fsm τ) =
        galPadCLM hK (galInclCLM hlo hlt N M (Nat.le_succ r) (L_sm (galProj N M r (F τ)))) := by
      rw [hFsm_eq]; exact galProj_galSynth hlo hlt hN (by omega) _
    have hproj_lin : galProj (lo := S.P.lo) (hi := S.P.hi) N K r (fun q => F τ q + (-1 : ℝ) * Fsm τ q) =
        galProj N K r (F τ) - galPadCLM hK (galInclCLM hlo hlt N M (Nat.le_succ r) (L_sm (galProj N M r (F τ)))) := by
      have hsm_neg := hmLeRaw_smul (-1 : ℝ) hAsm_nn (hFsm_hm τ hτ)
      rw [abs_neg, abs_one, one_mul] at hsm_neg
      have hadd := galProj_add hlo hlt (K := K) (g := fun q => (-1 : ℝ) * Fsm τ q)
        hN (by omega : 1 ≤ r) hA₀ hAsm_nn (hF_cont τ hτ) (hF_unif τ hτ)
        (continuousOn_const.mul (hFsm_cont τ hτ)) hsm_neg
      have hsm := galProj_smul hlo hlt (K := K) hN (by omega : 1 ≤ r) (-1 : ℝ) hAsm_nn (hFsm_cont τ hτ) (hFsm_hm τ hτ)
      rw [hadd, hsm, hproj_Fsm]; simp [sub_eq_add_neg]
    rw [hproj_lin]
    -- Split each `n ∈ highFinset N K` into `n ∈ highFinset N M` (giving `eVert k τ`) and `n ∉ highFinset N M` (giving `eM K τ - eM M τ`)!
    have hsplit : galNormSq hlo hlt N K r
        (galProj N K r (F τ) - galPadCLM hK (galInclCLM hlo hlt N M (Nat.le_succ r) (L_sm (galProj N M r (F τ))))) =
        eVert k τ + (eM K τ - eM M τ) := by
      have hM_pad : eM M τ = galNormSq hlo hlt N K r (galPadCLM hK (galProj N M r (F τ))) :=
        (galNormSq_galPadCLM hlo hlt hK _).symm
      have hV_pad : eVert k τ = galNormSq hlo hlt N K r
          (galPadCLM hK (galInclCLM hlo hlt N M (Nat.le_succ r) (L_sm (galProj N M r (F τ))) - galProj N M r (F τ))) :=
        (galNormSq_galPadCLM hlo hlt hK _).symm
      rw [hM_pad, hV_pad]
      dsimp only [eM]; unfold galNormSq
      have hsub_sum : ∀ {ι : Type} (s : Finset ι) (a b c : ι → ℝ),
          (∑ x ∈ s, a x) + ((∑ x ∈ s, b x) - (∑ x ∈ s, c x)) = ∑ x ∈ s, (a x + (b x - c x)) := fun s a b c => by
        rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      rw [hsub_sum (Finset.range (r + 1))]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hsub_sum (Finset.range (r + 1 - j))]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← mul_sub, ← mul_add, hsub_sum Finset.univ]
      refine congrArg _ (Finset.sum_congr rfl fun n _ => ?_)
      rw [← mul_sub, ← mul_add]
      refine congrArg _ ?_
      by_cases hn : n.1 ∈ highFinset N M
      · have hproj_eq : galProj (lo := S.P.lo) (hi := S.P.hi) N K r (F τ) n =
            galProj (lo := S.P.lo) (hi := S.P.hi) N M r (F τ) ⟨n.1, hn⟩ :=
          Prod.ext
            (H1D.eq_of_derivRep_zero_eq hlo hlt r fun y hy =>
              (galProj_derivRep_zero hlo hlt hN (by omega : 1 ≤ r) hA₀ (hF_cont τ hτ) (hF_unif τ hτ) n hy).1.trans
                (galProj_derivRep_zero hlo hlt hN (by omega : 1 ≤ r) hA₀ (hF_cont τ hτ) (hF_unif τ hτ) ⟨n.1, hn⟩ hy).1.symm)
            (H1D.eq_of_derivRep_zero_eq hlo hlt r fun y hy =>
              (galProj_derivRep_zero hlo hlt hN (by omega : 1 ≤ r) hA₀ (hF_cont τ hτ) (hF_unif τ hτ) n hy).2.trans
                (galProj_derivRep_zero hlo hlt hN (by omega : 1 ≤ r) hA₀ (hF_cont τ hτ) (hF_unif τ hτ) ⟨n.1, hn⟩ hy).2.symm)
        simp only [Pi.sub_apply, galPadCLM_apply, hn, ↓reduceDIte, hproj_eq, sub_self, add_zero]
        have h1 : ‖H1D.derivL2CLM hlo hlt r j
            ((galProj (lo := S.P.lo) (hi := S.P.hi) N M r (F τ) ⟨n.1, hn⟩ -
              galInclCLM hlo hlt N M (Nat.le_succ r) (L_sm (galProj N M r (F τ))) ⟨n.1, hn⟩).1)‖ =
            ‖H1D.derivL2CLM hlo hlt r j
              ((galInclCLM hlo hlt N M (Nat.le_succ r) (L_sm (galProj N M r (F τ))) ⟨n.1, hn⟩ -
                galProj (lo := S.P.lo) (hi := S.P.hi) N M r (F τ) ⟨n.1, hn⟩).1)‖ := by
          rw [Prod.fst_sub, Prod.fst_sub, map_sub, map_sub, norm_sub_rev]
        have h2 : ‖H1D.derivL2CLM hlo hlt r j
            ((galProj (lo := S.P.lo) (hi := S.P.hi) N M r (F τ) ⟨n.1, hn⟩ -
              galInclCLM hlo hlt N M (Nat.le_succ r) (L_sm (galProj N M r (F τ))) ⟨n.1, hn⟩).2)‖ =
            ‖H1D.derivL2CLM hlo hlt r j
              ((galInclCLM hlo hlt N M (Nat.le_succ r) (L_sm (galProj N M r (F τ))) ⟨n.1, hn⟩ -
                galProj (lo := S.P.lo) (hi := S.P.hi) N M r (F τ) ⟨n.1, hn⟩).2)‖ := by
          rw [Prod.snd_sub, Prod.snd_sub, map_sub, map_sub, norm_sub_rev]
        rw [h1, h2]
      · simp only [Pi.sub_apply, galPadCLM_apply, hn, ↓reduceDIte, sub_zero, Prod.fst_zero, Prod.snd_zero,
          map_zero, norm_zero, sq, mul_zero, add_zero, zero_add]
    rw [hsplit]
    linarith [hEsup_ge K τ hτ]
  -- Step 5: Uniform `H^r` approximation error `≤ ε / 3` and uniform time-Lipschitz for `Usm_K`!
  set M_U : ℝ := Q ^ C_E1 * Asm
  have hMU_nn : 0 ≤ M_U := by dsimp [M_U]; positivity
  set L_lip : ℝ := Q ^ C_L * (M_U + Asm) + 1
  have hLlip_pos : 0 < L_lip := by dsimp [L_lip]; positivity
  refine ⟨ε / (3 * L_lip), by positivity, fun s₁ hs₁ s₂ hs₂ hdist => ?_⟩
  -- For every `K ≥ M`, `√(galNormSq_r (U_K s₁ - U_K s₂)) ≤ ε`!
  have hK_hm : ∀ K ≥ M, HmLeRaw (N : ℝ) S.P.lo S.P.hi r (fun q => fK K s₁ q - fK K s₂ q) ε := by
    intro K hK
    set U_K := galHighSolOf ϱ hS K hN (by omega : 3 ≤ r) hs hlam_cont hB_cont hlam_pos hpt_r hA₀ hF_cont hF_unif hF_meas
    set Usm1 := galHighSolOf ϱ hS K hN (by omega : 3 ≤ r + 1) hs hlam_cont hB_cont hlam_pos hpt hAsm_nn hFsm_cont hFsm_hm1 hFsm_meas
    set Usm := galHighSolOf ϱ hS K hN (by omega : 3 ≤ r) hs hlam_cont hB_cont hlam_pos hpt_r hAsm_nn hFsm_cont hFsm_hm hFsm_meas
    have hUsm_incl : ∀ t : Icc s₀ s_e, Usm t = galInclCLM hlo hlt N K (Nat.le_succ r) (Usm1 t) := fun t =>
      (galHighSolOf_inclCLM ϱ hS K hN (by omega) (Nat.le_succ r) hs hlam_cont hB_cont hlam_pos hpt
        hAsm_nn hFsm_cont hFsm_hm1 hFsm_meas t).symm
    -- Bound `galNormSq_r (U_K s - Usm s) < (ε / 3)^2` for all `s ∈ Icc s₀ s_e`!
    have hdiff_s : ∀ s (hs_m : s ∈ Icc s₀ s_e), galNormSq hlo hlt N K r (U_K ⟨s, hs_m⟩ - Usm ⟨s, hs_m⟩) ≤ (ε / 3) ^ 2 := by
      intro s hs_m
      have hmeas_eq : cylMeas (N : ℝ) S.P.lo S.P.hi =
          volume.restrict (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE S.P.lo S.P.hi) := by
        rw [cylMeas, Measure.prod_restrict, Measure.volume_eq_prod]
      have hFdiff_hm : ∀ τ ∈ Icc s₀ s_e, HmLeRaw (N : ℝ) S.P.lo S.P.hi r
          (fun p => F τ p + (-1 : ℝ) * Fsm τ p) (((r + 1 : ℕ) : ℝ) * (A₀ + Asm)) := fun τ hτ => by
        have hneg := hmLeRaw_smul (-1 : ℝ) hAsm_nn (hFsm_hm τ hτ)
        rw [abs_neg, abs_one, one_mul] at hneg
        exact hmLeRaw_add hlo hA₀ hAsm_nn
          (by show Integrable _ (volume.restrict _); rw [← hmeas_eq]; exact (hF_unif τ hτ).1)
          (by show Integrable _ (volume.restrict _); rw [← hmeas_eq]; exact hneg.1) (hF_unif τ hτ) hneg
      have hFdiff_c : ∀ τ ∈ Icc s₀ s_e, ContinuousOn (fun p => F τ p + (-1 : ℝ) * Fsm τ p) (univ ×ˢ S.P.E) := fun τ hτ =>
        (hF_cont τ hτ).add (continuousOn_const.mul (hFsm_cont τ hτ))
      have hFdiff_m : ∀ p : ℝ × ℝ, p.2 ∈ S.P.E →
          AEStronglyMeasurable (fun τ => F τ p + (-1 : ℝ) * Fsm τ p) (volume.restrict (Icc s₀ s_e)) := fun p hp =>
        (hF_meas p hp).add ((hFsm_meas p hp).const_mul (-1))
      set Udiff := galHighSolOf ϱ hS K hN (by omega : 3 ≤ r) hs hlam_cont hB_cont hlam_pos hpt_r
        (by positivity : 0 ≤ ((r + 1 : ℕ) : ℝ) * (A₀ + Asm)) hFdiff_c hFdiff_hm hFdiff_m
      have hUdiff_eq : Udiff ⟨s, hs_m⟩ = U_K ⟨s, hs_m⟩ - Usm ⟨s, hs_m⟩ := by
        have hlin := galHighSolOf_linear ϱ hS K hN (by omega : 3 ≤ r) hs hlam_cont hB_cont hlam_pos hpt_r
          hA₀ hAsm_nn (by positivity : 0 ≤ ((r + 1 : ℕ) : ℝ) * (A₀ + Asm))
          hF_cont hF_unif hF_meas hFsm_cont hFsm_hm hFsm_meas hFdiff_c hFdiff_hm hFdiff_m
          (-1 : ℝ) (fun _ _ _ _ => rfl) ⟨s, hs_m⟩
        rw [hlin, neg_one_smul, sub_eq_add_neg]
      rw [← hUdiff_eq]
      have hL2_bd := hL2t hN hQ1 hP1 hs hlen hlam_cont hB_cont hlam_anti hB_anti hlam_all hB_all hpt_r
        (by positivity : 0 ≤ ((r + 1 : ℕ) : ℝ) * (A₀ + Asm)) hFdiff_c hFdiff_hm hFdiff_m Udiff
        (galHighSolOf_zero _ _ _ _ _ _ _ _ _ _ _ _ _ _) (galHighSolOf_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _) s hs_m
      have hint_eVert : IntervalIntegrable (eVert k) volume s₀ s_e := by
        have hmeas_p := aestronglyMeasurable_galProj hlo hlt (K := M) hN (by omega : 1 ≤ r) measurableSet_Icc
          (fun τ hτ => ⟨A₀, hA₀, hF_cont τ hτ, hF_unif τ hτ⟩) hF_meas
        have hT : Continuous (fun U : GalH S.P.lo S.P.hi N M r =>
            galInclCLM hlo hlt N M (Nat.le_succ r) (galLiftCLM hlo hlt N M r ((k + 1 : ℝ)⁻¹) (by positivity) U) - U) :=
          ((galInclCLM hlo hlt N M (Nat.le_succ r)).continuous.comp
            (galLiftCLM hlo hlt N M r ((k + 1 : ℝ)⁻¹) (by positivity)).continuous).sub continuous_id
        have hm : AEStronglyMeasurable (eVert k) (volume.restrict (uIoc s₀ s_e)) :=
          ((hgn_cont M).comp hT).comp_aestronglyMeasurable hmeas_p |>.mono_measure
            (Measure.restrict_mono (by rw [Set.uIoc_of_le hs]; exact Set.Ioc_subset_Icc_self) le_rfl)
        refine (intervalIntegrable_const (c := C_sm * (C_p * A₀ / √(π * N)) ^ 2 + 1)).mono_fun' hm ?_
        filter_upwards [ae_restrict_mem measurableSet_uIoc] with τ hτ
        have hτ_m : τ ∈ Icc s₀ s_e := by rw [Set.uIoc_of_le hs] at hτ; exact ⟨hτ.1.le, hτ.2⟩
        rw [Real.norm_eq_abs, abs_of_nonneg (galNormSq_nonneg hlo hlt N M r _)]
        have h1 := hCsm ((k + 1 : ℝ)⁻¹) (by positivity) (galProj N M r (F τ))
        have h2 := hCp (K := M) hN hA₀ (hF_cont τ hτ_m) (hF_unif τ hτ_m)
        have h3 : ‖galProj (lo := S.P.lo) (hi := S.P.hi) N M r (F τ)‖ ^ 2 ≤ (C_p * A₀ / √(π * N)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h2 2
        linarith [mul_le_mul_of_nonneg_left h3 hCsm_nn]
      have hint_tail : IntervalIntegrable (fun τ => Esup τ - eM M τ) volume s₀ s_e := by
        have hm : AEStronglyMeasurable (fun τ => Esup τ - eM M τ) (volume.restrict (uIoc s₀ s_e)) :=
          (hEsup_meas.sub (heM_meas M)).mono_measure
            (Measure.restrict_mono (by rw [Set.uIoc_of_le hs]; exact Set.Ioc_subset_Icc_self) le_rfl)
        refine (intervalIntegrable_const (c := ((r + 1 : ℕ) : ℝ) ^ 2 * A₀ ^ 2 + 1)).mono_fun' hm ?_
        filter_upwards [ae_restrict_mem measurableSet_uIoc] with τ hτ
        have hτ_m : τ ∈ Icc s₀ s_e := by rw [Set.uIoc_of_le hs] at hτ; exact ⟨hτ.1.le, hτ.2⟩
        rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 (hEsup_ge M τ hτ_m))]
        linarith [hEsup_le τ hτ_m, heM_nn M τ]
      have hint_lhs : IntervalIntegrable (fun τ => galNormSq hlo hlt N K r (galProj N K r (fun p => F τ p + (-1 : ℝ) * Fsm τ p))) volume s₀ s_e := by
        have hmeas_p := aestronglyMeasurable_galProj hlo hlt (K := K) hN (by omega : 1 ≤ r) measurableSet_Icc
          (fun τ hτ => ⟨((r + 1 : ℕ) : ℝ) * (A₀ + Asm), by positivity, hFdiff_c τ hτ, hFdiff_hm τ hτ⟩) hFdiff_m
        have hm : AEStronglyMeasurable (fun τ => galNormSq hlo hlt N K r (galProj N K r (fun p => F τ p + (-1 : ℝ) * Fsm τ p)))
            (volume.restrict (uIoc s₀ s_e)) :=
          ((hgn_cont K).comp_aestronglyMeasurable hmeas_p).mono_measure
            (Measure.restrict_mono (by rw [Set.uIoc_of_le hs]; exact Set.Ioc_subset_Icc_self) le_rfl)
        refine (intervalIntegrable_const (c := ((r + 1 : ℕ) : ℝ) ^ 2 * (((r + 1 : ℕ) : ℝ) * (A₀ + Asm)) ^ 2 + 1)).mono_fun' hm ?_
        filter_upwards [ae_restrict_mem measurableSet_uIoc] with τ hτ
        have hτ_m : τ ∈ Icc s₀ s_e := by rw [Set.uIoc_of_le hs] at hτ; exact ⟨hτ.1.le, hτ.2⟩
        rw [Real.norm_eq_abs, abs_of_nonneg (galNormSq_nonneg hlo hlt N K r _)]
        linarith [galNormSq_galProj_le hlo hlt (K := K) hN (by omega : 1 ≤ r)
          (by positivity : 0 ≤ ((r + 1 : ℕ) : ℝ) * (A₀ + Asm)) (hFdiff_c τ hτ_m) (hFdiff_hm τ hτ_m)]
      have hint_le : (∫ τ in s₀..s_e, galNormSq hlo hlt N K r (galProj N K r (fun p => F τ p + (-1 : ℝ) * Fsm τ p))) ≤
          (∫ τ in s₀..s_e, eVert k τ) + ∫ τ in s₀..s_e, (Esup τ - eM M τ) := by
        rw [← intervalIntegral.integral_add hint_eVert hint_tail]
        exact intervalIntegral.integral_mono_on hs hint_lhs (hint_eVert.add hint_tail) fun τ hτ => hproj_diff_bd K hK τ hτ
      calc galNormSq hlo hlt N K r (Udiff ⟨s, hs_m⟩)
          ≤ Q ^ C_int * ∫ τ in s₀..s_e, galNormSq hlo hlt N K r (galProj N K r (fun p => F τ p + (-1 : ℝ) * Fsm τ p)) := hL2_bd
        _ ≤ Q ^ C_int * ((∫ τ in s₀..s_e, eVert k τ) + ∫ τ in s₀..s_e, (Esup τ - eM M τ)) :=
            mul_le_mul_of_nonneg_left hint_le hQint_pos.le
        _ = Q ^ C_int * (∫ τ in s₀..s_e, eVert k τ) + Q ^ C_int * (∫ τ in s₀..s_e, (Esup τ - eM M τ)) := by ring
        _ ≤ (ε / 6) ^ 2 + (ε / 6) ^ 2 := by linarith
        _ ≤ (ε / 3) ^ 2 := by nlinarith
    -- Time-Lipschitz bound on `Usm ⟨s₁, hs₁⟩ - Usm ⟨s₂, hs₂⟩` via `galHighSol_lip_lower` at order `r + 1`!
    have hUsm1_bd : ∀ s (hs_m : s ∈ Icc s₀ s_e), galNormSq hlo hlt N K (r + 1) (Usm1 ⟨s, hs_m⟩) ≤ M_U ^ 2 := fun s hs_m => by
      have h1 := hwb1 hN hQ2 hP2 hs hlen hlam_cont hB_cont hlam_anti hB_anti hlam_all hB_all
        (fun _ _ => zero_le_one) (fun _ _ _ _ _ => le_rfl) hpt hAsm_nn hFsm_cont
        (fun τ hτ => by simpa only [mul_one] using hFsm_hm1 τ hτ) hFsm_meas Usm1
        (galHighSolOf_zero _ _ _ _ _ _ _ _ _ _ _ _ _ _) (galHighSolOf_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _) s hs_m
      simp only [mul_one] at h1
      have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
      rwa [Real.sq_sqrt (galNormSq_nonneg hlo hlt N K (r + 1) _)] at hsq
    have hlip_bd := hlip hN hQ2_ge hP0 hs hlam_cont hB_cont
      (fun τ hτ => ⟨(hlam_all τ hτ).1, (hlam_all τ hτ).2.2⟩) hB_all hpt hAsm_nn hMU_nn hFsm_cont hFsm_hm1 hFsm_meas
      Usm1 hUsm1_bd (galHighSolOf_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _) s₂ hs₂ s₁ hs₁
    have hlip_eq : galInclCLM hlo hlt N K (Nat.sub_le (r + 1) 1) (Usm1 ⟨s₁, hs₁⟩ - Usm1 ⟨s₂, hs₂⟩) =
        Usm ⟨s₁, hs₁⟩ - Usm ⟨s₂, hs₂⟩ := by
      rw [ContinuousLinearMap.map_sub, hUsm_incl ⟨s₁, hs₁⟩, hUsm_incl ⟨s₂, hs₂⟩]
    have hUsm_diff_sq : galNormSq hlo hlt N K r (Usm ⟨s₁, hs₁⟩ - Usm ⟨s₂, hs₂⟩) ≤ (ε / 3) ^ 2 := by
      rw [← hlip_eq]
      have h1 : √(galNormSq hlo hlt N K r (galInclCLM hlo hlt N K (Nat.sub_le (r + 1) 1) (Usm1 ⟨s₁, hs₁⟩ - Usm1 ⟨s₂, hs₂⟩))) ≤
          ε / 3 := by
        have hlt1 : Q ^ C_L * (M_U + Asm) * |s₁ - s₂| ≤ L_lip * (ε / (3 * L_lip)) := by
          have hle1 : Q ^ C_L * (M_U + Asm) ≤ L_lip := by dsimp [L_lip]; linarith
          exact mul_le_mul hle1 hdist.le (abs_nonneg _) hLlip_pos.le
        have hrew : L_lip * (ε / (3 * L_lip)) = ε / 3 := by field_simp [hLlip_pos.ne']
        exact hlip_bd.trans (hlt1.trans_eq hrew)
      have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
      rwa [Real.sq_sqrt (galNormSq_nonneg hlo hlt N K r _)] at hsq
    -- Combine via `galNormSq_add3_le`!
    have hdecomp : U_K ⟨s₁, hs₁⟩ - U_K ⟨s₂, hs₂⟩ =
        (U_K ⟨s₁, hs₁⟩ - Usm ⟨s₁, hs₁⟩) + (Usm ⟨s₁, hs₁⟩ - Usm ⟨s₂, hs₂⟩) + (-(U_K ⟨s₂, hs₂⟩ - Usm ⟨s₂, hs₂⟩)) := by
      abel
    have hgn_le : galNormSq hlo hlt N K r (U_K ⟨s₁, hs₁⟩ - U_K ⟨s₂, hs₂⟩) ≤ ε ^ 2 := by
      rw [hdecomp]
      have h3 := galNormSq_add3_le hlo hlt (U_K ⟨s₁, hs₁⟩ - Usm ⟨s₁, hs₁⟩)
        (Usm ⟨s₁, hs₁⟩ - Usm ⟨s₂, hs₂⟩) (-(U_K ⟨s₂, hs₂⟩ - Usm ⟨s₂, hs₂⟩))
      rw [galNormSq_neg hlo hlt] at h3
      have ha := hdiff_s s₁ hs₁
      have hb := hUsm_diff_sq
      have hc := hdiff_s s₂ hs₂
      nlinarith
    have hsqrt_le : √(galNormSq hlo hlt N K r (U_K ⟨s₁, hs₁⟩ - U_K ⟨s₂, hs₂⟩)) ≤ ε := by
      have h1 := Real.sqrt_le_sqrt hgn_le
      rwa [Real.sqrt_sq hε.le] at h1
    have hsyn_eq : (fun q => fK K s₁ q - fK K s₂ q) = galSynth N K r (U_K ⟨s₁, hs₁⟩ - U_K ⟨s₂, hs₂⟩) := by
      funext q
      rw [hfK_eq_fn K s₁ hs₁, hfK_eq_fn K s₂ hs₂, galSynth_sub hlo hlt N K (by omega)]
    rw [hsyn_eq]
    exact hmLeRaw_mono_bound (Real.sqrt_nonneg _) hsqrt_le (hmLeRaw_galSynth_galNormSq hlo hlt hN (by omega) _)
  -- Step 6: Pass `K → ∞` via `hmLeRaw_of_tendsto_uniform`!
  refine hmLeRaw_of_tendsto_uniform (Nat.cast_pos.2 (by omega)) hlo hlt hε.le
    (Cn := fun _ => ε) tendsto_const_nhds ((hcp_f s₁ hs₁).1.sub (hcp_f s₂ hs₂).1)
    (fn := fun j q => fK (max M (2 * N) + j) s₁ q - fK (max M (2 * N) + j) s₂ q)
    (fun j => hK_hm (max M (2 * N) + j) ((le_max_left _ _).trans (Nat.le_add_right _ _)))
    (fun δ' hδ' => by
      have hwt_s1 := hwt_nn s₁ hs₁
      have hwt_s2 := hwt_nn s₂ hs₂
      set M_u : ℝ := C_0 * Q ^ C_c * (N : ℝ) * AF * (wt s₁ + wt s₂)
      obtain ⟨j₀, hj₀⟩ := exists_nat_gt (M_u / δ')
      refine ⟨j₀, fun j hj q hq => ?_⟩
      set K := max M (2 * N) + j
      have hK2N : 2 * N ≤ K := (le_max_right _ _).trans (Nat.le_add_right _ _)
      have hKpos : (0 : ℝ) < (K : ℕ) := Nat.cast_pos.2 (by omega)
      have h1 := hunif_f K hK2N s₁ hs₁ q hq
      have h2 := hunif_f K hK2N s₂ hs₂ q hq
      have htri : |(fK K s₁ q - fK K s₂ q) - (f s₁ q - f s₂ q)| ≤ |fK K s₁ q - f s₁ q| + |fK K s₂ q - f s₂ q| := by
        calc |(fK K s₁ q - fK K s₂ q) - (f s₁ q - f s₂ q)|
            = |(fK K s₁ q - f s₁ q) + -(fK K s₂ q - f s₂ q)| := by ring_nf
          _ ≤ |fK K s₁ q - f s₁ q| + |-(fK K s₂ q - f s₂ q)| := abs_add_le _ _
          _ = _ := by rw [abs_neg]
      have hsum_le : |fK K s₁ q - f s₁ q| + |fK K s₂ q - f s₂ q| ≤ M_u / (K : ℕ) := by
        have hrew : C_0 * Q ^ C_c * ((N : ℝ) / K) * AF * wt s₁ + C_0 * Q ^ C_c * ((N : ℝ) / K) * AF * wt s₂ =
            M_u / (K : ℕ) := by dsimp [M_u]; ring
        linarith
      refine (htri.trans hsum_le).trans ?_
      rw [div_le_iff₀ hKpos]
      have hlt' : M_u / δ' < (K : ℕ) := lt_of_lt_of_le hj₀ (by exact_mod_cast (hj.trans (Nat.le_add_left j (max M (2 * N)))))
      have h3 := (div_lt_iff₀ hδ').1 hlt'; linarith)

end SQG.Cyl
