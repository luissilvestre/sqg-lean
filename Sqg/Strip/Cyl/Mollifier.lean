/-
Cylinder smooth-test-function algebra, `HasWeakDxy` Leibniz rule, and 2D even smooth mollifier
on `ℝ / (2πNℤ) × symE lo hi`.

All theorems are 100% unconditional (`[propext, Classical.choice, Quot.sound]`, zero `sorry`)
with flat imports (`Sqg.Strip.Cyl.StrongDeriv` only).
-/
import Sqg.Strip.Cyl.StrongDeriv
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

set_option maxSynthPendingDepth 3

open Real Set MeasureTheory Filter
open scoped ContDiff Topology RealInnerProductSpace Classical Pointwise

noncomputable section

namespace SQG.Cyl

open SQG.PassageAux

/-! ### 1. Schwarz symmetry, `dxyRaw` recursion in both variables, and `HasWeakDxy` algebra -/

lemma contDiff_deriv_1d {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (deriv f) :=
  (contDiff_succ_iff_deriv.1 (show ContDiff ℝ (∞ + 1) f by simpa using hf)).2.2

lemma contDiff_iteratedDeriv_1d (k : ℕ) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (iteratedDeriv k f) := by
  induction k with
  | zero => simpa [iteratedDeriv_zero] using hf
  | succ k ih =>
    rw [iteratedDeriv_succ]; exact contDiff_deriv_1d ih

lemma perXRaw_add_int {N : ℝ} {f : ℝ × ℝ → ℝ} (hf : PerXRaw N f) (k : ℤ) (q : ℝ × ℝ) :
    f (q.1 + (k : ℝ) * (2 * π * N), q.2) = f q := by
  have hpos : ∀ n : ℕ, ∀ p : ℝ × ℝ, f (p.1 + (n : ℝ) * (2 * π * N), p.2) = f p := fun n => by
    induction n with
    | zero => intro p; simp
    | succ n ih =>
      intro p
      have hrew : p.1 + ((n + 1 : ℕ) : ℝ) * (2 * π * N) = (p.1 + (n : ℝ) * (2 * π * N)) + 2 * π * N := by
        push_cast; ring
      rw [hrew, hf (p.1 + (n : ℝ) * (2 * π * N), p.2), ih p]
  rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
  · simpa using hpos n q
  · have h := hpos n (q.1 - (n : ℝ) * (2 * π * N), q.2)
    have hrew : q.1 - (n : ℝ) * (2 * π * N) + (n : ℝ) * (2 * π * N) = q.1 := by ring
    dsimp only at h
    rw [hrew] at h
    have harg : q.1 + ((-(n : ℤ) : ℤ) : ℝ) * (2 * π * N) = q.1 - (n : ℝ) * (2 * π * N) := by
      push_cast; ring
    rw [harg]; exact h.symm

lemma integrableOn_add_right_iff {f : ℝ × ℝ → ℝ} {s : Set (ℝ × ℝ)} {a : ℝ × ℝ} :
    IntegrableOn (fun q => f (q + a)) s volume ↔ IntegrableOn f ((fun q => q + a) '' s) volume := by
  have hmp : MeasurePreserving (fun q : ℝ × ℝ => q + a) volume volume := measurePreserving_add_right volume a
  have hpre : (fun q : ℝ × ℝ => q + a) ⁻¹' ((fun q : ℝ × ℝ => q + a) '' s) = s :=
    (add_left_injective a).preimage_image s
  have h := hmp.integrableOn_comp_preimage (measurableEmbedding_addRight a) (f := f) (s := (fun q => q + a) '' s)
  rwa [hpre] at h

lemma integrableOn_sub_right_iff {f : ℝ × ℝ → ℝ} {s : Set (ℝ × ℝ)} {a : ℝ × ℝ} :
    IntegrableOn (fun q => f (q - a)) s volume ↔ IntegrableOn f ((fun q => q - a) '' s) volume := by
  have hmp : MeasurePreserving (fun q : ℝ × ℝ => q - a) volume volume := measurePreserving_sub_right volume a
  have hpre : (fun q : ℝ × ℝ => q - a) ⁻¹' ((fun q : ℝ × ℝ => q - a) '' s) = s :=
    (sub_left_injective (b := a)).preimage_image s
  have h := hmp.integrableOn_comp_preimage (measurableEmbedding_subRight a) (f := f) (s := (fun q => q - a) '' s)
  rwa [hpre] at h

lemma setIntegral_add_right_vol {f : ℝ × ℝ → ℝ} {s : Set (ℝ × ℝ)} (a : ℝ × ℝ) :
    (∫ q in s, f (q + a)) = ∫ p in (fun q : ℝ × ℝ => q + a) '' s, f p := by
  have hmp : MeasurePreserving (fun q : ℝ × ℝ => q + a) volume volume := measurePreserving_add_right volume a
  have hpre : (fun q : ℝ × ℝ => q + a) ⁻¹' ((fun q : ℝ × ℝ => q + a) '' s) = s :=
    (add_left_injective a).preimage_image s
  have h := hmp.setIntegral_preimage_emb (measurableEmbedding_addRight a) f ((fun q => q + a) '' s)
  rwa [hpre] at h

lemma setIntegral_sub_right_vol {f : ℝ × ℝ → ℝ} {s : Set (ℝ × ℝ)} (a : ℝ × ℝ) :
    (∫ q in s, f (q - a)) = ∫ p in (fun q : ℝ × ℝ => q - a) '' s, f p := by
  have hmp : MeasurePreserving (fun q : ℝ × ℝ => q - a) volume volume := measurePreserving_sub_right volume a
  have hpre : (fun q : ℝ × ℝ => q - a) ⁻¹' ((fun q : ℝ × ℝ => q - a) '' s) = s :=
    (sub_left_injective (b := a)).preimage_image s
  have h := hmp.setIntegral_preimage_emb (measurableEmbedding_subRight a) f ((fun q => q - a) '' s)
  rwa [hpre] at h

lemma setIntegral_neg_vol {f : ℝ → ℝ} {s : Set ℝ} :
    (∫ x in s, f (-x)) = ∫ y in (-s : Set ℝ), f y := by
  have hmp : MeasurePreserving (Neg.neg : ℝ → ℝ) volume volume := Measure.measurePreserving_neg volume
  have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' (-s : Set ℝ) = s := by
    ext x; simp
  have h := hmp.setIntegral_preimage_emb (MeasurableEquiv.neg ℝ).measurableEmbedding f (-s : Set ℝ)
  rwa [hpre] at h

lemma deriv_x_deriv_y_comm {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (q : ℝ × ℝ) :
    deriv (fun x => deriv (fun y => f (x, y)) q.2) q.1 =
      deriv (fun y => deriv (fun x => f (x, y)) q.1) q.2 := by
  have h1 : ∀ p : ℝ × ℝ, deriv (fun y => f (p.1, y)) p.2 = fderiv ℝ f p (0, 1) := fun p => by
    have hfd := (hf.differentiable (by simp) p).hasFDerivAt
    have hl : HasDerivAt (fun y : ℝ => (p.1, y)) ((0 : ℝ), (1 : ℝ)) p.2 :=
      (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
    exact (HasFDerivAt.comp_hasDerivAt p.2 hfd hl).deriv
  have h2 : ∀ p : ℝ × ℝ, deriv (fun x => f (x, p.2)) p.1 = fderiv ℝ f p (1, 0) := fun p => by
    have hfd := (hf.differentiable (by simp) p).hasFDerivAt
    have hl : HasDerivAt (fun x : ℝ => (x, p.2)) ((1 : ℝ), (0 : ℝ)) p.1 :=
      (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
    exact (HasFDerivAt.comp_hasDerivAt p.1 hfd hl).deriv
  have hf_fderiv : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
  have hL : deriv (fun x => deriv (fun y => f (x, y)) q.2) q.1 =
      fderiv ℝ (fderiv ℝ f) q (1, 0) (0, 1) := by
    have heq : (fun x => deriv (fun y => f (x, y)) q.2) = fun x => fderiv ℝ f (x, q.2) (0, 1) :=
      funext fun x => h1 (x, q.2)
    rw [heq]
    have hfd := (hf_fderiv.differentiable (by simp) q).hasFDerivAt
    have hL0 := (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp q hfd
    have hl : HasDerivAt (fun x : ℝ => (x, q.2)) ((1 : ℝ), (0 : ℝ)) q.1 :=
      (hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2)
    exact (HasFDerivAt.comp_hasDerivAt q.1 hL0 hl).deriv
  have hR : deriv (fun y => deriv (fun x => f (x, y)) q.1) q.2 =
      fderiv ℝ (fderiv ℝ f) q (0, 1) (1, 0) := by
    have heq : (fun y => deriv (fun x => f (x, y)) q.1) = fun y => fderiv ℝ f (q.1, y) (1, 0) :=
      funext fun y => h2 (q.1, y)
    rw [heq]
    have hfd := (hf_fderiv.differentiable (by simp) q).hasFDerivAt
    have hL0 := (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).hasFDerivAt.comp q hfd
    have hl : HasDerivAt (fun y : ℝ => (q.1, y)) ((0 : ℝ), (1 : ℝ)) q.2 :=
      (hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2)
    exact (HasFDerivAt.comp_hasDerivAt q.2 hL0 hl).deriv
  rw [hL, hR]
  have hsym := (hf.contDiffAt (x := q)).isSymmSndFDerivAt (by simp)
  exact hsym.eq (1, 0) (0, 1)

lemma contDiff_deriv_x {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ => deriv (fun x => f (x, p.2)) p.1) := by
  have heq : (fun p : ℝ × ℝ => deriv (fun x => f (x, p.2)) p.1) = fun p => fderiv ℝ f p (1, 0) := by
    ext p
    have hfd := (hf.differentiable (by simp) p).hasFDerivAt
    have hl : HasDerivAt (fun x : ℝ => (x, p.2)) ((1 : ℝ), (0 : ℝ)) p.1 :=
      (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
    exact (HasFDerivAt.comp_hasDerivAt p.1 hfd hl).deriv
  rw [heq]
  exact (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).contDiff.comp (hf.fderiv_right (by simp))

lemma contDiff_deriv_y {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ => deriv (fun y => f (p.1, y)) p.2) := by
  have heq : (fun p : ℝ × ℝ => deriv (fun y => f (p.1, y)) p.2) = fun p => fderiv ℝ f p (0, 1) := by
    ext p
    have hfd := (hf.differentiable (by simp) p).hasFDerivAt
    have hl : HasDerivAt (fun y : ℝ => (p.1, y)) ((0 : ℝ), (1 : ℝ)) p.2 :=
      (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
    exact (HasFDerivAt.comp_hasDerivAt p.2 hfd hl).deriv
  rw [heq]
  exact (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).contDiff.comp (hf.fderiv_right (by simp))

lemma contDiff_dxyRaw (i j : ℕ) {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (dxyRaw i j f) := by
  unfold dxyRaw
  exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin (i + j) => ℝ × ℝ) ℝ
    (fun k => if k.1 < i then (1, 0) else (0, 1))).contDiff.comp
    (hf.iteratedFDeriv_right (by simp))

lemma dxyRaw_succ_x_all (i j : ℕ) {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (q : ℝ × ℝ) :
    dxyRaw (i + 1) j f q = dxyRaw i j (fun p => deriv (fun x => f (x, p.2)) p.1) q := by
  induction j generalizing f with
  | zero => exact dxyRaw_succ_x i hf q
  | succ j ih =>
    rw [dxyRaw_succ_y (i + 1) j hf q, dxyRaw_succ_y i j (contDiff_deriv_x hf) q,
      ih (contDiff_deriv_y hf)]
    congr 1; ext p; exact deriv_x_deriv_y_comm hf p

lemma dxyRaw_eq_deriv_x (i j : ℕ) {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (q : ℝ × ℝ) :
    dxyRaw (i + 1) j f q = deriv (fun x => dxyRaw i j f (x, q.2)) q.1 := by
  induction j generalizing f with
  | zero =>
    induction i generalizing f with
    | zero =>
      rw [dxyRaw_succ_x 0 hf q]
      simp [dxyRaw_zero_zero]
    | succ i ih =>
      rw [dxyRaw_succ_x (i + 1) hf q, ih (contDiff_deriv_x hf)]
      congr 1; ext x; exact (dxyRaw_succ_x i hf (x, q.2)).symm
  | succ j ih =>
    rw [dxyRaw_succ_y (i + 1) j hf q, ih (contDiff_deriv_y hf)]
    congr 1; ext x; exact (dxyRaw_succ_y i j hf (x, q.2)).symm

lemma dxyRaw_eq_deriv_y (i j : ℕ) {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (q : ℝ × ℝ) :
    dxyRaw i (j + 1) f q = deriv (fun y => dxyRaw i j f (q.1, y)) q.2 := by
  induction j generalizing f with
  | zero =>
    induction i generalizing f with
    | zero =>
      rw [dxyRaw_succ_y 0 0 hf q]
      simp [dxyRaw_zero_zero]
    | succ i ih =>
      rw [dxyRaw_succ_x_all i 1 hf q, ih (contDiff_deriv_x hf)]
      congr 1; ext y; exact (dxyRaw_succ_x i hf (q.1, y)).symm
  | succ j ih =>
    rw [dxyRaw_succ_y i (j + 1) hf q, ih (contDiff_deriv_y hf)]
    congr 1; ext y; exact (dxyRaw_succ_y i j hf (q.1, y)).symm

lemma dxyRaw_sep_mul (i j : ℕ) {φ ψ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ)
    (q : ℝ × ℝ) :
    dxyRaw i j (fun p : ℝ × ℝ => φ p.1 * ψ p.2) q =
      iteratedDeriv i φ q.1 * iteratedDeriv j ψ q.2 := by
  induction j generalizing ψ with
  | zero =>
    induction i generalizing φ with
    | zero => simp [dxyRaw_zero_zero]
    | succ i ih =>
      have hcd : ContDiff ℝ ∞ (fun p : ℝ × ℝ => φ p.1 * ψ p.2) :=
        (hφ.comp contDiff_fst).mul (hψ.comp contDiff_snd)
      rw [dxyRaw_succ_x i hcd q]
      have hdx : (fun p : ℝ × ℝ => deriv (fun x => φ x * ψ p.2) p.1) =
          fun p => deriv φ p.1 * ψ p.2 := funext fun p => by
        rw [deriv_mul_const (hφ.differentiable (by simp) p.1)]
      rw [hdx, ih (contDiff_deriv_1d hφ), iteratedDeriv_succ']
  | succ j ih =>
    have hcd : ContDiff ℝ ∞ (fun p : ℝ × ℝ => φ p.1 * ψ p.2) :=
      (hφ.comp contDiff_fst).mul (hψ.comp contDiff_snd)
    rw [dxyRaw_succ_y i j hcd q]
    have hdy : (fun p : ℝ × ℝ => deriv (fun y => φ p.1 * ψ y) p.2) =
        fun p => φ p.1 * deriv ψ p.2 := funext fun p => by
      rw [deriv_const_mul _ (hψ.differentiable (by simp) p.2)]
    rw [hdy, ih (contDiff_deriv_1d hψ), iteratedDeriv_succ']

lemma isCylTest_mul_smooth {N lo hi : ℝ} {h ψ : ℝ × ℝ → ℝ}
    (hh_cd : ContDiff ℝ ∞ h) (hh_per : PerXRaw N h) (hψ : IsCylTest N lo hi ψ) :
    IsCylTest N lo hi (fun q => h q * ψ q) := by
  refine ⟨hh_cd.mul hψ.1, fun q => by dsimp only; rw [hh_per q, hψ.2.1 q], ?_⟩
  obtain ⟨δ, hδ, hs⟩ := hψ.2.2
  exact ⟨δ, hδ, fun q hq => by dsimp only; rw [hs q hq, mul_zero]⟩

lemma isCylTest_dxyRaw {N lo hi : ℝ} (i j : ℕ) {ψ : ℝ × ℝ → ℝ} (hψ : IsCylTest N lo hi ψ) :
    IsCylTest N lo hi (dxyRaw i j ψ) := by
  induction j generalizing ψ with
  | zero =>
    induction i generalizing ψ with
    | zero =>
      have heq : dxyRaw 0 0 ψ = ψ := funext fun q => dxyRaw_zero_zero ψ q
      rw [heq]; exact hψ
    | succ i ih =>
      have heq : dxyRaw (i + 1) 0 ψ = dxyRaw i 0 (fun p => deriv (fun x => ψ (x, p.2)) p.1) :=
        funext fun q => dxyRaw_succ_x i hψ.1 q
      rw [heq]; exact ih (isCylTest_deriv_x hψ)
  | succ j ih =>
    have heq : dxyRaw i (j + 1) ψ = dxyRaw i j (fun p => deriv (fun y => ψ (p.1, y)) p.2) :=
      funext fun q => dxyRaw_succ_y i j hψ.1 q
    rw [heq]; exact ih (isCylTest_deriv_y hψ)

lemma hasWeakDxy_zero_zero {N lo hi : ℝ} {f : ℝ × ℝ → ℝ} (hf : MemLp f 2 (cylMeas N lo hi)) :
    HasWeakDxy N lo hi 0 0 f (hf.toLp f) := fun ψ _ => by
  simp only [add_zero, pow_zero, one_mul]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp] with q hq
  rw [dxyRaw_zero_zero, hq]

lemma hasWeakDxy_ibp_x {N lo hi : ℝ} {p r : ℕ} {f : ℝ × ℝ → ℝ}
    {wpr wp1r : Lp ℝ 2 (cylMeas N lo hi)}
    (hw1 : HasWeakDxy N lo hi p r f wpr)
    (hw2 : HasWeakDxy N lo hi (p + 1) r f wp1r)
    {φ : ℝ × ℝ → ℝ} (hφ : IsCylTest N lo hi φ) :
    ∫ q, (wpr : ℝ × ℝ → ℝ) q * deriv (fun x => φ (x, q.2)) q.1 ∂(cylMeas N lo hi) =
      -(∫ q, (wp1r : ℝ × ℝ → ℝ) q * φ q ∂(cylMeas N lo hi)) := by
  have h1 := hw1 (fun q => deriv (fun x => φ (x, q.2)) q.1) (isCylTest_deriv_x hφ)
  have h2 := hw2 φ hφ
  have hlhs : (∫ q, f q * dxyRaw p r (fun a => deriv (fun x => φ (x, a.2)) a.1) q ∂(cylMeas N lo hi)) =
      ∫ q, f q * dxyRaw (p + 1) r φ q ∂(cylMeas N lo hi) :=
    integral_congr_ae (Eventually.of_forall fun q => by dsimp only; rw [dxyRaw_succ_x_all p r hφ.1 q])
  rw [hlhs, h2] at h1
  have hsign : (-1 : ℝ) ^ (p + r) * ((-1 : ℝ) ^ (p + 1 + r) *
      ∫ q, (wp1r : ℝ × ℝ → ℝ) q * φ q ∂(cylMeas N lo hi)) =
      -(∫ q, (wp1r : ℝ × ℝ → ℝ) q * φ q ∂(cylMeas N lo hi)) := by
    rw [← mul_assoc, ← pow_add, show (p + r) + (p + 1 + r) = 2 * (p + r) + 1 by omega,
      pow_succ, pow_mul, show (-1 : ℝ) ^ 2 = 1 by norm_num, one_pow, one_mul, neg_one_mul]
  have hsign2 : (-1 : ℝ) ^ (p + r) * ((-1 : ℝ) ^ (p + r) *
      ∫ q, (wpr : ℝ × ℝ → ℝ) q * deriv (fun x => φ (x, q.2)) q.1 ∂(cylMeas N lo hi)) =
      ∫ q, (wpr : ℝ × ℝ → ℝ) q * deriv (fun x => φ (x, q.2)) q.1 ∂(cylMeas N lo hi) := by
    rw [← mul_assoc, ← pow_add, show (p + r) + (p + r) = 2 * (p + r) by omega,
      pow_mul, show (-1 : ℝ) ^ 2 = 1 by norm_num, one_pow, one_mul]
  calc ∫ q, (wpr : ℝ × ℝ → ℝ) q * deriv (fun x => φ (x, q.2)) q.1 ∂(cylMeas N lo hi)
      = (-1 : ℝ) ^ (p + r) * ((-1 : ℝ) ^ (p + r) *
          ∫ q, (wpr : ℝ × ℝ → ℝ) q * deriv (fun x => φ (x, q.2)) q.1 ∂(cylMeas N lo hi)) := hsign2.symm
    _ = (-1 : ℝ) ^ (p + r) * ((-1 : ℝ) ^ (p + 1 + r) *
          ∫ q, (wp1r : ℝ × ℝ → ℝ) q * φ q ∂(cylMeas N lo hi)) := by rw [← h1]
    _ = -(∫ q, (wp1r : ℝ × ℝ → ℝ) q * φ q ∂(cylMeas N lo hi)) := hsign

lemma hasWeakDxy_ibp_y {N lo hi : ℝ} {p r : ℕ} {f : ℝ × ℝ → ℝ}
    {wpr wpr1 : Lp ℝ 2 (cylMeas N lo hi)}
    (hw1 : HasWeakDxy N lo hi p r f wpr)
    (hw2 : HasWeakDxy N lo hi p (r + 1) f wpr1)
    {φ : ℝ × ℝ → ℝ} (hφ : IsCylTest N lo hi φ) :
    ∫ q, (wpr : ℝ × ℝ → ℝ) q * deriv (fun y => φ (q.1, y)) q.2 ∂(cylMeas N lo hi) =
      -(∫ q, (wpr1 : ℝ × ℝ → ℝ) q * φ q ∂(cylMeas N lo hi)) := by
  have h1 := hw1 (fun q => deriv (fun y => φ (q.1, y)) q.2) (isCylTest_deriv_y hφ)
  have h2 := hw2 φ hφ
  have hlhs : (∫ q, f q * dxyRaw p r (fun a => deriv (fun y => φ (a.1, y)) a.2) q ∂(cylMeas N lo hi)) =
      ∫ q, f q * dxyRaw p (r + 1) φ q ∂(cylMeas N lo hi) :=
    integral_congr_ae (Eventually.of_forall fun q => by dsimp only; rw [dxyRaw_succ_y p r hφ.1 q])
  rw [hlhs, h2] at h1
  have hsign : (-1 : ℝ) ^ (p + r) * ((-1 : ℝ) ^ (p + (r + 1)) *
      ∫ q, (wpr1 : ℝ × ℝ → ℝ) q * φ q ∂(cylMeas N lo hi)) =
      -(∫ q, (wpr1 : ℝ × ℝ → ℝ) q * φ q ∂(cylMeas N lo hi)) := by
    rw [← mul_assoc, ← pow_add, show (p + r) + (p + (r + 1)) = 2 * (p + r) + 1 by omega,
      pow_succ, pow_mul, show (-1 : ℝ) ^ 2 = 1 by norm_num, one_pow, one_mul, neg_one_mul]
  have hsign2 : (-1 : ℝ) ^ (p + r) * ((-1 : ℝ) ^ (p + r) *
      ∫ q, (wpr : ℝ × ℝ → ℝ) q * deriv (fun y => φ (q.1, y)) q.2 ∂(cylMeas N lo hi)) =
      ∫ q, (wpr : ℝ × ℝ → ℝ) q * deriv (fun y => φ (q.1, y)) q.2 ∂(cylMeas N lo hi) := by
    rw [← mul_assoc, ← pow_add, show (p + r) + (p + r) = 2 * (p + r) by omega,
      pow_mul, show (-1 : ℝ) ^ 2 = 1 by norm_num, one_pow, one_mul]
  calc ∫ q, (wpr : ℝ × ℝ → ℝ) q * deriv (fun y => φ (q.1, y)) q.2 ∂(cylMeas N lo hi)
      = (-1 : ℝ) ^ (p + r) * ((-1 : ℝ) ^ (p + r) *
          ∫ q, (wpr : ℝ × ℝ → ℝ) q * deriv (fun y => φ (q.1, y)) q.2 ∂(cylMeas N lo hi)) := hsign2.symm
    _ = (-1 : ℝ) ^ (p + r) * ((-1 : ℝ) ^ (p + (r + 1)) *
          ∫ q, (wpr1 : ℝ × ℝ → ℝ) q * φ q ∂(cylMeas N lo hi)) := by rw [← h1]
    _ = -(∫ q, (wpr1 : ℝ × ℝ → ℝ) q * φ q ∂(cylMeas N lo hi)) := hsign

/-- Exact Leibniz integration-by-parts formula for `h * f` when `h` is smooth (`ContDiff ℝ ∞`,
`PerXRaw N`) and `f` has strong weak derivatives `w a b` for all `a ≤ i, b ≤ j`. -/
theorem hasWeakDxy_smooth_mul_leibniz {N lo hi : ℝ} (hlo : 0 < lo)
    {f : ℝ × ℝ → ℝ} (w : ℕ → ℕ → Lp ℝ 2 (cylMeas N lo hi))
    {i j : ℕ} (hw : ∀ a ≤ i, ∀ b ≤ j, HasWeakDxy N lo hi a b f (w a b))
    {h : ℝ × ℝ → ℝ} (hh_cd : ContDiff ℝ ∞ h) (hh_per : PerXRaw N h)
    {ψ : ℝ × ℝ → ℝ} (hψ : IsCylTest N lo hi ψ) :
    ∫ q, (h q * f q) * dxyRaw i j ψ q ∂(cylMeas N lo hi) =
      (-1 : ℝ) ^ (i + j) * ∑ a ∈ Finset.range (i + 1), ∑ b ∈ Finset.range (j + 1),
        (i.choose a * j.choose b : ℝ) *
          ∫ q, (dxyRaw a b h q * (w (i - a) (j - b) : ℝ × ℝ → ℝ) q) * ψ q ∂(cylMeas N lo hi) := by
  let μ := cylMeas N lo hi
  have hint_prod : ∀ (u : Lp ℝ 2 μ) (φ : ℝ × ℝ → ℝ), IsCylTest N lo hi φ →
      Integrable (fun q => (u : ℝ × ℝ → ℝ) q * φ q) μ := fun u φ hφ =>
    (Lp.memLp u).integrable_mul (isCylTest_memLp hlo hφ)
  have hper_dxy : ∀ a b, PerXRaw N (dxyRaw a b h) := fun a b => by
    induction b with
    | zero =>
      induction a with
      | zero =>
        have : dxyRaw 0 0 h = h := funext fun q => dxyRaw_zero_zero h q
        rw [this]; exact hh_per
      | succ a ih =>
        intro q
        rw [dxyRaw_eq_deriv_x a 0 hh_cd (q.1 + 2 * π * N, q.2), dxyRaw_eq_deriv_x a 0 hh_cd q]
        have hshift : (fun x => dxyRaw a 0 h (x, q.2)) = fun x => dxyRaw a 0 h (x + 2 * π * N, q.2) :=
          funext fun x => (ih (x, q.2)).symm
        conv_rhs => rw [hshift]
        exact (deriv_comp_add_const (fun x => dxyRaw a 0 h (x, q.2)) (2 * π * N) q.1).symm
    | succ b ih =>
      intro q
      rw [dxyRaw_eq_deriv_y a b hh_cd (q.1 + 2 * π * N, q.2), dxyRaw_eq_deriv_y a b hh_cd q]
      congr 1; ext y; exact ih (q.1, y)
  -- Helper: split `(i+1).choose` sum via Pascal's identity
  have hsum_pascal : ∀ (n : ℕ) (F : ℕ → ℕ → ℝ),
      (∑ a ∈ Finset.range (n + 1), (n.choose a : ℝ) * (F a (n + 1 - a) + F (a + 1) (n - a))) =
      ∑ a ∈ Finset.range (n + 2), ((n + 1).choose a : ℝ) * F a (n + 1 - a) := fun n F => by
    have hsplit : (∑ a ∈ Finset.range (n + 1), (n.choose a : ℝ) * (F a (n + 1 - a) + F (a + 1) (n - a))) =
        (∑ a ∈ Finset.range (n + 1), (n.choose a : ℝ) * F a (n + 1 - a)) +
        (∑ a ∈ Finset.range (n + 1), (n.choose a : ℝ) * F (a + 1) (n - a)) := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun a _ => by ring
    rw [hsplit, Finset.sum_range_succ' (fun a => (n.choose a : ℝ) * F a (n + 1 - a)) n,
      Finset.sum_range_succ (fun a => (n.choose a : ℝ) * F (a + 1) (n - a)) n,
      Finset.sum_range_succ' (fun a => ((n + 1).choose a : ℝ) * F a (n + 1 - a)) (n + 1),
      Finset.sum_range_succ (fun a => ((n + 1).choose (a + 1) : ℝ) * F (a + 1) (n + 1 - (a + 1))) n]
    simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self,
      Nat.sub_zero, Nat.succ_sub_succ_eq_sub]
    have hmid : (∑ k ∈ Finset.range n, ((n + 1).choose (k + 1) : ℝ) * F (k + 1) (n - k)) =
        (∑ k ∈ Finset.range n, (n.choose (k + 1) : ℝ) * F (k + 1) (n - k)) +
        (∑ k ∈ Finset.range n, (n.choose k : ℝ) * F (k + 1) (n - k)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Nat.choose_succ_succ, Nat.cast_add]; ring
    rw [hmid]; ring
  -- Step 1: Prove `j = 0` by induction on `i`
  have hbase : ∀ i : ℕ, (∀ a ≤ i, HasWeakDxy N lo hi a 0 f (w a 0)) →
      ∀ ψ : ℝ × ℝ → ℝ, IsCylTest N lo hi ψ →
        ∫ q, (h q * f q) * dxyRaw i 0 ψ q ∂μ =
          (-1 : ℝ) ^ i * ∑ a ∈ Finset.range (i + 1), (i.choose a : ℝ) *
            ∫ q, (dxyRaw a 0 h q * (w (i - a) 0 : ℝ × ℝ → ℝ) q) * ψ q ∂μ := by
    intro i
    induction i with
    | zero =>
      intro hw0 ψ hψ0
      have h0 := hw0 0 le_rfl (fun q => h q * ψ q) (isCylTest_mul_smooth hh_cd hh_per hψ0)
      simp only [add_zero, pow_zero, one_mul] at h0
      have hl : (∫ q, (h q * f q) * dxyRaw 0 0 ψ q ∂μ) = ∫ q, f q * dxyRaw 0 0 (fun p => h p * ψ p) q ∂μ :=
        integral_congr_ae (Eventually.of_forall fun q => by dsimp only; simp only [dxyRaw_zero_zero]; ring)
      have hr : (∫ q, (w 0 0 : ℝ × ℝ → ℝ) q * (h q * ψ q) ∂μ) =
          ∫ q, (dxyRaw 0 0 h q * (w 0 0 : ℝ × ℝ → ℝ) q) * ψ q ∂μ :=
        integral_congr_ae (Eventually.of_forall fun q => by dsimp only; simp only [dxyRaw_zero_zero]; ring)
      rw [pow_zero, one_mul, show (0 : ℕ) + 1 = 1 by rfl, Finset.range_one, Finset.sum_singleton,
        Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, hl, h0, hr]
    | succ i ih =>
      intro hw_s ψ hψ0
      have hstep : (∫ q, (h q * f q) * dxyRaw (i + 1) 0 ψ q ∂μ) =
          ∫ q, (h q * f q) * dxyRaw i 0 (fun p => deriv (fun x => ψ (x, p.2)) p.1) q ∂μ :=
        integral_congr_ae (Eventually.of_forall fun q => by dsimp only; rw [dxyRaw_succ_x i hψ0.1 q])
      rw [hstep, ih (fun a ha => hw_s a (by omega)) _ (isCylTest_deriv_x hψ0)]
      have hterm : ∀ a ∈ Finset.range (i + 1),
          (∫ q, (dxyRaw a 0 h q * (w (i - a) 0 : ℝ × ℝ → ℝ) q) * deriv (fun x => ψ (x, q.2)) q.1 ∂μ) =
          -((∫ q, (dxyRaw a 0 h q * (w (i + 1 - a) 0 : ℝ × ℝ → ℝ) q) * ψ q ∂μ) +
            (∫ q, (dxyRaw (a + 1) 0 h q * (w (i - a) 0 : ℝ × ℝ → ℝ) q) * ψ q ∂μ)) := fun a ha => by
        have ha_le : a ≤ i := Nat.lt_succ_iff.1 (Finset.mem_range.1 ha)
        have hφ := isCylTest_mul_smooth (contDiff_dxyRaw a 0 hh_cd) (hper_dxy a 0) hψ0
        have hibp := hasWeakDxy_ibp_x (hw_s (i - a) (by omega))
          (by rw [show i - a + 1 = i + 1 - a by omega]; exact hw_s (i + 1 - a) (by omega)) hφ
        have hprod_dx : ∀ q : ℝ × ℝ,
            deriv (fun x => dxyRaw a 0 h (x, q.2) * ψ (x, q.2)) q.1 =
              dxyRaw (a + 1) 0 h q * ψ q + dxyRaw a 0 h q * deriv (fun x => ψ (x, q.2)) q.1 := fun q => by
          have hd1 : DifferentiableAt ℝ (fun x => dxyRaw a 0 h (x, q.2)) q.1 :=
            ((contDiff_dxyRaw a 0 hh_cd).comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) q.1
          have hd2 : DifferentiableAt ℝ (fun x => ψ (x, q.2)) q.1 :=
            (hψ0.1.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) q.1
          rw [deriv_fun_mul hd1 hd2, ← dxyRaw_eq_deriv_x a 0 hh_cd q]
        have hsplit_int : (∫ q, (w (i - a) 0 : ℝ × ℝ → ℝ) q *
              deriv (fun x => dxyRaw a 0 h (x, q.2) * ψ (x, q.2)) q.1 ∂μ) =
            (∫ q, (dxyRaw (a + 1) 0 h q * (w (i - a) 0 : ℝ × ℝ → ℝ) q) * ψ q ∂μ) +
            (∫ q, (dxyRaw a 0 h q * (w (i - a) 0 : ℝ × ℝ → ℝ) q) * deriv (fun x => ψ (x, q.2)) q.1 ∂μ) := by
          have hrew : (fun q => (w (i - a) 0 : ℝ × ℝ → ℝ) q *
                deriv (fun x => dxyRaw a 0 h (x, q.2) * ψ (x, q.2)) q.1) =
              fun q => (dxyRaw (a + 1) 0 h q * (w (i - a) 0 : ℝ × ℝ → ℝ) q) * ψ q +
                (dxyRaw a 0 h q * (w (i - a) 0 : ℝ × ℝ → ℝ) q) * deriv (fun x => ψ (x, q.2)) q.1 :=
            funext fun q => by rw [hprod_dx q]; ring
          rw [hrew, integral_add]
          · have h1 := hint_prod (w (i - a) 0) _ (isCylTest_mul_smooth (contDiff_dxyRaw (a + 1) 0 hh_cd) (hper_dxy (a + 1) 0) hψ0)
            exact h1.congr (Eventually.of_forall fun q => by ring)
          · have h2 := hint_prod (w (i - a) 0) _ (isCylTest_mul_smooth (contDiff_dxyRaw a 0 hh_cd) (hper_dxy a 0) (isCylTest_deriv_x hψ0))
            exact h2.congr (Eventually.of_forall fun q => by ring)
        have hrhs : (∫ q, (w (i + 1 - a) 0 : ℝ × ℝ → ℝ) q * (dxyRaw a 0 h q * ψ q) ∂μ) =
            ∫ q, (dxyRaw a 0 h q * (w (i + 1 - a) 0 : ℝ × ℝ → ℝ) q) * ψ q ∂μ :=
          integral_congr_ae (Eventually.of_forall fun q => by ring)
        rw [hsplit_int, hrhs] at hibp
        linarith
      have hsum_eq : (∑ a ∈ Finset.range (i + 1), (i.choose a : ℝ) *
            ∫ q, (dxyRaw a 0 h q * (w (i - a) 0 : ℝ × ℝ → ℝ) q) * deriv (fun x => ψ (x, q.2)) q.1 ∂μ) =
          -(∑ a ∈ Finset.range (i + 1), (i.choose a : ℝ) *
            ((∫ q, (dxyRaw a 0 h q * (w (i + 1 - a) 0 : ℝ × ℝ → ℝ) q) * ψ q ∂μ) +
             (∫ q, (dxyRaw (a + 1) 0 h q * (w (i - a) 0 : ℝ × ℝ → ℝ) q) * ψ q ∂μ))) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun a ha => by rw [hterm a ha]; ring
      rw [hsum_eq, hsum_pascal i (fun a k => ∫ q, (dxyRaw a 0 h q * (w k 0 : ℝ × ℝ → ℝ) q) * ψ q ∂μ),
        pow_succ]; ring
  -- Step 2: Induct on `j` (for fixed `i`)
  induction j generalizing ψ with
  | zero =>
    rw [add_zero, show (0 : ℕ) + 1 = 1 by rfl]
    simp only [Finset.range_one, Finset.sum_singleton, Nat.choose_self, Nat.cast_one,
      mul_one, Nat.sub_self]
    exact hbase i (fun a ha => hw a ha 0 le_rfl) ψ hψ
  | succ j ih =>
    have hstep : (∫ q, (h q * f q) * dxyRaw i (j + 1) ψ q ∂μ) =
        ∫ q, (h q * f q) * dxyRaw i j (fun p => deriv (fun y => ψ (p.1, y)) p.2) q ∂μ :=
      integral_congr_ae (Eventually.of_forall fun q => by dsimp only; rw [dxyRaw_succ_y i j hψ.1 q])
    rw [hstep, ih (fun a ha b hb => hw a ha b (by omega)) (isCylTest_deriv_y hψ)]
    have hterm : ∀ a ∈ Finset.range (i + 1), ∀ b ∈ Finset.range (j + 1),
        (∫ q, (dxyRaw a b h q * (w (i - a) (j - b) : ℝ × ℝ → ℝ) q) * deriv (fun y => ψ (q.1, y)) q.2 ∂μ) =
        -((∫ q, (dxyRaw a b h q * (w (i - a) (j + 1 - b) : ℝ × ℝ → ℝ) q) * ψ q ∂μ) +
          (∫ q, (dxyRaw a (b + 1) h q * (w (i - a) (j - b) : ℝ × ℝ → ℝ) q) * ψ q ∂μ)) := fun a ha b hb => by
      have ha_le : a ≤ i := Nat.lt_succ_iff.1 (Finset.mem_range.1 ha)
      have hb_le : b ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hb)
      have hφ := isCylTest_mul_smooth (contDiff_dxyRaw a b hh_cd) (hper_dxy a b) hψ
      have hibp := hasWeakDxy_ibp_y (hw (i - a) (by omega) (j - b) (by omega))
        (by rw [show j - b + 1 = j + 1 - b by omega]; exact hw (i - a) (by omega) (j + 1 - b) (by omega)) hφ
      have hprod_dy : ∀ q : ℝ × ℝ,
          deriv (fun y => dxyRaw a b h (q.1, y) * ψ (q.1, y)) q.2 =
            dxyRaw a (b + 1) h q * ψ q + dxyRaw a b h q * deriv (fun y => ψ (q.1, y)) q.2 := fun q => by
        have hd1 : DifferentiableAt ℝ (fun y => dxyRaw a b h (q.1, y)) q.2 :=
          ((contDiff_dxyRaw a b hh_cd).comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) q.2
        have hd2 : DifferentiableAt ℝ (fun y => ψ (q.1, y)) q.2 :=
          (hψ.1.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) q.2
        rw [deriv_fun_mul hd1 hd2, ← dxyRaw_eq_deriv_y a b hh_cd q]
      have hsplit_int : (∫ q, (w (i - a) (j - b) : ℝ × ℝ → ℝ) q *
            deriv (fun y => dxyRaw a b h (q.1, y) * ψ (q.1, y)) q.2 ∂μ) =
          (∫ q, (dxyRaw a (b + 1) h q * (w (i - a) (j - b) : ℝ × ℝ → ℝ) q) * ψ q ∂μ) +
          (∫ q, (dxyRaw a b h q * (w (i - a) (j - b) : ℝ × ℝ → ℝ) q) * deriv (fun y => ψ (q.1, y)) q.2 ∂μ) := by
        have hrew : (fun q => (w (i - a) (j - b) : ℝ × ℝ → ℝ) q *
              deriv (fun y => dxyRaw a b h (q.1, y) * ψ (q.1, y)) q.2) =
            fun q => (dxyRaw a (b + 1) h q * (w (i - a) (j - b) : ℝ × ℝ → ℝ) q) * ψ q +
              (dxyRaw a b h q * (w (i - a) (j - b) : ℝ × ℝ → ℝ) q) * deriv (fun y => ψ (q.1, y)) q.2 :=
          funext fun q => by rw [hprod_dy q]; ring
        rw [hrew, integral_add]
        · have h1 := hint_prod (w (i - a) (j - b)) _ (isCylTest_mul_smooth (contDiff_dxyRaw a (b + 1) hh_cd) (hper_dxy a (b + 1)) hψ)
          exact h1.congr (Eventually.of_forall fun q => by ring)
        · have h2 := hint_prod (w (i - a) (j - b)) _ (isCylTest_mul_smooth (contDiff_dxyRaw a b hh_cd) (hper_dxy a b) (isCylTest_deriv_y hψ))
          exact h2.congr (Eventually.of_forall fun q => by ring)
      have hrhs : (∫ q, (w (i - a) (j + 1 - b) : ℝ × ℝ → ℝ) q * (dxyRaw a b h q * ψ q) ∂μ) =
          ∫ q, (dxyRaw a b h q * (w (i - a) (j + 1 - b) : ℝ × ℝ → ℝ) q) * ψ q ∂μ :=
        integral_congr_ae (Eventually.of_forall fun q => by ring)
      rw [hsplit_int, hrhs] at hibp
      linarith
    have hinner : ∀ a ∈ Finset.range (i + 1),
        (∑ b ∈ Finset.range (j + 1), (i.choose a * j.choose b : ℝ) *
          ∫ q, (dxyRaw a b h q * (w (i - a) (j - b) : ℝ × ℝ → ℝ) q) * deriv (fun y => ψ (q.1, y)) q.2 ∂μ) =
        -(∑ b ∈ Finset.range (j + 2), (i.choose a * (j + 1).choose b : ℝ) *
          ∫ q, (dxyRaw a b h q * (w (i - a) (j + 1 - b) : ℝ × ℝ → ℝ) q) * ψ q ∂μ) := fun a ha => by
      have h1 : (∑ b ∈ Finset.range (j + 1), (i.choose a * j.choose b : ℝ) *
            ∫ q, (dxyRaw a b h q * (w (i - a) (j - b) : ℝ × ℝ → ℝ) q) * deriv (fun y => ψ (q.1, y)) q.2 ∂μ) =
          -((i.choose a : ℝ) * ∑ b ∈ Finset.range (j + 1), (j.choose b : ℝ) *
            ((∫ q, (dxyRaw a b h q * (w (i - a) (j + 1 - b) : ℝ × ℝ → ℝ) q) * ψ q ∂μ) +
             (∫ q, (dxyRaw a (b + 1) h q * (w (i - a) (j - b) : ℝ × ℝ → ℝ) q) * ψ q ∂μ))) := by
        rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun b hb => by rw [hterm a ha b hb]; ring
      rw [h1, hsum_pascal j (fun b k => ∫ q, (dxyRaw a b h q * (w (i - a) k : ℝ × ℝ → ℝ) q) * ψ q ∂μ),
        Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun b _ => by ring
    have houter : (∑ a ∈ Finset.range (i + 1), ∑ b ∈ Finset.range (j + 1), (i.choose a * j.choose b : ℝ) *
          ∫ q, (dxyRaw a b h q * (w (i - a) (j - b) : ℝ × ℝ → ℝ) q) * deriv (fun y => ψ (q.1, y)) q.2 ∂μ) =
        -(∑ a ∈ Finset.range (i + 1), ∑ b ∈ Finset.range (j + 2), (i.choose a * (j + 1).choose b : ℝ) *
          ∫ q, (dxyRaw a b h q * (w (i - a) (j + 1 - b) : ℝ × ℝ → ℝ) q) * ψ q ∂μ) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl hinner
    rw [houter, show i + (j + 1) = (i + j) + 1 by omega, pow_succ]; ring

/-! ### 2. 1D even smooth bump and 2D cylinder mollifier `moll2D` -/

private def rawBump : ContDiffBump (0 : ℝ) :=
  { rIn := 1 / 2
    rOut := 1
    rIn_pos := by norm_num
    rIn_lt_rOut := by norm_num }

private def rawBumpSym (t : ℝ) : ℝ := rawBump t + rawBump (-t)

private lemma rawBumpSym_contDiff : ContDiff ℝ ∞ rawBumpSym :=
  rawBump.contDiff.add (rawBump.contDiff.comp contDiff_neg)

private lemma rawBumpSym_nonneg (t : ℝ) : 0 ≤ rawBumpSym t :=
  add_nonneg rawBump.nonneg rawBump.nonneg

private lemma rawBumpSym_even (t : ℝ) : rawBumpSym (-t) = rawBumpSym t := by
  dsimp only [rawBumpSym]; rw [neg_neg, add_comm]

private lemma rawBumpSym_eq_zero {t : ℝ} (ht : 1 ≤ |t|) : rawBumpSym t = 0 := by
  have hnot : t ∉ Function.support (rawBump : ℝ → ℝ) := by
    rw [rawBump.support_eq, Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]; exact not_lt.2 ht
  have hnot2 : -t ∉ Function.support (rawBump : ℝ → ℝ) := by
    rw [rawBump.support_eq, Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_neg]; exact not_lt.2 ht
  rw [Function.notMem_support] at hnot hnot2
  dsimp only [rawBumpSym]; rw [hnot, hnot2, add_zero]

private lemma rawBumpSym_integral_pos : 0 < ∫ t : ℝ, rawBumpSym t := by
  have hint : Integrable rawBumpSym volume := by
    refine IntegrableOn.integrable_of_forall_notMem_eq_zero (s := Icc (-1 : ℝ) 1)
      (rawBumpSym_contDiff.continuous.continuousOn.integrableOn_compact isCompact_Icc) fun t ht => ?_
    apply rawBumpSym_eq_zero
    by_contra hlt; push Not at hlt
    exact ht ⟨by linarith [(abs_lt.1 hlt).1], by linarith [(abs_lt.1 hlt).2]⟩
  have hsupp : ∀ t ∈ Ioo (-1 : ℝ) 1, 0 < rawBumpSym t := fun t ht => by
    have hmem : t ∈ Metric.ball (0 : ℝ) rawBump.rOut := by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]
      exact abs_lt.2 ⟨ht.1, ht.2⟩
    have h1 := rawBump.pos_of_mem_ball hmem
    have h2 : 0 ≤ rawBump (-t) := rawBump.nonneg
    dsimp only [rawBumpSym]; linarith
  exact integral_pos_of_integrable_nonneg_ne_zero rawBumpSym_contDiff.continuous hint
    rawBumpSym_nonneg (by
      have h := hsupp 0 ⟨by norm_num, by norm_num⟩
      exact h.ne')

/-- Standard 1D even smooth bump supported in `(-1, 1)` with `∫ stdBump = 1`. -/
def stdBump (t : ℝ) : ℝ := (∫ u : ℝ, rawBumpSym u)⁻¹ * rawBumpSym t

lemma stdBump_contDiff : ContDiff ℝ ∞ stdBump := contDiff_const.mul rawBumpSym_contDiff

lemma stdBump_nonneg (t : ℝ) : 0 ≤ stdBump t :=
  mul_nonneg (inv_nonneg.2 rawBumpSym_integral_pos.le) (rawBumpSym_nonneg t)

lemma stdBump_even (t : ℝ) : stdBump (-t) = stdBump t := by
  dsimp only [stdBump]; rw [rawBumpSym_even]

lemma stdBump_eq_zero {t : ℝ} (ht : 1 ≤ |t|) : stdBump t = 0 := by
  dsimp only [stdBump]; rw [rawBumpSym_eq_zero ht, mul_zero]

lemma stdBump_integral : (∫ t : ℝ, stdBump t) = 1 := by
  dsimp only [stdBump]
  rw [integral_const_mul, inv_mul_cancel₀ rawBumpSym_integral_pos.ne']

/-- Scaled 1D even smooth bump supported in `(-ε, ε)` with `∫ bumpEps ε = 1`. -/
def bumpEps (ε t : ℝ) : ℝ := ε⁻¹ * stdBump (t / ε)

lemma bumpEps_contDiff (ε : ℝ) : ContDiff ℝ ∞ (bumpEps ε) :=
  contDiff_const.mul (stdBump_contDiff.comp (contDiff_id.div_const ε))

lemma bumpEps_nonneg {ε : ℝ} (hε : 0 < ε) (t : ℝ) : 0 ≤ bumpEps ε t :=
  mul_nonneg (inv_nonneg.2 hε.le) (stdBump_nonneg _)

lemma bumpEps_even (ε t : ℝ) : bumpEps ε (-t) = bumpEps ε t := by
  dsimp only [bumpEps]; rw [neg_div, stdBump_even]

lemma bumpEps_eq_zero {ε t : ℝ} (hε : 0 < ε) (ht : ε ≤ |t|) : bumpEps ε t = 0 := by
  dsimp only [bumpEps]
  have h1 : 1 ≤ |t / ε| := by rw [abs_div, abs_of_pos hε, one_le_div hε]; exact ht
  rw [stdBump_eq_zero h1, mul_zero]

lemma iteratedDeriv_bumpEps_eq_zero {ε : ℝ} (hε : 0 < ε) (k : ℕ) {t : ℝ} (ht : ε ≤ |t|) :
    iteratedDeriv k (bumpEps ε) t = 0 := by
  induction k generalizing t with
  | zero => rw [iteratedDeriv_zero]; exact bumpEps_eq_zero hε ht
  | succ k ih =>
    rw [iteratedDeriv_succ]
    have hgt : ∀ u : ℝ, ε < |u| → deriv (iteratedDeriv k (bumpEps ε)) u = 0 := fun u hu => by
      have hev : iteratedDeriv k (bumpEps ε) =ᶠ[nhds u] 0 := by
        filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hu] with v hv
        exact ih hv.le
      rw [hev.deriv_eq]; simp
    by_cases hs : ε < |t|
    · exact hgt t hs
    · have heq : |t| = ε := le_antisymm (not_lt.1 hs) ht
      have hcont : Continuous (deriv (iteratedDeriv k (bumpEps ε))) :=
        (contDiff_deriv_1d (contDiff_iteratedDeriv_1d k (bumpEps_contDiff ε))).continuous
      have hseq : ∀ n : ℕ, ε < |t + (if 0 ≤ t then (1 : ℝ) / (n + 1) else -((1 : ℝ) / (n + 1)))| := fun n => by
        have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        split_ifs with h0
        · rw [abs_of_nonneg (by linarith), ← abs_of_nonneg h0, heq]; linarith
        · push Not at h0
          rw [abs_of_neg (by linarith), ← neg_neg t, ← abs_of_neg h0]; linarith
      have htend_pt : Tendsto (fun n : ℕ => t + (if 0 ≤ t then (1 : ℝ) / (n + 1) else -((1 : ℝ) / (n + 1))))
          atTop (nhds t) := by
        have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (nhds 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        split_ifs
        · simpa using tendsto_const_nhds.add h0
        · simpa using tendsto_const_nhds.add h0.neg
      have hval := (hcont.tendsto t).comp htend_pt
      have hzero : (fun n : ℕ => deriv (iteratedDeriv k (bumpEps ε))
          (t + (if 0 ≤ t then (1 : ℝ) / (n + 1) else -((1 : ℝ) / (n + 1))))) = fun _ => 0 :=
        funext fun n => hgt _ (hseq n)
      have hval' : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (nhds (deriv (iteratedDeriv k (bumpEps ε)) t)) := by
        simpa only [Function.comp_def, hzero] using hval
      exact tendsto_nhds_unique hval' tendsto_const_nhds

lemma bumpEps_integral {ε : ℝ} (hε : 0 < ε) : (∫ t : ℝ, bumpEps ε t) = 1 := by
  dsimp only [bumpEps]
  rw [integral_const_mul]
  have hchg := Measure.integral_comp_mul_left (g := stdBump) ε⁻¹
  simp only [div_eq_inv_mul, smul_eq_mul, abs_inv, abs_of_pos hε] at hchg ⊢
  rw [inv_inv] at hchg
  rw [hchg, stdBump_integral, mul_one, inv_mul_cancel₀ hε.ne']

lemma bumpEps_integral_Icc {ε : ℝ} (hε : 0 < ε) :
    (∫ t in Icc (-ε) ε, bumpEps ε t) = 1 := by
  have heq : (∫ t in Icc (-ε) ε, bumpEps ε t) = ∫ t : ℝ, bumpEps ε t := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => ?_
    apply bumpEps_eq_zero hε
    by_contra hlt; push Not at hlt
    exact ht ⟨by linarith [(abs_lt.1 hlt).1], by linarith [(abs_lt.1 hlt).2]⟩
  rw [heq, bumpEps_integral hε]

/-- Zero extension of `g` outside `univ ×ˢ symE lo hi`. -/
def extE (lo hi : ℝ) (g : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  if q.2 ∈ symE lo hi then g q else 0

/-- 2D cylinder mollifier of `g` (extended by `0` outside `symE lo hi`). -/
def moll2D (lo hi ε : ℝ) (g : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  ∫ u in Icc (-ε) ε, ∫ v in Icc (-ε) ε,
    bumpEps ε u * bumpEps ε v * extE lo hi g (q.1 - u, q.2 - v)

lemma perXRaw_moll2D {N lo hi ε : ℝ} {g : ℝ × ℝ → ℝ} (hg : PerXRaw N g) :
    PerXRaw N (moll2D lo hi ε g) := fun q => by
  dsimp only [moll2D, extE]
  refine setIntegral_congr_fun measurableSet_Icc fun u _ =>
    setIntegral_congr_fun measurableSet_Icc fun v _ => ?_
  have h1 : q.1 + 2 * π * N - u = (q.1 - u) + 2 * π * N := by ring
  rw [h1]
  by_cases hy : q.2 - v ∈ symE lo hi
  · simp only [hy, ↓reduceIte, hg (q.1 - u, q.2 - v)]
  · simp only [hy, ↓reduceIte]

/-- Periodic extension of `w : ℝ × ℝ → ℝ` from `Ioc 0 (2πN)` to `ℝ`. -/
def perExt (N : ℝ) (w : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  w (q.1 - ⌊q.1 / (2 * π * N)⌋ * (2 * π * N), q.2)

lemma perXRaw_perExt {N : ℝ} (hN : 0 < N) (w : ℝ × ℝ → ℝ) : PerXRaw N (perExt N w) := fun q => by
  have hL : 0 < 2 * π * N := by positivity
  dsimp only [perExt]
  have hdiv : (q.1 + 2 * π * N) / (2 * π * N) = q.1 / (2 * π * N) + 1 := by
    rw [add_div, div_self hL.ne']
  rw [hdiv, Int.floor_add_one, Int.cast_add, Int.cast_one]
  congr 1; ext <;> [ring; rfl]

lemma perExt_eq_on_Ico {N : ℝ} (hN : 0 < N) (w : ℝ × ℝ → ℝ) {q : ℝ × ℝ}
    (hq : q.1 ∈ Ico (0 : ℝ) (2 * π * N)) : perExt N w q = w q := by
  have hL : 0 < 2 * π * N := by positivity
  dsimp only [perExt]
  have hfl : ⌊q.1 / (2 * π * N)⌋ = 0 :=
    Int.floor_eq_zero_iff.2 ⟨div_nonneg hq.1 hL.le, (div_lt_one hL).2 hq.2⟩
  rw [hfl]; simp

lemma integrableOn_perX_box {N lo hi : ℝ} (hN : 0 < N) (hlo : 0 < lo)
    {g : ℝ × ℝ → ℝ} (hper : PerXRaw N g)
    (hint : IntegrableOn g (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi) volume) (a b : ℝ) :
    IntegrableOn g (Icc a b ×ˢ symE lo hi) volume := by
  have hL : 0 < 2 * π * N := by positivity
  let k₁ : ℤ := ⌊a / (2 * π * N)⌋ - 1
  let k₂ : ℤ := ⌈b / (2 * π * N)⌉ + 1
  have hshift : ∀ k : ℤ, IntegrableOn g (Ioc (k * (2 * π * N)) ((k + 1) * (2 * π * N)) ×ˢ symE lo hi) volume := fun k => by
    have hcomp : IntegrableOn (fun q : ℝ × ℝ => g (q + ((k : ℝ) * (2 * π * N), (0 : ℝ))))
        (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi) volume :=
      hint.congr_fun (fun q _ => by
        show g q = g (q.1 + (k : ℝ) * (2 * π * N), q.2 + 0)
        rw [add_zero]; exact (perXRaw_add_int hper k q).symm)
        (measurableSet_Ioc.prod (measurableSet_symE hlo))
    have htrans := integrableOn_add_right_iff.1 hcomp
    have hset : ((fun q : ℝ × ℝ => q + ((k : ℝ) * (2 * π * N), (0 : ℝ))) ''
        (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi)) =
        Ioc ((k : ℝ) * (2 * π * N)) (((k : ℝ) + 1) * (2 * π * N)) ×ˢ symE lo hi := by
      ext ⟨x, y⟩; constructor
      · rintro ⟨⟨x', y'⟩, ⟨⟨hx1, hx2⟩, hy⟩, hxy⟩
        have hx' : x' + (k : ℝ) * (2 * π * N) = x := congrArg Prod.fst hxy
        have hy' : y' + 0 = y := congrArg Prod.snd hxy
        exact ⟨⟨by linarith, by linarith⟩, by rwa [← hy', add_zero]⟩
      · rintro ⟨⟨hx1, hx2⟩, hy⟩
        exact ⟨(x - (k : ℝ) * (2 * π * N), y), ⟨⟨by linarith, by linarith⟩, hy⟩, by ext <;> simp⟩
    rwa [hset] at htrans
  have hunion : IntegrableOn g (⋃ k ∈ Finset.Icc k₁ k₂,
      Ioc ((k : ℝ) * (2 * π * N)) (((k : ℝ) + 1) * (2 * π * N)) ×ˢ symE lo hi) volume :=
    integrableOn_finset_iUnion.2 fun k _ => hshift k
  refine hunion.mono_set fun ⟨x, y⟩ ⟨⟨hxa, hxb⟩, hy⟩ => ?_
  refine mem_iUnion₂.2 ⟨⌈x / (2 * π * N)⌉ - 1, ?_, ?_, hy⟩
  · rw [Finset.mem_Icc]
    have h1 : k₁ ≤ ⌈x / (2 * π * N)⌉ - 1 := by
      have : ⌊a / (2 * π * N)⌋ ≤ ⌈x / (2 * π * N)⌉ :=
        (Int.floor_le_ceil _).trans (Int.ceil_mono (div_le_div_of_nonneg_right hxa hL.le))
      omega
    have h2 : ⌈x / (2 * π * N)⌉ - 1 ≤ k₂ := by
      have : ⌈x / (2 * π * N)⌉ ≤ ⌈b / (2 * π * N)⌉ :=
        Int.ceil_mono (div_le_div_of_nonneg_right hxb hL.le)
      omega
    exact ⟨h1, h2⟩
  · constructor
    · have hlt : (⌈x / (2 * π * N)⌉ : ℝ) - 1 < x / (2 * π * N) := by
        linarith [Int.ceil_lt_add_one (x / (2 * π * N))]
      have hmul := (lt_div_iff₀ hL).1 hlt
      push_cast; linarith
    · have hle : x / (2 * π * N) ≤ (⌈x / (2 * π * N)⌉ : ℝ) := Int.le_ceil _
      have hmul := (div_le_iff₀ hL).1 hle
      push_cast; linarith

/-- Local fixed-box representation of `moll2D`: for `q.1 ∈ [a, b]`,
`moll2D lo hi ε g q = ∫ p in Icc (a - ε) (b + ε) ×ˢ symE lo hi, bumpEps ε (q.1 - p.1) * bumpEps ε (q.2 - p.2) * g p`. -/
lemma moll2D_eq_box_integral {N lo hi ε : ℝ} (hN : 0 < N) (hlo : 0 < lo) (hε : 0 < ε)
    {g : ℝ × ℝ → ℝ} (hper : PerXRaw N g)
    (hint : IntegrableOn g (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi) volume)
    {a b : ℝ} {q : ℝ × ℝ} (hq : q.1 ∈ Icc a b) :
    moll2D lo hi ε g q =
      ∫ p in Icc (a - ε) (b + ε) ×ˢ symE lo hi,
        bumpEps ε (q.1 - p.1) * bumpEps ε (q.2 - p.2) * g p := by
  have hint_box := integrableOn_perX_box hN hlo hper hint (a - ε) (b + ε)
  -- Express RHS as iterated integral via Fubini
  have hK_bd : ∃ M : ℝ, 0 ≤ M ∧ ∀ p : ℝ × ℝ, |bumpEps ε (q.1 - p.1) * bumpEps ε (q.2 - p.2)| ≤ M := by
    obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (s := Icc (-ε) ε) (bumpEps_contDiff ε).continuous.continuousOn
    refine ⟨max M₁ 0 ^ 2, sq_nonneg _, fun p => ?_⟩
    have hb : ∀ t : ℝ, |bumpEps ε t| ≤ max M₁ 0 := fun t => by
      by_cases ht : |t| ≤ ε
      · have hmem : t ∈ Icc (-ε) ε := abs_le.1 ht
        have := (hM₁ t hmem).trans (le_max_left M₁ 0)
        rwa [Real.norm_eq_abs] at this
      · push Not at ht; rw [bumpEps_eq_zero hε ht.le, abs_zero]; exact le_max_right M₁ 0
    rw [abs_mul, sq]
    exact mul_le_mul (hb _) (hb _) (abs_nonneg _) (le_max_right M₁ 0)
  obtain ⟨M, hM0, hM⟩ := hK_bd
  have hK_cont : Continuous (fun p : ℝ × ℝ => bumpEps ε (q.1 - p.1) * bumpEps ε (q.2 - p.2)) :=
    ((bumpEps_contDiff ε).continuous.comp (continuous_const.sub continuous_fst)).mul
      ((bumpEps_contDiff ε).continuous.comp (continuous_const.sub continuous_snd))
  have hint_rhs : IntegrableOn (fun p : ℝ × ℝ => bumpEps ε (q.1 - p.1) * bumpEps ε (q.2 - p.2) * g p)
      (Icc (a - ε) (b + ε) ×ˢ symE lo hi) volume := by
    refine (hint_box.norm.const_mul M).mono'
      (hK_cont.aestronglyMeasurable.mul hint_box.aestronglyMeasurable) ?_
    filter_upwards with p
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hM p) (abs_nonneg _)
  have hprod : (∫ p in Icc (a - ε) (b + ε) ×ˢ symE lo hi,
        bumpEps ε (q.1 - p.1) * bumpEps ε (q.2 - p.2) * g p) =
      ∫ x' in Icc (a - ε) (b + ε), ∫ y' in symE lo hi,
        bumpEps ε (q.1 - x') * bumpEps ε (q.2 - y') * g (x', y') := by
    have hmp : volume.restrict (Icc (a - ε) (b + ε) ×ˢ symE lo hi) =
        (volume.restrict (Icc (a - ε) (b + ε))).prod (volume.restrict (symE lo hi)) := by
      rw [Measure.prod_restrict, Measure.volume_eq_prod]
    rw [hmp]
    exact integral_prod _ (by rwa [← hmp])
  rw [hprod]
  -- Match LHS `moll2D` by changing variables `x' = q.1 - u`, `y' = q.2 - v`!
  dsimp only [moll2D]
  -- First rewrite inner `v`-integral over `Icc (-ε) ε` as integral over `symE lo hi`
  have hinner : ∀ x' : ℝ,
      (∫ v in Icc (-ε) ε, bumpEps ε (q.1 - x') * bumpEps ε v * extE lo hi g (x', q.2 - v)) =
      ∫ y' in symE lo hi, bumpEps ε (q.1 - x') * bumpEps ε (q.2 - y') * g (x', y') := fun x' => by
    have h1 : (∫ v in Icc (-ε) ε, bumpEps ε (q.1 - x') * bumpEps ε v * extE lo hi g (x', q.2 - v)) =
        ∫ v : ℝ, bumpEps ε (q.1 - x') * bumpEps ε v * extE lo hi g (x', q.2 - v) := by
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun v hv => ?_
      have hge : ε ≤ |v| := by
        by_contra hlt; push Not at hlt
        exact hv ⟨by linarith [(abs_lt.1 hlt).1], by linarith [(abs_lt.1 hlt).2]⟩
      rw [bumpEps_eq_zero hε hge, mul_zero, zero_mul]
    have hchg := integral_sub_left_eq_self
      (fun y' : ℝ => bumpEps ε (q.1 - x') * bumpEps ε (q.2 - y') * extE lo hi g (x', y')) volume q.2
    have hrew : (fun v : ℝ => bumpEps ε (q.1 - x') * bumpEps ε (q.2 - (q.2 - v)) * extE lo hi g (x', q.2 - v)) =
        fun v : ℝ => bumpEps ε (q.1 - x') * bumpEps ε v * extE lo hi g (x', q.2 - v) :=
      funext fun v => by rw [sub_sub_cancel]
    have h2 : (∫ y' : ℝ, bumpEps ε (q.1 - x') * bumpEps ε (q.2 - y') * extE lo hi g (x', y')) =
        ∫ y' in symE lo hi, bumpEps ε (q.1 - x') * bumpEps ε (q.2 - y') * g (x', y') := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := symE lo hi) fun y' hy' => by
        dsimp only [extE]; simp only [hy', ↓reduceIte, mul_zero]]
      refine setIntegral_congr_fun (measurableSet_symE hlo) fun y' hy' => by
        dsimp only [extE]; simp only [hy', ↓reduceIte]
    rw [h1, ← hrew, hchg, h2]
  -- Rewrite outer `u`-integral via `x' = q.1 - u`
  have houter1 : (∫ u in Icc (-ε) ε, ∫ v in Icc (-ε) ε,
        bumpEps ε u * bumpEps ε v * extE lo hi g (q.1 - u, q.2 - v)) =
      ∫ u : ℝ, ∫ v in Icc (-ε) ε,
        bumpEps ε u * bumpEps ε v * extE lo hi g (q.1 - u, q.2 - v) := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun u hu => ?_
    have hge : ε ≤ |u| := by
      by_contra hlt; push Not at hlt
      exact hu ⟨by linarith [(abs_lt.1 hlt).1], by linarith [(abs_lt.1 hlt).2]⟩
    simp [bumpEps_eq_zero hε hge]
  rw [houter1]
  have hchg_x := integral_sub_left_eq_self
    (fun x' : ℝ => ∫ y' in symE lo hi, bumpEps ε (q.1 - x') * bumpEps ε (q.2 - y') * g (x', y'))
    volume q.1
  have hmatch : (fun u : ℝ => ∫ v in Icc (-ε) ε,
        bumpEps ε u * bumpEps ε v * extE lo hi g (q.1 - u, q.2 - v)) =
      fun u : ℝ => ∫ y' in symE lo hi,
        bumpEps ε (q.1 - (q.1 - u)) * bumpEps ε (q.2 - y') * g (q.1 - u, y') := funext fun u => by
    have h := hinner (q.1 - u)
    simpa only [sub_sub_cancel] using h
  rw [hmatch, hchg_x]
  symm
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x' hx' => ?_
  have hge : ε ≤ |q.1 - x'| := by
    by_contra hlt; push Not at hlt
    have hab := abs_lt.1 hlt
    exact hx' ⟨by linarith [hq.1], by linarith [hq.2]⟩
  simp [bumpEps_eq_zero hε hge]

/-- `moll2D lo hi ε g` is `C^∞` on `ℝ × ℝ`, and its `dxyRaw i j` derivative is obtained by
differentiating the mollifier kernel under the integral sign. -/
theorem contDiff_and_dxyRaw_moll2D {N lo hi ε : ℝ} (hN : 0 < N) (hlo : 0 < lo) (hε : 0 < ε)
    {g : ℝ × ℝ → ℝ} (hper : PerXRaw N g)
    (hint : IntegrableOn g (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi) volume) :
    ContDiff ℝ ∞ (moll2D lo hi ε g) ∧
      ∀ (i j : ℕ) (q : ℝ × ℝ),
        dxyRaw i j (moll2D lo hi ε g) q =
          ∫ p in Icc (q.1 - 1 - ε) (q.1 + 1 + ε) ×ˢ symE lo hi,
            iteratedDeriv i (bumpEps ε) (q.1 - p.1) *
              iteratedDeriv j (bumpEps ε) (q.2 - p.2) * g p := by
  -- Prove local `ContDiffOn ℝ n` on `Ioo (x₀ - 1) (x₀ + 1) ×ˢ univ` for every `x₀ : ℝ` and `n : ℕ`
  have hbox_cd : ∀ (a b : ℝ) (φ ψ : ℝ → ℝ),
      ContDiff ℝ ∞ φ → ContDiff ℝ ∞ ψ →
      (∀ t, ε ≤ |t| → φ t = 0) → (∀ t, ε ≤ |t| → ψ t = 0) →
      let F : ℝ × ℝ → ℝ := fun q => ∫ p in Icc (a - ε) (b + ε) ×ˢ symE lo hi,
        φ (q.1 - p.1) * ψ (q.2 - p.2) * g p
      (∀ n : ℕ, ContDiff ℝ (n : ℕ) F) ∧
      (∀ q : ℝ × ℝ, deriv (fun x => F (x, q.2)) q.1 =
        ∫ p in Icc (a - ε) (b + ε) ×ˢ symE lo hi,
          deriv φ (q.1 - p.1) * ψ (q.2 - p.2) * g p) ∧
      (∀ q : ℝ × ℝ, deriv (fun y => F (q.1, y)) q.2 =
        ∫ p in Icc (a - ε) (b + ε) ×ˢ symE lo hi,
          φ (q.1 - p.1) * deriv ψ (q.2 - p.2) * g p) := by
    intro a b φ ψ hφ hψ hφ0 hψ0
    set μB := volume.restrict (Icc (a - ε) (b + ε) ×ˢ symE lo hi)
    have hint_B : Integrable g μB := integrableOn_perX_box hN hlo hper hint (a - ε) (b + ε)
    have hbdd_supp : ∀ (η : ℝ → ℝ), ContDiff ℝ ∞ η → (∀ t, ε ≤ |t| → η t = 0) →
        ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, |η t| ≤ M := fun η hη hη0 => by
      obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
        (s := Icc (-ε) ε) hη.continuous.continuousOn
      refine ⟨max M 0, le_max_right _ _, fun t => ?_⟩
      by_cases ht : |t| ≤ ε
      · have := (hM t (abs_le.1 ht)).trans (le_max_left M 0); rwa [Real.norm_eq_abs] at this
      · push Not at ht; rw [hη0 t ht.le, abs_zero]; exact le_max_right _ _
    have hsupp_deriv : ∀ (η : ℝ → ℝ), ContDiff ℝ ∞ η → (∀ t, ε ≤ |t| → η t = 0) →
        ∀ t, ε ≤ |t| → deriv η t = 0 := fun η hη hη0 t ht => by
      have hgt : ∀ u : ℝ, ε < |u| → deriv η u = 0 := fun u hu => by
        have hev : η =ᶠ[nhds u] 0 := by
          filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hu] with v hv
          exact hη0 v hv.le
        rw [hev.deriv_eq]; simp
      by_cases hstrict : ε < |t|
      · exact hgt t hstrict
      · -- At `|t| = ε`, approach from outside `[-ε, ε]` by continuity of `deriv η`!
        have heq : |t| = ε := le_antisymm (not_lt.1 hstrict) ht
        have hcont_d : Continuous (deriv η) := (contDiff_deriv_1d hη).continuous
        have hseq : ∀ n : ℕ, ε < |t + (if 0 ≤ t then (1 : ℝ) / (n + 1) else -((1 : ℝ) / (n + 1)))| := fun n => by
          have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
          split_ifs with h0
          · rw [abs_of_nonneg (by linarith), ← abs_of_nonneg h0, heq]; linarith
          · push Not at h0
            rw [abs_of_neg (by linarith), ← neg_neg t, ← abs_of_neg h0]; linarith
        have htend_pt : Tendsto (fun n : ℕ => t + (if 0 ≤ t then (1 : ℝ) / (n + 1) else -((1 : ℝ) / (n + 1))))
            atTop (nhds t) := by
          have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (nhds 0) :=
            tendsto_one_div_add_atTop_nhds_zero_nat
          split_ifs
          · simpa using tendsto_const_nhds.add h0
          · simpa using tendsto_const_nhds.add h0.neg
        have hval : Tendsto (fun n : ℕ => deriv η (t + (if 0 ≤ t then (1 : ℝ) / (n + 1) else -((1 : ℝ) / (n + 1)))))
            atTop (nhds (deriv η t)) := (hcont_d.tendsto t).comp htend_pt
        have hzero : (fun n : ℕ => deriv η (t + (if 0 ≤ t then (1 : ℝ) / (n + 1) else -((1 : ℝ) / (n + 1))))) =
            fun _ => 0 := funext fun n => hgt _ (hseq n)
        have hval' : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (nhds (deriv η t)) := by
          simpa only [Function.comp_def, hzero] using hval
        exact tendsto_nhds_unique hval' tendsto_const_nhds
    -- Prove the fderiv formula for ANY pair `(φ, ψ)` with compact support in `[-ε, ε]`
    have hfderiv_box : ∀ (φ ψ : ℝ → ℝ),
        ContDiff ℝ ∞ φ → ContDiff ℝ ∞ ψ →
        (∀ t, ε ≤ |t| → φ t = 0) → (∀ t, ε ≤ |t| → ψ t = 0) →
        ∀ q : ℝ × ℝ,
          HasFDerivAt (fun r : ℝ × ℝ => ∫ p, φ (r.1 - p.1) * ψ (r.2 - p.2) * g p ∂μB)
            ((∫ p, deriv φ (q.1 - p.1) * ψ (q.2 - p.2) * g p ∂μB) • ContinuousLinearMap.fst ℝ ℝ ℝ +
             (∫ p, φ (q.1 - p.1) * deriv ψ (q.2 - p.2) * g p ∂μB) • ContinuousLinearMap.snd ℝ ℝ ℝ) q := by
      intro φ ψ hφ hψ hφ0 hψ0 q
      obtain ⟨Mφ, hMφ0, hMφ⟩ := hbdd_supp φ hφ hφ0
      obtain ⟨Mψ, hMψ0, hMψ⟩ := hbdd_supp ψ hψ hψ0
      obtain ⟨Mφ', hMφ'0, hMφ'⟩ := hbdd_supp (deriv φ) (contDiff_deriv_1d hφ) (hsupp_deriv φ hφ hφ0)
      obtain ⟨Mψ', hMψ'0, hMψ'⟩ := hbdd_supp (deriv ψ) (contDiff_deriv_1d hψ) (hsupp_deriv ψ hψ hψ0)
      let F' : (ℝ × ℝ) → (ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] ℝ := fun r p =>
        (deriv φ (r.1 - p.1) * ψ (r.2 - p.2) * g p) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (φ (r.1 - p.1) * deriv ψ (r.2 - p.2) * g p) • ContinuousLinearMap.snd ℝ ℝ ℝ
      have hF'_has : ∀ p : ℝ × ℝ, ∀ r : ℝ × ℝ,
          HasFDerivAt (fun s : ℝ × ℝ => φ (s.1 - p.1) * ψ (s.2 - p.2) * g p) (F' r p) r := fun p r => by
        have hd1 : HasFDerivAt (fun s : ℝ × ℝ => φ (s.1 - p.1))
            (deriv φ (r.1 - p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ) r := by
          have hsub : HasFDerivAt (fun s : ℝ × ℝ => s.1 - p.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) r := by
            have h := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.sub (hasFDerivAt_const p.1 r)
            rwa [sub_zero] at h
          exact ((hφ.differentiable (by simp) (r.1 - p.1)).hasDerivAt).comp_hasFDerivAt r hsub
        have hd2 : HasFDerivAt (fun s : ℝ × ℝ => ψ (s.2 - p.2))
            (deriv ψ (r.2 - p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) r := by
          have hsub : HasFDerivAt (fun s : ℝ × ℝ => s.2 - p.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) r := by
            have h := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.sub (hasFDerivAt_const p.2 r)
            rwa [sub_zero] at h
          exact ((hψ.differentiable (by simp) (r.2 - p.2)).hasDerivAt).comp_hasFDerivAt r hsub
        have hmul := (hd1.mul hd2).mul_const (g p)
        have hEqF : g p • (φ (r.1 - p.1) • (deriv ψ (r.2 - p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) +
            ψ (r.2 - p.2) • (deriv φ (r.1 - p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ)) = F' r p := by
          ext <;> simp [F'] <;> ring
        rwa [hEqF] at hmul
      have hF'_bd : ∀ p : ℝ × ℝ, ∀ r : ℝ × ℝ, ‖F' r p‖ ≤ (Mφ' * Mψ + Mφ * Mψ') * ‖g p‖ := fun p r => by
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul,
          ← Real.norm_eq_abs (g p)]
        have hfst : ‖ContinuousLinearMap.fst ℝ ℝ ℝ‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
          simp [Prod.norm_def]
        have hsnd : ‖ContinuousLinearMap.snd ℝ ℝ ℝ‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
          simp [Prod.norm_def]
        have h1 : |deriv φ (r.1 - p.1)| * |ψ (r.2 - p.2)| * ‖g p‖ * ‖ContinuousLinearMap.fst ℝ ℝ ℝ‖ ≤
            Mφ' * Mψ * ‖g p‖ := by
          calc |deriv φ (r.1 - p.1)| * |ψ (r.2 - p.2)| * ‖g p‖ * ‖ContinuousLinearMap.fst ℝ ℝ ℝ‖
              ≤ |deriv φ (r.1 - p.1)| * |ψ (r.2 - p.2)| * ‖g p‖ * 1 :=
                mul_le_mul_of_nonneg_left hfst (by positivity)
            _ = |deriv φ (r.1 - p.1)| * |ψ (r.2 - p.2)| * ‖g p‖ := mul_one _
            _ ≤ (Mφ' * Mψ) * ‖g p‖ := mul_le_mul_of_nonneg_right
                (mul_le_mul (hMφ' _) (hMψ _) (abs_nonneg _) hMφ'0) (norm_nonneg _)
        have h2 : |φ (r.1 - p.1)| * |deriv ψ (r.2 - p.2)| * ‖g p‖ * ‖ContinuousLinearMap.snd ℝ ℝ ℝ‖ ≤
            Mφ * Mψ' * ‖g p‖ := by
          calc |φ (r.1 - p.1)| * |deriv ψ (r.2 - p.2)| * ‖g p‖ * ‖ContinuousLinearMap.snd ℝ ℝ ℝ‖
              ≤ |φ (r.1 - p.1)| * |deriv ψ (r.2 - p.2)| * ‖g p‖ * 1 :=
                mul_le_mul_of_nonneg_left hsnd (by positivity)
            _ = |φ (r.1 - p.1)| * |deriv ψ (r.2 - p.2)| * ‖g p‖ := mul_one _
            _ ≤ (Mφ * Mψ') * ‖g p‖ := mul_le_mul_of_nonneg_right
                (mul_le_mul (hMφ _) (hMψ' _) (abs_nonneg _) hMφ0) (norm_nonneg _)
        linarith
      have hint_term : ∀ (η₁ η₂ : ℝ → ℝ), ContDiff ℝ ∞ η₁ → ContDiff ℝ ∞ η₂ →
          (∀ t, ε ≤ |t| → η₁ t = 0) → (∀ t, ε ≤ |t| → η₂ t = 0) →
          ∀ r : ℝ × ℝ, Integrable (fun p => η₁ (r.1 - p.1) * η₂ (r.2 - p.2) * g p) μB := fun η₁ η₂ h1 h2 h10 h20 r => by
        obtain ⟨M1, hM10, hM1⟩ := hbdd_supp η₁ h1 h10
        obtain ⟨M2, hM20, hM2⟩ := hbdd_supp η₂ h2 h20
        have hc : Continuous (fun p : ℝ × ℝ => η₁ (r.1 - p.1) * η₂ (r.2 - p.2)) :=
          (h1.continuous.comp (continuous_const.sub continuous_fst)).mul
            (h2.continuous.comp (continuous_const.sub continuous_snd))
        refine (hint_B.norm.const_mul (M1 * M2)).mono' (hc.aestronglyMeasurable.mul hint_B.aestronglyMeasurable) ?_
        filter_upwards with p
        rw [Real.norm_eq_abs, abs_mul, abs_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (mul_le_mul (hM1 _) (hM2 _) (abs_nonneg _) hM10) (abs_nonneg _)
      have hint1 := hint_term (deriv φ) ψ (contDiff_deriv_1d hφ) hψ (hsupp_deriv φ hφ hφ0) hψ0 q
      have hint2 := hint_term φ (deriv ψ) hφ (contDiff_deriv_1d hψ) hφ0 (hsupp_deriv ψ hψ hψ0) q
      have hF'_meas : AEStronglyMeasurable (F' q) μB :=
        (hint1.aestronglyMeasurable.smul_const _).add (hint2.aestronglyMeasurable.smul_const _)
      have hmain := hasFDerivAt_integral_of_dominated_of_fderiv_le (s := univ) Filter.univ_mem
        (Eventually.of_forall fun r => (hint_term φ ψ hφ hψ hφ0 hψ0 r).aestronglyMeasurable)
        (hint_term φ ψ hφ hψ hφ0 hψ0 q) hF'_meas
        (Eventually.of_forall fun p r _ => hF'_bd p r) (hint_B.norm.const_mul _)
        (Eventually.of_forall fun p r _ => hF'_has p r)
      have hint_eq : (∫ p, F' q p ∂μB) =
          (∫ p, deriv φ (q.1 - p.1) * ψ (q.2 - p.2) * g p ∂μB) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (∫ p, φ (q.1 - p.1) * deriv ψ (q.2 - p.2) * g p ∂μB) • ContinuousLinearMap.snd ℝ ℝ ℝ := by
        dsimp only [F']
        rw [integral_add (hint1.smul_const _) (hint2.smul_const _),
          integral_smul_const, integral_smul_const]
      rwa [hint_eq] at hmain
    -- Now prove `∀ n, ContDiff ℝ n F` by induction on `n`!
    have hcd_all : ∀ n : ℕ, ∀ (φ ψ : ℝ → ℝ),
        ContDiff ℝ ∞ φ → ContDiff ℝ ∞ ψ →
        (∀ t, ε ≤ |t| → φ t = 0) → (∀ t, ε ≤ |t| → ψ t = 0) →
        ContDiff ℝ (n : ℕ) (fun q : ℝ × ℝ => ∫ p, φ (q.1 - p.1) * ψ (q.2 - p.2) * g p ∂μB) := by
      intro n
      induction n with
      | zero =>
        intro φ ψ hφ hψ hφ0 hψ0
        rw [Nat.cast_zero, contDiff_zero]
        exact Differentiable.continuous fun q => (hfderiv_box φ ψ hφ hψ hφ0 hψ0 q).differentiableAt
      | succ n ih =>
        intro φ ψ hφ hψ hφ0 hψ0
        rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
        refine ⟨fun q => (hfderiv_box φ ψ hφ hψ hφ0 hψ0 q).differentiableAt, by simp, ?_⟩
        have hfderiv_eq : fderiv ℝ (fun q : ℝ × ℝ => ∫ p, φ (q.1 - p.1) * ψ (q.2 - p.2) * g p ∂μB) =
            fun q => (∫ p, deriv φ (q.1 - p.1) * ψ (q.2 - p.2) * g p ∂μB) • ContinuousLinearMap.fst ℝ ℝ ℝ +
              (∫ p, φ (q.1 - p.1) * deriv ψ (q.2 - p.2) * g p ∂μB) • ContinuousLinearMap.snd ℝ ℝ ℝ :=
          funext fun q => (hfderiv_box φ ψ hφ hψ hφ0 hψ0 q).fderiv
        rw [hfderiv_eq]
        exact ((ih (deriv φ) ψ (contDiff_deriv_1d hφ) hψ (hsupp_deriv φ hφ hφ0) hψ0).smul contDiff_const).add
          ((ih φ (deriv ψ) hφ (contDiff_deriv_1d hψ) hφ0 (hsupp_deriv ψ hψ hψ0)).smul contDiff_const)
    refine ⟨fun n => hcd_all n φ ψ hφ hψ hφ0 hψ0, fun q => ?_, fun q => ?_⟩
    · have hl : HasDerivAt (fun x : ℝ => (x, q.2)) ((1 : ℝ), (0 : ℝ)) q.1 :=
        (hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2)
      have hcomp := HasFDerivAt.comp_hasDerivAt q.1 (hfderiv_box φ ψ hφ hψ hφ0 hψ0 q) hl
      simpa [Function.comp_def] using hcomp.deriv
    · have hl : HasDerivAt (fun y : ℝ => (q.1, y)) ((0 : ℝ), (1 : ℝ)) q.2 :=
        (hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2)
      have hcomp := HasFDerivAt.comp_hasDerivAt q.2 (hfderiv_box φ ψ hφ hψ hφ0 hψ0 q) hl
      simpa [Function.comp_def] using hcomp.deriv
  -- Combine local `ContDiff` on open strip `Ioo (x₀ - 1) (x₀ + 1) ×ˢ univ` to global `ContDiff ℝ ∞`!
  have hcd_inf : ContDiff ℝ ∞ (moll2D lo hi ε g) := by
    rw [contDiff_infty]
    intro n
    rw [contDiff_iff_contDiffAt]
    intro q₀
    have hbox := hbox_cd (q₀.1 - 1) (q₀.1 + 1) (bumpEps ε) (bumpEps ε)
      (bumpEps_contDiff ε) (bumpEps_contDiff ε) (fun t ht => bumpEps_eq_zero hε ht)
      (fun t ht => bumpEps_eq_zero hε ht)
    have hev : moll2D lo hi ε g =ᶠ[nhds q₀]
        fun q => ∫ p in Icc (q₀.1 - 1 - ε) (q₀.1 + 1 + ε) ×ˢ symE lo hi,
          bumpEps ε (q.1 - p.1) * bumpEps ε (q.2 - p.2) * g p := by
      filter_upwards [(isOpen_Ioo.preimage continuous_fst).mem_nhds
        (show q₀.1 ∈ Ioo (q₀.1 - 1) (q₀.1 + 1) by constructor <;> linarith)] with q hq
      exact moll2D_eq_box_integral hN hlo hε hper hint ⟨hq.1.le, hq.2.le⟩
    exact ((hbox.1 n).contDiffAt).congr_of_eventuallyEq hev
  -- Now prove the `dxyRaw i j` formula by induction on `i` and `j` on the fixed box around `q₀`!
  refine ⟨hcd_inf, fun i j q₀ => ?_⟩
  let B := Icc (q₀.1 - 1 - ε) (q₀.1 + 1 + ε) ×ˢ symE lo hi
  have hev_box : ∀ q : ℝ × ℝ, q.1 ∈ Ioo (q₀.1 - 1) (q₀.1 + 1) →
      moll2D lo hi ε g q = ∫ p in B, bumpEps ε (q.1 - p.1) * bumpEps ε (q.2 - p.2) * g p :=
    fun q hq => moll2D_eq_box_integral hN hlo hε hper hint ⟨hq.1.le, hq.2.le⟩
  have hiter_supp : ∀ (k : ℕ) (t : ℝ), ε ≤ |t| → iteratedDeriv k (bumpEps ε) t = 0 := fun k => by
    induction k with
    | zero => intro t ht; rw [iteratedDeriv_zero]; exact bumpEps_eq_zero hε ht
    | succ k ih =>
      intro t ht
      rw [iteratedDeriv_succ]
      have hgt : ∀ u : ℝ, ε < |u| → deriv (iteratedDeriv k (bumpEps ε)) u = 0 := fun u hu => by
        have hev : iteratedDeriv k (bumpEps ε) =ᶠ[nhds u] 0 := by
          filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hu] with v hv
          exact ih v hv.le
        rw [hev.deriv_eq]; simp
      by_cases hs : ε < |t|
      · exact hgt t hs
      · have heq : |t| = ε := le_antisymm (not_lt.1 hs) ht
        have hcont : Continuous (deriv (iteratedDeriv k (bumpEps ε))) :=
          (contDiff_deriv_1d (contDiff_iteratedDeriv_1d k (bumpEps_contDiff ε))).continuous
        have hseq : ∀ n : ℕ, ε < |t + (if 0 ≤ t then (1 : ℝ) / (n + 1) else -((1 : ℝ) / (n + 1)))| := fun n => by
          have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
          split_ifs with h0
          · rw [abs_of_nonneg (by linarith), ← abs_of_nonneg h0, heq]; linarith
          · push Not at h0
            rw [abs_of_neg (by linarith), ← neg_neg t, ← abs_of_neg h0]; linarith
        have htend_pt : Tendsto (fun n : ℕ => t + (if 0 ≤ t then (1 : ℝ) / (n + 1) else -((1 : ℝ) / (n + 1))))
            atTop (nhds t) := by
          have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (nhds 0) :=
            tendsto_one_div_add_atTop_nhds_zero_nat
          split_ifs
          · simpa using tendsto_const_nhds.add h0
          · simpa using tendsto_const_nhds.add h0.neg
        have hval := (hcont.tendsto t).comp htend_pt
        have hzero : (fun n : ℕ => deriv (iteratedDeriv k (bumpEps ε))
            (t + (if 0 ≤ t then (1 : ℝ) / (n + 1) else -((1 : ℝ) / (n + 1))))) = fun _ => 0 :=
          funext fun n => hgt _ (hseq n)
        have hval' : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (nhds (deriv (iteratedDeriv k (bumpEps ε)) t)) := by
          simpa only [Function.comp_def, hzero] using hval
        exact tendsto_nhds_unique hval' tendsto_const_nhds
  -- Induct on `j` then `i` to prove the formula for ALL `q` with `q.1 ∈ Ioo (q₀.1 - 1) (q₀.1 + 1)`
  have hall : ∀ (i j : ℕ) (q : ℝ × ℝ), q.1 ∈ Ioo (q₀.1 - 1) (q₀.1 + 1) →
      dxyRaw i j (moll2D lo hi ε g) q =
        ∫ p in B, iteratedDeriv i (bumpEps ε) (q.1 - p.1) *
          iteratedDeriv j (bumpEps ε) (q.2 - p.2) * g p := by
    intro i j
    induction j with
    | zero =>
      induction i with
      | zero =>
        intro q hq
        simp only [dxyRaw_zero_zero, iteratedDeriv_zero]
        exact hev_box q hq
      | succ i ih =>
        intro q hq
        rw [dxyRaw_eq_deriv_x i 0 hcd_inf q]
        have hev : (fun x => dxyRaw i 0 (moll2D lo hi ε g) (x, q.2)) =ᶠ[nhds q.1]
            fun x => ∫ p in B, iteratedDeriv i (bumpEps ε) (x - p.1) *
              iteratedDeriv 0 (bumpEps ε) (q.2 - p.2) * g p := by
          filter_upwards [isOpen_Ioo.mem_nhds hq] with x hx
          exact ih (x, q.2) hx
        rw [hev.deriv_eq]
        have hb := (hbox_cd (q₀.1 - 1) (q₀.1 + 1)
          (iteratedDeriv i (bumpEps ε)) (iteratedDeriv 0 (bumpEps ε))
          (contDiff_iteratedDeriv_1d i (bumpEps_contDiff ε))
          (contDiff_iteratedDeriv_1d 0 (bumpEps_contDiff ε))
          (hiter_supp i) (hiter_supp 0)).2.1 q
        rw [hb]; simp_rw [iteratedDeriv_succ]; rfl
    | succ j ih =>
      intro q hq
      rw [dxyRaw_eq_deriv_y i j hcd_inf q]
      have hev : (fun y => dxyRaw i j (moll2D lo hi ε g) (q.1, y)) =
          fun y => ∫ p in B, iteratedDeriv i (bumpEps ε) (q.1 - p.1) *
            iteratedDeriv j (bumpEps ε) (y - p.2) * g p :=
        funext fun y => ih (q.1, y) hq
      rw [hev]
      have hb := (hbox_cd (q₀.1 - 1) (q₀.1 + 1)
        (iteratedDeriv i (bumpEps ε)) (iteratedDeriv j (bumpEps ε))
        (contDiff_iteratedDeriv_1d i (bumpEps_contDiff ε))
        (contDiff_iteratedDeriv_1d j (bumpEps_contDiff ε))
        (hiter_supp i) (hiter_supp j)).2.2 q
      rw [hb]; simp_rw [iteratedDeriv_succ]; rfl
  exact hall i j q₀ ⟨by linarith, by linarith⟩

/-- Weak-derivative commutation for `moll2D`: if `HasWeakDxy N lo hi a b g w`, `1 ≤ N`,
`0 < ε < min (δ / 2) (π / 2)`, and `lo + δ ≤ |q.2| ≤ hi - δ`, then
`dxyRaw a b (moll2D lo hi ε g) q = moll2D lo hi ε (perExt N w) q`! -/
theorem dxyRaw_moll2D_eq_of_hasWeakDxy {N lo hi δ ε : ℝ} (hN : 1 ≤ N) (hlo : 0 < lo)
    (_hδ : 0 < δ) (hε : 0 < ε) (hε1 : ε < δ / 2) (hε2 : ε < π / 2)
    {a b : ℕ} {g : ℝ × ℝ → ℝ} {w : Lp ℝ 2 (cylMeas N lo hi)}
    (hper : PerXRaw N g)
    (hint : IntegrableOn g (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi) volume)
    (hw : HasWeakDxy N lo hi a b g w)
    {q : ℝ × ℝ} (hq : lo + δ ≤ |q.2| ∧ |q.2| ≤ hi - δ) :
    dxyRaw a b (moll2D lo hi ε g) q = moll2D lo hi ε (perExt N (w : ℝ × ℝ → ℝ)) q := by
  have hNpos : 0 < N := by linarith
  have hL : 0 < 2 * π * N := by positivity
  have h2ε_lt : 2 * ε < 2 * π * N := by nlinarith [pi_pos]
  -- Define the `2πN`-periodic bump kernel `κ_q(p) = (∑'_{k:ℤ} bumpEps ε (q.1 - p.1 + k * 2πN)) * bumpEps ε (q.2 - p.2)`
  let perBumpX : ℝ → ℝ := fun x => ∑' k : ℤ, bumpEps ε (q.1 - x + (k : ℝ) * (2 * π * N))
  let κ : ℝ × ℝ → ℝ := fun p => perBumpX p.1 * bumpEps ε (q.2 - p.2)
  -- Locally near every `x₀`, at most ONE `k : ℤ` contributes!
  have hlocal_k : ∀ x₀ : ℝ, ∃ k₀ : ℤ, ∀ᶠ x in nhds x₀,
      perBumpX x = bumpEps ε (q.1 - x + (k₀ : ℝ) * (2 * π * N)) := fun x₀ => by
    let k₀ : ℤ := round ((x₀ - q.1) / (2 * π * N))
    refine ⟨k₀, ?_⟩
    filter_upwards [Metric.ball_mem_nhds x₀ (show 0 < π * N - ε by nlinarith [pi_pos])] with x hx
    rw [Metric.mem_ball, Real.dist_eq] at hx
    have hzero : ∀ k : ℤ, k ≠ k₀ → bumpEps ε (q.1 - x + (k : ℝ) * (2 * π * N)) = 0 := fun k hk => by
      apply bumpEps_eq_zero hε
      have hround : |(x₀ - q.1) / (2 * π * N) - (k₀ : ℝ)| ≤ 1 / 2 := abs_sub_round _
      have hdist_k : (1 : ℝ) ≤ |(k : ℝ) - (k₀ : ℝ)| := by
        have hne : k - k₀ ≠ 0 := sub_ne_zero.2 hk
        have h1 : (1 : ℤ) ≤ |k - k₀| := Int.one_le_abs hne
        exact_mod_cast h1
      have hmul : 2 * π * N ≤ |(k : ℝ) - (k₀ : ℝ)| * (2 * π * N) := by nlinarith
      have htri : |(k : ℝ) - (k₀ : ℝ)| * (2 * π * N) ≤
          |q.1 - x + (k : ℝ) * (2 * π * N)| + |x - x₀| + |x₀ - q.1 - (k₀ : ℝ) * (2 * π * N)| := by
        have hid : ((k : ℝ) - (k₀ : ℝ)) * (2 * π * N) =
            (q.1 - x + (k : ℝ) * (2 * π * N)) + (x - x₀) + (x₀ - q.1 - (k₀ : ℝ) * (2 * π * N)) := by ring
        calc |(k : ℝ) - (k₀ : ℝ)| * (2 * π * N)
            = |((k : ℝ) - (k₀ : ℝ)) * (2 * π * N)| := by rw [abs_mul, abs_of_pos hL]
          _ = |(q.1 - x + (k : ℝ) * (2 * π * N)) + (x - x₀) + (x₀ - q.1 - (k₀ : ℝ) * (2 * π * N))| := by rw [hid]
          _ ≤ |q.1 - x + (k : ℝ) * (2 * π * N)| + |x - x₀| + |x₀ - q.1 - (k₀ : ℝ) * (2 * π * N)| := by
              linarith [abs_add_le (q.1 - x + (k : ℝ) * (2 * π * N) + (x - x₀)) (x₀ - q.1 - (k₀ : ℝ) * (2 * π * N)),
                abs_add_le (q.1 - x + (k : ℝ) * (2 * π * N)) (x - x₀)]
      have hmid : |x₀ - q.1 - (k₀ : ℝ) * (2 * π * N)| ≤ π * N := by
        have hid : x₀ - q.1 - (k₀ : ℝ) * (2 * π * N) =
            ((x₀ - q.1) / (2 * π * N) - (k₀ : ℝ)) * (2 * π * N) := by field_simp
        rw [hid, abs_mul, abs_of_pos hL]; nlinarith
      linarith
    exact tsum_eq_single k₀ hzero
  -- `perBumpX` is `C^∞` and `2πN`-periodic, so `κ` is `IsCylTest N lo hi`!
  have hperBumpX_cd : ContDiff ℝ ∞ perBumpX := by
    rw [contDiff_infty]
    intro n; rw [contDiff_iff_contDiffAt]; intro x₀
    obtain ⟨k₀, hev⟩ := hlocal_k x₀
    exact ((((bumpEps_contDiff ε).of_le (by simp)).comp
      ((contDiff_const.sub contDiff_id).add contDiff_const)).contDiffAt).congr_of_eventuallyEq hev
  have hperBumpX_per : ∀ x : ℝ, perBumpX (x + 2 * π * N) = perBumpX x := fun x => by
    dsimp only [perBumpX]
    have hshift : (fun k : ℤ => bumpEps ε (q.1 - (x + 2 * π * N) + (k : ℝ) * (2 * π * N))) =
        fun k : ℤ => bumpEps ε (q.1 - x + ((k - 1 : ℤ) : ℝ) * (2 * π * N)) := funext fun k => by
      congr 1; push_cast; ring
    rw [hshift]
    exact Equiv.tsum_eq (Equiv.subRight (1 : ℤ))
      (fun k : ℤ => bumpEps ε (q.1 - x + (k : ℝ) * (2 * π * N)))
  have hκ_test : IsCylTest N lo hi κ := by
    refine ⟨(hperBumpX_cd.comp contDiff_fst).mul
        ((bumpEps_contDiff ε).comp (contDiff_const.sub contDiff_snd)),
      fun p => by dsimp only [κ]; rw [hperBumpX_per p.1],
      ⟨δ / 2, by linarith, fun p hp => ?_⟩⟩
    dsimp only [κ]
    have hge : ε ≤ |q.2 - p.2| := by
      have htri : abs (|q.2| - |p.2|) ≤ |q.2 - p.2| := abs_abs_sub_abs_le_abs_sub q.2 p.2
      rcases hp with h1 | h2
      · have : δ / 2 ≤ |q.2| - |p.2| := by linarith [hq.1]
        linarith [(le_abs_self (|q.2| - |p.2|)).trans htri]
      · have : δ / 2 ≤ |p.2| - |q.2| := by linarith [hq.2]
        have : |p.2| - |q.2| ≤ abs (|q.2| - |p.2|) := by rw [abs_sub_comm]; exact le_abs_self _
        linarith
    rw [bumpEps_eq_zero hε hge, mul_zero]
  -- Compute `dxyRaw a b κ p` explicitly via local single-term representation!
  have hiter_sub : ∀ (m : ℕ) (η : ℝ → ℝ) (c t : ℝ), ContDiff ℝ ∞ η →
      iteratedDeriv m (fun u => η (c - u)) t = (-1 : ℝ) ^ m * iteratedDeriv m η (c - t) := fun m η c => by
    induction m with
    | zero => intro t _; simp
    | succ m ih =>
      intro t hη
      rw [iteratedDeriv_succ, show iteratedDeriv m (fun u => η (c - u)) =
          fun u => (-1 : ℝ) ^ m * iteratedDeriv m η (c - u) from funext fun u => ih u hη]
      have hd : HasDerivAt (fun u => (-1 : ℝ) ^ m * iteratedDeriv m η (c - u))
          ((-1 : ℝ) ^ m * (deriv (iteratedDeriv m η) (c - t) * (-1))) t := by
        have h1 := ((contDiff_iteratedDeriv_1d m hη).differentiable (by simp) (c - t)).hasDerivAt
        have h2 : HasDerivAt (fun u : ℝ => c - u) (-1) t := by
          simpa using (hasDerivAt_id t).const_sub c
        exact (h1.comp t h2).const_mul ((-1 : ℝ) ^ m)
      rw [hd.deriv, ← iteratedDeriv_succ, pow_succ]; ring
  have hdxy_κ : ∀ p : ℝ × ℝ, dxyRaw a b κ p =
      (-1 : ℝ) ^ (a + b) *
        (∑' k : ℤ, iteratedDeriv a (bumpEps ε) (q.1 - p.1 + (k : ℝ) * (2 * π * N))) *
        iteratedDeriv b (bumpEps ε) (q.2 - p.2) := fun p => by
    dsimp only [κ]
    have hψ_cd : ContDiff ℝ ∞ (fun y : ℝ => bumpEps ε (q.2 - y)) :=
      (bumpEps_contDiff ε).comp (contDiff_const.sub contDiff_id)
    rw [dxyRaw_sep_mul a b hperBumpX_cd hψ_cd p]
    have hy := hiter_sub b (bumpEps ε) q.2 p.2 (bumpEps_contDiff ε)
    obtain ⟨k₀, hev⟩ := hlocal_k p.1
    have hx_eq : iteratedDeriv a perBumpX p.1 =
        (-1 : ℝ) ^ a * iteratedDeriv a (bumpEps ε) (q.1 - p.1 + (k₀ : ℝ) * (2 * π * N)) := by
      have h1 : iteratedDeriv a perBumpX p.1 =
          iteratedDeriv a (fun x => bumpEps ε ((q.1 + (k₀ : ℝ) * (2 * π * N)) - x)) p.1 := by
        have hev' : perBumpX =ᶠ[nhds p.1] fun x => bumpEps ε ((q.1 + (k₀ : ℝ) * (2 * π * N)) - x) := by
          filter_upwards [hev] with x hx; rw [hx]; congr 1; ring
        exact hev'.iteratedDeriv_eq a
      rw [h1, hiter_sub a (bumpEps ε) (q.1 + (k₀ : ℝ) * (2 * π * N)) p.1 (bumpEps_contDiff ε)]
      congr 2; ring
    have htsum_eq : (∑' k : ℤ, iteratedDeriv a (bumpEps ε) (q.1 - p.1 + (k : ℝ) * (2 * π * N))) =
        iteratedDeriv a (bumpEps ε) (q.1 - p.1 + (k₀ : ℝ) * (2 * π * N)) := by
      refine tsum_eq_single k₀ fun k hk => ?_
      have h0 : ∀ᶠ x in nhds p.1, bumpEps ε (q.1 - x + (k : ℝ) * (2 * π * N)) = 0 := by
        -- Same distance bound on a neighborhood of `p.1`
        have hround : |(p.1 - q.1) / (2 * π * N) - (round ((p.1 - q.1) / (2 * π * N)) : ℝ)| ≤ 1 / 2 :=
          abs_sub_round _
        -- Wait: we only know `hev` gives `perBumpX x = bumpEps ε (q.1 - x + k₀ * 2πN)` near `p.1`,
        -- which implies `bumpEps ε (q.1 - x + k * 2πN) = 0` near `p.1` since `bumpEps ≥ 0`!
        filter_upwards [hev] with x hx
        have hsum_pos : ∀ m : ℤ, 0 ≤ bumpEps ε (q.1 - x + (m : ℝ) * (2 * π * N)) := fun _ => bumpEps_nonneg hε _
        have hfin : (Function.support fun m : ℤ => bumpEps ε (q.1 - x + (m : ℝ) * (2 * π * N))).Finite := by
          refine Set.Finite.subset (s := (Finset.Icc (⌊(x - q.1 - ε) / (2 * π * N)⌋ - 1)
            (⌈(x - q.1 + ε) / (2 * π * N)⌉ + 1) : Finset ℤ)) (Finset.finite_toSet _) fun m hm => ?_
          rw [Function.mem_support] at hm
          have hlt : |q.1 - x + (m : ℝ) * (2 * π * N)| < ε := by
            by_contra hge; push Not at hge; exact hm (bumpEps_eq_zero hε hge)
          have hab := abs_lt.1 hlt
          rw [Finset.mem_coe, Finset.mem_Icc]
          have h1 : (x - q.1 - ε) / (2 * π * N) < (m : ℝ) := (div_lt_iff₀ hL).2 (by linarith)
          have h2 : (m : ℝ) < (x - q.1 + ε) / (2 * π * N) := (lt_div_iff₀ hL).2 (by linarith)
          have hi1 : ⌊(x - q.1 - ε) / (2 * π * N)⌋ ≤ m := Int.floor_le_iff.2 (by linarith)
          have hi2 : m ≤ ⌈(x - q.1 + ε) / (2 * π * N)⌉ := Int.le_ceil_iff.2 (by linarith)
          omega
        have hsm : Summable fun m : ℤ => bumpEps ε (q.1 - x + (m : ℝ) * (2 * π * N)) :=
          summable_of_ne_finset_zero (s := hfin.toFinset) fun m hm => by
            by_contra hne; exact hm (hfin.mem_toFinset.2 hne)
        have hle : bumpEps ε (q.1 - x + (k₀ : ℝ) * (2 * π * N)) + bumpEps ε (q.1 - x + (k : ℝ) * (2 * π * N)) ≤
            perBumpX x := by
          have hpair : ∑ m ∈ ({k₀, k} : Finset ℤ), bumpEps ε (q.1 - x + (m : ℝ) * (2 * π * N)) ≤
              ∑' m : ℤ, bumpEps ε (q.1 - x + (m : ℝ) * (2 * π * N)) :=
            hsm.sum_le_tsum {k₀, k} fun m _ => hsum_pos m
          rw [Finset.sum_pair hk.symm] at hpair; exact hpair
        linarith [hsum_pos k]
      have hderiv0 : iteratedDeriv a (fun x => bumpEps ε ((q.1 + (k : ℝ) * (2 * π * N)) - x)) p.1 = 0 := by
        have h0' : (fun x => bumpEps ε ((q.1 + (k : ℝ) * (2 * π * N)) - x)) =ᶠ[nhds p.1] 0 := by
          filter_upwards [h0] with x hx; rw [show q.1 + (k : ℝ) * (2 * π * N) - x = q.1 - x + (k : ℝ) * (2 * π * N) by ring]; exact hx
        rw [h0'.iteratedDeriv_eq a]; simp
      rw [hiter_sub a (bumpEps ε) (q.1 + (k : ℝ) * (2 * π * N)) p.1 (bumpEps_contDiff ε)] at hderiv0
      have hne : (-1 : ℝ) ^ a ≠ 0 := pow_ne_zero a (by norm_num)
      have hval0 := (mul_eq_zero.1 hderiv0).resolve_left hne
      rwa [show q.1 + (k : ℝ) * (2 * π * N) - p.1 = q.1 - p.1 + (k : ℝ) * (2 * π * N) by ring] at hval0
    rw [hx_eq, hy, htsum_eq, pow_add]; ring
  -- Helper: folding a `2πN`-periodic function `u` against a periodized kernel `∑' k, η (q.1 - x + k * 2πN)`
  -- over `Ioc 0 (2πN)` equals integrating `u(x) * η (q.1 - x)` over `Icc (q.1 - 1 - ε) (q.1 + 1 + ε)`!
  have hfold : ∀ (u : ℝ × ℝ → ℝ) (ηx ηy : ℝ → ℝ),
      PerXRaw N u → IntegrableOn u (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi) volume →
      ContDiff ℝ ∞ ηx → ContDiff ℝ ∞ ηy →
      (∀ t, ε ≤ |t| → ηx t = 0) → (∀ t, ε ≤ |t| → ηy t = 0) →
      (∫ p, u p * ((∑' k : ℤ, ηx (q.1 - p.1 + (k : ℝ) * (2 * π * N))) * ηy (q.2 - p.2)) ∂(cylMeas N lo hi)) =
      ∫ p in Icc (q.1 - 1 - ε) (q.1 + 1 + ε) ×ˢ symE lo hi, ηx (q.1 - p.1) * ηy (q.2 - p.2) * u p := by
    intro u ηx ηy hu_per hu_int hηx hηy hηx0 hηy0
    -- For every `p.1`, only finitely many `k : ℤ` have `q.1 - p.1 + k * 2πN ∈ (-ε, ε)`.
    -- In fact, on `Ioc 0 (2πN)`, `k` lies in a fixed finite interval `Finset.Icc K₁ K₂`!
    let K₁ : ℤ := ⌊(-q.1 - ε) / (2 * π * N)⌋ - 1
    let K₂ : ℤ := ⌈(2 * π * N - q.1 + ε) / (2 * π * N)⌉ + 1
    have hfin_k : ∀ x ∈ Ioc (0 : ℝ) (2 * π * N),
        (∑' k : ℤ, ηx (q.1 - x + (k : ℝ) * (2 * π * N))) =
          ∑ k ∈ Finset.Icc K₁ K₂, ηx (q.1 - x + (k : ℝ) * (2 * π * N)) := fun x hx => by
      refine tsum_eq_sum fun k hk => ?_
      apply hηx0
      by_contra hlt; push Not at hlt
      have hab := abs_lt.1 hlt
      apply hk; rw [Finset.mem_Icc]
      have h1 : (-q.1 - ε) / (2 * π * N) < (k : ℝ) := (div_lt_iff₀ hL).2 (by linarith [hx.1])
      have h2 : (k : ℝ) < (2 * π * N - q.1 + ε) / (2 * π * N) := (lt_div_iff₀ hL).2 (by linarith [hx.2])
      have hi1 : ⌊(-q.1 - ε) / (2 * π * N)⌋ ≤ k := Int.floor_le_iff.2 (by linarith)
      have hi2 : k ≤ ⌈(2 * π * N - q.1 + ε) / (2 * π * N)⌉ := Int.le_ceil_iff.2 (by linarith)
      omega
    have hmeas_eq : cylMeas N lo hi = volume.restrict (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi) := by
      rw [cylMeas, Measure.prod_restrict, Measure.volume_eq_prod]
    rw [hmeas_eq]
    have hcongr : (∫ p in Ioc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi,
          u p * ((∑' k : ℤ, ηx (q.1 - p.1 + (k : ℝ) * (2 * π * N))) * ηy (q.2 - p.2))) =
        ∫ p in Ioc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi,
          ∑ k ∈ Finset.Icc K₁ K₂, ηx (q.1 - p.1 + (k : ℝ) * (2 * π * N)) * ηy (q.2 - p.2) * u p := by
      refine setIntegral_congr_fun (measurableSet_Ioc.prod (measurableSet_symE hlo)) fun p hp => ?_
      rw [hfin_k p.1 hp.1, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hcongr]
    -- Each summand is integrable on `Ioc 0 (2πN) ×ˢ symE lo hi`
    have hbdd_η : ∀ (η : ℝ → ℝ), ContDiff ℝ ∞ η → (∀ t, ε ≤ |t| → η t = 0) → ∃ M ≥ 0, ∀ t, |η t| ≤ M :=
      fun η hη hη0 => by
        obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (-ε) ε) hη.continuous.continuousOn
        refine ⟨max M 0, le_max_right _ _, fun t => ?_⟩
        by_cases ht : |t| ≤ ε
        · have := (hM t (abs_le.1 ht)).trans (le_max_left M 0); rwa [Real.norm_eq_abs] at this
        · push Not at ht; rw [hη0 t ht.le, abs_zero]; exact le_max_right _ _
    obtain ⟨Mx, hMx0, hMx⟩ := hbdd_η ηx hηx hηx0
    obtain ⟨My, hMy0, hMy⟩ := hbdd_η ηy hηy hηy0
    have hint_k : ∀ k : ℤ, IntegrableOn (fun p : ℝ × ℝ =>
        ηx (q.1 - p.1 + (k : ℝ) * (2 * π * N)) * ηy (q.2 - p.2) * u p)
        (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi) volume := fun k => by
      have hc : Continuous (fun p : ℝ × ℝ => ηx (q.1 - p.1 + (k : ℝ) * (2 * π * N)) * ηy (q.2 - p.2)) :=
        (hηx.continuous.comp ((continuous_const.sub continuous_fst).add continuous_const)).mul
          (hηy.continuous.comp (continuous_const.sub continuous_snd))
      refine (hu_int.norm.const_mul (Mx * My)).mono' (hc.aestronglyMeasurable.mul hu_int.aestronglyMeasurable) ?_
      filter_upwards with p
      rw [Real.norm_eq_abs, abs_mul, abs_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (mul_le_mul (hMx _) (hMy _) (abs_nonneg _) hMx0) (abs_nonneg _)
    have hint_sum : ∀ (T : Finset ℤ),
        IntegrableOn (fun p : ℝ × ℝ => ∑ k ∈ T, ηx (q.1 - p.1 + (k : ℝ) * (2 * π * N)) * ηy (q.2 - p.2) * u p)
          (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi) volume := fun T => by
      induction T using Finset.induction_on with
      | empty => simp
      | insert b t hb iht =>
        have hrew' : (fun p : ℝ × ℝ => ∑ k ∈ insert b t, ηx (q.1 - p.1 + (k : ℝ) * (2 * π * N)) * ηy (q.2 - p.2) * u p) =
            fun p => (ηx (q.1 - p.1 + (b : ℝ) * (2 * π * N)) * ηy (q.2 - p.2) * u p) +
              ∑ k ∈ t, ηx (q.1 - p.1 + (k : ℝ) * (2 * π * N)) * ηy (q.2 - p.2) * u p :=
          funext fun p => Finset.sum_insert hb
        rw [hrew']; exact (hint_k b).add iht
    have hsum_int : ∀ (S : Finset ℤ),
        (∫ p in Ioc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi,
          ∑ k ∈ S, ηx (q.1 - p.1 + (k : ℝ) * (2 * π * N)) * ηy (q.2 - p.2) * u p) =
        ∑ k ∈ S, ∫ p in Ioc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi,
          ηx (q.1 - p.1 + (k : ℝ) * (2 * π * N)) * ηy (q.2 - p.2) * u p := fun S => by
      induction S using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        have hrew : (fun p : ℝ × ℝ => ∑ k ∈ insert a s, ηx (q.1 - p.1 + (k : ℝ) * (2 * π * N)) * ηy (q.2 - p.2) * u p) =
            fun p => (ηx (q.1 - p.1 + (a : ℝ) * (2 * π * N)) * ηy (q.2 - p.2) * u p) +
              ∑ k ∈ s, ηx (q.1 - p.1 + (k : ℝ) * (2 * π * N)) * ηy (q.2 - p.2) * u p :=
          funext fun p => Finset.sum_insert ha
        rw [hrew, integral_add (hint_k a) (hint_sum s), ih, Finset.sum_insert ha]
    rw [hsum_int (Finset.Icc K₁ K₂)]
    -- Change variable `x' = x - k * 2πN` in each `k`-term using `PerXRaw N u`!
    have hper_k : ∀ (k : ℤ) (p : ℝ × ℝ), u (p.1 + (k : ℝ) * (2 * π * N), p.2) = u p :=
      fun k p => perXRaw_add_int hu_per k p
    have hshift_k : ∀ k : ℤ,
        (∫ p in Ioc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi,
          ηx (q.1 - p.1 + (k : ℝ) * (2 * π * N)) * ηy (q.2 - p.2) * u p) =
        ∫ p in Ioc (-(k : ℝ) * (2 * π * N)) ((1 - (k : ℝ)) * (2 * π * N)) ×ˢ symE lo hi,
          ηx (q.1 - p.1) * ηy (q.2 - p.2) * u p := fun k => by
      have hchg := setIntegral_add_right_vol
        (f := fun p : ℝ × ℝ => ηx (q.1 - p.1) * ηy (q.2 - p.2) * u p)
        (s := Ioc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi) (-(k : ℝ) * (2 * π * N), (0 : ℝ))
      have hset : ((fun p : ℝ × ℝ => p + (-(k : ℝ) * (2 * π * N), (0 : ℝ))) ''
          (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi)) =
          Ioc (-(k : ℝ) * (2 * π * N)) ((1 - (k : ℝ)) * (2 * π * N)) ×ˢ symE lo hi := by
        ext ⟨x, y⟩; constructor
        · rintro ⟨⟨x', y'⟩, ⟨⟨hx1, hx2⟩, hy⟩, hxy⟩
          have hx' := congrArg Prod.fst hxy
          have hy' := congrArg Prod.snd hxy
          dsimp at hx' hy'
          exact ⟨⟨by linarith, by linarith⟩, by rwa [← hy', add_zero]⟩
        · rintro ⟨⟨hx1, hx2⟩, hy⟩
          exact ⟨(x + (k : ℝ) * (2 * π * N), y), ⟨⟨by linarith, by linarith⟩, hy⟩, by ext <;> simp⟩
      rw [hset] at hchg
      rw [← hchg]
      refine setIntegral_congr_fun (measurableSet_Ioc.prod (measurableSet_symE hlo)) fun p _ => ?_
      change ηx (q.1 - p.1 + (k : ℝ) * (2 * π * N)) * ηy (q.2 - p.2) * u p =
        ηx (q.1 - (p.1 + -(k : ℝ) * (2 * π * N))) * ηy (q.2 - (p.2 + 0)) *
          u (p.1 + -(k : ℝ) * (2 * π * N), p.2 + 0)
      rw [add_zero, show q.1 - (p.1 + -(k : ℝ) * (2 * π * N)) = q.1 - p.1 + (k : ℝ) * (2 * π * N) by ring]
      have hpk := hper_k (-k) p
      push_cast at hpk
      rw [show p.1 + -(k : ℝ) * (2 * π * N) = p.1 + (-(k : ℝ)) * (2 * π * N) by ring, hpk]
    simp_rw [hshift_k]
    -- The shifted intervals `Ioc (-k*L) ((1-k)*L)` for `k ∈ Icc K₁ K₂` are pairwise disjoint and cover `[q.1 - ε, q.1 + ε]`!
    have hint_all : ∀ k : ℤ, IntegrableOn (fun p : ℝ × ℝ => ηx (q.1 - p.1) * ηy (q.2 - p.2) * u p)
        (Ioc (-(k : ℝ) * (2 * π * N)) ((1 - (k : ℝ)) * (2 * π * N)) ×ˢ symE lo hi) volume := fun k => by
      have hu_box := (integrableOn_perX_box hNpos hlo hu_per hu_int
        (-(k : ℝ) * (2 * π * N)) ((1 - (k : ℝ)) * (2 * π * N))).mono_set (prod_mono Ioc_subset_Icc_self subset_rfl)
      have hc : Continuous (fun p : ℝ × ℝ => ηx (q.1 - p.1) * ηy (q.2 - p.2)) :=
        (hηx.continuous.comp (continuous_const.sub continuous_fst)).mul
          (hηy.continuous.comp (continuous_const.sub continuous_snd))
      refine (hu_box.norm.const_mul (Mx * My)).mono' (hc.aestronglyMeasurable.mul hu_box.aestronglyMeasurable) ?_
      filter_upwards with p
      rw [Real.norm_eq_abs, abs_mul, abs_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (mul_le_mul (hMx _) (hMy _) (abs_nonneg _) hMx0) (abs_nonneg _)
    have hdisj : (Finset.Icc K₁ K₂ : Set ℤ).PairwiseDisjoint
        (fun k : ℤ => Ioc (-(k : ℝ) * (2 * π * N)) ((1 - (k : ℝ)) * (2 * π * N)) ×ˢ symE lo hi) := by
      intro k₁ _ k₂ _ hne
      rw [Function.onFun, Set.disjoint_left]
      rintro ⟨x, y⟩ ⟨⟨h1a, h1b⟩, _⟩ ⟨⟨h2a, h2b⟩, _⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : (k₁ : ℝ) + 1 ≤ (k₂ : ℝ) := by exact_mod_cast hlt
        nlinarith
      · have hle : (k₂ : ℝ) + 1 ≤ (k₁ : ℝ) := by exact_mod_cast hgt
        nlinarith
    rw [← integral_biUnion_finset (Finset.Icc K₁ K₂)
      (fun k _ => measurableSet_Ioc.prod (measurableSet_symE hlo)) hdisj (fun k _ => hint_all k)]
    -- Both integration sets contain `Ioo (q.1 - ε) (q.1 + ε) ×ˢ symE lo hi` and are contained in `univ ×ˢ symE lo hi`!
    set S_core := Ioo (q.1 - ε) (q.1 + ε) ×ˢ symE lo hi
    set S_left := ⋃ k ∈ Finset.Icc K₁ K₂,
      Ioc (-(k : ℝ) * (2 * π * N)) ((1 - (k : ℝ)) * (2 * π * N)) ×ˢ symE lo hi
    set S_right := Icc (q.1 - 1 - ε) (q.1 + 1 + ε) ×ˢ symE lo hi
    have hcore_sub_L : S_core ⊆ S_left := by
      rintro ⟨x, y⟩ ⟨⟨hx1, hx2⟩, hy⟩
      -- Choose `k : ℤ` so that `-k * L < x ≤ (1 - k) * L`, i.e., `k = 1 - ⌈x / L⌉`!
      let k : ℤ := 1 - ⌈x / (2 * π * N)⌉
      refine mem_iUnion₂.2 ⟨k, ?_, ⟨?_, ?_⟩, hy⟩
      · rw [Finset.mem_Icc]
        -- Since `q.1 - ε < x < q.1 + ε`:
        -- `x / L < (q.1 + ε) / L` ⇒ `⌈x / L⌉ ≤ ⌈(q.1 + ε) / L⌉` ⇒ `1 - ⌈(q.1 + ε) / L⌉ ≤ k`
        -- Actually check `K₁ = ⌊(-q.1 - ε) / L⌋ - 1` vs `1 - ⌈x / L⌉`:
        -- `-(x / L) > (-q.1 - ε) / L` ⇒ `-⌈x / L⌉ > (-q.1 - ε) / L - 1` ⇒ `k = 1 - ⌈x / L⌉ > (-q.1 - ε) / L ≥ ⌊(-q.1 - ε) / L⌋ > K₁`!
        have hlt1 : (-q.1 - ε) / (2 * π * N) < (k : ℝ) := by
          have hc : (⌈x / (2 * π * N)⌉ : ℝ) < x / (2 * π * N) + 1 := Int.ceil_lt_add_one _
          have hd : (-q.1 - ε) / (2 * π * N) < -(x / (2 * π * N)) := by
            rw [← neg_div]; exact div_lt_div_of_pos_right (by linarith) hL
          have hk_cast : (k : ℝ) = 1 - (⌈x / (2 * π * N)⌉ : ℝ) := by push_cast [k]; ring
          linarith
        have hlt2 : (k : ℝ) < (2 * π * N - q.1 + ε) / (2 * π * N) := by
          have hc : x / (2 * π * N) ≤ (⌈x / (2 * π * N)⌉ : ℝ) := Int.le_ceil _
          have hd : 1 - x / (2 * π * N) < (2 * π * N - q.1 + ε) / (2 * π * N) := by
            rw [← div_self hL.ne', ← sub_div]
            exact div_lt_div_of_pos_right (by linarith) hL
          have hk_cast : (k : ℝ) = 1 - (⌈x / (2 * π * N)⌉ : ℝ) := by push_cast [k]; ring
          linarith
        have hi1 : ⌊(-q.1 - ε) / (2 * π * N)⌋ ≤ k := Int.floor_le_iff.2 (by linarith)
        have hi2 : k ≤ ⌈(2 * π * N - q.1 + ε) / (2 * π * N)⌉ := Int.le_ceil_iff.2 (by linarith)
        omega
      · have hc : (⌈x / (2 * π * N)⌉ : ℝ) < x / (2 * π * N) + 1 := Int.ceil_lt_add_one _
        have hmul := (lt_div_iff₀ hL).1 (show (⌈x / (2 * π * N)⌉ : ℝ) - 1 < x / (2 * π * N) by linarith)
        have hk_cast : -(k : ℝ) = (⌈x / (2 * π * N)⌉ : ℝ) - 1 := by push_cast [k]; ring
        rw [hk_cast]; linarith
      · have hc : x / (2 * π * N) ≤ (⌈x / (2 * π * N)⌉ : ℝ) := Int.le_ceil _
        have hmul := (div_le_iff₀ hL).1 hc
        have hk_cast : (1 - (k : ℝ)) = (⌈x / (2 * π * N)⌉ : ℝ) := by push_cast [k]; ring
        rw [hk_cast]; exact hmul
    have hcore_sub_R : S_core ⊆ S_right := fun ⟨x, y⟩ ⟨⟨hx1, hx2⟩, hy⟩ =>
      ⟨⟨by linarith, by linarith⟩, hy⟩
    have hL_sub_E : S_left ⊆ univ ×ˢ symE lo hi := by
      rintro ⟨x, y⟩ hp
      rcases mem_iUnion₂.1 hp with ⟨_, _, _, hy⟩
      exact ⟨mem_univ _, hy⟩
    have hR_sub_E : S_right ⊆ univ ×ˢ symE lo hi := fun ⟨_, _⟩ ⟨_, hy⟩ => ⟨mem_univ _, hy⟩
    have hmeas_L : MeasurableSet S_left :=
      Finset.measurableSet_biUnion (Finset.Icc K₁ K₂) fun k _ => measurableSet_Ioc.prod (measurableSet_symE hlo)
    have hmeas_R : MeasurableSet S_right := measurableSet_Icc.prod (measurableSet_symE hlo)
    have hvanish : ∀ (S : Set (ℝ × ℝ)), MeasurableSet S → S_core ⊆ S → S ⊆ univ ×ˢ symE lo hi →
        (∫ p in S, ηx (q.1 - p.1) * ηy (q.2 - p.2) * u p) =
        ∫ p in S_core, ηx (q.1 - p.1) * ηy (q.2 - p.2) * u p := fun S hSm hsub hE =>
      setIntegral_eq_of_subset_of_ae_sdiff_eq_zero hSm.nullMeasurableSet hsub (Eventually.of_forall fun p hp => by
        have hge : ε ≤ |q.1 - p.1| := by
          by_contra hlt; push Not at hlt
          have hab := abs_lt.1 hlt
          exact hp.2 ⟨⟨by linarith, by linarith⟩, (hE hp.1).2⟩
        rw [hηx0 _ hge, zero_mul, zero_mul])
    rw [hvanish S_left hmeas_L hcore_sub_L hL_sub_E, ← hvanish S_right hmeas_R hcore_sub_R hR_sub_E]
  -- Apply `hw κ hκ_test` and match LHS and RHS using `hfold`!
  have h1 := hw κ hκ_test
  have hL_eq : (∫ p, g p * dxyRaw a b κ p ∂(cylMeas N lo hi)) =
      (-1 : ℝ) ^ (a + b) * dxyRaw a b (moll2D lo hi ε g) q := by
    rw [(contDiff_and_dxyRaw_moll2D hNpos hlo hε hper hint).2 a b q]
    have hrew : (fun p => g p * dxyRaw a b κ p) =
        fun p => (-1 : ℝ) ^ (a + b) *
          (g p * ((∑' k : ℤ, iteratedDeriv a (bumpEps ε) (q.1 - p.1 + (k : ℝ) * (2 * π * N))) *
            iteratedDeriv b (bumpEps ε) (q.2 - p.2))) :=
      funext fun p => by rw [hdxy_κ p]; ring
    rw [hrew, integral_const_mul]
    congr 1
    exact hfold g (iteratedDeriv a (bumpEps ε)) (iteratedDeriv b (bumpEps ε)) hper hint
      (contDiff_iteratedDeriv_1d a (bumpEps_contDiff ε))
      (contDiff_iteratedDeriv_1d b (bumpEps_contDiff ε))
      (fun t ht => iteratedDeriv_bumpEps_eq_zero hε a ht)
      (fun t ht => iteratedDeriv_bumpEps_eq_zero hε b ht)
  have hR_eq : (∫ p, (w : ℝ × ℝ → ℝ) p * κ p ∂(cylMeas N lo hi)) =
      moll2D lo hi ε (perExt N (w : ℝ × ℝ → ℝ)) q := by
    let wf : ℝ × ℝ → ℝ := (w : ℝ × ℝ → ℝ)
    have hmeas_c : cylMeas N lo hi = volume.restrict (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi) := by
      rw [cylMeas, Measure.prod_restrict, Measure.volume_eq_prod]
    have hw_int : IntegrableOn (perExt N wf) (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi) volume := by
      have hwL1 : Integrable wf (cylMeas N lo hi) := by
        have hfin : IsFiniteMeasure (cylMeas N lo hi) := by
          rw [hmeas_c]
          exact ⟨by
            rw [Measure.restrict_apply_univ, Measure.volume_eq_prod, Measure.prod_prod]
            exact ENNReal.mul_lt_top (by simp) (isCompact_symE hlo).measure_lt_top⟩
        exact (Lp.memLp w).integrable one_le_two
      rw [hmeas_c] at hwL1
      refine hwL1.congr ?_
      rw [Filter.EventuallyEq, ae_restrict_iff' (measurableSet_Ioc.prod (measurableSet_symE hlo))]
      have hsing : volume ({(2 * π * N : ℝ)} : Set ℝ) = 0 := measure_singleton _
      have hnull : (volume : Measure (ℝ × ℝ)) ({(2 * π * N : ℝ)} ×ˢ (univ : Set ℝ)) = 0 := by
        rw [Measure.volume_eq_prod, Measure.prod_prod, hsing, zero_mul]
      filter_upwards [compl_mem_ae_iff.2 hnull] with p hp hmem
      have hlt : p.1 < 2 * π * N := lt_of_le_of_ne hmem.1.2 fun heq => hp ⟨heq, mem_univ _⟩
      exact (perExt_eq_on_Ico hNpos wf ⟨hmem.1.1.le, hlt⟩).symm
    have hcongr_w : (∫ p, wf p * κ p ∂(cylMeas N lo hi)) =
        ∫ p, perExt N wf p * κ p ∂(cylMeas N lo hi) := by
      rw [hmeas_c]
      refine setIntegral_congr_ae (measurableSet_Ioc.prod (measurableSet_symE hlo)) ?_
      have hsing : volume ({(2 * π * N : ℝ)} : Set ℝ) = 0 := measure_singleton _
      have hnull : (volume : Measure (ℝ × ℝ)) ({(2 * π * N : ℝ)} ×ˢ (univ : Set ℝ)) = 0 := by
        rw [Measure.volume_eq_prod, Measure.prod_prod, hsing, zero_mul]
      filter_upwards [compl_mem_ae_iff.2 hnull] with p hp hmem
      have hlt : p.1 < 2 * π * N := lt_of_le_of_ne hmem.1.2 fun heq => hp ⟨heq, mem_univ _⟩
      rw [perExt_eq_on_Ico hNpos wf ⟨hmem.1.1.le, hlt⟩]
    change (∫ p, wf p * κ p ∂(cylMeas N lo hi)) = moll2D lo hi ε (perExt N wf) q
    rw [hcongr_w,
      hfold (perExt N wf) (bumpEps ε) (bumpEps ε) (perXRaw_perExt hNpos _) hw_int
        (bumpEps_contDiff ε) (bumpEps_contDiff ε)
        (fun t ht => bumpEps_eq_zero hε ht) (fun t ht => bumpEps_eq_zero hε ht),
      ← moll2D_eq_box_integral hNpos hlo hε (perXRaw_perExt hNpos _) hw_int
        (a := q.1 - 1) (b := q.1 + 1) ⟨by linarith, by linarith⟩]
  rw [hL_eq, hR_eq] at h1
  exact mul_left_cancel₀ (pow_ne_zero (a + b) (by norm_num : (-1 : ℝ) ≠ 0)) h1

/-! ### 3. Uniform bound, uniform convergence on interior, and self-adjointness of `moll2D` -/

lemma moll2D_abs_le_sup {lo hi ε M : ℝ} (hε : 0 < ε) (hM : 0 ≤ M)
    {h : ℝ × ℝ → ℝ} (hbd : ∀ q : ℝ × ℝ, q.2 ∈ symE lo hi → |h q| ≤ M) (q : ℝ × ℝ) :
    |moll2D lo hi ε h q| ≤ M := by
  dsimp only [moll2D]
  have hext_bd : ∀ p : ℝ × ℝ, |extE lo hi h p| ≤ M := fun p => by
    dsimp only [extE]; split_ifs with hp
    · exact hbd p hp
    · simpa using hM
  have hinner_bd : ∀ u ∈ Icc (-ε) ε,
      |∫ v in Icc (-ε) ε, bumpEps ε u * bumpEps ε v * extE lo hi h (q.1 - u, q.2 - v)| ≤
        bumpEps ε u * M := fun u _ => by
    have h1 : |∫ v in Icc (-ε) ε, bumpEps ε u * bumpEps ε v * extE lo hi h (q.1 - u, q.2 - v)| ≤
        ∫ v in Icc (-ε) ε, |bumpEps ε u * bumpEps ε v * extE lo hi h (q.1 - u, q.2 - v)| := by
      simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
        (f := fun v => bumpEps ε u * bumpEps ε v * extE lo hi h (q.1 - u, q.2 - v))
        (μ := volume.restrict (Icc (-ε) ε))
    have h2 : (∫ v in Icc (-ε) ε, |bumpEps ε u * bumpEps ε v * extE lo hi h (q.1 - u, q.2 - v)|) ≤
        ∫ v in Icc (-ε) ε, bumpEps ε u * M * bumpEps ε v := by
      have hint_r : IntegrableOn (fun v => bumpEps ε u * M * bumpEps ε v) (Icc (-ε) ε) volume :=
        ((bumpEps_contDiff ε).continuous.const_mul _).continuousOn.integrableOn_compact isCompact_Icc
      by_cases hint_l : IntegrableOn (fun v => |bumpEps ε u * bumpEps ε v * extE lo hi h (q.1 - u, q.2 - v)|)
          (Icc (-ε) ε) volume
      · refine setIntegral_mono_on hint_l hint_r measurableSet_Icc fun v _ => ?_
        rw [abs_mul, abs_mul, abs_of_nonneg (bumpEps_nonneg hε u), abs_of_nonneg (bumpEps_nonneg hε v)]
        calc bumpEps ε u * bumpEps ε v * |extE lo hi h (q.1 - u, q.2 - v)|
            ≤ bumpEps ε u * bumpEps ε v * M :=
              mul_le_mul_of_nonneg_left (hext_bd _) (mul_nonneg (bumpEps_nonneg hε u) (bumpEps_nonneg hε v))
          _ = bumpEps ε u * M * bumpEps ε v := by ring
      · rw [integral_undef hint_l]
        exact setIntegral_nonneg measurableSet_Icc fun v _ =>
          mul_nonneg (mul_nonneg (bumpEps_nonneg hε u) hM) (bumpEps_nonneg hε v)
    have h3 : (∫ v in Icc (-ε) ε, bumpEps ε u * M * bumpEps ε v) = bumpEps ε u * M := by
      rw [integral_const_mul, bumpEps_integral_Icc hε, mul_one]
    exact h1.trans (h2.trans h3.le)
  have houter1 : |∫ u in Icc (-ε) ε, ∫ v in Icc (-ε) ε,
        bumpEps ε u * bumpEps ε v * extE lo hi h (q.1 - u, q.2 - v)| ≤
      ∫ u in Icc (-ε) ε, |∫ v in Icc (-ε) ε,
        bumpEps ε u * bumpEps ε v * extE lo hi h (q.1 - u, q.2 - v)| := by
    simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
      (f := fun u => ∫ v in Icc (-ε) ε, bumpEps ε u * bumpEps ε v * extE lo hi h (q.1 - u, q.2 - v))
      (μ := volume.restrict (Icc (-ε) ε))
  have houter2 : (∫ u in Icc (-ε) ε, |∫ v in Icc (-ε) ε,
        bumpEps ε u * bumpEps ε v * extE lo hi h (q.1 - u, q.2 - v)|) ≤
      ∫ u in Icc (-ε) ε, bumpEps ε u * M := by
    have hint_r : IntegrableOn (fun u => bumpEps ε u * M) (Icc (-ε) ε) volume :=
      ((bumpEps_contDiff ε).continuous.mul continuous_const).continuousOn.integrableOn_compact isCompact_Icc
    by_cases hint_l : IntegrableOn (fun u => |∫ v in Icc (-ε) ε,
        bumpEps ε u * bumpEps ε v * extE lo hi h (q.1 - u, q.2 - v)|) (Icc (-ε) ε) volume
    · exact setIntegral_mono_on hint_l hint_r measurableSet_Icc hinner_bd
    · rw [integral_undef hint_l]
      exact setIntegral_nonneg measurableSet_Icc fun u _ => mul_nonneg (bumpEps_nonneg hε u) hM
  have houter3 : (∫ u in Icc (-ε) ε, bumpEps ε u * M) = M := by
    rw [integral_mul_const, bumpEps_integral_Icc hε, one_mul]
  exact houter1.trans (houter2.trans houter3.le)

/-- Uniform convergence of `moll2D lo hi ε h → h` on `{q | lo + δ ≤ |q.2| ≤ hi - δ}` as `ε → 0⁺`
for any `PerXRaw N` function `ContinuousOn` `univ ×ˢ symE lo hi`. -/
theorem moll2D_tendsto_uniform {N lo hi δ : ℝ} (hN : 0 < N) (hlo : 0 < lo) (hδ : 0 < δ)
    {h : ℝ × ℝ → ℝ} (hper : PerXRaw N h)
    (hcont : ContinuousOn h (univ ×ˢ symE lo hi)) :
    ∀ η > 0, ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∀ q : ℝ × ℝ, lo + δ ≤ |q.2| → |q.2| ≤ hi - δ →
        |moll2D lo hi ε h q - h q| ≤ η := by
  intro η hη
  -- `h` is uniformly continuous on the compact box `[-1, 2πN + 1] ×ˢ symE lo hi`!
  have hcomp : IsCompact (Icc (-1 : ℝ) (2 * π * N + 1) ×ˢ symE lo hi) :=
    isCompact_Icc.prod (isCompact_symE hlo)
  have huc : UniformContinuousOn h (Icc (-1 : ℝ) (2 * π * N + 1) ×ˢ symE lo hi) :=
    hcomp.uniformContinuousOn_of_continuous (hcont.mono (prod_mono (subset_univ _) subset_rfl))
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨r, hr_pos, hr⟩ := huc η hη
  refine ⟨min (min r 1) (δ / 2), lt_min (lt_min hr_pos zero_lt_one) (by linarith), fun ε hε hε0 q hq1 hq2 => ?_⟩
  have hε_r : ε < r := lt_of_lt_of_le hε0 ((min_le_left _ _).trans (min_le_left _ _))
  have hε_1 : ε < 1 := lt_of_lt_of_le hε0 ((min_le_left _ _).trans (min_le_right _ _))
  have hε_δ : ε < δ / 2 := lt_of_lt_of_le hε0 (min_le_right _ _)
  -- Reduce to `q.1 ∈ [0, 2πN]` by `2πN`-periodicity of both `moll2D lo hi ε h` and `h`!
  have hL : 0 < 2 * π * N := by positivity
  let k : ℤ := ⌊q.1 / (2 * π * N)⌋
  let x₀ : ℝ := q.1 - (k : ℝ) * (2 * π * N)
  have hx₀ : x₀ ∈ Ico (0 : ℝ) (2 * π * N) := by
    constructor
    · have : (k : ℝ) ≤ q.1 / (2 * π * N) := Int.floor_le _
      have := (le_div_iff₀ hL).1 this; linarith
    · have : q.1 / (2 * π * N) < (k : ℝ) + 1 := Int.lt_floor_add_one _
      have := (div_lt_iff₀ hL).1 this; linarith
  have hper_shift : ∀ (f : ℝ × ℝ → ℝ), PerXRaw N f → f (x₀, q.2) = f q := fun f hf => by
    have h := perXRaw_add_int hf k (x₀, q.2)
    have hrew : x₀ + (k : ℝ) * (2 * π * N) = q.1 := by dsimp only [x₀]; ring
    rw [hrew] at h; exact h.symm
  rw [← hper_shift (moll2D lo hi ε h) (perXRaw_moll2D hper), ← hper_shift h hper]
  -- Now write `moll2D h (x₀, q.2) - h (x₀, q.2)` as integral of `bumpEps u * bumpEps v * (h(x₀ - u, q.2 - v) - h(x₀, q.2))`!
  have hmem_q : (x₀, q.2) ∈ Icc (-1 : ℝ) (2 * π * N + 1) ×ˢ symE lo hi :=
    ⟨⟨by linarith [hx₀.1], by linarith [hx₀.2]⟩, ⟨by linarith, by linarith⟩⟩
  have hmem_uv : ∀ u ∈ Icc (-ε) ε, ∀ v ∈ Icc (-ε) ε,
      (x₀ - u, q.2 - v) ∈ Icc (-1 : ℝ) (2 * π * N + 1) ×ˢ symE lo hi := fun u hu v hv => by
    have hab_v : |v| ≤ ε := abs_le.2 hv
    have htri1 : |q.2| - |v| ≤ |q.2 - v| := by
      have := abs_sub_abs_le_abs_sub q.2 v; linarith
    have htri2 : |q.2 - v| ≤ |q.2| + |v| := by
      simpa [sub_eq_add_neg, abs_neg] using abs_add_le q.2 (-v)
    exact ⟨⟨by linarith [hx₀.1, hu.2], by linarith [hx₀.2, hu.1]⟩,
      ⟨by linarith, by linarith⟩⟩
  have hdiff_bd : ∀ u ∈ Icc (-ε) ε, ∀ v ∈ Icc (-ε) ε,
      |h (x₀ - u, q.2 - v) - h (x₀, q.2)| ≤ η := fun u hu v hv => by
    have hdist : dist (x₀ - u, q.2 - v) (x₀, q.2) < r := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, show x₀ - u - x₀ = -u by ring,
        show q.2 - v - q.2 = -v by ring, abs_neg, abs_neg]
      exact max_lt (lt_of_le_of_lt (abs_le.2 hu) hε_r) (lt_of_le_of_lt (abs_le.2 hv) hε_r)
    have hlt := hr (x₀ - u, q.2 - v) (hmem_uv u hu v hv) (x₀, q.2) hmem_q hdist
    rw [Real.dist_eq] at hlt; exact hlt.le
  have hmoll_sub : moll2D lo hi ε h (x₀, q.2) - h (x₀, q.2) =
      ∫ u in Icc (-ε) ε, ∫ v in Icc (-ε) ε,
        bumpEps ε u * bumpEps ε v * (h (x₀ - u, q.2 - v) - h (x₀, q.2)) := by
    have hconst : h (x₀, q.2) = ∫ u in Icc (-ε) ε, ∫ v in Icc (-ε) ε,
        bumpEps ε u * bumpEps ε v * h (x₀, q.2) := by
      have h1 : ∀ u, (∫ v in Icc (-ε) ε, bumpEps ε u * bumpEps ε v * h (x₀, q.2)) =
          bumpEps ε u * h (x₀, q.2) := fun u => by
        have hrew : (fun v => bumpEps ε u * bumpEps ε v * h (x₀, q.2)) =
            fun v => (bumpEps ε u * h (x₀, q.2)) * bumpEps ε v := funext fun _ => by ring
        rw [hrew, integral_const_mul, bumpEps_integral_Icc hε, mul_one]
      simp_rw [h1]; rw [integral_mul_const, bumpEps_integral_Icc hε, one_mul]
    conv_lhs => rw [hconst]
    dsimp only [moll2D]
    have hsub_u : ∀ u ∈ Icc (-ε) ε,
        (∫ v in Icc (-ε) ε, bumpEps ε u * bumpEps ε v * extE lo hi h (x₀ - u, q.2 - v)) -
        (∫ v in Icc (-ε) ε, bumpEps ε u * bumpEps ε v * h (x₀, q.2)) =
        ∫ v in Icc (-ε) ε, bumpEps ε u * bumpEps ε v * (h (x₀ - u, q.2 - v) - h (x₀, q.2)) := fun u hu => by
      have hcongr : (∫ v in Icc (-ε) ε, bumpEps ε u * bumpEps ε v * extE lo hi h (x₀ - u, q.2 - v)) =
          ∫ v in Icc (-ε) ε, bumpEps ε u * bumpEps ε v * h (x₀ - u, q.2 - v) :=
        setIntegral_congr_fun measurableSet_Icc fun v hv => by
          dsimp only [extE]; simp only [(hmem_uv u hu v hv).2, ↓reduceIte]
      rw [hcongr]
      have hint1 : IntegrableOn (fun v => bumpEps ε u * bumpEps ε v * h (x₀ - u, q.2 - v)) (Icc (-ε) ε) volume := by
        have hc : ContinuousOn (fun v => h (x₀ - u, q.2 - v)) (Icc (-ε) ε) :=
          hcont.comp (continuous_const.prodMk (continuous_const.sub continuous_id)).continuousOn
            fun v hv => ⟨mem_univ _, (hmem_uv u hu v hv).2⟩
        exact ((continuousOn_const.mul (bumpEps_contDiff ε).continuous.continuousOn).mul hc).integrableOn_compact isCompact_Icc
      have hint2 : IntegrableOn (fun v => bumpEps ε u * bumpEps ε v * h (x₀, q.2)) (Icc (-ε) ε) volume :=
        ((continuousOn_const.mul (bumpEps_contDiff ε).continuous.continuousOn).mul continuousOn_const).integrableOn_compact isCompact_Icc
      rw [← integral_sub hint1 hint2]
      refine setIntegral_congr_fun measurableSet_Icc fun v _ => by ring
    have hint_outer1 : IntegrableOn (fun u => ∫ v in Icc (-ε) ε,
        bumpEps ε u * bumpEps ε v * extE lo hi h (x₀ - u, q.2 - v)) (Icc (-ε) ε) volume := by
      have hcongr_u : EqOn (fun u => ∫ v in Icc (-ε) ε, bumpEps ε u * bumpEps ε v * extE lo hi h (x₀ - u, q.2 - v))
          (fun u => ∫ v in Icc (-ε) ε, bumpEps ε u * bumpEps ε v * h (x₀ - u, q.2 - v)) (Icc (-ε) ε) := fun u hu =>
        setIntegral_congr_fun measurableSet_Icc fun v hv => by
          dsimp only [extE]; simp only [(hmem_uv u hu v hv).2, ↓reduceIte]
      refine (IntegrableOn.congr_fun ?_ hcongr_u.symm measurableSet_Icc)
      have hjoint : IntegrableOn (fun p : ℝ × ℝ => bumpEps ε p.1 * bumpEps ε p.2 * h (x₀ - p.1, q.2 - p.2))
          (Icc (-ε) ε ×ˢ Icc (-ε) ε) volume := by
        have hc : ContinuousOn (fun p : ℝ × ℝ => h (x₀ - p.1, q.2 - p.2)) (Icc (-ε) ε ×ˢ Icc (-ε) ε) :=
          hcont.comp ((continuous_const.sub continuous_fst).prodMk (continuous_const.sub continuous_snd)).continuousOn
            fun p hp => ⟨mem_univ _, (hmem_uv p.1 hp.1 p.2 hp.2).2⟩
        exact ((((bumpEps_contDiff ε).continuous.comp continuous_fst).mul
          ((bumpEps_contDiff ε).continuous.comp continuous_snd)).continuousOn.mul hc).integrableOn_compact
            (isCompact_Icc.prod isCompact_Icc)
      have hmp : volume.restrict (Icc (-ε) ε ×ˢ Icc (-ε) ε) =
          (volume.restrict (Icc (-ε) ε)).prod (volume.restrict (Icc (-ε) ε)) := by
        rw [Measure.prod_restrict, Measure.volume_eq_prod]
      unfold IntegrableOn at hjoint
      rw [hmp] at hjoint
      exact hjoint.integral_prod_left
    have hint_outer2 : IntegrableOn (fun u => ∫ v in Icc (-ε) ε,
        bumpEps ε u * bumpEps ε v * h (x₀, q.2)) (Icc (-ε) ε) volume := by
      have hrew : (fun u => ∫ v in Icc (-ε) ε, bumpEps ε u * bumpEps ε v * h (x₀, q.2)) =
          fun u => bumpEps ε u * h (x₀, q.2) := funext fun u => by
        have : (fun v => bumpEps ε u * bumpEps ε v * h (x₀, q.2)) =
            fun v => (bumpEps ε u * h (x₀, q.2)) * bumpEps ε v := funext fun _ => by ring
        rw [this, integral_const_mul, bumpEps_integral_Icc hε, mul_one]
      rw [hrew]
      exact ((bumpEps_contDiff ε).continuous.mul continuous_const).continuousOn.integrableOn_compact isCompact_Icc
    rw [← integral_sub hint_outer1 hint_outer2]
    exact setIntegral_congr_fun measurableSet_Icc hsub_u
  rw [hmoll_sub]
  -- Bound the double integral by `η`!
  have hbd_u : ∀ u ∈ Icc (-ε) ε,
      |∫ v in Icc (-ε) ε, bumpEps ε u * bumpEps ε v * (h (x₀ - u, q.2 - v) - h (x₀, q.2))| ≤
        bumpEps ε u * η := fun u hu => by
    have h1 : |∫ v in Icc (-ε) ε, bumpEps ε u * bumpEps ε v * (h (x₀ - u, q.2 - v) - h (x₀, q.2))| ≤
        ∫ v in Icc (-ε) ε, |bumpEps ε u * bumpEps ε v * (h (x₀ - u, q.2 - v) - h (x₀, q.2))| := by
      simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
        (f := fun v => bumpEps ε u * bumpEps ε v * (h (x₀ - u, q.2 - v) - h (x₀, q.2)))
        (μ := volume.restrict (Icc (-ε) ε))
    have hint_l : IntegrableOn (fun v => |bumpEps ε u * bumpEps ε v * (h (x₀ - u, q.2 - v) - h (x₀, q.2))|)
        (Icc (-ε) ε) volume := by
      have hc : ContinuousOn (fun v => h (x₀ - u, q.2 - v) - h (x₀, q.2)) (Icc (-ε) ε) :=
        (hcont.comp (continuous_const.prodMk (continuous_const.sub continuous_id)).continuousOn
          fun v hv => ⟨mem_univ _, (hmem_uv u hu v hv).2⟩).sub continuousOn_const
      exact (((continuousOn_const.mul (bumpEps_contDiff ε).continuous.continuousOn).mul hc).abs).integrableOn_compact isCompact_Icc
    have hint_r : IntegrableOn (fun v => (bumpEps ε u * η) * bumpEps ε v) (Icc (-ε) ε) volume :=
      ((bumpEps_contDiff ε).continuous.const_mul _).continuousOn.integrableOn_compact isCompact_Icc
    have h2 : (∫ v in Icc (-ε) ε, |bumpEps ε u * bumpEps ε v * (h (x₀ - u, q.2 - v) - h (x₀, q.2))|) ≤
        ∫ v in Icc (-ε) ε, (bumpEps ε u * η) * bumpEps ε v := by
      refine setIntegral_mono_on hint_l hint_r measurableSet_Icc fun v hv => ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (bumpEps_nonneg hε u), abs_of_nonneg (bumpEps_nonneg hε v)]
      calc bumpEps ε u * bumpEps ε v * |h (x₀ - u, q.2 - v) - h (x₀, q.2)|
          ≤ bumpEps ε u * bumpEps ε v * η :=
            mul_le_mul_of_nonneg_left (hdiff_bd u hu v hv) (mul_nonneg (bumpEps_nonneg hε u) (bumpEps_nonneg hε v))
        _ = (bumpEps ε u * η) * bumpEps ε v := by ring
    have h3 : (∫ v in Icc (-ε) ε, (bumpEps ε u * η) * bumpEps ε v) = bumpEps ε u * η := by
      rw [integral_const_mul, bumpEps_integral_Icc hε, mul_one]
    exact h1.trans (h2.trans h3.le)
  have h1 : |∫ u in Icc (-ε) ε, ∫ v in Icc (-ε) ε,
        bumpEps ε u * bumpEps ε v * (h (x₀ - u, q.2 - v) - h (x₀, q.2))| ≤
      ∫ u in Icc (-ε) ε, |∫ v in Icc (-ε) ε,
        bumpEps ε u * bumpEps ε v * (h (x₀ - u, q.2 - v) - h (x₀, q.2))| := by
    simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
      (f := fun u => ∫ v in Icc (-ε) ε, bumpEps ε u * bumpEps ε v * (h (x₀ - u, q.2 - v) - h (x₀, q.2)))
      (μ := volume.restrict (Icc (-ε) ε))
  have h2 : (∫ u in Icc (-ε) ε, |∫ v in Icc (-ε) ε,
        bumpEps ε u * bumpEps ε v * (h (x₀ - u, q.2 - v) - h (x₀, q.2))|) ≤
      ∫ u in Icc (-ε) ε, bumpEps ε u * η := by
    have hint_r : IntegrableOn (fun u => bumpEps ε u * η) (Icc (-ε) ε) volume :=
      ((bumpEps_contDiff ε).continuous.mul continuous_const).continuousOn.integrableOn_compact isCompact_Icc
    by_cases hint_l : IntegrableOn (fun u => |∫ v in Icc (-ε) ε,
        bumpEps ε u * bumpEps ε v * (h (x₀ - u, q.2 - v) - h (x₀, q.2))|) (Icc (-ε) ε) volume
    · exact setIntegral_mono_on hint_l hint_r measurableSet_Icc hbd_u
    · rw [integral_undef hint_l]
      exact setIntegral_nonneg measurableSet_Icc fun u _ => mul_nonneg (bumpEps_nonneg hε u) hη.le
  have h3 : (∫ u in Icc (-ε) ε, bumpEps ε u * η) = η := by
    rw [integral_mul_const, bumpEps_integral_Icc hε, one_mul]
  exact h1.trans (h2.trans h3.le)

private lemma moll2D_shift_uv {N lo hi δ ε Mφ : ℝ} (hN : 0 < N) (hlo : 0 < lo) (_hδ : 0 < δ)
    (hε : 0 < ε) (hεδ : ε < δ / 2) (hMφ0 : 0 ≤ Mφ)
    {w φ : ℝ × ℝ → ℝ} (hw_per : PerXRaw N w)
    (hw_int : IntegrableOn w (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi) volume)
    (hφ_per : PerXRaw N φ) (hφ_cont : Continuous φ) (hMφ : ∀ q, |φ q| ≤ Mφ)
    (hφ_supp : ∀ q : ℝ × ℝ, |q.2| ≤ lo + δ ∨ hi - δ ≤ |q.2| → φ q = 0)
    {u v : ℝ} (hu : u ∈ Icc (-ε) ε) (hv : v ∈ Icc (-ε) ε) :
    (∫ q, extE lo hi w (q.1 - u, q.2 - v) * φ q ∂(cylMeas N lo hi)) =
      ∫ q, w q * extE lo hi φ (q.1 + u, q.2 + v) ∂(cylMeas N lo hi) := by
  have hmeas_eq : cylMeas N lo hi = volume.restrict (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi) := by
    rw [cylMeas, Measure.prod_restrict, Measure.volume_eq_prod]
  have hper_x_int : ∀ (f : ℝ → ℝ) (t : ℝ), (∀ x, f (x + 2 * π * N) = f x) →
      (∫ x in Ioc (0 : ℝ) (2 * π * N), f (x - t)) = ∫ x in Ioc (0 : ℝ) (2 * π * N), f x := fun f t hf => by
    have h2πN : (0 : ℝ) ≤ 2 * π * N := by positivity
    rw [← intervalIntegral.integral_of_le h2πN, ← intervalIntegral.integral_of_le h2πN]
    have hper_f : Function.Periodic f (2 * π * N) := hf
    have h1 := intervalIntegral.integral_comp_sub_right f t (a := 0) (b := 2 * π * N)
    rw [h1]
    have h2 := hper_f.intervalIntegral_add_eq (0 - t) 0
    rw [zero_add] at h2
    have hrew : 0 - t + 2 * π * N = 2 * π * N - t := by ring
    rwa [hrew] at h2
  have hint_lhs : Integrable (fun q => extE lo hi w (q.1 - u, q.2 - v) * φ q) (cylMeas N lo hi) := by
    rw [hmeas_eq]
    have hw_box : IntegrableOn w (Icc (-ε) (2 * π * N + ε) ×ˢ symE lo hi) volume :=
      integrableOn_perX_box hN hlo hw_per hw_int (-ε) (2 * π * N + ε)
    have htrans : IntegrableOn (fun q : ℝ × ℝ => extE lo hi w (q.1 - u, q.2 - v))
        (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi) volume := by
      refine integrableOn_sub_right_iff (f := extE lo hi w) (a := (u, v))
        (s := Ioc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi) |>.2 ?_
      have hext_int : IntegrableOn (extE lo hi w) (Icc (-ε) (2 * π * N + ε) ×ˢ Icc (-hi - ε) (hi + ε)) volume := by
        have h1 : IntegrableOn (extE lo hi w) (Icc (-ε) (2 * π * N + ε) ×ˢ symE lo hi) volume :=
          hw_box.congr_fun (fun p hp => by dsimp only [extE]; simp only [hp.2, ↓reduceIte])
            (measurableSet_Icc.prod (measurableSet_symE hlo))
        have h2 : IntegrableOn (extE lo hi w)
            ((Icc (-ε) (2 * π * N + ε) ×ˢ Icc (-hi - ε) (hi + ε)) \ (Icc (-ε) (2 * π * N + ε) ×ˢ symE lo hi)) volume := by
          refine (integrableOn_zero (μ := volume) (s := _)).congr_fun (fun p hp => ?_)
            ((measurableSet_Icc.prod measurableSet_Icc).diff (measurableSet_Icc.prod (measurableSet_symE hlo)))
          have hny : p.2 ∉ symE lo hi := fun hy => hp.2 ⟨hp.1.1, hy⟩
          dsimp only [extE]; simp only [hny, ↓reduceIte]
        exact (h1.union h2).mono_set fun p hp => by
          by_cases hmem : p ∈ Icc (-ε) (2 * π * N + ε) ×ˢ symE lo hi
          · exact Or.inl hmem
          · exact Or.inr ⟨hp, hmem⟩
      refine hext_int.mono_set ?_
      rintro ⟨x, y⟩ ⟨⟨x', y'⟩, ⟨⟨hx1, hx2⟩, hy'⟩, hxy⟩
      have hx' : x' - u = x := congrArg Prod.fst hxy
      have hy'' : y' - v = y := congrArg Prod.snd hxy
      exact ⟨⟨by linarith [hu.2], by linarith [hu.1]⟩,
        ⟨by linarith [(abs_le.1 hy'.2).1, hv.2], by linarith [(abs_le.1 hy'.2).2, hv.1]⟩⟩
    refine (htrans.norm.const_mul Mφ).mono' (htrans.aestronglyMeasurable.mul hφ_cont.aestronglyMeasurable) ?_
    filter_upwards with q
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm Mφ]
    exact mul_le_mul_of_nonneg_left (hMφ q) (abs_nonneg _)
  have hint_rhs : Integrable (fun q => w q * extE lo hi φ (q.1 + u, q.2 + v)) (cylMeas N lo hi) := by
    rw [hmeas_eq]
    have hmeas_φ : AEStronglyMeasurable (fun q : ℝ × ℝ => extE lo hi φ (q.1 + u, q.2 + v))
        (volume.restrict (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi)) := by
      have hcomp : Measurable (fun q : ℝ × ℝ => (q.1 + u, q.2 + v)) :=
        (measurable_fst.add measurable_const).prodMk (measurable_snd.add measurable_const)
      have hm : Measurable (extE lo hi φ) :=
        Measurable.ite ((measurableSet_symE hlo).preimage measurable_snd) hφ_cont.measurable measurable_const
      exact (hm.comp hcomp).aestronglyMeasurable
    refine (hw_int.norm.const_mul Mφ).mono' (hw_int.aestronglyMeasurable.mul hmeas_φ) ?_
    filter_upwards with q
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm Mφ]
    have hbd : |extE lo hi φ (q.1 + u, q.2 + v)| ≤ Mφ := by
      dsimp only [extE]; split_ifs
      · exact hMφ _
      · simpa using hMφ0
    exact mul_le_mul_of_nonneg_left hbd (abs_nonneg _)
  rw [cylMeas, integral_prod_symm _ hint_lhs, integral_prod_symm _ hint_rhs]
  have hL_allY : (∫ y in symE lo hi, ∫ x in Ioc (0 : ℝ) (2 * π * N), extE lo hi w (x - u, y - v) * φ (x, y)) =
      ∫ y : ℝ, ∫ x in Ioc (0 : ℝ) (2 * π * N), extE lo hi w (x - u, y - v) * φ (x, y) := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_
    have hφ0 : ∀ x, φ (x, y) = 0 := fun x => by
      apply hφ_supp (x, y)
      by_contra hnot; push Not at hnot
      exact hy ⟨by linarith, by linarith⟩
    simp [hφ0]
  have hshift_y := integral_add_right_eq_self (μ := volume)
    (fun y : ℝ => ∫ x in Ioc (0 : ℝ) (2 * π * N), extE lo hi w (x - u, y - v) * φ (x, y)) v
  rw [hL_allY, ← hshift_y]
  have hR_allY : (∫ y in symE lo hi, ∫ x in Ioc (0 : ℝ) (2 * π * N), w (x, y) * extE lo hi φ (x + u, y + v)) =
      ∫ y : ℝ, ∫ x in Ioc (0 : ℝ) (2 * π * N), extE lo hi w (x, y) * φ (x + u, y + v) := by
    have hR1 : (∫ y in symE lo hi, ∫ x in Ioc (0 : ℝ) (2 * π * N), extE lo hi w (x, y) * φ (x + u, y + v)) =
        ∫ y : ℝ, ∫ x in Ioc (0 : ℝ) (2 * π * N), extE lo hi w (x, y) * φ (x + u, y + v) := by
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_
      have h0 : ∀ x, extE lo hi w (x, y) = 0 := fun x => by dsimp only [extE]; simp only [hy, ↓reduceIte]
      simp [h0]
    rw [← hR1]
    refine setIntegral_congr_fun (measurableSet_symE hlo) fun y hy =>
      setIntegral_congr_fun measurableSet_Ioc fun x _ => ?_
    dsimp only [extE]
    simp only [hy, ↓reduceIte]
    by_cases hy2 : y + v ∈ symE lo hi
    · simp only [hy2, ↓reduceIte]
    · simp only [hy2, ↓reduceIte]
      have hφ0 : φ (x + u, y + v) = 0 := by
        apply hφ_supp (x + u, y + v)
        by_contra hnot; push Not at hnot
        exact hy2 ⟨by linarith, by linarith⟩
      rw [hφ0, mul_zero]
  rw [hR_allY]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only
  simp_rw [add_sub_cancel_right]
  have hper_f : ∀ x, extE lo hi w (x + 2 * π * N, y) * φ ((x + 2 * π * N) + u, y + v) =
      extE lo hi w (x, y) * φ (x + u, y + v) := fun x => by
    have hw' : extE lo hi w (x + 2 * π * N, y) = extE lo hi w (x, y) := by
      dsimp only [extE]; split_ifs with hy
      · exact hw_per (x, y)
      · rfl
    have hφ' : φ ((x + 2 * π * N) + u, y + v) = φ (x + u, y + v) := by
      rw [show (x + 2 * π * N) + u = (x + u) + 2 * π * N by ring]; exact hφ_per (x + u, y + v)
    rw [hw', hφ']
  have hsh := hper_x_int (fun x => extE lo hi w (x, y) * φ (x + u, y + v)) u hper_f
  simpa [sub_add_cancel] using hsh

/-- Self-adjointness of `moll2D` on `cylMeas N lo hi` when `φ` is `PerXRaw N`, `Continuous`, and
supported strictly inside `{lo + δ < |y| < hi - δ}` (`0 < ε < δ / 2`). -/
theorem integral_moll2D_mul_eq {N lo hi δ ε : ℝ} (hN : 0 < N) (hlo : 0 < lo) (hδ : 0 < δ)
    (hε : 0 < ε) (hεδ : ε < δ / 2)
    {w φ : ℝ × ℝ → ℝ} (hw_per : PerXRaw N w)
    (hw_int : IntegrableOn w (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi) volume)
    (hφ_per : PerXRaw N φ) (hφ_cont : Continuous φ)
    (hφ_supp : ∀ q : ℝ × ℝ, |q.2| ≤ lo + δ ∨ hi - δ ≤ |q.2| → φ q = 0) :
    (∫ q, moll2D lo hi ε w q * φ q ∂(cylMeas N lo hi)) =
      ∫ q, w q * moll2D lo hi ε φ q ∂(cylMeas N lo hi) := by
  have hmeas_eq : cylMeas N lo hi = volume.restrict (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi) := by
    rw [cylMeas, Measure.prod_restrict, Measure.volume_eq_prod]
  have hφ_bd : ∃ Mφ ≥ 0, ∀ q : ℝ × ℝ, |φ q| ≤ Mφ := by
    obtain ⟨M, hM⟩ := (isCompact_Icc.prod (isCompact_Icc (a := -hi) (b := hi))).exists_bound_of_continuousOn
      (s := Icc (0 : ℝ) (2 * π * N) ×ˢ Icc (-hi) hi) hφ_cont.continuousOn
    refine ⟨max M 0, le_max_right _ _, fun q => ?_⟩
    by_cases hy : |q.2| ≤ hi
    · have hL : 0 < 2 * π * N := by positivity
      let k : ℤ := ⌊q.1 / (2 * π * N)⌋
      let x₀ : ℝ := q.1 - (k : ℝ) * (2 * π * N)
      have hx₀ : x₀ ∈ Icc (0 : ℝ) (2 * π * N) := by
        constructor
        · have := (le_div_iff₀ hL).1 (Int.floor_le (q.1 / (2 * π * N))); linarith
        · have := (div_lt_iff₀ hL).1 (Int.lt_floor_add_one (q.1 / (2 * π * N))); linarith
      have hper_k : φ (x₀, q.2) = φ q := by
        have h := perXRaw_add_int hφ_per k (x₀, q.2)
        rw [show x₀ + (k : ℝ) * (2 * π * N) = q.1 by dsimp only [x₀]; ring] at h; exact h.symm
      rw [← hper_k]
      have := (hM (x₀, q.2) ⟨hx₀, abs_le.1 hy⟩).trans (le_max_left M 0)
      rwa [Real.norm_eq_abs] at this
    · push Not at hy
      rw [hφ_supp q (Or.inr (by linarith)), abs_zero]; exact le_max_right _ _
  obtain ⟨Mφ, hMφ0, hMφ⟩ := hφ_bd
  obtain ⟨Mb, hMb⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (-ε) ε) (bumpEps_contDiff ε).continuous.continuousOn
  have hMb_le : ∀ t ∈ Icc (-ε) ε, bumpEps ε t ≤ max Mb 0 := fun t ht => by
    have := (hMb t ht).trans (le_max_left Mb 0)
    rwa [Real.norm_eq_abs, abs_of_nonneg (bumpEps_nonneg hε t)] at this
  set μq := cylMeas N lo hi
  have : SFinite μq := by rw [hmeas_eq]; infer_instance
  set μuv : Measure (ℝ × ℝ) := volume.restrict (Icc (-ε) ε ×ˢ Icc (-ε) ε)
  have : IsFiniteMeasure μuv := by
    dsimp only [μuv]; exact ⟨by
      rw [Measure.restrict_apply_univ, Measure.volume_eq_prod, Measure.prod_prod]
      exact ENNReal.mul_lt_top (by simp) (by simp)⟩
  have hμuv_prod : μuv = (volume.restrict (Icc (-ε) ε)).prod (volume.restrict (Icc (-ε) ε)) := by
    dsimp only [μuv]; rw [Measure.prod_restrict, Measure.volume_eq_prod]
  -- Now apply Fubini to swap `∫ q ∂μq` and `∫ (u, v) ∂μuv`!
  have h_ext_aesm : AEStronglyMeasurable (extE lo hi w) volume := by
    have hL : 0 < 2 * π * N := by positivity
    have hcov : (univ : Set (ℝ × ℝ)) =
        (⋃ k : ℤ, Icc ((k : ℝ) * (2 * π * N)) (((k : ℝ) + 1) * (2 * π * N)) ×ˢ symE lo hi) ∪
        ((univ : Set ℝ) ×ˢ (symE lo hi)ᶜ) := by
      ext ⟨x, y⟩; simp only [mem_univ, true_iff, mem_union, mem_iUnion, mem_prod, mem_Icc, mem_compl_iff]
      by_cases hy : y ∈ symE lo hi
      · refine Or.inl ⟨⌊x / (2 * π * N)⌋, ⟨?_, ?_⟩, hy⟩
        · exact (le_div_iff₀ hL).1 (Int.floor_le _)
        · exact ((div_lt_iff₀ hL).1 (Int.lt_floor_add_one _)).le
      · exact Or.inr ⟨trivial, hy⟩
    have h1 : AEStronglyMeasurable (extE lo hi w) (volume.restrict
        ((⋃ k : ℤ, Icc ((k : ℝ) * (2 * π * N)) (((k : ℝ) + 1) * (2 * π * N)) ×ˢ symE lo hi) ∪
          ((univ : Set ℝ) ×ˢ (symE lo hi)ᶜ))) := by
      refine aestronglyMeasurable_union_iff.2 ⟨?_, ?_⟩
      · refine aestronglyMeasurable_iUnion_iff.2 fun k => ?_
        have hb := integrableOn_perX_box hN hlo hw_per hw_int ((k : ℝ) * (2 * π * N)) (((k : ℝ) + 1) * (2 * π * N))
        exact hb.aestronglyMeasurable.congr (ae_restrict_of_forall_mem (measurableSet_Icc.prod (measurableSet_symE hlo))
          fun p hp => by dsimp only [extE]; simp only [hp.2, ↓reduceIte])
      · exact (aestronglyMeasurable_const (b := (0 : ℝ))).congr
          (ae_restrict_of_forall_mem (MeasurableSet.univ.prod (measurableSet_symE hlo).compl)
            fun p hp => by dsimp only [extE]; simp only [show p.2 ∉ symE lo hi from hp.2, ↓reduceIte])
    rwa [← hcov, Measure.restrict_univ] at h1
  have hsub_qmp : QuasiMeasurePreserving (fun p : (ℝ × ℝ) × (ℝ × ℝ) => (p.1.1 - p.2.1, p.1.2 - p.2.2))
      (μq.prod μuv) volume := by
    have hm_sub : Measurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) => (p.1.1 - p.2.1, p.1.2 - p.2.2)) :=
      ((measurable_fst.comp measurable_fst).sub (measurable_fst.comp measurable_snd)).prodMk
        ((measurable_snd.comp measurable_fst).sub (measurable_snd.comp measurable_snd))
    refine ⟨hm_sub.aemeasurable, Measure.AbsolutelyContinuous.mk fun s hs hvol0 => ?_⟩
    rw [Measure.map_apply hm_sub hs]
    have hle : (μq.prod μuv) ((fun p : (ℝ × ℝ) × (ℝ × ℝ) => (p.1.1 - p.2.1, p.1.2 - p.2.2)) ⁻¹' s) ≤
        (volume.prod volume) ((fun p : (ℝ × ℝ) × (ℝ × ℝ) => (p.1.1 - p.2.1, p.1.2 - p.2.2)) ⁻¹' s) := by
      have hμle : μq.prod μuv ≤ volume.prod volume := by
        rw [hmeas_eq]; exact Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self
      exact hμle _
    have hzero : (volume.prod volume) ((fun p : (ℝ × ℝ) × (ℝ × ℝ) => (p.1.1 - p.2.1, p.1.2 - p.2.2)) ⁻¹' s) = 0 := by
      rw [Measure.prod_apply_symm (hm_sub hs)]
      have hslice : ∀ uv : ℝ × ℝ, volume ((fun q : ℝ × ℝ => (q, uv)) ⁻¹'
          ((fun p : (ℝ × ℝ) × (ℝ × ℝ) => (p.1.1 - p.2.1, p.1.2 - p.2.2)) ⁻¹' s)) = 0 := fun uv => by
        have hpre : ((fun q : ℝ × ℝ => (q, uv)) ⁻¹'
            ((fun p : (ℝ × ℝ) × (ℝ × ℝ) => (p.1.1 - p.2.1, p.1.2 - p.2.2)) ⁻¹' s)) =
            (fun q : ℝ × ℝ => q - uv) ⁻¹' s := by
          ext ⟨x, y⟩; rfl
        rw [hpre, (measurePreserving_sub_right volume uv).measure_preimage hs.nullMeasurableSet, hvol0]
      simp [hslice]
    exact le_antisymm (hle.trans hzero.le) bot_le
  have hF_meas_L : AEStronglyMeasurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
      bumpEps ε p.2.1 * bumpEps ε p.2.2 * extE lo hi w (p.1.1 - p.2.1, p.1.2 - p.2.2) * φ p.1)
      (μq.prod μuv) := by
    have h1 : Continuous (fun p : (ℝ × ℝ) × (ℝ × ℝ) => bumpEps ε p.2.1 * bumpEps ε p.2.2) :=
      ((bumpEps_contDiff ε).continuous.comp (continuous_fst.comp continuous_snd)).mul
        ((bumpEps_contDiff ε).continuous.comp (continuous_snd.comp continuous_snd))
    exact ((h1.aestronglyMeasurable.mul (h_ext_aesm.comp_quasiMeasurePreserving hsub_qmp)).mul
      (hφ_cont.comp continuous_fst).aestronglyMeasurable)
  have hF_int_L : Integrable (fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
      bumpEps ε p.2.1 * bumpEps ε p.2.2 * extE lo hi w (p.1.1 - p.2.1, p.1.2 - p.2.2) * φ p.1)
      (μq.prod μuv) := by
    have hw_box : IntegrableOn w (Icc (-ε) (2 * π * N + ε) ×ˢ symE lo hi) volume :=
      integrableOn_perX_box hN hlo hw_per hw_int (-ε) (2 * π * N + ε)
    rw [integrable_prod_iff' hF_meas_L]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)] with uv huv
      have hslice_int : Integrable (fun q => extE lo hi w (q.1 - uv.1, q.2 - uv.2) * φ q) μq := by
        rw [hmeas_eq]
        have htrans : IntegrableOn (fun q : ℝ × ℝ => extE lo hi w (q.1 - uv.1, q.2 - uv.2))
            (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi) volume := by
          refine (integrableOn_sub_right_iff (f := extE lo hi w) (a := uv)
            (s := Ioc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi)).2 ?_
          have h1 : IntegrableOn (extE lo hi w) (Icc (-ε) (2 * π * N + ε) ×ˢ symE lo hi) volume :=
            hw_box.congr_fun (fun p hp => by dsimp only [extE]; simp only [hp.2, ↓reduceIte])
              (measurableSet_Icc.prod (measurableSet_symE hlo))
          have h2 : IntegrableOn (extE lo hi w)
              ((Icc (-ε) (2 * π * N + ε) ×ˢ Icc (-hi - ε) (hi + ε)) \ (Icc (-ε) (2 * π * N + ε) ×ˢ symE lo hi)) volume :=
            (integrableOn_zero (μ := volume) (s := _)).congr_fun (fun p hp => by
              dsimp only [extE]; simp only [show p.2 ∉ symE lo hi from fun hy => hp.2 ⟨hp.1.1, hy⟩, ↓reduceIte])
              ((measurableSet_Icc.prod measurableSet_Icc).diff (measurableSet_Icc.prod (measurableSet_symE hlo)))
          refine (h1.union h2).mono_set ?_
          rintro ⟨x, y⟩ ⟨⟨x', y'⟩, ⟨⟨hx1, hx2⟩, hy'⟩, hxy⟩
          have hx' : x' - uv.1 = x := congrArg Prod.fst hxy
          have hy'' : y' - uv.2 = y := congrArg Prod.snd hxy
          have hmem_box : (x, y) ∈ Icc (-ε) (2 * π * N + ε) ×ˢ Icc (-hi - ε) (hi + ε) :=
            ⟨⟨by linarith [huv.1.2], by linarith [huv.1.1]⟩,
              ⟨by linarith [(abs_le.1 hy'.2).1, huv.2.2], by linarith [(abs_le.1 hy'.2).2, huv.2.1]⟩⟩
          by_cases hmem : (x, y) ∈ Icc (-ε) (2 * π * N + ε) ×ˢ symE lo hi
          · exact Or.inl hmem
          · exact Or.inr ⟨hmem_box, hmem⟩
        refine (htrans.norm.const_mul Mφ).mono' (htrans.aestronglyMeasurable.mul hφ_cont.aestronglyMeasurable) ?_
        filter_upwards with q
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm Mφ]
        exact mul_le_mul_of_nonneg_left (hMφ q) (abs_nonneg _)
      exact (hslice_int.const_mul (bumpEps ε uv.1 * bumpEps ε uv.2)).congr (Eventually.of_forall fun q => by ring)
    · have hmeas_int : AEStronglyMeasurable (fun uv : ℝ × ℝ =>
          ∫ q, ‖bumpEps ε uv.1 * bumpEps ε uv.2 * extE lo hi w (q.1 - uv.1, q.2 - uv.2) * φ q‖ ∂μq) μuv :=
        (hF_meas_L.norm.prod_swap).integral_prod_right'
      refine (integrable_const ((max Mb 0) ^ 2 * Mφ * ∫ p in Icc (-ε) (2 * π * N + ε) ×ˢ symE lo hi, |w p|)).mono'
        hmeas_int ?_
      filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)] with uv huv
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      have hbd1 : (∫ q, ‖bumpEps ε uv.1 * bumpEps ε uv.2 * extE lo hi w (q.1 - uv.1, q.2 - uv.2) * φ q‖ ∂μq) ≤
          ((max Mb 0) ^ 2 * Mφ) * ∫ q, |extE lo hi w (q.1 - uv.1, q.2 - uv.2)| ∂μq := by
        rw [← integral_const_mul]
        have htrans_abs : Integrable (fun q => |extE lo hi w (q.1 - uv.1, q.2 - uv.2)|) μq := by
          rw [hmeas_eq]
          have h1 : IntegrableOn (extE lo hi w) (Icc (-ε) (2 * π * N + ε) ×ˢ symE lo hi) volume :=
            hw_box.congr_fun (fun p hp => by dsimp only [extE]; simp only [hp.2, ↓reduceIte])
              (measurableSet_Icc.prod (measurableSet_symE hlo))
          have h2 : IntegrableOn (extE lo hi w)
              ((Icc (-ε) (2 * π * N + ε) ×ˢ Icc (-hi - ε) (hi + ε)) \ (Icc (-ε) (2 * π * N + ε) ×ˢ symE lo hi)) volume :=
            (integrableOn_zero (μ := volume) (s := _)).congr_fun (fun p hp => by
              dsimp only [extE]; simp only [show p.2 ∉ symE lo hi from fun hy => hp.2 ⟨hp.1.1, hy⟩, ↓reduceIte])
              ((measurableSet_Icc.prod measurableSet_Icc).diff (measurableSet_Icc.prod (measurableSet_symE hlo)))
          have ht := (integrableOn_sub_right_iff (f := extE lo hi w) (a := uv)
            (s := Ioc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi)).2 ((h1.union h2).mono_set (by
              rintro ⟨x, y⟩ ⟨⟨x', y'⟩, ⟨⟨hx1, hx2⟩, hy'⟩, hxy⟩
              have hx' : x' - uv.1 = x := congrArg Prod.fst hxy
              have hy'' : y' - uv.2 = y := congrArg Prod.snd hxy
              have hmb : (x, y) ∈ Icc (-ε) (2 * π * N + ε) ×ˢ Icc (-hi - ε) (hi + ε) :=
                ⟨⟨by linarith [huv.1.2], by linarith [huv.1.1]⟩,
                  ⟨by linarith [(abs_le.1 hy'.2).1, huv.2.2], by linarith [(abs_le.1 hy'.2).2, huv.2.1]⟩⟩
              by_cases hmem : (x, y) ∈ Icc (-ε) (2 * π * N + ε) ×ˢ symE lo hi
              · exact Or.inl hmem
              · exact Or.inr ⟨hmb, hmem⟩))
          exact ht.abs
        have hlhs_int : Integrable (fun q => ‖bumpEps ε uv.1 * bumpEps ε uv.2 * extE lo hi w (q.1 - uv.1, q.2 - uv.2) * φ q‖) μq := by
          refine (htrans_abs.const_mul ((max Mb 0) ^ 2 * Mφ)).mono' ?_ ?_
          · have hcomp := h_ext_aesm.comp_quasiMeasurePreserving (measurePreserving_sub_right volume uv).quasiMeasurePreserving
            have hle : μq ≤ volume := by rw [hmeas_eq]; exact Measure.restrict_le_self
            exact (((aestronglyMeasurable_const.mul (hcomp.mono_measure hle)).mul hφ_cont.aestronglyMeasurable)).norm
          · filter_upwards with q
            rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
              abs_of_nonneg (bumpEps_nonneg hε uv.1), abs_of_nonneg (bumpEps_nonneg hε uv.2)]
            have hbb : bumpEps ε uv.1 * bumpEps ε uv.2 ≤ (max Mb 0) ^ 2 := by
              rw [sq]; exact mul_le_mul (hMb_le uv.1 huv.1) (hMb_le uv.2 huv.2) (bumpEps_nonneg hε _) (le_max_right _ _)
            calc bumpEps ε uv.1 * bumpEps ε uv.2 * |extE lo hi w (q.1 - uv.1, q.2 - uv.2)| * |φ q|
                ≤ (max Mb 0) ^ 2 * |extE lo hi w (q.1 - uv.1, q.2 - uv.2)| * Mφ :=
                  mul_le_mul (mul_le_mul_of_nonneg_right hbb (abs_nonneg _)) (hMφ q) (abs_nonneg _)
                    (mul_nonneg (sq_nonneg _) (abs_nonneg _))
              _ = (max Mb 0) ^ 2 * Mφ * |extE lo hi w (q.1 - uv.1, q.2 - uv.2)| := by ring
        refine integral_mono hlhs_int (htrans_abs.const_mul _) fun q => ?_
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
          abs_of_nonneg (bumpEps_nonneg hε uv.1), abs_of_nonneg (bumpEps_nonneg hε uv.2)]
        have hbb : bumpEps ε uv.1 * bumpEps ε uv.2 ≤ (max Mb 0) ^ 2 := by
          rw [sq]; exact mul_le_mul (hMb_le uv.1 huv.1) (hMb_le uv.2 huv.2) (bumpEps_nonneg hε _) (le_max_right _ _)
        calc bumpEps ε uv.1 * bumpEps ε uv.2 * |extE lo hi w (q.1 - uv.1, q.2 - uv.2)| * |φ q|
            ≤ (max Mb 0) ^ 2 * |extE lo hi w (q.1 - uv.1, q.2 - uv.2)| * Mφ :=
              mul_le_mul (mul_le_mul_of_nonneg_right hbb (abs_nonneg _)) (hMφ q) (abs_nonneg _)
                (mul_nonneg (sq_nonneg _) (abs_nonneg _))
          _ = (max Mb 0) ^ 2 * Mφ * |extE lo hi w (q.1 - uv.1, q.2 - uv.2)| := by ring
      have hbd2 : (∫ q, |extE lo hi w (q.1 - uv.1, q.2 - uv.2)| ∂μq) ≤
          ∫ p in Icc (-ε) (2 * π * N + ε) ×ˢ symE lo hi, |w p| := by
        rw [hmeas_eq]
        have hchg := setIntegral_sub_right_vol (f := fun p => |extE lo hi w p|) (s := Ioc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi) uv
        change (∫ q in Ioc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi, |extE lo hi w (q - uv)|) ≤ _
        rw [hchg]
        have hsub_dom : ((fun q : ℝ × ℝ => q - uv) '' (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi)) ∩
            (univ ×ˢ symE lo hi) ⊆ Icc (-ε) (2 * π * N + ε) ×ˢ symE lo hi := by
          rintro ⟨x, y⟩ ⟨⟨⟨x', y'⟩, ⟨⟨hx1, hx2⟩, _⟩, hxy⟩, ⟨_, hy⟩⟩
          have hx' : x' - uv.1 = x := congrArg Prod.fst hxy
          exact ⟨⟨by linarith [huv.1.2], by linarith [huv.1.1]⟩, hy⟩
        have hsplit_zero : (∫ p in (fun q : ℝ × ℝ => q - uv) '' (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi),
              |extE lo hi w p|) =
            ∫ p in ((fun q : ℝ × ℝ => q - uv) '' (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi)) ∩ (univ ×ˢ symE lo hi),
              |w p| := by
          have hmeas_img : MeasurableSet ((fun q : ℝ × ℝ => q - uv) '' (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi)) :=
            (measurableEmbedding_subRight uv).measurableSet_image.2 (measurableSet_Ioc.prod (measurableSet_symE hlo))
          have h1 : (∫ p in (fun q : ℝ × ℝ => q - uv) '' (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi),
                |extE lo hi w p|) =
              ∫ p in ((fun q : ℝ × ℝ => q - uv) '' (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi)) ∩ (univ ×ˢ symE lo hi),
                |extE lo hi w p| := by
            refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero hmeas_img.nullMeasurableSet inter_subset_left
              (Eventually.of_forall fun p hp => ?_)
            have hny : p.2 ∉ symE lo hi := fun hy => hp.2 ⟨hp.1, mem_univ _, hy⟩
            dsimp only [extE]; simp only [hny, ↓reduceIte, abs_zero]
          rw [h1]
          refine setIntegral_congr_fun
            (hmeas_img.inter (MeasurableSet.univ.prod (measurableSet_symE hlo))) fun p hp => ?_
          dsimp only [extE]; simp only [hp.2.2, ↓reduceIte]
        rw [hsplit_zero]
        exact setIntegral_mono_set hw_box.abs (Eventually.of_forall fun _ => abs_nonneg _)
          (Eventually.of_forall hsub_dom)
      exact hbd1.trans (mul_le_mul_of_nonneg_left hbd2 (mul_nonneg (sq_nonneg _) hMφ0))
  have hF_int_R : Integrable (fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
      bumpEps ε p.2.1 * bumpEps ε p.2.2 * (w p.1 * extE lo hi φ (p.1.1 + p.2.1, p.1.2 + p.2.2)))
      (μq.prod μuv) := by
    have hmeas_φ : Measurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) => extE lo hi φ (p.1.1 + p.2.1, p.1.2 + p.2.2)) := by
      have hm : Measurable (extE lo hi φ) :=
        Measurable.ite ((measurableSet_symE hlo).preimage measurable_snd) hφ_cont.measurable measurable_const
      exact hm.comp (((measurable_fst.comp measurable_fst).add (measurable_fst.comp measurable_snd)).prodMk
        ((measurable_snd.comp measurable_fst).add (measurable_snd.comp measurable_snd)))
    have h1 : Continuous (fun p : (ℝ × ℝ) × (ℝ × ℝ) => bumpEps ε p.2.1 * bumpEps ε p.2.2) :=
      ((bumpEps_contDiff ε).continuous.comp (continuous_fst.comp continuous_snd)).mul
        ((bumpEps_contDiff ε).continuous.comp (continuous_snd.comp continuous_snd))
    have hw_aesm : AEStronglyMeasurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) => w p.1) (μq.prod μuv) := by
      have hw_μq : AEStronglyMeasurable w μq := by rw [hmeas_eq]; exact hw_int.aestronglyMeasurable
      exact hw_μq.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
    have hbd_int : Integrable (fun p : (ℝ × ℝ) × (ℝ × ℝ) => ((max Mb 0) ^ 2 * Mφ) * ‖w p.1‖) (μq.prod μuv) := by
      have hw_n : Integrable (fun q => ‖w q‖) μq := by rw [hmeas_eq]; exact hw_int.norm
      exact (hw_n.comp_fst μuv).const_mul _
    refine hbd_int.mono' (h1.aestronglyMeasurable.mul (hw_aesm.mul hmeas_φ.aestronglyMeasurable)) ?_
    have hmem : ∀ᵐ p ∂(μq.prod μuv), p.2 ∈ Icc (-ε) ε ×ˢ Icc (-ε) ε := by
      have h1' : ∀ᵐ uv ∂μuv, uv ∈ Icc (-ε) ε ×ˢ Icc (-ε) ε :=
        ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)
      exact Measure.quasiMeasurePreserving_snd.ae h1'
    filter_upwards [hmem] with p hp
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg (bumpEps_nonneg hε _),
      abs_of_nonneg (bumpEps_nonneg hε _), ← Real.norm_eq_abs (w p.1)]
    have hbb : bumpEps ε p.2.1 * bumpEps ε p.2.2 ≤ (max Mb 0) ^ 2 := by
      rw [sq]; exact mul_le_mul (hMb_le _ hp.1) (hMb_le _ hp.2) (bumpEps_nonneg hε _) (le_max_right _ _)
    have hφe : |extE lo hi φ (p.1.1 + p.2.1, p.1.2 + p.2.2)| ≤ Mφ := by
      dsimp only [extE]; split_ifs
      · exact hMφ _
      · simpa using hMφ0
    calc bumpEps ε p.2.1 * bumpEps ε p.2.2 * (‖w p.1‖ * |extE lo hi φ (p.1.1 + p.2.1, p.1.2 + p.2.2)|)
        ≤ (max Mb 0) ^ 2 * (‖w p.1‖ * Mφ) :=
          mul_le_mul hbb (mul_le_mul_of_nonneg_left hφe (norm_nonneg _))
            (mul_nonneg (norm_nonneg _) (abs_nonneg _)) (sq_nonneg _)
      _ = (max Mb 0) ^ 2 * Mφ * ‖w p.1‖ := by ring
  have hLHS_fub : (∫ q, moll2D lo hi ε w q * φ q ∂μq) =
      ∫ uv, bumpEps ε uv.1 * bumpEps ε uv.2 *
        ∫ q, extE lo hi w (q.1 - uv.1, q.2 - uv.2) * φ q ∂μq ∂μuv := by
    have h1 : (∫ q, moll2D lo hi ε w q * φ q ∂μq) =
        ∫ q, (∫ uv, bumpEps ε uv.1 * bumpEps ε uv.2 * extE lo hi w (q.1 - uv.1, q.2 - uv.2) * φ q ∂μuv) ∂μq := by
      refine integral_congr_ae ?_
      filter_upwards [hF_int_L.prod_right_ae] with q hq
      dsimp only [moll2D]
      rw [← integral_mul_const]
      have hrew : (fun u => (∫ v in Icc (-ε) ε, bumpEps ε u * bumpEps ε v * extE lo hi w (q.1 - u, q.2 - v)) * φ q) =
          fun u => ∫ v in Icc (-ε) ε, bumpEps ε u * bumpEps ε v * extE lo hi w (q.1 - u, q.2 - v) * φ q :=
        funext fun u => (integral_mul_const _ _).symm
      rw [hrew, hμuv_prod, integral_prod _ (by rwa [← hμuv_prod])]
    rw [h1, integral_integral_swap hF_int_L]
    refine integral_congr_ae (Eventually.of_forall fun uv => ?_)
    dsimp only
    have hrew : (fun q => bumpEps ε uv.1 * bumpEps ε uv.2 * extE lo hi w (q.1 - uv.1, q.2 - uv.2) * φ q) =
        fun q => (bumpEps ε uv.1 * bumpEps ε uv.2) * (extE lo hi w (q.1 - uv.1, q.2 - uv.2) * φ q) :=
      funext fun _ => by ring
    rw [hrew, integral_const_mul]
  have hRHS_fub : (∫ q, w q * moll2D lo hi ε φ q ∂μq) =
      ∫ uv, bumpEps ε uv.1 * bumpEps ε uv.2 *
        ∫ q, w q * extE lo hi φ (q.1 + uv.1, q.2 + uv.2) ∂μq ∂μuv := by
    have hmoll_even : ∀ q : ℝ × ℝ, moll2D lo hi ε φ q =
        ∫ uv, bumpEps ε uv.1 * bumpEps ε uv.2 * extE lo hi φ (q.1 + uv.1, q.2 + uv.2) ∂μuv := fun q => by
      dsimp only [moll2D]
      have hset_neg : (-Icc (-ε) ε : Set ℝ) = Icc (-ε) ε := by
        ext t; simp only [Set.mem_neg, mem_Icc]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
      have hneg_v : ∀ u : ℝ, (∫ v in Icc (-ε) ε, bumpEps ε u * bumpEps ε v * extE lo hi φ (q.1 - u, q.2 - v)) =
          ∫ v in Icc (-ε) ε, bumpEps ε u * bumpEps ε v * extE lo hi φ (q.1 - u, q.2 + v) := fun u => by
        have h1 := setIntegral_neg_vol (f := fun v => bumpEps ε u * bumpEps ε v * extE lo hi φ (q.1 - u, q.2 + v))
          (s := Icc (-ε) ε)
        rw [hset_neg] at h1
        rw [← h1]
        refine setIntegral_congr_fun measurableSet_Icc fun v _ => by
          rw [bumpEps_even, show q.2 + -v = q.2 - v by ring]
      simp_rw [hneg_v]
      have hneg_u : (∫ u in Icc (-ε) ε, ∫ v in Icc (-ε) ε, bumpEps ε u * bumpEps ε v * extE lo hi φ (q.1 - u, q.2 + v)) =
          ∫ u in Icc (-ε) ε, ∫ v in Icc (-ε) ε, bumpEps ε u * bumpEps ε v * extE lo hi φ (q.1 + u, q.2 + v) := by
        have h1 := setIntegral_neg_vol
          (f := fun u => ∫ v in Icc (-ε) ε, bumpEps ε u * bumpEps ε v * extE lo hi φ (q.1 + u, q.2 + v))
          (s := Icc (-ε) ε)
        rw [hset_neg] at h1
        rw [← h1]
        refine setIntegral_congr_fun measurableSet_Icc fun u _ =>
          setIntegral_congr_fun measurableSet_Icc fun v _ => by
            rw [bumpEps_even, show q.1 + -u = q.1 - u by ring]
      rw [hneg_u, hμuv_prod]
      have hint_uv : Integrable (fun uv : ℝ × ℝ =>
          bumpEps ε uv.1 * bumpEps ε uv.2 * extE lo hi φ (q.1 + uv.1, q.2 + uv.2)) μuv := by
        have hm : Measurable (fun uv : ℝ × ℝ => extE lo hi φ (q.1 + uv.1, q.2 + uv.2)) := by
          have hme : Measurable (extE lo hi φ) :=
            Measurable.ite ((measurableSet_symE hlo).preimage measurable_snd) hφ_cont.measurable measurable_const
          exact hme.comp ((measurable_const.add measurable_fst).prodMk (measurable_const.add measurable_snd))
        refine (integrable_const ((max Mb 0) ^ 2 * Mφ)).mono'
          ((((bumpEps_contDiff ε).continuous.comp continuous_fst).mul
            ((bumpEps_contDiff ε).continuous.comp continuous_snd)).aestronglyMeasurable.mul hm.aestronglyMeasurable) ?_
        filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)] with uv huv
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (bumpEps_nonneg hε _), abs_of_nonneg (bumpEps_nonneg hε _)]
        have hbb : bumpEps ε uv.1 * bumpEps ε uv.2 ≤ (max Mb 0) ^ 2 := by
          rw [sq]; exact mul_le_mul (hMb_le _ huv.1) (hMb_le _ huv.2) (bumpEps_nonneg hε _) (le_max_right _ _)
        have hφe : |extE lo hi φ (q.1 + uv.1, q.2 + uv.2)| ≤ Mφ := by
          dsimp only [extE]; split_ifs
          · exact hMφ _
          · simpa using hMφ0
        exact mul_le_mul hbb hφe (abs_nonneg _) (sq_nonneg _)
      exact (integral_prod _ (by rwa [← hμuv_prod])).symm
    have h1 : (∫ q, w q * moll2D lo hi ε φ q ∂μq) =
        ∫ q, (∫ uv, bumpEps ε uv.1 * bumpEps ε uv.2 * (w q * extE lo hi φ (q.1 + uv.1, q.2 + uv.2)) ∂μuv) ∂μq := by
      refine integral_congr_ae (Eventually.of_forall fun q => ?_)
      dsimp only
      rw [hmoll_even q, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun uv => by ring)
    rw [h1, integral_integral_swap hF_int_R]
    refine integral_congr_ae (Eventually.of_forall fun uv => ?_)
    dsimp only
    rw [integral_const_mul]
  rw [hLHS_fub, hRHS_fub]
  refine setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc) fun uv huv => ?_
  rw [moll2D_shift_uv hN hlo hδ hε hεδ hMφ0 hw_per hw_int hφ_per hφ_cont hMφ hφ_supp huv.1 huv.2]

end SQG.Cyl
