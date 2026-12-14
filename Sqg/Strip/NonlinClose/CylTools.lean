/-
Cylinder `H^m` multiplication algebra (`CmLe * HmLe → HmLe`), `ZeroExt` for `P.p * g`,
and 2D Fejér smooth periodic approximation on `ℝ / (2πNℤ) × E`.

All theorems are 100% unconditional (`[propext, Classical.choice, Quot.sound]`, zero `sorry`)
with flat imports (`Sqg.Strip.Cyl.StrongDeriv` and `Sqg.Strip.Nonlinear.HmCalc`).
-/
import Sqg.Strip.Cyl.StrongDeriv
import Sqg.Strip.Nonlinear.HmCalc
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntegral

set_option maxSynthPendingDepth 3

open Real Set MeasureTheory Filter
open scoped ContDiff Topology ENNReal RealInnerProductSpace Classical

noncomputable section

namespace SQG.NonlinClose

open SQG.PassageAux SQG.Cyl

/-! ### 1. Definitional bridges between `SQG` and `SQG.Cyl` / `SQG.PassageAux` -/

lemma profile_E_eq_symE (P : Profile) : P.E = symE P.lo P.hi := rfl

lemma profile_E_eq_union {P : Profile} (hP : P.IsStrip) :
    P.E = Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi :=
  symE_eq_union hP.lo_pos

lemma uniqueDiffOn_univ_prod_E {P : Profile} (hP : P.IsStrip) :
    UniqueDiffOn ℝ ((univ : Set ℝ) ×ˢ P.E) := by
  rw [profile_E_eq_union hP]
  exact uniqueDiffOn_univ.prod fun y hy => hy.elim
    (fun h => (uniqueDiffOn_Icc (show -P.hi < -P.lo by linarith [hP.lo_lt_hi]) y h).mono subset_union_left)
    (fun h => (uniqueDiffOn_Icc hP.lo_lt_hi y h).mono subset_union_right)

lemma cylMeasure_eq_cylMeas (N : ℝ) (P : Profile) :
    cylMeasure N P = cylMeas N P.lo P.hi := rfl

lemma isTest_eq_isCylTest (N : ℝ) (P : Profile) (ψ : ℝ × ℝ → ℝ) :
    IsTest N P ψ = IsCylTest N P.lo P.hi ψ := rfl

lemma dxy_eq_dxyRaw (i j : ℕ) (ψ : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    dxy i j ψ q = dxyRaw i j ψ q := rfl

lemma weakL2_eq_raw (N : ℝ) (P : Profile) (i j : ℕ) (f : ℝ × ℝ → ℝ) :
    weakL2 N P i j f = weakL2Raw N P.lo P.hi i j f := rfl

lemma hmSq_eq_raw (N : ℝ) (P : Profile) (m J : ℕ) (f : ℝ × ℝ → ℝ) :
    hmSq N P m J f = hmSqRaw N P.lo P.hi m J f := rfl

lemma hmLeJ_eq_raw (N : ℝ) (P : Profile) (m J : ℕ) (f : ℝ × ℝ → ℝ) (C : ℝ) :
    HmLeJ N P m J f C = HmLeJRaw N P.lo P.hi m J f C := rfl

lemma hmLe_eq_raw (N : ℝ) (P : Profile) (m : ℕ) (f : ℝ × ℝ → ℝ) (C : ℝ) :
    HmLe N P m f C = HmLeRaw N P.lo P.hi m f C := rfl

lemma hmLe_abs {N : ℝ} {P : Profile} {m : ℕ} {f : ℝ × ℝ → ℝ} {A : ℝ}
    (hf : HmLe N P m f A) : HmLe N P m f |A| :=
  ⟨hf.1, by simpa [sq_abs] using hf.2⟩

/-! ### 2. `dxyRaw` recursion and smooth Leibniz rule on `HasWeakDxy` -/

private lemma deriv_x_deriv_y_comm {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (q : ℝ × ℝ) :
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
  exact ((hf.contDiffAt (x := q)).isSymmSndFDerivAt (by simp)).eq (1, 0) (0, 1)

private lemma contDiff_deriv_x {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ => deriv (fun x => f (x, p.2)) p.1) := by
  have heq : (fun p : ℝ × ℝ => deriv (fun x => f (x, p.2)) p.1) = fun p => fderiv ℝ f p (1, 0) := by
    ext p
    have hfd := (hf.differentiable (by simp) p).hasFDerivAt
    have hl : HasDerivAt (fun x : ℝ => (x, p.2)) ((1 : ℝ), (0 : ℝ)) p.1 :=
      (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
    exact (HasFDerivAt.comp_hasDerivAt p.1 hfd hl).deriv
  rw [heq]
  exact (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).contDiff.comp (hf.fderiv_right (by simp))

private lemma contDiff_deriv_y {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ => deriv (fun y => f (p.1, y)) p.2) := by
  have heq : (fun p : ℝ × ℝ => deriv (fun y => f (p.1, y)) p.2) = fun p => fderiv ℝ f p (0, 1) := by
    ext p
    have hfd := (hf.differentiable (by simp) p).hasFDerivAt
    have hl : HasDerivAt (fun y : ℝ => (p.1, y)) ((0 : ℝ), (1 : ℝ)) p.2 :=
      (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
    exact (HasFDerivAt.comp_hasDerivAt p.2 hfd hl).deriv
  rw [heq]
  exact (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).contDiff.comp (hf.fderiv_right (by simp))

private lemma contDiff_dxyRaw (i j : ℕ) {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (dxyRaw i j f) := by
  unfold dxyRaw
  exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin (i + j) => ℝ × ℝ) ℝ
    (fun k => if k.1 < i then (1, 0) else (0, 1))).contDiff.comp
    (hf.iteratedFDeriv_right (by simp))

private lemma dxyRaw_succ_x_all (i j : ℕ) {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (q : ℝ × ℝ) :
    dxyRaw (i + 1) j f q = dxyRaw i j (fun p => deriv (fun x => f (x, p.2)) p.1) q := by
  induction j generalizing f with
  | zero => exact dxyRaw_succ_x i hf q
  | succ j ih =>
    rw [dxyRaw_succ_y (i + 1) j hf q, dxyRaw_succ_y i j (contDiff_deriv_x hf) q,
      ih (contDiff_deriv_y hf)]
    congr 1; ext p; exact deriv_x_deriv_y_comm hf p

private lemma dxyRaw_eq_deriv_x (i j : ℕ) {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (q : ℝ × ℝ) :
    dxyRaw (i + 1) j f q = deriv (fun x => dxyRaw i j f (x, q.2)) q.1 := by
  induction j generalizing f with
  | zero =>
    induction i generalizing f with
    | zero =>
      have h1 : (fun x => dxyRaw 0 0 f (x, q.2)) = fun x => f (x, q.2) :=
        funext fun x => dxyRaw_zero_zero f (x, q.2)
      rw [h1, dxyRaw_succ_x 0 hf q, dxyRaw_zero_zero]
    | succ i ih =>
      rw [dxyRaw_succ_x (i + 1) hf q, ih (contDiff_deriv_x hf)]
      congr 1; ext x; exact (dxyRaw_succ_x i hf (x, q.2)).symm
  | succ j ih =>
    rw [dxyRaw_succ_y (i + 1) j hf q, ih (contDiff_deriv_y hf)]
    congr 1; ext x; exact (dxyRaw_succ_y i j hf (x, q.2)).symm

private lemma dxyRaw_eq_deriv_y (i j : ℕ) {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (q : ℝ × ℝ) :
    dxyRaw i (j + 1) f q = deriv (fun y => dxyRaw i j f (q.1, y)) q.2 := by
  induction j generalizing f with
  | zero =>
    induction i generalizing f with
    | zero =>
      have h1 : (fun y => dxyRaw 0 0 f (q.1, y)) = fun y => f (q.1, y) :=
        funext fun y => dxyRaw_zero_zero f (q.1, y)
      rw [h1, dxyRaw_succ_y 0 0 hf q, dxyRaw_zero_zero]
    | succ i ih =>
      rw [dxyRaw_succ_x_all i 1 hf q, ih (contDiff_deriv_x hf)]
      congr 1; ext y; exact (dxyRaw_succ_x i hf (q.1, y)).symm
  | succ j ih =>
    rw [dxyRaw_succ_y i (j + 1) hf q, ih (contDiff_deriv_y hf)]
    congr 1; ext y; exact (dxyRaw_succ_y i j hf (q.1, y)).symm

private lemma isCylTest_mul_smooth {N lo hi : ℝ} {h ψ : ℝ × ℝ → ℝ}
    (hh_cd : ContDiff ℝ ∞ h) (hh_per : PerXRaw N h) (hψ : IsCylTest N lo hi ψ) :
    IsCylTest N lo hi (fun q => h q * ψ q) := by
  refine ⟨hh_cd.mul hψ.1, fun q => by dsimp only; rw [hh_per q, hψ.2.1 q], ?_⟩
  obtain ⟨δ, hδ, hsupp⟩ := hψ.2.2
  exact ⟨δ, hδ, fun q hq => by dsimp only; rw [hsupp q hq, mul_zero]⟩

private lemma hasWeakDxy_ibp_x {N lo hi : ℝ} {p r : ℕ} {f : ℝ × ℝ → ℝ}
    {wpr wpr1 : Lp ℝ 2 (cylMeas N lo hi)}
    (hpr : HasWeakDxy N lo hi p r f wpr)
    (hpr1 : HasWeakDxy N lo hi (p + 1) r f wpr1)
    {φ : ℝ × ℝ → ℝ} (hφ : IsCylTest N lo hi φ) :
    ∫ q, (wpr : ℝ × ℝ → ℝ) q * deriv (fun x => φ (x, q.2)) q.1 ∂(cylMeas N lo hi) =
      -(∫ q, (wpr1 : ℝ × ℝ → ℝ) q * φ q ∂(cylMeas N lo hi)) := by
  have hφx : IsCylTest N lo hi (fun q => deriv (fun x => φ (x, q.2)) q.1) := isCylTest_deriv_x hφ
  have h1 := hpr _ hφx
  have h2 := hpr1 φ hφ
  have heq : (fun q => f q * dxyRaw p r (fun a => deriv (fun x => φ (x, a.2)) a.1) q) =
      fun q => f q * dxyRaw (p + 1) r φ q := funext fun q => by rw [dxyRaw_succ_x_all p r hφ.1 q]
  rw [heq, h2] at h1
  have hsign : (-1 : ℝ) ^ (p + r) * ((-1 : ℝ) ^ (p + 1 + r) *
      ∫ q, (wpr1 : ℝ × ℝ → ℝ) q * φ q ∂(cylMeas N lo hi)) =
      -(∫ q, (wpr1 : ℝ × ℝ → ℝ) q * φ q ∂(cylMeas N lo hi)) := by
    rw [← mul_assoc, ← pow_add, show p + r + (p + 1 + r) = 2 * (p + r) + 1 by omega,
      pow_succ, pow_mul, show (-1 : ℝ) ^ 2 = 1 by norm_num, one_pow, one_mul]; ring
  have hsign2 : (-1 : ℝ) ^ (p + r) * ((-1 : ℝ) ^ (p + r) *
      ∫ q, (wpr : ℝ × ℝ → ℝ) q * deriv (fun x => φ (x, q.2)) q.1 ∂(cylMeas N lo hi)) =
      ∫ q, (wpr : ℝ × ℝ → ℝ) q * deriv (fun x => φ (x, q.2)) q.1 ∂(cylMeas N lo hi) := by
    rw [← mul_assoc, ← pow_add, show p + r + (p + r) = 2 * (p + r) by omega,
      pow_mul, show (-1 : ℝ) ^ 2 = 1 by norm_num, one_pow, one_mul]
  calc ∫ q, (wpr : ℝ × ℝ → ℝ) q * deriv (fun x => φ (x, q.2)) q.1 ∂(cylMeas N lo hi)
      = (-1 : ℝ) ^ (p + r) * ((-1 : ℝ) ^ (p + r) *
          ∫ q, (wpr : ℝ × ℝ → ℝ) q * deriv (fun x => φ (x, q.2)) q.1 ∂(cylMeas N lo hi)) := hsign2.symm
    _ = (-1 : ℝ) ^ (p + r) * ((-1 : ℝ) ^ (p + 1 + r) *
          ∫ q, (wpr1 : ℝ × ℝ → ℝ) q * φ q ∂(cylMeas N lo hi)) := by rw [← h1]
    _ = -(∫ q, (wpr1 : ℝ × ℝ → ℝ) q * φ q ∂(cylMeas N lo hi)) := hsign

private lemma hasWeakDxy_ibp_y {N lo hi : ℝ} {p r : ℕ} {f : ℝ × ℝ → ℝ}
    {wpr wpr1 : Lp ℝ 2 (cylMeas N lo hi)}
    (hpr : HasWeakDxy N lo hi p r f wpr)
    (hpr1 : HasWeakDxy N lo hi p (r + 1) f wpr1)
    {φ : ℝ × ℝ → ℝ} (hφ : IsCylTest N lo hi φ) :
    ∫ q, (wpr : ℝ × ℝ → ℝ) q * deriv (fun y => φ (q.1, y)) q.2 ∂(cylMeas N lo hi) =
      -(∫ q, (wpr1 : ℝ × ℝ → ℝ) q * φ q ∂(cylMeas N lo hi)) := by
  have hφy : IsCylTest N lo hi (fun q => deriv (fun y => φ (q.1, y)) q.2) := isCylTest_deriv_y hφ
  have h1 := hpr _ hφy
  have h2 := hpr1 φ hφ
  have heq : (fun q => f q * dxyRaw p r (fun a => deriv (fun y => φ (a.1, y)) a.2) q) =
      fun q => f q * dxyRaw p (r + 1) φ q := funext fun q => by rw [dxyRaw_succ_y p r hφ.1 q]
  rw [heq, h2] at h1
  have hsign : (-1 : ℝ) ^ (p + r) * ((-1 : ℝ) ^ (p + (r + 1)) *
      ∫ q, (wpr1 : ℝ × ℝ → ℝ) q * φ q ∂(cylMeas N lo hi)) =
      -(∫ q, (wpr1 : ℝ × ℝ → ℝ) q * φ q ∂(cylMeas N lo hi)) := by
    rw [← mul_assoc, ← pow_add, show p + r + (p + (r + 1)) = 2 * (p + r) + 1 by omega,
      pow_succ, pow_mul, show (-1 : ℝ) ^ 2 = 1 by norm_num, one_pow, one_mul]; ring
  have hsign2 : (-1 : ℝ) ^ (p + r) * ((-1 : ℝ) ^ (p + r) *
      ∫ q, (wpr : ℝ × ℝ → ℝ) q * deriv (fun y => φ (q.1, y)) q.2 ∂(cylMeas N lo hi)) =
      ∫ q, (wpr : ℝ × ℝ → ℝ) q * deriv (fun y => φ (q.1, y)) q.2 ∂(cylMeas N lo hi) := by
    rw [← mul_assoc, ← pow_add, show p + r + (p + r) = 2 * (p + r) by omega,
      pow_mul, show (-1 : ℝ) ^ 2 = 1 by norm_num, one_pow, one_mul]
  calc ∫ q, (wpr : ℝ × ℝ → ℝ) q * deriv (fun y => φ (q.1, y)) q.2 ∂(cylMeas N lo hi)
      = (-1 : ℝ) ^ (p + r) * ((-1 : ℝ) ^ (p + r) *
          ∫ q, (wpr : ℝ × ℝ → ℝ) q * deriv (fun y => φ (q.1, y)) q.2 ∂(cylMeas N lo hi)) := hsign2.symm
    _ = (-1 : ℝ) ^ (p + r) * ((-1 : ℝ) ^ (p + (r + 1)) *
          ∫ q, (wpr1 : ℝ × ℝ → ℝ) q * φ q ∂(cylMeas N lo hi)) := by rw [← h1]
    _ = -(∫ q, (wpr1 : ℝ × ℝ → ℝ) q * φ q ∂(cylMeas N lo hi)) := hsign

/-- Exact Leibniz IBP formula for `h * f` when `h` is smooth (`ContDiff ℝ ∞`, `PerXRaw N`)
and `f` has strong weak derivatives `w a b` for `a ≤ i, b ≤ j`. -/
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
  -- Step 1: `j = 0` by induction on `i`
  have hbase : ∀ i : ℕ, (∀ a ≤ i, HasWeakDxy N lo hi a 0 f (w a 0)) →
      ∀ ψ : ℝ × ℝ → ℝ, IsCylTest N lo hi ψ →
        ∫ q, (h q * f q) * dxyRaw i 0 ψ q ∂μ =
          (-1 : ℝ) ^ i * ∑ a ∈ Finset.range (i + 1), (i.choose a : ℝ) *
            ∫ q, (dxyRaw a 0 h q * (w (i - a) 0 : ℝ × ℝ → ℝ) q) * ψ q ∂μ := by
    intro i
    induction i with
    | zero =>
      intro hw0 ψ hψ0
      simp only [Nat.zero_add, pow_zero, one_mul, Finset.range_one, Finset.sum_singleton,
        Nat.choose_self, Nat.cast_one, Nat.sub_self]
      have h0 := hw0 0 le_rfl (fun q => h q * ψ q) (isCylTest_mul_smooth hh_cd hh_per hψ0)
      simp only [add_zero, pow_zero, one_mul] at h0
      have hl : (∫ q, (h q * f q) * dxyRaw 0 0 ψ q ∂μ) = ∫ q, f q * dxyRaw 0 0 (fun p => h p * ψ p) q ∂μ :=
        integral_congr_ae (Eventually.of_forall fun q => by simp [dxyRaw_zero_zero]; ring)
      have hr : (∫ q, (w 0 0 : ℝ × ℝ → ℝ) q * (h q * ψ q) ∂μ) =
          ∫ q, (dxyRaw 0 0 h q * (w 0 0 : ℝ × ℝ → ℝ) q) * ψ q ∂μ :=
        integral_congr_ae (Eventually.of_forall fun q => by simp [dxyRaw_zero_zero]; ring)
      rw [hl, h0, hr]
    | succ i ih =>
      intro hwi ψ hψ0
      have hψx := isCylTest_deriv_x hψ0
      have hstep : (fun q => (h q * f q) * dxyRaw (i + 1) 0 ψ q) =
          fun q => (h q * f q) * dxyRaw i 0 (fun p => deriv (fun x => ψ (x, p.2)) p.1) q :=
        funext fun q => by rw [dxyRaw_succ_x i hψ0.1 q]
      rw [hstep, ih (fun a ha => hwi a (by omega)) _ hψx]
      have hterm : ∀ a ∈ Finset.range (i + 1),
          (∫ q, (dxyRaw a 0 h q * (w (i - a) 0 : ℝ × ℝ → ℝ) q) * deriv (fun x => ψ (x, q.2)) q.1 ∂μ) =
          -((∫ q, (dxyRaw a 0 h q * (w (i + 1 - a) 0 : ℝ × ℝ → ℝ) q) * ψ q ∂μ) +
            (∫ q, (dxyRaw (a + 1) 0 h q * (w (i - a) 0 : ℝ × ℝ → ℝ) q) * ψ q ∂μ)) := by
        intro a ha
        have ha_le : a ≤ i := Nat.lt_succ_iff.1 (Finset.mem_range.1 ha)
        have hd_cd : ContDiff ℝ ∞ (dxyRaw a 0 h) := contDiff_dxyRaw a 0 hh_cd
        have hmul_test : IsCylTest N lo hi (fun q => dxyRaw a 0 h q * ψ q) :=
          isCylTest_mul_smooth hd_cd (hper_dxy a 0) hψ0
        have hderiv_mul : ∀ q : ℝ × ℝ,
            deriv (fun x => dxyRaw a 0 h (x, q.2) * ψ (x, q.2)) q.1 =
              dxyRaw (a + 1) 0 h q * ψ q + dxyRaw a 0 h q * deriv (fun x => ψ (x, q.2)) q.1 := fun q => by
          have hd1 : DifferentiableAt ℝ (fun x => dxyRaw a 0 h (x, q.2)) q.1 :=
            (hd_cd.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) q.1
          have hd2 : DifferentiableAt ℝ (fun x => ψ (x, q.2)) q.1 :=
            (hψ0.1.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) q.1
          rw [deriv_fun_mul hd1 hd2, ← dxyRaw_eq_deriv_x a 0 hh_cd q]
        have hibp := hasWeakDxy_ibp_x (hwi (i - a) (by omega))
          (by convert hwi (i - a + 1) (by omega) using 1) hmul_test
        have hsub_eq : i - a + 1 = i + 1 - a := by omega
        have h1_int : Integrable (fun q => (w (i - a) 0 : ℝ × ℝ → ℝ) q * (dxyRaw (a + 1) 0 h q * ψ q)) μ :=
          hint_prod _ _ (isCylTest_mul_smooth (contDiff_dxyRaw (a + 1) 0 hh_cd) (hper_dxy (a + 1) 0) hψ0)
        have h2_int : Integrable (fun q => (w (i - a) 0 : ℝ × ℝ → ℝ) q * (dxyRaw a 0 h q * deriv (fun x => ψ (x, q.2)) q.1)) μ :=
          hint_prod _ _ (isCylTest_mul_smooth hd_cd (hper_dxy a 0) hψx)
        have hsplit : (∫ q, (w (i - a) 0 : ℝ × ℝ → ℝ) q * deriv (fun x => dxyRaw a 0 h (x, q.2) * ψ (x, q.2)) q.1 ∂μ) =
            (∫ q, (dxyRaw (a + 1) 0 h q * (w (i - a) 0 : ℝ × ℝ → ℝ) q) * ψ q ∂μ) +
            (∫ q, (dxyRaw a 0 h q * (w (i - a) 0 : ℝ × ℝ → ℝ) q) * deriv (fun x => ψ (x, q.2)) q.1 ∂μ) := by
          have hrew : (fun q => (w (i - a) 0 : ℝ × ℝ → ℝ) q * deriv (fun x => dxyRaw a 0 h (x, q.2) * ψ (x, q.2)) q.1) =
              fun q => (w (i - a) 0 : ℝ × ℝ → ℝ) q * (dxyRaw (a + 1) 0 h q * ψ q) +
                       (w (i - a) 0 : ℝ × ℝ → ℝ) q * (dxyRaw a 0 h q * deriv (fun x => ψ (x, q.2)) q.1) :=
            funext fun q => by rw [hderiv_mul q]; ring
          rw [hrew, integral_add h1_int h2_int]
          congr 1 <;> exact integral_congr_ae (Eventually.of_forall fun _ => by ring)
        have hrhs : (∫ q, (w (i - a + 1) 0 : ℝ × ℝ → ℝ) q * (dxyRaw a 0 h q * ψ q) ∂μ) =
            ∫ q, (dxyRaw a 0 h q * (w (i + 1 - a) 0 : ℝ × ℝ → ℝ) q) * ψ q ∂μ := by
          rw [hsub_eq]; exact integral_congr_ae (Eventually.of_forall fun _ => by ring)
        rw [hsplit, hrhs] at hibp
        linarith
      rw [Finset.sum_congr rfl fun a ha => by rw [hterm a ha], show
        (∑ a ∈ Finset.range (i + 1), (i.choose a : ℝ) * -((∫ q, (dxyRaw a 0 h q * (w (i + 1 - a) 0 : ℝ × ℝ → ℝ) q) * ψ q ∂μ) +
          (∫ q, (dxyRaw (a + 1) 0 h q * (w (i - a) 0 : ℝ × ℝ → ℝ) q) * ψ q ∂μ))) =
        -(∑ a ∈ Finset.range (i + 1), (i.choose a : ℝ) * ((∫ q, (dxyRaw a 0 h q * (w (i + 1 - a) 0 : ℝ × ℝ → ℝ) q) * ψ q ∂μ) +
          (∫ q, (dxyRaw (a + 1) 0 h q * (w (i - a) 0 : ℝ × ℝ → ℝ) q) * ψ q ∂μ))) by
        rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun _ _ => by ring]
      rw [hsum_pascal i (fun a c => ∫ q, (dxyRaw a 0 h q * (w c 0 : ℝ × ℝ → ℝ) q) * ψ q ∂μ), pow_succ]
      ring
  -- Step 2: induction on `j`
  revert hψ; revert ψ
  induction j with
  | zero =>
    intro ψ hψ0
    have h0 := hbase i (fun a ha => hw a ha 0 le_rfl) ψ hψ0
    simpa only [add_zero, Nat.zero_add, Finset.range_one, Finset.sum_singleton, Nat.choose_self,
      Nat.cast_one, mul_one, Nat.sub_self] using h0
  | succ j ih =>
    intro ψ hψ0
    have hψy := isCylTest_deriv_y hψ0
    have hstep : (fun q => (h q * f q) * dxyRaw i (j + 1) ψ q) =
        fun q => (h q * f q) * dxyRaw i j (fun p => deriv (fun y => ψ (p.1, y)) p.2) q :=
      funext fun q => by rw [dxyRaw_succ_y i j hψ0.1 q]
    rw [hstep, ih (fun a ha b hb => hw a ha b (by omega)) hψy]
    have hterm : ∀ a ∈ Finset.range (i + 1), ∀ b ∈ Finset.range (j + 1),
        (∫ q, (dxyRaw a b h q * (w (i - a) (j - b) : ℝ × ℝ → ℝ) q) * deriv (fun y => ψ (q.1, y)) q.2 ∂μ) =
        -((∫ q, (dxyRaw a b h q * (w (i - a) (j + 1 - b) : ℝ × ℝ → ℝ) q) * ψ q ∂μ) +
          (∫ q, (dxyRaw a (b + 1) h q * (w (i - a) (j - b) : ℝ × ℝ → ℝ) q) * ψ q ∂μ)) := by
      intro a ha b hb
      have ha_le : a ≤ i := Nat.lt_succ_iff.1 (Finset.mem_range.1 ha)
      have hb_le : b ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hb)
      have hd_cd : ContDiff ℝ ∞ (dxyRaw a b h) := contDiff_dxyRaw a b hh_cd
      have hmul_test : IsCylTest N lo hi (fun q => dxyRaw a b h q * ψ q) :=
        isCylTest_mul_smooth hd_cd (hper_dxy a b) hψ0
      have hderiv_mul : ∀ q : ℝ × ℝ,
          deriv (fun y => dxyRaw a b h (q.1, y) * ψ (q.1, y)) q.2 =
            dxyRaw a (b + 1) h q * ψ q + dxyRaw a b h q * deriv (fun y => ψ (q.1, y)) q.2 := fun q => by
        have hd1 : DifferentiableAt ℝ (fun y => dxyRaw a b h (q.1, y)) q.2 :=
          (hd_cd.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) q.2
        have hd2 : DifferentiableAt ℝ (fun y => ψ (q.1, y)) q.2 :=
          (hψ0.1.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) q.2
        rw [deriv_fun_mul hd1 hd2, ← dxyRaw_eq_deriv_y a b hh_cd q]
      have hibp := hasWeakDxy_ibp_y (hw (i - a) (by omega) (j - b) (by omega))
        (by convert hw (i - a) (by omega) (j - b + 1) (by omega) using 1) hmul_test
      have hsub_eq : j - b + 1 = j + 1 - b := by omega
      have h1_int : Integrable (fun q => (w (i - a) (j - b) : ℝ × ℝ → ℝ) q * (dxyRaw a (b + 1) h q * ψ q)) μ :=
        hint_prod _ _ (isCylTest_mul_smooth (contDiff_dxyRaw a (b + 1) hh_cd) (hper_dxy a (b + 1)) hψ0)
      have h2_int : Integrable (fun q => (w (i - a) (j - b) : ℝ × ℝ → ℝ) q * (dxyRaw a b h q * deriv (fun y => ψ (q.1, y)) q.2)) μ :=
        hint_prod _ _ (isCylTest_mul_smooth hd_cd (hper_dxy a b) hψy)
      have hsplit : (∫ q, (w (i - a) (j - b) : ℝ × ℝ → ℝ) q * deriv (fun y => dxyRaw a b h (q.1, y) * ψ (q.1, y)) q.2 ∂μ) =
          (∫ q, (dxyRaw a (b + 1) h q * (w (i - a) (j - b) : ℝ × ℝ → ℝ) q) * ψ q ∂μ) +
          (∫ q, (dxyRaw a b h q * (w (i - a) (j - b) : ℝ × ℝ → ℝ) q) * deriv (fun y => ψ (q.1, y)) q.2 ∂μ) := by
        have hrew : (fun q => (w (i - a) (j - b) : ℝ × ℝ → ℝ) q * deriv (fun y => dxyRaw a b h (q.1, y) * ψ (q.1, y)) q.2) =
            fun q => (w (i - a) (j - b) : ℝ × ℝ → ℝ) q * (dxyRaw a (b + 1) h q * ψ q) +
                     (w (i - a) (j - b) : ℝ × ℝ → ℝ) q * (dxyRaw a b h q * deriv (fun y => ψ (q.1, y)) q.2) :=
          funext fun q => by rw [hderiv_mul q]; ring
        rw [hrew, integral_add h1_int h2_int]
        congr 1 <;> exact integral_congr_ae (Eventually.of_forall fun _ => by ring)
      have hrhs : (∫ q, (w (i - a) (j - b + 1) : ℝ × ℝ → ℝ) q * (dxyRaw a b h q * ψ q) ∂μ) =
          ∫ q, (dxyRaw a b h q * (w (i - a) (j + 1 - b) : ℝ × ℝ → ℝ) q) * ψ q ∂μ := by
        rw [hsub_eq]; exact integral_congr_ae (Eventually.of_forall fun _ => by ring)
      rw [hsplit, hrhs] at hibp
      linarith
    have hinner : ∀ a ∈ Finset.range (i + 1),
        (∑ b ∈ Finset.range (j + 1), (i.choose a * j.choose b : ℝ) *
          ∫ q, (dxyRaw a b h q * (w (i - a) (j - b) : ℝ × ℝ → ℝ) q) * deriv (fun y => ψ (q.1, y)) q.2 ∂μ) =
        -(∑ b ∈ Finset.range (j + 2), (i.choose a * (j + 1).choose b : ℝ) *
          ∫ q, (dxyRaw a b h q * (w (i - a) (j + 1 - b) : ℝ × ℝ → ℝ) q) * ψ q ∂μ) := by
      intro a ha
      have h1 : (∑ b ∈ Finset.range (j + 1), (i.choose a * j.choose b : ℝ) *
          ∫ q, (dxyRaw a b h q * (w (i - a) (j - b) : ℝ × ℝ → ℝ) q) * deriv (fun y => ψ (q.1, y)) q.2 ∂μ) =
          -((i.choose a : ℝ) * ∑ b ∈ Finset.range (j + 1), (j.choose b : ℝ) *
            ((∫ q, (dxyRaw a b h q * (w (i - a) (j + 1 - b) : ℝ × ℝ → ℝ) q) * ψ q ∂μ) +
             (∫ q, (dxyRaw a (b + 1) h q * (w (i - a) (j - b) : ℝ × ℝ → ℝ) q) * ψ q ∂μ))) := by
        rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun b hb => ?_
        rw [hterm a ha b hb]; ring
      rw [h1, hsum_pascal j (fun b c => ∫ q, (dxyRaw a b h q * (w (i - a) c : ℝ × ℝ → ℝ) q) * ψ q ∂μ),
        Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun b _ => by ring
    rw [Finset.sum_congr rfl hinner, Finset.sum_neg_distrib, show i + (j + 1) = (i + j) + 1 by omega, pow_succ]
    ring

/-- Smooth multiplication bound on `H^m`: if `h` is `ContDiff ℝ ∞`, `PerX N`, with
`|dxy a b h q| ≤ M` on `ℝ × P.E` for `a + b ≤ m`, and `HmLe N P m f A`, then
`HmLe N P m (h * f) ((m + 1) * 2 ^ m * M * A)`. -/
theorem smooth_mul_hmLe {N : ℝ} {P : Profile} (hP : P.IsStrip) {m : ℕ}
    {h f : ℝ × ℝ → ℝ} {M A : ℝ} (hM : 0 ≤ M) (hA : 0 ≤ A)
    (hh_cd : ContDiff ℝ ∞ h) (hh_per : PerX N h)
    (hh_bd : ∀ a b : ℕ, a + b ≤ m → ∀ q : ℝ × ℝ, q.2 ∈ P.E → |dxy a b h q| ≤ M)
    (hf : HmLe N P m f A) :
    HmLe N P m (fun q => h q * f q) ((m + 1) * (2 : ℝ) ^ m * M * A) := by
  have hlo : 0 < P.lo := hP.lo_pos
  have hmeas_eq : cylMeas N P.lo P.hi = volume.restrict (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE P.lo P.hi) := by
    rw [cylMeas, Measure.prod_restrict, Measure.volume_eq_prod]
  have hf_intOn : IntegrableOn f (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE P.lo P.hi) volume := by
    change Integrable f (volume.restrict (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE P.lo P.hi))
    rw [← hmeas_eq]; exact hf.1
  -- Integrability of `h * f`
  have hhf_int : Integrable (fun q => h q * f q) (cylMeasure N P) := by
    have hbdd : ∀ᵐ q ∂(cylMeasure N P), ‖h q‖ ≤ M := by
      filter_upwards [Nonlinear.ae_mem_cylMeasure N P] with q hq
      rw [Real.norm_eq_abs]
      simpa [dxy_eq_dxyRaw, dxyRaw_zero_zero] using hh_bd 0 0 (Nat.zero_le m) q hq.2
    exact hf.1.bdd_mul hh_cd.continuous.aestronglyMeasurable hbdd
  -- Extract strong weak derivatives `w a b` for `a + b ≤ m`
  have hw_ex : ∀ a b : ℕ, a + b ≤ m →
      ∃ w : Lp ℝ 2 (cylMeas N P.lo P.hi), ‖w‖ ≤ A ∧ HasWeakDxy N P.lo P.hi a b f w := by
    intro a b hab
    have hw_raw : weakL2Raw N P.lo P.hi a b f ≤ ENNReal.ofReal A :=
      weakL2Raw_le_of_HmLeJRaw hA hf (by omega) (by omega)
    exact exists_hasWeakDxy_of_weakL2Raw hlo hA hf_intOn hw_raw
  let w : ℕ → ℕ → Lp ℝ 2 (cylMeas N P.lo P.hi) := fun a b =>
    if hab : a + b ≤ m then (hw_ex a b hab).choose else 0
  have hw_norm : ∀ a b, a + b ≤ m → ‖w a b‖ ≤ A := fun a b hab => by
    simp only [w, hab, ↓reduceDIte]; exact (hw_ex a b hab).choose_spec.1
  have hw_has : ∀ a b, a + b ≤ m → HasWeakDxy N P.lo P.hi a b f (w a b) := fun a b hab => by
    simp only [w, hab, ↓reduceDIte]; exact (hw_ex a b hab).choose_spec.2
  -- Bound each `weakL2 N P i j (h * f) ≤ 2^m * M * A` for `i + j ≤ m`
  have hweak_ij : ∀ i j : ℕ, i + j ≤ m →
      weakL2 N P i j (fun q => h q * f q) ≤ ENNReal.ofReal ((2 : ℝ) ^ m * M * A) := by
    intro i j hij
    rw [weakL2_eq_raw]
    refine iSup_le fun ⟨ψ, hψ_test, hψ_L2⟩ => ENNReal.ofReal_le_ofReal ?_
    have hleib := hasWeakDxy_smooth_mul_leibniz (i := i) (j := j) hlo w
      (fun a ha b hb => hw_has a b (by omega)) hh_cd hh_per hψ_test
    rw [hleib, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    have hψ_lp := isCylTest_memLp hlo hψ_test
    have hnorm_ψ : ‖hψ_lp.toLp ψ‖ ≤ 1 := by
      have hsq : ‖hψ_lp.toLp ψ‖ ^ 2 ≤ 1 ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        have heq : (∫ q, ⟪(hψ_lp.toLp ψ : ℝ × ℝ → ℝ) q, (hψ_lp.toLp ψ : ℝ × ℝ → ℝ) q⟫ ∂cylMeas N P.lo P.hi) =
            ∫ q, ψ q ^ 2 ∂cylMeas N P.lo P.hi := by
          refine integral_congr_ae ?_
          filter_upwards [hψ_lp.coeFn_toLp] with q hq
          rw [hq, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
        rw [heq]; simpa using hψ_L2
      nlinarith [norm_nonneg (hψ_lp.toLp ψ)]
    have hterm_bd : ∀ a ∈ Finset.range (i + 1), ∀ b ∈ Finset.range (j + 1),
        |∫ q, (dxyRaw a b h q * (w (i - a) (j - b) : ℝ × ℝ → ℝ) q) * ψ q ∂cylMeas N P.lo P.hi| ≤ M * A := by
      intro a ha b hb
      have ha_le : a ≤ i := Nat.lt_succ_iff.1 (Finset.mem_range.1 ha)
      have hb_le : b ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hb)
      set u := w (i - a) (j - b)
      have hu_norm : ‖u‖ ≤ A := hw_norm (i - a) (j - b) (by omega)
      have hψ_ab_lp : MemLp (fun q => dxyRaw a b h q * ψ q) 2 (cylMeas N P.lo P.hi) :=
        isCylTest_memLp hlo (isCylTest_mul_smooth (contDiff_dxyRaw a b hh_cd) (by
          intro q
          have hper' : PerX N (dxy a b h) := Nonlinear.perX_dxy a b hh_per
          exact hper' q) hψ_test)
      have hnorm_ab : ‖hψ_ab_lp.toLp (fun q => dxyRaw a b h q * ψ q)‖ ≤ M := by
        have hsq_eq : ‖hψ_ab_lp.toLp (fun q => dxyRaw a b h q * ψ q)‖ ^ 2 =
            ∫ q, (dxyRaw a b h q * ψ q) ^ 2 ∂cylMeas N P.lo P.hi := by
          rw [← real_inner_self_eq_norm_sq, L2.inner_def]
          refine integral_congr_ae ?_
          filter_upwards [hψ_ab_lp.coeFn_toLp] with q hq
          rw [hq, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
        have hsq_le : ‖hψ_ab_lp.toLp (fun q => dxyRaw a b h q * ψ q)‖ ^ 2 ≤ M ^ 2 := by
          rw [hsq_eq]
          have hint1 : Integrable (fun q => (dxyRaw a b h q * ψ q) ^ 2) (cylMeas N P.lo P.hi) :=
            (memLp_two_iff_integrable_sq hψ_ab_lp.aestronglyMeasurable).1 hψ_ab_lp
          have hint2 : Integrable (fun q => M ^ 2 * ψ q ^ 2) (cylMeas N P.lo P.hi) :=
            ((memLp_two_iff_integrable_sq hψ_lp.aestronglyMeasurable).1 hψ_lp).const_mul (M ^ 2)
          have hmono : (∫ q, (dxyRaw a b h q * ψ q) ^ 2 ∂cylMeas N P.lo P.hi) ≤
              ∫ q, M ^ 2 * ψ q ^ 2 ∂cylMeas N P.lo P.hi := by
            refine integral_mono_ae hint1 hint2 ?_
            filter_upwards [Nonlinear.ae_mem_cylMeasure N P] with q hq
            rw [mul_pow]
            have hd := hh_bd a b (by omega) q hq.2
            have hsqd : dxyRaw a b h q ^ 2 ≤ M ^ 2 := by
              rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hd 2
            exact mul_le_mul_of_nonneg_right hsqd (sq_nonneg _)
          calc (∫ q, (dxyRaw a b h q * ψ q) ^ 2 ∂cylMeas N P.lo P.hi)
              ≤ ∫ q, M ^ 2 * ψ q ^ 2 ∂cylMeas N P.lo P.hi := hmono
            _ = M ^ 2 * ∫ q, ψ q ^ 2 ∂cylMeas N P.lo P.hi := integral_const_mul _ _
            _ ≤ M ^ 2 * 1 := mul_le_mul_of_nonneg_left hψ_L2 (sq_nonneg M)
            _ = M ^ 2 := mul_one _
        nlinarith [norm_nonneg (hψ_ab_lp.toLp (fun q => dxyRaw a b h q * ψ q))]
      have hinner : ∫ q, (dxyRaw a b h q * (u : ℝ × ℝ → ℝ) q) * ψ q ∂cylMeas N P.lo P.hi =
          ⟪u, hψ_ab_lp.toLp (fun q => dxyRaw a b h q * ψ q)⟫ := by
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [hψ_ab_lp.coeFn_toLp] with q hq
        rw [hq, real_inner_eq_re_inner]; simp; ring
      rw [hinner]
      calc |⟪u, hψ_ab_lp.toLp (fun q => dxyRaw a b h q * ψ q)⟫|
          ≤ ‖u‖ * ‖hψ_ab_lp.toLp (fun q => dxyRaw a b h q * ψ q)‖ := abs_real_inner_le_norm _ _
        _ ≤ A * M := mul_le_mul hu_norm hnorm_ab (norm_nonneg _) hA
        _ = M * A := mul_comm A M
    calc |∑ a ∈ Finset.range (i + 1), ∑ b ∈ Finset.range (j + 1),
          (i.choose a * j.choose b : ℝ) *
            ∫ q, (dxyRaw a b h q * (w (i - a) (j - b) : ℝ × ℝ → ℝ) q) * ψ q ∂cylMeas N P.lo P.hi|
        ≤ ∑ a ∈ Finset.range (i + 1), ∑ b ∈ Finset.range (j + 1),
            |(i.choose a * j.choose b : ℝ) *
              ∫ q, (dxyRaw a b h q * (w (i - a) (j - b) : ℝ × ℝ → ℝ) q) * ψ q ∂cylMeas N P.lo P.hi| :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ a ∈ Finset.range (i + 1), ∑ b ∈ Finset.range (j + 1),
            (i.choose a * j.choose b : ℝ) * (M * A) := by
          refine Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb => ?_
          rw [abs_mul, abs_of_nonneg (by positivity)]
          exact mul_le_mul_of_nonneg_left (hterm_bd a ha b hb) (by positivity)
      _ = (∑ a ∈ Finset.range (i + 1), (i.choose a : ℝ)) *
            (∑ b ∈ Finset.range (j + 1), (j.choose b : ℝ)) * (M * A) := by
          rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
      _ = (2 : ℝ) ^ i * (2 : ℝ) ^ j * (M * A) := by
          have hi2 : ∑ a ∈ Finset.range (i + 1), (i.choose a : ℝ) = (2 : ℝ) ^ i := by
            exact_mod_cast Nat.sum_range_choose i
          have hj2 : ∑ b ∈ Finset.range (j + 1), (j.choose b : ℝ) = (2 : ℝ) ^ j := by
            exact_mod_cast Nat.sum_range_choose j
          rw [hi2, hj2]
      _ = (2 : ℝ) ^ (i + j) * M * A := by rw [← pow_add]; ring
      _ ≤ (2 : ℝ) ^ m * M * A := by
          have h2 : (2 : ℝ) ^ (i + j) ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hij
          nlinarith [mul_nonneg hM hA]
  -- Sum squares over `i + j ≤ m` (at most `(m + 1)^2` terms)
  refine ⟨hhf_int, ?_⟩
  unfold hmSq
  have hsum_le : (∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (min m (m - i) + 1),
      weakL2 N P i j (fun q => h q * f q) ^ 2) ≤
      ∑ i ∈ Finset.range (m + 1), ∑ _j ∈ Finset.range (m + 1),
        ENNReal.ofReal (((2 : ℝ) ^ m * M * A) ^ 2) := by
    refine Finset.sum_le_sum fun i hi => ?_
    have hi_le : i ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have hsub : Finset.range (min m (m - i) + 1) ⊆ Finset.range (m + 1) :=
      Finset.range_mono (by omega)
    refine (Finset.sum_le_sum fun j hj => ?_).trans (Finset.sum_le_sum_of_subset hsub)
    have hj_le : j ≤ min m (m - i) := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    rw [ENNReal.ofReal_pow (by positivity)]
    exact pow_le_pow_left (hweak_ij i j (by omega)) 2
  refine hsum_le.trans ?_
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [← mul_assoc, ← ENNReal.ofReal_natCast (m + 1),
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
  rw [this]; nlinarith [sq_nonneg ((2 : ℝ) ^ m * M * A)]

/-! ### 3. 1D & 2D Fejér trigonometric smoothing for `ContDiff ℝ m` periodic functions -/

/-- The 1D nonnegative Fejér kernel of degree `n`:
`fejerK n t = (n + 1)⁻¹ * ((∑_{k=0}^n cos(k t))² + (∑_{k=0}^n sin(k t))²)`. -/
def fejerK (n : ℕ) (t : ℝ) : ℝ :=
  ((n + 1 : ℝ))⁻¹ * ((∑ k ∈ Finset.range (n + 1), cos (k * t)) ^ 2 +
    (∑ k ∈ Finset.range (n + 1), sin (k * t)) ^ 2)

lemma fejerK_nonneg (n : ℕ) (t : ℝ) : 0 ≤ fejerK n t := by
  unfold fejerK; positivity

private lemma intervalIntegral_finset_sum {ι : Type*} (s : Finset ι) {a b : ℝ} {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∫ x in a..b, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s hk ih =>
    simp_rw [Finset.sum_insert hk]
    have hsum_int : IntervalIntegrable (fun x => ∑ i ∈ s, f i x) volume a b := by
      have h1 := IntervalIntegrable.sum s fun i hi => hf i (Finset.mem_insert_of_mem hi)
      have h2 : (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, f i := by ext x; simp
      rw [h2]; exact h1
    rw [intervalIntegral.integral_add (hf k (Finset.mem_insert_self k s)) hsum_int,
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

lemma fejerK_contDiff (n : ℕ) : ContDiff ℝ ∞ (fejerK n) := by
  have hsum_cos : ContDiff ℝ ∞ (fun t : ℝ => ∑ k ∈ Finset.range (n + 1), cos (k * t)) :=
    ContDiff.sum fun k _ => Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)
  have hsum_sin : ContDiff ℝ ∞ (fun t : ℝ => ∑ k ∈ Finset.range (n + 1), sin (k * t)) :=
    ContDiff.sum fun k _ => Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)
  have hsq : ContDiff ℝ ∞ (fun t : ℝ =>
      (∑ k ∈ Finset.range (n + 1), cos (k * t)) ^ 2 + (∑ k ∈ Finset.range (n + 1), sin (k * t)) ^ 2) := by
    have h1 : ContDiff ℝ ∞ (fun t : ℝ => (∑ k ∈ Finset.range (n + 1), cos (k * t)) *
        (∑ k ∈ Finset.range (n + 1), cos (k * t))) := hsum_cos.mul hsum_cos
    have h2 : ContDiff ℝ ∞ (fun t : ℝ => (∑ k ∈ Finset.range (n + 1), sin (k * t)) *
        (∑ k ∈ Finset.range (n + 1), sin (k * t))) := hsum_sin.mul hsum_sin
    simpa only [sq] using h1.add h2
  exact contDiff_const.mul hsq

lemma fejerK_periodic (n : ℕ) (t : ℝ) : fejerK n (t + 2 * π) = fejerK n t := by
  have hper_c : Function.Periodic cos (2 * π) := Real.cos_add_two_pi
  have hper_s : Function.Periodic sin (2 * π) := Real.sin_add_two_pi
  have hc : (∑ k ∈ Finset.range (n + 1), cos ((k : ℝ) * (t + 2 * π))) =
      ∑ k ∈ Finset.range (n + 1), cos ((k : ℝ) * t) :=
    Finset.sum_congr rfl fun k _ => by
      rw [mul_add]; exact hper_c.nat_mul k ((k : ℝ) * t)
  have hs : (∑ k ∈ Finset.range (n + 1), sin ((k : ℝ) * (t + 2 * π))) =
      ∑ k ∈ Finset.range (n + 1), sin ((k : ℝ) * t) :=
    Finset.sum_congr rfl fun k _ => by
      rw [mul_add]; exact hper_s.nat_mul k ((k : ℝ) * t)
  dsimp only [fejerK]
  rw [hc, hs]

lemma fejerK_even (n : ℕ) (t : ℝ) : fejerK n (-t) = fejerK n t := by
  have hc : (∑ k ∈ Finset.range (n + 1), cos ((k : ℝ) * -t)) =
      ∑ k ∈ Finset.range (n + 1), cos ((k : ℝ) * t) :=
    Finset.sum_congr rfl fun k _ => by rw [mul_neg, Real.cos_neg]
  have hs : (∑ k ∈ Finset.range (n + 1), sin ((k : ℝ) * -t)) =
      -(∑ k ∈ Finset.range (n + 1), sin ((k : ℝ) * t)) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ => by rw [mul_neg, Real.sin_neg]
  unfold fejerK
  rw [hc, hs, neg_sq]

/-- Exact closed form `(∑_{k=0}^n cos(kt))² + (∑_{k=0}^n sin(kt))² = ∑_{a,b} cos((a-b)t)`. -/
private lemma fejerK_expand (n : ℕ) (t : ℝ) :
    fejerK n t = ((n + 1 : ℝ))⁻¹ * ∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n + 1),
      cos (((a : ℝ) - (b : ℝ)) * t) := by
  unfold fejerK
  congr 1
  rw [sq, sq, Finset.sum_mul, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [sub_mul, Real.cos_sub]

/-- Normalization `(2π)⁻¹ ∫_{-π}^π fejerK n t dt = 1`. -/
lemma fejerK_integral (n : ℕ) : (∫ t in (-π)..π, fejerK n t) = 2 * π := by
  have hint_cos : ∀ a b : ℕ, (∫ t in (-π)..π, cos (((a : ℝ) - (b : ℝ)) * t)) =
      if a = b then 2 * π else 0 := by
    intro a b
    by_cases hab : a = b
    · subst hab; simp [two_mul]
    · simp only [hab, ↓reduceIte]
      have hne : (a : ℝ) - (b : ℝ) ≠ 0 := by
        intro h; exact hab (Nat.cast_injective (sub_eq_zero.1 h))
      have hderiv : ∀ t ∈ uIcc (-π) π,
          HasDerivAt (fun x => sin (((a : ℝ) - (b : ℝ)) * x) / ((a : ℝ) - (b : ℝ)))
            (cos (((a : ℝ) - (b : ℝ)) * t)) t := fun t _ => by
        have h1 : HasDerivAt (fun x => sin (((a : ℝ) - (b : ℝ)) * x) / ((a : ℝ) - (b : ℝ)))
            (cos (((a : ℝ) - (b : ℝ)) * t) * (((a : ℝ) - (b : ℝ)) * 1) / ((a : ℝ) - (b : ℝ))) t :=
          ((Real.hasDerivAt_sin (((a : ℝ) - (b : ℝ)) * t)).comp t
            ((hasDerivAt_id t).const_mul ((a : ℝ) - (b : ℝ)))).div_const ((a : ℝ) - (b : ℝ))
        have hval : cos (((a : ℝ) - (b : ℝ)) * t) * (((a : ℝ) - (b : ℝ)) * 1) / ((a : ℝ) - (b : ℝ)) =
            cos (((a : ℝ) - (b : ℝ)) * t) := by field_simp [hne]
        rwa [hval] at h1
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)]
      have hsin_pi : sin (((a : ℝ) - (b : ℝ)) * π) = 0 := by
        have hcast : ((a : ℝ) - (b : ℝ)) * π = (((a : ℤ) - (b : ℤ) : ℤ) : ℝ) * π := by push_cast; ring
        rw [hcast]; exact Real.sin_int_mul_pi _
      have hsin_npi : sin (((a : ℝ) - (b : ℝ)) * (-π)) = 0 := by
        rw [mul_neg, Real.sin_neg, hsin_pi, neg_zero]
      rw [hsin_pi, hsin_npi]; simp
  simp_rw [fejerK_expand]
  rw [intervalIntegral.integral_const_mul, intervalIntegral_finset_sum]
  · have hsum : (∑ a ∈ Finset.range (n + 1), ∫ t in (-π)..π,
        ∑ b ∈ Finset.range (n + 1), cos (((a : ℝ) - (b : ℝ)) * t)) = (n + 1 : ℝ) * (2 * π) := by
      have hinner : ∀ a ∈ Finset.range (n + 1),
          (∫ t in (-π)..π, ∑ b ∈ Finset.range (n + 1), cos (((a : ℝ) - (b : ℝ)) * t)) = 2 * π := by
        intro a ha
        rw [intervalIntegral_finset_sum]
        · simp_rw [hint_cos a]
          rw [Finset.sum_ite_eq (Finset.range (n + 1)) a]
          simp [ha]
        · intro b _
          exact (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      push_cast; ring
    rw [hsum, inv_mul_cancel_left₀ (by positivity)]
  · intro a _
    exact (by fun_prop : Continuous fun t => ∑ b ∈ Finset.range (n + 1), cos (((a : ℝ) - (b : ℝ)) * t)).intervalIntegrable _ _

/-- Tail bound: for `δ ∈ (0, π]` and `|t| ∈ [δ, π]`, `fejerK n t ≤ ((n + 1) * sin (δ / 2) ^ 2)⁻¹`. -/
lemma fejerK_tail_le (n : ℕ) {δ t : ℝ} (hδ0 : 0 < δ) (hδt : δ ≤ |t|) (htπ : |t| ≤ π) :
    fejerK n t ≤ (((n + 1 : ℝ)) * sin (δ / 2) ^ 2)⁻¹ := by
  -- Use complex geometric sum `‖∑_{k=0}^n e^{i k t}‖ ≤ 2 / |e^{it} - 1| = 1 / |sin(t/2)|`
  have hhalf_pos : 0 < sin (δ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hsin_ge : sin (δ / 2) ≤ |sin (t / 2)| := by
    have habs : |sin (t / 2)| = sin (|t| / 2) := by
      rcases le_or_gt 0 t with ht | ht
      · rw [abs_of_nonneg ht, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith)
          (by rw [abs_of_nonneg ht] at htπ; linarith))]
      · rw [abs_of_neg ht, show -t / 2 = -(t / 2) by ring, Real.sin_neg]
        have hnn : 0 ≤ sin (-t / 2) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by rw [abs_of_neg ht] at htπ; linarith)
        rw [show -t / 2 = -(t / 2) by ring, Real.sin_neg] at hnn
        rw [abs_of_nonpos (by linarith)]
    rw [habs]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  have hsum_bd : ((∑ k ∈ Finset.range (n + 1), cos (k * t)) ^ 2 +
      (∑ k ∈ Finset.range (n + 1), sin (k * t)) ^ 2) * sin (t / 2) ^ 2 ≤ 1 := by
    -- Exact trigonometric telescoping:
    -- `2 * sin(t/2) * ∑_{k=0}^n cos(k t) = sin((n + 1/2) t) + sin(t/2)`
    -- `2 * sin(t/2) * ∑_{k=0}^n sin(k t) = cos(t/2) - cos((n + 1/2) t)`
    have hcos_tele : ∀ m : ℕ, 2 * sin (t / 2) * (∑ k ∈ Finset.range (m + 1), cos (k * t)) =
        sin ((m + 1 / 2 : ℝ) * t) + sin (t / 2) := by
      intro m
      rw [Finset.mul_sum]
      have hterm : ∀ k : ℕ, 2 * sin (t / 2) * cos (k * t) =
          sin (((k : ℝ) + 1 / 2) * t) - sin (((k : ℝ) - 1 / 2) * t) := fun k => by
        have h1 := Real.sin_add (k * t) (t / 2)
        have h2 := Real.sin_sub (k * t) (t / 2)
        have h3 : ((k : ℝ) + 1 / 2) * t = k * t + t / 2 := by ring
        have h4 : ((k : ℝ) - 1 / 2) * t = k * t - t / 2 := by ring
        rw [h3, h4, h1, h2]; ring
      simp_rw [hterm]
      induction m with
      | zero =>
        simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, zero_add, zero_sub,
          neg_mul, Real.sin_neg]
        ring
      | succ m ih =>
        rw [Finset.sum_range_succ, ih]
        push_cast; ring
    have hsin_tele : ∀ m : ℕ, 2 * sin (t / 2) * (∑ k ∈ Finset.range (m + 1), sin (k * t)) =
        cos (t / 2) - cos ((m + 1 / 2 : ℝ) * t) := by
      intro m
      rw [Finset.mul_sum]
      have hterm : ∀ k : ℕ, 2 * sin (t / 2) * sin (k * t) =
          cos (((k : ℝ) - 1 / 2) * t) - cos (((k : ℝ) + 1 / 2) * t) := fun k => by
        have h1 := Real.cos_sub (k * t) (t / 2)
        have h2 := Real.cos_add (k * t) (t / 2)
        have h3 : ((k : ℝ) + 1 / 2) * t = k * t + t / 2 := by ring
        have h4 : ((k : ℝ) - 1 / 2) * t = k * t - t / 2 := by ring
        rw [h3, h4, h1, h2]; ring
      simp_rw [hterm]
      induction m with
      | zero =>
        simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, zero_add, zero_sub,
          neg_mul, Real.cos_neg]
        ring
      | succ m ih =>
        rw [Finset.sum_range_succ, ih]
        push_cast; ring
    have hsq : 4 * sin (t / 2) ^ 2 * ((∑ k ∈ Finset.range (n + 1), cos (k * t)) ^ 2 +
        (∑ k ∈ Finset.range (n + 1), sin (k * t)) ^ 2) =
        (sin ((n + 1 / 2 : ℝ) * t) + sin (t / 2)) ^ 2 +
        (cos (t / 2) - cos ((n + 1 / 2 : ℝ) * t)) ^ 2 := by
      rw [← hcos_tele n, ← hsin_tele n]; ring
    have htrig_le : (sin ((n + 1 / 2 : ℝ) * t) + sin (t / 2)) ^ 2 +
        (cos (t / 2) - cos ((n + 1 / 2 : ℝ) * t)) ^ 2 ≤ 4 := by
      have h1 := Real.sin_sq_add_cos_sq ((n + 1 / 2 : ℝ) * t)
      have h2 := Real.sin_sq_add_cos_sq (t / 2)
      have h3 := Real.cos_add ((n + 1 / 2 : ℝ) * t) (t / 2)
      have h4 := Real.neg_one_le_cos ((n + 1 / 2 : ℝ) * t + t / 2)
      nlinarith
    linarith
  have hsin_sq : sin (δ / 2) ^ 2 ≤ sin (t / 2) ^ 2 := by
    rw [← sq_abs (sin (t / 2))]
    exact pow_le_pow_left₀ hhalf_pos.le hsin_ge 2
  have hsum_le : (∑ k ∈ Finset.range (n + 1), cos (k * t)) ^ 2 +
      (∑ k ∈ Finset.range (n + 1), sin (k * t)) ^ 2 ≤ (sin (δ / 2) ^ 2)⁻¹ := by
    have hpos : 0 < sin (δ / 2) ^ 2 := sq_pos_of_pos hhalf_pos
    rw [← one_div, le_div_iff₀ hpos]
    have hnn : 0 ≤ (∑ k ∈ Finset.range (n + 1), cos (k * t)) ^ 2 +
        (∑ k ∈ Finset.range (n + 1), sin (k * t)) ^ 2 := by positivity
    exact (mul_le_mul_of_nonneg_left hsin_sq hnn).trans hsum_bd
  unfold fejerK
  rw [mul_inv]
  exact mul_le_mul_of_nonneg_left hsum_le (by positivity)

/-- 2D Fejér trigonometric smoothing of a doubly periodic function `g` with horizontal period `2πN`
and vertical period `2πM`. -/
def fejer2D (N M : ℝ) (n : ℕ) (g : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  (2 * π)⁻¹ * (2 * π)⁻¹ *
    ∫ u in (-π)..π, ∫ v in (-π)..π, fejerK n u * fejerK n v * g (q.1 - N * u, q.2 - M * v)

/-- `fejer2D N M n g` is a finite trigonometric polynomial, hence `ContDiff ℝ ∞` and `PerX N`,
for any continuous doubly periodic `g`. -/
lemma fejer2D_contDiff_and_perX {N M : ℝ} (hN : 0 < N) (hM : 0 < M) (n : ℕ)
    {g : ℝ × ℝ → ℝ} (hg_cont : Continuous g)
    (hg_perX : ∀ q : ℝ × ℝ, g (q.1 + 2 * π * N, q.2) = g q)
    (hg_perY : ∀ q : ℝ × ℝ, g (q.1, q.2 + 2 * π * M) = g q) :
    ContDiff ℝ ∞ (fejer2D N M n g) ∧ PerX N (fejer2D N M n g) := by
  have hperX : PerX N (fejer2D N M n g) := fun q => by
    unfold fejer2D
    congr 1; apply intervalIntegral.integral_congr; intro u _
    apply intervalIntegral.integral_congr; intro v _
    dsimp only
    congr 1
    have hx : q.1 + 2 * π * N - N * u = (q.1 - N * u) + 2 * π * N := by ring
    rw [hx]; exact hg_perX (q.1 - N * u, q.2 - M * v)
  -- Rewrite via change of variables `x' = q.1 - N*u`, `y' = q.2 - M*v` to put `(q.1, q.2)` into `fejerK`!
  have hrew : ∀ q : ℝ × ℝ, fejer2D N M n g q =
      (2 * π * N)⁻¹ * (2 * π * M)⁻¹ *
        ∫ x' in (0 : ℝ)..(2 * π * N), ∫ y' in (0 : ℝ)..(2 * π * M),
          fejerK n ((q.1 - x') / N) * fejerK n ((q.2 - y') / M) * g (x', y') := fun q => by
    unfold fejer2D
    have hinner : ∀ u : ℝ, (∫ v in (-π)..π, fejerK n u * fejerK n v * g (q.1 - N * u, q.2 - M * v)) =
        M⁻¹ * ∫ y' in (0 : ℝ)..(2 * π * M), fejerK n u * fejerK n ((q.2 - y') / M) * g (q.1 - N * u, y') := fun u => by
      have hper_v : Function.Periodic (fun y' => fejerK n u * fejerK n ((q.2 - y') / M) * g (q.1 - N * u, y')) (2 * π * M) := by
        intro y'
        have harg : (q.2 - (y' + 2 * π * M)) / M = (q.2 - y') / M - 2 * π := by field_simp [hM.ne']; ring
        have hfk : fejerK n ((q.2 - y') / M - 2 * π) = fejerK n ((q.2 - y') / M) := by
          have h1 := fejerK_periodic n ((q.2 - y') / M - 2 * π)
          rw [sub_add_cancel] at h1; exact h1.symm
        dsimp only
        rw [harg, hfk]; congr 1; exact hg_perY (q.1 - N * u, y')
      have hsub := intervalIntegral.integral_comp_sub_left
        (f := fun y' => fejerK n u * fejerK n ((q.2 - y') / M) * g (q.1 - N * u, y')) (a := -π * M) (b := π * M) q.2
      have hcomp := intervalIntegral.integral_comp_mul_left
        (f := fun s => fejerK n u * fejerK n (s / M) * g (q.1 - N * u, q.2 - s)) (a := -π) (b := π) hM.ne'
      simp only [smul_eq_mul] at hcomp
      have hlhs : (∫ v in (-π)..π, fejerK n u * fejerK n v * g (q.1 - N * u, q.2 - M * v)) =
          ∫ v in (-π)..π, fejerK n u * fejerK n (M * v / M) * g (q.1 - N * u, q.2 - M * v) := by
        apply intervalIntegral.integral_congr; intro v _
        dsimp only; rw [mul_div_cancel_left₀ v hM.ne']
      rw [hlhs, hcomp]
      have h1 : (∫ x in M * -π..M * π, fejerK n u * fejerK n (x / M) * g (q.1 - N * u, q.2 - x)) =
          ∫ y' in (q.2 - π * M)..(q.2 - -π * M),
            fejerK n u * fejerK n ((q.2 - y') / M) * g (q.1 - N * u, y') := by
        have hba : M * -π = -π * M ∧ M * π = π * M := ⟨by ring, by ring⟩
        rw [hba.1, hba.2]
        have heq : (fun x => fejerK n u * fejerK n (x / M) * g (q.1 - N * u, q.2 - x)) =
            fun x => fejerK n u * fejerK n ((q.2 - (q.2 - x)) / M) * g (q.1 - N * u, q.2 - x) := by
          ext x; ring_nf
        rw [heq]; exact hsub
      rw [h1]
      have h2 : q.2 - -π * M = (q.2 - π * M) + 2 * π * M := by ring
      rw [h2, hper_v.intervalIntegral_add_eq (q.2 - π * M) 0, zero_add]
    simp_rw [hinner, intervalIntegral.integral_const_mul]
    have hper_u : Function.Periodic (fun x' => ∫ y' in (0 : ℝ)..(2 * π * M),
        fejerK n ((q.1 - x') / N) * fejerK n ((q.2 - y') / M) * g (x', y')) (2 * π * N) := by
      intro x'
      dsimp only
      apply intervalIntegral.integral_congr; intro y' _
      have harg : (q.1 - (x' + 2 * π * N)) / N = (q.1 - x') / N - 2 * π := by field_simp [hN.ne']; ring
      have hfk : fejerK n ((q.1 - x') / N - 2 * π) = fejerK n ((q.1 - x') / N) := by
        have h1 := fejerK_periodic n ((q.1 - x') / N - 2 * π)
        rw [sub_add_cancel] at h1; exact h1.symm
      dsimp only
      rw [harg, hfk]; congr 1; exact hg_perX (x', y')
    have hsub := intervalIntegral.integral_comp_sub_left
      (f := fun x' => ∫ y' in (0 : ℝ)..(2 * π * M),
        fejerK n ((q.1 - x') / N) * fejerK n ((q.2 - y') / M) * g (x', y')) (a := -π * N) (b := π * N) q.1
    have hcomp := intervalIntegral.integral_comp_mul_left
      (f := fun s => ∫ y' in (0 : ℝ)..(2 * π * M),
        fejerK n (s / N) * fejerK n ((q.2 - y') / M) * g (q.1 - s, y')) (a := -π) (b := π) hN.ne'
    simp only [smul_eq_mul] at hcomp
    have hlhs : (∫ u in (-π)..π, ∫ y' in (0 : ℝ)..(2 * π * M),
        fejerK n u * fejerK n ((q.2 - y') / M) * g (q.1 - N * u, y')) =
        ∫ u in (-π)..π, ∫ y' in (0 : ℝ)..(2 * π * M),
        fejerK n (N * u / N) * fejerK n ((q.2 - y') / M) * g (q.1 - N * u, y') := by
      apply intervalIntegral.integral_congr; intro u _
      apply intervalIntegral.integral_congr; intro y' _
      dsimp only; rw [mul_div_cancel_left₀ u hN.ne']
    rw [hlhs, hcomp]
    have h1 : (∫ x in N * -π..N * π, ∫ y' in (0 : ℝ)..(2 * π * M),
        fejerK n (x / N) * fejerK n ((q.2 - y') / M) * g (q.1 - x, y')) =
        ∫ x' in (q.1 - π * N)..(q.1 - -π * N), ∫ y' in (0 : ℝ)..(2 * π * M),
        fejerK n ((q.1 - x') / N) * fejerK n ((q.2 - y') / M) * g (x', y') := by
      have hba : N * -π = -π * N ∧ N * π = π * N := ⟨by ring, by ring⟩
      rw [hba.1, hba.2]
      have heq : (fun x => ∫ y' in (0 : ℝ)..(2 * π * M),
          fejerK n (x / N) * fejerK n ((q.2 - y') / M) * g (q.1 - x, y')) =
          fun x => ∫ y' in (0 : ℝ)..(2 * π * M),
          fejerK n ((q.1 - (q.1 - x)) / N) * fejerK n ((q.2 - y') / M) * g (q.1 - x, y') := by
        ext x; apply intervalIntegral.integral_congr; intro y' _; dsimp only; rw [sub_sub_cancel]
      rw [heq]; exact hsub
    rw [h1]
    have h2 : q.1 - -π * N = (q.1 - π * N) + 2 * π * N := by ring
    rw [h2, hper_u.intervalIntegral_add_eq (q.1 - π * N) 0, zero_add]
    field_simp [hN.ne', hM.ne', Real.pi_ne_zero]
  -- Smoothness: expand `fejerK n ((q.1 - x')/N) * fejerK n ((q.2 - y')/M)` into a finite separable sum!
  let idx := ((Finset.range (n + 1) ×ˢ Finset.range (n + 1)) ×ˢ (Finset.range (n + 1) ×ˢ Finset.range (n + 1))) ×ˢ
    (Finset.univ : Finset (Fin 4))
  let φ : ((ℕ × ℕ) × (ℕ × ℕ)) × Fin 4 → ℝ × ℝ → ℝ := fun k q =>
    let α := ((k.1.1.1 : ℝ) - k.1.1.2) / N
    let β := ((k.1.2.1 : ℝ) - k.1.2.2) / M
    match k.2 with
    | ⟨0, _⟩ => cos (α * q.1) * cos (β * q.2)
    | ⟨1, _⟩ => cos (α * q.1) * sin (β * q.2)
    | ⟨2, _⟩ => sin (α * q.1) * cos (β * q.2)
    | ⟨3, _⟩ => sin (α * q.1) * sin (β * q.2)
  have hφ_cd : ∀ k, ContDiff ℝ ∞ (φ k) := fun ⟨⟨⟨a₁, b₁⟩, ⟨a₂, b₂⟩⟩, ⟨r, hr⟩⟩ => by
    dsimp only [φ]
    have hc1 : ContDiff ℝ ∞ (fun q : ℝ × ℝ => cos (((a₁ : ℝ) - b₁) / N * q.1)) :=
      Real.contDiff_cos.comp (contDiff_const.mul contDiff_fst)
    have hs1 : ContDiff ℝ ∞ (fun q : ℝ × ℝ => sin (((a₁ : ℝ) - b₁) / N * q.1)) :=
      Real.contDiff_sin.comp (contDiff_const.mul contDiff_fst)
    have hc2 : ContDiff ℝ ∞ (fun q : ℝ × ℝ => cos (((a₂ : ℝ) - b₂) / M * q.2)) :=
      Real.contDiff_cos.comp (contDiff_const.mul contDiff_snd)
    have hs2 : ContDiff ℝ ∞ (fun q : ℝ × ℝ => sin (((a₂ : ℝ) - b₂) / M * q.2)) :=
      Real.contDiff_sin.comp (contDiff_const.mul contDiff_snd)
    interval_cases r
    · exact hc1.mul hc2
    · exact hc1.mul hs2
    · exact hs1.mul hc2
    · exact hs1.mul hs2
  have hsep : ∀ q p : ℝ × ℝ,
      fejerK n ((q.1 - p.1) / N) * fejerK n ((q.2 - p.2) / M) =
        ((n + 1 : ℝ))⁻¹ * ((n + 1 : ℝ))⁻¹ * ∑ k ∈ idx, φ k q * φ k p := fun q p => by
    rw [fejerK_expand, fejerK_expand]
    have hmul : ((n + 1 : ℝ))⁻¹ * (∑ a₁ ∈ Finset.range (n + 1), ∑ b₁ ∈ Finset.range (n + 1),
          cos (((a₁ : ℝ) - b₁) * ((q.1 - p.1) / N))) *
        (((n + 1 : ℝ))⁻¹ * (∑ a₂ ∈ Finset.range (n + 1), ∑ b₂ ∈ Finset.range (n + 1),
          cos (((a₂ : ℝ) - b₂) * ((q.2 - p.2) / M)))) =
        ((n + 1 : ℝ))⁻¹ * ((n + 1 : ℝ))⁻¹ *
        ((∑ a₁ ∈ Finset.range (n + 1), ∑ b₁ ∈ Finset.range (n + 1),
          cos (((a₁ : ℝ) - b₁) * ((q.1 - p.1) / N))) *
        (∑ a₂ ∈ Finset.range (n + 1), ∑ b₂ ∈ Finset.range (n + 1),
          cos (((a₂ : ℝ) - b₂) * ((q.2 - p.2) / M)))) := by ring
    rw [hmul]; congr 1
    dsimp only [idx]
    rw [Finset.sum_product, Finset.sum_product, Finset.sum_product]
    simp_rw [Finset.sum_product]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a₁ _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun b₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a₂ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b₂ _ => ?_
    rw [Fin.sum_univ_four]
    dsimp only [φ]
    have h1 : ((a₁ : ℝ) - b₁) * ((q.1 - p.1) / N) = ((a₁ : ℝ) - b₁) / N * q.1 - ((a₁ : ℝ) - b₁) / N * p.1 := by ring
    have h2 : ((a₂ : ℝ) - b₂) * ((q.2 - p.2) / M) = ((a₂ : ℝ) - b₂) / M * q.2 - ((a₂ : ℝ) - b₂) / M * p.2 := by ring
    rw [h1, h2, Real.cos_sub, Real.cos_sub]; ring
  have hfejer_sum : fejer2D N M n g = fun q =>
      ((2 * π * N)⁻¹ * (2 * π * M)⁻¹ * ((n + 1 : ℝ))⁻¹ * ((n + 1 : ℝ))⁻¹) *
        ∑ k ∈ idx, φ k q * ∫ x' in (0 : ℝ)..(2 * π * N), ∫ y' in (0 : ℝ)..(2 * π * M),
          φ k (x', y') * g (x', y') := by
    ext q
    rw [hrew q]
    have hrewrite : ∀ x' y' : ℝ,
        fejerK n ((q.1 - x') / N) * fejerK n ((q.2 - y') / M) * g (x', y') =
          ((n + 1 : ℝ))⁻¹ * ((n + 1 : ℝ))⁻¹ * ∑ k ∈ idx, φ k q * (φ k (x', y') * g (x', y')) := fun x' y' => by
      rw [hsep q (x', y'), mul_assoc, Finset.sum_mul]
      congr 1; refine Finset.sum_congr rfl fun k _ => by ring
    simp_rw [hrewrite, intervalIntegral.integral_const_mul]
    have hy_sum : ∀ x' : ℝ, (∫ y' in (0 : ℝ)..(2 * π * M), ∑ k ∈ idx, φ k q * (φ k (x', y') * g (x', y'))) =
        ∑ k ∈ idx, φ k q * ∫ y' in (0 : ℝ)..(2 * π * M), φ k (x', y') * g (x', y') := fun x' => by
      rw [intervalIntegral_finset_sum]
      · refine Finset.sum_congr rfl fun k _ => intervalIntegral.integral_const_mul _ _
      · intro k _
        exact (continuous_const.mul (((hφ_cd k).continuous.mul hg_cont).comp
          (continuous_const.prodMk continuous_id))).intervalIntegrable _ _
    simp_rw [hy_sum]
    have hcx : ∀ k, Continuous (fun x' => ∫ y' in (0 : ℝ)..(2 * π * M), φ k (x', y') * g (x', y')) := fun k => by
      rw [show (fun x' => ∫ y' in (0 : ℝ)..(2 * π * M), φ k (x', y') * g (x', y')) =
          fun x' => ∫ y' in Ioc (0 : ℝ) (2 * π * M), φ k (x', y') * g (x', y') from
        funext fun _ => intervalIntegral.integral_of_le (by positivity)]
      exact (continuous_parametric_integral_of_continuous ((hφ_cd k).continuous.mul hg_cont) isCompact_Icc).congr
        fun _ => MeasureTheory.setIntegral_congr_set Ioc_ae_eq_Icc.symm
    rw [intervalIntegral_finset_sum]
    · simp_rw [intervalIntegral.integral_const_mul]; ring
    · intro k _; exact (continuous_const.mul (hcx k)).intervalIntegrable _ _
  have hcd : ContDiff ℝ ∞ (fejer2D N M n g) := by
    rw [hfejer_sum]
    exact contDiff_const.mul (ContDiff.sum fun k _ => (hφ_cd k).mul contDiff_const)
  exact ⟨hcd, hperX⟩

/-- `fejer2D` commutes with `∂_x` and `∂_y` on globally `C¹` functions with bounded derivatives. -/
private lemma deriv_x_fejer2D {N M : ℝ} (n : ℕ) {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ 1 g)
    (hg_bd : ∃ B, ∀ q, ‖fderiv ℝ g q‖ ≤ B) (q : ℝ × ℝ) :
    deriv (fun x => fejer2D N M n g (x, q.2)) q.1 =
      fejer2D N M n (fun p => fderiv ℝ g p (1, 0)) q := by
  obtain ⟨B, hB⟩ := hg_bd
  have hfk_cont : Continuous (fejerK n) := (fejerK_contDiff n).continuous
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (-π) π) hfk_cont.continuousOn
  set K0 := max K 0
  have hK_le : ∀ t ∈ Icc (-π) π, |fejerK n t| ≤ K0 := fun t ht => by
    have := (hK t ht).trans (le_max_left K 0); rwa [Real.norm_eq_abs] at this
  have hB0 : 0 ≤ max B 0 := le_max_right _ _
  have hdx_g : ∀ p : ℝ × ℝ, HasDerivAt (fun x => g (x, p.2)) (fderiv ℝ g p (1, 0)) p.1 := fun p => by
    have hfd := (hg.differentiable (by simp) p).hasFDerivAt
    have hl : HasDerivAt (fun x : ℝ => (x, p.2)) ((1 : ℝ), (0 : ℝ)) p.1 :=
      (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
    exact HasFDerivAt.comp_hasDerivAt p.1 hfd hl
  have hdx_cont : Continuous (fun p : ℝ × ℝ => fderiv ℝ g p (1, 0)) :=
    (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).continuous.comp (hg.continuous_fderiv (by simp))
  have hdx_bd : ∀ p : ℝ × ℝ, |fderiv ℝ g p (1, 0)| ≤ max B 0 := fun p => by
    rw [← Real.norm_eq_abs]
    calc ‖fderiv ℝ g p (1, 0)‖ ≤ ‖fderiv ℝ g p‖ * ‖((1 : ℝ), (0 : ℝ))‖ := ContinuousLinearMap.le_opNorm _ _
      _ = ‖fderiv ℝ g p‖ := by simp [Prod.norm_def]
      _ ≤ max B 0 := (hB p).trans (le_max_left B 0)
  have hinner_deriv : ∀ u ∈ uIcc (-π) π, ∀ x : ℝ,
      HasDerivAt (fun s => ∫ v in (-π)..π, fejerK n u * fejerK n v * g (s - N * u, q.2 - M * v))
        (∫ v in (-π)..π, fejerK n u * fejerK n v * fderiv ℝ g (x - N * u, q.2 - M * v) (1, 0)) x := by
    intro u hu x
    rw [uIcc_of_le (by linarith [pi_pos])] at hu
    have hd := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := volume)
      (F := fun s v => fejerK n u * fejerK n v * g (s - N * u, q.2 - M * v))
      (F' := fun s v => fejerK n u * fejerK n v * fderiv ℝ g (s - N * u, q.2 - M * v) (1, 0))
      (bound := fun _ => K0 * K0 * max B 0) (s := univ) (x₀ := x) (a := -π) (b := π)
      Filter.univ_mem
      (Eventually.of_forall fun s =>
        ((continuous_const.mul hfk_cont).mul
          (hg.continuous.comp (continuous_const.prodMk (continuous_const.sub (continuous_const.mul continuous_id))))).aestronglyMeasurable)
      (((continuous_const.mul hfk_cont).mul
        (hg.continuous.comp (continuous_const.prodMk (continuous_const.sub (continuous_const.mul continuous_id))))).intervalIntegrable _ _)
      (((continuous_const.mul hfk_cont).mul
        (hdx_cont.comp (continuous_const.prodMk (continuous_const.sub (continuous_const.mul continuous_id))))).aestronglyMeasurable)
      (Eventually.of_forall fun v hv s _ => by
        rw [uIoc_of_le (by linarith [pi_pos])] at hv
        rw [Real.norm_eq_abs, abs_mul, abs_mul]
        exact mul_le_mul (mul_le_mul (hK_le u hu) (hK_le v ⟨hv.1.le, hv.2⟩) (abs_nonneg _) (le_max_right _ _))
          (hdx_bd _) (abs_nonneg _) (by positivity))
      intervalIntegrable_const
      (Eventually.of_forall fun v _ s _ => by
        have h1 := (hdx_g (s - N * u, q.2 - M * v)).comp s ((hasDerivAt_id s).sub_const (N * u))
        simpa using h1.const_mul (fejerK n u * fejerK n v))
    exact hd.2
  have houter := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume)
    (F := fun s u => ∫ v in (-π)..π, fejerK n u * fejerK n v * g (s - N * u, q.2 - M * v))
    (F' := fun s u => ∫ v in (-π)..π, fejerK n u * fejerK n v * fderiv ℝ g (s - N * u, q.2 - M * v) (1, 0))
    (bound := fun _ => (2 * π) * (K0 * K0 * max B 0)) (s := univ) (x₀ := q.1) (a := -π) (b := π)
    Filter.univ_mem
    (Eventually.of_forall fun s => by
      have hc : Continuous (fun u => ∫ v in (-π)..π, fejerK n u * fejerK n v * g (s - N * u, q.2 - M * v)) := by
        rw [show (fun u => ∫ v in (-π)..π, fejerK n u * fejerK n v * g (s - N * u, q.2 - M * v)) =
            fun u => ∫ v in Ioc (-π) π, fejerK n u * fejerK n v * g (s - N * u, q.2 - M * v) from
          funext fun _ => intervalIntegral.integral_of_le (by linarith [pi_pos])]
        exact (continuous_parametric_integral_of_continuous
          (by have := hg.continuous; fun_prop) isCompact_Icc).congr
          fun _ => MeasureTheory.setIntegral_congr_set Ioc_ae_eq_Icc.symm
      exact hc.aestronglyMeasurable)
    (by
      have hc : Continuous (fun u => ∫ v in (-π)..π, fejerK n u * fejerK n v * g (q.1 - N * u, q.2 - M * v)) := by
        rw [show (fun u => ∫ v in (-π)..π, fejerK n u * fejerK n v * g (q.1 - N * u, q.2 - M * v)) =
            fun u => ∫ v in Ioc (-π) π, fejerK n u * fejerK n v * g (q.1 - N * u, q.2 - M * v) from
          funext fun _ => intervalIntegral.integral_of_le (by linarith [pi_pos])]
        exact (continuous_parametric_integral_of_continuous
          (by have := hg.continuous; fun_prop) isCompact_Icc).congr
          fun _ => MeasureTheory.setIntegral_congr_set Ioc_ae_eq_Icc.symm
      exact hc.intervalIntegrable _ _)
    (by
      have hc : Continuous (fun u => ∫ v in (-π)..π, fejerK n u * fejerK n v * fderiv ℝ g (q.1 - N * u, q.2 - M * v) (1, 0)) := by
        rw [show (fun u => ∫ v in (-π)..π, fejerK n u * fejerK n v * fderiv ℝ g (q.1 - N * u, q.2 - M * v) (1, 0)) =
            fun u => ∫ v in Ioc (-π) π, fejerK n u * fejerK n v * fderiv ℝ g (q.1 - N * u, q.2 - M * v) (1, 0) from
          funext fun _ => intervalIntegral.integral_of_le (by linarith [pi_pos])]
        exact (continuous_parametric_integral_of_continuous (by fun_prop) isCompact_Icc).congr
          fun _ => MeasureTheory.setIntegral_congr_set Ioc_ae_eq_Icc.symm
      exact hc.aestronglyMeasurable)
    (Eventually.of_forall fun u hu s _ => by
      rw [uIoc_of_le (by linarith [pi_pos])] at hu
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const (C := K0 * K0 * max B 0)
        (a := -π) (b := π) (f := fun v => fejerK n u * fejerK n v * fderiv ℝ g (s - N * u, q.2 - M * v) (1, 0))
        fun v hv => by
          rw [uIoc_of_le (by linarith [pi_pos])] at hv
          rw [Real.norm_eq_abs, abs_mul, abs_mul]
          exact mul_le_mul (mul_le_mul (hK_le u ⟨hu.1.le, hu.2⟩) (hK_le v ⟨hv.1.le, hv.2⟩)
            (abs_nonneg _) (le_max_right _ _)) (hdx_bd _) (abs_nonneg _) (by positivity)
      rw [show |π - -π| = 2 * π by rw [sub_neg_eq_add, ← two_mul, abs_of_pos (by positivity)]] at hle
      linarith)
    intervalIntegrable_const
    (Eventually.of_forall fun u hu s _ => hinner_deriv u (Ioc_subset_Icc_self hu) s)
  unfold fejer2D
  exact (houter.2.const_mul ((2 * π)⁻¹ * (2 * π)⁻¹)).deriv

private lemma deriv_y_fejer2D {N M : ℝ} (n : ℕ) {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ 1 g)
    (hg_bd : ∃ B, ∀ q, ‖fderiv ℝ g q‖ ≤ B) (q : ℝ × ℝ) :
    deriv (fun y => fejer2D N M n g (q.1, y)) q.2 =
      fejer2D N M n (fun p => fderiv ℝ g p (0, 1)) q := by
  obtain ⟨B, hB⟩ := hg_bd
  have hfk_cont : Continuous (fejerK n) := (fejerK_contDiff n).continuous
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (-π) π) hfk_cont.continuousOn
  set K0 := max K 0
  have hK_le : ∀ t ∈ Icc (-π) π, |fejerK n t| ≤ K0 := fun t ht => by
    have := (hK t ht).trans (le_max_left K 0); rwa [Real.norm_eq_abs] at this
  have hdy_g : ∀ p : ℝ × ℝ, HasDerivAt (fun y => g (p.1, y)) (fderiv ℝ g p (0, 1)) p.2 := fun p => by
    have hfd := (hg.differentiable (by simp) p).hasFDerivAt
    have hl : HasDerivAt (fun y : ℝ => (p.1, y)) ((0 : ℝ), (1 : ℝ)) p.2 :=
      (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
    exact HasFDerivAt.comp_hasDerivAt p.2 hfd hl
  have hdy_cont : Continuous (fun p : ℝ × ℝ => fderiv ℝ g p (0, 1)) :=
    (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).continuous.comp (hg.continuous_fderiv (by simp))
  have hdy_bd : ∀ p : ℝ × ℝ, |fderiv ℝ g p (0, 1)| ≤ max B 0 := fun p => by
    rw [← Real.norm_eq_abs]
    calc ‖fderiv ℝ g p (0, 1)‖ ≤ ‖fderiv ℝ g p‖ * ‖((0 : ℝ), (1 : ℝ))‖ := ContinuousLinearMap.le_opNorm _ _
      _ = ‖fderiv ℝ g p‖ := by simp [Prod.norm_def]
      _ ≤ max B 0 := (hB p).trans (le_max_left B 0)
  have hinner_deriv : ∀ u ∈ uIcc (-π) π, ∀ y : ℝ,
      HasDerivAt (fun s => ∫ v in (-π)..π, fejerK n u * fejerK n v * g (q.1 - N * u, s - M * v))
        (∫ v in (-π)..π, fejerK n u * fejerK n v * fderiv ℝ g (q.1 - N * u, y - M * v) (0, 1)) y := by
    intro u hu y
    rw [uIcc_of_le (by linarith [pi_pos])] at hu
    have hd := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := volume)
      (F := fun s v => fejerK n u * fejerK n v * g (q.1 - N * u, s - M * v))
      (F' := fun s v => fejerK n u * fejerK n v * fderiv ℝ g (q.1 - N * u, s - M * v) (0, 1))
      (bound := fun _ => K0 * K0 * max B 0) (s := univ) (x₀ := y) (a := -π) (b := π)
      Filter.univ_mem
      (Eventually.of_forall fun s =>
        ((continuous_const.mul hfk_cont).mul
          (hg.continuous.comp (continuous_const.prodMk (continuous_const.sub (continuous_const.mul continuous_id))))).aestronglyMeasurable)
      (((continuous_const.mul hfk_cont).mul
        (hg.continuous.comp (continuous_const.prodMk (continuous_const.sub (continuous_const.mul continuous_id))))).intervalIntegrable _ _)
      (((continuous_const.mul hfk_cont).mul
        (hdy_cont.comp (continuous_const.prodMk (continuous_const.sub (continuous_const.mul continuous_id))))).aestronglyMeasurable)
      (Eventually.of_forall fun v hv s _ => by
        rw [uIoc_of_le (by linarith [pi_pos])] at hv
        rw [Real.norm_eq_abs, abs_mul, abs_mul]
        exact mul_le_mul (mul_le_mul (hK_le u hu) (hK_le v ⟨hv.1.le, hv.2⟩) (abs_nonneg _) (le_max_right _ _))
          (hdy_bd _) (abs_nonneg _) (by positivity))
      intervalIntegrable_const
      (Eventually.of_forall fun v _ s _ => by
        have h1 := (hdy_g (q.1 - N * u, s - M * v)).comp s ((hasDerivAt_id s).sub_const (M * v))
        simpa using h1.const_mul (fejerK n u * fejerK n v))
    exact hd.2
  have houter := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume)
    (F := fun s u => ∫ v in (-π)..π, fejerK n u * fejerK n v * g (q.1 - N * u, s - M * v))
    (F' := fun s u => ∫ v in (-π)..π, fejerK n u * fejerK n v * fderiv ℝ g (q.1 - N * u, s - M * v) (0, 1))
    (bound := fun _ => (2 * π) * (K0 * K0 * max B 0)) (s := univ) (x₀ := q.2) (a := -π) (b := π)
    Filter.univ_mem
    (Eventually.of_forall fun s => by
      have hc : Continuous (fun u => ∫ v in (-π)..π, fejerK n u * fejerK n v * g (q.1 - N * u, s - M * v)) := by
        rw [show (fun u => ∫ v in (-π)..π, fejerK n u * fejerK n v * g (q.1 - N * u, s - M * v)) =
            fun u => ∫ v in Ioc (-π) π, fejerK n u * fejerK n v * g (q.1 - N * u, s - M * v) from
          funext fun _ => intervalIntegral.integral_of_le (by linarith [pi_pos])]
        exact (continuous_parametric_integral_of_continuous
          (by have := hg.continuous; fun_prop) isCompact_Icc).congr
          fun _ => MeasureTheory.setIntegral_congr_set Ioc_ae_eq_Icc.symm
      exact hc.aestronglyMeasurable)
    (by
      have hc : Continuous (fun u => ∫ v in (-π)..π, fejerK n u * fejerK n v * g (q.1 - N * u, q.2 - M * v)) := by
        rw [show (fun u => ∫ v in (-π)..π, fejerK n u * fejerK n v * g (q.1 - N * u, q.2 - M * v)) =
            fun u => ∫ v in Ioc (-π) π, fejerK n u * fejerK n v * g (q.1 - N * u, q.2 - M * v) from
          funext fun _ => intervalIntegral.integral_of_le (by linarith [pi_pos])]
        exact (continuous_parametric_integral_of_continuous
          (by have := hg.continuous; fun_prop) isCompact_Icc).congr
          fun _ => MeasureTheory.setIntegral_congr_set Ioc_ae_eq_Icc.symm
      exact hc.intervalIntegrable _ _)
    (by
      have hc : Continuous (fun u => ∫ v in (-π)..π, fejerK n u * fejerK n v * fderiv ℝ g (q.1 - N * u, q.2 - M * v) (0, 1)) := by
        rw [show (fun u => ∫ v in (-π)..π, fejerK n u * fejerK n v * fderiv ℝ g (q.1 - N * u, q.2 - M * v) (0, 1)) =
            fun u => ∫ v in Ioc (-π) π, fejerK n u * fejerK n v * fderiv ℝ g (q.1 - N * u, q.2 - M * v) (0, 1) from
          funext fun _ => intervalIntegral.integral_of_le (by linarith [pi_pos])]
        exact (continuous_parametric_integral_of_continuous (by fun_prop) isCompact_Icc).congr
          fun _ => MeasureTheory.setIntegral_congr_set Ioc_ae_eq_Icc.symm
      exact hc.aestronglyMeasurable)
    (Eventually.of_forall fun u hu s _ => by
      rw [uIoc_of_le (by linarith [pi_pos])] at hu
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const (C := K0 * K0 * max B 0)
        (a := -π) (b := π) (f := fun v => fejerK n u * fejerK n v * fderiv ℝ g (q.1 - N * u, s - M * v) (0, 1))
        fun v hv => by
          rw [uIoc_of_le (by linarith [pi_pos])] at hv
          rw [Real.norm_eq_abs, abs_mul, abs_mul]
          exact mul_le_mul (mul_le_mul (hK_le u ⟨hu.1.le, hu.2⟩) (hK_le v ⟨hv.1.le, hv.2⟩)
            (abs_nonneg _) (le_max_right _ _)) (hdy_bd _) (abs_nonneg _) (by positivity)
      rw [show |π - -π| = 2 * π by rw [sub_neg_eq_add, ← two_mul, abs_of_pos (by positivity)]] at hle
      linarith)
    intervalIntegrable_const
    (Eventually.of_forall fun u hu s _ => hinner_deriv u (Ioc_subset_Icc_self hu) s)
  unfold fejer2D
  exact (houter.2.const_mul ((2 * π)⁻¹ * (2 * π)⁻¹)).deriv

/-- Pointwise sup-norm contraction of `fejer2D`. -/
lemma abs_fejer2D_le {N M : ℝ} (n : ℕ) {g : ℝ × ℝ → ℝ} {B : ℝ} (_hB : 0 ≤ B)
    (hg_cont : Continuous g) (hg_bd : ∀ q, |g q| ≤ B) (q : ℝ × ℝ) :
    |fejer2D N M n g q| ≤ B := by
  unfold fejer2D
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 * π)⁻¹ * (2 * π)⁻¹)]
  have hpi : -π ≤ π := by linarith [pi_pos]
  have hinner : ∀ u ∈ Icc (-π) π,
      |∫ v in (-π)..π, fejerK n u * fejerK n v * g (q.1 - N * u, q.2 - M * v)| ≤
        (2 * π) * B * fejerK n u := fun u _ => by
    calc |∫ v in (-π)..π, fejerK n u * fejerK n v * g (q.1 - N * u, q.2 - M * v)|
        ≤ ∫ v in (-π)..π, |fejerK n u * fejerK n v * g (q.1 - N * u, q.2 - M * v)| :=
          intervalIntegral.abs_integral_le_integral_abs hpi
      _ ≤ ∫ v in (-π)..π, fejerK n u * fejerK n v * B := by
          refine intervalIntegral.integral_mono_on hpi ?_ ?_ fun v _ => ?_
          · exact (((continuous_const.mul (fejerK_contDiff n).continuous).mul
              (hg_cont.comp (continuous_const.prodMk (continuous_const.sub (continuous_const.mul continuous_id))))).abs).intervalIntegrable _ _
          · exact ((continuous_const.mul (fejerK_contDiff n).continuous).mul continuous_const).intervalIntegrable _ _
          · rw [abs_mul, abs_mul, abs_of_nonneg (fejerK_nonneg n u), abs_of_nonneg (fejerK_nonneg n v)]
            exact mul_le_mul_of_nonneg_left (hg_bd _) (mul_nonneg (fejerK_nonneg n u) (fejerK_nonneg n v))
      _ = (2 * π) * B * fejerK n u := by
          have hrew : (fun v => fejerK n u * fejerK n v * B) = fun v => (fejerK n u * B) * fejerK n v :=
            funext fun _ => by ring
          rw [hrew, intervalIntegral.integral_const_mul, fejerK_integral n]; ring
  calc (2 * π)⁻¹ * (2 * π)⁻¹ * |∫ u in (-π)..π, ∫ v in (-π)..π,
        fejerK n u * fejerK n v * g (q.1 - N * u, q.2 - M * v)|
      ≤ (2 * π)⁻¹ * (2 * π)⁻¹ * ∫ u in (-π)..π,
          |∫ v in (-π)..π, fejerK n u * fejerK n v * g (q.1 - N * u, q.2 - M * v)| :=
        mul_le_mul_of_nonneg_left (intervalIntegral.abs_integral_le_integral_abs hpi) (by positivity)
    _ ≤ (2 * π)⁻¹ * (2 * π)⁻¹ * ∫ u in (-π)..π, (2 * π) * B * fejerK n u := by
        refine mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on hpi ?_ ?_ hinner) (by positivity)
        · have hc : Continuous (fun u => ∫ v in (-π)..π, fejerK n u * fejerK n v * g (q.1 - N * u, q.2 - M * v)) := by
            rw [show (fun u => ∫ v in (-π)..π, fejerK n u * fejerK n v * g (q.1 - N * u, q.2 - M * v)) =
                fun u => ∫ v in Ioc (-π) π, fejerK n u * fejerK n v * g (q.1 - N * u, q.2 - M * v) from
              funext fun _ => intervalIntegral.integral_of_le hpi]
            exact (continuous_parametric_integral_of_continuous
              (by have := (fejerK_contDiff n).continuous; fun_prop) isCompact_Icc).congr
              fun _ => MeasureTheory.setIntegral_congr_set Ioc_ae_eq_Icc.symm
          exact hc.abs.intervalIntegrable _ _
        · exact (continuous_const.mul (fejerK_contDiff n).continuous).intervalIntegrable _ _
    _ = B := by
        rw [intervalIntegral.integral_const_mul, fejerK_integral n]
        field_simp [Real.pi_ne_zero]

/-- Derivative bound: if `g` is globally `ContDiff ℝ m` with `‖iteratedFDeriv ℝ k g q‖ ≤ B` for
all `k ≤ m` and `q`, and doubly periodic (`2πN`, `2πM`), then `|dxy a b (fejer2D N M n g) q| ≤ B`
for all `a + b ≤ m`. -/
lemma abs_dxy_fejer2D_le {N M : ℝ} (hN : 0 < N) (hM : 0 < M) (n m : ℕ)
    {g : ℝ × ℝ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hg_cd : ContDiff ℝ m g)
    (hg_bd : ∀ k ≤ m, ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ k g q‖ ≤ B)
    (hg_perX : ∀ q : ℝ × ℝ, g (q.1 + 2 * π * N, q.2) = g q)
    (hg_perY : ∀ q : ℝ × ℝ, g (q.1, q.2 + 2 * π * M) = g q) :
    ∀ a b : ℕ, a + b ≤ m → ∀ q : ℝ × ℝ, |dxy a b (fejer2D N M n g) q| ≤ B := by
  -- Helper: directional derivative `fderiv ℝ h · v` preserves `ContDiff`, bounds, and periodicity
  have hdir_props : ∀ (k : ℕ) (v : ℝ × ℝ), ‖v‖ = 1 →
      ∀ (h : ℝ × ℝ → ℝ), ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) h →
        (∀ r ≤ k + 1, ∀ q, ‖iteratedFDeriv ℝ r h q‖ ≤ B) →
        (∀ q, h (q.1 + 2 * π * N, q.2) = h q) →
        (∀ q, h (q.1, q.2 + 2 * π * M) = h q) →
        ContDiff ℝ (k : WithTop ℕ∞) (fun p => fderiv ℝ h p v) ∧
        (∀ r ≤ k, ∀ q, ‖iteratedFDeriv ℝ r (fun p => fderiv ℝ h p v) q‖ ≤ B) ∧
        (∀ q, fderiv ℝ h (q.1 + 2 * π * N, q.2) v = fderiv ℝ h q v) ∧
        (∀ q, fderiv ℝ h (q.1, q.2 + 2 * π * M) v = fderiv ℝ h q v) := by
    intro k v hv h hcd hbd hpx hpy
    have hcd_fd : ContDiff ℝ (k : WithTop ℕ∞) (fderiv ℝ h) := by
      have hcast : ((k + 1 : ℕ) : WithTop ℕ∞) = (k : WithTop ℕ∞) + 1 := by push_cast; rfl
      rw [hcast] at hcd
      exact (contDiff_succ_iff_fderiv.1 hcd).2.2
    let L : (ℝ × ℝ →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v
    have hnormL : ‖L‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun F => ?_
      change ‖F v‖ ≤ 1 * ‖F‖
      calc ‖F v‖ ≤ ‖F‖ * ‖v‖ := F.le_opNorm v
        _ = 1 * ‖F‖ := by rw [hv]; ring
    refine ⟨L.contDiff.comp hcd_fd, fun r hr q => ?_, fun q => ?_, fun q => ?_⟩
    · have hcd_r : ContDiff ℝ (r : WithTop ℕ∞) (fderiv ℝ h) := hcd_fd.of_le (by exact_mod_cast hr)
      have heq_it : iteratedFDeriv ℝ r (fun w => L (fderiv ℝ h w)) q =
          L.compContinuousMultilinearMap (iteratedFDeriv ℝ r (fderiv ℝ h) q) :=
        L.iteratedFDeriv_comp_left hcd_r.contDiffAt le_rfl
      change ‖iteratedFDeriv ℝ r (fun w => L (fderiv ℝ h w)) q‖ ≤ B
      rw [heq_it]
      calc ‖L.compContinuousMultilinearMap (iteratedFDeriv ℝ r (fderiv ℝ h) q)‖
          ≤ ‖L‖ * ‖iteratedFDeriv ℝ r (fderiv ℝ h) q‖ := ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _
        _ ≤ 1 * ‖iteratedFDeriv ℝ (r + 1) h q‖ := by
            rw [norm_iteratedFDeriv_fderiv]
            exact mul_le_mul_of_nonneg_right hnormL (norm_nonneg _)
        _ = ‖iteratedFDeriv ℝ (r + 1) h q‖ := one_mul _
        _ ≤ B := hbd (r + 1) (by omega) q
    · have hshift : (fun w : ℝ × ℝ => h (w + (2 * π * N, 0))) = h := funext fun w => by
        change h (w.1 + 2 * π * N, w.2 + 0) = h w; rw [add_zero]; exact hpx w
      have hfd := fderiv_comp_add_right (𝕜 := ℝ) (2 * π * N, (0 : ℝ)) (f := h) (x := q)
      rw [hshift] at hfd
      have hq : q + (2 * π * N, (0 : ℝ)) = (q.1 + 2 * π * N, q.2) := by ext <;> simp
      rw [hq] at hfd; rw [← hfd]
    · have hshift : (fun w : ℝ × ℝ => h (w + (0, 2 * π * M))) = h := funext fun w => by
        change h (w.1 + 0, w.2 + 2 * π * M) = h w; rw [add_zero]; exact hpy w
      have hfd := fderiv_comp_add_right (𝕜 := ℝ) ((0 : ℝ), 2 * π * M) (f := h) (x := q)
      rw [hshift] at hfd
      have hq : q + ((0 : ℝ), 2 * π * M) = (q.1, q.2 + 2 * π * M) := by ext <;> simp
      rw [hq] at hfd; rw [← hfd]
  -- Step 1: Pure `x`-derivatives (`b = 0`) by induction on `a`
  have hcomm_x : ∀ a : ℕ, ∀ (h : ℝ × ℝ → ℝ),
      ContDiff ℝ (a : WithTop ℕ∞) h →
      (∀ r ≤ a, ∀ q, ‖iteratedFDeriv ℝ r h q‖ ≤ B) →
      (∀ q, h (q.1 + 2 * π * N, q.2) = h q) →
      (∀ q, h (q.1, q.2 + 2 * π * M) = h q) →
      ∀ q, dxy a 0 (fejer2D N M n h) q =
        fejer2D N M n (fun p => iteratedFDeriv ℝ a h p (fun _ : Fin a => (1, 0))) q := by
    intro a
    induction a with
    | zero =>
      intro h _ _ _ _ q
      rw [dxy_eq_dxyRaw, dxyRaw_zero_zero]
      unfold fejer2D; simp
    | succ a ih =>
      intro h hcd hbd hpx hpy q
      have hcd_1 : ContDiff ℝ 1 h := hcd.of_le (by norm_cast; omega)
      have hfd_bd : ∃ B', ∀ p, ‖fderiv ℝ h p‖ ≤ B' := ⟨B, fun p => by
        have := hbd 1 (by omega) p; rwa [norm_iteratedFDeriv_one] at this⟩
      have hfn_cd : ContDiff ℝ ∞ (fejer2D N M n h) :=
        (fejer2D_contDiff_and_perX hN hM n hcd_1.continuous hpx hpy).1
      rw [dxy_eq_dxyRaw, dxyRaw_succ_x a hfn_cd q]
      have hdx_eq : (fun p => deriv (fun x => fejer2D N M n h (x, p.2)) p.1) =
          fejer2D N M n (fun p => fderiv ℝ h p (1, 0)) := funext fun p =>
        deriv_x_fejer2D n hcd_1 hfd_bd p
      rw [hdx_eq, ← dxy_eq_dxyRaw]
      obtain ⟨h1, h2, h3, h4⟩ := hdir_props a (1, 0) (by simp [Prod.norm_def]) h hcd hbd hpx hpy
      rw [ih _ h1 h2 h3 h4 q]
      unfold fejer2D; congr 1; apply intervalIntegral.integral_congr; intro u _
      apply intervalIntegral.integral_congr; intro v _; dsimp only; congr 1
      set p := (q.1 - N * u, q.2 - M * v)
      have hcd_fd : ContDiff ℝ (a : WithTop ℕ∞) (fderiv ℝ h) := by
        have hcast : ((a + 1 : ℕ) : WithTop ℕ∞) = (a : WithTop ℕ∞) + 1 := by push_cast; rfl
        rw [hcast] at hcd; exact (contDiff_succ_iff_fderiv.1 hcd).2.2
      let L : (ℝ × ℝ →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))
      have heq_it : iteratedFDeriv ℝ a (fun w => L (fderiv ℝ h w)) p =
          L.compContinuousMultilinearMap (iteratedFDeriv ℝ a (fderiv ℝ h) p) :=
        L.iteratedFDeriv_comp_left hcd_fd.contDiffAt le_rfl
      change iteratedFDeriv ℝ a (fun w => L (fderiv ℝ h w)) p (fun _ => (1, 0)) = _
      rw [heq_it]
      change (iteratedFDeriv ℝ a (fderiv ℝ h) p (fun _ => (1, 0))) (1, 0) = _
      have hsucc := iteratedFDeriv_succ_apply_right (𝕜 := ℝ) (f := h) (n := a) (x := p)
        (fun _ : Fin (a + 1) => ((1 : ℝ), (0 : ℝ)))
      have hinit : Fin.init (fun _ : Fin (a + 1) => ((1 : ℝ), (0 : ℝ))) = fun _ : Fin a => (1, 0) := rfl
      rw [hinit] at hsucc
      exact hsucc.symm
  -- Step 2: General `(a, b)` by induction on `b` (no permutation needed!)
  have hcomm_xy : ∀ b a : ℕ, ∀ (h : ℝ × ℝ → ℝ),
      ContDiff ℝ ((a + b : ℕ) : WithTop ℕ∞) h →
      (∀ r ≤ a + b, ∀ q, ‖iteratedFDeriv ℝ r h q‖ ≤ B) →
      (∀ q, h (q.1 + 2 * π * N, q.2) = h q) →
      (∀ q, h (q.1, q.2 + 2 * π * M) = h q) →
      ∀ q, dxy a b (fejer2D N M n h) q =
        fejer2D N M n (fun p => iteratedFDeriv ℝ (a + b) h p
          (fun l : Fin (a + b) => if l.1 < a then (1, 0) else (0, 1))) q := by
    intro b
    induction b with
    | zero =>
      intro a h hcd hbd hpx hpy q
      simp only [add_zero] at hcd hbd ⊢
      rw [hcomm_x a h hcd hbd hpx hpy q]
      unfold fejer2D; congr 1; apply intervalIntegral.integral_congr; intro u _
      apply intervalIntegral.integral_congr; intro v _; dsimp only; congr 1; congr 1
      ext l <;> simp [l.2]
    | succ b ih =>
      intro a h hcd hbd hpx hpy q
      have hcd_1 : ContDiff ℝ 1 h := hcd.of_le (by norm_cast; omega)
      have hfd_bd : ∃ B', ∀ p, ‖fderiv ℝ h p‖ ≤ B' := ⟨B, fun p => by
        have := hbd 1 (by omega) p; rwa [norm_iteratedFDeriv_one] at this⟩
      have hfn_cd : ContDiff ℝ ∞ (fejer2D N M n h) :=
        (fejer2D_contDiff_and_perX hN hM n hcd_1.continuous hpx hpy).1
      rw [dxy_eq_dxyRaw, dxyRaw_succ_y a b hfn_cd q]
      have hdy_eq : (fun p => deriv (fun y => fejer2D N M n h (p.1, y)) p.2) =
          fejer2D N M n (fun p => fderiv ℝ h p (0, 1)) := funext fun p =>
        deriv_y_fejer2D n hcd_1 hfd_bd p
      rw [hdy_eq, ← dxy_eq_dxyRaw]
      have hcd' : ContDiff ℝ (((a + b) + 1 : ℕ) : WithTop ℕ∞) h := by
        simpa [Nat.add_assoc] using hcd
      obtain ⟨h1, h2, h3, h4⟩ := hdir_props (a + b) (0, 1) (by simp [Prod.norm_def]) h hcd'
        (fun r hr => hbd r (by omega)) hpx hpy
      rw [ih a _ h1 h2 h3 h4 q]
      unfold fejer2D; congr 1; apply intervalIntegral.integral_congr; intro u _
      apply intervalIntegral.integral_congr; intro v _; dsimp only; congr 1
      set p := (q.1 - N * u, q.2 - M * v)
      have hcd_fd : ContDiff ℝ ((a + b : ℕ) : WithTop ℕ∞) (fderiv ℝ h) := by
        have hcast : (((a + b) + 1 : ℕ) : WithTop ℕ∞) = ((a + b : ℕ) : WithTop ℕ∞) + 1 := by push_cast; rfl
        rw [hcast] at hcd'; exact (contDiff_succ_iff_fderiv.1 hcd').2.2
      let L : (ℝ × ℝ →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))
      have heq_it : iteratedFDeriv ℝ (a + b) (fun w => L (fderiv ℝ h w)) p =
          L.compContinuousMultilinearMap (iteratedFDeriv ℝ (a + b) (fderiv ℝ h) p) :=
        L.iteratedFDeriv_comp_left hcd_fd.contDiffAt le_rfl
      change iteratedFDeriv ℝ (a + b) (fun w => L (fderiv ℝ h w)) p
          (fun l => if l.1 < a then (1, 0) else (0, 1)) = _
      rw [heq_it]
      change L (iteratedFDeriv ℝ (a + b) (fderiv ℝ h) p
          (fun l => if l.1 < a then (1, 0) else (0, 1))) = _
      have hsucc := iteratedFDeriv_succ_apply_right (𝕜 := ℝ) (f := h) (n := a + b) (x := p)
        (fun l : Fin (a + b + 1) => if l.1 < a then ((1 : ℝ), (0 : ℝ)) else (0, 1))
      have hinit : Fin.init (fun l : Fin (a + b + 1) => if l.1 < a then ((1 : ℝ), (0 : ℝ)) else (0, 1)) =
          fun l : Fin (a + b) => if l.1 < a then ((1 : ℝ), (0 : ℝ)) else (0, 1) := by
        ext l <;> simp [Fin.init]
      have hlast : (if (Fin.last (a + b)).1 < a then ((1 : ℝ), (0 : ℝ)) else (0, 1)) = (0, 1) := by
        simp [show ¬ (a + b < a) by omega]
      rw [hinit, hlast] at hsucc
      exact hsucc.symm
  intro a b hab q
  have hcd' : ContDiff ℝ ((a + b : ℕ) : WithTop ℕ∞) g := hg_cd.of_le (by exact_mod_cast hab)
  rw [hcomm_xy b a g hcd' (fun r hr => hg_bd r (hr.trans hab)) hg_perX hg_perY q]
  refine abs_fejer2D_le n hB ?_ ?_ q
  · exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin (a + b) => ℝ × ℝ) ℝ
      (fun l => if l.1 < a then (1, 0) else (0, 1))).continuous.comp
      (hg_cd.continuous_iteratedFDeriv (by exact_mod_cast hab))
  · intro p
    rw [← Real.norm_eq_abs]
    calc ‖iteratedFDeriv ℝ (a + b) g p (fun l => if l.1 < a then ((1 : ℝ), (0 : ℝ)) else (0, 1))‖
        ≤ ‖iteratedFDeriv ℝ (a + b) g p‖ * ∏ l : Fin (a + b), ‖if l.1 < a then ((1 : ℝ), (0 : ℝ)) else (0, 1)‖ :=
          ContinuousMultilinearMap.le_opNorm _ _
      _ = ‖iteratedFDeriv ℝ (a + b) g p‖ := by
          have h1 : ∀ l : Fin (a + b), ‖if l.1 < a then ((1 : ℝ), (0 : ℝ)) else (0, 1)‖ = 1 := fun l => by
            split_ifs <;> simp [Prod.norm_def]
          simp [h1]
      _ ≤ B := hg_bd (a + b) hab p

/-- Uniform convergence `fejer2D N M n g → g` on `ℝ²` as `n → ∞` for continuous doubly periodic `g`. -/
lemma fejer2D_tendsto_unif {N M : ℝ} (hN : 0 < N) (hM : 0 < M)
    {g : ℝ × ℝ → ℝ} (hg_cont : Continuous g)
    (hg_perX : ∀ q : ℝ × ℝ, g (q.1 + 2 * π * N, q.2) = g q)
    (hg_perY : ∀ q : ℝ × ℝ, g (q.1, q.2 + 2 * π * M) = g q) :
    ∀ ε > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ q : ℝ × ℝ, |fejer2D N M n g q - g q| ≤ ε := by
  -- Global uniform continuity and boundedness of doubly periodic continuous `g`
  have hK : IsCompact (Icc (0 : ℝ) (2 * π * N) ×ˢ Icc (0 : ℝ) (2 * π * M)) :=
    isCompact_Icc.prod isCompact_Icc
  have hK_big : IsCompact (Icc (-(2 * π * N)) (4 * π * N) ×ˢ Icc (-(2 * π * M)) (4 * π * M)) :=
    isCompact_Icc.prod isCompact_Icc
  obtain ⟨Bg, hBg⟩ := hK.exists_bound_of_continuousOn hg_cont.continuousOn
  set B : ℝ := max Bg 1
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hshift_xy : ∀ q : ℝ × ℝ, ∃ p ∈ Icc (0 : ℝ) (2 * π * N) ×ˢ Icc (0 : ℝ) (2 * π * M),
      ∀ w : ℝ × ℝ, g (q + w) = g (p + w) := fun q => by
    let kx : ℤ := ⌊q.1 / (2 * π * N)⌋
    let ky : ℤ := ⌊q.2 / (2 * π * M)⌋
    let px : ℝ := q.1 - kx * (2 * π * N)
    let py : ℝ := q.2 - ky * (2 * π * M)
    have hPN : 0 < 2 * π * N := by positivity
    have hPM : 0 < 2 * π * M := by positivity
    have hpx : px ∈ Icc 0 (2 * π * N) :=
      ⟨by have := (le_div_iff₀ hPN).1 (Int.floor_le (q.1 / (2 * π * N))); dsimp only [px]; linarith,
       by have := (div_lt_iff₀ hPN).1 (Int.lt_floor_add_one (q.1 / (2 * π * N))); dsimp only [px]; linarith⟩
    have hpy : py ∈ Icc 0 (2 * π * M) :=
      ⟨by have := (le_div_iff₀ hPM).1 (Int.floor_le (q.2 / (2 * π * M))); dsimp only [py]; linarith,
       by have := (div_lt_iff₀ hPM).1 (Int.lt_floor_add_one (q.2 / (2 * π * M))); dsimp only [py]; linarith⟩
    refine ⟨(px, py), ⟨hpx, hpy⟩, fun w => ?_⟩
    have hx_per : Function.Periodic (fun x => g (x, q.2 + w.2)) (2 * π * N) := fun x => hg_perX (x, q.2 + w.2)
    have hy_per : Function.Periodic (fun y => g (px + w.1, y)) (2 * π * M) := fun y => hg_perY (px + w.1, y)
    have h1 : g (q.1 + w.1, q.2 + w.2) = g (px + w.1, q.2 + w.2) := by
      have heq : q.1 + w.1 = (px + w.1) + (kx : ℝ) * (2 * π * N) := by dsimp only [px]; ring
      rw [heq]; exact hx_per.int_mul kx (px + w.1)
    have h2 : g (px + w.1, q.2 + w.2) = g (px + w.1, py + w.2) := by
      have heq : q.2 + w.2 = (py + w.2) + (ky : ℝ) * (2 * π * M) := by dsimp only [py]; ring
      rw [heq]; exact hy_per.int_mul ky (py + w.2)
    exact h1.trans h2
  have hg_bd : ∀ q, |g q| ≤ B := fun q => by
    obtain ⟨p, hp, hpeq⟩ := hshift_xy q
    have h0 := hpeq (0, 0)
    rw [Prod.mk_zero_zero, add_zero, add_zero] at h0
    rw [h0]
    have h1 := (hBg p hp).trans (le_max_left Bg 1)
    rwa [Real.norm_eq_abs] at h1
  intro ε hε
  have huc := hK_big.uniformContinuousOn_of_continuous hg_cont.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨η, hη, hη_uc⟩ := huc (ε / 2) (by linarith)
  set δ : ℝ := min π (min (η / (2 * N)) (η / (2 * M)))
  have hδ_pos : 0 < δ := lt_min pi_pos (lt_min (by positivity) (by positivity))
  have hδ_le_π : δ ≤ π := min_le_left _ _
  have hsin_pos : 0 < sin (δ / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  -- Choose `n₀` so that `4 * B / ((n₀ + 1) * sin (δ/2)^2) ≤ ε / 2`
  obtain ⟨n₀, hn₀⟩ := exists_nat_gt (8 * B / (ε * sin (δ / 2) ^ 2))
  refine ⟨n₀, fun n hn q => ?_⟩
  have hpi : -π ≤ π := by linarith [pi_pos]
  -- Write `fejer2D N M n g q - g q = (2π)⁻² ∫∫ K_n(u) K_n(v) (g(q.1 - Nu, q.2 - Mv) - g(q)) dv du`
  have hdiff_eq : fejer2D N M n g q - g q =
      (2 * π)⁻¹ * (2 * π)⁻¹ *
        ∫ u in (-π)..π, ∫ v in (-π)..π,
          fejerK n u * fejerK n v * (g (q.1 - N * u, q.2 - M * v) - g q) := by
    unfold fejer2D
    have h1 : (∫ u in (-π)..π, ∫ v in (-π)..π, fejerK n u * fejerK n v * g q) = (2 * π) * (2 * π) * g q := by
      have hin : ∀ u, (∫ v in (-π)..π, fejerK n u * fejerK n v * g q) = (fejerK n u * g q) * (2 * π) := fun u => by
        have hrew : (fun v => fejerK n u * fejerK n v * g q) = fun v => (fejerK n u * g q) * fejerK n v :=
          funext fun _ => by ring
        rw [hrew, intervalIntegral.integral_const_mul, fejerK_integral n]
      simp_rw [hin]
      have hrew : (fun u => fejerK n u * g q * (2 * π)) = fun u => (g q * (2 * π)) * fejerK n u :=
        funext fun _ => by ring
      rw [hrew, intervalIntegral.integral_const_mul, fejerK_integral n]; ring
    have hsub : (∫ u in (-π)..π, ∫ v in (-π)..π,
          fejerK n u * fejerK n v * (g (q.1 - N * u, q.2 - M * v) - g q)) =
        (∫ u in (-π)..π, ∫ v in (-π)..π, fejerK n u * fejerK n v * g (q.1 - N * u, q.2 - M * v)) -
        (∫ u in (-π)..π, ∫ v in (-π)..π, fejerK n u * fejerK n v * g q) := by
      have hin : ∀ u, (∫ v in (-π)..π, fejerK n u * fejerK n v * (g (q.1 - N * u, q.2 - M * v) - g q)) =
          (∫ v in (-π)..π, fejerK n u * fejerK n v * g (q.1 - N * u, q.2 - M * v)) -
          (∫ v in (-π)..π, fejerK n u * fejerK n v * g q) := fun u => by
        have hrew : (fun v => fejerK n u * fejerK n v * (g (q.1 - N * u, q.2 - M * v) - g q)) =
            fun v => fejerK n u * fejerK n v * g (q.1 - N * u, q.2 - M * v) - fejerK n u * fejerK n v * g q :=
          funext fun _ => by ring
        rw [hrew, intervalIntegral.integral_sub]
        · exact (((continuous_const.mul (fejerK_contDiff n).continuous).mul
            (hg_cont.comp (continuous_const.prodMk (continuous_const.sub (continuous_const.mul continuous_id)))))).intervalIntegrable _ _
        · exact ((continuous_const.mul (fejerK_contDiff n).continuous).mul continuous_const).intervalIntegrable _ _
      simp_rw [hin]
      rw [intervalIntegral.integral_sub]
      · have hc : Continuous (fun u => ∫ v in (-π)..π, fejerK n u * fejerK n v * g (q.1 - N * u, q.2 - M * v)) := by
          rw [show (fun u => ∫ v in (-π)..π, fejerK n u * fejerK n v * g (q.1 - N * u, q.2 - M * v)) =
              fun u => ∫ v in Ioc (-π) π, fejerK n u * fejerK n v * g (q.1 - N * u, q.2 - M * v) from
            funext fun _ => intervalIntegral.integral_of_le hpi]
          exact (continuous_parametric_integral_of_continuous
            (by have := (fejerK_contDiff n).continuous; fun_prop) isCompact_Icc).congr
            fun _ => MeasureTheory.setIntegral_congr_set Ioc_ae_eq_Icc.symm
        exact hc.intervalIntegrable _ _
      · have hin2 : (fun u => ∫ v in (-π)..π, fejerK n u * fejerK n v * g q) =
            fun u => (2 * π * g q) * fejerK n u := funext fun u => by
          have hrew : (fun v => fejerK n u * fejerK n v * g q) = fun v => (fejerK n u * g q) * fejerK n v :=
            funext fun _ => by ring
          rw [hrew, intervalIntegral.integral_const_mul, fejerK_integral n]; ring
        rw [hin2]; exact (continuous_const.mul (fejerK_contDiff n).continuous).intervalIntegrable _ _
    rw [hsub, h1, mul_sub]
    have hcanc : (2 * π)⁻¹ * (2 * π)⁻¹ * (2 * π * (2 * π) * g q) = g q := by field_simp [Real.pi_ne_zero]
    linarith
  -- Pointwise bound on `fejerK n u * fejerK n v * |g(q - (Nu, Mv)) - g q|` for `u, v ∈ [-π, π]`!
  set tail : ℝ := (((n + 1 : ℝ)) * sin (δ / 2) ^ 2)⁻¹
  have htail_bd : 4 * B * tail ≤ ε / 2 := by
    have hn_gt : 8 * B / (ε * sin (δ / 2) ^ 2) < (n + 1 : ℝ) := by
      have : (n₀ : ℝ) ≤ (n : ℝ) := Nat.cast_le.2 hn
      linarith
    have hmul := mul_lt_mul_of_pos_right hn_gt (mul_pos hε (sq_pos_of_pos hsin_pos))
    rw [div_mul_cancel₀ _ (mul_pos hε (sq_pos_of_pos hsin_pos)).ne'] at hmul
    dsimp only [tail]
    rw [← div_eq_mul_inv, div_le_iff₀ (mul_pos (by positivity : (0 : ℝ) < n + 1) (sq_pos_of_pos hsin_pos))]
    linarith
  have hpt_bd : ∀ u ∈ Icc (-π) π, ∀ v ∈ Icc (-π) π,
      fejerK n u * fejerK n v * |g (q.1 - N * u, q.2 - M * v) - g q| ≤
        (ε / 2) * fejerK n u * fejerK n v + 2 * B * tail * (fejerK n u + fejerK n v) := by
    intro u hu v hv
    have hu_abs : |u| ≤ π := abs_le.2 hu
    have hv_abs : |v| ≤ π := abs_le.2 hv
    by_cases hsmall : |u| < δ ∧ |v| < δ
    · have huc_bd : |g (q.1 - N * u, q.2 - M * v) - g q| ≤ ε / 2 := by
        obtain ⟨p, hp, hpeq⟩ := hshift_xy q
        have h0 := hpeq (0, 0)
        rw [Prod.mk_zero_zero, add_zero, add_zero] at h0
        have h1 := hpeq (-(N * u), -(M * v))
        have hq1 : (q.1 - N * u, q.2 - M * v) = q + (-(N * u), -(M * v)) := by ext <;> simp [sub_eq_add_neg]
        rw [hq1, h1, h0]
        have hp_big : p ∈ Icc (-(2 * π * N)) (4 * π * N) ×ˢ Icc (-(2 * π * M)) (4 * π * M) :=
          ⟨⟨by nlinarith [hp.1.1, pi_pos], by nlinarith [hp.1.2, pi_pos]⟩,
           ⟨by nlinarith [hp.2.1, pi_pos], by nlinarith [hp.2.2, pi_pos]⟩⟩
        have hpw_big : p + (-(N * u), -(M * v)) ∈
            Icc (-(2 * π * N)) (4 * π * N) ×ˢ Icc (-(2 * π * M)) (4 * π * M) := by
          have hNu : |N * u| ≤ π * N := by rw [abs_mul, abs_of_pos hN]; nlinarith
          have hMv : |M * v| ≤ π * M := by rw [abs_mul, abs_of_pos hM]; nlinarith
          exact ⟨⟨by change -(2 * π * N) ≤ p.1 + -(N * u); nlinarith [hp.1.1, (abs_le.1 hNu).2, pi_pos],
                  by change p.1 + -(N * u) ≤ 4 * π * N; nlinarith [hp.1.2, (abs_le.1 hNu).1, pi_pos]⟩,
                 ⟨by change -(2 * π * M) ≤ p.2 + -(M * v); nlinarith [hp.2.1, (abs_le.1 hMv).2, pi_pos],
                  by change p.2 + -(M * v) ≤ 4 * π * M; nlinarith [hp.2.2, (abs_le.1 hMv).1, pi_pos]⟩⟩
        have hdist : dist (p + (-(N * u), -(M * v))) p < η := by
          rw [Prod.dist_eq, max_lt_iff]
          constructor
          · rw [Real.dist_eq]; simp only [Prod.fst_add, add_sub_cancel_left, abs_neg, abs_mul, abs_of_pos hN]
            have hδN : δ ≤ η / (2 * N) := (min_le_right _ _).trans (min_le_left _ _)
            have h1' : N * |u| < N * (η / (2 * N)) := mul_lt_mul_of_pos_left (hsmall.1.trans_le hδN) hN
            have h2' : N * (η / (2 * N)) = η / 2 := by field_simp [hN.ne']
            linarith
          · rw [Real.dist_eq]; simp only [Prod.snd_add, add_sub_cancel_left, abs_neg, abs_mul, abs_of_pos hM]
            have hδM : δ ≤ η / (2 * M) := (min_le_right _ _).trans (min_le_right _ _)
            have h1' : M * |v| < M * (η / (2 * M)) := mul_lt_mul_of_pos_left (hsmall.2.trans_le hδM) hM
            have h2' : M * (η / (2 * M)) = η / 2 := by field_simp [hM.ne']
            linarith
        have := (hη_uc _ hpw_big p hp_big hdist).le
        rwa [Real.dist_eq] at this
      have hnn : 0 ≤ 2 * B * tail * (fejerK n u + fejerK n v) := by
        have := fejerK_nonneg n u; have := fejerK_nonneg n v; positivity
      have h1 : fejerK n u * fejerK n v * |g (q.1 - N * u, q.2 - M * v) - g q| ≤
          (ε / 2) * fejerK n u * fejerK n v := by
        have hmul := mul_le_mul_of_nonneg_left huc_bd (mul_nonneg (fejerK_nonneg n u) (fejerK_nonneg n v))
        linarith
      linarith
    · have hdiff_le : |g (q.1 - N * u, q.2 - M * v) - g q| ≤ 2 * B := by
        calc |g (q.1 - N * u, q.2 - M * v) - g q|
            ≤ |g (q.1 - N * u, q.2 - M * v)| + |g q| := abs_sub _ _
          _ ≤ B + B := add_le_add (hg_bd _) (hg_bd _)
          _ = 2 * B := by ring
      have hnn1 : 0 ≤ (ε / 2) * fejerK n u * fejerK n v := by
        have := fejerK_nonneg n u; have := fejerK_nonneg n v; positivity
      rw [not_and_or, not_lt, not_lt] at hsmall
      rcases hsmall with hu_ge | hv_ge
      · have hku : fejerK n u ≤ tail := fejerK_tail_le n hδ_pos hu_ge hu_abs
        have h1 : fejerK n u * fejerK n v * |g (q.1 - N * u, q.2 - M * v) - g q| ≤
            2 * B * tail * fejerK n v := by
          have hkv := fejerK_nonneg n v
          have hku_nn := fejerK_nonneg n u
          calc fejerK n u * fejerK n v * |g (q.1 - N * u, q.2 - M * v) - g q|
              ≤ fejerK n u * fejerK n v * (2 * B) := mul_le_mul_of_nonneg_left hdiff_le (mul_nonneg hku_nn hkv)
            _ ≤ tail * fejerK n v * (2 * B) := by
                have := mul_le_mul_of_nonneg_right hku (mul_nonneg hkv (by positivity : (0 : ℝ) ≤ 2 * B))
                linarith
            _ = 2 * B * tail * fejerK n v := by ring
        have hku_term : 0 ≤ 2 * B * tail * fejerK n u := by have := fejerK_nonneg n u; positivity
        linarith
      · have hkv : fejerK n v ≤ tail := fejerK_tail_le n hδ_pos hv_ge hv_abs
        have h1 : fejerK n u * fejerK n v * |g (q.1 - N * u, q.2 - M * v) - g q| ≤
            2 * B * tail * fejerK n u := by
          have hku_nn := fejerK_nonneg n u
          have hkv_nn := fejerK_nonneg n v
          calc fejerK n u * fejerK n v * |g (q.1 - N * u, q.2 - M * v) - g q|
              ≤ fejerK n u * fejerK n v * (2 * B) := mul_le_mul_of_nonneg_left hdiff_le (mul_nonneg hku_nn hkv_nn)
            _ ≤ fejerK n u * tail * (2 * B) := by
                have := mul_le_mul_of_nonneg_left hkv (mul_nonneg hku_nn (by positivity : (0 : ℝ) ≤ 2 * B))
                linarith
            _ = 2 * B * tail * fejerK n u := by ring
        have hkv_term : 0 ≤ 2 * B * tail * fejerK n v := by have := fejerK_nonneg n v; positivity
        linarith
  -- Integrate `hpt_bd` over `[-π, π] × [-π, π]`
  rw [hdiff_eq, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 * π)⁻¹ * (2 * π)⁻¹)]
  have hinner : ∀ u ∈ Icc (-π) π,
      |∫ v in (-π)..π, fejerK n u * fejerK n v * (g (q.1 - N * u, q.2 - M * v) - g q)| ≤
        (2 * π) * ((ε / 2) * fejerK n u + 2 * B * tail * fejerK n u + 2 * B * tail) := fun u hu => by
    calc |∫ v in (-π)..π, fejerK n u * fejerK n v * (g (q.1 - N * u, q.2 - M * v) - g q)|
        ≤ ∫ v in (-π)..π, |fejerK n u * fejerK n v * (g (q.1 - N * u, q.2 - M * v) - g q)| :=
          intervalIntegral.abs_integral_le_integral_abs hpi
      _ ≤ ∫ v in (-π)..π, ((ε / 2) * fejerK n u * fejerK n v + 2 * B * tail * (fejerK n u + fejerK n v)) := by
          refine intervalIntegral.integral_mono_on hpi ?_ ?_ fun v hv => ?_
          · exact (((continuous_const.mul (fejerK_contDiff n).continuous).mul
              ((hg_cont.comp (continuous_const.prodMk (continuous_const.sub (continuous_const.mul continuous_id)))).sub
                continuous_const)).abs).intervalIntegrable _ _
          · exact (((continuous_const.mul (fejerK_contDiff n).continuous)).add
              (continuous_const.mul (continuous_const.add (fejerK_contDiff n).continuous))).intervalIntegrable _ _
          · rw [abs_mul, abs_mul, abs_of_nonneg (fejerK_nonneg n u), abs_of_nonneg (fejerK_nonneg n v)]
            exact hpt_bd u hu v hv
      _ = (2 * π) * ((ε / 2) * fejerK n u + 2 * B * tail * fejerK n u + 2 * B * tail) := by
          have hrew : (fun v => (ε / 2) * fejerK n u * fejerK n v + 2 * B * tail * (fejerK n u + fejerK n v)) =
              fun v => ((ε / 2) * fejerK n u + 2 * B * tail) * fejerK n v + (2 * B * tail * fejerK n u) :=
            funext fun _ => by ring
          have hint1 : IntervalIntegrable (fun v => ((ε / 2) * fejerK n u + 2 * B * tail) * fejerK n v) volume (-π) π :=
            (continuous_const.mul (fejerK_contDiff n).continuous).intervalIntegrable _ _
          rw [hrew, intervalIntegral.integral_add hint1 intervalIntegrable_const,
            intervalIntegral.integral_const_mul, fejerK_integral n, intervalIntegral.integral_const,
            smul_eq_mul, show π - -π = 2 * π by ring]
          ring
  calc (2 * π)⁻¹ * (2 * π)⁻¹ * |∫ u in (-π)..π, ∫ v in (-π)..π,
        fejerK n u * fejerK n v * (g (q.1 - N * u, q.2 - M * v) - g q)|
      ≤ (2 * π)⁻¹ * (2 * π)⁻¹ * ∫ u in (-π)..π,
          |∫ v in (-π)..π, fejerK n u * fejerK n v * (g (q.1 - N * u, q.2 - M * v) - g q)| :=
        mul_le_mul_of_nonneg_left (intervalIntegral.abs_integral_le_integral_abs hpi) (by positivity)
    _ ≤ (2 * π)⁻¹ * (2 * π)⁻¹ * ∫ u in (-π)..π,
          (2 * π) * ((ε / 2) * fejerK n u + 2 * B * tail * fejerK n u + 2 * B * tail) := by
        refine mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on hpi ?_ ?_ hinner) (by positivity)
        · have hc : Continuous (fun u => ∫ v in (-π)..π, fejerK n u * fejerK n v * (g (q.1 - N * u, q.2 - M * v) - g q)) := by
            rw [show (fun u => ∫ v in (-π)..π, fejerK n u * fejerK n v * (g (q.1 - N * u, q.2 - M * v) - g q)) =
                fun u => ∫ v in Ioc (-π) π, fejerK n u * fejerK n v * (g (q.1 - N * u, q.2 - M * v) - g q) from
              funext fun _ => intervalIntegral.integral_of_le hpi]
            exact (continuous_parametric_integral_of_continuous
              (by have := (fejerK_contDiff n).continuous; fun_prop) isCompact_Icc).congr
              fun _ => MeasureTheory.setIntegral_congr_set Ioc_ae_eq_Icc.symm
          exact hc.abs.intervalIntegrable _ _
        · have := (fejerK_contDiff n).continuous; exact (by fun_prop : Continuous _).intervalIntegrable _ _
    _ = ε / 2 + 4 * B * tail := by
        have hrew : (fun u => (2 * π) * ((ε / 2) * fejerK n u + 2 * B * tail * fejerK n u + 2 * B * tail)) =
            fun u => ((2 * π) * (ε / 2 + 2 * B * tail)) * fejerK n u + (2 * π) * (2 * B * tail) :=
          funext fun _ => by ring
        have hint1 : IntervalIntegrable (fun u => ((2 * π) * (ε / 2 + 2 * B * tail)) * fejerK n u) volume (-π) π :=
          (continuous_const.mul (fejerK_contDiff n).continuous).intervalIntegrable _ _
        rw [hrew, intervalIntegral.integral_add hint1 intervalIntegrable_const,
          intervalIntegral.integral_const_mul, fejerK_integral n, intervalIntegral.integral_const,
          smul_eq_mul, show π - -π = 2 * π by ring]
        field_simp [Real.pi_ne_zero]; ring
    _ ≤ ε := by linarith

/-! ### 4. Main `CmLe * HmLe → HmLe` multiplication theorem & `ZeroExt` for `P.p * g` -/

/-- `H^0` bound for `(fejer2D n gp - gp) * f`: if `gp` is continuous, bounded by `B0`,
doubly periodic, and `|fejer2D n gp - gp| ≤ δ`, then `HmLe N P 0 ((fejer2D n gp - gp) * f) (δ * A)`. -/
private lemma fejer2D_mul_sub_hmLe0 {N M : ℝ} {P : Profile} (hP : P.IsStrip) (hN : 0 < N) (hM : 0 < M)
    {gp f : ℝ × ℝ → ℝ} {B0 A δ : ℝ} (hB0 : 0 ≤ B0) (hA : 0 ≤ A) (hδ : 0 ≤ δ) (n : ℕ)
    (hgp_cont : Continuous gp) (hgp_bd : ∀ q, |gp q| ≤ B0)
    (hgp_perX : ∀ q : ℝ × ℝ, gp (q.1 + 2 * π * N, q.2) = gp q)
    (hgp_perY : ∀ q : ℝ × ℝ, gp (q.1, q.2 + 2 * π * M) = gp q)
    (hf : HmLe N P 0 f A) (hδ_bd : ∀ q : ℝ × ℝ, |fejer2D N M n gp q - gp q| ≤ δ) :
    HmLe N P 0 (fun q => (fejer2D N M n gp q - gp q) * f q) (δ * A) := by
  have hlo : 0 < P.lo := hP.lo_pos
  have hunif := fejer2D_tendsto_unif hN hM hgp_cont hgp_perX hgp_perY
  have hmeas_eq : cylMeas N P.lo P.hi = volume.restrict (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE P.lo P.hi) := by
    rw [cylMeas, Measure.prod_restrict, Measure.volume_eq_prod]
  have hf_intOn : IntegrableOn f (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE P.lo P.hi) volume := by
    change Integrable f (volume.restrict (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE P.lo P.hi))
    rw [← hmeas_eq]; exact hf.1
  have hw0_raw : weakL2Raw N P.lo P.hi 0 0 f ≤ ENNReal.ofReal A :=
    weakL2Raw_le_of_HmLeJRaw hA hf le_rfl le_rfl
  obtain ⟨w0, hw0_norm, hw0_has⟩ := exists_hasWeakDxy_of_weakL2Raw hlo hA hf_intOn hw0_raw
  have hcp_n := fejer2D_contDiff_and_perX hN hM n hgp_cont hgp_perX hgp_perY
  have hint_d : Integrable (fun q => (fejer2D N M n gp q - gp q) * f q) (cylMeasure N P) :=
    hf.1.bdd_mul (hcp_n.1.continuous.sub hgp_cont).aestronglyMeasurable (Eventually.of_forall fun q => by
      rw [Real.norm_eq_abs]; exact hδ_bd q)
  refine ⟨hint_d, ?_⟩
  unfold hmSq
  simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, Nat.sub_zero, min_self]
  rw [ENNReal.ofReal_pow (mul_nonneg hδ hA)]
  refine pow_le_pow_left ?_ 2
  rw [weakL2_eq_raw]
  refine iSup_le fun ⟨ψ, hψ_test, hψ_L2⟩ => ENNReal.ofReal_le_ofReal ?_
  have hψ_lp := isCylTest_memLp hlo hψ_test
  have hlim_j : Tendsto (fun j => ∫ q, (fejer2D N M n gp q - fejer2D N M j gp q) * f q * dxyRaw 0 0 ψ q ∂cylMeas N P.lo P.hi)
      atTop (𝓝 (∫ q, (fejer2D N M n gp q - gp q) * f q * dxyRaw 0 0 ψ q ∂cylMeas N P.lo P.hi)) := by
    obtain ⟨Mψ, _, hMψ⟩ := Nonlinear.dxy_bdd_on_cyl 0 0 hψ_test
    refine tendsto_integral_of_dominated_convergence (fun q => (2 * B0 * Mψ) * |f q|) ?_ ?_ ?_ ?_
    · intro j
      have hc : Continuous (fun q => (fejer2D N M n gp q - fejer2D N M j gp q) * dxyRaw 0 0 ψ q) :=
        (hcp_n.1.continuous.sub
          (fejer2D_contDiff_and_perX hN hM j hgp_cont hgp_perX hgp_perY).1.continuous).mul
          (Nonlinear.continuous_dxy 0 0 hψ_test.1)
      have hrew : (fun q => (fejer2D N M n gp q - fejer2D N M j gp q) * f q * dxyRaw 0 0 ψ q) =
          fun q => f q * ((fejer2D N M n gp q - fejer2D N M j gp q) * dxyRaw 0 0 ψ q) := funext fun _ => by ring
      rw [hrew]; exact hf.1.aestronglyMeasurable.mul hc.aestronglyMeasurable
    · exact hf.1.norm.const_mul (2 * B0 * Mψ)
    · intro j
      filter_upwards [Nonlinear.ae_mem_cylMeasure N P] with q hq
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      have h1 : |fejer2D N M n gp q| ≤ B0 := abs_fejer2D_le n hB0 hgp_cont hgp_bd q
      have h2 : |fejer2D N M j gp q| ≤ B0 := abs_fejer2D_le j hB0 hgp_cont hgp_bd q
      have hdiff : |fejer2D N M n gp q - fejer2D N M j gp q| ≤ 2 * B0 := by
        calc |fejer2D N M n gp q - fejer2D N M j gp q|
            ≤ |fejer2D N M n gp q| + |fejer2D N M j gp q| := abs_sub _ _
          _ ≤ B0 + B0 := add_le_add h1 h2
          _ = 2 * B0 := by ring
      calc |fejer2D N M n gp q - fejer2D N M j gp q| * |f q| * |dxyRaw 0 0 ψ q|
          ≤ (2 * B0) * |f q| * Mψ :=
            mul_le_mul (mul_le_mul_of_nonneg_right hdiff (abs_nonneg _)) (hMψ q hq.1 hq.2) (abs_nonneg _) (by positivity)
        _ = 2 * B0 * Mψ * |f q| := by ring
    · filter_upwards with q
      have hlim_g : Tendsto (fun j => fejer2D N M j gp q) atTop (𝓝 (gp q)) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨n₀, hn₀⟩ := hunif (ε / 2) (by linarith)
        exact ⟨n₀, fun j hj => by rw [Real.dist_eq]; linarith [hn₀ j hj q]⟩
      exact ((tendsto_const_nhds.sub hlim_g).mul tendsto_const_nhds).mul tendsto_const_nhds
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨j₀, hj₀⟩ := hunif (ε / (A + 1)) (by positivity)
  have hev : ∀ᶠ j in atTop,
      |∫ q, (fejer2D N M n gp q - fejer2D N M j gp q) * f q * dxyRaw 0 0 ψ q ∂cylMeas N P.lo P.hi| ≤
        (δ + ε / (A + 1)) * A := by
    filter_upwards [eventually_ge_atTop j₀] with j hj
    have hcp2 := fejer2D_contDiff_and_perX hN hM j hgp_cont hgp_perX hgp_perY
    let hj_diff : ℝ × ℝ → ℝ := fun q => fejer2D N M n gp q - fejer2D N M j gp q
    have htest_j : IsCylTest N P.lo P.hi (fun q => hj_diff q * ψ q) :=
      isCylTest_mul_smooth (hcp_n.1.sub hcp2.1)
        (fun q => by dsimp only [hj_diff]; rw [hcp_n.2 q, hcp2.2 q]) hψ_test
    have hpair := hw0_has (fun q => hj_diff q * ψ q) htest_j
    simp only [add_zero, pow_zero, one_mul] at hpair
    have hrew : (∫ q, (fejer2D N M n gp q - fejer2D N M j gp q) * f q * dxyRaw 0 0 ψ q ∂cylMeas N P.lo P.hi) =
        ∫ q, (w0 : ℝ × ℝ → ℝ) q * (hj_diff q * ψ q) ∂cylMeas N P.lo P.hi := by
      rw [← hpair]
      refine integral_congr_ae (Eventually.of_forall fun q => ?_)
      simp only [dxyRaw_zero_zero, hj_diff]; ring
    rw [hrew]
    have hlp_j := isCylTest_memLp hlo htest_j
    have hinner : ∫ q, (w0 : ℝ × ℝ → ℝ) q * (hj_diff q * ψ q) ∂cylMeas N P.lo P.hi =
        ⟪w0, hlp_j.toLp (fun q => hj_diff q * ψ q)⟫ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hlp_j.coeFn_toLp] with q hq
      rw [hq, real_inner_eq_re_inner]; simp [mul_comm]
    rw [hinner]
    set B_j : ℝ := δ + ε / (A + 1)
    have hBj_nn : 0 ≤ B_j := by positivity
    have hnorm_j : ‖hlp_j.toLp (fun q => hj_diff q * ψ q)‖ ≤ B_j := by
      have hsq : ‖hlp_j.toLp (fun q => hj_diff q * ψ q)‖ ^ 2 ≤ B_j ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        have heq : (∫ q, ⟪(hlp_j.toLp (fun q => hj_diff q * ψ q) : ℝ × ℝ → ℝ) q,
            (hlp_j.toLp (fun q => hj_diff q * ψ q) : ℝ × ℝ → ℝ) q⟫ ∂cylMeas N P.lo P.hi) =
            ∫ q, (hj_diff q * ψ q) ^ 2 ∂cylMeas N P.lo P.hi := by
          refine integral_congr_ae ?_
          filter_upwards [hlp_j.coeFn_toLp] with q hq
          rw [hq, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
        rw [heq]
        have hint1 : Integrable (fun q => (hj_diff q * ψ q) ^ 2) (cylMeas N P.lo P.hi) :=
          (memLp_two_iff_integrable_sq hlp_j.aestronglyMeasurable).1 hlp_j
        have hint2 : Integrable (fun q => B_j ^ 2 * ψ q ^ 2) (cylMeas N P.lo P.hi) :=
          ((memLp_two_iff_integrable_sq hψ_lp.aestronglyMeasurable).1 hψ_lp).const_mul (B_j ^ 2)
        calc ∫ q, (hj_diff q * ψ q) ^ 2 ∂cylMeas N P.lo P.hi
            ≤ ∫ q, B_j ^ 2 * ψ q ^ 2 ∂cylMeas N P.lo P.hi := by
              refine integral_mono_ae hint1 hint2 (Eventually.of_forall fun q => ?_)
              dsimp only; rw [mul_pow]
              have hbdq : |hj_diff q| ≤ B_j := by
                have h1 := hδ_bd q
                have h2 := hj₀ j hj q
                have htri : |fejer2D N M n gp q - fejer2D N M j gp q| ≤
                    |fejer2D N M n gp q - gp q| + |gp q - fejer2D N M j gp q| := by
                  have : fejer2D N M n gp q - fejer2D N M j gp q =
                      (fejer2D N M n gp q - gp q) + (gp q - fejer2D N M j gp q) := by ring
                  rw [this]; exact abs_add_le _ _
                rw [abs_sub_comm (gp q) (fejer2D N M j gp q)] at htri
                dsimp only [hj_diff, B_j]; linarith
              have hsqd : hj_diff q ^ 2 ≤ B_j ^ 2 := by
                rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hbdq 2
              exact mul_le_mul_of_nonneg_right hsqd (sq_nonneg _)
          _ = B_j ^ 2 * ∫ q, ψ q ^ 2 ∂cylMeas N P.lo P.hi := integral_const_mul _ _
          _ ≤ B_j ^ 2 * 1 := mul_le_mul_of_nonneg_left hψ_L2 (sq_nonneg B_j)
          _ = B_j ^ 2 := mul_one _
      nlinarith [norm_nonneg (hlp_j.toLp (fun q => hj_diff q * ψ q))]
    calc |⟪w0, hlp_j.toLp (fun q => hj_diff q * ψ q)⟫|
        ≤ ‖w0‖ * ‖hlp_j.toLp (fun q => hj_diff q * ψ q)‖ := abs_real_inner_le_norm _ _
      _ ≤ A * B_j := mul_le_mul hw0_norm hnorm_j (norm_nonneg _) hA
      _ = B_j * A := mul_comm A B_j
  have hlim_le := le_of_tendsto (continuous_abs.continuousAt.tendsto.comp hlim_j) hev
  have hε_le : ε / (A + 1) * A ≤ ε := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith : (0 : ℝ) < A + 1)]
    nlinarith
  linarith

/-- Vertical periodization of a `ContDiff ℝ m` function `ge` supported in `|y| ≤ R`,
to period `2 * π * M` with `π * M = R + 2`. -/
private lemma periodizeY_contDiff_and_bound {R B0 : ℝ} {m : ℕ} (hR : 0 < R) (hB0 : 0 ≤ B0)
    {ge : ℝ × ℝ → ℝ} (hge_cd : ContDiff ℝ m ge)
    (hge_bd : ∀ k ≤ m, ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ k ge q‖ ≤ B0)
    (hge_zero : ∀ q : ℝ × ℝ, R ≤ |q.2| → ge q = 0) :
    let M : ℝ := (R + 2) / π
    ∃ gp : ℝ × ℝ → ℝ,
      (∀ q : ℝ × ℝ, |q.2| < R + 2 → gp q = ge q) ∧
      (∀ (P : ℝ), (∀ q, ge (q.1 + P, q.2) = ge q) → ∀ q, gp (q.1 + P, q.2) = gp q) ∧
      (∀ q : ℝ × ℝ, gp (q.1, q.2 + 2 * π * M) = gp q) ∧
      ContDiff ℝ m gp ∧
      (∀ k ≤ m, ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ k gp q‖ ≤ B0) := by
  intro M
  have hM_pos : 0 < M := by dsimp only [M]; positivity
  have h2πM : 0 < 2 * π * M := by positivity
  have hπM : π * M = R + 2 := mul_div_cancel₀ (R + 2) Real.pi_ne_zero
  let gp : ℝ × ℝ → ℝ := fun q => ge (q.1, toIocMod h2πM (-(π * M)) q.2)
  have hgp_perY : ∀ q : ℝ × ℝ, gp (q.1, q.2 + 2 * π * M) = gp q := fun q => by
    dsimp only [gp]; rw [toIocMod_add_right]
  have hgp_eq_local : ∀ q : ℝ × ℝ, |q.2| < π * M → gp =ᶠ[𝓝 q] ge := fun q hq => by
    have hopen : IsOpen {p : ℝ × ℝ | -(π * M) < p.2 ∧ p.2 < π * M} :=
      (isOpen_lt continuous_const continuous_snd).inter (isOpen_lt continuous_snd continuous_const)
    filter_upwards [hopen.mem_nhds (abs_lt.1 hq)] with p hp
    dsimp only [gp]
    have hp_ioc : p.2 ∈ Ioc (-(π * M)) (-(π * M) + 2 * π * M) := ⟨hp.1, by linarith [hp.2]⟩
    rw [(toIocMod_eq_self h2πM).2 hp_ioc]
  have hgp_eq_zero_near : ∀ q : ℝ × ℝ, R + 1 / 2 < |q.2| → |q.2| < R + 7 / 2 →
      gp =ᶠ[𝓝 q] fun _ => (0 : ℝ) := fun q hq1 hq2 => by
    have hopen : IsOpen {p : ℝ × ℝ | R + 1 / 2 < |p.2| ∧ |p.2| < R + 7 / 2} :=
      (isOpen_lt continuous_const (continuous_abs.comp continuous_snd)).inter
        (isOpen_lt (continuous_abs.comp continuous_snd) continuous_const)
    filter_upwards [hopen.mem_nhds ⟨hq1, hq2⟩] with p hp
    dsimp only [gp]
    set y' := toIocMod h2πM (-(π * M)) p.2
    have hge_R : R ≤ |y'| := by
      have hy'_mem := toIocMod_mem_Ioc h2πM (-(π * M)) p.2
      let k : ℤ := -toIocDiv h2πM (-(π * M)) p.2
      have hk : y' - p.2 = (k : ℝ) * (2 * π * M) := by
        simp [k, y', zsmul_eq_mul]
      have h2 : 2 * π * M = 2 * R + 4 := by linarith
      have hk_eq : y' = p.2 + (k : ℝ) * (2 * R + 4) := by rw [h2] at hk; linarith
      rcases lt_trichotomy k 0 with hkneg | hkzero | hkpos
      · have hkle : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
        have : p.2 ≤ R + 7 / 2 := (abs_lt.1 hp.2).2.le
        have : -(R + 2) ≤ y' := by linarith [hy'_mem.1]
        have : y' ≤ -(R + 1 / 2) := by nlinarith
        rw [abs_of_nonpos (by linarith)]; linarith
      · simp [hkzero] at hk_eq; rw [hk_eq]; linarith [hp.1]
      · have hkge : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show (1 : ℤ) ≤ k by omega)
        have : -(R + 7 / 2) ≤ p.2 := (abs_lt.1 hp.2).1.le
        have : R + 1 / 2 ≤ y' := by nlinarith
        rw [abs_of_nonneg (by linarith)]; linarith
    exact hge_zero _ hge_R
  have hloc : ∀ q : ℝ × ℝ, ContDiffAt ℝ m gp q ∧ ∀ r ≤ m, ‖iteratedFDeriv ℝ r gp q‖ ≤ B0 := by
    intro q
    set y₀ := toIocMod h2πM (-(π * M)) q.2
    let k : ℤ := -toIocDiv h2πM (-(π * M)) q.2
    have hk : y₀ - q.2 = (k : ℝ) * (2 * π * M) := by
      simp [k, y₀, zsmul_eq_mul]
    have hq_shift : ∀ p : ℝ × ℝ, gp (p + (0, (k : ℝ) * (2 * π * M))) = gp p := fun p => by
      have hy_per : Function.Periodic (fun y => gp (p.1, y)) (2 * π * M) := fun y => hgp_perY (p.1, y)
      change gp (p.1 + 0, p.2 + (k : ℝ) * (2 * π * M)) = gp p
      rw [add_zero]; exact hy_per.int_mul k p.2
    have hq_eq : (q.1, y₀) = q + (0, (k : ℝ) * (2 * π * M)) := by
      ext
      · simp
      · simp; linarith
    have hgp_at : ContDiffAt ℝ m gp (q.1, y₀) ∧ ∀ r ≤ m, ‖iteratedFDeriv ℝ r gp (q.1, y₀)‖ ≤ B0 := by
      have hy₀_mem := toIocMod_mem_Ioc h2πM (-(π * M)) q.2
      by_cases hy_small : |y₀| < π * M
      · have hfeq := hgp_eq_local (q.1, y₀) hy_small
        refine ⟨(hge_cd.contDiffAt).congr_of_eventuallyEq hfeq, fun r hr => ?_⟩
        rw [(hfeq.iteratedFDeriv ℝ r).eq_of_nhds]
        exact hge_bd r hr (q.1, y₀)
      · have hy_eq : |y₀| = R + 2 := by
          have hle : |y₀| ≤ R + 2 := abs_le.2 ⟨by linarith [hy₀_mem.1], by linarith [hy₀_mem.2]⟩
          linarith [not_lt.1 hy_small]
        have hfeq := hgp_eq_zero_near (q.1, y₀) (by linarith) (by linarith)
        refine ⟨contDiffAt_const.congr_of_eventuallyEq hfeq, fun r _ => ?_⟩
        rw [(hfeq.iteratedFDeriv ℝ r).eq_of_nhds]
        cases r with
        | zero => simp [hB0]
        | succ r => simp [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero r), hB0]
    have htrans : ContDiff ℝ m (fun p : ℝ × ℝ => p + (0, (k : ℝ) * (2 * π * M))) :=
      contDiff_id.add contDiff_const
    have hcomp_eq : gp = fun p : ℝ × ℝ => gp (p + (0, (k : ℝ) * (2 * π * M))) :=
      funext fun p => (hq_shift p).symm
    refine ⟨?_, fun r hr => ?_⟩
    · have hgp_shift : ContDiffAt ℝ m gp (q + (0, (k : ℝ) * (2 * π * M))) := by
        rw [← hq_eq]; exact hgp_at.1
      have hcomp := hgp_shift.comp q (htrans.contDiffAt (x := q))
      exact hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun p => (hq_shift p).symm)
    · have hit := iteratedFDeriv_comp_add_right (𝕜 := ℝ) (n := r) (f := gp)
        ((0 : ℝ), (k : ℝ) * (2 * π * M)) q
      rw [← hcomp_eq, ← hq_eq] at hit
      rw [hit]; exact hgp_at.2 r hr
  refine ⟨gp, fun q hq => (hgp_eq_local q (by linarith)).self_of_nhds,
    fun P hP q => hP (q.1, toIocMod h2πM (-(π * M)) q.2), hgp_perY,
    contDiff_iff_contDiffAt.2 fun q => (hloc q).1, fun k hk q => (hloc q).2 k hk⟩

/-- **Period-uniform `CmLe * HmLe → HmLe` multiplication on the cylinder:**
for any strip profile `P` and order `m`, there exists `C > 0` (independent of `N ≥ 1`)
such that `PerX N g`, `CmLe P m g B`, `HmLe N P m f A` (`0 ≤ B, 0 ≤ A`) imply
`HmLe N P m (fun q => g q * f q) (C * B * A)`. -/
theorem cmLe_mul_hmLe {P : Profile} (hP : P.IsStrip) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℝ) (g f : ℝ × ℝ → ℝ) (B A : ℝ),
      0 < N → 0 ≤ B → 0 ≤ A → PerX N g → CmLe P m g B → HmLe N P m f A →
      HmLe N P m (fun q => g q * f q) (C * B * A) := by
  have hlo : 0 < P.lo := hP.lo_pos
  have hlt : P.lo < P.hi := hP.lo_lt_hi
  obtain ⟨C_ext, hC_ext_pos, hExt⟩ := StripExt.stripExtOp_contDiff_and_bound hlo hlt m
  refine ⟨((m + 1 : ℝ) * (2 : ℝ) ^ m * C_ext), by positivity, fun N g f B A hN hB hA hg_per hg hf => ?_⟩
  let ge : ℝ × ℝ → ℝ := StripExt.stripExtOp P.lo P.hi hlo hlt m g
  have hge_eq : ∀ q : ℝ × ℝ, q.2 ∈ P.E → ge q = g q := fun q hq =>
    StripExt.stripExtOp_eq_of_mem hlo hlt m g (by rwa [← profile_E_eq_union hP])
  have hge_perX : ∀ q : ℝ × ℝ, ge (q.1 + 2 * π * N, q.2) = ge q :=
    StripExt.stripExtOp_perX hlo hlt m (2 * π * N) hg_per
  have hge_cd_bd := hExt g B hB (by rw [← profile_E_eq_union hP]; exact hg.1)
    (by intro i hi q hq; rw [← profile_E_eq_union hP] at hq ⊢; exact hg.2 i hi q hq)
  set R : ℝ := P.hi + min (P.lo / 2) ((P.hi - P.lo) / 4)
  have hR_gt : P.hi < R := by
    have : 0 < min (P.lo / 2) ((P.hi - P.lo) / 4) := lt_min (by linarith) (by linarith)
    linarith
  have hR_pos : 0 < R := by linarith
  have hge_zero : ∀ q : ℝ × ℝ, R ≤ |q.2| → ge q = 0 := fun q hq =>
    StripExt.stripExtOp_zero_of_abs hlo hlt m g hq
  set M : ℝ := (R + 2) / π
  have hM_pos : 0 < M := by positivity
  obtain ⟨gp, hgp_eq, hgp_perX_fn, hgp_perY, hgp_cd, hgp_bd⟩ :=
    periodizeY_contDiff_and_bound hR_pos (mul_nonneg hC_ext_pos.le hB) hge_cd_bd.1 hge_cd_bd.2 hge_zero
  have hgp_perX : ∀ q : ℝ × ℝ, gp (q.1 + 2 * π * N, q.2) = gp q := hgp_perX_fn (2 * π * N) hge_perX
  let gn : ℕ → ℝ × ℝ → ℝ := fun n => fejer2D N M n gp
  have hgn_hm : ∀ n : ℕ, HmLe N P m (fun q => gn n q * f q)
      (((m + 1 : ℝ) * (2 : ℝ) ^ m * C_ext) * B * A) := fun n => by
    have hcp := fejer2D_contDiff_and_perX hN hM_pos n hgp_cd.continuous hgp_perX hgp_perY
    have hbd := abs_dxy_fejer2D_le hN hM_pos n m (mul_nonneg hC_ext_pos.le hB)
      hgp_cd hgp_bd hgp_perX hgp_perY
    have hsm := smooth_mul_hmLe hP (mul_nonneg hC_ext_pos.le hB) hA hcp.1 hcp.2
      (fun a b hab q _ => hbd a b hab q) hf
    simpa [mul_assoc] using hsm
  have hgp_on_E : ∀ q : ℝ × ℝ, q.2 ∈ P.E → gp q = g q := fun q hq =>
    (hgp_eq q (by linarith [hq.2])).trans (hge_eq q hq)
  have hgp_abs : ∀ q : ℝ × ℝ, |gp q| ≤ C_ext * B := fun q => by
    have := hgp_bd 0 (Nat.zero_le m) q
    rwa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at this
  have hgf_int : Integrable (fun q => g q * f q) (cylMeasure N P) := by
    have hint_gp : Integrable (fun q => gp q * f q) (cylMeasure N P) :=
      hf.1.bdd_mul hgp_cd.continuous.aestronglyMeasurable (Eventually.of_forall fun q => by
        rw [Real.norm_eq_abs]; exact hgp_abs q)
    refine hint_gp.congr ?_
    filter_upwards [Nonlinear.ae_mem_cylMeasure N P] with q hq
    rw [hgp_on_E q hq.2]
  have hunif := fejer2D_tendsto_unif hN hM_pos hgp_cd.continuous hgp_perX hgp_perY
  have hex_nk : ∀ k : ℕ, ∃ n : ℕ, ∀ q : ℝ × ℝ, |gn n q - gp q| ≤ (k + 1 : ℝ)⁻¹ := fun k => by
    obtain ⟨n₀, hn₀⟩ := hunif (k + 1 : ℝ)⁻¹ (by positivity)
    exact ⟨n₀, hn₀ n₀ le_rfl⟩
  choose nk hnk using hex_nk
  have hdiff0 : ∀ k : ℕ, HmLe N P 0 (fun q => gn (nk k) q * f q - g q * f q) ((k + 1 : ℝ)⁻¹ * A) := by
    intro k
    have hmul0 := fejer2D_mul_sub_hmLe0 hP hN hM_pos (mul_nonneg hC_ext_pos.le hB) hA
      (by positivity : (0 : ℝ) ≤ (k + 1 : ℝ)⁻¹) (nk k)
      hgp_cd.continuous hgp_abs hgp_perX hgp_perY
      (Nonlinear.HmLe_mono_m (Nat.zero_le m) hf) (hnk k)
    refine Nonlinear.HmLe_congr_E (fun q hq => ?_) hmul0
    rw [hgp_on_E q hq]; ring
  have hε_lim : Tendsto (fun k : ℕ => (k + 1 : ℝ)⁻¹ * A) atTop (𝓝 0) := by
    have h1 := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    simpa [one_div] using h1.mul_const A
  exact Nonlinear.HmLe_of_HmLe0_tendsto hgf_int (fun k => hgn_hm (nk k))
    (fun k => by positivity) hε_lim hdiff0

/-! ### 5. `ZeroExt` and `HmLe` for multiplication by `P.p` -/

/-- `P.p` is globally `ContDiff ℝ ∞` and vanishes outside `Ioo P.lo P.hi` (in `|y|`),
hence every `iteratedFDerivWithin` of `P.p y * g (x, y)` of order `< m` vanishes on `∂E`
whenever `g` is `ContDiffOn ℝ (m - 1)` on `univ ×ˢ P.E`. -/
theorem zeroExt_p_mul {P : Profile} (hP : P.IsStrip) (m : ℕ) {g : ℝ × ℝ → ℝ}
    (hg : ContDiffOn ℝ (m - 1 : ℕ) g (univ ×ˢ P.E)) :
    ZeroExt P m (fun a => P.p a.2 * g a) := by
  have hp_cd : ContDiff ℝ ∞ P.p := by
    have heq : P.p = fun y => -(fderiv ℝ P.b y 1) := funext fun y => by
      have hd : deriv P.b y = fderiv ℝ P.b y 1 :=
        ((hP.b_smooth.differentiable (by simp) y).hasFDerivAt.hasDerivAt).deriv
      rw [← hd, hP.b_deriv]; ring
    rw [heq]
    exact ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.comp (hP.b_smooth.fderiv_right (by simp))).neg
  have hp_zero : ∀ y : ℝ, |y| ∉ Ioo P.lo P.hi → P.p y = 0 := fun y hy => by
    unfold Profile.p
    have hφ : P.φ |y| = 0 := hP.φ_zero |y| (abs_nonneg y) hy
    have hφy : P.φ y = 0 := by
      rcases le_total 0 y with h | h
      · rwa [abs_of_nonneg h] at hφ
      · rw [abs_of_nonpos h, hP.φ_even] at hφ; exact hφ
    rw [hφy]; simp
  have hp_iter_zero : ∀ k : ℕ, ∀ y : ℝ, (|y| = P.lo ∨ |y| = P.hi) →
      iteratedDeriv k P.p y = 0 := by
    intro k y hy
    -- On one side of `y`, `P.p` vanishes identically; by continuity of `iteratedDeriv k P.p`, it vanishes at `y`!
    have hside : ∃ s : ℕ → ℝ, Tendsto s atTop (𝓝 y) ∧ ∀ n, iteratedDeriv k P.p (s n) = 0 := by
      rcases hy with hlo | hhi
      · rcases le_or_gt 0 y with h0 | h0
        · rw [abs_of_nonneg h0] at hlo
          refine ⟨fun n => P.lo - (n + 1 : ℝ)⁻¹ * (P.lo / 2), ?_, fun n => ?_⟩
          · rw [hlo]
            have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const (P.lo / 2)
            simpa [one_div] using tendsto_const_nhds.sub h1
          · have hopen : IsOpen (Ioo (-P.lo) P.lo) := isOpen_Ioo
            have hmem : P.lo - (n + 1 : ℝ)⁻¹ * (P.lo / 2) ∈ Ioo (-P.lo) P.lo := by
              have hinv_pos : 0 < (n + 1 : ℝ)⁻¹ := by positivity
              have hinv_le : (n + 1 : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
              constructor <;> nlinarith [hP.lo_pos]
            have hloc : P.p =ᶠ[𝓝 (P.lo - (n + 1 : ℝ)⁻¹ * (P.lo / 2))] fun _ => 0 := by
              filter_upwards [hopen.mem_nhds hmem] with t ht
              exact hp_zero t (fun h => not_lt.2 (abs_lt.2 ht).le h.1)
            rw [hloc.iteratedDeriv_eq]; simp
        · rw [abs_of_neg h0] at hlo
          refine ⟨fun n => -P.lo + (n + 1 : ℝ)⁻¹ * (P.lo / 2), ?_, fun n => ?_⟩
          · rw [show y = -P.lo by linarith]
            have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const (P.lo / 2)
            simpa [one_div] using tendsto_const_nhds.add h1
          · have hopen : IsOpen (Ioo (-P.lo) P.lo) := isOpen_Ioo
            have hmem : -P.lo + (n + 1 : ℝ)⁻¹ * (P.lo / 2) ∈ Ioo (-P.lo) P.lo := by
              have hinv_pos : 0 < (n + 1 : ℝ)⁻¹ := by positivity
              have hinv_le : (n + 1 : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
              constructor <;> nlinarith [hP.lo_pos]
            have hloc : P.p =ᶠ[𝓝 (-P.lo + (n + 1 : ℝ)⁻¹ * (P.lo / 2))] fun _ => 0 := by
              filter_upwards [hopen.mem_nhds hmem] with t ht
              exact hp_zero t (fun h => not_lt.2 (abs_lt.2 ht).le h.1)
            rw [hloc.iteratedDeriv_eq]; simp
      · rcases le_or_gt 0 y with h0 | h0
        · rw [abs_of_nonneg h0] at hhi
          refine ⟨fun n => P.hi + (n + 1 : ℝ)⁻¹, ?_, fun n => ?_⟩
          · rw [hhi]
            simpa [one_div] using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
          · have hopen : IsOpen (Ioi P.hi) := isOpen_Ioi
            have hmem : P.hi + (n + 1 : ℝ)⁻¹ ∈ Ioi P.hi := by
              show P.hi < P.hi + (n + 1 : ℝ)⁻¹; linarith [show (0 : ℝ) < (n + 1 : ℝ)⁻¹ by positivity]
            have hloc : P.p =ᶠ[𝓝 (P.hi + (n + 1 : ℝ)⁻¹)] fun _ => 0 := by
              filter_upwards [hopen.mem_nhds hmem] with t ht
              have : P.hi < |t| := by
                rw [abs_of_pos (by linarith [hP.lo_pos, hP.lo_lt_hi, Set.mem_Ioi.1 ht])]; exact ht
              exact hp_zero t (fun h => not_lt.2 this.le h.2)
            rw [hloc.iteratedDeriv_eq]; simp
        · rw [abs_of_neg h0] at hhi
          refine ⟨fun n => -P.hi - (n + 1 : ℝ)⁻¹, ?_, fun n => ?_⟩
          · rw [show y = -P.hi by linarith]
            simpa [one_div] using tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
          · have hopen : IsOpen (Iio (-P.hi)) := isOpen_Iio
            have hmem : -P.hi - (n + 1 : ℝ)⁻¹ ∈ Iio (-P.hi) := by
              show -P.hi - (n + 1 : ℝ)⁻¹ < -P.hi; linarith [show (0 : ℝ) < (n + 1 : ℝ)⁻¹ by positivity]
            have hloc : P.p =ᶠ[𝓝 (-P.hi - (n + 1 : ℝ)⁻¹)] fun _ => 0 := by
              filter_upwards [hopen.mem_nhds hmem] with t ht
              have : P.hi < |t| := by
                rw [abs_of_neg (by linarith [hP.lo_pos, hP.lo_lt_hi, Set.mem_Iio.1 ht])]; linarith [Set.mem_Iio.1 ht]
              exact hp_zero t (fun h => not_lt.2 this.le h.2)
            rw [hloc.iteratedDeriv_eq]; simp
    obtain ⟨s, hs_lim, hs_zero⟩ := hside
    have hcont : Continuous (iteratedDeriv k P.p) := hp_cd.continuous_iteratedDeriv k (by simp)
    have hlim1 : Tendsto (fun n => iteratedDeriv k P.p (s n)) atTop (𝓝 (iteratedDeriv k P.p y)) :=
      hcont.continuousAt.tendsto.comp hs_lim
    have hlim0 : Tendsto (fun n => iteratedDeriv k P.p (s n)) atTop (𝓝 0) :=
      tendsto_const_nhds.congr fun n => (hs_zero n).symm
    exact tendsto_nhds_unique hlim1 hlim0
  have hp2_iter_zero : ∀ k : ℕ, ∀ a : ℝ × ℝ, (|a.2| = P.lo ∨ |a.2| = P.hi) →
      iteratedFDeriv ℝ k (fun q : ℝ × ℝ => P.p q.2) a = 0 := by
    intro k a ha
    have hcomp := (ContinuousLinearMap.snd ℝ ℝ ℝ).iteratedFDeriv_comp_right hp_cd a (i := k) (by simp)
    have hpeq : (fun q : ℝ × ℝ => P.p q.2) = P.p ∘ (ContinuousLinearMap.snd ℝ ℝ ℝ) := rfl
    rw [hpeq, hcomp]
    have h0 : iteratedFDeriv ℝ k P.p a.2 = 0 := by
      have h1 := norm_iteratedFDeriv_eq_norm_iteratedDeriv (𝕜 := ℝ) (f := P.p) (n := k) (x := a.2)
      rw [hp_iter_zero k a.2 ha, norm_zero] at h1
      exact norm_eq_zero.1 h1
    change (iteratedFDeriv ℝ k P.p a.2).compContinuousLinearMap _ = 0
    rw [h0]; ext v; simp
  have hp_cd_on : ContDiffOn ℝ (m - 1 : ℕ) (fun q : ℝ × ℝ => P.p q.2) (univ ×ˢ P.E) :=
    (hp_cd.comp contDiff_snd).of_le (by simp) |>.contDiffOn
  refine ⟨hp_cd_on.mul hg, fun i hi a ha => ?_⟩
  have ha_mem : a ∈ (univ : Set ℝ) ×ˢ P.E := ⟨trivial, by
    rcases ha with h1 | h2
    · exact ⟨h1.ge, h1.le.trans hP.lo_lt_hi.le⟩
    · exact ⟨hP.lo_lt_hi.le.trans h2.ge, h2.le⟩⟩
  have huE := uniqueDiffOn_univ_prod_E hP
  have hle : (i : WithTop ℕ∞) ≤ ((m - 1 : ℕ) : WithTop ℕ∞) := by exact_mod_cast (show i ≤ m - 1 by omega)
  have hnorm_le := norm_iteratedFDerivWithin_mul_le (n := i) (hp_cd_on.of_le hle) (hg.of_le hle) huE ha_mem
  have hzero_sum : (∑ k ∈ Finset.range (i + 1), (i.choose k : ℝ) *
      ‖iteratedFDerivWithin ℝ k (fun q : ℝ × ℝ => P.p q.2) (univ ×ˢ P.E) a‖ *
      ‖iteratedFDerivWithin ℝ (i - k) g (univ ×ˢ P.E) a‖) = 0 := by
    refine Finset.sum_eq_zero fun k _ => ?_
    have heq : iteratedFDerivWithin ℝ k (fun q : ℝ × ℝ => P.p q.2) (univ ×ˢ P.E) a =
        iteratedFDeriv ℝ k (fun q : ℝ × ℝ => P.p q.2) a :=
      iteratedFDerivWithin_eq_iteratedFDeriv huE (((hp_cd.comp contDiff_snd).of_le (by simp)).contDiffAt) ha_mem
    rw [heq, hp2_iter_zero k a ha, norm_zero, mul_zero, zero_mul]
  have hnorm_le' := hnorm_le le_rfl
  rw [hzero_sum] at hnorm_le'
  exact norm_eq_zero.1 (le_antisymm hnorm_le' (norm_nonneg _))

/-- Boundedness of multiplication by `P.p` on `H^m`: `HmLe N P m (p * f) (C_p * A)`. -/
theorem hmLe_p_mul {P : Profile} (hP : P.IsStrip) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℝ) (f : ℝ × ℝ → ℝ) (A : ℝ),
      0 < N → 0 ≤ A → HmLe N P m f A →
      HmLe N P m (fun a => P.p a.2 * f a) (C * A) := by
  have hp_cd : ContDiff ℝ ∞ P.p := by
    have heq : P.p = fun y => -(fderiv ℝ P.b y 1) := funext fun y => by
      have hd : deriv P.b y = fderiv ℝ P.b y 1 :=
        ((hP.b_smooth.differentiable (by simp) y).hasFDerivAt.hasDerivAt).deriv
      rw [← hd, hP.b_deriv]; ring
    rw [heq]
    exact ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.comp (hP.b_smooth.fderiv_right (by simp))).neg
  have hp2_cd : ContDiff ℝ ∞ (fun q : ℝ × ℝ => P.p q.2) := hp_cd.comp contDiff_snd
  have hex_M : ∃ M : ℝ, 0 < M ∧ ∀ a b : ℕ, a + b ≤ m → ∀ q : ℝ × ℝ, q.2 ∈ P.E →
      |dxy a b (fun w => P.p w.2) q| ≤ M := by
    have hK : IsCompact (P.E) := Nonlinear.isCompact_E P
    have hbd_k : ∀ k : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ y ∈ P.E, ‖iteratedFDeriv ℝ k (fun w : ℝ × ℝ => P.p w.2) (0, y)‖ ≤ M := by
      intro k
      obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn
        (((hp2_cd.continuous_iteratedFDeriv (by simp)).comp (continuous_const.prodMk continuous_id)).norm.continuousOn)
      exact ⟨max M 0, le_max_right _ _, fun y hy => by
        have := (hM y hy).trans (le_max_left M 0)
        rwa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at this⟩
    choose Mk hMk0 hMk using hbd_k
    refine ⟨1 + ∑ k ∈ Finset.range (m + 1), Mk k, by
      have : 0 ≤ ∑ k ∈ Finset.range (m + 1), Mk k := Finset.sum_nonneg fun k _ => hMk0 k
      linarith, fun a b hab q hq => ?_⟩
    have hshift : iteratedFDeriv ℝ (a + b) (fun w : ℝ × ℝ => P.p w.2) q =
        iteratedFDeriv ℝ (a + b) (fun w : ℝ × ℝ => P.p w.2) (0, q.2) := by
      have h1 := iteratedFDeriv_comp_add_right (𝕜 := ℝ) (n := a + b)
        (f := fun w : ℝ × ℝ => P.p w.2) (q.1, (0 : ℝ)) (0, q.2)
      have hfn : (fun w : ℝ × ℝ => P.p (w + (q.1, (0 : ℝ))).2) = fun w => P.p w.2 := by ext w; simp
      have hpt : ((0 : ℝ), q.2) + (q.1, (0 : ℝ)) = q := by ext <;> simp
      rw [hfn, hpt] at h1; exact h1.symm
    rw [dxy, hshift, ← Real.norm_eq_abs]
    calc ‖iteratedFDeriv ℝ (a + b) (fun w : ℝ × ℝ => P.p w.2) (0, q.2)
            (fun l => if l.1 < a then ((1 : ℝ), (0 : ℝ)) else (0, 1))‖
        ≤ ‖iteratedFDeriv ℝ (a + b) (fun w : ℝ × ℝ => P.p w.2) (0, q.2)‖ *
            ∏ l : Fin (a + b), ‖if l.1 < a then ((1 : ℝ), (0 : ℝ)) else (0, 1)‖ :=
          ContinuousMultilinearMap.le_opNorm _ _
      _ = ‖iteratedFDeriv ℝ (a + b) (fun w : ℝ × ℝ => P.p w.2) (0, q.2)‖ := by
          have h1 : ∀ l : Fin (a + b), ‖if l.1 < a then ((1 : ℝ), (0 : ℝ)) else (0, 1)‖ = 1 := fun l => by
            split_ifs <;> simp [Prod.norm_def]
          simp [h1]
      _ ≤ Mk (a + b) := hMk (a + b) q.2 hq
      _ ≤ ∑ k ∈ Finset.range (m + 1), Mk k :=
          Finset.single_le_sum (fun k _ => hMk0 k) (Finset.mem_range.2 (by omega))
      _ ≤ 1 + ∑ k ∈ Finset.range (m + 1), Mk k := by linarith
  obtain ⟨M, hM, hMbd⟩ := hex_M
  refine ⟨(m + 1 : ℝ) * (2 : ℝ) ^ m * M, by positivity, fun N f A _ hA hf => ?_⟩
  exact smooth_mul_hmLe hP hM.le hA hp2_cd (fun _ => rfl) hMbd hf

end SQG.NonlinClose
