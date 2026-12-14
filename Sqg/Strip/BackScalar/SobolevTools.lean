/-
2D Sobolev, Calderón–Zygmund (`Kd`), mollifier (`mollifyAux`), coordinate partial derivative
(`Dxy`), integration by parts, and `L²` interpolation tools for **Lemma 13.1 (`SQG.backscalar`)**.

Imports ONLY `AffineFlow`, `Interpolation`, `KdL2` (NO `Slow`, NO `GraphCm` — fast builds!).
Zero `sorry`, strictly standard Lean axioms.
-/
import Sqg.Strip.BackScalar.AffineFlow
import Sqg.Strip.BackScalar.Interpolation
import Sqg.CZ.KdL2

open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal

noncomputable section

namespace SQG.BackScalar

/-! ### Part 1: Coordinate partial derivatives `Dxy a b f` (`∂_X^a ∂_Y^b f`) -/

/-- Iterated coordinate partial derivative `∂_X^a ∂_Y^b f` on `ℝ²`. -/
def Dxy (a b : ℕ) (f : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ :=
  partialY^[b] (partialX^[a] f)

@[simp] lemma Dxy_zero_zero (f : ℝ × ℝ → ℝ) : Dxy 0 0 f = f := rfl
@[simp] lemma Dxy_succ_zero (a : ℕ) (f : ℝ × ℝ → ℝ) : Dxy (a + 1) 0 f = partialX (Dxy a 0 f) := by
  simp [Dxy, Function.iterate_succ_apply']
@[simp] lemma Dxy_succ_right (a b : ℕ) (f : ℝ × ℝ → ℝ) : Dxy a (b + 1) f = partialY (Dxy a b f) := by
  simp [Dxy, Function.iterate_succ_apply']

lemma contDiff_Dxy : ∀ (a b n : ℕ) {f : ℝ × ℝ → ℝ},
    ContDiff ℝ (n + a + b : ℕ) f → ContDiff ℝ n (Dxy a b f) := by
  intro a b
  induction b with
  | zero =>
    induction a with
    | zero => intro n f hf; simpa using hf
    | succ a iha =>
      intro n f hf
      rw [Dxy_succ_zero]
      exact contDiff_partialX (iha (n + 1) (hf.of_le (by exact_mod_cast (show (n + 1) + a + 0 ≤ n + (a + 1) + 0 by omega))))
  | succ b ihb =>
    intro n f hf
    rw [Dxy_succ_right]
    exact contDiff_partialY (ihb (n + 1) (hf.of_le (by exact_mod_cast (show (n + 1) + a + b ≤ n + a + (b + 1) by omega))))

/-- Schwarz commutation: `partialX (partialY f) = partialY (partialX f)` for `C²` functions. -/
lemma partialX_partialY_comm {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    partialX (partialY f) = partialY (partialX f) := by
  funext p
  have hsym := (hf.contDiffAt (x := p)).isSymmSndFDerivAt (by simp : minSmoothness ℝ 2 ≤ 2)
  have h1 : partialX (partialY f) p = fderiv ℝ (fderiv ℝ f) p (1, 0) (0, 1) := by
    let LY : ((ℝ × ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))
    have hfd : DifferentiableAt ℝ (fderiv ℝ f) p :=
      (hf.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ (2 : ℕ))).differentiable (by simp) p
    have hcomp := LY.hasFDerivAt.comp p hfd.hasFDerivAt
    change fderiv ℝ (LY ∘ fderiv ℝ f) p (1, 0) = _
    rw [hcomp.fderiv]; rfl
  have h2 : partialY (partialX f) p = fderiv ℝ (fderiv ℝ f) p (0, 1) (1, 0) := by
    let LX : ((ℝ × ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))
    have hfd : DifferentiableAt ℝ (fderiv ℝ f) p :=
      (hf.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ (2 : ℕ))).differentiable (by simp) p
    have hcomp := LX.hasFDerivAt.comp p hfd.hasFDerivAt
    change fderiv ℝ (LX ∘ fderiv ℝ f) p (0, 1) = _
    rw [hcomp.fderiv]; rfl
  rw [h1, h2]
  exact hsym.eq (1, 0) (0, 1)

/-- `partialX (Dxy a b f) = Dxy (a + 1) b f` whenever `f` is `C^{a + b + 1}`. -/
lemma partialX_Dxy : ∀ (a b : ℕ) {f : ℝ × ℝ → ℝ},
    ContDiff ℝ (a + b + 1 : ℕ) f → partialX (Dxy a b f) = Dxy (a + 1) b f := by
  intro a b
  induction b with
  | zero => intro f _; exact (Dxy_succ_zero a f).symm
  | succ b ihb =>
    intro f hf
    rw [Dxy_succ_right, Dxy_succ_right]
    have hcd2 : ContDiff ℝ 2 (Dxy a b f) := contDiff_Dxy a b 2 (hf.of_le (by exact_mod_cast (show 2 + a + b ≤ a + (b + 1) + 1 by omega)))
    rw [partialX_partialY_comm hcd2]
    congr 1
    exact ihb (hf.of_le (by exact_mod_cast (show a + b + 1 ≤ a + (b + 1) + 1 by omega)))

/-- `Dxy` commutes with addition. -/
lemma Dxy_add : ∀ (a b : ℕ) {f g : ℝ × ℝ → ℝ},
    ContDiff ℝ (a + b : ℕ) f → ContDiff ℝ (a + b : ℕ) g →
    Dxy a b (fun z => f z + g z) = fun z => Dxy a b f z + Dxy a b g z := by
  intro a b
  induction b with
  | zero =>
    induction a with
    | zero => intro f g _ _; rfl
    | succ a iha =>
      intro f g hf hg
      rw [Dxy_succ_zero, Dxy_succ_zero, Dxy_succ_zero,
        iha (hf.of_le (by exact_mod_cast (show a + 0 ≤ a + 1 + 0 by omega)))
            (hg.of_le (by exact_mod_cast (show a + 0 ≤ a + 1 + 0 by omega)))]
      funext z
      have hdf : DifferentiableAt ℝ (Dxy a 0 f) z :=
        (contDiff_Dxy a 0 1 (hf.of_le (by exact_mod_cast (show 1 + a + 0 ≤ a + 1 + 0 by omega)))).differentiable (by simp) z
      have hdg : DifferentiableAt ℝ (Dxy a 0 g) z :=
        (contDiff_Dxy a 0 1 (hg.of_le (by exact_mod_cast (show 1 + a + 0 ≤ a + 1 + 0 by omega)))).differentiable (by simp) z
      unfold partialX
      rw [fderiv_fun_add hdf hdg]; rfl
  | succ b ihb =>
    intro f g hf hg
    rw [Dxy_succ_right, Dxy_succ_right, Dxy_succ_right,
      ihb (hf.of_le (by exact_mod_cast (show a + b ≤ a + (b + 1) by omega)))
          (hg.of_le (by exact_mod_cast (show a + b ≤ a + (b + 1) by omega)))]
    funext z
    have hdf : DifferentiableAt ℝ (Dxy a b f) z :=
      (contDiff_Dxy a b 1 (hf.of_le (by exact_mod_cast (show 1 + a + b ≤ a + (b + 1) by omega)))).differentiable (by simp) z
    have hdg : DifferentiableAt ℝ (Dxy a b g) z :=
      (contDiff_Dxy a b 1 (hg.of_le (by exact_mod_cast (show 1 + a + b ≤ a + (b + 1) by omega)))).differentiable (by simp) z
    unfold partialY
    rw [fderiv_fun_add hdf hdg]; rfl

/-- `Dxy` commutes with scalar multiplication. -/
lemma Dxy_const_mul : ∀ (a b : ℕ) (c : ℝ) {f : ℝ × ℝ → ℝ},
    ContDiff ℝ (a + b : ℕ) f →
    Dxy a b (fun z => c * f z) = fun z => c * Dxy a b f z := by
  intro a b c
  induction b with
  | zero =>
    induction a with
    | zero => intro f _; rfl
    | succ a iha =>
      intro f hf
      rw [Dxy_succ_zero, Dxy_succ_zero, iha (hf.of_le (by exact_mod_cast (show a + 0 ≤ a + 1 + 0 by omega)))]
      funext z
      have hdf : DifferentiableAt ℝ (Dxy a 0 f) z :=
        (contDiff_Dxy a 0 1 (hf.of_le (by exact_mod_cast (show 1 + a + 0 ≤ a + 1 + 0 by omega)))).differentiable (by simp) z
      unfold partialX
      rw [fderiv_const_mul hdf]; rfl
  | succ b ihb =>
    intro f hf
    rw [Dxy_succ_right, Dxy_succ_right, ihb (hf.of_le (by exact_mod_cast (show a + b ≤ a + (b + 1) by omega)))]
    funext z
    have hdf : DifferentiableAt ℝ (Dxy a b f) z :=
      (contDiff_Dxy a b 1 (hf.of_le (by exact_mod_cast (show 1 + a + b ≤ a + (b + 1) by omega)))).differentiable (by simp) z
    unfold partialY
    rw [fderiv_const_mul hdf]; rfl

/-- General pointwise bound `‖iteratedFDeriv ℝ k (Dxy a b f) z‖ ≤ ‖iteratedFDeriv ℝ (k + a + b) f z‖`. -/
lemma norm_iteratedFDeriv_Dxy_le : ∀ (a b k : ℕ) {f : ℝ × ℝ → ℝ},
    ContDiff ℝ (k + a + b : ℕ) f → ∀ z : ℝ × ℝ,
    ‖iteratedFDeriv ℝ k (Dxy a b f) z‖ ≤ ‖iteratedFDeriv ℝ (k + a + b) f z‖ := by
  intro a b
  induction b with
  | zero =>
    induction a with
    | zero => intro k f _ z; simp
    | succ a iha =>
      intro k f hf z
      rw [Dxy_succ_zero]
      have hcd := contDiff_Dxy a 0 (k + 1) (hf.of_le (by exact_mod_cast (show (k + 1) + a + 0 ≤ k + (a + 1) + 0 by omega)))
      have h1 := norm_iteratedFDeriv_partialX_le (n := k) (k := k) le_rfl hcd z
      have h2 := iha (k + 1) (hf.of_le (by exact_mod_cast (show (k + 1) + a + 0 ≤ k + (a + 1) + 0 by omega))) z
      have hidx : k + 1 + a + 0 = k + (a + 1) + 0 := by omega
      rw [hidx] at h2
      exact h1.trans h2
  | succ b ihb =>
    intro k f hf z
    rw [Dxy_succ_right]
    have hcd := contDiff_Dxy a b (k + 1) (hf.of_le (by exact_mod_cast (show (k + 1) + a + b ≤ k + a + (b + 1) by omega)))
    have h1 := norm_iteratedFDeriv_partialY_le (n := k) (k := k) le_rfl hcd z
    have h2 := ihb (k + 1) (hf.of_le (by exact_mod_cast (show (k + 1) + a + b ≤ k + a + (b + 1) by omega))) z
    have hidx : k + 1 + a + b = k + a + (b + 1) := by omega
    rw [hidx] at h2
    exact h1.trans h2

/-- Pointwise bound `|Dxy a b f z| ≤ ‖iteratedFDeriv ℝ (a + b) f z‖`. -/
lemma abs_Dxy_le_norm_iteratedFDeriv (a b : ℕ) {f : ℝ × ℝ → ℝ}
    (hf : ContDiff ℝ (a + b : ℕ) f) (z : ℝ × ℝ) :
    |Dxy a b f z| ≤ ‖iteratedFDeriv ℝ (a + b) f z‖ := by
  have h := norm_iteratedFDeriv_Dxy_le a b 0 (hf.of_le (by exact_mod_cast (show 0 + a + b ≤ a + b by omega))) z
  rw [Nat.zero_add] at h
  simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using h

/-- Reverse pointwise bound: `‖iteratedFDeriv ℝ k f z‖ ≤ ∑ a ∈ Finset.range (k + 1), (k.choose a) * |Dxy a (k - a) f z|`. -/
lemma norm_iteratedFDeriv_le_sum_Dxy : ∀ (k : ℕ) {f : ℝ × ℝ → ℝ},
    ContDiff ℝ k f → ∀ z : ℝ × ℝ,
    ‖iteratedFDeriv ℝ k f z‖ ≤
      ∑ a ∈ Finset.range (k + 1), (k.choose a : ℝ) * |Dxy a (k - a) f z| := by
  intro k
  induction k with
  | zero =>
    intro f _ z
    simp [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
  | succ k ih =>
    intro f hf z
    have h1 := norm_iteratedFDeriv_succ_le_partials hf z
    have ihX := ih (contDiff_partialX hf) z
    have ihY := ih (contDiff_partialY hf) z
    have hDX : ∀ a ≤ k, Dxy a (k - a) (partialX f) z = Dxy (a + 1) (k - a) f z := by
      intro a ha
      -- Induction on `a` and `k - a`: `Dxy a b (partialX f) = Dxy (a + 1) b f`
      have hcomm : ∀ (p q : ℕ) {g : ℝ × ℝ → ℝ}, ContDiff ℝ (p + q + 1 : ℕ) g →
          Dxy p q (partialX g) = Dxy (p + 1) q g := by
        intro p q g _
        simp only [Dxy, ← Function.iterate_succ_apply]
      exact congrFun (hcomm a (k - a) (hf.of_le (by exact_mod_cast (show a + (k - a) + 1 ≤ k + 1 by omega)))) z
    have hDY : ∀ a ≤ k, Dxy a (k - a) (partialY f) z = Dxy a (k + 1 - a) f z := by
      intro a ha
      have hcomm : ∀ (p q : ℕ) {g : ℝ × ℝ → ℝ}, ContDiff ℝ (p + q + 1 : ℕ) g →
          Dxy p q (partialY g) = Dxy p (q + 1) g := by
        intro p q
        induction q with
        | zero =>
          induction p with
          | zero => intro g _; simp [Dxy]
          | succ p ihp =>
            intro g hg
            rw [Dxy_succ_zero, ihp (hg.of_le (by exact_mod_cast (show p + 0 + 1 ≤ p + 1 + 0 + 1 by omega)))]
            exact partialX_Dxy p 1 (hg.of_le (by exact_mod_cast (show p + 1 + 1 ≤ p + 1 + 0 + 1 by omega)))
        | succ q ihq =>
          intro g hg
          rw [Dxy_succ_right, ihq (hg.of_le (by exact_mod_cast (show p + q + 1 ≤ p + (q + 1) + 1 by omega))),
            ← Dxy_succ_right]
      have h := congrFun (hcomm a (k - a) (hf.of_le (by exact_mod_cast (show a + (k - a) + 1 ≤ k + 1 by omega)))) z
      rwa [show k - a + 1 = k + 1 - a by omega] at h
    have hsumX : ∑ a ∈ Finset.range (k + 1), (k.choose a : ℝ) * |Dxy a (k - a) (partialX f) z| =
        ∑ a ∈ Finset.range (k + 1), (k.choose a : ℝ) * |Dxy (a + 1) (k - a) f z| :=
      Finset.sum_congr rfl fun a ha => by rw [hDX a (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha))]
    have hsumY : ∑ a ∈ Finset.range (k + 1), (k.choose a : ℝ) * |Dxy a (k - a) (partialY f) z| =
        ∑ a ∈ Finset.range (k + 1), (k.choose a : ℝ) * |Dxy a (k + 1 - a) f z| :=
      Finset.sum_congr rfl fun a ha => by rw [hDY a (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha))]
    -- Pascal identity: `∑_{a=0}^k C(k,a) T(a+1) + ∑_{a=0}^k C(k,a) T(a) = ∑_{a=0}^{k+1} C(k+1,a) T(a)`!
    let T : ℕ → ℝ := fun a => |Dxy a (k + 1 - a) f z|
    have hT_X : ∑ a ∈ Finset.range (k + 1), (k.choose a : ℝ) * |Dxy (a + 1) (k - a) f z| =
        ∑ a ∈ Finset.range (k + 1), (k.choose a : ℝ) * T (a + 1) :=
      Finset.sum_congr rfl fun a ha => by
        have : k + 1 - (a + 1) = k - a := by omega
        simp only [T, this]
    have hpascal : ∑ a ∈ Finset.range (k + 1), (k.choose a : ℝ) * T (a + 1) +
        ∑ a ∈ Finset.range (k + 1), (k.choose a : ℝ) * T a =
        ∑ a ∈ Finset.range (k + 2), ((k + 1).choose a : ℝ) * T a := by
      rw [Finset.sum_range_succ' (fun a => ((k + 1).choose a : ℝ) * T a) (k + 1)]
      rw [Finset.sum_range_succ' (fun a => (k.choose a : ℝ) * T a) k]
      rw [Finset.sum_range_succ (fun a => (k.choose a : ℝ) * T (a + 1)) k]
      rw [Finset.sum_range_succ (fun a => ((k + 1).choose (a + 1) : ℝ) * T (a + 1)) k]
      have hmid : ∑ a ∈ Finset.range k, ((k + 1).choose (a + 1) : ℝ) * T (a + 1) =
          ∑ a ∈ Finset.range k, (k.choose a : ℝ) * T (a + 1) +
          ∑ a ∈ Finset.range k, (k.choose (a + 1) : ℝ) * T (a + 1) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Nat.choose_succ_succ]; push_cast; ring
      rw [hmid]; simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_mul]; ring
    calc ‖iteratedFDeriv ℝ (k + 1) f z‖
        ≤ ‖iteratedFDeriv ℝ k (partialX f) z‖ + ‖iteratedFDeriv ℝ k (partialY f) z‖ := h1
      _ ≤ (∑ a ∈ Finset.range (k + 1), (k.choose a : ℝ) * |Dxy a (k - a) (partialX f) z|) +
            (∑ a ∈ Finset.range (k + 1), (k.choose a : ℝ) * |Dxy a (k - a) (partialY f) z|) :=
          add_le_add ihX ihY
      _ = ∑ a ∈ Finset.range (k + 2), ((k + 1).choose a : ℝ) * T a := by
          rw [hsumX, hsumY, hT_X, hpascal]

/-- Squared `L²` pointwise comparison:
`‖iteratedFDeriv ℝ k f z‖ ^ 2 ≤ 4 ^ k * ∑ a ∈ Finset.range (k + 1), (Dxy a (k - a) f z) ^ 2`. -/
lemma norm_iteratedFDeriv_sq_le_sum_Dxy_sq {k : ℕ} {f : ℝ × ℝ → ℝ}
    (hf : ContDiff ℝ k f) (z : ℝ × ℝ) :
    ‖iteratedFDeriv ℝ k f z‖ ^ 2 ≤
      (4 : ℝ) ^ k * ∑ a ∈ Finset.range (k + 1), (Dxy a (k - a) f z) ^ 2 := by
  have h1 := norm_iteratedFDeriv_le_sum_Dxy k hf z
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (k + 1))
    (fun a => (k.choose a : ℝ)) (fun a => |Dxy a (k - a) f z|)
  have hch_sq : ∑ a ∈ Finset.range (k + 1), (k.choose a : ℝ) ^ 2 ≤ (4 : ℝ) ^ k := by
    have hsum : ∑ a ∈ Finset.range (k + 1), (k.choose a : ℝ) = (2 : ℝ) ^ k := by
      exact_mod_cast Nat.sum_range_choose k
    have hsq : ∑ a ∈ Finset.range (k + 1), (k.choose a : ℝ) ^ 2 ≤
        (∑ a ∈ Finset.range (k + 1), (k.choose a : ℝ)) ^ 2 := by
      have hle : ∀ a ∈ Finset.range (k + 1), (k.choose a : ℝ) ^ 2 ≤
          (k.choose a : ℝ) * ∑ b ∈ Finset.range (k + 1), (k.choose b : ℝ) := by
        intro a ha
        rw [sq]
        exact mul_le_mul_of_nonneg_left
          (Finset.single_le_sum (fun b _ => Nat.cast_nonneg _) ha) (Nat.cast_nonneg _)
      calc ∑ a ∈ Finset.range (k + 1), (k.choose a : ℝ) ^ 2
          ≤ ∑ a ∈ Finset.range (k + 1), (k.choose a : ℝ) * ∑ b ∈ Finset.range (k + 1), (k.choose b : ℝ) :=
            Finset.sum_le_sum hle
        _ = (∑ a ∈ Finset.range (k + 1), (k.choose a : ℝ)) ^ 2 := by rw [← Finset.sum_mul, sq]
    rw [hsum] at hsq
    calc ∑ a ∈ Finset.range (k + 1), (k.choose a : ℝ) ^ 2 ≤ ((2 : ℝ) ^ k) ^ 2 := hsq
      _ = (4 : ℝ) ^ k := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hsum_sq : ∑ a ∈ Finset.range (k + 1), |Dxy a (k - a) f z| ^ 2 =
      ∑ a ∈ Finset.range (k + 1), (Dxy a (k - a) f z) ^ 2 :=
    Finset.sum_congr rfl fun _ _ => sq_abs _
  calc ‖iteratedFDeriv ℝ k f z‖ ^ 2
      ≤ (∑ a ∈ Finset.range (k + 1), (k.choose a : ℝ) * |Dxy a (k - a) f z|) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ (∑ a ∈ Finset.range (k + 1), (k.choose a : ℝ) ^ 2) *
          (∑ a ∈ Finset.range (k + 1), |Dxy a (k - a) f z| ^ 2) := hcs
    _ ≤ (4 : ℝ) ^ k * ∑ a ∈ Finset.range (k + 1), (Dxy a (k - a) f z) ^ 2 := by
        rw [hsum_sq]
        exact mul_le_mul_of_nonneg_right hch_sq (Finset.sum_nonneg fun _ _ => sq_nonneg _)

private lemma clm_sum_apply {ι E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (s : Finset ι) (f : ι → E →L[ℝ] F) (v : E) :
    (∑ i ∈ s, f i) v = ∑ i ∈ s, f i v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Leibniz product rule for `Dxy a b (f * g)`! -/
lemma Dxy_mul : ∀ (a b : ℕ) {f g : ℝ × ℝ → ℝ},
    ContDiff ℝ (a + b : ℕ) f → ContDiff ℝ (a + b : ℕ) g →
    ∀ z : ℝ × ℝ, Dxy a b (fun w => f w * g w) z =
      ∑ p ∈ Finset.range (a + 1), ∑ q ∈ Finset.range (b + 1),
        (a.choose p : ℝ) * (b.choose q : ℝ) * Dxy p q f z * Dxy (a - p) (b - q) g z := by
  intro a b
  induction b with
  | zero =>
    induction a with
    | zero => intro f g _ _ z; simp
    | succ a iha =>
      intro f g hf hg z
      have hfg : Dxy a 0 (fun w => f w * g w) =
          fun w => ∑ p ∈ Finset.range (a + 1), (a.choose p : ℝ) * Dxy p 0 f w * Dxy (a - p) 0 g w := by
        funext w
        simpa using iha (hf.of_le (by exact_mod_cast (show a + 0 ≤ a + 1 + 0 by omega)))
          (hg.of_le (by exact_mod_cast (show a + 0 ≤ a + 1 + 0 by omega))) w
      rw [Dxy_succ_zero, hfg]
      -- Differentiate finite sum of products in `X`!
      have hdiff_term : ∀ p ∈ Finset.range (a + 1),
          HasFDerivAt (fun w => (a.choose p : ℝ) * Dxy p 0 f w * Dxy (a - p) 0 g w)
            ((a.choose p : ℝ) • ((Dxy (a - p) 0 g z) • fderiv ℝ (Dxy p 0 f) z +
              (Dxy p 0 f z) • fderiv ℝ (Dxy (a - p) 0 g) z)) z := by
        intro p hp
        have hp' : p ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
        have hdf : HasFDerivAt (Dxy p 0 f) (fderiv ℝ (Dxy p 0 f) z) z :=
          ((contDiff_Dxy p 0 1 (hf.of_le (by exact_mod_cast (show 1 + p + 0 ≤ a + 1 + 0 by omega)))).differentiable (by simp) z).hasFDerivAt
        have hdg : HasFDerivAt (Dxy (a - p) 0 g) (fderiv ℝ (Dxy (a - p) 0 g) z) z :=
          ((contDiff_Dxy (a - p) 0 1 (hg.of_le (by exact_mod_cast (show 1 + (a - p) + 0 ≤ a + 1 + 0 by omega)))).differentiable (by simp) z).hasFDerivAt
        have hmul := hdf.fun_mul hdg
        have hsm := hmul.const_mul (a.choose p : ℝ)
        have hfun : (fun w => (a.choose p : ℝ) * (Dxy p 0 f w * Dxy (a - p) 0 g w)) =
            fun w => (a.choose p : ℝ) * Dxy p 0 f w * Dxy (a - p) 0 g w := funext fun w => by ring
        have hlin : (a.choose p : ℝ) • ((Dxy p 0 f z) • fderiv ℝ (Dxy (a - p) 0 g) z +
              (Dxy (a - p) 0 g z) • fderiv ℝ (Dxy p 0 f) z) =
            (a.choose p : ℝ) • ((Dxy (a - p) 0 g z) • fderiv ℝ (Dxy p 0 f) z +
              (Dxy p 0 f z) • fderiv ℝ (Dxy (a - p) 0 g) z) := by
          apply ContinuousLinearMap.ext; intro v; simp [smul_eq_mul]; ring
        rw [hfun, hlin] at hsm
        exact hsm
      have hsum_fd := HasFDerivAt.fun_sum hdiff_term
      have hpx : partialX (fun w => ∑ p ∈ Finset.range (a + 1), (a.choose p : ℝ) * Dxy p 0 f w * Dxy (a - p) 0 g w) z =
          ∑ p ∈ Finset.range (a + 1),
            (a.choose p : ℝ) * (Dxy (p + 1) 0 f z * Dxy (a - p) 0 g z + Dxy p 0 f z * Dxy (a + 1 - p) 0 g z) := by
        unfold partialX
        rw [hsum_fd.fderiv, clm_sum_apply]
        refine Finset.sum_congr rfl fun p hp => ?_
        have hp' : p ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
        have hsub : a - p + 1 = a + 1 - p := by omega
        change (a.choose p : ℝ) * (Dxy (a - p) 0 g z * partialX (Dxy p 0 f) z + Dxy p 0 f z * partialX (Dxy (a - p) 0 g) z) = _
        rw [← Dxy_succ_zero, ← Dxy_succ_zero, hsub]; ring
      rw [hpx]
      simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, Nat.choose_self, Nat.cast_one, mul_one, Nat.sub_zero]
      -- Pascal identity for `a + 1`!
      have hsplit : ∑ p ∈ Finset.range (a + 1),
            (a.choose p : ℝ) * (Dxy (p + 1) 0 f z * Dxy (a - p) 0 g z + Dxy p 0 f z * Dxy (a + 1 - p) 0 g z) =
          (∑ p ∈ Finset.range (a + 1), (a.choose p : ℝ) * Dxy (p + 1) 0 f z * Dxy (a + 1 - (p + 1)) 0 g z) +
          (∑ p ∈ Finset.range (a + 1), (a.choose p : ℝ) * Dxy p 0 f z * Dxy (a + 1 - p) 0 g z) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p _ => by
          have : a + 1 - (p + 1) = a - p := by omega
          rw [this]; ring
      rw [hsplit]
      let T : ℕ → ℝ := fun p => Dxy p 0 f z * Dxy (a + 1 - p) 0 g z
      have hL : (∑ p ∈ Finset.range (a + 1), (a.choose p : ℝ) * Dxy (p + 1) 0 f z * Dxy (a + 1 - (p + 1)) 0 g z) +
          (∑ p ∈ Finset.range (a + 1), (a.choose p : ℝ) * Dxy p 0 f z * Dxy (a + 1 - p) 0 g z) =
          (∑ p ∈ Finset.range (a + 1), (a.choose p : ℝ) * T (p + 1)) +
          (∑ p ∈ Finset.range (a + 1), (a.choose p : ℝ) * T p) := by
        congr 1 <;> refine Finset.sum_congr rfl fun p _ => by dsimp only [T]; ring
      have hR : ∑ p ∈ Finset.range (a + 2), ((a + 1).choose p : ℝ) * Dxy p 0 f z * Dxy (a + 1 - p) 0 g z =
          ∑ p ∈ Finset.range (a + 2), ((a + 1).choose p : ℝ) * T p :=
        Finset.sum_congr rfl fun p _ => by dsimp only [T]; ring
      rw [hL, hR]
      rw [Finset.sum_range_succ' (fun p => ((a + 1).choose p : ℝ) * T p) (a + 1),
        Finset.sum_range_succ' (fun p => (a.choose p : ℝ) * T p) a,
        Finset.sum_range_succ (fun p => (a.choose p : ℝ) * T (p + 1)) a,
        Finset.sum_range_succ (fun p => ((a + 1).choose (p + 1) : ℝ) * T (p + 1)) a]
      have hmid : ∑ p ∈ Finset.range a, ((a + 1).choose (p + 1) : ℝ) * T (p + 1) =
          ∑ p ∈ Finset.range a, (a.choose p : ℝ) * T (p + 1) +
          ∑ p ∈ Finset.range a, (a.choose (p + 1) : ℝ) * T (p + 1) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p _ => by rw [Nat.choose_succ_succ]; push_cast; ring
      rw [hmid]; simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_mul]; ring
  | succ b ihb =>
    intro f g hf hg z
    have hfg : Dxy a b (fun w => f w * g w) =
        fun w => ∑ p ∈ Finset.range (a + 1), ∑ q ∈ Finset.range (b + 1),
          (a.choose p : ℝ) * (b.choose q : ℝ) * Dxy p q f w * Dxy (a - p) (b - q) g w :=
      funext fun w => ihb (hf.of_le (by exact_mod_cast (show a + b ≤ a + (b + 1) by omega)))
        (hg.of_le (by exact_mod_cast (show a + b ≤ a + (b + 1) by omega))) w
    rw [Dxy_succ_right, hfg]
    -- Differentiate in `Y` and apply Pascal identity in `q` for each `p`!
    have hdiff_p : ∀ p ∈ Finset.range (a + 1),
        HasFDerivAt (fun w => ∑ q ∈ Finset.range (b + 1),
            (a.choose p : ℝ) * (b.choose q : ℝ) * Dxy p q f w * Dxy (a - p) (b - q) g w)
          (∑ q ∈ Finset.range (b + 1), ((a.choose p : ℝ) * (b.choose q : ℝ)) •
            ((Dxy (a - p) (b - q) g z) • fderiv ℝ (Dxy p q f) z +
              (Dxy p q f z) • fderiv ℝ (Dxy (a - p) (b - q) g) z)) z := by
      intro p hp
      have hp' : p ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
      refine HasFDerivAt.fun_sum fun q hq => ?_
      have hq' : q ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
      have hdf : HasFDerivAt (Dxy p q f) (fderiv ℝ (Dxy p q f) z) z :=
        ((contDiff_Dxy p q 1 (hf.of_le (by exact_mod_cast (show 1 + p + q ≤ a + (b + 1) by omega)))).differentiable (by simp) z).hasFDerivAt
      have hdg : HasFDerivAt (Dxy (a - p) (b - q) g) (fderiv ℝ (Dxy (a - p) (b - q) g) z) z :=
        ((contDiff_Dxy (a - p) (b - q) 1 (hg.of_le (by exact_mod_cast (show 1 + (a - p) + (b - q) ≤ a + (b + 1) by omega)))).differentiable (by simp) z).hasFDerivAt
      have hsm := (hdf.fun_mul hdg).const_mul ((a.choose p : ℝ) * (b.choose q : ℝ))
      have hfun : (fun w => ((a.choose p : ℝ) * (b.choose q : ℝ)) * (Dxy p q f w * Dxy (a - p) (b - q) g w)) =
          fun w => (a.choose p : ℝ) * (b.choose q : ℝ) * Dxy p q f w * Dxy (a - p) (b - q) g w := funext fun w => by ring
      have hlin : ((a.choose p : ℝ) * (b.choose q : ℝ)) •
            ((Dxy p q f z) • fderiv ℝ (Dxy (a - p) (b - q) g) z +
             (Dxy (a - p) (b - q) g z) • fderiv ℝ (Dxy p q f) z) =
          ((a.choose p : ℝ) * (b.choose q : ℝ)) •
            ((Dxy (a - p) (b - q) g z) • fderiv ℝ (Dxy p q f) z +
             (Dxy p q f z) • fderiv ℝ (Dxy (a - p) (b - q) g) z) := by
        apply ContinuousLinearMap.ext; intro v; simp [smul_eq_mul]; ring
      rw [hfun, hlin] at hsm
      exact hsm
    have hpy : partialY (fun w => ∑ p ∈ Finset.range (a + 1), ∑ q ∈ Finset.range (b + 1),
          (a.choose p : ℝ) * (b.choose q : ℝ) * Dxy p q f w * Dxy (a - p) (b - q) g w) z =
        ∑ p ∈ Finset.range (a + 1), ∑ q ∈ Finset.range (b + 1),
          (a.choose p : ℝ) * (b.choose q : ℝ) *
            (Dxy p (q + 1) f z * Dxy (a - p) (b - q) g z +
             Dxy p q f z * Dxy (a - p) (b + 1 - q) g z) := by
      unfold partialY
      rw [(HasFDerivAt.fun_sum hdiff_p).fderiv, clm_sum_apply]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [clm_sum_apply]
      refine Finset.sum_congr rfl fun q hq => ?_
      have hq' : q ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
      have hsub : b - q + 1 = b + 1 - q := by omega
      change (a.choose p : ℝ) * (b.choose q : ℝ) *
        (Dxy (a - p) (b - q) g z * partialY (Dxy p q f) z + Dxy p q f z * partialY (Dxy (a - p) (b - q) g) z) = _
      rw [← Dxy_succ_right, ← Dxy_succ_right, hsub]; ring
    rw [hpy]
    refine Finset.sum_congr rfl fun p _ => ?_
    let T : ℕ → ℝ := fun q => (a.choose p : ℝ) * Dxy p q f z * Dxy (a - p) (b + 1 - q) g z
    have hsplit : ∑ q ∈ Finset.range (b + 1),
          (a.choose p : ℝ) * (b.choose q : ℝ) *
            (Dxy p (q + 1) f z * Dxy (a - p) (b - q) g z +
             Dxy p q f z * Dxy (a - p) (b + 1 - q) g z) =
        (∑ q ∈ Finset.range (b + 1), (b.choose q : ℝ) * T (q + 1)) +
        (∑ q ∈ Finset.range (b + 1), (b.choose q : ℝ) * T q) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun q _ => by
        have : b + 1 - (q + 1) = b - q := by omega
        simp only [T, this]; ring
    have hgoal : ∑ q ∈ Finset.range (b + 2),
          (a.choose p : ℝ) * ((b + 1).choose q : ℝ) * Dxy p q f z * Dxy (a - p) (b + 1 - q) g z =
        ∑ q ∈ Finset.range (b + 2), ((b + 1).choose q : ℝ) * T q :=
      Finset.sum_congr rfl fun q _ => by dsimp only [T]; ring
    rw [hsplit, hgoal]
    rw [Finset.sum_range_succ' (fun q => ((b + 1).choose q : ℝ) * T q) (b + 1),
      Finset.sum_range_succ' (fun q => (b.choose q : ℝ) * T q) b,
      Finset.sum_range_succ (fun q => (b.choose q : ℝ) * T (q + 1)) b,
      Finset.sum_range_succ (fun q => ((b + 1).choose (q + 1) : ℝ) * T (q + 1)) b]
    have hmid : ∑ q ∈ Finset.range b, ((b + 1).choose (q + 1) : ℝ) * T (q + 1) =
        ∑ q ∈ Finset.range b, (b.choose q : ℝ) * T (q + 1) +
        ∑ q ∈ Finset.range b, (b.choose (q + 1) : ℝ) * T (q + 1) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun q _ => by rw [Nat.choose_succ_succ]; push_cast; ring
    rw [hmid]; simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_mul]; ring

/-! ### Part 2: Global `Kd` `L²`, `H^m`, and `div = 0` bounds -/

/-- Locality of `Kd ϱ d`: if `u₁ = u₂` on `sqr (‖z‖ + d + 1)`, then `Kd ϱ d u₁ z = Kd ϱ d u₂ z`. -/
lemma Kd_eq_of_eq_on_ball (ϱ : GevreyBump) {d : ℝ} (hd : 0 < d) {u₁ u₂ : ℝ × ℝ → ℝ}
    {z : ℝ × ℝ} (heq : ∀ w : ℝ × ℝ, |w.1| ≤ |z.1| + d + 1 → |w.2| ≤ |z.2| + d + 1 → u₁ w = u₂ w) :
    Kd ϱ d u₁ z = Kd ϱ d u₂ z := by
  have hpot : nearPotential ϱ d u₁ =ᶠ[𝓝 z] nearPotential ϱ d u₂ := by
    have hopen : IsOpen {q : ℝ × ℝ | |q.1 - z.1| < 1 ∧ |q.2 - z.2| < 1} :=
      (isOpen_lt (continuous_fst.sub continuous_const).abs continuous_const).inter
        (isOpen_lt (continuous_snd.sub continuous_const).abs continuous_const)
    filter_upwards [hopen.mem_nhds (by simp : |z.1 - z.1| < 1 ∧ |z.2 - z.2| < 1)] with q hq
    unfold nearPotential
    congr 1; funext w
    by_cases h1 : d ≤ |q.1 - w.1|
    · have hg : Gcut ϱ d (q - w) = 0 := by
        unfold Gcut
        have : 1 ≤ |(q.1 - w.1) / d| := by rw [abs_div, abs_of_pos hd, one_le_div hd]; exact h1
        simp [SQG.FinishAux.gevreyBump_eq_zero_of_abs_ge_one ϱ this]
      simp [hg]
    · by_cases h2 : d ≤ |q.2 - w.2|
      · have hg : Gcut ϱ d (q - w) = 0 := by
          unfold Gcut
          have : 1 ≤ |(q.2 - w.2) / d| := by rw [abs_div, abs_of_pos hd, one_le_div hd]; exact h2
          simp [SQG.FinishAux.gevreyBump_eq_zero_of_abs_ge_one ϱ this]
        simp [hg]
      · push Not at h1 h2
        have hw1 : |w.1| ≤ |z.1| + d + 1 := by
          have h1 : |w.1 - q.1| < d := by rwa [abs_sub_comm]
          calc |w.1| = |(w.1 - q.1) + (q.1 - z.1) + z.1| := by ring_nf
            _ ≤ |(w.1 - q.1) + (q.1 - z.1)| + |z.1| := abs_add_le _ _
            _ ≤ |w.1 - q.1| + |q.1 - z.1| + |z.1| := by linarith [abs_add_le (w.1 - q.1) (q.1 - z.1)]
            _ ≤ |z.1| + d + 1 := by linarith [hq.1]
        have hw2 : |w.2| ≤ |z.2| + d + 1 := by
          have h2' : |w.2 - q.2| < d := by rwa [abs_sub_comm]
          calc |w.2| = |(w.2 - q.2) + (q.2 - z.2) + z.2| := by ring_nf
            _ ≤ |(w.2 - q.2) + (q.2 - z.2)| + |z.2| := abs_add_le _ _
            _ ≤ |w.2 - q.2| + |q.2 - z.2| + |z.2| := by linarith [abs_add_le (w.2 - q.2) (q.2 - z.2)]
            _ ≤ |z.2| + d + 1 := by linarith [hq.2]
        rw [heq w hw1 hw2]
  unfold Kd
  rw [hpot.fderiv_eq]

/-- **Global `L²(ℝ²)` Calderón–Zygmund bound for `Kd ϱ d` without compact support**
(extending `SQG.CZ.Kd_L2_bound_proved` by cutoff approximation `sqrCutoff ϱ R * u` + Fatou). -/
theorem Kd_L2_bound_global (ϱ : GevreyBump) :
    ∃ C : ℝ, 0 < C ∧ ∀ (d : ℝ) (u : ℝ × ℝ → ℝ), 0 < d →
      ContDiff ℝ 1 u →
      (∃ B, ∀ z, |u z| ≤ B ∧ ‖fderiv ℝ u z‖ ≤ B) →
      Integrable (fun z => (u z) ^ 2) volume →
      Integrable (fun z => ‖Kd ϱ d u z‖ ^ 2) volume ∧
      ∫ z, ‖Kd ϱ d u z‖ ^ 2 ≤ C * ∫ z, (u z) ^ 2 := by
  obtain ⟨C_raw, hCZ⟩ := SQG.CZ.Kd_L2_bound_proved ϱ
  let C : ℝ := max 1 C_raw
  have hC_pos : 0 < C := lt_of_lt_of_le one_pos (le_max_left _ _)
  refine ⟨C, hC_pos, fun d u hd hu ⟨B, hB⟩ hu_int => ?_⟩
  have hB_nn : 0 ≤ B := le_trans (abs_nonneg _) (hB 0).1
  have hu_cont : Continuous u := hu.continuous
  have hufd_cont : Continuous (fderiv ℝ u) :=
    (hu.fderiv_right (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuous
  -- Continuity of `Kd ϱ d u` via `NearPot.Kd_eq_integral_fderiv`
  have hG_int : Integrable (Gcut ϱ d) volume := NearPot.Gcut_integrable ϱ hd
  have hKd_cont : Continuous (Kd ϱ d u) := by
    have hdir : ∀ v : ℝ × ℝ, ‖v‖ = 1 →
        Continuous (fun z : ℝ × ℝ => ∫ y : ℝ × ℝ, Gcut ϱ d y * fderiv ℝ u (z - y) v) := by
      intro v hv
      refine continuous_of_dominated (bound := fun y => |Gcut ϱ d y| * B) ?_ ?_ (hG_int.norm.mul_const B) ?_
      · intro z
        exact hG_int.aestronglyMeasurable.mul
          (((ContinuousLinearMap.apply ℝ ℝ v).continuous.comp
            (hufd_cont.comp (continuous_const.sub continuous_id))).aestronglyMeasurable)
      · intro z
        refine Eventually.of_forall fun y => ?_
        rw [Real.norm_eq_abs, abs_mul]
        have h1 : |fderiv ℝ u (z - y) v| ≤ B := by
          have := (fderiv ℝ u (z - y)).le_opNorm v
          rw [hv, mul_one, Real.norm_eq_abs] at this
          exact this.trans (hB _).2
        exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
      · refine Eventually.of_forall fun y =>
          continuous_const.mul ((ContinuousLinearMap.apply ℝ ℝ v).continuous.comp
            (hufd_cont.comp (continuous_id.sub continuous_const)))
    have heq : Kd ϱ d u = fun z =>
        (-(∫ y : ℝ × ℝ, Gcut ϱ d y * fderiv ℝ u (z - y) (0, 1)),
         ∫ y : ℝ × ℝ, Gcut ϱ d y * fderiv ℝ u (z - y) (1, 0)) := funext fun z => by
      rw [NearPot.Kd_eq_integral_fderiv ϱ hd B hu_cont hufd_cont (fun q => (hB q).1) (fun q => (hB q).2)
        (fun q => (hu.differentiable (by simp) q).hasFDerivAt) z]
      have hchg : ∀ v : ℝ × ℝ, ∫ z' : ℝ × ℝ, Gcut ϱ d (z - z') * fderiv ℝ u z' v =
          ∫ y : ℝ × ℝ, Gcut ϱ d y * fderiv ℝ u (z - y) v := fun v => by
        simpa only [sub_sub_cancel] using MeasureTheory.integral_sub_left_eq_self
          (fun y : ℝ × ℝ => Gcut ϱ d y * fderiv ℝ u (z - y) v) volume z
      rw [hchg (0, 1), hchg (1, 0)]
    rw [heq]
    exact (hdir (0, 1) (by simp [Prod.norm_def])).neg.prodMk (hdir (1, 0) (by simp [Prod.norm_def]))
  -- Cutoff sequence `u_n z = sqrCutoff ϱ (n + 1) z * u z`
  let un : ℕ → ℝ × ℝ → ℝ := fun n z => sqrCutoff ϱ ((n : ℝ) + 1) z * u z
  have hun_cz : ∀ n : ℕ, Integrable (fun z => ‖Kd ϱ d (un n) z‖ ^ 2) volume ∧
      ∫ z, ‖Kd ϱ d (un n) z‖ ^ 2 ≤ C * ∫ z, (u z) ^ 2 := by
    intro n
    have hR : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hsm : ContDiff ℝ 1 (un n) :=
      ((sqrCutoff_contDiff ϱ ((n : ℝ) + 1)).of_le (by simp)).mul hu
    have hsupp : HasCompactSupport (un n) := by
      refine HasCompactSupport.of_support_subset_isCompact
        ((isCompact_Icc (a := -((n : ℝ) + 1)) (b := (n : ℝ) + 1)).prod
          (isCompact_Icc (a := -((n : ℝ) + 1)) (b := (n : ℝ) + 1))) fun z hz => ?_
      by_contra hnot
      have hge : (n : ℝ) + 1 ≤ |z.1| ∨ (n : ℝ) + 1 ≤ |z.2| := by
        simp only [mem_prod, mem_Icc, not_and_or, not_le] at hnot
        rcases hnot with (h | h) | (h | h)
        · left; rw [abs_of_neg (by linarith)]; linarith
        · left; rw [abs_of_pos (by linarith)]; linarith
        · right; rw [abs_of_neg (by linarith)]; linarith
        · right; rw [abs_of_pos (by linarith)]; linarith
      have hcut0 : sqrCutoff ϱ ((n : ℝ) + 1) z = 0 := by
        unfold sqrCutoff
        rcases hge with h1 | h2
        · have : 1 ≤ |z.1 / ((n : ℝ) + 1)| := by rw [abs_div, abs_of_pos hR, one_le_div hR]; exact h1
          simp [SQG.FinishAux.gevreyBump_eq_zero_of_abs_ge_one ϱ this]
        · have : 1 ≤ |z.2 / ((n : ℝ) + 1)| := by rw [abs_div, abs_of_pos hR, one_le_div hR]; exact h2
          simp [SQG.FinishAux.gevreyBump_eq_zero_of_abs_ge_one ϱ this]
      exact hz (by simp [un, hcut0])
    obtain ⟨hint, hbd⟩ := hCZ d hd (un n) hsm hsupp
    have hun_sq_le : ∀ z, (un n z) ^ 2 ≤ (u z) ^ 2 := fun z => by
      have h0 : 0 ≤ sqrCutoff ϱ ((n : ℝ) + 1) z := mul_nonneg (ϱ.range _).1 (ϱ.range _).1
      have h1 : sqrCutoff ϱ ((n : ℝ) + 1) z ≤ 1 := by
        have r1 := ϱ.range (z.1 / ((n : ℝ) + 1))
        have r2 := ϱ.range (z.2 / ((n : ℝ) + 1))
        dsimp [sqrCutoff]; nlinarith
      have hsq : sqrCutoff ϱ ((n : ℝ) + 1) z ^ 2 ≤ 1 := by nlinarith
      calc (un n z) ^ 2 = sqrCutoff ϱ ((n : ℝ) + 1) z ^ 2 * (u z) ^ 2 := by dsimp [un]; ring
        _ ≤ 1 * (u z) ^ 2 := mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
        _ = (u z) ^ 2 := one_mul _
    have hun_int : Integrable (fun z => (un n z) ^ 2) volume :=
      hu_int.mono' (hsm.continuous.pow 2).aestronglyMeasurable
        (Eventually.of_forall fun z => by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hun_sq_le z)
    refine ⟨hint, (hbd.trans (mul_le_mul_of_nonneg_right (le_max_right 1 C_raw) (integral_nonneg fun _ => sq_nonneg _))).trans
      (mul_le_mul_of_nonneg_left (integral_mono hun_int hu_int hun_sq_le) hC_pos.le)⟩
  -- Pointwise eventual equality `Kd ϱ d (un n) z = Kd ϱ d u z` for large `n`!
  have hpt_lim : ∀ z : ℝ × ℝ,
      ENNReal.ofReal (‖Kd ϱ d u z‖ ^ 2) = liminf (fun n => ENNReal.ofReal (‖Kd ϱ d (un n) z‖ ^ 2)) atTop := by
    intro z
    have hev : ∀ᶠ n : ℕ in atTop, Kd ϱ d (un n) z = Kd ϱ d u z := by
      refine Filter.eventually_atTop.mpr ⟨⌈2 * (|z.1| + |z.2| + d + 1)⌉₊, fun n hn => ?_⟩
      apply Kd_eq_of_eq_on_ball ϱ hd
      intro w hw1 hw2
      have hR : 2 * (|z.1| + |z.2| + d + 1) ≤ (n : ℝ) + 1 := by
        have h1 : 2 * (|z.1| + |z.2| + d + 1) ≤ (⌈2 * (|z.1| + |z.2| + d + 1)⌉₊ : ℝ) := Nat.le_ceil _
        have h2 : (⌈2 * (|z.1| + |z.2| + d + 1)⌉₊ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
        linarith
      have hRpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hc1 : |w.1 / ((n : ℝ) + 1)| ≤ 1 / 2 := by
        rw [abs_div, abs_of_pos hRpos, div_le_iff₀ hRpos]; linarith [abs_nonneg z.2]
      have hc2 : |w.2 / ((n : ℝ) + 1)| ≤ 1 / 2 := by
        rw [abs_div, abs_of_pos hRpos, div_le_iff₀ hRpos]; linarith [abs_nonneg z.1]
      simp [un, sqrCutoff, ϱ.one _ hc1, ϱ.one _ hc2]
    have htend : Tendsto (fun n => ENNReal.ofReal (‖Kd ϱ d (un n) z‖ ^ 2)) atTop
        (𝓝 (ENNReal.ofReal (‖Kd ϱ d u z‖ ^ 2))) :=
      tendsto_const_nhds.congr' (hev.mono fun n hn => by simp [hn])
    exact htend.liminf_eq.symm
  -- Apply Fatou's lemma (`lintegral_liminf_le`)!
  have hlint_le : ∫⁻ z, ENNReal.ofReal (‖Kd ϱ d u z‖ ^ 2) ≤ ENNReal.ofReal (C * ∫ z, (u z) ^ 2) := by
    have hmeas : ∀ n : ℕ, Measurable (fun z => ENNReal.ofReal (‖Kd ϱ d (un n) z‖ ^ 2)) := fun n => by
      -- `Kd ϱ d (un n)` is continuous (hence measurable)
      have hsm : ContDiff ℝ 1 (un n) :=
        ((sqrCutoff_contDiff ϱ ((n : ℝ) + 1)).of_le (by simp)).mul hu
      obtain ⟨M1, hM1⟩ := (hsm.fderiv_right (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuous.bounded_above_of_compact_support
        (by
          refine HasCompactSupport.fderiv ℝ (HasCompactSupport.of_support_subset_isCompact
            ((isCompact_Icc (a := -((n : ℝ) + 1)) (b := (n : ℝ) + 1)).prod
              (isCompact_Icc (a := -((n : ℝ) + 1)) (b := (n : ℝ) + 1))) fun z hz => ?_)
          by_contra hnot
          have hR : (0 : ℝ) < (n : ℝ) + 1 := by positivity
          have hge : (n : ℝ) + 1 ≤ |z.1| ∨ (n : ℝ) + 1 ≤ |z.2| := by
            simp only [mem_prod, mem_Icc, not_and_or, not_le] at hnot
            rcases hnot with (h | h) | (h | h)
            · left; rw [abs_of_neg (by linarith)]; linarith
            · left; rw [abs_of_pos (by linarith)]; linarith
            · right; rw [abs_of_neg (by linarith)]; linarith
            · right; rw [abs_of_pos (by linarith)]; linarith
          have hcut0 : sqrCutoff ϱ ((n : ℝ) + 1) z = 0 := by
            unfold sqrCutoff
            rcases hge with h1 | h2
            · rw [SQG.FinishAux.gevreyBump_eq_zero_of_abs_ge_one ϱ (t := z.1 / ((n : ℝ) + 1))
                (by rw [abs_div, abs_of_pos hR, one_le_div hR]; exact h1)]; ring
            · rw [SQG.FinishAux.gevreyBump_eq_zero_of_abs_ge_one ϱ (t := z.2 / ((n : ℝ) + 1))
                (by rw [abs_div, abs_of_pos hR, one_le_div hR]; exact h2)]; ring
          exact hz (by simp [un, hcut0]))
      have hM0 : ∀ z, |un n z| ≤ B := fun z => by
        have h0 : 0 ≤ sqrCutoff ϱ ((n : ℝ) + 1) z := mul_nonneg (ϱ.range _).1 (ϱ.range _).1
        have h1 : sqrCutoff ϱ ((n : ℝ) + 1) z ≤ 1 := by
          have r1 := ϱ.range (z.1 / ((n : ℝ) + 1)); have r2 := ϱ.range (z.2 / ((n : ℝ) + 1))
          dsimp [sqrCutoff]; nlinarith
        rw [abs_mul, abs_of_nonneg h0]
        exact (mul_le_mul h1 (hB z).1 (abs_nonneg _) zero_le_one).trans (by rw [one_mul])
      let Bn := max B (max M1 0)
      have hdir : ∀ v : ℝ × ℝ, ‖v‖ = 1 →
          Continuous (fun z : ℝ × ℝ => ∫ y : ℝ × ℝ, Gcut ϱ d y * fderiv ℝ (un n) (z - y) v) := by
        intro v hv
        have hfd_c : Continuous (fderiv ℝ (un n)) :=
          (hsm.fderiv_right (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuous
        refine continuous_of_dominated (bound := fun y => |Gcut ϱ d y| * Bn) ?_ ?_ (hG_int.norm.mul_const Bn) ?_
        · intro z
          exact hG_int.aestronglyMeasurable.mul
            (((ContinuousLinearMap.apply ℝ ℝ v).continuous.comp
              (hfd_c.comp (continuous_const.sub continuous_id))).aestronglyMeasurable)
        · intro z; refine Eventually.of_forall fun y => ?_
          rw [Real.norm_eq_abs, abs_mul]
          have h1 : |fderiv ℝ (un n) (z - y) v| ≤ Bn := by
            have := (fderiv ℝ (un n) (z - y)).le_opNorm v
            rw [hv, mul_one, Real.norm_eq_abs] at this
            exact this.trans ((hM1 _).trans ((le_max_left _ _).trans (le_max_right _ _)))
          exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
        · refine Eventually.of_forall fun y =>
            continuous_const.mul ((ContinuousLinearMap.apply ℝ ℝ v).continuous.comp
              (hfd_c.comp (continuous_id.sub continuous_const)))
      have heq : Kd ϱ d (un n) = fun z =>
          (-(∫ y : ℝ × ℝ, Gcut ϱ d y * fderiv ℝ (un n) (z - y) (0, 1)),
           ∫ y : ℝ × ℝ, Gcut ϱ d y * fderiv ℝ (un n) (z - y) (1, 0)) := funext fun z => by
        have hfd_c : Continuous (fderiv ℝ (un n)) :=
          (hsm.fderiv_right (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuous
        rw [NearPot.Kd_eq_integral_fderiv ϱ hd Bn hsm.continuous hfd_c
          (fun q => (hM0 q).trans (le_max_left _ _))
          (fun q => (hM1 q).trans ((le_max_left _ _).trans (le_max_right _ _)))
          (fun q => (hsm.differentiable (by simp) q).hasFDerivAt) z]
        have hchg : ∀ v : ℝ × ℝ, ∫ z' : ℝ × ℝ, Gcut ϱ d (z - z') * fderiv ℝ (un n) z' v =
            ∫ y : ℝ × ℝ, Gcut ϱ d y * fderiv ℝ (un n) (z - y) v := fun v => by
          simpa only [sub_sub_cancel] using MeasureTheory.integral_sub_left_eq_self
            (fun y : ℝ × ℝ => Gcut ϱ d y * fderiv ℝ (un n) (z - y) v) volume z
        rw [hchg (0, 1), hchg (1, 0)]
      have hcont_n : Continuous (Kd ϱ d (un n)) := by
        rw [heq]; exact (hdir (0, 1) (by simp [Prod.norm_def])).neg.prodMk (hdir (1, 0) (by simp [Prod.norm_def]))
      exact ENNReal.continuous_ofReal.comp (hcont_n.norm.pow 2) |>.measurable
    have hfatou : ∫⁻ z : ℝ × ℝ, liminf (fun n : ℕ => ENNReal.ofReal (‖Kd ϱ d (un n) z‖ ^ 2)) atTop ≤
        liminf (fun n : ℕ => ∫⁻ z : ℝ × ℝ, ENNReal.ofReal (‖Kd ϱ d (un n) z‖ ^ 2)) atTop :=
      MeasureTheory.lintegral_liminf_le hmeas
    simp_rw [← hpt_lim] at hfatou
    refine hfatou.trans ?_
    refine liminf_le_of_frequently_le' (Eventually.of_forall fun n => ?_).frequently
    rw [← ofReal_integral_eq_lintegral_ofReal (hun_cz n).1 (Eventually.of_forall fun _ => sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (hun_cz n).2
  have hint_u : Integrable (fun z => ‖Kd ϱ d u z‖ ^ 2) volume := by
    refine ⟨(hKd_cont.norm.pow 2).aestronglyMeasurable, ?_⟩
    have hnn : ∀ z, ‖‖Kd ϱ d u z‖ ^ 2‖ₑ = ENNReal.ofReal (‖Kd ϱ d u z‖ ^ 2) := fun z =>
      Real.eNorm_eq_ofReal (sq_nonneg _)
    simp_rw [HasFiniteIntegral, hnn]
    exact lt_of_le_of_lt hlint_le ENNReal.ofReal_lt_top
  refine ⟨hint_u, ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC_pos.le (integral_nonneg fun _ => sq_nonneg _)),
    ofReal_integral_eq_lintegral_ofReal hint_u (Eventually.of_forall fun _ => sq_nonneg _)]
  exact hlint_le

/-- `Kd ϱ d` is divergence-free: `∂₁ (Kd ϱ d u).1 + ∂₂ (Kd ϱ d u).2 = 0` for bounded `C²` `u`. -/
lemma Kd_div_zero (ϱ : GevreyBump) {d B : ℝ} (hd : 0 < d) (_hB : 0 ≤ B) {u : ℝ × ℝ → ℝ}
    (hu : ContDiff ℝ 2 u) (hubd : ∀ i ≤ 2, ∀ z, ‖iteratedFDeriv ℝ i u z‖ ≤ B) (z : ℝ × ℝ) :
    partialX (fun w => (Kd ϱ d u w).1) z + partialY (fun w => (Kd ϱ d u w).2) z = 0 := by
  have hG_int : Integrable (Gcut ϱ d) volume := NearPot.Gcut_integrable ϱ hd
  have hu1 : ContDiff ℝ 1 u := hu.of_le (by norm_num)
  have hufd : ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
  have hKd_eq : Kd ϱ d u = fun q =>
      (-(∫ y : ℝ × ℝ, Gcut ϱ d y * partialY u (q - y)),
       ∫ y : ℝ × ℝ, Gcut ϱ d y * partialX u (q - y)) := funext fun q => by
    have h0 : ∀ w, |u w| ≤ B := fun w => by
      simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hubd 0 (Nat.zero_le _) w
    have h1 : ∀ w, ‖fderiv ℝ u w‖ ≤ B := fun w => by
      simpa [norm_iteratedFDeriv_one] using hubd 1 (by omega) w
    rw [NearPot.Kd_eq_integral_fderiv ϱ hd B hu1.continuous hufd.continuous h0 h1
      (fun w => (hu1.differentiable (by simp) w).hasFDerivAt) q]
    have hchg : ∀ v : ℝ × ℝ, ∫ z' : ℝ × ℝ, Gcut ϱ d (q - z') * fderiv ℝ u z' v =
        ∫ y : ℝ × ℝ, Gcut ϱ d y * fderiv ℝ u (q - y) v := fun v => by
      simpa only [sub_sub_cancel] using MeasureTheory.integral_sub_left_eq_self
        (fun y : ℝ × ℝ => Gcut ϱ d y * fderiv ℝ u (q - y) v) volume q
    rw [hchg (0, 1), hchg (1, 0)]; rfl
  -- Differentiate under the integral sign for both components!
  have hdiff_conv : ∀ {g : ℝ × ℝ → ℝ}, ContDiff ℝ 1 g →
      (∀ i ≤ 1, ∀ w, ‖iteratedFDeriv ℝ i g w‖ ≤ B) →
      ∀ v : ℝ × ℝ, fderiv ℝ (fun q => ∫ y : ℝ × ℝ, Gcut ϱ d y * g (q - y)) z v =
        ∫ y : ℝ × ℝ, Gcut ϱ d y * fderiv ℝ g (z - y) v := by
    intro g hg hgbd v
    have hg0 : ∀ w, |g w| ≤ B := fun w => by
      simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hgbd 0 (Nat.zero_le _) w
    have hg1 : ∀ w, ‖fderiv ℝ g w‖ ≤ B := fun w => by
      simpa [norm_iteratedFDeriv_one] using hgbd 1 le_rfl w
    have hfd_c : Continuous (fderiv ℝ g) := (hg.fderiv_right (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuous
    have hfd : HasFDerivAt (fun q : ℝ × ℝ => ∫ y : ℝ × ℝ, Gcut ϱ d y • g (q - y))
        (∫ y : ℝ × ℝ, Gcut ϱ d y • fderiv ℝ g (z - y)) z := by
      refine hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ) (E := ℝ)
        (F := fun q y => Gcut ϱ d y • g (q - y))
        (F' := fun q y => Gcut ϱ d y • fderiv ℝ g (q - y))
        (bound := fun y => |Gcut ϱ d y| * B) univ_mem ?_ ?_ ?_ ?_ (hG_int.norm.mul_const B) ?_
      · exact Eventually.of_forall fun q => hG_int.aestronglyMeasurable.smul
          (hg.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
      · refine (hG_int.norm.mul_const B).mono'
          (hG_int.aestronglyMeasurable.smul (hg.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
          (Eventually.of_forall fun y => by
            rw [norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left (hg0 _) (abs_nonneg _))
      · exact hG_int.aestronglyMeasurable.smul (hfd_c.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
      · exact Eventually.of_forall fun y q _ => by
          rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left (hg1 _) (abs_nonneg _)
      · exact Eventually.of_forall fun y q _ => by
          have hsub : HasFDerivAt (fun x : ℝ × ℝ => x - y) (ContinuousLinearMap.id ℝ (ℝ × ℝ)) q :=
            (hasFDerivAt_id q).sub_const y
          have hcomp := ((hg.differentiable (by simp) (q - y)).hasFDerivAt).comp q hsub
          rw [ContinuousLinearMap.comp_id] at hcomp
          exact hcomp.const_smul (Gcut ϱ d y)
    have hfd_int : Integrable (fun y : ℝ × ℝ => Gcut ϱ d y • fderiv ℝ g (z - y)) volume :=
      (hG_int.norm.mul_const B).mono'
        (hG_int.aestronglyMeasurable.smul (hfd_c.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
        (Eventually.of_forall fun y => by
          rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left (hg1 _) (abs_nonneg _))
    change fderiv ℝ (fun q => ∫ y : ℝ × ℝ, Gcut ϱ d y • g (q - y)) z v = _
    rw [hfd.fderiv]
    have hev := (ContinuousLinearMap.apply ℝ ℝ v).integral_comp_comm hfd_int
    simpa [smul_eq_mul] using hev.symm
  have h1 : partialX (fun w => (Kd ϱ d u w).1) z =
      -(∫ y : ℝ × ℝ, Gcut ϱ d y * partialX (partialY u) (z - y)) := by
    have heq1 : (fun w => (Kd ϱ d u w).1) = fun w => -(∫ y : ℝ × ℝ, Gcut ϱ d y * partialY u (w - y)) :=
      funext fun w => by rw [hKd_eq]
    rw [heq1]; unfold partialX
    rw [fderiv_fun_neg]
    change -(fderiv ℝ (fun x => ∫ y : ℝ × ℝ, Gcut ϱ d y * partialY u (x - y)) z (1, 0)) = _
    congr 1
    exact hdiff_conv (contDiff_partialY hu)
      (fun i hi w => (norm_iteratedFDeriv_partialY_le hi hu w).trans (hubd (i + 1) (by omega) w)) (1, 0)
  have h2 : partialY (fun w => (Kd ϱ d u w).2) z =
      ∫ y : ℝ × ℝ, Gcut ϱ d y * partialY (partialX u) (z - y) := by
    have heq2 : (fun w => (Kd ϱ d u w).2) = fun w => ∫ y : ℝ × ℝ, Gcut ϱ d y * partialX u (w - y) :=
      funext fun w => by rw [hKd_eq]
    rw [heq2]; unfold partialY
    exact hdiff_conv (contDiff_partialX hu)
      (fun i hi w => (norm_iteratedFDeriv_partialX_le hi hu w).trans (hubd (i + 1) (by omega) w)) (0, 1)
  rw [h1, h2, partialX_partialY_comm hu, neg_add_cancel]

/-- Commutation of `Dxy a b` with `Kd ϱ d` (for both components of `Kd ϱ d u`)! -/
lemma Dxy_Kd_commute (ϱ : GevreyBump) {d B : ℝ} (hd : 0 < d) (_hB : 0 ≤ B) :
    ∀ (a b : ℕ) {u : ℝ × ℝ → ℝ},
      ContDiff ℝ (a + b + 1 : ℕ) u →
      (∀ i ≤ a + b + 1, ∀ z, ‖iteratedFDeriv ℝ i u z‖ ≤ B) →
      Dxy a b (fun z => (Kd ϱ d u z).1) = (fun z => (Kd ϱ d (Dxy a b u) z).1) ∧
      Dxy a b (fun z => (Kd ϱ d u z).2) = (fun z => (Kd ϱ d (Dxy a b u) z).2) := by
  have hG_int : Integrable (Gcut ϱ d) volume := NearPot.Gcut_integrable ϱ hd
  -- 1-step commutation for `partialX` and `partialY` on `Kd ϱ d u`!
  have hstep : ∀ (v : ℝ × ℝ), ‖v‖ = 1 → ∀ {u : ℝ × ℝ → ℝ},
      ContDiff ℝ 2 u → (∀ i ≤ 2, ∀ z, ‖iteratedFDeriv ℝ i u z‖ ≤ B) →
      (fun z => fderiv ℝ (fun w => (Kd ϱ d u w).1) z v) =
        (fun z => (Kd ϱ d (fun w => fderiv ℝ u w v) z).1) ∧
      (fun z => fderiv ℝ (fun w => (Kd ϱ d u w).2) z v) =
        (fun z => (Kd ϱ d (fun w => fderiv ℝ u w v) z).2) := by
    intro v hv u hu hubd
    have hu1 : ContDiff ℝ 1 u := hu.of_le (by norm_num)
    have hufd : ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
    have hKd_u : Kd ϱ d u = fun q =>
        (-(∫ y : ℝ × ℝ, Gcut ϱ d y * partialY u (q - y)),
         ∫ y : ℝ × ℝ, Gcut ϱ d y * partialX u (q - y)) := funext fun q => by
      rw [NearPot.Kd_eq_integral_fderiv ϱ hd B hu1.continuous hufd.continuous
        (fun w => by simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hubd 0 (Nat.zero_le _) w)
        (fun w => by simpa [norm_iteratedFDeriv_one] using hubd 1 (by omega) w)
        (fun w => (hu1.differentiable (by simp) w).hasFDerivAt) q]
      have hchg : ∀ w0 : ℝ × ℝ, ∫ z' : ℝ × ℝ, Gcut ϱ d (q - z') * fderiv ℝ u z' w0 =
          ∫ y : ℝ × ℝ, Gcut ϱ d y * fderiv ℝ u (q - y) w0 := fun w0 => by
        simpa only [sub_sub_cancel] using MeasureTheory.integral_sub_left_eq_self
          (fun y : ℝ × ℝ => Gcut ϱ d y * fderiv ℝ u (q - y) w0) volume q
      rw [hchg (0, 1), hchg (1, 0)]; rfl
    let uv : ℝ × ℝ → ℝ := fun w => fderiv ℝ u w v
    have huv_cd : ContDiff ℝ 1 uv := (ContinuousLinearMap.apply ℝ ℝ v).contDiff.comp hufd
    have huv_bd : ∀ i ≤ 1, ∀ w, ‖iteratedFDeriv ℝ i uv w‖ ≤ B := by
      intro i hi w
      let L : ((ℝ × ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v
      have hL : ‖L‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun T => by
        rw [one_mul]; calc ‖T v‖ ≤ ‖T‖ * ‖v‖ := T.le_opNorm v
          _ = ‖T‖ := by rw [hv, mul_one]
      have hcomp := L.norm_iteratedFDeriv_comp_left (f := fderiv ℝ u) (hufd.contDiffAt (x := w))
        (show (i : WithTop ℕ∞) ≤ 1 by exact_mod_cast hi)
      calc ‖iteratedFDeriv ℝ i uv w‖ ≤ ‖L‖ * ‖iteratedFDeriv ℝ i (fderiv ℝ u) w‖ := hcomp
        _ ≤ 1 * ‖iteratedFDeriv ℝ (i + 1) u w‖ := by
            rw [norm_iteratedFDeriv_fderiv]; exact mul_le_mul_of_nonneg_right hL (norm_nonneg _)
        _ ≤ B := by rw [one_mul]; exact hubd (i + 1) (by omega) w
    have hKd_uv : Kd ϱ d uv = fun q =>
        (-(∫ y : ℝ × ℝ, Gcut ϱ d y * partialY uv (q - y)),
         ∫ y : ℝ × ℝ, Gcut ϱ d y * partialX uv (q - y)) := funext fun q => by
      have huvfd : Continuous (fderiv ℝ uv) := (huv_cd.fderiv_right (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuous
      rw [NearPot.Kd_eq_integral_fderiv ϱ hd B huv_cd.continuous huvfd
        (fun w => by simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using huv_bd 0 (Nat.zero_le _) w)
        (fun w => by simpa [norm_iteratedFDeriv_one] using huv_bd 1 le_rfl w)
        (fun w => (huv_cd.differentiable (by simp) w).hasFDerivAt) q]
      have hchg : ∀ w0 : ℝ × ℝ, ∫ z' : ℝ × ℝ, Gcut ϱ d (q - z') * fderiv ℝ uv z' w0 =
          ∫ y : ℝ × ℝ, Gcut ϱ d y * fderiv ℝ uv (q - y) w0 := fun w0 => by
        simpa only [sub_sub_cancel] using MeasureTheory.integral_sub_left_eq_self
          (fun y : ℝ × ℝ => Gcut ϱ d y * fderiv ℝ uv (q - y) w0) volume q
      rw [hchg (0, 1), hchg (1, 0)]; rfl
    have hdiff_conv : ∀ {g : ℝ × ℝ → ℝ}, ContDiff ℝ 1 g →
        (∀ i ≤ 1, ∀ w, ‖iteratedFDeriv ℝ i g w‖ ≤ B) →
        ∀ z : ℝ × ℝ, fderiv ℝ (fun q => ∫ y : ℝ × ℝ, Gcut ϱ d y * g (q - y)) z v =
          ∫ y : ℝ × ℝ, Gcut ϱ d y * fderiv ℝ g (z - y) v := by
      intro g hg hgbd z
      have hfd_c : Continuous (fderiv ℝ g) := (hg.fderiv_right (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuous
      have hg0 : ∀ w, |g w| ≤ B := fun w => by
        simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hgbd 0 (Nat.zero_le _) w
      have hg1 : ∀ w, ‖fderiv ℝ g w‖ ≤ B := fun w => by
        simpa [norm_iteratedFDeriv_one] using hgbd 1 le_rfl w
      have hfd : HasFDerivAt (fun q : ℝ × ℝ => ∫ y : ℝ × ℝ, Gcut ϱ d y • g (q - y))
          (∫ y : ℝ × ℝ, Gcut ϱ d y • fderiv ℝ g (z - y)) z := by
        refine hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ) (E := ℝ)
          (F := fun q y => Gcut ϱ d y • g (q - y))
          (F' := fun q y => Gcut ϱ d y • fderiv ℝ g (q - y))
          (bound := fun y => |Gcut ϱ d y| * B) univ_mem ?_ ?_ ?_ ?_ (hG_int.norm.mul_const B) ?_
        · exact Eventually.of_forall fun q => hG_int.aestronglyMeasurable.smul
            (hg.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
        · refine (hG_int.norm.mul_const B).mono'
            (hG_int.aestronglyMeasurable.smul (hg.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
            (Eventually.of_forall fun y => by
              rw [norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left (hg0 _) (abs_nonneg _))
        · exact hG_int.aestronglyMeasurable.smul (hfd_c.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
        · exact Eventually.of_forall fun y q _ => by
            rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left (hg1 _) (abs_nonneg _)
        · exact Eventually.of_forall fun y q _ => by
            have hcomp := ((hg.differentiable (by simp) (q - y)).hasFDerivAt).comp q ((hasFDerivAt_id q).sub_const y)
            rw [ContinuousLinearMap.comp_id] at hcomp
            exact hcomp.const_smul (Gcut ϱ d y)
      have hfd_int : Integrable (fun y : ℝ × ℝ => Gcut ϱ d y • fderiv ℝ g (z - y)) volume :=
        (hG_int.norm.mul_const B).mono'
          (hG_int.aestronglyMeasurable.smul (hfd_c.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
          (Eventually.of_forall fun y => by
            rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left (hg1 _) (abs_nonneg _))
      change fderiv ℝ (fun q => ∫ y : ℝ × ℝ, Gcut ϱ d y • g (q - y)) z v = _
      rw [hfd.fderiv]
      simpa [smul_eq_mul] using ((ContinuousLinearMap.apply ℝ ℝ v).integral_comp_comm hfd_int).symm
    have hsym_v : ∀ (w0 : ℝ × ℝ) (w : ℝ × ℝ), fderiv ℝ (fun q => fderiv ℝ u q w0) w v =
        fderiv ℝ uv w w0 := by
      intro w0 w
      have hsym := (hu.contDiffAt (x := w)).isSymmSndFDerivAt (by simp : minSmoothness ℝ 2 ≤ 2)
      have hd := (hufd.differentiable (by simp) w).hasFDerivAt
      have h1 : fderiv ℝ (fun q => fderiv ℝ u q w0) w v = fderiv ℝ (fderiv ℝ u) w v w0 := by
        have hc := (ContinuousLinearMap.apply ℝ ℝ w0).hasFDerivAt.comp w hd
        change fderiv ℝ ((ContinuousLinearMap.apply ℝ ℝ w0) ∘ fderiv ℝ u) w v = _
        rw [hc.fderiv]; rfl
      have h2 : fderiv ℝ uv w w0 = fderiv ℝ (fderiv ℝ u) w w0 v := by
        have hc := (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp w hd
        change fderiv ℝ ((ContinuousLinearMap.apply ℝ ℝ v) ∘ fderiv ℝ u) w w0 = _
        rw [hc.fderiv]; rfl
      rw [h1, h2]; exact hsym.eq v w0
    constructor
    · funext z
      rw [hKd_u, hKd_uv]
      dsimp only
      rw [fderiv_fun_neg]
      change -(fderiv ℝ (fun x => ∫ y : ℝ × ℝ, Gcut ϱ d y * partialY u (x - y)) z v) = _
      rw [hdiff_conv (contDiff_partialY hu)
          (fun i hi w => (norm_iteratedFDeriv_partialY_le hi hu w).trans (hubd (i + 1) (by omega) w)) z]
      congr 1; refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      dsimp only; congr 1; exact hsym_v (0, 1) (z - y)
    · funext z
      rw [hKd_u, hKd_uv]
      dsimp only
      rw [hdiff_conv (contDiff_partialX hu)
          (fun i hi w => (norm_iteratedFDeriv_partialX_le hi hu w).trans (hubd (i + 1) (by omega) w)) z]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      dsimp only; congr 1; exact hsym_v (1, 0) (z - y)
  intro a b
  induction b with
  | zero =>
    induction a with
    | zero => intro u _ _; exact ⟨rfl, rfl⟩
    | succ a iha =>
      intro u hu hubd
      obtain ⟨ih1, ih2⟩ := iha (hu.of_le (by exact_mod_cast (show a + 0 + 1 ≤ a + 1 + 0 + 1 by omega)))
        (fun i hi z => hubd i (by omega) z)
      simp only [Dxy_succ_zero, ih1, ih2]
      have hcd2 : ContDiff ℝ 2 (Dxy a 0 u) :=
        contDiff_Dxy a 0 2 (hu.of_le (by exact_mod_cast (show 2 + a + 0 ≤ a + 1 + 0 + 1 by omega)))
      have hbd2 : ∀ i ≤ 2, ∀ z, ‖iteratedFDeriv ℝ i (Dxy a 0 u) z‖ ≤ B := fun i hi z =>
        (norm_iteratedFDeriv_Dxy_le a 0 i
          (hu.of_le (by exact_mod_cast (show i + a + 0 ≤ a + 1 + 0 + 1 by omega))) z).trans
          (hubd (i + a + 0) (by omega) z)
      exact hstep (1, 0) (by simp [Prod.norm_def]) hcd2 hbd2
  | succ b ihb =>
    intro u hu hubd
    obtain ⟨ih1, ih2⟩ := ihb (hu.of_le (by exact_mod_cast (show a + b + 1 ≤ a + (b + 1) + 1 by omega)))
      (fun i hi z => hubd i (by omega) z)
    simp only [Dxy_succ_right, ih1, ih2]
    have hcd2 : ContDiff ℝ 2 (Dxy a b u) :=
      contDiff_Dxy a b 2 (hu.of_le (by exact_mod_cast (show 2 + a + b ≤ a + (b + 1) + 1 by omega)))
    have hbd2 : ∀ i ≤ 2, ∀ z, ‖iteratedFDeriv ℝ i (Dxy a b u) z‖ ≤ B := fun i hi z =>
      (norm_iteratedFDeriv_Dxy_le a b i
        (hu.of_le (by exact_mod_cast (show i + a + b ≤ a + (b + 1) + 1 by omega))) z).trans
        (hubd (i + a + b) (by omega) z)
    exact hstep (0, 1) (by simp [Prod.norm_def]) hcd2 hbd2

/-! ### Part 3: Mollifier `L²`, `H^m`, and `L² → C^n` bounds -/

/-- Normalized mollifier kernel `K_ε(y) = mollKer ϱ ε y / ∫ mollKer ϱ ε`. -/
def normMollKer (ϱ : GevreyBump) (ε : ℝ) (y : ℝ × ℝ) : ℝ :=
  (∫ w : ℝ × ℝ, SQG.FinishAux.mollKer ϱ ε w)⁻¹ * SQG.FinishAux.mollKer ϱ ε y

lemma normMollKer_nonneg (ϱ : GevreyBump) {ε : ℝ} (hε : 0 < ε) (y : ℝ × ℝ) :
    0 ≤ normMollKer ϱ ε y :=
  mul_nonneg (inv_nonneg.mpr (SQG.FinishAux.mollKer_integral_pos ϱ hε).le)
    (SQG.FinishAux.mollKer_nonneg ϱ ε y)

lemma normMollKer_integrable (ϱ : GevreyBump) {ε : ℝ} (hε : 0 < ε) :
    Integrable (normMollKer ϱ ε) volume :=
  (SQG.FinishAux.mollKer_integrable ϱ hε).const_mul _

lemma normMollKer_integral_eq_one (ϱ : GevreyBump) {ε : ℝ} (hε : 0 < ε) :
    ∫ y : ℝ × ℝ, normMollKer ϱ ε y = 1 := by
  unfold normMollKer
  rw [integral_const_mul, inv_mul_cancel₀ (SQG.FinishAux.mollKer_integral_pos ϱ hε).ne']

lemma mollifyAux_eq_conv_normMollKer (ϱ : GevreyBump) (ε : ℝ) (f : ℝ × ℝ → ℝ) (z : ℝ × ℝ) :
    SQG.FinishAux.mollifyAux ϱ ε f z = ∫ y : ℝ × ℝ, normMollKer ϱ ε y * f (z - y) := by
  unfold SQG.FinishAux.mollifyAux normMollKer
  rw [div_eq_inv_mul, ← integral_const_mul]
  congr 1; funext y; ring

/-- Jensen inequality for probability kernel `normMollKer ϱ ε`:
`(∫ K_ε(y) g(y))² ≤ ∫ K_ε(y) g(y)²` for bounded continuous `g`. -/
private lemma jensen_normMollKer_sq (ϱ : GevreyBump) {ε M : ℝ} (hε : 0 < ε) (_hM : 0 ≤ M)
    {g : ℝ × ℝ → ℝ} (hg_cont : Continuous g) (hg_bd : ∀ y, |g y| ≤ M) :
    (∫ y : ℝ × ℝ, normMollKer ϱ ε y * g y) ^ 2 ≤
      ∫ y : ℝ × ℝ, normMollKer ϱ ε y * (g y) ^ 2 := by
  have hK_int := normMollKer_integrable ϱ hε
  have hK_nn := normMollKer_nonneg ϱ hε
  have hK_one := normMollKer_integral_eq_one ϱ hε
  set m := ∫ y : ℝ × ℝ, normMollKer ϱ ε y * g y
  have hint1 : Integrable (fun y => normMollKer ϱ ε y * g y) volume :=
    (hK_int.norm.mul_const M).mono'
      (hK_int.aestronglyMeasurable.mul hg_cont.aestronglyMeasurable)
      (Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hg_bd y) (abs_nonneg _))
  have hint2 : Integrable (fun y => normMollKer ϱ ε y * (g y) ^ 2) volume :=
    (hK_int.norm.mul_const (M ^ 2)).mono'
      (hK_int.aestronglyMeasurable.mul (hg_cont.pow 2).aestronglyMeasurable)
      (Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (g y)), Real.norm_eq_abs]
        have hsq : (g y) ^ 2 ≤ M ^ 2 := by
          rw [← sq_abs (g y)]; exact pow_le_pow_left₀ (abs_nonneg _) (hg_bd y) 2
        exact mul_le_mul_of_nonneg_left hsq (abs_nonneg _))
  have hnn : 0 ≤ ∫ y : ℝ × ℝ, normMollKer ϱ ε y * (g y - m) ^ 2 :=
    integral_nonneg fun y => mul_nonneg (hK_nn y) (sq_nonneg _)
  have hexp : (fun y : ℝ × ℝ => normMollKer ϱ ε y * (g y - m) ^ 2) =
      fun y => (normMollKer ϱ ε y * (g y) ^ 2 - (2 * m) * (normMollKer ϱ ε y * g y)) +
        m ^ 2 * normMollKer ϱ ε y := funext fun y => by ring
  have hI1 : ∫ y : ℝ × ℝ, normMollKer ϱ ε y * (g y - m) ^ 2 =
      (∫ y : ℝ × ℝ, (normMollKer ϱ ε y * (g y) ^ 2 - (2 * m) * (normMollKer ϱ ε y * g y))) +
        ∫ y : ℝ × ℝ, m ^ 2 * normMollKer ϱ ε y := by
    rw [hexp]; exact integral_add (hint2.sub (hint1.const_mul (2 * m))) (hK_int.const_mul (m ^ 2))
  have hI2 : ∫ y : ℝ × ℝ, (normMollKer ϱ ε y * (g y) ^ 2 - (2 * m) * (normMollKer ϱ ε y * g y)) =
      (∫ y : ℝ × ℝ, normMollKer ϱ ε y * (g y) ^ 2) - (2 * m) * m := by
    rw [integral_sub hint2 (hint1.const_mul (2 * m)), integral_const_mul]
  have hI3 : ∫ y : ℝ × ℝ, m ^ 2 * normMollKer ϱ ε y = m ^ 2 := by
    rw [integral_const_mul, hK_one, mul_one]
  rw [hI1, hI2, hI3] at hnn
  nlinarith

/-- `mollifyAux ϱ ε` is an `L²(ℝ²)` contraction! -/
lemma mollifyAux_L2_le (ϱ : GevreyBump) {ε B : ℝ} (hε : 0 < ε) {f : ℝ × ℝ → ℝ}
    (hf_cont : Continuous f) (hf_bd : ∀ z, |f z| ≤ B)
    (hf_L2 : Integrable (fun z => (f z) ^ 2) volume) :
    Integrable (fun z => (SQG.FinishAux.mollifyAux ϱ ε f z) ^ 2) volume ∧
    ∫ z, (SQG.FinishAux.mollifyAux ϱ ε f z) ^ 2 ≤ ∫ z, (f z) ^ 2 := by
  have hK_int := normMollKer_integrable ϱ hε
  have hK_nn := normMollKer_nonneg ϱ hε
  have hK_one := normMollKer_integral_eq_one ϱ hε
  -- Pointwise Jensen / Cauchy–Schwarz: `(∫ K(y) f(z - y))² ≤ ∫ K(y) f(z - y)²`
  have hpt : ∀ z : ℝ × ℝ,
      (SQG.FinishAux.mollifyAux ϱ ε f z) ^ 2 ≤ ∫ y : ℝ × ℝ, normMollKer ϱ ε y * (f (z - y)) ^ 2 := by
    intro z
    rw [mollifyAux_eq_conv_normMollKer]
    exact jensen_normMollKer_sq ϱ hε (le_max_right B 0)
      (hf_cont.comp (continuous_const.sub continuous_id))
      (fun y => (hf_bd (z - y)).trans (le_max_left _ _))
  -- Fubini on `(z, y) ↦ normMollKer ϱ ε y * (f (z - y))²`
  have hprod_int : Integrable (Function.uncurry fun z y : ℝ × ℝ => normMollKer ϱ ε y * (f (z - y)) ^ 2)
      (volume.prod volume) := by
    have hmeas : AEStronglyMeasurable (Function.uncurry fun z y : ℝ × ℝ => normMollKer ϱ ε y * (f (z - y)) ^ 2)
        (volume.prod volume) :=
      ((hK_int.aestronglyMeasurable.comp_snd).mul
        (((hf_cont.comp (continuous_fst.sub continuous_snd)).pow 2).aestronglyMeasurable))
    refine (integrable_prod_iff' hmeas).mpr ⟨Eventually.of_forall fun y => ?_, ?_⟩
    · have htr : Integrable (fun z => (f (z - y)) ^ 2) volume :=
        hf_L2.comp_sub_right y
      exact htr.const_mul (normMollKer ϱ ε y)
    · have hnorm : (fun y : ℝ × ℝ => ∫ z : ℝ × ℝ, ‖normMollKer ϱ ε y * (f (z - y)) ^ 2‖) =
          fun y => normMollKer ϱ ε y * ∫ z : ℝ × ℝ, (f z) ^ 2 := funext fun y => by
        have habs : (fun z : ℝ × ℝ => ‖normMollKer ϱ ε y * (f (z - y)) ^ 2‖) =
            fun z => normMollKer ϱ ε y * (f (z - y)) ^ 2 := funext fun z => by
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hK_nn y) (sq_nonneg _))]
        rw [habs, integral_const_mul, MeasureTheory.integral_sub_right_eq_self (fun z => (f z) ^ 2) y]
      change Integrable (fun y : ℝ × ℝ => ∫ z : ℝ × ℝ, ‖normMollKer ϱ ε y * (f (z - y)) ^ 2‖) volume
      rw [hnorm]
      exact hK_int.mul_const _
  have hrhs_int : Integrable (fun z : ℝ × ℝ => ∫ y : ℝ × ℝ, normMollKer ϱ ε y * (f (z - y)) ^ 2) volume :=
    hprod_int.integral_prod_left
  have hrhs_eq : ∫ z : ℝ × ℝ, (∫ y : ℝ × ℝ, normMollKer ϱ ε y * (f (z - y)) ^ 2) = ∫ z, (f z) ^ 2 := by
    rw [MeasureTheory.integral_integral_swap hprod_int]
    have hinner : ∀ y : ℝ × ℝ, ∫ z : ℝ × ℝ, normMollKer ϱ ε y * (f (z - y)) ^ 2 =
        normMollKer ϱ ε y * ∫ z : ℝ × ℝ, (f z) ^ 2 := fun y => by
      rw [integral_const_mul, MeasureTheory.integral_sub_right_eq_self (fun z => (f z) ^ 2) y]
    simp_rw [hinner]
    rw [integral_mul_const, hK_one, one_mul]
  have hmoll_cont : Continuous (SQG.FinishAux.mollifyAux ϱ ε f) := by
    obtain ⟨_, _, hsm⟩ := SQG.FinishAux.mollifyAux_smooth_and_Linf_bounds ϱ
    exact (hsm hε (le_max_right B 0) hf_cont (fun z => (hf_bd z).trans (le_max_left _ _))).1.continuous
  have hlhs_int : Integrable (fun z => (SQG.FinishAux.mollifyAux ϱ ε f z) ^ 2) volume :=
    hrhs_int.mono' (hmoll_cont.pow 2).aestronglyMeasurable
      (Eventually.of_forall fun z => by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hpt z)
  exact ⟨hlhs_int, (integral_mono hlhs_int hrhs_int hpt).trans_eq hrhs_eq⟩

/-- `L²` approximation rate of `mollifyAux ϱ ε`:
`∫ (J_ε f - f)² ≤ (2 ε)² * ∫ ‖∇f‖²` for `C¹` bounded `f` with `∇f ∈ L²`. -/
lemma mollifyAux_sub_self_L2_le (ϱ : GevreyBump) {ε B : ℝ} (hε : 0 < ε) (hB : 0 ≤ B)
    {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    (hf_bd : ∀ i ≤ 1, ∀ z, ‖iteratedFDeriv ℝ i f z‖ ≤ B)
    (hf'_L2 : Integrable (fun z => ‖fderiv ℝ f z‖ ^ 2) volume) :
    Integrable (fun z => (SQG.FinishAux.mollifyAux ϱ ε f z - f z) ^ 2) volume ∧
    ∫ z, (SQG.FinishAux.mollifyAux ϱ ε f z - f z) ^ 2 ≤
      (2 * ε) ^ 2 * ∫ z, ‖fderiv ℝ f z‖ ^ 2 := by
  have hK_int := normMollKer_integrable ϱ hε
  have hK_nn := normMollKer_nonneg ϱ hε
  have hK_one := normMollKer_integral_eq_one ϱ hε
  have hf_cont : Continuous f := hf.continuous
  have hfd_cont : Continuous (fderiv ℝ f) := (hf.fderiv_right (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuous
  have hf0 : ∀ z, |f z| ≤ B := fun z => by
    simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hf_bd 0 (Nat.zero_le _) z
  have hf1 : ∀ z, ‖fderiv ℝ f z‖ ≤ B := fun z => by
    simpa [norm_iteratedFDeriv_one] using hf_bd 1 le_rfl z
  -- For `y ∈ supp(K_ε)` (`‖y‖ ≤ ε`), by 1D FTC `|f(z - y) - f(z)|² ≤ ε² * ∫_0^1 ‖∇f(z - s y)‖² ds`!
  have hdiff_pt : ∀ z y : ℝ × ℝ, ‖y‖ ≤ ε →
      (f (z - y) - f z) ^ 2 ≤ ε ^ 2 * ∫ s in (0 : ℝ)..1, ‖fderiv ℝ f (z - s • y)‖ ^ 2 := by
    intro z y hy
    have hftc : f (z - y) - f z = ∫ s in (0 : ℝ)..1, fderiv ℝ f (z - s • y) (-y) := by
      have hd : ∀ s ∈ uIcc (0 : ℝ) 1,
          HasDerivAt (fun τ : ℝ => f (z - τ • y)) (fderiv ℝ f (z - s • y) (-y)) s := fun s _ => by
        have hlin : HasDerivAt (fun τ : ℝ => z - τ • y) (-y) s := by
          have := ((hasDerivAt_id' s).smul_const y).const_sub z
          simpa using this
        exact ((hf.differentiable (by simp) (z - s • y)).hasFDerivAt).comp_hasDerivAt s hlin
      have hint : IntervalIntegrable (fun s : ℝ => fderiv ℝ f (z - s • y) (-y)) volume 0 1 :=
        ((ContinuousLinearMap.apply ℝ ℝ (-y)).continuous.comp
          (hfd_cont.comp (continuous_const.sub (continuous_id.smul continuous_const)))).intervalIntegrable 0 1
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint
      simpa using h.symm
    have hcs_1d : (∫ s in (0 : ℝ)..1, ‖fderiv ℝ f (z - s • y)‖) ^ 2 ≤
        ∫ s in (0 : ℝ)..1, ‖fderiv ℝ f (z - s • y)‖ ^ 2 := by
      set g : ℝ → ℝ := fun s => ‖fderiv ℝ f (z - s • y)‖
      have hg_c : Continuous g := (hfd_cont.comp (continuous_const.sub (continuous_id.smul continuous_const))).norm
      set m := ∫ s in (0 : ℝ)..1, g s
      have hnn : 0 ≤ ∫ s in (0 : ℝ)..1, (g s - m) ^ 2 :=
        intervalIntegral.integral_nonneg zero_le_one fun s _ => sq_nonneg _
      have hexp : (fun s => (g s - m) ^ 2) = fun s => ((g s) ^ 2 - (2 * m) * g s) + m ^ 2 :=
        funext fun s => by ring
      have h1 : IntervalIntegrable (fun s => (g s) ^ 2) volume 0 1 := (hg_c.pow 2).intervalIntegrable 0 1
      have h2 : IntervalIntegrable (fun s => (2 * m) * g s) volume 0 1 := (hg_c.const_mul _).intervalIntegrable 0 1
      rw [hexp, intervalIntegral.integral_add (h1.sub h2) intervalIntegrable_const,
        intervalIntegral.integral_sub h1 h2,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const, sub_zero, one_smul] at hnn
      dsimp only [m] at hnn ⊢; nlinarith
    have hnorm_le : |f (z - y) - f z| ≤ ε * ∫ s in (0 : ℝ)..1, ‖fderiv ℝ f (z - s • y)‖ := by
      rw [hftc, ← Real.norm_eq_abs]
      calc ‖∫ s in (0 : ℝ)..1, fderiv ℝ f (z - s • y) (-y)‖
          ≤ ∫ s in (0 : ℝ)..1, ‖fderiv ℝ f (z - s • y) (-y)‖ :=
            intervalIntegral.norm_integral_le_integral_norm zero_le_one
        _ ≤ ∫ s in (0 : ℝ)..1, ε * ‖fderiv ℝ f (z - s • y)‖ := by
            refine intervalIntegral.integral_mono_on zero_le_one
              (((ContinuousLinearMap.apply ℝ ℝ (-y)).continuous.comp
                (hfd_cont.comp (continuous_const.sub (continuous_id.smul continuous_const)))).norm.intervalIntegrable 0 1)
              (((hfd_cont.comp (continuous_const.sub (continuous_id.smul continuous_const))).norm.const_mul ε).intervalIntegrable 0 1)
              fun s _ => ?_
            calc ‖fderiv ℝ f (z - s • y) (-y)‖ ≤ ‖fderiv ℝ f (z - s • y)‖ * ‖-y‖ :=
                  (fderiv ℝ f (z - s • y)).le_opNorm (-y)
              _ = ‖fderiv ℝ f (z - s • y)‖ * ‖y‖ := by rw [norm_neg]
              _ ≤ ‖fderiv ℝ f (z - s • y)‖ * ε := mul_le_mul_of_nonneg_left hy (norm_nonneg _)
              _ = ε * ‖fderiv ℝ f (z - s • y)‖ := mul_comm _ _
        _ = ε * ∫ s in (0 : ℝ)..1, ‖fderiv ℝ f (z - s • y)‖ := intervalIntegral.integral_const_mul _ _
    calc (f (z - y) - f z) ^ 2 = |f (z - y) - f z| ^ 2 := (sq_abs _).symm
      _ ≤ (ε * ∫ s in (0 : ℝ)..1, ‖fderiv ℝ f (z - s • y)‖) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) hnorm_le 2
      _ = ε ^ 2 * (∫ s in (0 : ℝ)..1, ‖fderiv ℝ f (z - s • y)‖) ^ 2 := mul_pow _ _ 2
      _ ≤ ε ^ 2 * ∫ s in (0 : ℝ)..1, ‖fderiv ℝ f (z - s • y)‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hcs_1d (sq_nonneg _)
  -- Jensen in `y` + Fubini in `(z, y)` and `(z, s)`!
  have hpt_z : ∀ z : ℝ × ℝ,
      (SQG.FinishAux.mollifyAux ϱ ε f z - f z) ^ 2 ≤
        ε ^ 2 * ∫ y : ℝ × ℝ, normMollKer ϱ ε y * ∫ s in (0 : ℝ)..1, ‖fderiv ℝ f (z - s • y)‖ ^ 2 := by
    intro z
    have hdiff_eq : SQG.FinishAux.mollifyAux ϱ ε f z - f z =
        ∫ y : ℝ × ℝ, normMollKer ϱ ε y * (f (z - y) - f z) := by
      rw [mollifyAux_eq_conv_normMollKer]
      have h1 : Integrable (fun y => normMollKer ϱ ε y * f (z - y)) volume :=
        (hK_int.norm.mul_const B).mono'
          (hK_int.aestronglyMeasurable.mul (hf_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
          (Eventually.of_forall fun y => by
            rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left (hf0 _) (abs_nonneg _))
      have h2 : Integrable (fun y => normMollKer ϱ ε y * f z) volume := hK_int.mul_const _
      have heq : (fun y : ℝ × ℝ => normMollKer ϱ ε y * (f (z - y) - f z)) =
          fun y => normMollKer ϱ ε y * f (z - y) - normMollKer ϱ ε y * f z := funext fun y => by ring
      rw [heq, integral_sub h1 h2, integral_mul_const, hK_one, one_mul]
    rw [hdiff_eq]
    -- Apply Jensen `(∫ K(y) g(y))² ≤ ∫ K(y) g(y)²` to `g(y) = f(z - y) - f(z)`!
    have hjen : (∫ y : ℝ × ℝ, normMollKer ϱ ε y * (f (z - y) - f z)) ^ 2 ≤
        ∫ y : ℝ × ℝ, normMollKer ϱ ε y * (f (z - y) - f z) ^ 2 :=
      jensen_normMollKer_sq ϱ (M := 2 * B) hε (by linarith)
        ((hf_cont.comp (continuous_const.sub continuous_id)).sub continuous_const)
        (fun y => (abs_sub _ _).trans (by linarith [hf0 (z - y), hf0 z]))
    refine hjen.trans ?_
    rw [← integral_const_mul]
    have hint_lhs : Integrable (fun y => normMollKer ϱ ε y * (f (z - y) - f z) ^ 2) volume :=
      (hK_int.norm.mul_const ((2 * B) ^ 2)).mono'
        (hK_int.aestronglyMeasurable.mul
          (((hf_cont.comp (continuous_const.sub continuous_id)).sub continuous_const).pow 2).aestronglyMeasurable)
        (Eventually.of_forall fun y => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (f (z - y) - f z)), Real.norm_eq_abs]
          have hsq : (f (z - y) - f z) ^ 2 ≤ (2 * B) ^ 2 := by
            rw [← sq_abs (f (z - y) - f z)]
            exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (by linarith [hf0 (z - y), hf0 z])) 2
          exact mul_le_mul_of_nonneg_left hsq (abs_nonneg _))
    have hint_s_cont : Continuous (fun y : ℝ × ℝ => ∫ s in (0 : ℝ)..1, ‖fderiv ℝ f (z - s • y)‖ ^ 2) := by
      have h1 : Continuous (fun y : ℝ × ℝ => ∫ s in Ioc (0 : ℝ) 1, ‖fderiv ℝ f (z - s • y)‖ ^ 2) := by
        refine continuous_of_dominated (bound := fun _ => B ^ 2) ?_ ?_ (integrable_const _) ?_
        · intro y
          exact ((hfd_cont.comp (continuous_const.sub (continuous_id.smul continuous_const))).norm.pow 2).aestronglyMeasurable
        · intro y; refine Eventually.of_forall fun s => ?_
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖fderiv ℝ f (z - s • y)‖)]
          exact pow_le_pow_left₀ (norm_nonneg _) (hf1 _) 2
        · refine Eventually.of_forall fun s => ?_
          have hmap : Continuous (fun y : ℝ × ℝ => z - s • y) :=
            continuous_const.sub (continuous_id.const_smul s)
          exact ((hfd_cont.comp hmap).norm).pow 2
      simpa only [intervalIntegral.integral_of_le zero_le_one] using h1
    have hint_rhs : Integrable (fun y => ε ^ 2 * (normMollKer ϱ ε y * ∫ s in (0 : ℝ)..1, ‖fderiv ℝ f (z - s • y)‖ ^ 2)) volume :=
      (hK_int.norm.mul_const (ε ^ 2 * B ^ 2)).mono'
        (continuous_const.aestronglyMeasurable.mul (hK_int.aestronglyMeasurable.mul hint_s_cont.aestronglyMeasurable))
        (Eventually.of_forall fun y => by
          have hI_nn : 0 ≤ ∫ s in (0 : ℝ)..1, ‖fderiv ℝ f (z - s • y)‖ ^ 2 :=
            intervalIntegral.integral_nonneg zero_le_one fun _ _ => sq_nonneg _
          have hI_le : ∫ s in (0 : ℝ)..1, ‖fderiv ℝ f (z - s • y)‖ ^ 2 ≤ B ^ 2 := by
            calc ∫ s in (0 : ℝ)..1, ‖fderiv ℝ f (z - s • y)‖ ^ 2
                ≤ ∫ _ in (0 : ℝ)..1, B ^ 2 := intervalIntegral.integral_mono_on zero_le_one
                  (((hfd_cont.comp (continuous_const.sub (continuous_id.smul continuous_const))).norm.pow 2).intervalIntegrable 0 1)
                  intervalIntegrable_const fun s _ => pow_le_pow_left₀ (norm_nonneg _) (hf1 _) 2
              _ = B ^ 2 := by simp
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (mul_nonneg (hK_nn y) hI_nn)), Real.norm_eq_abs]
          calc ε ^ 2 * (normMollKer ϱ ε y * ∫ s in (0 : ℝ)..1, ‖fderiv ℝ f (z - s • y)‖ ^ 2)
              ≤ ε ^ 2 * (normMollKer ϱ ε y * B ^ 2) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hI_le (hK_nn y)) (sq_nonneg _)
            _ = |normMollKer ϱ ε y| * (ε ^ 2 * B ^ 2) := by rw [abs_of_nonneg (hK_nn y)]; ring)
    refine integral_mono hint_lhs hint_rhs fun y => ?_
    by_cases hy : ‖y‖ ≤ ε
    · calc normMollKer ϱ ε y * (f (z - y) - f z) ^ 2
          ≤ normMollKer ϱ ε y * (ε ^ 2 * ∫ s in (0 : ℝ)..1, ‖fderiv ℝ f (z - s • y)‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (hdiff_pt z y hy) (hK_nn y)
        _ = ε ^ 2 * (normMollKer ϱ ε y * ∫ s in (0 : ℝ)..1, ‖fderiv ℝ f (z - s • y)‖ ^ 2) := by ring
    · push Not at hy
      have hge : ε ≤ |y.1| ∨ ε ≤ |y.2| := by
        rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, lt_max_iff] at hy
        exact hy.imp le_of_lt le_of_lt
      have hk0 : normMollKer ϱ ε y = 0 := by
        simp [normMollKer, SQG.FinishAux.mollKer_eq_zero_of_abs_ge ϱ hε hge]
      simp [hk0]
  -- Integrate `hpt_z` over `z` via Fubini (`volume` on `ℝ²` × `volume.restrict (Ioc 0 1)` × `volume` on `ℝ²`)!
  let μs : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)
  have htriple : Integrable (fun p : (ℝ × ℝ) × ((ℝ × ℝ) × ℝ) =>
      normMollKer ϱ ε p.2.1 * ‖fderiv ℝ f (p.1 - p.2.2 • p.2.1)‖ ^ 2)
      (volume.prod (volume.prod μs)) := by
    have hmeas : AEStronglyMeasurable (fun p : (ℝ × ℝ) × ((ℝ × ℝ) × ℝ) =>
        normMollKer ϱ ε p.2.1 * ‖fderiv ℝ f (p.1 - p.2.2 • p.2.1)‖ ^ 2)
        (volume.prod (volume.prod μs)) :=
      (((hK_int.aestronglyMeasurable.comp_fst).comp_snd).mul
        (((hfd_cont.comp (continuous_fst.sub ((continuous_snd.comp continuous_snd).smul
          (continuous_fst.comp continuous_snd)))).norm.pow 2).aestronglyMeasurable))
    refine (integrable_prod_iff' hmeas).mpr ⟨Eventually.of_forall fun ys => ?_, ?_⟩
    · exact (hf'_L2.comp_sub_right (ys.2 • ys.1)).const_mul (normMollKer ϱ ε ys.1)
    · have hnorm : ∀ ys : (ℝ × ℝ) × ℝ,
          ∫ z : ℝ × ℝ, ‖normMollKer ϱ ε ys.1 * ‖fderiv ℝ f (z - ys.2 • ys.1)‖ ^ 2‖ =
            normMollKer ϱ ε ys.1 * ∫ z : ℝ × ℝ, ‖fderiv ℝ f z‖ ^ 2 := fun ys => by
        have habs : (fun z : ℝ × ℝ => ‖normMollKer ϱ ε ys.1 * ‖fderiv ℝ f (z - ys.2 • ys.1)‖ ^ 2‖) =
            fun z => normMollKer ϱ ε ys.1 * ‖fderiv ℝ f (z - ys.2 • ys.1)‖ ^ 2 := funext fun z => by
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hK_nn ys.1) (sq_nonneg _))]
        rw [habs, integral_const_mul, MeasureTheory.integral_sub_right_eq_self (fun z => ‖fderiv ℝ f z‖ ^ 2) (ys.2 • ys.1)]
      simp_rw [hnorm]
      have hμs_fin : IsFiniteMeasure μs := ⟨by simp [μs, Real.volume_Ioc]⟩
      exact (Integrable.mul_prod (hK_int.mul_const (∫ z : ℝ × ℝ, ‖fderiv ℝ f z‖ ^ 2)) (integrable_const (1 : ℝ))).congr
        (Eventually.of_forall fun _ => by simp)
  have hrhs_int : Integrable (fun z : ℝ × ℝ =>
      ∫ y : ℝ × ℝ, normMollKer ϱ ε y * ∫ s in (0 : ℝ)..1, ‖fderiv ℝ f (z - s • y)‖ ^ 2) volume := by
    have h1 := htriple.integral_prod_left
    refine h1.congr (Eventually.of_forall fun z => ?_)
    have h2 : Integrable (fun ys : (ℝ × ℝ) × ℝ => normMollKer ϱ ε ys.1 * ‖fderiv ℝ f (z - ys.2 • ys.1)‖ ^ 2)
        (volume.prod μs) := by
      have hμs_fin : IsFiniteMeasure μs := ⟨by simp [μs, Real.volume_Ioc]⟩
      refine (Integrable.mul_prod (hK_int.norm.mul_const (B ^ 2)) (integrable_const (1 : ℝ))).mono' ?_ ?_
      · exact (hK_int.aestronglyMeasurable.comp_fst).mul
          (((hfd_cont.comp (continuous_const.sub (continuous_snd.smul continuous_fst))).norm.pow 2).aestronglyMeasurable)
      · exact Eventually.of_forall fun ys => by
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hK_nn ys.1) (sq_nonneg _)), Real.norm_eq_abs,
            abs_of_nonneg (hK_nn ys.1), mul_one]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hf1 _) 2) (hK_nn ys.1)
    dsimp only
    rw [MeasureTheory.integral_prod _ h2]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only
    rw [integral_const_mul, ← intervalIntegral.integral_of_le zero_le_one]
  have hrhs_eq : ∫ z : ℝ × ℝ, (∫ y : ℝ × ℝ, normMollKer ϱ ε y * ∫ s in (0 : ℝ)..1, ‖fderiv ℝ f (z - s • y)‖ ^ 2) =
      ∫ z, ‖fderiv ℝ f z‖ ^ 2 := by
    have h1 : ∀ z : ℝ × ℝ,
        (∫ y : ℝ × ℝ, normMollKer ϱ ε y * ∫ s in (0 : ℝ)..1, ‖fderiv ℝ f (z - s • y)‖ ^ 2) =
          ∫ ys : (ℝ × ℝ) × ℝ, normMollKer ϱ ε ys.1 * ‖fderiv ℝ f (z - ys.2 • ys.1)‖ ^ 2 ∂(volume.prod μs) := by
      intro z
      have h2 : Integrable (fun ys : (ℝ × ℝ) × ℝ => normMollKer ϱ ε ys.1 * ‖fderiv ℝ f (z - ys.2 • ys.1)‖ ^ 2)
          (volume.prod μs) := by
        have hμs_fin : IsFiniteMeasure μs := ⟨by simp [μs, Real.volume_Ioc]⟩
        refine (Integrable.mul_prod (hK_int.norm.mul_const (B ^ 2)) (integrable_const (1 : ℝ))).mono' ?_ ?_
        · exact (hK_int.aestronglyMeasurable.comp_fst).mul
            (((hfd_cont.comp (continuous_const.sub (continuous_snd.smul continuous_fst))).norm.pow 2).aestronglyMeasurable)
        · exact Eventually.of_forall fun ys => by
            rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hK_nn ys.1) (sq_nonneg _)), Real.norm_eq_abs,
              abs_of_nonneg (hK_nn ys.1), mul_one]
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hf1 _) 2) (hK_nn ys.1)
      rw [MeasureTheory.integral_prod _ h2]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      dsimp only
      rw [integral_const_mul, ← intervalIntegral.integral_of_le zero_le_one]
    simp_rw [h1]
    rw [MeasureTheory.integral_integral_swap htriple]
    have hinner : ∀ ys : (ℝ × ℝ) × ℝ,
        ∫ z : ℝ × ℝ, normMollKer ϱ ε ys.1 * ‖fderiv ℝ f (z - ys.2 • ys.1)‖ ^ 2 =
          normMollKer ϱ ε ys.1 * ∫ z : ℝ × ℝ, ‖fderiv ℝ f z‖ ^ 2 := fun ys => by
      rw [integral_const_mul, MeasureTheory.integral_sub_right_eq_self (fun z => ‖fderiv ℝ f z‖ ^ 2) (ys.2 • ys.1)]
    simp_rw [hinner]
    have hμs_fin : IsFiniteMeasure μs := ⟨by simp [μs, Real.volume_Ioc]⟩
    have hmul1 : (fun ys : (ℝ × ℝ) × ℝ => normMollKer ϱ ε ys.1 * ∫ z, ‖fderiv ℝ f z‖ ^ 2) =
        fun ys => (normMollKer ϱ ε ys.1 * ∫ z, ‖fderiv ℝ f z‖ ^ 2) * (1 : ℝ) := funext fun _ => (mul_one _).symm
    rw [hmul1, MeasureTheory.integral_prod_mul (μ := (volume : Measure (ℝ × ℝ))) (ν := μs)
      (fun y : ℝ × ℝ => normMollKer ϱ ε y * ∫ z, ‖fderiv ℝ f z‖ ^ 2) (fun _ : ℝ => (1 : ℝ)),
      integral_mul_const, hK_one, one_mul, integral_const, smul_eq_mul, mul_one]
    simp [μs, Measure.real_def, Real.volume_Ioc]
  have hmoll_cont : Continuous (SQG.FinishAux.mollifyAux ϱ ε f) := by
    obtain ⟨_, _, hsm⟩ := SQG.FinishAux.mollifyAux_smooth_and_Linf_bounds ϱ
    exact (hsm hε hB hf_cont hf0).1.continuous
  have hlhs_int : Integrable (fun z => (SQG.FinishAux.mollifyAux ϱ ε f z - f z) ^ 2) volume :=
    (hrhs_int.const_mul (ε ^ 2)).mono' ((hmoll_cont.sub hf_cont).pow 2).aestronglyMeasurable
      (Eventually.of_forall fun z => by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hpt_z z)
  refine ⟨hlhs_int, ?_⟩
  calc ∫ z, (SQG.FinishAux.mollifyAux ϱ ε f z - f z) ^ 2
      ≤ ∫ z, ε ^ 2 * ∫ y : ℝ × ℝ, normMollKer ϱ ε y * ∫ s in (0 : ℝ)..1, ‖fderiv ℝ f (z - s • y)‖ ^ 2 :=
        integral_mono hlhs_int (hrhs_int.const_mul (ε ^ 2)) hpt_z
    _ = ε ^ 2 * ∫ z, ‖fderiv ℝ f z‖ ^ 2 := by rw [integral_const_mul, hrhs_eq]
    _ ≤ (2 * ε) ^ 2 * ∫ z, ‖fderiv ℝ f z‖ ^ 2 := by
        have hnn : 0 ≤ ∫ z, ‖fderiv ℝ f z‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
        nlinarith [sq_nonneg ε]

/-- `mollifyAux ϱ ε` commutes with `Dxy a b`. -/
lemma Dxy_mollifyAux_commute (ϱ : GevreyBump) {ε B : ℝ} (hε : 0 < ε) (_hB : 0 ≤ B) :
    ∀ (a b : ℕ) {f : ℝ × ℝ → ℝ},
      ContDiff ℝ (a + b : ℕ) f →
      (∀ i ≤ a + b, ∀ z, ‖iteratedFDeriv ℝ i f z‖ ≤ B) →
      Dxy a b (SQG.FinishAux.mollifyAux ϱ ε f) = SQG.FinishAux.mollifyAux ϱ ε (Dxy a b f) := by
  have hK_int := normMollKer_integrable ϱ hε
  have hstep : ∀ (v : ℝ × ℝ), ‖v‖ = 1 → ∀ {g : ℝ × ℝ → ℝ},
      ContDiff ℝ 1 g → (∀ i ≤ 1, ∀ z, ‖iteratedFDeriv ℝ i g z‖ ≤ B) →
      (fun z => fderiv ℝ (SQG.FinishAux.mollifyAux ϱ ε g) z v) =
        SQG.FinishAux.mollifyAux ϱ ε (fun w => fderiv ℝ g w v) := by
    intro v _ g hg hgbd
    have hfd_c : Continuous (fderiv ℝ g) := (hg.fderiv_right (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuous
    have hg0 : ∀ w, |g w| ≤ B := fun w => by
      simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hgbd 0 (Nat.zero_le _) w
    have hg1 : ∀ w, ‖fderiv ℝ g w‖ ≤ B := fun w => by
      simpa [norm_iteratedFDeriv_one] using hgbd 1 le_rfl w
    funext z
    have hfun : SQG.FinishAux.mollifyAux ϱ ε g = fun q => ∫ y : ℝ × ℝ, normMollKer ϱ ε y • g (q - y) :=
      funext fun q => by simpa [smul_eq_mul] using mollifyAux_eq_conv_normMollKer ϱ ε g q
    rw [hfun, mollifyAux_eq_conv_normMollKer]
    have hfd : HasFDerivAt (fun q : ℝ × ℝ => ∫ y : ℝ × ℝ, normMollKer ϱ ε y • g (q - y))
        (∫ y : ℝ × ℝ, normMollKer ϱ ε y • fderiv ℝ g (z - y)) z := by
      refine hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ) (E := ℝ)
        (F := fun q y => normMollKer ϱ ε y • g (q - y))
        (F' := fun q y => normMollKer ϱ ε y • fderiv ℝ g (q - y))
        (bound := fun y => |normMollKer ϱ ε y| * B) univ_mem ?_ ?_ ?_ ?_ (hK_int.norm.mul_const B) ?_
      · exact Eventually.of_forall fun q => hK_int.aestronglyMeasurable.smul
          (hg.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
      · refine (hK_int.norm.mul_const B).mono'
          (hK_int.aestronglyMeasurable.smul (hg.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
          (Eventually.of_forall fun y => by
            rw [norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left (hg0 _) (abs_nonneg _))
      · exact hK_int.aestronglyMeasurable.smul (hfd_c.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
      · exact Eventually.of_forall fun y q _ => by
          rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left (hg1 _) (abs_nonneg _)
      · exact Eventually.of_forall fun y q _ => by
          have hcomp := ((hg.differentiable (by simp) (q - y)).hasFDerivAt).comp q ((hasFDerivAt_id q).sub_const y)
          rw [ContinuousLinearMap.comp_id] at hcomp
          exact hcomp.const_smul (normMollKer ϱ ε y)
    have hfd_int : Integrable (fun y : ℝ × ℝ => normMollKer ϱ ε y • fderiv ℝ g (z - y)) volume :=
      (hK_int.norm.mul_const B).mono'
        (hK_int.aestronglyMeasurable.smul (hfd_c.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
        (Eventually.of_forall fun y => by
          rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left (hg1 _) (abs_nonneg _))
    rw [hfd.fderiv]
    simpa [smul_eq_mul] using ((ContinuousLinearMap.apply ℝ ℝ v).integral_comp_comm hfd_int).symm
  intro a b
  induction b with
  | zero =>
    induction a with
    | zero => intro f _ _; rfl
    | succ a iha =>
      intro f hf hfbd
      rw [Dxy_succ_zero, Dxy_succ_zero, iha (hf.of_le (by exact_mod_cast (show a + 0 ≤ a + 1 + 0 by omega)))
        (fun i hi z => hfbd i (by omega) z)]
      have hcd1 : ContDiff ℝ 1 (Dxy a 0 f) :=
        contDiff_Dxy a 0 1 (hf.of_le (by exact_mod_cast (show 1 + a + 0 ≤ a + 1 + 0 by omega)))
      have hbd1 : ∀ i ≤ 1, ∀ z, ‖iteratedFDeriv ℝ i (Dxy a 0 f) z‖ ≤ B := fun i hi z =>
        (norm_iteratedFDeriv_Dxy_le a 0 i
          (hf.of_le (by exact_mod_cast (show i + a + 0 ≤ a + 1 + 0 by omega))) z).trans
          (hfbd (i + a + 0) (by omega) z)
      exact hstep (1, 0) (by simp [Prod.norm_def]) hcd1 hbd1
  | succ b ihb =>
    intro f hf hfbd
    rw [Dxy_succ_right, Dxy_succ_right, ihb (hf.of_le (by exact_mod_cast (show a + b ≤ a + (b + 1) by omega)))
      (fun i hi z => hfbd i (by omega) z)]
    have hcd1 : ContDiff ℝ 1 (Dxy a b f) :=
      contDiff_Dxy a b 1 (hf.of_le (by exact_mod_cast (show 1 + a + b ≤ a + (b + 1) by omega)))
    have hbd1 : ∀ i ≤ 1, ∀ z, ‖iteratedFDeriv ℝ i (Dxy a b f) z‖ ≤ B := fun i hi z =>
      (norm_iteratedFDeriv_Dxy_le a b i
        (hf.of_le (by exact_mod_cast (show i + a + b ≤ a + (b + 1) by omega))) z).trans
        (hfbd (i + a + b) (by omega) z)
    exact hstep (0, 1) (by simp [Prod.norm_def]) hcd1 hbd1

/-- `L² → C^n` smoothing bound for `mollifyAux ϱ ε` at fixed `ε > 0`:
`‖iteratedFDeriv ℝ n (mollifyAux ϱ ε f) z‖ ≤ C(ϱ, n, ε) * √(∫ f²)`! -/
lemma mollifyAux_L2_to_Cm (ϱ : GevreyBump) {ε : ℝ} (hε : 0 < ε) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {B : ℝ} {f : ℝ × ℝ → ℝ}, Continuous f → (∀ z, |f z| ≤ B) →
      Integrable (fun z => (f z) ^ 2) volume →
      ContDiff ℝ ∞ (SQG.FinishAux.mollifyAux ϱ ε f) ∧
      ∀ k ≤ n, ∀ z : ℝ × ℝ,
        ‖iteratedFDeriv ℝ k (SQG.FinishAux.mollifyAux ϱ ε f) z‖ ≤ C * √(∫ w, (f w) ^ 2) := by
  let Kε : ℝ × ℝ → ℝ := normMollKer ϱ ε
  have hK_sm : ContDiff ℝ ∞ Kε := contDiff_const.mul (SQG.FinishAux.mollKer_contDiff ϱ ε)
  have hK_supp : ∀ v : ℝ × ℝ, ε ≤ |v.1| ∨ ε ≤ |v.2| → Kε v = 0 := fun v hv => by
    simp [Kε, normMollKer, SQG.FinishAux.mollKer_eq_zero_of_abs_ge ϱ hε hv]
  have hK_zero_open : ∀ (k : ℕ) (w : ℝ × ℝ), ε < |w.1| ∨ ε < |w.2| → iteratedFDeriv ℝ k Kε w = 0 := by
    have hopen : IsOpen {q : ℝ × ℝ | ε < |q.1| ∨ ε < |q.2|} :=
      (isOpen_lt continuous_const continuous_fst.abs).union (isOpen_lt continuous_const continuous_snd.abs)
    intro k
    induction k with
    | zero =>
      intro w hw; ext v; simp [hK_supp w (hw.imp le_of_lt le_of_lt)]
    | succ k ih =>
      intro w hw
      have hev : iteratedFDeriv ℝ k Kε =ᶠ[𝓝 w] fun _ => 0 := by
        filter_upwards [hopen.mem_nhds hw] with q hq; exact ih q hq
      rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, hev.fderiv_eq]; simp
  -- Bound `L²` norm of `iteratedFDeriv ℝ k Kε` for `k ≤ n`!
  have hK_L2 : ∀ k : ℕ, Integrable (fun v : ℝ × ℝ => ‖iteratedFDeriv ℝ k Kε v‖ ^ 2) volume := fun k => by
    have hcont : Continuous (fun v : ℝ × ℝ => ‖iteratedFDeriv ℝ k Kε v‖ ^ 2) :=
      ((hK_sm.continuous_iteratedFDeriv (by simp)).norm).pow 2
    refine hcont.integrable_of_hasCompactSupport ?_
    refine HasCompactSupport.of_support_subset_isCompact
      ((isCompact_Icc (a := -ε) (b := ε)).prod (isCompact_Icc (a := -ε) (b := ε))) fun v hv => ?_
    by_contra hnot
    have hgt : ε < |v.1| ∨ ε < |v.2| := by
      simp only [mem_prod, mem_Icc, not_and_or, not_le] at hnot
      rcases hnot with (h | h) | (h | h)
      · left; rw [abs_of_neg (by linarith)]; linarith
      · left; rw [abs_of_pos (by linarith)]; linarith
      · right; rw [abs_of_neg (by linarith)]; linarith
      · right; rw [abs_of_pos (by linarith)]; linarith
    exact hv (by simp [hK_zero_open k v hgt])
  let C : ℝ := ∑ k ∈ Finset.range (n + 1), √(∫ v : ℝ × ℝ, ‖iteratedFDeriv ℝ k Kε v‖ ^ 2)
  refine ⟨C, Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _, fun {B f} hf_cont hf_bd hf_L2 => ?_⟩
  have hB : 0 ≤ max B 0 := le_max_right _ _
  have hsm : ContDiff ℝ ∞ (SQG.FinishAux.mollifyAux ϱ ε f) := by
    obtain ⟨_, _, h⟩ := SQG.FinishAux.mollifyAux_smooth_and_Linf_bounds ϱ
    exact (h hε hB hf_cont (fun z => (hf_bd z).trans (le_max_left _ _))).1
  refine ⟨hsm, fun k hk z => ?_⟩
  -- Represent `iteratedFDeriv ℝ k (mollifyAux ϱ ε f) z = ∫ u, f u • iteratedFDeriv ℝ k Kε (z - u)`
  -- by induction on `k` (via `contDiff_conv_compact_kernel`!)
  have hrep : ∀ j : ℕ, ∀ x : ℝ × ℝ,
      iteratedFDeriv ℝ j (fun q => ∫ u : ℝ × ℝ, f u • Kε (q - u)) x =
        ∫ u : ℝ × ℝ, f u • iteratedFDeriv ℝ j Kε (x - u) := by
    intro j
    -- Use `hasFDerivAt_integral_of_dominated` inductively? Even easier: apply `contDiff_conv_compact_kernel`
    -- or prove directly by `iteratedFDeriv_succ_eq_comp_left`? Actually prove for any compactly supported
    -- smooth `G : ℝ² → E`: `fderiv ℝ (fun q => ∫ u, f u • G (q - u)) x = ∫ u, f u • fderiv ℝ G (x - u)`!
    have hfd_gen : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
        (G : ℝ × ℝ → E), ContDiff ℝ 1 G → (∀ v, ε ≤ |v.1| ∨ ε ≤ |v.2| → G v = 0) →
        ∀ x : ℝ × ℝ, fderiv ℝ (fun q => ∫ u : ℝ × ℝ, f u • G (q - u)) x =
          ∫ u : ℝ × ℝ, f u • fderiv ℝ G (x - u) := by
      intro E _ _ _ G hG hG_supp x
      have hG_c : Continuous G := hG.continuous
      have hG'_c : Continuous (fderiv ℝ G) := (hG.fderiv_right (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuous
      let S : Set (ℝ × ℝ) := Icc (x.1 - (ε + 1)) (x.1 + (ε + 1)) ×ˢ Icc (x.2 - (ε + 1)) (x.2 + (ε + 1))
      have hS_comp : IsCompact S := isCompact_Icc.prod isCompact_Icc
      have hS_meas : MeasurableSet S := measurableSet_Icc.prod measurableSet_Icc
      obtain ⟨M, hM⟩ := hG'_c.bounded_above_of_compact_support (by
        refine HasCompactSupport.fderiv ℝ (HasCompactSupport.of_support_subset_isCompact
          ((isCompact_Icc (a := -ε) (b := ε)).prod (isCompact_Icc (a := -ε) (b := ε))) fun v hv => ?_)
        by_contra hnot
        have hge : ε ≤ |v.1| ∨ ε ≤ |v.2| := by
          simp only [mem_prod, mem_Icc, not_and_or, not_le] at hnot
          rcases hnot with (h | h) | (h | h)
          · left; rw [abs_of_neg (by linarith)]; linarith
          · left; rw [abs_of_pos (by linarith)]; linarith
          · right; rw [abs_of_neg (by linarith)]; linarith
          · right; rw [abs_of_pos (by linarith)]; linarith
        exact hv (hG_supp v hge))
      obtain ⟨M0, hM0⟩ := hG_c.bounded_above_of_compact_support
        (HasCompactSupport.of_support_subset_isCompact
          ((isCompact_Icc (a := -ε) (b := ε)).prod (isCompact_Icc (a := -ε) (b := ε))) fun v hv => by
            by_contra hnot
            have hge : ε ≤ |v.1| ∨ ε ≤ |v.2| := by
              simp only [mem_prod, mem_Icc, not_and_or, not_le] at hnot
              rcases hnot with (h | h) | (h | h)
              · left; rw [abs_of_neg (by linarith)]; linarith
              · left; rw [abs_of_pos (by linarith)]; linarith
              · right; rw [abs_of_neg (by linarith)]; linarith
              · right; rw [abs_of_pos (by linarith)]; linarith
            exact hv (hG_supp v hge))
      have hball : Metric.ball x 1 ∈ 𝓝 x := Metric.ball_mem_nhds x one_pos
      have hbd_int : Integrable (S.indicator fun _ : ℝ × ℝ => max B 0 * max M 0) volume :=
        (integrableOn_const (hs := hS_comp.measure_lt_top.ne)).integrable_indicator hS_meas
      have hfd : HasFDerivAt (fun q => ∫ u : ℝ × ℝ, f u • G (q - u))
          (∫ u : ℝ × ℝ, f u • fderiv ℝ G (x - u)) x := by
        refine hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ) (E := E)
          (F := fun q u => f u • G (q - u)) (F' := fun q u => f u • fderiv ℝ G (q - u))
          hball ?_ ?_ ?_ ?_ hbd_int ?_
        · refine Eventually.of_forall fun q => (hf_cont.smul (hG_c.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
        · refine ((integrableOn_const (hs := hS_comp.measure_lt_top.ne)).integrable_indicator hS_meas :
              Integrable (S.indicator fun _ : ℝ × ℝ => max B 0 * max M0 0) volume).mono'
            (hf_cont.smul (hG_c.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
            (Eventually.of_forall fun u => ?_)
          by_cases hu : u ∈ S
          · rw [indicator_of_mem hu, norm_smul, Real.norm_eq_abs]
            exact mul_le_mul ((hf_bd u).trans (le_max_left _ _)) ((hM0 _).trans (le_max_left _ _))
              (norm_nonneg _) hB
          · rw [indicator_of_notMem hu]
            have hge : ε ≤ |x.1 - u.1| ∨ ε ≤ |x.2 - u.2| := by
              simp only [S, mem_prod, mem_Icc, not_and_or, not_le] at hu
              rcases hu with (h | h) | (h | h)
              · left; rw [abs_of_pos (by linarith)]; linarith
              · left; rw [abs_of_neg (by linarith)]; linarith
              · right; rw [abs_of_pos (by linarith)]; linarith
              · right; rw [abs_of_neg (by linarith)]; linarith
            simp [hG_supp (x - u) hge]
        · exact (hf_cont.smul (hG'_c.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
        · refine Eventually.of_forall fun u q hq => ?_
          have hq1 : |q.1 - x.1| < 1 ∧ |q.2 - x.2| < 1 := by
            rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_lt_iff] at hq; exact hq
          by_cases hu : u ∈ S
          · rw [indicator_of_mem hu, norm_smul, Real.norm_eq_abs]
            exact mul_le_mul ((hf_bd u).trans (le_max_left _ _)) ((hM _).trans (le_max_left _ _))
              (norm_nonneg _) hB
          · rw [indicator_of_notMem hu]
            have hgt : ε < |q.1 - u.1| ∨ ε < |q.2 - u.2| := by
              simp only [S, mem_prod, mem_Icc, not_and_or, not_le] at hu
              rcases hu with (h | h) | (h | h)
              · left; rw [abs_of_pos (by linarith [(abs_lt.mp hq1.1).1])]; linarith [(abs_lt.mp hq1.1).1]
              · left; rw [abs_of_neg (by linarith [(abs_lt.mp hq1.1).2])]; linarith [(abs_lt.mp hq1.1).2]
              · right; rw [abs_of_pos (by linarith [(abs_lt.mp hq1.2).1])]; linarith [(abs_lt.mp hq1.2).1]
              · right; rw [abs_of_neg (by linarith [(abs_lt.mp hq1.2).2])]; linarith [(abs_lt.mp hq1.2).2]
            have hopen : IsOpen {w : ℝ × ℝ | ε < |w.1| ∨ ε < |w.2|} :=
              (isOpen_lt continuous_const continuous_fst.abs).union (isOpen_lt continuous_const continuous_snd.abs)
            have hev : G =ᶠ[𝓝 (q - u)] fun _ => (0 : E) := by
              filter_upwards [hopen.mem_nhds hgt] with w hw; exact hG_supp w (hw.imp le_of_lt le_of_lt)
            rw [hev.fderiv_eq]; simp
        · refine Eventually.of_forall fun u q _ => ?_
          have hcomp := ((hG.differentiable (by simp) (q - u)).hasFDerivAt).comp q ((hasFDerivAt_id q).sub_const u)
          rw [ContinuousLinearMap.comp_id] at hcomp
          exact hcomp.const_smul (f u)
      exact hfd.fderiv
    induction j with
    | zero =>
      intro x
      have hint : Integrable (fun u : ℝ × ℝ => f u • Kε (x - u)) volume := by
        have hcomp : HasCompactSupport (fun u : ℝ × ℝ => Kε (x - u)) :=
          (HasCompactSupport.of_support_subset_isCompact
            ((isCompact_Icc (a := x.1 - ε) (b := x.1 + ε)).prod (isCompact_Icc (a := x.2 - ε) (b := x.2 + ε)))
            fun u hu => by
              by_contra hnot
              have hge : ε ≤ |x.1 - u.1| ∨ ε ≤ |x.2 - u.2| := by
                simp only [mem_prod, mem_Icc, not_and_or, not_le] at hnot
                rcases hnot with (h | h) | (h | h)
                · left; rw [abs_of_pos (by linarith)]; linarith
                · left; rw [abs_of_neg (by linarith)]; linarith
                · right; rw [abs_of_pos (by linarith)]; linarith
                · right; rw [abs_of_neg (by linarith)]; linarith
              exact hu (hK_supp (x - u) hge))
        exact (hf_cont.smul (hK_sm.continuous.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
          (hcomp.mul_left)
      let e0 := (continuousMultilinearCurryFin0 ℝ (ℝ × ℝ) ℝ).symm.toContinuousLinearMap
      have he0 : iteratedFDeriv ℝ 0 (fun q => ∫ u : ℝ × ℝ, f u • Kε (q - u)) x =
          e0 (∫ u : ℝ × ℝ, f u • Kε (x - u)) := by ext v; simp [e0]
      rw [he0, ← e0.integral_comp_comm hint]
      refine integral_congr_ae (Eventually.of_forall fun u => ?_)
      ext v; simp [e0, smul_eq_mul]
    | succ j ih =>
      intro x
      have hK_supp_j : ∀ v, ε ≤ |v.1| ∨ ε ≤ |v.2| → iteratedFDeriv ℝ j Kε v = 0 := fun v hv => by
        have hcont_j := hK_sm.continuous_iteratedFDeriv (show (j : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)
        -- Approximate `v` from outside along `(1 + 1/(m+1)) • v`!
        have htend : Tendsto (fun m : ℕ => (1 + 1 / ((m : ℝ) + 1)) • v) atTop (𝓝 v) := by
          have h1 : Tendsto (fun m : ℕ => (1 : ℝ) + 1 / ((m : ℝ) + 1)) atTop (𝓝 (1 + 0)) :=
            tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
          simpa using h1.smul (tendsto_const_nhds (x := v))
        have hval0 : ∀ m : ℕ, iteratedFDeriv ℝ j Kε ((1 + 1 / ((m : ℝ) + 1)) • v) = 0 := fun m => by
          apply hK_zero_open j
          have hpos : (1 : ℝ) < 1 + 1 / ((m : ℝ) + 1) := by linarith [show (0 : ℝ) < 1 / ((m : ℝ) + 1) by positivity]
          rcases hv with h1 | h2
          · left; simp only [Prod.smul_fst, smul_eq_mul, abs_mul, abs_of_pos (by linarith : 0 < 1 + 1 / ((m : ℝ) + 1))]
            nlinarith
          · right; simp only [Prod.smul_snd, smul_eq_mul, abs_mul, abs_of_pos (by linarith : 0 < 1 + 1 / ((m : ℝ) + 1))]
            nlinarith
        have hc : Tendsto (fun m : ℕ => iteratedFDeriv ℝ j Kε ((1 + 1 / ((m : ℝ) + 1)) • v)) atTop
            (𝓝 (iteratedFDeriv ℝ j Kε v)) := (hcont_j.tendsto v).comp htend
        have hc0 : Tendsto (fun _ : ℕ => (0 : ContinuousMultilinearMap ℝ (fun _ : Fin j => ℝ × ℝ) ℝ)) atTop
            (𝓝 (iteratedFDeriv ℝ j Kε v)) := by
          simpa only [hval0] using hc
        exact tendsto_nhds_unique hc0 tendsto_const_nhds
      have hK_sm_j : ContDiff ℝ 1 (iteratedFDeriv ℝ j Kε) :=
        hK_sm.iteratedFDeriv_right (m := (1 : WithTop ℕ∞)) (by simp : (1 : WithTop ℕ∞) + (j : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))
      have hfd_j := hfd_gen (iteratedFDeriv ℝ j Kε) hK_sm_j hK_supp_j x
      have heq_j : iteratedFDeriv ℝ j (fun q => ∫ u : ℝ × ℝ, f u • Kε (q - u)) =
          fun q => ∫ u : ℝ × ℝ, f u • iteratedFDeriv ℝ j Kε (q - u) := funext ih
      rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, heq_j, hfd_j]
      let eL := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => ℝ × ℝ) ℝ).symm.toContinuousLinearMap
      have hint_fd : Integrable (fun u : ℝ × ℝ => f u • fderiv ℝ (iteratedFDeriv ℝ j Kε) (x - u)) volume := by
        have hcomp : HasCompactSupport (fun u : ℝ × ℝ => fderiv ℝ (iteratedFDeriv ℝ j Kε) (x - u)) := by
          refine HasCompactSupport.of_support_subset_isCompact
            ((isCompact_Icc (a := x.1 - (ε + 1)) (b := x.1 + (ε + 1))).prod
              (isCompact_Icc (a := x.2 - (ε + 1)) (b := x.2 + (ε + 1)))) fun u hu => ?_
          by_contra hnot
          have hgt : ε < |x.1 - u.1| ∨ ε < |x.2 - u.2| := by
            simp only [mem_prod, mem_Icc, not_and_or, not_le] at hnot
            rcases hnot with (h | h) | (h | h)
            · left; rw [abs_of_pos (by linarith)]; linarith
            · left; rw [abs_of_neg (by linarith)]; linarith
            · right; rw [abs_of_pos (by linarith)]; linarith
            · right; rw [abs_of_neg (by linarith)]; linarith
          have hopen : IsOpen {w : ℝ × ℝ | ε < |w.1| ∨ ε < |w.2|} :=
            (isOpen_lt continuous_const continuous_fst.abs).union (isOpen_lt continuous_const continuous_snd.abs)
          have hev : iteratedFDeriv ℝ j Kε =ᶠ[𝓝 (x - u)] fun _ => 0 := by
            filter_upwards [hopen.mem_nhds hgt] with w hw; exact hK_supp_j w (hw.imp le_of_lt le_of_lt)
          exact hu (by dsimp only; rw [hev.fderiv_eq]; simp)
        have hfd_c : Continuous (fderiv ℝ (iteratedFDeriv ℝ j Kε)) :=
          hK_sm_j.continuous_fderiv (by norm_num)
        exact (hf_cont.smul (hfd_c.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
          hcomp.smul_left
      change eL (∫ u : ℝ × ℝ, f u • fderiv ℝ (iteratedFDeriv ℝ j Kε) (x - u)) =
        ∫ u : ℝ × ℝ, f u • iteratedFDeriv ℝ (j + 1) Kε (x - u)
      refine (eL.integral_comp_comm hint_fd).symm.trans (integral_congr_ae (Eventually.of_forall fun u => ?_))
      change eL (f u • fderiv ℝ (iteratedFDeriv ℝ j Kε) (x - u)) = f u • iteratedFDeriv ℝ (j + 1) Kε (x - u)
      rw [map_smul, iteratedFDeriv_succ_eq_comp_left]; rfl
  -- Now apply Cauchy–Schwarz to `∫ u, |f u| * ‖iteratedFDeriv ℝ k Kε (z - u)‖`!
  have heq_f : SQG.FinishAux.mollifyAux ϱ ε f = fun q => ∫ u : ℝ × ℝ, f u • Kε (q - u) := by
    funext q; rw [mollifyAux_eq_conv_normMollKer]
    have hsub := MeasureTheory.integral_sub_left_eq_self (fun u : ℝ × ℝ => Kε (q - u) * f u) volume q
    simp_rw [sub_sub_cancel] at hsub
    rw [hsub]; congr 1; funext u; simp [smul_eq_mul, mul_comm]
  rw [heq_f, hrep k z]
  have hK_tr_L2 : Integrable (fun u : ℝ × ℝ => ‖iteratedFDeriv ℝ k Kε (z - u)‖ ^ 2) volume := by
    have := (hK_L2 k).comp_sub_left z; exact this
  have hK_tr_eq : ∫ u : ℝ × ℝ, ‖iteratedFDeriv ℝ k Kε (z - u)‖ ^ 2 =
      ∫ v : ℝ × ℝ, ‖iteratedFDeriv ℝ k Kε v‖ ^ 2 :=
    MeasureTheory.integral_sub_left_eq_self (fun v => ‖iteratedFDeriv ℝ k Kε v‖ ^ 2) volume z
  -- Cauchy–Schwarz via `2 a b ≤ t a² + t⁻¹ b²` for all `t > 0`!
  have hcs : ∫ u : ℝ × ℝ, ‖f u • iteratedFDeriv ℝ k Kε (z - u)‖ ≤
      √(∫ v : ℝ × ℝ, ‖iteratedFDeriv ℝ k Kε v‖ ^ 2) * √(∫ w, (f w) ^ 2) := by
    set A := √(∫ v : ℝ × ℝ, ‖iteratedFDeriv ℝ k Kε v‖ ^ 2)
    set F := √(∫ w, (f w) ^ 2)
    have hA_nn : 0 ≤ A := Real.sqrt_nonneg _
    have hF_nn : 0 ≤ F := Real.sqrt_nonneg _
    have hprod_int : Integrable (fun u : ℝ × ℝ => ‖f u • iteratedFDeriv ℝ k Kε (z - u)‖) volume := by
      refine ((hf_L2.add hK_tr_L2).const_mul (1 / 2)).mono' ?_ ?_
      · exact (hf_cont.smul (((hK_sm.continuous_iteratedFDeriv (by simp)).comp
          (continuous_const.sub continuous_id)))).norm.aestronglyMeasurable
      · refine Eventually.of_forall fun u => ?_
        rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), norm_smul, Real.norm_eq_abs]
        dsimp only [Pi.add_apply]
        nlinarith [sq_nonneg (|f u| - ‖iteratedFDeriv ℝ k Kε (z - u)‖), sq_abs (f u)]
    have hbound_t : ∀ t : ℝ, 0 < t →
        ∫ u : ℝ × ℝ, ‖f u • iteratedFDeriv ℝ k Kε (z - u)‖ ≤ (t / 2) * A ^ 2 + (1 / (2 * t)) * F ^ 2 := by
      intro t ht
      have hpt : ∀ u : ℝ × ℝ, ‖f u • iteratedFDeriv ℝ k Kε (z - u)‖ ≤
          (t / 2) * ‖iteratedFDeriv ℝ k Kε (z - u)‖ ^ 2 + (1 / (2 * t)) * (f u) ^ 2 := fun u => by
        rw [norm_smul, Real.norm_eq_abs]
        have hsq : 0 ≤ (t * ‖iteratedFDeriv ℝ k Kε (z - u)‖ - |f u|) ^ 2 := sq_nonneg _
        have h1 : 2 * t * (|f u| * ‖iteratedFDeriv ℝ k Kε (z - u)‖) ≤
            t ^ 2 * ‖iteratedFDeriv ℝ k Kε (z - u)‖ ^ 2 + (f u) ^ 2 := by
          rw [← sq_abs (f u)]; nlinarith
        have h2 : |f u| * ‖iteratedFDeriv ℝ k Kε (z - u)‖ ≤
            (t ^ 2 * ‖iteratedFDeriv ℝ k Kε (z - u)‖ ^ 2 + (f u) ^ 2) / (2 * t) := by
          rw [le_div_iff₀ (by positivity)]; linarith
        calc |f u| * ‖iteratedFDeriv ℝ k Kε (z - u)‖
            ≤ (t ^ 2 * ‖iteratedFDeriv ℝ k Kε (z - u)‖ ^ 2 + (f u) ^ 2) / (2 * t) := h2
          _ = (t / 2) * ‖iteratedFDeriv ℝ k Kε (z - u)‖ ^ 2 + (1 / (2 * t)) * (f u) ^ 2 := by
              field_simp [ht.ne']
      calc ∫ u : ℝ × ℝ, ‖f u • iteratedFDeriv ℝ k Kε (z - u)‖
          ≤ ∫ u : ℝ × ℝ, ((t / 2) * ‖iteratedFDeriv ℝ k Kε (z - u)‖ ^ 2 + (1 / (2 * t)) * (f u) ^ 2) :=
            integral_mono hprod_int ((hK_tr_L2.const_mul _).add (hf_L2.const_mul _)) hpt
        _ = (t / 2) * (∫ u : ℝ × ℝ, ‖iteratedFDeriv ℝ k Kε (z - u)‖ ^ 2) +
            (1 / (2 * t)) * (∫ u : ℝ × ℝ, (f u) ^ 2) := by
            rw [integral_add (hK_tr_L2.const_mul _) (hf_L2.const_mul _),
              integral_const_mul, integral_const_mul]
        _ = (t / 2) * A ^ 2 + (1 / (2 * t)) * F ^ 2 := by
            rw [hK_tr_eq, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _),
              Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
    by_cases hA0 : A = 0
    · by_contra hgt; push Not at hgt
      rw [hA0, zero_mul] at hgt
      have h := hbound_t ((F ^ 2 + 1) / (∫ u, ‖f u • iteratedFDeriv ℝ k Kε (z - u)‖)) (by positivity)
      rw [hA0, zero_pow two_ne_zero, mul_zero, zero_add] at h
      have hdiv : 1 / (2 * ((F ^ 2 + 1) / ∫ u, ‖f u • iteratedFDeriv ℝ k Kε (z - u)‖)) * F ^ 2 ≤
          (1 / 2) * ∫ u, ‖f u • iteratedFDeriv ℝ k Kε (z - u)‖ := by
        have hpos_I : 0 < ∫ u, ‖f u • iteratedFDeriv ℝ k Kε (z - u)‖ := hgt
        rw [one_div, inv_mul_eq_div, div_le_iff₀ (by positivity)]
        have : 2 * ((F ^ 2 + 1) / ∫ u, ‖f u • iteratedFDeriv ℝ k Kε (z - u)‖) *
            ((1 / 2) * ∫ u, ‖f u • iteratedFDeriv ℝ k Kε (z - u)‖) = F ^ 2 + 1 := by
          field_simp [hpos_I.ne']
        nlinarith
      linarith
    · by_cases hF0 : F = 0
      · by_contra hgt; push Not at hgt
        rw [hF0, mul_zero] at hgt
        have h := hbound_t ((∫ u, ‖f u • iteratedFDeriv ℝ k Kε (z - u)‖) / (A ^ 2 + 1)) (by positivity)
        rw [hF0, zero_pow two_ne_zero, mul_zero, add_zero] at h
        have hdiv : ((∫ u, ‖f u • iteratedFDeriv ℝ k Kε (z - u)‖) / (A ^ 2 + 1)) / 2 * A ^ 2 ≤
            (1 / 2) * ∫ u, ‖f u • iteratedFDeriv ℝ k Kε (z - u)‖ := by
          have : A ^ 2 / (A ^ 2 + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
          nlinarith [show ((∫ u, ‖f u • iteratedFDeriv ℝ k Kε (z - u)‖) / (A ^ 2 + 1)) / 2 * A ^ 2 =
            (1 / 2) * (∫ u, ‖f u • iteratedFDeriv ℝ k Kε (z - u)‖) * (A ^ 2 / (A ^ 2 + 1)) by ring]
        linarith
      · have hApos : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hA0)
        have hFpos : 0 < F := lt_of_le_of_ne hF_nn (Ne.symm hF0)
        have h := hbound_t (F / A) (div_pos hFpos hApos)
        have heq : (F / A / 2) * A ^ 2 + 1 / (2 * (F / A)) * F ^ 2 = A * F := by
          field_simp [hApos.ne', hFpos.ne']; ring
        linarith
  have hCk : √(∫ v : ℝ × ℝ, ‖iteratedFDeriv ℝ k Kε v‖ ^ 2) ≤ C :=
    Finset.single_le_sum (f := fun j => √(∫ v : ℝ × ℝ, ‖iteratedFDeriv ℝ j Kε v‖ ^ 2))
      (fun _ _ => Real.sqrt_nonneg _) (Finset.mem_range.mpr (by omega))
  calc ‖∫ u : ℝ × ℝ, f u • iteratedFDeriv ℝ k Kε (z - u)‖
      ≤ ∫ u : ℝ × ℝ, ‖f u • iteratedFDeriv ℝ k Kε (z - u)‖ := norm_integral_le_integral_norm _
    _ ≤ √(∫ v : ℝ × ℝ, ‖iteratedFDeriv ℝ k Kε v‖ ^ 2) * √(∫ w, (f w) ^ 2) := hcs
    _ ≤ C * √(∫ w, (f w) ^ 2) := mul_le_mul_of_nonneg_right hCk (Real.sqrt_nonneg _)

/-! ### Part 4: 2D `L²` Integration by Parts and Transport Energy Identities -/

/-- 1D integration by parts on `ℝ`: if `f, g : ℝ → ℝ` are `C¹` with `f*g, f'*g, f*g' ∈ L¹(ℝ)`,
then `∫ x, f x * deriv g x = -∫ x, deriv f x * g x`. -/
lemma ibp_1d_real {f g : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hfg : Integrable (fun x => f x * g x) volume)
    (hf'g : Integrable (fun x => deriv f x * g x) volume)
    (hfg' : Integrable (fun x => f x * deriv g x) volume) :
    ∫ x : ℝ, f x * deriv g x = -∫ x : ℝ, deriv f x * g x := by
  -- Use `MeasureTheory.integral_deriv_eq_zero_of_hasDerivAt_of_tendsto` or cutoff `ϱ(x/R)`!
  -- Actually: since `f * g ∈ L¹(ℝ)` and `deriv (f * g) = f' * g + f * g' ∈ L¹(ℝ)`,
  -- `(f * g) x` has finite limits as `x → ±∞`, which MUST be `0` since `f * g ∈ L¹(ℝ)`!
  have hprod_deriv : ∀ x : ℝ, HasDerivAt (fun t => f t * g t) (deriv f x * g x + f x * deriv g x) x :=
    fun x => ((hf.differentiable (by simp) x).hasDerivAt).mul ((hg.differentiable (by simp) x).hasDerivAt)
  have hsum_int : Integrable (fun x => deriv f x * g x + f x * deriv g x) volume := hf'g.add hfg'
  -- Limits at `±∞` exist by `intervalIntegral.integral_eq_sub_of_hasDerivAt` + `tendsto_integral_filter_of_dominated_convergence`
  have hftc : ∀ a b : ℝ, f b * g b - f a * g a = ∫ x in a..b, (deriv f x * g x + f x * deriv g x) := fun a b =>
    (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hprod_deriv x) hsum_int.intervalIntegrable).symm
  -- Since `∫_0^∞ (f' g + f g')` converges, `f(R) g(R)` converges to some limit `L₊` as `R → +∞`;
  -- and since `f * g ∈ L¹(ℝ)`, `L₊ = 0`! Similarly `L₋ = 0`!
  have hlim_pos : Tendsto (fun R : ℝ => f R * g R) atTop (𝓝 0) := by
    have hI : Tendsto (fun R : ℝ => ∫ x in (0 : ℝ)..R, (deriv f x * g x + f x * deriv g x)) atTop
        (𝓝 (∫ x in Ioi (0 : ℝ), (deriv f x * g x + f x * deriv g x))) :=
      MeasureTheory.intervalIntegral_tendsto_integral_Ioi 0 hsum_int.integrableOn tendsto_id
    set L := f 0 * g 0 + ∫ x in Ioi (0 : ℝ), (deriv f x * g x + f x * deriv g x)
    have hL : Tendsto (fun R : ℝ => f R * g R) atTop (𝓝 L) := by
      have heq : (fun R : ℝ => f R * g R) =
          fun R => f 0 * g 0 + ∫ x in (0 : ℝ)..R, (deriv f x * g x + f x * deriv g x) :=
        funext fun R => by linarith [hftc 0 R]
      rw [heq]; exact tendsto_const_nhds.add hI
    have hL0 : L = 0 := by
      by_contra hne
      have hpos : 0 < |L| / 2 := half_pos (abs_pos.mpr hne)
      obtain ⟨R₀, hR₀⟩ := Filter.eventually_atTop.mp (hL.eventually (Metric.ball_mem_nhds L hpos))
      have hge : ∀ x ≥ R₀, |L| / 2 ≤ |f x * g x| := fun x hx => by
        have h1 : dist (f x * g x) L < |L| / 2 := Metric.mem_ball.mp (hR₀ x hx)
        rw [Real.dist_eq] at h1
        have := abs_sub_abs_le_abs_sub L (f x * g x)
        rw [abs_sub_comm L (f x * g x)] at this; linarith
      have hcontr : ∀ M : ℝ, 0 < M → M * (|L| / 2) ≤ ∫ x, |f x * g x| := fun M hM => by
        calc M * (|L| / 2) = ∫ _ in Icc R₀ (R₀ + M), (|L| / 2) := by
              rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc]
              simp [ENNReal.toReal_ofReal hM.le]
          _ ≤ ∫ x in Icc R₀ (R₀ + M), |f x * g x| :=
              setIntegral_mono_on (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne))
                hfg.norm.integrableOn measurableSet_Icc fun x hx => hge x hx.1
          _ ≤ ∫ x, |f x * g x| := setIntegral_le_integral hfg.norm (Eventually.of_forall fun _ => abs_nonneg _)
      have hI_nn : 0 ≤ ∫ x : ℝ, |f x * g x| :=
        integral_nonneg (μ := volume) fun x => abs_nonneg (f x * g x)
      have hbig := hcontr ((∫ x, |f x * g x|) / (|L| / 2) + 1) (by positivity)
      have heqM : ((∫ x, |f x * g x|) / (|L| / 2) + 1) * (|L| / 2) = (∫ x, |f x * g x|) + |L| / 2 := by
        field_simp [hpos.ne']
      linarith
    rwa [hL0] at hL
  have hlim_neg : Tendsto (fun R : ℝ => f R * g R) atBot (𝓝 0) := by
    have hI : Tendsto (fun R : ℝ => ∫ x in R..(0 : ℝ), (deriv f x * g x + f x * deriv g x)) atBot
        (𝓝 (∫ x in Iic (0 : ℝ), (deriv f x * g x + f x * deriv g x))) :=
      MeasureTheory.intervalIntegral_tendsto_integral_Iic 0 hsum_int.integrableOn tendsto_id
    set L := f 0 * g 0 - ∫ x in Iic (0 : ℝ), (deriv f x * g x + f x * deriv g x)
    have hL : Tendsto (fun R : ℝ => f R * g R) atBot (𝓝 L) := by
      have heq : (fun R : ℝ => f R * g R) =
          fun R => f 0 * g 0 - ∫ x in R..(0 : ℝ), (deriv f x * g x + f x * deriv g x) :=
        funext fun R => by linarith [hftc R 0]
      rw [heq]; exact tendsto_const_nhds.sub hI
    have hL0 : L = 0 := by
      by_contra hne
      have hpos : 0 < |L| / 2 := half_pos (abs_pos.mpr hne)
      obtain ⟨R₀, hR₀⟩ := Filter.eventually_atBot.mp (hL.eventually (Metric.ball_mem_nhds L hpos))
      have hge : ∀ x ≤ R₀, |L| / 2 ≤ |f x * g x| := fun x hx => by
        have h1 : dist (f x * g x) L < |L| / 2 := Metric.mem_ball.mp (hR₀ x hx)
        rw [Real.dist_eq] at h1
        have := abs_sub_abs_le_abs_sub L (f x * g x)
        rw [abs_sub_comm L (f x * g x)] at this; linarith
      have hcontr : ∀ M : ℝ, 0 < M → M * (|L| / 2) ≤ ∫ x, |f x * g x| := fun M hM => by
        calc M * (|L| / 2) = ∫ _ in Icc (R₀ - M) R₀, (|L| / 2) := by
              rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc]
              simp [ENNReal.toReal_ofReal hM.le]
          _ ≤ ∫ x in Icc (R₀ - M) R₀, |f x * g x| :=
              setIntegral_mono_on (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne))
                hfg.norm.integrableOn measurableSet_Icc fun x hx => hge x hx.2
          _ ≤ ∫ x, |f x * g x| := setIntegral_le_integral hfg.norm (Eventually.of_forall fun _ => abs_nonneg _)
      have hI_nn : 0 ≤ ∫ x : ℝ, |f x * g x| :=
        integral_nonneg (μ := volume) fun x => abs_nonneg (f x * g x)
      have hbig := hcontr ((∫ x, |f x * g x|) / (|L| / 2) + 1) (by positivity)
      have heqM : ((∫ x, |f x * g x|) / (|L| / 2) + 1) * (|L| / 2) = (∫ x, |f x * g x|) + |L| / 2 := by
        field_simp [hpos.ne']
      linarith
    rwa [hL0] at hL
  have htot := MeasureTheory.integral_of_hasDerivAt_of_tendsto hprod_deriv hsum_int hlim_neg hlim_pos
  rw [sub_self, integral_add hf'g hfg'] at htot
  linarith

/-- 2D integration by parts in `X`! -/
lemma ibp_2d_X {f g : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hfg : Integrable (fun z => f z * g z) volume)
    (hf'g : Integrable (fun z => partialX f z * g z) volume)
    (hfg' : Integrable (fun z => f z * partialX g z) volume) :
    ∫ z : ℝ × ℝ, f z * partialX g z = -∫ z : ℝ × ℝ, partialX f z * g z := by
  rw [Measure.volume_eq_prod] at hfg hf'g hfg' ⊢
  rw [MeasureTheory.integral_prod_symm _ hfg', MeasureTheory.integral_prod_symm _ hf'g, ← integral_neg]
  have h1 : ∀ᵐ y : ℝ ∂volume, Integrable (fun x => f (x, y) * g (x, y)) volume :=
    hfg.prod_left_ae
  have h2 : ∀ᵐ y : ℝ ∂volume, Integrable (fun x => partialX f (x, y) * g (x, y)) volume :=
    hf'g.prod_left_ae
  have h3 : ∀ᵐ y : ℝ ∂volume, Integrable (fun x => f (x, y) * partialX g (x, y)) volume :=
    hfg'.prod_left_ae
  refine integral_congr_ae ?_
  filter_upwards [h1, h2, h3] with y hy1 hy2 hy3
  have hfx : ContDiff ℝ 1 (fun x : ℝ => f (x, y)) := hf.comp (contDiff_id.prodMk contDiff_const)
  have hgx : ContDiff ℝ 1 (fun x : ℝ => g (x, y)) := hg.comp (contDiff_id.prodMk contDiff_const)
  have hdf : ∀ x, deriv (fun t => f (t, y)) x = partialX f (x, y) := fun x => by
    have hd := ((hf.differentiable (by simp) (x, y)).hasFDerivAt).comp_hasDerivAt x
      ((hasDerivAt_id' x).prodMk (hasDerivAt_const x y))
    exact hd.deriv
  have hdg : ∀ x, deriv (fun t => g (t, y)) x = partialX g (x, y) := fun x => by
    have hd := ((hg.differentiable (by simp) (x, y)).hasFDerivAt).comp_hasDerivAt x
      ((hasDerivAt_id' x).prodMk (hasDerivAt_const x y))
    exact hd.deriv
  simp_rw [← hdf, ← hdg] at hy2 hy3 ⊢
  exact ibp_1d_real hfx hgx hy1 hy2 hy3

/-- 2D integration by parts in `Y`! -/
lemma ibp_2d_Y {f g : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hfg : Integrable (fun z => f z * g z) volume)
    (hf'g : Integrable (fun z => partialY f z * g z) volume)
    (hfg' : Integrable (fun z => f z * partialY g z) volume) :
    ∫ z : ℝ × ℝ, f z * partialY g z = -∫ z : ℝ × ℝ, partialY f z * g z := by
  rw [Measure.volume_eq_prod] at hfg hf'g hfg' ⊢
  rw [MeasureTheory.integral_prod _ hfg', MeasureTheory.integral_prod _ hf'g, ← integral_neg]
  have h1 : ∀ᵐ x : ℝ ∂volume, Integrable (fun y => f (x, y) * g (x, y)) volume :=
    hfg.prod_right_ae
  have h2 : ∀ᵐ x : ℝ ∂volume, Integrable (fun y => partialY f (x, y) * g (x, y)) volume :=
    hf'g.prod_right_ae
  have h3 : ∀ᵐ x : ℝ ∂volume, Integrable (fun y => f (x, y) * partialY g (x, y)) volume :=
    hfg'.prod_right_ae
  refine integral_congr_ae ?_
  filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
  have hfy : ContDiff ℝ 1 (fun y : ℝ => f (x, y)) := hf.comp (contDiff_const.prodMk contDiff_id)
  have hgy : ContDiff ℝ 1 (fun y : ℝ => g (x, y)) := hg.comp (contDiff_const.prodMk contDiff_id)
  have hdf : ∀ y, deriv (fun t => f (x, t)) y = partialY f (x, y) := fun y => by
    have hd := ((hf.differentiable (by simp) (x, y)).hasFDerivAt).comp_hasDerivAt y
      ((hasDerivAt_const y x).prodMk (hasDerivAt_id' y))
    exact hd.deriv
  have hdg : ∀ y, deriv (fun t => g (x, t)) y = partialY g (x, y) := fun y => by
    have hd := ((hg.differentiable (by simp) (x, y)).hasFDerivAt).comp_hasDerivAt y
      ((hasDerivAt_const y x).prodMk (hasDerivAt_id' y))
    exact hd.deriv
  simp_rw [← hdf, ← hdg] at hx2 hx3 ⊢
  exact ibp_1d_real hfy hgy hx1 hx2 hx3

/-- Transport `L²` integration by parts for a bounded `C¹` vector field `V`:
`∫ z, f z * (fderiv ℝ f z (V z)) = -(1/2) * ∫ z, (div V z) * (f z)²`! -/
lemma transport_vec_L2_ibp {V : ℝ × ℝ → ℝ × ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hV : ContDiff ℝ 1 V) (hV0 : ∀ z, ‖V z‖ ≤ B) (hV1 : ∀ z, ‖fderiv ℝ V z‖ ≤ B)
    {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    (hf_L2 : Integrable (fun z => (f z) ^ 2) volume)
    (hf'_L2 : Integrable (fun z => ‖fderiv ℝ f z‖ ^ 2) volume) :
    Integrable (fun z => f z * fderiv ℝ f z (V z)) volume ∧
    ∫ z : ℝ × ℝ, f z * fderiv ℝ f z (V z) =
      -(1 / 2 : ℝ) * ∫ z : ℝ × ℝ,
        (partialX (fun w => (V w).1) z + partialY (fun w => (V w).2) z) * (f z) ^ 2 := by
  have hV1_sm : ContDiff ℝ 1 (fun z => (V z).1) := (ContinuousLinearMap.fst ℝ ℝ ℝ).contDiff.comp hV
  have hV2_sm : ContDiff ℝ 1 (fun z => (V z).2) := (ContinuousLinearMap.snd ℝ ℝ ℝ).contDiff.comp hV
  have hdiv_bd : ∀ z, |partialX (fun w => (V w).1) z| ≤ B ∧ |partialY (fun w => (V w).2) z| ≤ B := fun z => by
    have hfst := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp z (hV.differentiable (by simp) z).hasFDerivAt
    have hsnd := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp z (hV.differentiable (by simp) z).hasFDerivAt
    constructor
    · change ‖fderiv ℝ ((ContinuousLinearMap.fst ℝ ℝ ℝ) ∘ V) z (1, 0)‖ ≤ B
      rw [hfst.fderiv]
      change ‖(fderiv ℝ V z (1, 0)).1‖ ≤ B
      calc ‖(fderiv ℝ V z (1, 0)).1‖ ≤ ‖fderiv ℝ V z (1, 0)‖ := norm_fst_le _
        _ ≤ ‖fderiv ℝ V z‖ * ‖((1 : ℝ), (0 : ℝ))‖ := (fderiv ℝ V z).le_opNorm _
        _ ≤ B := by simpa [Prod.norm_def] using hV1 z
    · change ‖fderiv ℝ ((ContinuousLinearMap.snd ℝ ℝ ℝ) ∘ V) z (0, 1)‖ ≤ B
      rw [hsnd.fderiv]
      change ‖(fderiv ℝ V z (0, 1)).2‖ ≤ B
      calc ‖(fderiv ℝ V z (0, 1)).2‖ ≤ ‖fderiv ℝ V z (0, 1)‖ := norm_snd_le _
        _ ≤ ‖fderiv ℝ V z‖ * ‖((0 : ℝ), (1 : ℝ))‖ := (fderiv ℝ V z).le_opNorm _
        _ ≤ B := by simpa [Prod.norm_def] using hV1 z
  have hpx_int : Integrable (fun z => (V z).1 * f z * partialX f z) volume := by
    refine ((hf_L2.add hf'_L2).const_mul (B / 2)).mono' ?_ ?_
    · exact ((hV1_sm.continuous.mul hf.continuous).mul (contDiff_partialX hf).continuous).aestronglyMeasurable
    · refine Eventually.of_forall fun z => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      have hfst : |(V z).1| ≤ ‖V z‖ := by simpa [Real.norm_eq_abs] using norm_fst_le (V z)
      have h1 : |(V z).1| ≤ B := hfst.trans (hV0 z)
      have h2 : |partialX f z| ≤ ‖fderiv ℝ f z‖ := by
        have := (fderiv ℝ f z).le_opNorm (1, 0); simpa [partialX, Prod.norm_def, Real.norm_eq_abs] using this
      dsimp only [Pi.add_apply]
      calc |(V z).1| * |f z| * |partialX f z|
          ≤ B * (|f z| * ‖fderiv ℝ f z‖) := by
            rw [mul_assoc]; exact mul_le_mul h1 (mul_le_mul_of_nonneg_left h2 (abs_nonneg _)) (by positivity) hB
        _ ≤ B / 2 * ((f z) ^ 2 + ‖fderiv ℝ f z‖ ^ 2) := by
            nlinarith [sq_nonneg (|f z| - ‖fderiv ℝ f z‖), sq_abs (f z)]
  have hpy_int : Integrable (fun z => (V z).2 * f z * partialY f z) volume := by
    refine ((hf_L2.add hf'_L2).const_mul (B / 2)).mono' ?_ ?_
    · exact ((hV2_sm.continuous.mul hf.continuous).mul (contDiff_partialY hf).continuous).aestronglyMeasurable
    · refine Eventually.of_forall fun z => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      have hsnd : |(V z).2| ≤ ‖V z‖ := by simpa [Real.norm_eq_abs] using norm_snd_le (V z)
      have h1 : |(V z).2| ≤ B := hsnd.trans (hV0 z)
      have h2 : |partialY f z| ≤ ‖fderiv ℝ f z‖ := by
        have := (fderiv ℝ f z).le_opNorm (0, 1); simpa [partialY, Prod.norm_def, Real.norm_eq_abs] using this
      dsimp only [Pi.add_apply]
      calc |(V z).2| * |f z| * |partialY f z|
          ≤ B * (|f z| * ‖fderiv ℝ f z‖) := by
            rw [mul_assoc]; exact mul_le_mul h1 (mul_le_mul_of_nonneg_left h2 (abs_nonneg _)) (by positivity) hB
        _ ≤ B / 2 * ((f z) ^ 2 + ‖fderiv ℝ f z‖ ^ 2) := by
            nlinarith [sq_nonneg (|f z| - ‖fderiv ℝ f z‖), sq_abs (f z)]
  have hV1f2 : Integrable (fun z => (V z).1 * (f z) ^ 2) volume :=
    (hf_L2.const_mul B).mono' (hV1_sm.continuous.mul (hf.continuous.pow 2)).aestronglyMeasurable
      (Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (f z))]
        have hfst : |(V z).1| ≤ ‖V z‖ := by simpa [Real.norm_eq_abs] using norm_fst_le (V z)
        exact mul_le_mul_of_nonneg_right (hfst.trans (hV0 z)) (sq_nonneg _))
  have hV2f2 : Integrable (fun z => (V z).2 * (f z) ^ 2) volume :=
    (hf_L2.const_mul B).mono' (hV2_sm.continuous.mul (hf.continuous.pow 2)).aestronglyMeasurable
      (Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (f z))]
        have hsnd : |(V z).2| ≤ ‖V z‖ := by simpa [Real.norm_eq_abs] using norm_snd_le (V z)
        exact mul_le_mul_of_nonneg_right (hsnd.trans (hV0 z)) (sq_nonneg _))
  have hdV1f2 : Integrable (fun z => partialX (fun w => (V w).1) z * (f z) ^ 2) volume :=
    (hf_L2.const_mul B).mono' ((contDiff_partialX hV1_sm).continuous.mul (hf.continuous.pow 2)).aestronglyMeasurable
      (Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (f z))]
        exact mul_le_mul_of_nonneg_right (hdiv_bd z).1 (sq_nonneg _))
  have hdV2f2 : Integrable (fun z => partialY (fun w => (V w).2) z * (f z) ^ 2) volume :=
    (hf_L2.const_mul B).mono' ((contDiff_partialY hV2_sm).continuous.mul (hf.continuous.pow 2)).aestronglyMeasurable
      (Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (f z))]
        exact mul_le_mul_of_nonneg_right (hdiv_bd z).2 (sq_nonneg _))
  -- Apply `ibp_2d_X` to `(V₁, f²)` and `ibp_2d_Y` to `(V₂, f²)`!
  have hpf2X : partialX (fun z => (f z) ^ 2) = fun z => 2 * f z * partialX f z := funext fun z => by
    unfold partialX
    have h := ((hf.differentiable (by simp) z).hasFDerivAt.pow 2).fderiv
    rw [h]; simp [smul_eq_mul, mul_assoc]
  have hpf2Y : partialY (fun z => (f z) ^ 2) = fun z => 2 * f z * partialY f z := funext fun z => by
    unfold partialY
    have h := ((hf.differentiable (by simp) z).hasFDerivAt.pow 2).fderiv
    rw [h]; simp [smul_eq_mul, mul_assoc]
  have hibp1 := ibp_2d_X hV1_sm (hf.pow 2) hV1f2 hdV1f2
    (by rw [hpf2X]; simpa only [show ∀ z, (V z).1 * (2 * f z * partialX f z) = 2 * ((V z).1 * f z * partialX f z) by intro; ring] using hpx_int.const_mul 2)
  have hibp2 := ibp_2d_Y hV2_sm (hf.pow 2) hV2f2 hdV2f2
    (by rw [hpf2Y]; simpa only [show ∀ z, (V z).2 * (2 * f z * partialY f z) = 2 * ((V z).2 * f z * partialY f z) by intro; ring] using hpy_int.const_mul 2)
  rw [hpf2X] at hibp1; rw [hpf2Y] at hibp2
  have hsplit : (fun z : ℝ × ℝ => f z * fderiv ℝ f z (V z)) =
      fun z => (V z).1 * f z * partialX f z + (V z).2 * f z * partialY f z := funext fun z => by
    have hv : V z = (V z).1 • ((1 : ℝ), (0 : ℝ)) + (V z).2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    conv_lhs => rw [hv]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    dsimp [partialX, partialY]; ring
  rw [hsplit]
  refine ⟨hpx_int.add hpy_int, ?_⟩
  rw [integral_add hpx_int hpy_int]
  have hI1 : ∫ z, (V z).1 * f z * partialX f z = -(1 / 2 : ℝ) * ∫ z, partialX (fun w => (V w).1) z * (f z) ^ 2 := by
    have h2 : ∫ z, (V z).1 * (2 * f z * partialX f z) = 2 * ∫ z, (V z).1 * f z * partialX f z := by
      rw [← integral_const_mul]; congr 1; funext z; ring
    linarith
  have hI2 : ∫ z, (V z).2 * f z * partialY f z = -(1 / 2 : ℝ) * ∫ z, partialY (fun w => (V w).2) z * (f z) ^ 2 := by
    have h2 : ∫ z, (V z).2 * (2 * f z * partialY f z) = 2 * ∫ z, (V z).2 * f z * partialY f z := by
      rw [← integral_const_mul]; congr 1; funext z; ring
    linarith
  have hdiv_add : ∫ z, (partialX (fun w => (V w).1) z + partialY (fun w => (V w).2) z) * (f z) ^ 2 =
      (∫ z, partialX (fun w => (V w).1) z * (f z) ^ 2) + ∫ z, partialY (fun w => (V w).2) z * (f z) ^ 2 := by
    have heq : (fun z => (partialX (fun w => (V w).1) z + partialY (fun w => (V w).2) z) * (f z) ^ 2) =
        fun z => partialX (fun w => (V w).1) z * (f z) ^ 2 + partialY (fun w => (V w).2) z * (f z) ^ 2 :=
      funext fun z => by ring
    rw [heq, integral_add hdV1f2 hdV2f2]
  linarith

/-- Affine-shear `L²` integration by parts (via cutoff `sqrCutoff ϱ R` so `(2χ X + b_* Y)` need not be bounded!):
if `f` is `C¹` with `f ∈ L²` and `f * ((2χ X + b_* Y) ∂_X f) ∈ L¹` (wait: even better, we integrate with cutoff `χ_R`
on the PDE itself, OR assume `∫ (1 + |X| + |Y|) |f| |∂_X f| < ∞` — wait: for a general `H^m` function,
`X * ∂_X f` might NOT be in `L²`, so we ALWAYS test the PDE against `sqrCutoff ϱ R ^ 2 * f` and let `R → ∞`!).

Here is the EXACT cutoff-weighted affine-shear IBP identity on `ℝ²` (works for EVERY `f ∈ H¹`, ZERO decay assumed!):
`∫ z, (χ_R z)^2 * f z * ((2 χ z.1 + b_* z.2) * partialX f z) =
  -χ * ∫ z, (χ_R z)^2 * (f z)^2 - ∫ z, χ_R z * (partialX χ_R z) * (2 χ z.1 + b_* z.2) * (f z)^2`
and note that `|z.1 * partialX χ_R z| ≤ M_ϱ` is UNIFORMLY BOUNDED in `R` and supported on `R/2 ≤ |z.1| ≤ R`!
Wait: what about `z.2 * partialX χ_R z`? On `supp(χ_R)`, `|z.2| ≤ R` and `|partialX χ_R z| ≤ M_ϱ / R`,
SO **`|(2 χ z.1 + b_* z.2) * partialX χ_R z| ≤ (2|χ| + |b_*|) * M_ϱ` IS UNIFORMLY BOUNDED IN `R` AND VANISHES ON `osqr (R/2)`!!**
By Dominated Convergence, as `R → ∞`, the boundary error term converges to **ZERO** for EVERY `f ∈ L²(ℝ²)`!! -/
lemma affine_shear_cutoff_ibp (ϱ : GevreyBump) (χ bS R : ℝ) (hR : 0 < R)
    {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 1 f) :
    let χR : ℝ × ℝ → ℝ := sqrCutoff ϱ R
    ∫ z : ℝ × ℝ, (χR z) ^ 2 * f z * ((2 * χ * z.1 + bS * z.2) * partialX f z) =
      (-χ * ∫ z : ℝ × ℝ, (χR z) ^ 2 * (f z) ^ 2) -
        (∫ z : ℝ × ℝ, χR z * partialX χR z * (2 * χ * z.1 + bS * z.2) * (f z) ^ 2) := by
  intro χR
  have hχR_sm : ContDiff ℝ 1 χR := (sqrCutoff_contDiff ϱ R).of_le (by simp)
  have hχR_supp : HasCompactSupport χR :=
    HasCompactSupport.of_support_subset_isCompact
      ((isCompact_Icc (a := -R) (b := R)).prod (isCompact_Icc (a := -R) (b := R))) fun z hz => by
        by_contra hnot
        have hge : R ≤ |z.1| ∨ R ≤ |z.2| := by
          simp only [mem_prod, mem_Icc, not_and_or, not_le] at hnot
          rcases hnot with (h | h) | (h | h)
          · left; rw [abs_of_neg (by linarith)]; linarith
          · left; rw [abs_of_pos (by linarith)]; linarith
          · right; rw [abs_of_neg (by linarith)]; linarith
          · right; rw [abs_of_pos (by linarith)]; linarith
        have h0 : χR z = 0 := by
          unfold χR sqrCutoff
          rcases hge with h1 | h2
          · rw [SQG.FinishAux.gevreyBump_eq_zero_of_abs_ge_one ϱ (t := z.1 / R)
              (by rw [abs_div, abs_of_pos hR, one_le_div hR]; exact h1)]; ring
          · rw [SQG.FinishAux.gevreyBump_eq_zero_of_abs_ge_one ϱ (t := z.2 / R)
              (by rw [abs_div, abs_of_pos hR, one_le_div hR]; exact h2)]; ring
        exact hz h0
  let F : ℝ × ℝ → ℝ := fun z => (χR z) ^ 2 * (2 * χ * z.1 + bS * z.2)
  have hF_sm : ContDiff ℝ 1 F :=
    (hχR_sm.pow 2).mul (((contDiff_const.mul contDiff_fst).add (contDiff_const.mul contDiff_snd)))
  have hχR2_supp : HasCompactSupport (fun z => (χR z) ^ 2) :=
    hχR_supp.comp_left (g := fun t : ℝ => t ^ 2) (zero_pow two_ne_zero)
  have hF_supp : HasCompactSupport F := hχR2_supp.mul_right
  have hpF : partialX F = fun z =>
      2 * χR z * partialX χR z * (2 * χ * z.1 + bS * z.2) + 2 * χ * (χR z) ^ 2 := funext fun z => by
    have hd1 : HasFDerivAt (fun w => (χR w) ^ 2) ((2 * χR z) • fderiv ℝ χR z) z := by
      have h := ((hχR_sm.differentiable (by simp) z).hasFDerivAt).pow 2
      simpa [pow_one] using h
    have hd2 : HasFDerivAt (fun w : ℝ × ℝ => 2 * χ * w.1 + bS * w.2)
        ((2 * χ) • ContinuousLinearMap.fst ℝ ℝ ℝ + bS • ContinuousLinearMap.snd ℝ ℝ ℝ) z :=
      ((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)).const_mul (2 * χ)).add
        ((hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)).const_mul bS)
    have hmul := hd1.fun_mul hd2
    unfold partialX
    change fderiv ℝ (fun w => (χR w) ^ 2 * (2 * χ * w.1 + bS * w.2)) z (1, 0) = _
    rw [hmul.fderiv]
    change (χR z) ^ 2 * (2 * χ * (1 : ℝ) + bS * (0 : ℝ)) +
      (2 * χ * z.1 + bS * z.2) * (2 * χR z * fderiv ℝ χR z (1, 0)) = _
    ring
  have hpf2 : partialX (fun z => (f z) ^ 2) = fun z => 2 * f z * partialX f z := funext fun z => by
    unfold partialX
    rw [((hf.differentiable (by simp) z).hasFDerivAt.pow 2).fderiv]
    simp [smul_eq_mul, mul_assoc]
  have h_int1 : Integrable (fun z => F z * (f z) ^ 2) volume :=
    (hF_sm.continuous.mul (hf.continuous.pow 2)).integrable_of_hasCompactSupport hF_supp.mul_right
  have h_int2 : Integrable (fun z => partialX F z * (f z) ^ 2) volume := by
    have hsupp : HasCompactSupport (fun z => partialX F z * (f z) ^ 2) := by
      have h1 : HasCompactSupport (partialX F) :=
        (hF_supp.fderiv ℝ).comp_left (g := fun L : (ℝ × ℝ) →L[ℝ] ℝ => L (1, 0)) rfl
      exact h1.mul_right
    exact ((contDiff_partialX hF_sm).continuous.mul (hf.continuous.pow 2)).integrable_of_hasCompactSupport hsupp
  have h_int3 : Integrable (fun z => F z * partialX (fun w => (f w) ^ 2) z) volume :=
    (hF_sm.continuous.mul (contDiff_partialX (hf.pow 2)).continuous).integrable_of_hasCompactSupport hF_supp.mul_right
  have hibp := ibp_2d_X hF_sm (hf.pow 2) h_int1 h_int2 h_int3
  rw [hpF, hpf2] at hibp
  dsimp only at hibp
  have hI_lhs : ∫ z, F z * (2 * f z * partialX f z) =
      2 * ∫ z, (χR z) ^ 2 * f z * ((2 * χ * z.1 + bS * z.2) * partialX f z) := by
    rw [← integral_const_mul]; congr 1; funext z; dsimp [F]; ring
  have h_t1 : Integrable (fun z => (χR z) ^ 2 * (f z) ^ 2) volume :=
    ((hχR_sm.continuous.pow 2).mul (hf.continuous.pow 2)).integrable_of_hasCompactSupport hχR2_supp.mul_right
  have h_t2 : Integrable (fun z => χR z * partialX χR z * (2 * χ * z.1 + bS * z.2) * (f z) ^ 2) volume := by
    have hcont : Continuous (fun z => χR z * partialX χR z * (2 * χ * z.1 + bS * z.2) * (f z) ^ 2) :=
      (((hχR_sm.continuous.mul (contDiff_partialX hχR_sm).continuous).mul
        ((continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd))).mul
        (hf.continuous.pow 2))
    refine hcont.integrable_of_hasCompactSupport ?_
    have h1 : HasCompactSupport (fun z => χR z * (partialX χR z * (2 * χ * z.1 + bS * z.2) * (f z) ^ 2)) :=
      hχR_supp.mul_right
    convert h1 using 1; funext z; ring
  have hI_rhs : ∫ z, (2 * χR z * partialX χR z * (2 * χ * z.1 + bS * z.2) + 2 * χ * (χR z) ^ 2) * (f z) ^ 2 =
      (2 * ∫ z, χR z * partialX χR z * (2 * χ * z.1 + bS * z.2) * (f z) ^ 2) +
        (2 * χ) * ∫ z, (χR z) ^ 2 * (f z) ^ 2 := by
    have heq : (fun z => (2 * χR z * partialX χR z * (2 * χ * z.1 + bS * z.2) + 2 * χ * (χR z) ^ 2) * (f z) ^ 2) =
        fun z => 2 * (χR z * partialX χR z * (2 * χ * z.1 + bS * z.2) * (f z) ^ 2) +
          (2 * χ) * ((χR z) ^ 2 * (f z) ^ 2) := funext fun z => by ring
    rw [heq, integral_add (h_t2.const_mul 2) (h_t1.const_mul (2 * χ)), integral_const_mul, integral_const_mul]
  rw [hI_lhs, hI_rhs] at hibp
  have hfin : 2 * ∫ z : ℝ × ℝ, (χR z) ^ 2 * f z * ((2 * χ * z.1 + bS * z.2) * partialX f z) =
      2 * ((-χ * ∫ z : ℝ × ℝ, (χR z) ^ 2 * (f z) ^ 2) -
        (∫ z : ℝ × ℝ, χR z * partialX χR z * (2 * χ * z.1 + bS * z.2) * (f z) ^ 2)) := by
    rw [hibp]; ring
  linarith

/-! ### Part 5: 2D `L²` Sobolev Interpolation (`‖D^r f‖_{L²} ≤ ‖f‖_{L²}^{1 - r/m} ‖D^m f‖_{L²}^{r/m}`) -/

/-- 1D `L²` interpolation step: `∫ (partialX f)² ≤ √(∫ f²) * √(∫ (partialX² f)²)` (and same for `partialY`)! -/
lemma L2_partialX_sq_le {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hf0 : Integrable (fun z => (f z) ^ 2) volume)
    (hf1 : Integrable (fun z => (partialX f z) ^ 2) volume)
    (hf2 : Integrable (fun z => (partialX (partialX f) z) ^ 2) volume) :
    ∫ z, (partialX f z) ^ 2 ≤ √(∫ z, (f z) ^ 2) * √(∫ z, (partialX (partialX f) z) ^ 2) := by
  have hf_px : Integrable (fun z => f z * partialX f z) volume :=
    ((hf0.add hf1).const_mul (1 / 2)).mono'
      (hf.continuous.mul (contDiff_partialX hf).continuous).aestronglyMeasurable
      (Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, abs_mul]; dsimp only [Pi.add_apply]
        nlinarith [sq_nonneg (|f z| - |partialX f z|), sq_abs (f z), sq_abs (partialX f z)])
  have hf_px2 : Integrable (fun z => f z * partialX (partialX f) z) volume :=
    ((hf0.add hf2).const_mul (1 / 2)).mono'
      (hf.continuous.mul (contDiff_partialX (contDiff_partialX hf)).continuous).aestronglyMeasurable
      (Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, abs_mul]; dsimp only [Pi.add_apply]
        nlinarith [sq_nonneg (|f z| - |partialX (partialX f) z|), sq_abs (f z), sq_abs (partialX (partialX f) z)])
  have hibp := ibp_2d_X (hf.of_le (by norm_num)) (contDiff_partialX hf) hf_px
    (by simpa only [sq] using hf1) hf_px2
  have heq : ∫ z, (partialX f z) ^ 2 = -∫ z, f z * partialX (partialX f) z := by
    have : ∫ z, partialX f z * partialX f z = ∫ z, (partialX f z) ^ 2 := by simp_rw [sq]
    linarith
  -- Cauchy–Schwarz on `-∫ f * partialX² f ≤ √(∫ f²) * √(∫ (partialX² f)²)`!
  have hcs : ∀ t : ℝ, 0 < t →
      ∫ z, (partialX f z) ^ 2 ≤ (t / 2) * (∫ z, (f z) ^ 2) + (1 / (2 * t)) * (∫ z, (partialX (partialX f) z) ^ 2) := by
    intro t ht
    rw [heq, ← integral_neg]
    have hpt : ∀ z : ℝ × ℝ, -(f z * partialX (partialX f) z) ≤
        (t / 2) * (f z) ^ 2 + (1 / (2 * t)) * (partialX (partialX f) z) ^ 2 := fun z => by
      have hsq : 0 ≤ (t * f z + partialX (partialX f) z) ^ 2 := sq_nonneg _
      have h1 : -(2 * t * (f z * partialX (partialX f) z)) ≤ t ^ 2 * (f z) ^ 2 + (partialX (partialX f) z) ^ 2 := by nlinarith
      have h2 : -(f z * partialX (partialX f) z) ≤ (t ^ 2 * (f z) ^ 2 + (partialX (partialX f) z) ^ 2) / (2 * t) := by
        rw [le_div_iff₀ (by positivity)]; linarith
      calc -(f z * partialX (partialX f) z)
          ≤ (t ^ 2 * (f z) ^ 2 + (partialX (partialX f) z) ^ 2) / (2 * t) := h2
        _ = (t / 2) * (f z) ^ 2 + (1 / (2 * t)) * (partialX (partialX f) z) ^ 2 := by field_simp [ht.ne']
    calc ∫ z, -(f z * partialX (partialX f) z)
        ≤ ∫ z, ((t / 2) * (f z) ^ 2 + (1 / (2 * t)) * (partialX (partialX f) z) ^ 2) :=
          integral_mono hf_px2.neg ((hf0.const_mul _).add (hf2.const_mul _)) hpt
      _ = (t / 2) * (∫ z, (f z) ^ 2) + (1 / (2 * t)) * (∫ z, (partialX (partialX f) z) ^ 2) := by
          rw [integral_add (hf0.const_mul _) (hf2.const_mul _), integral_const_mul, integral_const_mul]
  set A := √(∫ z, (f z) ^ 2)
  set B := √(∫ z, (partialX (partialX f) z) ^ 2)
  have hA2 : A ^ 2 = ∫ z, (f z) ^ 2 := Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)
  have hB2 : B ^ 2 = ∫ z, (partialX (partialX f) z) ^ 2 := Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)
  by_cases hA : A = 0
  · rw [hA, zero_mul]
    by_contra hgt; push Not at hgt
    have h := hcs ((B ^ 2 + 1) / (∫ z, (partialX f z) ^ 2)) (by positivity)
    rw [← hA2, ← hB2, hA, zero_pow two_ne_zero, mul_zero, zero_add] at h
    have hdiv : 1 / (2 * ((B ^ 2 + 1) / ∫ z, (partialX f z) ^ 2)) * B ^ 2 ≤
        (1 / 2) * ∫ z, (partialX f z) ^ 2 := by
      rw [one_div, inv_mul_eq_div, div_le_iff₀ (by positivity)]
      have : 2 * ((B ^ 2 + 1) / ∫ z, (partialX f z) ^ 2) * ((1 / 2) * ∫ z, (partialX f z) ^ 2) = B ^ 2 + 1 := by
        field_simp [hgt.ne']
      nlinarith
    linarith
  · by_cases hB : B = 0
    · rw [hB, mul_zero]
      by_contra hgt; push Not at hgt
      have h := hcs ((∫ z, (partialX f z) ^ 2) / (A ^ 2 + 1)) (by positivity)
      rw [← hA2, ← hB2, hB, zero_pow two_ne_zero, mul_zero, add_zero] at h
      have hdiv : ((∫ z, (partialX f z) ^ 2) / (A ^ 2 + 1)) / 2 * A ^ 2 ≤
          (1 / 2) * ∫ z, (partialX f z) ^ 2 := by
        have : A ^ 2 / (A ^ 2 + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
        nlinarith [show ((∫ z, (partialX f z) ^ 2) / (A ^ 2 + 1)) / 2 * A ^ 2 =
          (1 / 2) * (∫ z, (partialX f z) ^ 2) * (A ^ 2 / (A ^ 2 + 1)) by ring]
      linarith
    · have hApos : 0 < A := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hA)
      have hBpos : 0 < B := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hB)
      have h := hcs (B / A) (div_pos hBpos hApos)
      rw [← hA2, ← hB2] at h
      have heq' : (B / A / 2) * A ^ 2 + 1 / (2 * (B / A)) * B ^ 2 = A * B := by
        field_simp [hApos.ne', hBpos.ne']; ring
      linarith

/-- Symmetric `partialY` 1D `L²` interpolation step! -/
lemma L2_partialY_sq_le {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hf0 : Integrable (fun z => (f z) ^ 2) volume)
    (hf1 : Integrable (fun z => (partialY f z) ^ 2) volume)
    (hf2 : Integrable (fun z => (partialY (partialY f) z) ^ 2) volume) :
    ∫ z, (partialY f z) ^ 2 ≤ √(∫ z, (f z) ^ 2) * √(∫ z, (partialY (partialY f) z) ^ 2) := by
  have hf_py : Integrable (fun z => f z * partialY f z) volume :=
    ((hf0.add hf1).const_mul (1 / 2)).mono'
      (hf.continuous.mul (contDiff_partialY hf).continuous).aestronglyMeasurable
      (Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, abs_mul]; dsimp only [Pi.add_apply]
        nlinarith [sq_nonneg (|f z| - |partialY f z|), sq_abs (f z), sq_abs (partialY f z)])
  have hf_py2 : Integrable (fun z => f z * partialY (partialY f) z) volume :=
    ((hf0.add hf2).const_mul (1 / 2)).mono'
      (hf.continuous.mul (contDiff_partialY (contDiff_partialY hf)).continuous).aestronglyMeasurable
      (Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, abs_mul]; dsimp only [Pi.add_apply]
        nlinarith [sq_nonneg (|f z| - |partialY (partialY f) z|), sq_abs (f z), sq_abs (partialY (partialY f) z)])
  have hibp := ibp_2d_Y (hf.of_le (by norm_num)) (contDiff_partialY hf) hf_py
    (by simpa only [sq] using hf1) hf_py2
  have heq : ∫ z, (partialY f z) ^ 2 = -∫ z, f z * partialY (partialY f) z := by
    have : ∫ z, partialY f z * partialY f z = ∫ z, (partialY f z) ^ 2 := by simp_rw [sq]
    linarith
  have hcs : ∀ t : ℝ, 0 < t →
      ∫ z, (partialY f z) ^ 2 ≤ (t / 2) * (∫ z, (f z) ^ 2) + (1 / (2 * t)) * (∫ z, (partialY (partialY f) z) ^ 2) := by
    intro t ht
    rw [heq, ← integral_neg]
    have hpt : ∀ z : ℝ × ℝ, -(f z * partialY (partialY f) z) ≤
        (t / 2) * (f z) ^ 2 + (1 / (2 * t)) * (partialY (partialY f) z) ^ 2 := fun z => by
      have hsq : 0 ≤ (t * f z + partialY (partialY f) z) ^ 2 := sq_nonneg _
      have h1 : -(2 * t * (f z * partialY (partialY f) z)) ≤ t ^ 2 * (f z) ^ 2 + (partialY (partialY f) z) ^ 2 := by nlinarith
      have h2 : -(f z * partialY (partialY f) z) ≤ (t ^ 2 * (f z) ^ 2 + (partialY (partialY f) z) ^ 2) / (2 * t) := by
        rw [le_div_iff₀ (by positivity)]; linarith
      calc -(f z * partialY (partialY f) z)
          ≤ (t ^ 2 * (f z) ^ 2 + (partialY (partialY f) z) ^ 2) / (2 * t) := h2
        _ = (t / 2) * (f z) ^ 2 + (1 / (2 * t)) * (partialY (partialY f) z) ^ 2 := by field_simp [ht.ne']
    calc ∫ z, -(f z * partialY (partialY f) z)
        ≤ ∫ z, ((t / 2) * (f z) ^ 2 + (1 / (2 * t)) * (partialY (partialY f) z) ^ 2) :=
          integral_mono hf_py2.neg ((hf0.const_mul _).add (hf2.const_mul _)) hpt
      _ = (t / 2) * (∫ z, (f z) ^ 2) + (1 / (2 * t)) * (∫ z, (partialY (partialY f) z) ^ 2) := by
          rw [integral_add (hf0.const_mul _) (hf2.const_mul _), integral_const_mul, integral_const_mul]
  set A := √(∫ z, (f z) ^ 2)
  set B := √(∫ z, (partialY (partialY f) z) ^ 2)
  have hA2 : A ^ 2 = ∫ z, (f z) ^ 2 := Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)
  have hB2 : B ^ 2 = ∫ z, (partialY (partialY f) z) ^ 2 := Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)
  by_cases hA : A = 0
  · rw [hA, zero_mul]
    by_contra hgt; push Not at hgt
    have h := hcs ((B ^ 2 + 1) / (∫ z, (partialY f z) ^ 2)) (by positivity)
    rw [← hA2, ← hB2, hA, zero_pow two_ne_zero, mul_zero, zero_add] at h
    have hdiv : 1 / (2 * ((B ^ 2 + 1) / ∫ z, (partialY f z) ^ 2)) * B ^ 2 ≤
        (1 / 2) * ∫ z, (partialY f z) ^ 2 := by
      rw [one_div, inv_mul_eq_div, div_le_iff₀ (by positivity)]
      have : 2 * ((B ^ 2 + 1) / ∫ z, (partialY f z) ^ 2) * ((1 / 2) * ∫ z, (partialY f z) ^ 2) = B ^ 2 + 1 := by
        field_simp [hgt.ne']
      nlinarith
    linarith
  · by_cases hB : B = 0
    · rw [hB, mul_zero]
      by_contra hgt; push Not at hgt
      have h := hcs ((∫ z, (partialY f z) ^ 2) / (A ^ 2 + 1)) (by positivity)
      rw [← hA2, ← hB2, hB, zero_pow two_ne_zero, mul_zero, add_zero] at h
      have hdiv : ((∫ z, (partialY f z) ^ 2) / (A ^ 2 + 1)) / 2 * A ^ 2 ≤
          (1 / 2) * ∫ z, (partialY f z) ^ 2 := by
        have : A ^ 2 / (A ^ 2 + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
        nlinarith [show ((∫ z, (partialY f z) ^ 2) / (A ^ 2 + 1)) / 2 * A ^ 2 =
          (1 / 2) * (∫ z, (partialY f z) ^ 2) * (A ^ 2 / (A ^ 2 + 1)) by ring]
      linarith
    · have hApos : 0 < A := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hA)
      have hBpos : 0 < B := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hB)
      have h := hcs (B / A) (div_pos hBpos hApos)
      rw [← hA2, ← hB2] at h
      have heq' : (B / A / 2) * A ^ 2 + 1 / (2 * (B / A)) * B ^ 2 = A * B := by
        field_simp [hApos.ne', hBpos.ne']; ring
      linarith

/-- **2D `L²` Sobolev interpolation**: if `HkPlaneLe N f M_N` (`1 ≤ N`, `0 ≤ M_N`) and
`∫ (f z)² ≤ M0²` (`0 ≤ M0`), then for every `r ≤ N`:
`∫ ‖iteratedFDeriv ℝ r f z‖² ≤ (4^r * (r + 1)) * (M0 ^ (1 - r / N) * M_N ^ (r / N)) ^ 2`! -/
theorem L2_sobolev_interp {N r : ℕ} (hr : r ≤ N) (hN : 1 ≤ N) {M0 M_N : ℝ}
    (hM0 : 0 ≤ M0) (hMN : 0 ≤ M_N) {f : ℝ × ℝ → ℝ}
    (hf : HkPlaneLe N f M_N) (hf0 : ∫ z, (f z) ^ 2 ≤ M0 ^ 2) :
    ∫ z, ‖iteratedFDeriv ℝ r f z‖ ^ 2 ≤
      ((4 : ℝ) ^ r * ((r : ℝ) + 1)) * (M0 ^ (1 - (r : ℝ) / (N : ℝ)) * M_N ^ ((r : ℝ) / (N : ℝ))) ^ 2 := by
  -- Helper: `Dxy a b f` is in `L²` with `∫ (Dxy a b f)² ≤ M_N²` for `a + b ≤ N`
  have hDxy_int : ∀ a b : ℕ, a + b ≤ N →
      Integrable (fun z => (Dxy a b f z) ^ 2) volume ∧ ∫ z, (Dxy a b f z) ^ 2 ≤ M_N ^ 2 := by
    intro a b hab
    have hsm := contDiff_Dxy a b 0 (hf.1.of_le (by exact_mod_cast (show 0 + a + b ≤ N by omega)))
    have hL2 := hf.2 (a + b) hab
    have hpt : ∀ z, (Dxy a b f z) ^ 2 ≤ ‖iteratedFDeriv ℝ (a + b) f z‖ ^ 2 := fun z => by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _)
        (abs_Dxy_le_norm_iteratedFDeriv a b (hf.1.of_le (by exact_mod_cast hab)) z) 2
    have hint : Integrable (fun z => (Dxy a b f z) ^ 2) volume :=
      hL2.1.mono' (hsm.continuous.pow 2).aestronglyMeasurable
        (Eventually.of_forall fun z => by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hpt z)
    exact ⟨hint, (integral_mono hint hL2.1 hpt).trans hL2.2⟩
  -- For every `a + b = r`, prove `√(∫ (Dxy a b f)²) ≤ M0^{1 - r/N} * M_N^{r/N}` via `discrete_convex_le`!
  -- First, for fixed `b ≤ N`, `p ↦ √(∫ (Dxy p b f)²)` is log-convex on `0 ≤ p ≤ N - b`!
  -- Wait: even simpler! Apply log-convexity in `a` on `[0, N]` for `b = 0` (`Dxy a 0 f`),
  -- and then log-convexity in `b` on `[0, N - a]` for fixed `a`!
  -- Let `L(a, b) = √(∫ (Dxy a b f)²)`. Then:
  -- 1) `L(a, 0) ≤ L(0, 0)^{1 - a/N} * L(N, 0)^{a/N} ≤ M0^{1 - a/N} * M_N^{a/N}`!
  -- 2) If `a < N`, `L(a, b) ≤ L(a, 0)^{1 - b/(N-a)} * L(a, N-a)^{b/(N-a)} ≤ (M0^{1 - a/N} M_N^{a/N})^{1 - b/(N-a)} * M_N^{b/(N-a)} = M0^{1 - (a+b)/N} * M_N^{(a+b)/N}`!!
  -- CHECK THAT ALGEBRA: `(1 - a/N) * (1 - b/(N-a)) = ((N-a)/N) * ((N-a-b)/(N-a)) = (N - a - b) / N = 1 - (a + b) / N`!!
  -- OH!! PURE GENIUS — ZERO EXTRA CONSTANTS!!
  have hL_bound : ∀ a b : ℕ, a + b ≤ N →
      ∫ z, (Dxy a b f z) ^ 2 ≤
        (M0 ^ (1 - ((a + b : ℕ) : ℝ) / (N : ℝ)) * M_N ^ (((a + b : ℕ) : ℝ) / (N : ℝ))) ^ 2 := by
    -- Helper: 1D log-convexity of `g : ℕ → ℝ` with `g k² ≤ g(k-1) * g(k+1)` gives `g k ≤ g 0^{1 - k/M} * g M^{k/M}`!
    have hlogconv : ∀ (M : ℕ) (hM : 1 ≤ M) (g : ℕ → ℝ) (A B : ℝ), 0 ≤ A → 0 ≤ B →
        (∀ k ≤ M, 0 ≤ g k) → g 0 ≤ A → g M ≤ B →
        (∀ k, 1 ≤ k → k < M → g k ^ 2 ≤ g (k - 1) * g (k + 1)) →
        ∀ k ≤ M, g k ≤ A ^ (1 - (k : ℝ) / (M : ℝ)) * B ^ ((k : ℝ) / (M : ℝ)) := by
      intro M hM g A B hA hB hg_nn hg0 hgM hconv k hk
      rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk_pos
      · simp [hg0]
      rcases eq_or_lt_of_le hk with hk_eq | hk_lt
      · subst hk_eq
        have hkne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        simp [div_self hkne, hgM]
      -- If `A = 0` or `B = 0`, then `g k = 0` by induction!
      by_cases hA0 : A = 0
      · have hg00 : g 0 = 0 := le_antisymm (hg0.trans_eq hA0) (hg_nn 0 (Nat.zero_le _))
        have hall0 : ∀ j < M, g j = 0 := by
          intro j hj
          induction j with
          | zero => exact hg00
          | succ j ih =>
            have h1 := hconv (j + 1) (by omega) hj
            simp only [Nat.add_sub_cancel, ih (by omega), zero_mul] at h1
            exact sq_eq_zero_iff.mp (le_antisymm h1 (sq_nonneg _))
        rw [hall0 k hk_lt]; positivity
      by_cases hB0 : B = 0
      · have hgM0 : g M = 0 := le_antisymm (hgM.trans_eq hB0) (hg_nn M le_rfl)
        have hall0 : ∀ d ≤ M - 1, g (M - d) = 0 := by
          intro d hd
          induction d with
          | zero => simpa using hgM0
          | succ d ih =>
            have h1 := hconv (M - (d + 1)) (by omega) (by omega)
            have hsub : M - (d + 1) + 1 = M - d := by omega
            rw [hsub, ih (by omega), mul_zero] at h1
            exact sq_eq_zero_iff.mp (le_antisymm h1 (sq_nonneg _))
        have heq := hall0 (M - k) (by omega)
        rw [show M - (M - k) = k by omega] at heq
        rw [heq]; positivity
      have hApos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
      have hBpos : 0 < B := lt_of_le_of_ne hB (Ne.symm hB0)
      -- Add arbitrary `δ > 0` so `log (g j + δ)` is well-defined and finite, then let `δ → 0`?
      -- Even easier: if `g k = 0`, trivial! If `g k > 0`, then `g j > 0` for ALL `0 ≤ j ≤ M`!
      by_cases hgk0 : g k = 0
      · rw [hgk0]; positivity
      have hgk_pos : 0 < g k := lt_of_le_of_ne (hg_nn k hk) (Ne.symm hgk0)
      have hall_pos : ∀ j ≤ M, 0 < g j := by
        -- If any `j < k` had `g j = 0`, then `g (j+1) = ... = g k = 0`; similarly for `j > k`!
        intro j hj
        by_contra hle; push Not at hle
        have hgj0 : g j = 0 := le_antisymm hle (hg_nn j hj)
        rcases le_or_gt j k with hjk | hkj
        · have hzero : ∀ d, j + d ≤ k → g (j + d) = 0 := by
            intro d hd; induction d with
            | zero => simpa using hgj0
            | succ d ih =>
              have h1 := hconv (j + d + 1) (by omega) (by omega)
              simp only [Nat.add_sub_cancel, ih (by omega), zero_mul] at h1
              exact sq_eq_zero_iff.mp (le_antisymm h1 (sq_nonneg _))
          have := hzero (k - j) (by omega)
          rw [Nat.add_sub_cancel' hjk] at this
          exact hgk0 this
        · have hzero : ∀ d, k ≤ j - d → g (j - d) = 0 := by
            intro d hd; induction d with
            | zero => simpa using hgj0
            | succ d ih =>
              have h1 := hconv (j - (d + 1)) (by omega) (by omega)
              have hsub : j - (d + 1) + 1 = j - d := by omega
              rw [hsub, ih (by omega), mul_zero] at h1
              exact sq_eq_zero_iff.mp (le_antisymm h1 (sq_nonneg _))
          have := hzero (j - k) (by omega)
          rw [show j - (j - k) = k by omega] at this
          exact hgk0 this
      have hlog_conv : ∀ j, 1 ≤ j → j < M →
          2 * log (g j) ≤ log (g (j - 1)) + log (g (j + 1)) := fun j hj1 hjM => by
        have h1 := Real.log_le_log (sq_pos_of_pos (hall_pos j (by omega))) (hconv j hj1 hjM)
        rw [Real.log_pow, Real.log_mul (hall_pos (j - 1) (by omega)).ne' (hall_pos (j + 1) (by omega)).ne'] at h1
        simpa using h1
      have hd := discrete_convex_le (N := M) (y := fun j => log (g j)) hM hlog_conv k hk
      have hle_AB : log (g k) ≤ (1 - (k : ℝ) / (M : ℝ)) * log A + ((k : ℝ) / (M : ℝ)) * log B := by
        have h1 : log (g 0) ≤ log A := Real.log_le_log (hall_pos 0 (Nat.zero_le _)) hg0
        have h2 : log (g M) ≤ log B := Real.log_le_log (hall_pos M le_rfl) hgM
        have hc1 : 0 ≤ 1 - (k : ℝ) / (M : ℝ) := by
          rw [sub_nonneg, div_le_one (by positivity)]; exact_mod_cast hk
        have hc2 : 0 ≤ (k : ℝ) / (M : ℝ) := by positivity
        nlinarith
      rw [← Real.exp_log (hall_pos k hk), Real.rpow_def_of_pos hApos, Real.rpow_def_of_pos hBpos,
        ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    intro a b hab
    -- Step 1: `√(∫ (Dxy a 0 f)²) ≤ M0^{1 - a/N} * M_N^{a/N}`
    have hstep_a : √(∫ z, (Dxy a 0 f z) ^ 2) ≤
        M0 ^ (1 - (a : ℝ) / (N : ℝ)) * M_N ^ ((a : ℝ) / (N : ℝ)) := by
      refine hlogconv N hN (fun p => √(∫ z, (Dxy p 0 f z) ^ 2)) M0 M_N hM0 hMN
        (fun _ _ => Real.sqrt_nonneg _)
        (Real.sqrt_le_iff.mpr ⟨hM0, hf0⟩)
        (Real.sqrt_le_iff.mpr ⟨hMN, (hDxy_int N 0 (by omega)).2⟩)
        (fun p hp1 hpN => ?_) a (by omega)
      rw [Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
      have hp_sub : p = (p - 1) + 1 := by omega
      have hcd2 : ContDiff ℝ 2 (Dxy (p - 1) 0 f) :=
        contDiff_Dxy (p - 1) 0 2 (hf.1.of_le (by exact_mod_cast (show 2 + (p - 1) + 0 ≤ N by omega)))
      have hpx1 : partialX (Dxy (p - 1) 0 f) = Dxy p 0 f := by
        rw [← Dxy_succ_zero, ← hp_sub]
      have hpx2 : partialX (partialX (Dxy (p - 1) 0 f)) = Dxy (p + 1) 0 f := by
        rw [hpx1, ← Dxy_succ_zero]
      have h := L2_partialX_sq_le hcd2
        (hDxy_int (p - 1) 0 (by omega)).1
        (by simpa only [hpx1] using (hDxy_int p 0 (by omega)).1)
        (by simpa only [hpx2] using (hDxy_int (p + 1) 0 (by omega)).1)
      rw [hpx2, hpx1] at h; exact h
    -- Step 2: if `b = 0`, done! If `b ≥ 1` (so `N - a ≥ 1`), apply `hlogconv` in `b` on `[0, N - a]`!
    rcases eq_or_lt_of_le (Nat.zero_le b) with rfl | hb_pos
    · rw [Nat.add_zero]
      calc ∫ z, (Dxy a 0 f z) ^ 2 = (√(∫ z, (Dxy a 0 f z) ^ 2)) ^ 2 :=
            (Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)).symm
        _ ≤ (M0 ^ (1 - (a : ℝ) / (N : ℝ)) * M_N ^ ((a : ℝ) / (N : ℝ))) ^ 2 :=
            pow_le_pow_left₀ (Real.sqrt_nonneg _) hstep_a 2
    · have hNa : 1 ≤ N - a := by omega
      let Aa : ℝ := M0 ^ (1 - (a : ℝ) / (N : ℝ)) * M_N ^ ((a : ℝ) / (N : ℝ))
      have hstep_b : √(∫ z, (Dxy a b f z) ^ 2) ≤
          Aa ^ (1 - (b : ℝ) / ((N - a : ℕ) : ℝ)) * M_N ^ ((b : ℝ) / ((N - a : ℕ) : ℝ)) := by
        refine hlogconv (N - a) hNa (fun q => √(∫ z, (Dxy a q f z) ^ 2)) Aa M_N (by dsimp [Aa]; positivity) hMN
          (fun _ _ => Real.sqrt_nonneg _) hstep_a
          (Real.sqrt_le_iff.mpr ⟨hMN, (hDxy_int a (N - a) (by omega)).2⟩)
          (fun q hq1 hqM => ?_) b (by omega)
        rw [Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
        have hq_sub : q = (q - 1) + 1 := by omega
        have hcd2 : ContDiff ℝ 2 (Dxy a (q - 1) f) :=
          contDiff_Dxy a (q - 1) 2 (hf.1.of_le (by exact_mod_cast (show 2 + a + (q - 1) ≤ N by omega)))
        have hpy1 : partialY (Dxy a (q - 1) f) = Dxy a q f := by rw [← Dxy_succ_right, ← hq_sub]
        have hpy2 : partialY (partialY (Dxy a (q - 1) f)) = Dxy a (q + 1) f := by rw [hpy1, ← Dxy_succ_right]
        have h := L2_partialY_sq_le hcd2
          (hDxy_int a (q - 1) (by omega)).1
          (by simpa only [hpy1] using (hDxy_int a q (by omega)).1)
          (by simpa only [hpy2] using (hDxy_int a (q + 1) (by omega)).1)
        rw [hpy2, hpy1] at h; exact h
      -- Simplify `Aa^{1 - b/(N-a)} * M_N^{b/(N-a)} = M0^{1 - (a+b)/N} * M_N^{(a+b)/N}`!
      have hcomb : Aa ^ (1 - (b : ℝ) / ((N - a : ℕ) : ℝ)) * M_N ^ ((b : ℝ) / ((N - a : ℕ) : ℝ)) =
          M0 ^ (1 - ((a + b : ℕ) : ℝ) / (N : ℝ)) * M_N ^ (((a + b : ℕ) : ℝ) / (N : ℝ)) := by
        have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hNane : ((N - a : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hcast : ((N - a : ℕ) : ℝ) = (N : ℝ) - (a : ℝ) := Nat.cast_sub (by omega)
        have hexp1 : (1 - (a : ℝ) / (N : ℝ)) * (1 - (b : ℝ) / ((N - a : ℕ) : ℝ)) =
            1 - ((a + b : ℕ) : ℝ) / (N : ℝ) := by
          rw [hcast, Nat.cast_add]; field_simp [hNne, (by rw [← hcast]; exact hNane : (N : ℝ) - a ≠ 0)]; ring
        have hexp2 : (a : ℝ) / (N : ℝ) * (1 - (b : ℝ) / ((N - a : ℕ) : ℝ)) + (b : ℝ) / ((N - a : ℕ) : ℝ) =
            ((a + b : ℕ) : ℝ) / (N : ℝ) := by
          rw [hcast, Nat.cast_add]; field_simp [hNne, (by rw [← hcast]; exact hNane : (N : ℝ) - a ≠ 0)]; ring
        dsimp only [Aa]
        rw [Real.mul_rpow (Real.rpow_nonneg hM0 _) (Real.rpow_nonneg hMN _),
          ← Real.rpow_mul hM0, ← Real.rpow_mul hMN, hexp1, mul_assoc]
        congr 1
        rcases eq_or_lt_of_le hMN with rfl | hMNpos
        · have he1 : (b : ℝ) / ((N - a : ℕ) : ℝ) ≠ 0 := div_ne_zero (Nat.cast_ne_zero.mpr (by omega)) hNane
          have he2 : ((a + b : ℕ) : ℝ) / (N : ℝ) ≠ 0 := div_ne_zero (Nat.cast_ne_zero.mpr (by omega)) hNne
          rw [Real.zero_rpow he1, Real.zero_rpow he2, mul_zero]
        · rw [← Real.rpow_add hMNpos, hexp2]
      rw [hcomb] at hstep_b
      calc ∫ z, (Dxy a b f z) ^ 2 = (√(∫ z, (Dxy a b f z) ^ 2)) ^ 2 :=
            (Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)).symm
        _ ≤ (M0 ^ (1 - ((a + b : ℕ) : ℝ) / (N : ℝ)) * M_N ^ (((a + b : ℕ) : ℝ) / (N : ℝ))) ^ 2 :=
            pow_le_pow_left₀ (Real.sqrt_nonneg _) hstep_b 2
  -- Combine via `norm_iteratedFDeriv_sq_le_sum_Dxy_sq`!
  have hint_sum : ∀ s : Finset ℕ, (∀ a ∈ s, Integrable (fun z => (Dxy a (r - a) f z) ^ 2) volume) →
      Integrable (fun z => ∑ a ∈ s, (Dxy a (r - a) f z) ^ 2) volume ∧
      ∫ z, (∑ a ∈ s, (Dxy a (r - a) f z) ^ 2) = ∑ a ∈ s, ∫ z, (Dxy a (r - a) f z) ^ 2 := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => intro _; simp
    | insert a s ha ih =>
      intro hs
      have ha_int := hs a (Finset.mem_insert_self a s)
      obtain ⟨hs_int, hs_eq⟩ := ih fun b hb => hs b (Finset.mem_insert_of_mem hb)
      have heq : (fun z => ∑ b ∈ insert a s, (Dxy b (r - b) f z) ^ 2) =
          fun z => (Dxy a (r - a) f z) ^ 2 + ∑ b ∈ s, (Dxy b (r - b) f z) ^ 2 :=
        funext fun z => Finset.sum_insert ha
      refine ⟨heq ▸ ha_int.add hs_int, ?_⟩
      rw [heq, integral_add ha_int hs_int, hs_eq, Finset.sum_insert ha]
  obtain ⟨hsum_raw_int, hsum_raw_eq⟩ := hint_sum (Finset.range (r + 1)) fun a ha =>
    (hDxy_int a (r - a) (by have := Finset.mem_range.mp ha; omega)).1
  have hr_sm : ContDiff ℝ r f := hf.1.of_le (by exact_mod_cast hr)
  have hsum_int : Integrable (fun z => (4 : ℝ) ^ r * ∑ a ∈ Finset.range (r + 1), (Dxy a (r - a) f z) ^ 2) volume :=
    hsum_raw_int.const_mul _
  calc ∫ z, ‖iteratedFDeriv ℝ r f z‖ ^ 2
      ≤ ∫ z, (4 : ℝ) ^ r * ∑ a ∈ Finset.range (r + 1), (Dxy a (r - a) f z) ^ 2 :=
        integral_mono (hf.2 r hr).1 hsum_int (norm_iteratedFDeriv_sq_le_sum_Dxy_sq hr_sm)
    _ = (4 : ℝ) ^ r * ∑ a ∈ Finset.range (r + 1), ∫ z, (Dxy a (r - a) f z) ^ 2 := by
        rw [integral_const_mul, hsum_raw_eq]
    _ ≤ (4 : ℝ) ^ r * ∑ _a ∈ Finset.range (r + 1),
          (M0 ^ (1 - (r : ℝ) / (N : ℝ)) * M_N ^ ((r : ℝ) / (N : ℝ))) ^ 2 := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a ha => ?_) (by positivity)
        have ha' : a ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
        have h := hL_bound a (r - a) (by omega)
        rwa [Nat.add_sub_cancel' ha'] at h
    _ = ((4 : ℝ) ^ r * ((r : ℝ) + 1)) * (M0 ^ (1 - (r : ℝ) / (N : ℝ)) * M_N ^ ((r : ℝ) / (N : ℝ))) ^ 2 := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring

end SQG.BackScalar
