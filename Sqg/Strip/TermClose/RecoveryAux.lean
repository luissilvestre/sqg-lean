/-
`sqg.tex`, Section 10.2 (`p:terminal`, lines 2082–2121):
Auxiliary Hilbert/Parseval machinery, exact `H^i_j` weak-derivative and projection calculus on
`FullGalH`, master Leibniz commutator estimate, 1D periodic transport integration by parts,
flat-operator horizontal/triangular `L²` energy estimates (via `GkerTriangular`), and `H^i`
bounds on `liftZGal` in terms of `ranP`.

Strictly upstream of `Sqg/Strip/Terminal.lean`; zero local `sorry`s.
-/
import Sqg.Strip.TermClose.HighL2

set_option maxSynthPendingDepth 3

open Real Set MeasureTheory Filter Topology
open scoped ContDiff RealInnerProductSpace NNReal ENNReal BigOperators Classical

noncomputable section

namespace SQG.TermClose

open SQG SQG.Cyl SQG.PassageAux

/-! ### Private Finset-sum helpers -/

private lemma continuous_sum_ra {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have heq : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x :=
      funext fun x => Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma intervalIntegral_sum_ra {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (a b : ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∫ x in a..b, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  have hint_all : ∀ t : Finset ι, (∀ i ∈ t, IntervalIntegrable (f i) volume a b) →
      IntervalIntegrable (fun x => ∑ i ∈ t, f i x) volume a b := by
    intro t
    induction t using Finset.induction_on with
    | empty => intro _; simp
    | insert j u hj ihu =>
      intro htu
      have h1 : (fun x => ∑ i ∈ insert j u, f i x) = fun x => f j x + ∑ i ∈ u, f i x :=
        funext fun x => Finset.sum_insert hj
      rw [h1]
      exact (htu j (Finset.mem_insert_self j u)).add (ihu fun i hi => htu i (Finset.mem_insert_of_mem hi))
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    have heq : (fun x => ∑ i ∈ insert k s, f i x) = fun x => f k x + ∑ i ∈ s, f i x :=
      funext fun x => Finset.sum_insert hk
    rw [heq, intervalIntegral.integral_add (hf k (Finset.mem_insert_self k s))
        (hint_all s fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi), Finset.sum_insert hk]

private lemma integrable_sum_ra {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x => ∑ i ∈ s, f i x) μ := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have heq : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x :=
      funext fun x => Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma integral_sum_ra {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have heq : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x :=
      funext fun x => Finset.sum_insert ha
    rw [heq, integral_add (hf a (Finset.mem_insert_self a s))
        (integrable_sum_ra s f fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi), Finset.sum_insert ha]

private lemma memLp_sum_ra {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, MemLp (f i) 2 μ) :
    MemLp (fun x => ∑ i ∈ s, f i x) 2 μ := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have heq : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x :=
      funext fun x => Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma dxyRaw_zero_left_eq (b : ℕ) {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (x y : ℝ) :
    dxyRaw 0 b φ (x, y) = iteratedDeriv b (fun t => φ (x, t)) y := by
  induction b generalizing y with
  | zero => simp [dxyRaw_zero_zero, iteratedDeriv_zero]
  | succ b ih =>
    rw [dxyRaw_eq_deriv_y 0 b hφ (x, y), iteratedDeriv_succ]
    have hfun : (fun t => dxyRaw 0 b φ (x, t)) = iteratedDeriv b (fun t => φ (x, t)) :=
      funext fun t => ih t
    rw [hfun]

/-! ### Part 1: Exact `H^i_j` Parseval energy and `FullL2H` inner-product calculus on `FullGalH` -/

/-- Exact `L²` norm squared of `∂_x^a ∂_y^b (fullGalSynth N K r U)` via Parseval on modes `0..K`. -/
def fullGalDxySq {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi) (N K r a b : ℕ)
    (U : FullGalH lo hi K r) : ℝ :=
  (if a = 0 then 2 * π * (N : ℝ) * ‖H1D.derivL2CLM hlo hlt r b U.1‖ ^ 2 else 0) +
  π * (N : ℝ) * ∑ n : {n : ℕ // n ∈ Finset.Icc 1 K},
    ((n.1 : ℝ) / (N : ℝ)) ^ (2 * a) *
      (‖H1D.derivL2CLM hlo hlt r b (U.2 n).1‖ ^ 2 +
       ‖H1D.derivL2CLM hlo hlt r b (U.2 n).2‖ ^ 2)

/-- Exact `H^i_j` Parseval norm squared on `FullGalH lo hi K r` matching `hmSqRaw`. -/
def fullGalHmJSq {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi) (N K r i j : ℕ)
    (U : FullGalH lo hi K r) : ℝ :=
  ∑ a ∈ Finset.range (i + 1), ∑ b ∈ Finset.range (min j (i - a) + 1),
    fullGalDxySq hlo hlt N K r a b U

/-- Exact horizontal weighted `L²` norm squared of `∂_x^a (wtdFn P (fullGalSynth N K r U))`. -/
def fullGalWtdDxSq {P : Profile} (hP : P.IsStrip) (N K r a : ℕ)
    (U : FullGalH P.lo P.hi K r) : ℝ :=
  (if a = 0 then 2 * π * (N : ℝ) * ‖wtdH1DCLM hP r U.1‖ ^ 2 else 0) +
  π * (N : ℝ) * ∑ n : {n : ℕ // n ∈ Finset.Icc 1 K},
    ((n.1 : ℝ) / (N : ℝ)) ^ (2 * a) *
      (‖wtdH1DCLM hP r (U.2 n).1‖ ^ 2 + ‖wtdH1DCLM hP r (U.2 n).2‖ ^ 2)

/-- Exact horizontal `H^i_x L²_y` weighted norm squared `∑_{a=0}^i ‖∂_x^a (wtdFn f)‖_{L²}^2`. -/
def fullGalWtdHorizSq {P : Profile} (hP : P.IsStrip) (N K r i : ℕ)
    (U : FullGalH P.lo P.hi K r) : ℝ :=
  ∑ a ∈ Finset.range (i + 1), fullGalWtdDxSq hP N K r a U

lemma fullGalDxySq_nonneg {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi) (N K r a b : ℕ)
    (U : FullGalH lo hi K r) : 0 ≤ fullGalDxySq hlo hlt N K r a b U := by
  unfold fullGalDxySq
  have h1 : 0 ≤ if a = 0 then 2 * π * (N : ℝ) * ‖H1D.derivL2CLM hlo hlt r b U.1‖ ^ 2 else 0 := by
    split_ifs <;> positivity
  have h2 : 0 ≤ π * (N : ℝ) * ∑ n : {n : ℕ // n ∈ Finset.Icc 1 K},
      ((n.1 : ℝ) / (N : ℝ)) ^ (2 * a) *
        (‖H1D.derivL2CLM hlo hlt r b (U.2 n).1‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt r b (U.2 n).2‖ ^ 2) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)
  linarith

lemma fullGalHmJSq_nonneg {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi) (N K r i j : ℕ)
    (U : FullGalH lo hi K r) : 0 ≤ fullGalHmJSq hlo hlt N K r i j U :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => fullGalDxySq_nonneg hlo hlt N K r _ _ U

lemma fullGalWtdDxSq_nonneg {P : Profile} (hP : P.IsStrip) (N K r a : ℕ)
    (U : FullGalH P.lo P.hi K r) : 0 ≤ fullGalWtdDxSq hP N K r a U := by
  unfold fullGalWtdDxSq
  have h1 : 0 ≤ if a = 0 then 2 * π * (N : ℝ) * ‖wtdH1DCLM hP r U.1‖ ^ 2 else 0 := by
    split_ifs <;> positivity
  have h2 : 0 ≤ π * (N : ℝ) * ∑ n : {n : ℕ // n ∈ Finset.Icc 1 K},
      ((n.1 : ℝ) / (N : ℝ)) ^ (2 * a) *
        (‖wtdH1DCLM hP r (U.2 n).1‖ ^ 2 + ‖wtdH1DCLM hP r (U.2 n).2‖ ^ 2) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)
  linarith

lemma fullGalWtdHorizSq_nonneg {P : Profile} (hP : P.IsStrip) (N K r i : ℕ)
    (U : FullGalH P.lo P.hi K r) : 0 ≤ fullGalWtdHorizSq hP N K r i U :=
  Finset.sum_nonneg fun _ _ => fullGalWtdDxSq_nonneg hP N K r _ U

lemma fullGalDxySq_le_hmJSq {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi) {N K r i j a b : ℕ}
    (hab : a + b ≤ i) (hb : b ≤ j) (U : FullGalH lo hi K r) :
    fullGalDxySq hlo hlt N K r a b U ≤ fullGalHmJSq hlo hlt N K r i j U := by
  unfold fullGalHmJSq
  have ha_mem : a ∈ Finset.range (i + 1) := Finset.mem_range.2 (by omega)
  have hb_mem : b ∈ Finset.range (min j (i - a) + 1) := Finset.mem_range.2 (by omega)
  have hinner : fullGalDxySq hlo hlt N K r a b U ≤
      ∑ b' ∈ Finset.range (min j (i - a) + 1), fullGalDxySq hlo hlt N K r a b' U :=
    Finset.single_le_sum (fun b' _ => fullGalDxySq_nonneg hlo hlt N K r a b' U) hb_mem
  exact hinner.trans (Finset.single_le_sum
    (fun a' _ => Finset.sum_nonneg fun b' _ => fullGalDxySq_nonneg hlo hlt N K r a' b' U) ha_mem)

lemma fullGalHmJSq_mono_j {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi) {N K r i j₁ j₂ : ℕ}
    (hj : j₁ ≤ j₂) (U : FullGalH lo hi K r) :
    fullGalHmJSq hlo hlt N K r i j₁ U ≤ fullGalHmJSq hlo hlt N K r i j₂ U := by
  unfold fullGalHmJSq
  refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum_of_subset_of_nonneg ?_
    (fun b _ _ => fullGalDxySq_nonneg hlo hlt N K r a b U)
  intro b hb; rw [Finset.mem_range] at hb ⊢; omega

lemma continuous_fullGalDxySq {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi) (N K r a b : ℕ) :
    Continuous (fullGalDxySq hlo hlt N K r a b) := by
  unfold fullGalDxySq
  have h1 : Continuous (fun U : FullGalH lo hi K r =>
      if a = 0 then 2 * π * (N : ℝ) * ‖H1D.derivL2CLM hlo hlt r b U.1‖ ^ 2 else 0) := by
    split_ifs
    · exact continuous_const.mul (((H1D.derivL2CLM hlo hlt r b).continuous.comp continuous_fst).norm.pow 2)
    · exact continuous_const
  have h2 : Continuous (fun U : FullGalH lo hi K r =>
      ∑ n : {n : ℕ // n ∈ Finset.Icc 1 K},
        ((n.1 : ℝ) / (N : ℝ)) ^ (2 * a) *
          (‖H1D.derivL2CLM hlo hlt r b (U.2 n).1‖ ^ 2 +
           ‖H1D.derivL2CLM hlo hlt r b (U.2 n).2‖ ^ 2)) :=
    continuous_sum_ra Finset.univ _ fun n _ => continuous_const.mul
      ((((H1D.derivL2CLM hlo hlt r b).continuous.comp
        (continuous_fst.comp ((continuous_apply n).comp continuous_snd))).norm.pow 2).add
       (((H1D.derivL2CLM hlo hlt r b).continuous.comp
        (continuous_snd.comp ((continuous_apply n).comp continuous_snd))).norm.pow 2))
  exact h1.add (continuous_const.mul h2)

lemma continuous_fullGalHmJSq {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi) (N K r i j : ℕ) :
    Continuous (fullGalHmJSq hlo hlt N K r i j) :=
  continuous_sum_ra _ _ fun a _ => continuous_sum_ra _ _ fun b _ =>
    continuous_fullGalDxySq hlo hlt N K r a b

lemma continuous_fullGalWtdHorizSq {P : Profile} (hP : P.IsStrip) (N K r i : ℕ) :
    Continuous (fullGalWtdHorizSq hP N K r i) := by
  unfold fullGalWtdHorizSq fullGalWtdDxSq
  refine continuous_sum_ra _ _ fun a _ => ?_
  have h1 : Continuous (fun U : FullGalH P.lo P.hi K r =>
      if a = 0 then 2 * π * (N : ℝ) * ‖wtdH1DCLM hP r U.1‖ ^ 2 else 0) := by
    split_ifs
    · exact continuous_const.mul (((wtdH1DCLM hP r).continuous.comp continuous_fst).norm.pow 2)
    · exact continuous_const
  have h2 : Continuous (fun U : FullGalH P.lo P.hi K r =>
      ∑ n : {n : ℕ // n ∈ Finset.Icc 1 K},
        ((n.1 : ℝ) / (N : ℝ)) ^ (2 * a) *
          (‖wtdH1DCLM hP r (U.2 n).1‖ ^ 2 + ‖wtdH1DCLM hP r (U.2 n).2‖ ^ 2)) :=
    continuous_sum_ra Finset.univ _ fun n _ => continuous_const.mul
      ((((wtdH1DCLM hP r).continuous.comp
        (continuous_fst.comp ((continuous_apply n).comp continuous_snd))).norm.pow 2).add
       (((wtdH1DCLM hP r).continuous.comp
        (continuous_snd.comp ((continuous_apply n).comp continuous_snd))).norm.pow 2))
  exact h1.add (continuous_const.mul h2)

/-- Iterate of `fullGalDxCLM` as a continuous linear map on `FullGalH`. -/
def fullGalDxPowCLM {lo hi : ℝ} (N K r : ℕ) : ℕ →
    FullGalH lo hi K r →L[ℝ] FullGalH lo hi K r
  | 0 => ContinuousLinearMap.id ℝ _
  | a + 1 => (fullGalDxCLM N K r).comp (fullGalDxPowCLM N K r a)

lemma fullGalDxPowCLM_zero {lo hi : ℝ} (N K r : ℕ) (U : FullGalH lo hi K r) :
    fullGalDxPowCLM N K r 0 U = U := rfl

lemma fullGalDxPowCLM_succ {lo hi : ℝ} (N K r a : ℕ) (U : FullGalH lo hi K r) :
    fullGalDxPowCLM N K r (a + 1) U = fullGalDxCLM N K r (fullGalDxPowCLM N K r a U) := rfl

lemma fullGalDxPowCLM_fst {lo hi : ℝ} (N K r a : ℕ) (U : FullGalH lo hi K r) :
    (fullGalDxPowCLM N K r a U).1 = if a = 0 then U.1 else 0 := by
  cases a with
  | zero => rfl
  | succ a => rfl

lemma fullGalDxCLM_snd_apply {lo hi : ℝ} (N K r : ℕ) (U : FullGalH lo hi K r)
    (n : {n : ℕ // n ∈ Finset.Icc 1 K}) :
    (fullGalDxCLM N K r U).2 n =
      (((n.1 : ℝ) / (N : ℝ)) • (U.2 n).2, -((n.1 : ℝ) / (N : ℝ)) • (U.2 n).1) := rfl

/-- Exact scaling of per-mode `H1D` derivative norm-squared under `fullGalDxPowCLM`. -/
lemma fullGalDxPowCLM_mode_deriv_norm_sq {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi)
    (N K r a b : ℕ) (U : FullGalH lo hi K r) (n : {n : ℕ // n ∈ Finset.Icc 1 K}) :
    ‖H1D.derivL2CLM hlo hlt r b ((fullGalDxPowCLM N K r a U).2 n).1‖ ^ 2 +
    ‖H1D.derivL2CLM hlo hlt r b ((fullGalDxPowCLM N K r a U).2 n).2‖ ^ 2 =
      ((n.1 : ℝ) / (N : ℝ)) ^ (2 * a) *
        (‖H1D.derivL2CLM hlo hlt r b (U.2 n).1‖ ^ 2 +
         ‖H1D.derivL2CLM hlo hlt r b (U.2 n).2‖ ^ 2) := by
  induction a with
  | zero => simp [fullGalDxPowCLM]
  | succ a ih =>
    rw [fullGalDxPowCLM_succ, fullGalDxCLM_snd_apply]
    simp only [map_smul, norm_smul, Real.norm_eq_abs, abs_neg, mul_pow, sq_abs]
    have hpow : ((n.1 : ℝ) / (N : ℝ)) ^ (2 * (a + 1)) =
        ((n.1 : ℝ) / (N : ℝ)) ^ 2 * ((n.1 : ℝ) / (N : ℝ)) ^ (2 * a) := by
      rw [show 2 * (a + 1) = 2 + 2 * a by omega, pow_add]
    rw [hpow, ← mul_add, add_comm, ih]; ring

/-- Exact scaling of per-mode `wtdH1DCLM` norm-squared under `fullGalDxPowCLM`. -/
lemma fullGalDxPowCLM_mode_wtd_norm_sq {P : Profile} (hP : P.IsStrip)
    (N K r a : ℕ) (U : FullGalH P.lo P.hi K r) (n : {n : ℕ // n ∈ Finset.Icc 1 K}) :
    ‖wtdH1DCLM hP r ((fullGalDxPowCLM N K r a U).2 n).1‖ ^ 2 +
    ‖wtdH1DCLM hP r ((fullGalDxPowCLM N K r a U).2 n).2‖ ^ 2 =
      ((n.1 : ℝ) / (N : ℝ)) ^ (2 * a) *
        (‖wtdH1DCLM hP r (U.2 n).1‖ ^ 2 + ‖wtdH1DCLM hP r (U.2 n).2‖ ^ 2) := by
  induction a with
  | zero => simp [fullGalDxPowCLM]
  | succ a ih =>
    rw [fullGalDxPowCLM_succ, fullGalDxCLM_snd_apply]
    simp only [map_smul, norm_smul, Real.norm_eq_abs, abs_neg, mul_pow, sq_abs]
    have hpow : ((n.1 : ℝ) / (N : ℝ)) ^ (2 * (a + 1)) =
        ((n.1 : ℝ) / (N : ℝ)) ^ 2 * ((n.1 : ℝ) / (N : ℝ)) ^ (2 * a) := by
      rw [show 2 * (a + 1) = 2 + 2 * a by omega, pow_add]
    rw [hpow, ← mul_add, add_comm, ih]; ring

lemma fullGalWtdDxSq_eq_L2_sq {P : Profile} (hP : P.IsStrip) {N K r : ℕ} (hN : 1 ≤ N)
    (hr : 1 ≤ r) (a : ℕ) (U : FullGalH P.lo P.hi K r) :
    fullGalWtdDxSq hP N K r a U =
      ∫ p, wtdFn P (fullGalSynth N K r (fullGalDxPowCLM N K r a U)) p ^ 2 ∂(cylMeasure (N : ℝ) P) := by
  rw [wtdFn_fullGalSynth_L2_sq hP hN hr (fullGalDxPowCLM N K r a U)]
  unfold fullGalWtdDxSq
  rw [fullGalDxPowCLM_fst, PiLp.norm_sq_eq_of_L2]
  have h0 : (if a = 0 then 2 * π * (N : ℝ) * ‖wtdH1DCLM hP r U.1‖ ^ 2 else 0) =
      2 * π * (N : ℝ) * ‖wtdH1DCLM hP r (if a = 0 then U.1 else 0)‖ ^ 2 := by
    split_ifs <;> simp
  rw [h0]
  congr 1; congr 1
  refine Finset.sum_congr rfl fun n _ => ?_
  have hpair : ‖WithLp.toLp 2 (wtdH1DCLM hP r ((fullGalDxPowCLM N K r a U).2 n).1,
      wtdH1DCLM hP r ((fullGalDxPowCLM N K r a U).2 n).2)‖ ^ 2 =
      ‖wtdH1DCLM hP r ((fullGalDxPowCLM N K r a U).2 n).1‖ ^ 2 +
      ‖wtdH1DCLM hP r ((fullGalDxPowCLM N K r a U).2 n).2‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, WithLp.prod_inner_apply]
    simp
  change ((n.1 : ℝ) / (N : ℝ)) ^ (2 * a) * _ =
    ‖WithLp.toLp 2 (wtdH1DCLM hP r ((fullGalDxPowCLM N K r a U).2 n).1,
      wtdH1DCLM hP r ((fullGalDxPowCLM N K r a U).2 n).2)‖ ^ 2
  rw [hpair, fullGalDxPowCLM_mode_wtd_norm_sq]

/-- Hilbert space of unweighted `0..K` Fourier mode `L²(symE)` data. -/
abbrev FullL2H (P : Profile) (K : ℕ) :=
  WithLp 2 (L2E P.lo P.hi × ModeVec P (Finset.Icc 1 K))

private lemma withLp_prod_symm_norm_le {α β : Type*} [NormedAddCommGroup α] [InnerProductSpace ℝ α]
    [NormedAddCommGroup β] [InnerProductSpace ℝ β] (x : α × β) :
    ‖(WithLp.linearEquiv 2 ℝ (α × β)).symm x‖ ≤ √2 * ‖x‖ := by
  have hsq : ‖(WithLp.linearEquiv 2 ℝ (α × β)).symm x‖ ^ 2 ≤ (√2 * ‖x‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), ← real_inner_self_eq_norm_sq,
      WithLp.prod_inner_apply]
    have hfst : ((WithLp.linearEquiv 2 ℝ (α × β)).symm x).ofLp.1 = x.1 := rfl
    have hsnd : ((WithLp.linearEquiv 2 ℝ (α × β)).symm x).ofLp.2 = x.2 := rfl
    rw [hfst, hsnd, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    have h1 : ‖x.1‖ ^ 2 ≤ ‖x‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_fst_le x) 2
    have h2 : ‖x.2‖ ^ 2 ≤ ‖x‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_snd_le x) 2
    linarith
  have h1 := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))] at h1

/-- Continuous linear map extracting `(∂_x^a ∂_y^b U)` into `FullL2H P K`. -/
def fullGalDerivToL2CLM {P : Profile} (hP : P.IsStrip) (N K r a b : ℕ) :
    FullGalH P.lo P.hi K r →L[ℝ] FullL2H P K :=
  let hlo := hP.lo_pos
  let hlt := hP.lo_lt_hi
  let eProd : (L2E P.lo P.hi × ModeVec P (Finset.Icc 1 K)) →L[ℝ] FullL2H P K :=
    (WithLp.linearEquiv 2 ℝ (L2E P.lo P.hi × ModeVec P (Finset.Icc 1 K))).symm.toLinearMap.mkContinuous
      (√2) withLp_prod_symm_norm_le
  let eMode : (L2E P.lo P.hi × L2E P.lo P.hi) →L[ℝ] ModeH P :=
    (WithLp.linearEquiv 2 ℝ (L2E P.lo P.hi × L2E P.lo P.hi)).symm.toLinearMap.mkContinuous
      (√2) withLp_prod_symm_norm_le
  let ePi : ((Finset.Icc 1 K) → ModeH P) →L[ℝ] ModeVec P (Finset.Icc 1 K) :=
    (WithLp.linearEquiv 2 ℝ ((Finset.Icc 1 K) → ModeH P)).symm.toLinearMap.mkContinuous
      (√((Finset.Icc 1 K).card : ℝ)) fun x => by
        have hsq : ‖(WithLp.linearEquiv 2 ℝ _).symm x‖ ^ 2 ≤ (√((Finset.Icc 1 K).card : ℝ) * ‖x‖) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), PiLp.norm_sq_eq_of_L2]
          calc ∑ n : Finset.Icc 1 K, ‖((WithLp.linearEquiv 2 ℝ _).symm x).ofLp n‖ ^ 2
              = ∑ n : Finset.Icc 1 K, ‖x n‖ ^ 2 := rfl
            _ ≤ ∑ _n : Finset.Icc 1 K, ‖x‖ ^ 2 :=
                Finset.sum_le_sum fun n _ => pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm x n) 2
            _ = ((Finset.Icc 1 K).card : ℝ) * ‖x‖ ^ 2 := by simp
        have h1 := Real.sqrt_le_sqrt hsq
        rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))] at h1
  let L0 : FullGalH P.lo P.hi K r →L[ℝ] L2E P.lo P.hi :=
    (H1D.derivL2CLM hlo hlt r b).comp (ContinuousLinearMap.fst ℝ _ _)
  let Lpi : FullGalH P.lo P.hi K r →L[ℝ] ModeVec P (Finset.Icc 1 K) :=
    ePi.comp ((ContinuousLinearMap.pi fun n : {n : ℕ // n ∈ Finset.Icc 1 K} =>
      eMode.comp (((H1D.derivL2CLM hlo hlt r b).comp (ContinuousLinearMap.fst ℝ _ _)).prod
        ((H1D.derivL2CLM hlo hlt r b).comp (ContinuousLinearMap.snd ℝ _ _)) |>.comp
        (ContinuousLinearMap.proj n))).comp (ContinuousLinearMap.snd ℝ _ _))
  (eProd.comp (L0.prod Lpi)).comp (fullGalDxPowCLM N K r a)

/-- Symmetric diagonal Parseval weight operator on `FullL2H P K` (`2πN` on mode `0`, `πN` on `1..K`). -/
def fullL2ParsevalM (P : Profile) (N K : ℕ) : FullL2H P K →L[ℝ] FullL2H P K :=
  LinearMap.mkContinuous
    { toFun := fun x => WithLp.toLp 2 ((2 * π * (N : ℝ)) • x.ofLp.1, (π * (N : ℝ)) • x.ofLp.2)
      map_add' := fun x y => by
        apply WithLp.ofLp_injective; apply Prod.ext <;> simp [smul_add]
      map_smul' := fun c x => by
        apply WithLp.ofLp_injective; apply Prod.ext <;> simp [smul_comm c] }
    (2 * π * (N : ℝ)) fun x => by
      have hsq : ‖WithLp.toLp 2 ((2 * π * (N : ℝ)) • x.ofLp.1, (π * (N : ℝ)) • x.ofLp.2)‖ ^ 2 ≤
          ((2 * π * (N : ℝ)) * ‖x‖) ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, WithLp.prod_inner_apply]
        have hxsq : ‖x‖ ^ 2 = ‖x.ofLp.1‖ ^ 2 + ‖x.ofLp.2‖ ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, WithLp.prod_inner_apply, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
        have h1 : ⟪(2 * π * (N : ℝ)) • x.ofLp.1, (2 * π * (N : ℝ)) • x.ofLp.1⟫ =
            (2 * π * (N : ℝ)) ^ 2 * ‖x.ofLp.1‖ ^ 2 := by
          rw [inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq]; simp [sq]; ring
        have h2 : ⟪(π * (N : ℝ)) • x.ofLp.2, (π * (N : ℝ)) • x.ofLp.2⟫ =
            (π * (N : ℝ)) ^ 2 * ‖x.ofLp.2‖ ^ 2 := by
          rw [inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq]; simp [sq]; ring
        change ⟪(2 * π * (N : ℝ)) • x.ofLp.1, (2 * π * (N : ℝ)) • x.ofLp.1⟫ +
            ⟪(π * (N : ℝ)) • x.ofLp.2, (π * (N : ℝ)) • x.ofLp.2⟫ ≤ _
        rw [h1, h2, mul_pow (2 * π * (N : ℝ)) ‖x‖, hxsq]
        have hnn : 0 ≤ (π * (N : ℝ)) ^ 2 * ‖x.ofLp.2‖ ^ 2 := by positivity
        nlinarith
      have h1 := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity)] at h1

lemma fullL2ParsevalM_symm (P : Profile) (N K : ℕ) (x y : FullL2H P K) :
    ⟪x, fullL2ParsevalM P N K y⟫ = ⟪fullL2ParsevalM P N K x, y⟫ := by
  rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply]
  change ⟪x.ofLp.1, (2 * π * (N : ℝ)) • y.ofLp.1⟫ + ⟪x.ofLp.2, (π * (N : ℝ)) • y.ofLp.2⟫ =
    ⟪(2 * π * (N : ℝ)) • x.ofLp.1, y.ofLp.1⟫ + ⟪(π * (N : ℝ)) • x.ofLp.2, y.ofLp.2⟫
  rw [inner_smul_right, inner_smul_left, inner_smul_right, inner_smul_left]; simp

lemma fullGalDerivToL2CLM_inner_eq {P : Profile} (hP : P.IsStrip) (N K r a b : ℕ)
    (V U : FullGalH P.lo P.hi K r) :
    ⟪fullGalDerivToL2CLM hP N K r a b V, fullL2ParsevalM P N K (fullGalDerivToL2CLM hP N K r a b U)⟫ =
      (if a = 0 then 2 * π * (N : ℝ) * ⟪H1D.derivL2CLM hP.lo_pos hP.lo_lt_hi r b V.1,
          H1D.derivL2CLM hP.lo_pos hP.lo_lt_hi r b U.1⟫ else 0) +
      π * (N : ℝ) * ∑ n : {n : ℕ // n ∈ Finset.Icc 1 K},
        (⟪H1D.derivL2CLM hP.lo_pos hP.lo_lt_hi r b ((fullGalDxPowCLM N K r a V).2 n).1,
          H1D.derivL2CLM hP.lo_pos hP.lo_lt_hi r b ((fullGalDxPowCLM N K r a U).2 n).1⟫ +
         ⟪H1D.derivL2CLM hP.lo_pos hP.lo_lt_hi r b ((fullGalDxPowCLM N K r a V).2 n).2,
          H1D.derivL2CLM hP.lo_pos hP.lo_lt_hi r b ((fullGalDxPowCLM N K r a U).2 n).2⟫) := by
  rw [WithLp.prod_inner_apply]
  change ⟪H1D.derivL2CLM hP.lo_pos hP.lo_lt_hi r b (fullGalDxPowCLM N K r a V).1,
      (2 * π * (N : ℝ)) • H1D.derivL2CLM hP.lo_pos hP.lo_lt_hi r b (fullGalDxPowCLM N K r a U).1⟫ +
    ⟪(fullGalDerivToL2CLM hP N K r a b V).ofLp.2,
      (π * (N : ℝ)) • (fullGalDerivToL2CLM hP N K r a b U).ofLp.2⟫ = _
  rw [inner_smul_right, inner_smul_right, fullGalDxPowCLM_fst, fullGalDxPowCLM_fst]
  refine congrArg₂ (· + ·) (by split_ifs <;> simp) (congrArg (π * (N : ℝ) * ·) ?_)
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun n _ => ?_
  change ⟪WithLp.toLp 2 (H1D.derivL2CLM hP.lo_pos hP.lo_lt_hi r b ((fullGalDxPowCLM N K r a V).2 n).1,
      H1D.derivL2CLM hP.lo_pos hP.lo_lt_hi r b ((fullGalDxPowCLM N K r a V).2 n).2),
    WithLp.toLp 2 (H1D.derivL2CLM hP.lo_pos hP.lo_lt_hi r b ((fullGalDxPowCLM N K r a U).2 n).1,
      H1D.derivL2CLM hP.lo_pos hP.lo_lt_hi r b ((fullGalDxPowCLM N K r a U).2 n).2)⟫ = _
  rw [WithLp.prod_inner_apply]

lemma fullGalDerivToL2CLM_inner_self {P : Profile} (hP : P.IsStrip) (N K r a b : ℕ)
    (U : FullGalH P.lo P.hi K r) :
    ⟪fullGalDerivToL2CLM hP N K r a b U, fullL2ParsevalM P N K (fullGalDerivToL2CLM hP N K r a b U)⟫ =
      fullGalDxySq hP.lo_pos hP.lo_lt_hi N K r a b U := by
  rw [fullGalDerivToL2CLM_inner_eq]
  unfold fullGalDxySq
  simp only [real_inner_self_eq_norm_sq]
  congr 1; congr 1
  refine Finset.sum_congr rfl fun n _ => fullGalDxPowCLM_mode_deriv_norm_sq hP.lo_pos hP.lo_lt_hi N K r a b U n

/-- Pointwise `L²` representative of `∂_y^b (fullGalSynth N K r V)` (for `a = 0`). -/
def fullGalWFun0 {lo hi : ℝ} (N K r : ℕ) (V : FullGalH lo hi K r) (b : ℕ) (q : ℝ × ℝ) : ℝ :=
  H1D.derivRep lo hi r V.1 b q.2 +
    ∑ n ∈ Finset.Icc 1 K,
      (H1D.derivRep lo hi r (if h : n ∈ Finset.Icc 1 K then (V.2 ⟨n, h⟩).1 else 0) b q.2 *
          cos ((n : ℝ) * q.1 / (N : ℝ)) +
       H1D.derivRep lo hi r (if h : n ∈ Finset.Icc 1 K then (V.2 ⟨n, h⟩).2 else 0) b q.2 *
          sin ((n : ℝ) * q.1 / (N : ℝ)))

/-- Pointwise `L²` representative of `∂_x^a ∂_y^b (fullGalSynth N K r U)`. -/
def fullGalWFun {lo hi : ℝ} (N K r : ℕ) (U : FullGalH lo hi K r) (a b : ℕ) (q : ℝ × ℝ) : ℝ :=
  fullGalWFun0 N K r (fullGalDxPowCLM N K r a U) b q

lemma fullGalWFun0_memLp {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi) (N : ℕ) {K r : ℕ}
    (V : FullGalH lo hi K r) (b : ℕ) (hb : b ≤ r) :
    MemLp (fullGalWFun0 N K r V b) 2 (cylMeas (N : ℝ) lo hi) := by
  have hterm0 : MemLp (fun q : ℝ × ℝ => H1D.derivRep lo hi r V.1 b q.2) 2 (cylMeas (N : ℝ) lo hi) := by
    have h1 := memLp_cyl_prod_trig (N := (N : ℝ)) (lo := lo) (hi := hi)
      ((Lp.memLp (H1D.derivL2CLM hlo hlt r b V.1)).ae_eq (H1D.derivL2CLM_coeFn hlo hlt r b hb V.1))
      (h := fun _ => (1 : ℝ)) continuous_const (fun _ => by simp)
    simpa [mul_one] using h1
  have hterm : ∀ n ∈ Finset.Icc 1 K,
      MemLp (fun q : ℝ × ℝ =>
        H1D.derivRep lo hi r (if h : n ∈ Finset.Icc 1 K then (V.2 ⟨n, h⟩).1 else 0) b q.2 *
            cos ((n : ℝ) * q.1 / (N : ℝ)) +
        H1D.derivRep lo hi r (if h : n ∈ Finset.Icc 1 K then (V.2 ⟨n, h⟩).2 else 0) b q.2 *
            sin ((n : ℝ) * q.1 / (N : ℝ))) 2 (cylMeas (N : ℝ) lo hi) := fun n _ => by
    have hc := memLp_cyl_prod_trig (N := (N : ℝ)) (lo := lo) (hi := hi)
      ((Lp.memLp (H1D.derivL2CLM hlo hlt r b (if h : n ∈ Finset.Icc 1 K then (V.2 ⟨n, h⟩).1 else 0))).ae_eq
        (H1D.derivL2CLM_coeFn hlo hlt r b hb _))
      (h := fun x => cos ((n : ℝ) * x / (N : ℝ))) (by fun_prop) (fun x => abs_cos_le_one _)
    have hs := memLp_cyl_prod_trig (N := (N : ℝ)) (lo := lo) (hi := hi)
      ((Lp.memLp (H1D.derivL2CLM hlo hlt r b (if h : n ∈ Finset.Icc 1 K then (V.2 ⟨n, h⟩).2 else 0))).ae_eq
        (H1D.derivL2CLM_coeFn hlo hlt r b hb _))
      (h := fun x => sin ((n : ℝ) * x / (N : ℝ))) (by fun_prop) (fun x => abs_sin_le_one _)
    exact hc.add hs
  exact hterm0.add (memLp_sum_ra (Finset.Icc 1 K) _ hterm)

lemma fullGalWFun_memLp {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi) (N : ℕ) {K r : ℕ}
    (U : FullGalH lo hi K r) (a b : ℕ) (hb : b ≤ r) :
    MemLp (fullGalWFun N K r U a b) 2 (cylMeas (N : ℝ) lo hi) :=
  fullGalWFun0_memLp hlo hlt N (fullGalDxPowCLM N K r a U) b hb

/-- Pure 1D trigonometric Parseval identity on `[0, 2πN]` for finite Fourier sums. -/
private lemma trig_sum_inner_eq {N K : ℕ} (hN : 1 ≤ N)
    (c0 d0 : ℝ) (ca cb da db : ℕ → ℝ) :
    (∫ x in Ioc (0 : ℝ) (2 * π * N),
      (c0 + ∑ n ∈ Finset.Icc 1 K, (ca n * cos ((n : ℝ) * x / N) + cb n * sin ((n : ℝ) * x / N))) *
      (d0 + ∑ n ∈ Finset.Icc 1 K, (da n * cos ((n : ℝ) * x / N) + db n * sin ((n : ℝ) * x / N)))) =
      2 * π * (N : ℝ) * (c0 * d0) +
      π * (N : ℝ) * ∑ n ∈ Finset.Icc 1 K, (ca n * da n + cb n * db n) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  have h2piN : (0 : ℝ) < 2 * π * N := by positivity
  rw [← intervalIntegral.integral_of_le h2piN.le]
  let gU : ℝ → ℝ := fun x => d0 + ∑ n ∈ Finset.Icc 1 K, (da n * cos ((n : ℝ) * x / N) + db n * sin ((n : ℝ) * x / N))
  have hgU_c : Continuous gU :=
    continuous_const.add (continuous_sum_ra (Finset.Icc 1 K) _ fun n _ => by fun_prop)
  have hcos_zero : ∀ n : ℕ, 1 ≤ n → (∫ x in (0 : ℝ)..(2 * π * N), cos ((n : ℝ) * x / N)) = 0 := fun n hn1 => by
    simpa [Int.cast_natCast] using integral_cos_int_div N hN (n : ℤ) (by omega)
  have hsin_zero : ∀ n : ℕ, (∫ x in (0 : ℝ)..(2 * π * N), sin ((n : ℝ) * x / N)) = 0 := fun n => by
    simpa [Int.cast_natCast] using integral_sin_int_div N hN (n : ℤ)
  have h0_val : (∫ x in (0 : ℝ)..(2 * π * N), gU x) = 2 * π * N * d0 := by
    have hs_c : Continuous (fun x => ∑ n ∈ Finset.Icc 1 K, (da n * cos ((n : ℝ) * x / N) + db n * sin ((n : ℝ) * x / N))) :=
      continuous_sum_ra (Finset.Icc 1 K) _ fun n _ => by fun_prop
    rw [intervalIntegral.integral_add (continuous_const.intervalIntegrable _ _) (hs_c.intervalIntegrable _ _),
      intervalIntegral.integral_const, smul_eq_mul, sub_zero,
      intervalIntegral_sum_ra (Finset.Icc 1 K) _ _ _ fun n _ => (by fun_prop : Continuous fun x => _).intervalIntegrable _ _]
    have hsz : (∑ n ∈ Finset.Icc 1 K, ∫ x in (0 : ℝ)..(2 * π * N),
        (da n * cos ((n : ℝ) * x / N) + db n * sin ((n : ℝ) * x / N))) = 0 :=
      Finset.sum_eq_zero fun n hn => by
        have hn1 : 1 ≤ n := (Finset.mem_Icc.1 hn).1
        rw [intervalIntegral.integral_add
          ((by fun_prop : Continuous fun x => da n * cos ((n : ℝ) * x / N)).intervalIntegrable _ _)
          ((by fun_prop : Continuous fun x => db n * sin ((n : ℝ) * x / N)).intervalIntegrable _ _),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          hcos_zero n hn1, hsin_zero n]
        ring
    rw [hsz, add_zero]
  have hcos_val : ∀ n ∈ Finset.Icc 1 K, (∫ x in (0 : ℝ)..(2 * π * N), gU x * cos ((n : ℝ) * x / N)) = π * N * da n := by
    intro n hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.1 hn).1
    have hrew : (fun x => gU x * cos ((n : ℝ) * x / N)) = fun x =>
        d0 * cos ((n : ℝ) * x / N) +
          ∑ k ∈ Finset.Icc 1 K,
            (da k * (cos ((k : ℝ) * x / N) * cos ((n : ℝ) * x / N)) +
             db k * (sin ((k : ℝ) * x / N) * cos ((n : ℝ) * x / N))) :=
      funext fun x => by dsimp only [gU]; rw [add_mul, Finset.sum_mul]; congr 1; exact Finset.sum_congr rfl fun k _ => by ring
    rw [hrew, intervalIntegral.integral_add
      ((by fun_prop : Continuous fun x => d0 * cos ((n : ℝ) * x / N)).intervalIntegrable _ _)
      ((continuous_sum_ra (Finset.Icc 1 K) _ fun k _ => by fun_prop).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, hcos_zero n hn1, mul_zero, zero_add,
      intervalIntegral_sum_ra (Finset.Icc 1 K) _ _ _ fun k _ => (by fun_prop : Continuous fun x => _).intervalIntegrable _ _,
      Finset.sum_eq_single n]
    · rw [intervalIntegral.integral_add
        ((by fun_prop : Continuous fun x => da n * _).intervalIntegrable _ _)
        ((by fun_prop : Continuous fun x => db n * _).intervalIntegrable _ _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        integral_cos_mul_cos N hN n n hn1 hn1, ite_eq_left rfl,
        show (∫ x in (0 : ℝ)..(2 * π * N), sin ((n : ℝ) * x / N) * cos ((n : ℝ) * x / N)) = 0 from by
          simpa [mul_comm] using integral_cos_mul_sin N hN n n]
      ring
    · intro k hk hne
      have hk1 : 1 ≤ k := (Finset.mem_Icc.1 hk).1
      rw [intervalIntegral.integral_add
        ((by fun_prop : Continuous fun x => da k * _).intervalIntegrable _ _)
        ((by fun_prop : Continuous fun x => db k * _).intervalIntegrable _ _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        integral_cos_mul_cos N hN k n hk1 hn1, ite_eq_right hne,
        show (∫ x in (0 : ℝ)..(2 * π * N), sin ((k : ℝ) * x / N) * cos ((n : ℝ) * x / N)) = 0 from by
          simpa [mul_comm] using integral_cos_mul_sin N hN n k]
      ring
    · intro hnot; exact absurd hn hnot
  have hsin_val : ∀ n ∈ Finset.Icc 1 K, (∫ x in (0 : ℝ)..(2 * π * N), gU x * sin ((n : ℝ) * x / N)) = π * N * db n := by
    intro n hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.1 hn).1
    have hrew : (fun x => gU x * sin ((n : ℝ) * x / N)) = fun x =>
        d0 * sin ((n : ℝ) * x / N) +
          ∑ k ∈ Finset.Icc 1 K,
            (da k * (cos ((k : ℝ) * x / N) * sin ((n : ℝ) * x / N)) +
             db k * (sin ((k : ℝ) * x / N) * sin ((n : ℝ) * x / N))) :=
      funext fun x => by dsimp only [gU]; rw [add_mul, Finset.sum_mul]; congr 1; exact Finset.sum_congr rfl fun k _ => by ring
    rw [hrew, intervalIntegral.integral_add
      ((by fun_prop : Continuous fun x => d0 * sin ((n : ℝ) * x / N)).intervalIntegrable _ _)
      ((continuous_sum_ra (Finset.Icc 1 K) _ fun k _ => by fun_prop).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, hsin_zero n, mul_zero, zero_add,
      intervalIntegral_sum_ra (Finset.Icc 1 K) _ _ _ fun k _ => (by fun_prop : Continuous fun x => _).intervalIntegrable _ _,
      Finset.sum_eq_single n]
    · rw [intervalIntegral.integral_add
        ((by fun_prop : Continuous fun x => da n * _).intervalIntegrable _ _)
        ((by fun_prop : Continuous fun x => db n * _).intervalIntegrable _ _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        integral_cos_mul_sin N hN n n, integral_sin_mul_sin N hN n n hn1 hn1, ite_eq_left rfl]
      ring
    · intro k hk hne
      have hk1 : 1 ≤ k := (Finset.mem_Icc.1 hk).1
      rw [intervalIntegral.integral_add
        ((by fun_prop : Continuous fun x => da k * _).intervalIntegrable _ _)
        ((by fun_prop : Continuous fun x => db k * _).intervalIntegrable _ _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        integral_cos_mul_sin N hN k n, integral_sin_mul_sin N hN k n hk1 hn1, ite_eq_right hne]
      ring
    · intro hnot; exact absurd hn hnot
  have hsplit : (fun x => (c0 + ∑ n ∈ Finset.Icc 1 K, (ca n * cos ((n : ℝ) * x / N) + cb n * sin ((n : ℝ) * x / N))) * gU x) = fun x =>
      c0 * gU x + ∑ n ∈ Finset.Icc 1 K, (ca n * (gU x * cos ((n : ℝ) * x / N)) + cb n * (gU x * sin ((n : ℝ) * x / N))) :=
    funext fun x => by
      rw [add_mul, Finset.sum_mul]; congr 1; exact Finset.sum_congr rfl fun n _ => by ring
  have hterm_c : ∀ n ∈ Finset.Icc 1 K,
      Continuous (fun x => ca n * (gU x * cos ((n : ℝ) * x / N)) + cb n * (gU x * sin ((n : ℝ) * x / N))) := fun n _ =>
    ((hgU_c.mul (by fun_prop : Continuous fun x => cos ((n : ℝ) * x / N))).const_mul (ca n)).add
      ((hgU_c.mul (by fun_prop : Continuous fun x => sin ((n : ℝ) * x / N))).const_mul (cb n))
  change (∫ x in (0 : ℝ)..(2 * π * N), (c0 + ∑ n ∈ Finset.Icc 1 K, (ca n * cos ((n : ℝ) * x / N) + cb n * sin ((n : ℝ) * x / N))) * gU x) = _
  rw [hsplit, intervalIntegral.integral_add
    ((hgU_c.const_mul c0).intervalIntegrable _ _)
    ((continuous_sum_ra (Finset.Icc 1 K) _ hterm_c).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, h0_val,
    intervalIntegral_sum_ra (Finset.Icc 1 K) _ _ _ fun n hn => (hterm_c n hn).intervalIntegrable _ _,
    Finset.mul_sum]
  congr 1
  · ring
  · refine Finset.sum_congr rfl fun n hn => ?_
    have hi1 : IntervalIntegrable (fun x => ca n * (gU x * cos ((n : ℝ) * x / N))) volume 0 (2 * π * N) :=
      (show Continuous (fun x => ca n * (gU x * cos ((n : ℝ) * x / N))) from
        (hgU_c.mul (by fun_prop)).const_mul (ca n)).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun x => cb n * (gU x * sin ((n : ℝ) * x / N))) volume 0 (2 * π * N) :=
      (show Continuous (fun x => cb n * (gU x * sin ((n : ℝ) * x / N))) from
        (hgU_c.mul (by fun_prop)).const_mul (cb n)).intervalIntegrable _ _
    rw [intervalIntegral.integral_add hi1 hi2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      hcos_val n hn, hsin_val n hn]
    ring

/-- Exact Parseval inner-product identity between `fullGalWFun0` and `FullL2H`. -/
lemma fullGalWFun0_inner_eq {P : Profile} (hP : P.IsStrip) {N K r : ℕ}
    (hN : 1 ≤ N) (V U : FullGalH P.lo P.hi K r) (b : ℕ) (hb : b ≤ r) :
    (∫ q, fullGalWFun0 N K r V b q * fullGalWFun0 N K r U b q ∂(cylMeas (N : ℝ) P.lo P.hi)) =
      2 * π * (N : ℝ) * ⟪H1D.derivL2CLM hP.lo_pos hP.lo_lt_hi r b V.1,
          H1D.derivL2CLM hP.lo_pos hP.lo_lt_hi r b U.1⟫ +
      π * (N : ℝ) * ∑ n : {n : ℕ // n ∈ Finset.Icc 1 K},
        (⟪H1D.derivL2CLM hP.lo_pos hP.lo_lt_hi r b (V.2 n).1,
          H1D.derivL2CLM hP.lo_pos hP.lo_lt_hi r b (U.2 n).1⟫ +
         ⟪H1D.derivL2CLM hP.lo_pos hP.lo_lt_hi r b (V.2 n).2,
          H1D.derivL2CLM hP.lo_pos hP.lo_lt_hi r b (U.2 n).2⟫) := by
  have hlo := hP.lo_pos
  have hlt := hP.lo_lt_hi
  have hV_lp := fullGalWFun0_memLp hlo hlt N V b hb
  have hU_lp := fullGalWFun0_memLp hlo hlt N U b hb
  have hprod_int : Integrable (fun q => fullGalWFun0 N K r V b q * fullGalWFun0 N K r U b q)
      (cylMeas (N : ℝ) P.lo P.hi) := hV_lp.integrable_mul hU_lp
  unfold cylMeas at hprod_int ⊢
  rw [integral_prod_symm _ hprod_int]
  have hinner_x : ∀ y : ℝ,
      (∫ x in Ioc (0 : ℝ) (2 * π * N), fullGalWFun0 N K r V b (x, y) * fullGalWFun0 N K r U b (x, y)) =
        2 * π * (N : ℝ) * (H1D.derivRep P.lo P.hi r V.1 b y * H1D.derivRep P.lo P.hi r U.1 b y) +
        π * (N : ℝ) * ∑ n ∈ Finset.Icc 1 K,
          (H1D.derivRep P.lo P.hi r (if h : n ∈ Finset.Icc 1 K then (V.2 ⟨n, h⟩).1 else 0) b y *
            H1D.derivRep P.lo P.hi r (if h : n ∈ Finset.Icc 1 K then (U.2 ⟨n, h⟩).1 else 0) b y +
           H1D.derivRep P.lo P.hi r (if h : n ∈ Finset.Icc 1 K then (V.2 ⟨n, h⟩).2 else 0) b y *
            H1D.derivRep P.lo P.hi r (if h : n ∈ Finset.Icc 1 K then (U.2 ⟨n, h⟩).2 else 0) b y) := fun y => by
    unfold fullGalWFun0
    exact trig_sum_inner_eq hN
      (H1D.derivRep P.lo P.hi r V.1 b y)
      (H1D.derivRep P.lo P.hi r U.1 b y)
      (fun n => H1D.derivRep P.lo P.hi r (if h : n ∈ Finset.Icc 1 K then (V.2 ⟨n, h⟩).1 else 0) b y)
      (fun n => H1D.derivRep P.lo P.hi r (if h : n ∈ Finset.Icc 1 K then (V.2 ⟨n, h⟩).2 else 0) b y)
      (fun n => H1D.derivRep P.lo P.hi r (if h : n ∈ Finset.Icc 1 K then (U.2 ⟨n, h⟩).1 else 0) b y)
      (fun n => H1D.derivRep P.lo P.hi r (if h : n ∈ Finset.Icc 1 K then (U.2 ⟨n, h⟩).2 else 0) b y)
  simp_rw [hinner_x]
  have hint_pair : ∀ (u v : H1D P.lo P.hi r),
      Integrable (fun y => H1D.derivRep P.lo P.hi r u b y * H1D.derivRep P.lo P.hi r v b y)
        (volume.restrict (symE P.lo P.hi)) ∧
      (∫ y, H1D.derivRep P.lo P.hi r u b y * H1D.derivRep P.lo P.hi r v b y ∂(volume.restrict (symE P.lo P.hi))) =
        ⟪H1D.derivL2CLM hlo hlt r b u, H1D.derivL2CLM hlo hlt r b v⟫ := fun u v => by
    have hae : (fun y => H1D.derivRep P.lo P.hi r u b y * H1D.derivRep P.lo P.hi r v b y) =ᵐ[volume.restrict (symE P.lo P.hi)]
        fun y => ((H1D.derivL2CLM hlo hlt r b u : L2E P.lo P.hi) : ℝ → ℝ) y *
          ((H1D.derivL2CLM hlo hlt r b v : L2E P.lo P.hi) : ℝ → ℝ) y := by
      filter_upwards [H1D.derivL2CLM_coeFn hlo hlt r b hb u, H1D.derivL2CLM_coeFn hlo hlt r b hb v] with y h1 h2
      rw [h1, h2]
    refine ⟨((Lp.memLp (H1D.derivL2CLM hlo hlt r b u)).integrable_mul
      (Lp.memLp (H1D.derivL2CLM hlo hlt r b v))).congr hae.symm, ?_⟩
    rw [integral_congr_ae hae, L2.inner_def]
    refine integral_congr_ae (Eventually.of_forall fun y => by simp [RCLike.inner_apply, mul_comm])
  have hterm_int : ∀ n ∈ Finset.Icc 1 K, Integrable (fun y =>
      H1D.derivRep P.lo P.hi r (if h : n ∈ Finset.Icc 1 K then (V.2 ⟨n, h⟩).1 else 0) b y *
        H1D.derivRep P.lo P.hi r (if h : n ∈ Finset.Icc 1 K then (U.2 ⟨n, h⟩).1 else 0) b y +
      H1D.derivRep P.lo P.hi r (if h : n ∈ Finset.Icc 1 K then (V.2 ⟨n, h⟩).2 else 0) b y *
        H1D.derivRep P.lo P.hi r (if h : n ∈ Finset.Icc 1 K then (U.2 ⟨n, h⟩).2 else 0) b y)
      (volume.restrict (symE P.lo P.hi)) := fun n _ =>
    (hint_pair (if h : n ∈ Finset.Icc 1 K then (V.2 ⟨n, h⟩).1 else 0)
      (if h : n ∈ Finset.Icc 1 K then (U.2 ⟨n, h⟩).1 else 0)).1.add
    (hint_pair (if h : n ∈ Finset.Icc 1 K then (V.2 ⟨n, h⟩).2 else 0)
      (if h : n ∈ Finset.Icc 1 K then (U.2 ⟨n, h⟩).2 else 0)).1
  have hsum_int := integrable_sum_ra (Finset.Icc 1 K) _ hterm_int
  rw [integral_add ((hint_pair V.1 U.1).1.const_mul (2 * π * (N : ℝ))) (hsum_int.const_mul (π * (N : ℝ))),
    integral_const_mul, integral_const_mul, (hint_pair V.1 U.1).2,
    integral_sum_ra (Finset.Icc 1 K) _ hterm_int]
  refine congrArg (fun z : ℝ => 2 * π * (N : ℝ) *
      ⟪H1D.derivL2CLM hlo hlt r b V.1, H1D.derivL2CLM hlo hlt r b U.1⟫ + z)
    (congrArg (fun z : ℝ => π * (N : ℝ) * z) ?_)
  rw [← Finset.sum_attach (Finset.Icc 1 K), Finset.univ_eq_attach]
  refine Finset.sum_congr rfl fun n _ => ?_
  have h1 := hint_pair (V.2 n).1 (U.2 n).1
  have h2 := hint_pair (V.2 n).2 (U.2 n).2
  simp only [dite_eq_left n.2]
  rw [integral_add h1.1 h2.1, h1.2, h2.2]

/-- Exact Parseval inner-product identity between `fullGalWFun a b` and `fullGalDerivToL2CLM a b`. -/
lemma fullGalWFun_inner_eq {P : Profile} (hP : P.IsStrip) {N K r : ℕ}
    (hN : 1 ≤ N) (V U : FullGalH P.lo P.hi K r) (a b : ℕ) (hb : b ≤ r) :
    (∫ q, fullGalWFun N K r V a b q * fullGalWFun N K r U a b q ∂(cylMeas (N : ℝ) P.lo P.hi)) =
      ⟪fullGalDerivToL2CLM hP N K r a b V, fullL2ParsevalM P N K (fullGalDerivToL2CLM hP N K r a b U)⟫ := by
  unfold fullGalWFun
  rw [fullGalWFun0_inner_eq hP hN _ _ b hb, fullGalDerivToL2CLM_inner_eq,
    fullGalDxPowCLM_fst, fullGalDxPowCLM_fst]
  congr 1; split_ifs <;> simp

/-- Exact weak-derivative property for `fullGalWFun0` (`a = 0`, any `b ≤ r`). -/
lemma fullGalSynth_hasWeakDy {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi) {N K r : ℕ}
    (hN : 1 ≤ N) (V : FullGalH lo hi K r) (b : ℕ) (hb : b ≤ r) :
    HasWeakDxy (N : ℝ) lo hi 0 b (fullGalSynth N K r V)
      ((fullGalWFun0_memLp hlo hlt N V b hb).toLp (fullGalWFun0 N K r V b)) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  have h2piN : (0 : ℝ) < 2 * π * N := by positivity
  have : IsFiniteMeasure (volume.restrict (symE lo hi)) := isFiniteMeasure_symE hlo
  intro ψ hψ
  have hψ_lp := isCylTest_memLp hlo hψ
  have hW_lp := fullGalWFun0_memLp hlo hlt N V b hb
  have hL_ae : ∫ q, ((hW_lp.toLp (fullGalWFun0 N K r V b) : ℝ × ℝ → ℝ) q) * ψ q ∂(cylMeas (N : ℝ) lo hi) =
      ∫ q, fullGalWFun0 N K r V b q * ψ q ∂(cylMeas (N : ℝ) lo hi) :=
    integral_congr_ae (by filter_upwards [hW_lp.coeFn_toLp] with q hq; rw [hq])
  rw [hL_ae]
  have hL_int : Integrable (fun q => fullGalWFun0 N K r V b q * ψ q) (cylMeas (N : ℝ) lo hi) :=
    hW_lp.integrable_mul hψ_lp
  have hψb_lp := isCylTest_memLp hlo (isCylTest_dxyRaw 0 b hψ)
  have hV_lp := fullGalWFun0_memLp hlo hlt N V 0 (Nat.zero_le r)
  have hV_eq : fullGalSynth N K r V = fullGalWFun0 N K r V 0 := rfl
  have hR_int : Integrable (fun q => fullGalSynth N K r V q * dxyRaw 0 b ψ q) (cylMeas (N : ℝ) lo hi) := by
    rw [hV_eq]; exact hV_lp.integrable_mul hψb_lp
  unfold cylMeas at hL_int hR_int ⊢
  rw [integral_prod_symm _ hL_int, integral_prod_symm _ hR_int]
  have hibp_mode : ∀ (u : H1D lo hi r) (trig : ℝ → ℝ), Continuous trig →
      (∫ y in symE lo hi, H1D.derivRep lo hi r u 0 y *
          ∫ x in Ioc (0 : ℝ) (2 * π * N), trig x * dxyRaw 0 b ψ (x, y)) =
        (-1 : ℝ) ^ b * ∫ y in symE lo hi, H1D.derivRep lo hi r u b y *
          ∫ x in Ioc (0 : ℝ) (2 * π * N), trig x * ψ (x, y) := by
    intro u trig htrig
    obtain ⟨hT1, hTd⟩ := cylTest_trig_integral_isTest1D hNpos hψ b htrig
    have hrew1 : ∀ y, (∫ x in Ioc (0 : ℝ) (2 * π * N), trig x * dxyRaw 0 b ψ (x, y)) =
        iteratedDeriv b (fun t => ∫ x in (0 : ℝ)..(2 * π * N), trig x * ψ (x, t)) y := fun y => by
      rw [← intervalIntegral.integral_of_le h2piN.le, hTd y]
      exact intervalIntegral.integral_congr fun x _ => by rw [dxyRaw_zero_left_eq b hψ.1 x y]
    have hrew2 : ∀ y, (∫ x in Ioc (0 : ℝ) (2 * π * N), trig x * ψ (x, y)) =
        ∫ x in (0 : ℝ)..(2 * π * N), trig x * ψ (x, y) := fun y =>
      (intervalIntegral.integral_of_le h2piN.le).symm
    simp_rw [hrew1, hrew2]
    exact H1D.ibp hlo hlt r u b hb hT1
  have hmode_int : ∀ (u : H1D lo hi r) (d : ℕ) (hd : d ≤ r) (trig : ℝ → ℝ) (φ : ℝ × ℝ → ℝ),
      Continuous trig → IsCylTest (N : ℝ) lo hi φ →
      Integrable (fun y => H1D.derivRep lo hi r u d y *
        ∫ x in Ioc (0 : ℝ) (2 * π * N), trig x * φ (x, y)) (volume.restrict (symE lo hi)) := by
    intro u d hd trig φ htrig hφ
    obtain ⟨hT1, _⟩ := cylTest_trig_integral_isTest1D hNpos hφ 0 htrig
    have hcont : Continuous (fun y => ∫ x in Ioc (0 : ℝ) (2 * π * N), trig x * φ (x, y)) := by
      have heq : (fun y => ∫ x in Ioc (0 : ℝ) (2 * π * N), trig x * φ (x, y)) =
          fun y => ∫ x in (0 : ℝ)..(2 * π * N), trig x * φ (x, y) := funext fun y =>
        (intervalIntegral.integral_of_le h2piN.le).symm
      rw [heq]; exact hT1.1.continuous
    obtain ⟨M, hM⟩ := (isCompact_symE (hi := hi) hlo).exists_bound_of_continuousOn hcont.continuousOn
    have hu_int : Integrable (H1D.derivRep lo hi r u d) (volume.restrict (symE lo hi)) :=
      ((Lp.memLp (H1D.derivL2CLM hlo hlt r d u)).ae_eq (H1D.derivL2CLM_coeFn hlo hlt r d hd u)).integrable one_le_two
    refine (hu_int.norm.const_mul (max M 0)).mono' (hu_int.aestronglyMeasurable.mul hcont.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem (measurableSet_symE hlo)] with y hy
    rw [norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right ((hM y hy).trans (le_max_left _ _)) (norm_nonneg _)
  have hpull : ∀ (d : ℕ) (φ : ℝ × ℝ → ℝ), IsCylTest (N : ℝ) lo hi φ → ∀ y : ℝ,
      (∫ x in Ioc (0 : ℝ) (2 * π * N), fullGalWFun0 N K r V d (x, y) * φ (x, y)) =
        H1D.derivRep lo hi r V.1 d y * (∫ x in Ioc (0 : ℝ) (2 * π * N), (1 : ℝ) * φ (x, y)) +
        ∑ n ∈ Finset.Icc 1 K,
          (H1D.derivRep lo hi r (if h : n ∈ Finset.Icc 1 K then (V.2 ⟨n, h⟩).1 else 0) d y *
              (∫ x in Ioc (0 : ℝ) (2 * π * N), cos ((n : ℝ) * x / N) * φ (x, y)) +
           H1D.derivRep lo hi r (if h : n ∈ Finset.Icc 1 K then (V.2 ⟨n, h⟩).2 else 0) d y *
              (∫ x in Ioc (0 : ℝ) (2 * π * N), sin ((n : ℝ) * x / N) * φ (x, y))) := by
    intro d φ hφ y
    have hφ_c : Continuous (fun x => φ (x, y)) :=
      hφ.1.continuous.comp (continuous_id.prodMk continuous_const)
    rw [← intervalIntegral.integral_of_le h2piN.le]
    have hrew : (fun x => fullGalWFun0 N K r V d (x, y) * φ (x, y)) = fun x =>
        H1D.derivRep lo hi r V.1 d y * ((1 : ℝ) * φ (x, y)) +
          ∑ n ∈ Finset.Icc 1 K,
            (H1D.derivRep lo hi r (if h : n ∈ Finset.Icc 1 K then (V.2 ⟨n, h⟩).1 else 0) d y *
                (cos ((n : ℝ) * x / N) * φ (x, y)) +
             H1D.derivRep lo hi r (if h : n ∈ Finset.Icc 1 K then (V.2 ⟨n, h⟩).2 else 0) d y *
                (sin ((n : ℝ) * x / N) * φ (x, y))) :=
      funext fun x => by unfold fullGalWFun0; rw [add_mul, Finset.sum_mul]; congr 1; ring; exact Finset.sum_congr rfl fun n _ => by ring
    have hterm_φ : ∀ n ∈ Finset.Icc 1 K, Continuous (fun x =>
        H1D.derivRep lo hi r (if h : n ∈ Finset.Icc 1 K then (V.2 ⟨n, h⟩).1 else 0) d y * (cos ((n : ℝ) * x / N) * φ (x, y)) +
        H1D.derivRep lo hi r (if h : n ∈ Finset.Icc 1 K then (V.2 ⟨n, h⟩).2 else 0) d y * (sin ((n : ℝ) * x / N) * φ (x, y))) := fun n _ =>
      (((by fun_prop : Continuous fun x => cos ((n : ℝ) * x / N)).mul hφ_c).const_mul _).add
        (((by fun_prop : Continuous fun x => sin ((n : ℝ) * x / N)).mul hφ_c).const_mul _)
    rw [hrew, intervalIntegral.integral_add
      (((hφ_c.const_mul 1).const_mul _).intervalIntegrable _ _)
      ((continuous_sum_ra (Finset.Icc 1 K) _ hterm_φ).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le h2piN.le,
      intervalIntegral_sum_ra (Finset.Icc 1 K) _ _ _ fun n hn => (hterm_φ n hn).intervalIntegrable _ _]
    congr 1; refine Finset.sum_congr rfl fun n _ => ?_
    have hi1 : IntervalIntegrable (fun x => H1D.derivRep lo hi r (if h : n ∈ Finset.Icc 1 K then (V.2 ⟨n, h⟩).1 else 0) d y * (cos ((n : ℝ) * x / N) * φ (x, y))) volume 0 (2 * π * N) :=
      (show Continuous (fun x => H1D.derivRep lo hi r (if h : n ∈ Finset.Icc 1 K then (V.2 ⟨n, h⟩).1 else 0) d y * (cos ((n : ℝ) * x / N) * φ (x, y))) from
        ((by fun_prop : Continuous fun x => cos ((n : ℝ) * x / N)).mul hφ_c).const_mul _).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun x => H1D.derivRep lo hi r (if h : n ∈ Finset.Icc 1 K then (V.2 ⟨n, h⟩).2 else 0) d y * (sin ((n : ℝ) * x / N) * φ (x, y))) volume 0 (2 * π * N) :=
      (show Continuous (fun x => H1D.derivRep lo hi r (if h : n ∈ Finset.Icc 1 K then (V.2 ⟨n, h⟩).2 else 0) d y * (sin ((n : ℝ) * x / N) * φ (x, y))) from
        ((by fun_prop : Continuous fun x => sin ((n : ℝ) * x / N)).mul hφ_c).const_mul _).intervalIntegrable _ _
    rw [intervalIntegral.integral_add hi1 hi2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_of_le h2piN.le, intervalIntegral.integral_of_le h2piN.le]
  rw [hV_eq]
  simp_rw [hpull b ψ hψ, hpull 0 (dxyRaw 0 b ψ) (isCylTest_dxyRaw 0 b hψ)]
  have htermL_int : ∀ n ∈ Finset.Icc 1 K, Integrable (fun y =>
      H1D.derivRep lo hi r (if h : n ∈ Finset.Icc 1 K then (V.2 ⟨n, h⟩).1 else 0) b y *
          (∫ x in Ioc (0 : ℝ) (2 * π * N), cos ((n : ℝ) * x / N) * ψ (x, y)) +
      H1D.derivRep lo hi r (if h : n ∈ Finset.Icc 1 K then (V.2 ⟨n, h⟩).2 else 0) b y *
          (∫ x in Ioc (0 : ℝ) (2 * π * N), sin ((n : ℝ) * x / N) * ψ (x, y))) (volume.restrict (symE lo hi)) := fun n _ =>
    (hmode_int (if h : n ∈ Finset.Icc 1 K then (V.2 ⟨n, h⟩).1 else 0) b hb (fun x => cos ((n : ℝ) * x / N)) ψ (by fun_prop) hψ).add
    (hmode_int (if h : n ∈ Finset.Icc 1 K then (V.2 ⟨n, h⟩).2 else 0) b hb (fun x => sin ((n : ℝ) * x / N)) ψ (by fun_prop) hψ)
  have htermR_int : ∀ n ∈ Finset.Icc 1 K, Integrable (fun y =>
      H1D.derivRep lo hi r (if h : n ∈ Finset.Icc 1 K then (V.2 ⟨n, h⟩).1 else 0) 0 y *
          (∫ x in Ioc (0 : ℝ) (2 * π * N), cos ((n : ℝ) * x / N) * dxyRaw 0 b ψ (x, y)) +
      H1D.derivRep lo hi r (if h : n ∈ Finset.Icc 1 K then (V.2 ⟨n, h⟩).2 else 0) 0 y *
          (∫ x in Ioc (0 : ℝ) (2 * π * N), sin ((n : ℝ) * x / N) * dxyRaw 0 b ψ (x, y))) (volume.restrict (symE lo hi)) := fun n _ =>
    (hmode_int (if h : n ∈ Finset.Icc 1 K then (V.2 ⟨n, h⟩).1 else 0) 0 (Nat.zero_le r) (fun x => cos ((n : ℝ) * x / N)) (dxyRaw 0 b ψ) (by fun_prop) (isCylTest_dxyRaw 0 b hψ)).add
    (hmode_int (if h : n ∈ Finset.Icc 1 K then (V.2 ⟨n, h⟩).2 else 0) 0 (Nat.zero_le r) (fun x => sin ((n : ℝ) * x / N)) (dxyRaw 0 b ψ) (by fun_prop) (isCylTest_dxyRaw 0 b hψ))
  have hsum_intL := integrable_sum_ra (Finset.Icc 1 K) _ htermL_int
  have hsum_intR := integrable_sum_ra (Finset.Icc 1 K) _ htermR_int
  rw [integral_add (hmode_int V.1 b hb (fun _ => 1) ψ continuous_const hψ) hsum_intL,
    integral_add (hmode_int V.1 0 (Nat.zero_le r) (fun _ => 1) (dxyRaw 0 b ψ) continuous_const (isCylTest_dxyRaw 0 b hψ)) hsum_intR,
    integral_sum_ra (Finset.Icc 1 K) _ htermL_int,
    integral_sum_ra (Finset.Icc 1 K) _ htermR_int,
    zero_add, hibp_mode V.1 (fun _ => 1) continuous_const]
  have hsum_eq : (∑ n ∈ Finset.Icc 1 K, ∫ y in symE lo hi,
      (H1D.derivRep lo hi r (if h : n ∈ Finset.Icc 1 K then (V.2 ⟨n, h⟩).1 else 0) 0 y *
          (∫ x in Ioc (0 : ℝ) (2 * π * N), cos ((n : ℝ) * x / N) * dxyRaw 0 b ψ (x, y)) +
       H1D.derivRep lo hi r (if h : n ∈ Finset.Icc 1 K then (V.2 ⟨n, h⟩).2 else 0) 0 y *
          (∫ x in Ioc (0 : ℝ) (2 * π * N), sin ((n : ℝ) * x / N) * dxyRaw 0 b ψ (x, y)))) =
      (-1 : ℝ) ^ b * ∑ n ∈ Finset.Icc 1 K, ∫ y in symE lo hi,
        (H1D.derivRep lo hi r (if h : n ∈ Finset.Icc 1 K then (V.2 ⟨n, h⟩).1 else 0) b y *
            (∫ x in Ioc (0 : ℝ) (2 * π * N), cos ((n : ℝ) * x / N) * ψ (x, y)) +
         H1D.derivRep lo hi r (if h : n ∈ Finset.Icc 1 K then (V.2 ⟨n, h⟩).2 else 0) b y *
            (∫ x in Ioc (0 : ℝ) (2 * π * N), sin ((n : ℝ) * x / N) * ψ (x, y))) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ => ?_
    rw [integral_add (hmode_int _ 0 (Nat.zero_le r) _ _ (by fun_prop) (isCylTest_dxyRaw 0 b hψ))
        (hmode_int _ 0 (Nat.zero_le r) _ _ (by fun_prop) (isCylTest_dxyRaw 0 b hψ)),
      integral_add (hmode_int _ b hb _ _ (by fun_prop) hψ) (hmode_int _ b hb _ _ (by fun_prop) hψ),
      hibp_mode _ _ (by fun_prop), hibp_mode _ _ (by fun_prop), ← mul_add]
  rw [hsum_eq, ← mul_add]

/-- One-step `x`-IBP relating `HasWeakDxy (a + 1) b` on `fullGalSynth U` to `HasWeakDxy a b` on
`fullGalSynth (fullGalDxCLM U)`. -/
lemma fullGalSynth_hasWeakDxy_stepX {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi) {N K r : ℕ}
    (hN : 1 ≤ N) (hr : 1 ≤ r) (U : FullGalH lo hi K r) (a b : ℕ)
    {W : Lp ℝ 2 (cylMeas (N : ℝ) lo hi)}
    (hW : HasWeakDxy (N : ℝ) lo hi a b (fullGalSynth N K r (fullGalDxCLM N K r U)) W) :
    HasWeakDxy (N : ℝ) lo hi (a + 1) b (fullGalSynth N K r U) W := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  have h2piN : (0 : ℝ) < 2 * π * N := by positivity
  intro ψ hψ
  have hU_lp := fullGalWFun0_memLp hlo hlt N U 0 (Nat.zero_le r)
  have hUx_lp := fullGalWFun0_memLp hlo hlt N (fullGalDxCLM N K r U) 0 (Nat.zero_le r)
  have hψ1_lp := isCylTest_memLp hlo (isCylTest_dxyRaw (a + 1) b hψ)
  have hψ0_lp := isCylTest_memLp hlo (isCylTest_dxyRaw a b hψ)
  have hint1 : Integrable (fun q => fullGalSynth N K r U q * dxyRaw (a + 1) b ψ q) (cylMeas (N : ℝ) lo hi) :=
    hU_lp.integrable_mul hψ1_lp
  have hint2 : Integrable (fun q => fullGalSynth N K r (fullGalDxCLM N K r U) q * dxyRaw a b ψ q)
      (cylMeas (N : ℝ) lo hi) := hUx_lp.integrable_mul hψ0_lp
  have hibp_cyl : (∫ q, fullGalSynth N K r U q * dxyRaw (a + 1) b ψ q ∂(cylMeas (N : ℝ) lo hi)) =
      -(∫ q, fullGalSynth N K r (fullGalDxCLM N K r U) q * dxyRaw a b ψ q ∂(cylMeas (N : ℝ) lo hi)) := by
    unfold cylMeas at hint1 hint2 ⊢
    rw [integral_prod_symm _ hint1, integral_prod_symm _ hint2, ← integral_neg]
    refine setIntegral_congr_fun (measurableSet_symE hlo) fun y hy => ?_
    rw [← intervalIntegral.integral_of_le h2piN.le, ← intervalIntegral.integral_of_le h2piN.le]
    let u_x : ℝ → ℝ := fun x => fullGalSynth N K r U (x, y)
    let v_x : ℝ → ℝ := fun x => dxyRaw a b ψ (x, y)
    have hu_d : ∀ x ∈ uIcc (0 : ℝ) (2 * π * N), HasDerivAt u_x (fullGalSynth N K r (fullGalDxCLM N K r U) (x, y)) x := by
      intro x _
      have h1 := dxFn_fullGalSynth (N := N) hlo hr U (q := (x, y)) hy
      have hcd : ContDiff ℝ ∞ u_x := by
        unfold u_x fullGalSynth trigSumH1D
        dsimp only
        refine contDiff_const.add (ContDiff.sum (f := fun n (x : ℝ) =>
          H1D.derivRep lo hi r ((fun n => if h : n ∈ Finset.Icc 1 K then (U.2 ⟨n, h⟩).1 else 0) n) 0 y *
            cos ((n : ℝ) * x / (N : ℝ)) +
          H1D.derivRep lo hi r ((fun n => if h : n ∈ Finset.Icc 1 K then (U.2 ⟨n, h⟩).2 else 0) n) 0 y *
            sin ((n : ℝ) * x / (N : ℝ))) fun n _ => ?_)
        exact (contDiff_const.mul (Real.contDiff_cos.comp ((contDiff_const.mul contDiff_id).div_const _))).add
          (contDiff_const.mul (Real.contDiff_sin.comp ((contDiff_const.mul contDiff_id).div_const _)))
      have hd := (hcd.differentiable (by simp)).differentiableAt (x := x) |>.hasDerivAt
      rwa [show deriv u_x x = fullGalSynth N K r (fullGalDxCLM N K r U) (x, y) from h1] at hd
    have hv_d : ∀ x ∈ uIcc (0 : ℝ) (2 * π * N), HasDerivAt v_x (dxyRaw (a + 1) b ψ (x, y)) x := by
      intro x _
      have hcd : ContDiff ℝ ∞ v_x :=
        (isCylTest_dxyRaw a b hψ).1.comp (contDiff_id.prodMk contDiff_const)
      have hd := (hcd.differentiable (by simp)).differentiableAt (x := x) |>.hasDerivAt
      have heq : deriv v_x x = dxyRaw (a + 1) b ψ (x, y) := (dxyRaw_eq_deriv_x a b hψ.1 (x, y)).symm
      rwa [heq] at hd
    have hu'_c : Continuous (fun x => fullGalSynth N K r (fullGalDxCLM N K r U) (x, y)) := by
      unfold fullGalSynth trigSumH1D
      dsimp only
      exact continuous_const.add (continuous_sum_ra (Finset.Icc 1 K) _ fun n _ => by fun_prop)
    have hv'_c : Continuous (fun x => dxyRaw (a + 1) b ψ (x, y)) :=
      (isCylTest_dxyRaw (a + 1) b hψ).1.continuous.comp (continuous_id.prodMk continuous_const)
    have hprod := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu_d hv_d
      (hu'_c.intervalIntegrable _ _) (hv'_c.intervalIntegrable _ _)
    have hper_u : u_x (2 * π * N) = u_x 0 := by
      have h := fullGalSynth_perX hN U (0, y); simpa [u_x] using h
    have hper_v : v_x (2 * π * N) = v_x 0 := by
      have h := (isCylTest_dxyRaw a b hψ).2.1 (0, y); simpa [v_x] using h
    rw [hper_u, hper_v, sub_self] at hprod
    linarith
  have hstep' := hW ψ hψ
  rw [hibp_cyl, show a + 1 + b = (a + b) + 1 by omega, pow_succ]
  linarith [hstep']

/-- **Exact weak derivative and Parseval formula for `∂_x^a ∂_y^b (fullGalSynth N K r U)`:** -/
theorem fullGalSynth_hasWeakDxy_parseval {P : Profile} (hP : P.IsStrip) {N K r : ℕ}
    (hN : 1 ≤ N) (hr : 1 ≤ r) (U : FullGalH P.lo P.hi K r) (a b : ℕ) (hb : b ≤ r) :
    let W := (fullGalWFun_memLp hP.lo_pos hP.lo_lt_hi N U a b hb).toLp (fullGalWFun N K r U a b)
    HasWeakDxy (N : ℝ) P.lo P.hi a b (fullGalSynth N K r U) W ∧
    ‖W‖ ^ 2 = fullGalDxySq hP.lo_pos hP.lo_lt_hi N K r a b U := by
  have hlo := hP.lo_pos
  have hlt := hP.lo_lt_hi
  have hweak : HasWeakDxy (N : ℝ) P.lo P.hi a b (fullGalSynth N K r U)
      ((fullGalWFun_memLp hlo hlt N U a b hb).toLp (fullGalWFun N K r U a b)) := by
    induction a generalizing U with
    | zero => exact fullGalSynth_hasWeakDy hlo hlt hN U b hb
    | succ a ih =>
      have hcomm : fullGalDxPowCLM N K r a (fullGalDxCLM N K r U) = fullGalDxPowCLM N K r (a + 1) U := by
        clear ih
        induction a with
        | zero => rfl
        | succ a ih' => rw [fullGalDxPowCLM_succ, ih']; rfl
      have hstep := fullGalSynth_hasWeakDxy_stepX hlo hlt hN hr U a b (ih (fullGalDxCLM N K r U))
      have hW_eq : (fullGalWFun_memLp hlo hlt N (fullGalDxCLM N K r U) a b hb).toLp
            (fullGalWFun N K r (fullGalDxCLM N K r U) a b) =
          (fullGalWFun_memLp hlo hlt N U (a + 1) b hb).toLp
            (fullGalWFun N K r U (a + 1) b) := by
        apply Lp.ext
        filter_upwards [(fullGalWFun_memLp hlo hlt N (fullGalDxCLM N K r U) a b hb).coeFn_toLp,
          (fullGalWFun_memLp hlo hlt N U (a + 1) b hb).coeFn_toLp] with q h1 h2
        rw [h1, h2]; unfold fullGalWFun; rw [hcomm]
      rwa [hW_eq] at hstep
  refine ⟨hweak, ?_⟩
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  have hint_eq : (∫ q, ⟪((fullGalWFun_memLp hlo hlt N U a b hb).toLp
        (fullGalWFun N K r U a b) : ℝ × ℝ → ℝ) q,
      ((fullGalWFun_memLp hlo hlt N U a b hb).toLp
        (fullGalWFun N K r U a b) : ℝ × ℝ → ℝ) q⟫ ∂(cylMeas (N : ℝ) P.lo P.hi)) =
      ∫ q, fullGalWFun N K r U a b q * fullGalWFun N K r U a b q ∂(cylMeas (N : ℝ) P.lo P.hi) := by
    refine integral_congr_ae ?_
    filter_upwards [(fullGalWFun_memLp hlo hlt N U a b hb).coeFn_toLp] with q hq
    simp only [RCLike.inner_apply, conj_trivial]; rw [hq]
  rw [hint_eq, fullGalWFun_inner_eq hP hN U U a b hb, fullGalDerivToL2CLM_inner_self]

/-- Exact equality `weakL2Raw a b (fullGalSynth U) = ofReal (√(fullGalDxySq a b U))`. -/
lemma weakL2Raw_fullGalSynth_eq {P : Profile} (hP : P.IsStrip) {N K r : ℕ}
    (hN : 1 ≤ N) (hr : 1 ≤ r) (U : FullGalH P.lo P.hi K r) (a b : ℕ) (hb : b ≤ r) :
    weakL2Raw (N : ℝ) P.lo P.hi a b (fullGalSynth N K r U) =
      ENNReal.ofReal (√(fullGalDxySq hP.lo_pos hP.lo_lt_hi N K r a b U)) := by
  have hlo := hP.lo_pos
  have hlt := hP.lo_lt_hi
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  obtain ⟨hweak, hsq⟩ := fullGalSynth_hasWeakDxy_parseval hP hN hr U a b hb
  set W := (fullGalWFun_memLp hlo hlt N U a b hb).toLp (fullGalWFun N K r U a b)
  have hnorm_eq : ‖W‖ = √(fullGalDxySq hlo hlt N K r a b U) := by
    rw [← hsq, Real.sqrt_sq (norm_nonneg W)]
  have hle : weakL2Raw (N : ℝ) P.lo P.hi a b (fullGalSynth N K r U) ≤ ENNReal.ofReal ‖W‖ :=
    weakL2Raw_le_of_hasWeakDxy hlo hweak
  have hge : ENNReal.ofReal ‖W‖ ≤ weakL2Raw (N : ℝ) P.lo P.hi a b (fullGalSynth N K r U) := by
    have hU_int : IntegrableOn (fullGalSynth N K r U) (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE P.lo P.hi) volume :=
      (((fullGalSynth_continuousOn hP hr U).mono (prod_mono (subset_univ _) subset_rfl)).integrableOn_compact
        (isCompact_Icc.prod (isCompact_symE (hi := P.hi) hlo))).mono_set (prod_mono Ioc_subset_Icc_self subset_rfl)
    by_cases htop : weakL2Raw (N : ℝ) P.lo P.hi a b (fullGalSynth N K r U) = ⊤
    · rw [htop]; exact le_top
    · have hle_real : ‖W‖ ≤ (weakL2Raw (N : ℝ) P.lo P.hi a b (fullGalSynth N K r U)).toReal :=
        norm_le_of_hasWeakDxy_weakL2Raw hNpos hlo hlt ENNReal.toReal_nonneg hU_int hweak
          (by rw [ENNReal.ofReal_toReal htop])
      exact (ENNReal.ofReal_le_ofReal hle_real).trans (by rw [ENNReal.ofReal_toReal htop])
  rw [← hnorm_eq]; exact le_antisymm hle hge

/-- Exact equivalence `HmLeJ (N : ℝ) P i j (fullGalSynth N K r U) A ↔ fullGalHmJSq ... U ≤ A ^ 2`. -/
theorem fullGalHmJSq_iff_hmLeJ {P : Profile} (hP : P.IsStrip) {N K r i j : ℕ}
    (hN : 1 ≤ N) (hr : 1 ≤ r) (hi : i ≤ r) (U : FullGalH P.lo P.hi K r) {A : ℝ} (_hA : 0 ≤ A) :
    HmLeJ (N : ℝ) P i j (fullGalSynth N K r U) A ↔
      fullGalHmJSq hP.lo_pos hP.lo_lt_hi N K r i j U ≤ A ^ 2 := by
  have hlo := hP.lo_pos
  have hlt := hP.lo_lt_hi
  have hsq_eq : hmSq (N : ℝ) P i j (fullGalSynth N K r U) =
      ENNReal.ofReal (fullGalHmJSq hlo hlt N K r i j U) := by
    unfold hmSq fullGalHmJSq
    have hinner : ∀ a ∈ Finset.range (i + 1),
        (∑ b ∈ Finset.range (min j (i - a) + 1), weakL2 (N : ℝ) P a b (fullGalSynth N K r U) ^ 2) =
          ENNReal.ofReal (∑ b ∈ Finset.range (min j (i - a) + 1), fullGalDxySq hlo hlt N K r a b U) := by
      intro a ha
      rw [ENNReal.ofReal_sum_of_nonneg (fun b _ => fullGalDxySq_nonneg hlo hlt N K r a b U)]
      refine Finset.sum_congr rfl fun b hb => ?_
      have hb_le : b ≤ r := by rw [Finset.mem_range] at ha hb; omega
      rw [weakL2_eq_raw, weakL2Raw_fullGalSynth_eq hP hN hr U a b hb_le, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _),
        Real.sq_sqrt (fullGalDxySq_nonneg hlo hlt N K r a b U)]
    rw [Finset.sum_congr rfl hinner,
      ← ENNReal.ofReal_sum_of_nonneg (fun a _ => Finset.sum_nonneg fun b _ => fullGalDxySq_nonneg hlo hlt N K r a b U)]
  have hint : Integrable (fullGalSynth N K r U) (cylMeasure (N : ℝ) P) := by
    have hcyl : cylMeasure (N : ℝ) P = volume.restrict (Ioc (0 : ℝ) (2 * π * N) ×ˢ P.E) := by
      unfold cylMeasure; rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    rw [hcyl]
    exact (((fullGalSynth_continuousOn hP hr U).mono (prod_mono (subset_univ _) subset_rfl)).integrableOn_compact
      (isCompact_Icc.prod (isCompact_symE (hi := P.hi) hlo))).mono_set (prod_mono Ioc_subset_Icc_self subset_rfl)
  constructor
  · intro h
    have h1 := h.2; rw [hsq_eq] at h1
    exact (ENNReal.ofReal_le_ofReal_iff (sq_nonneg A)).1 h1
  · intro h
    exact ⟨hint, by rw [hsq_eq]; exact ENNReal.ofReal_le_ofReal h⟩

/-- `fullGalSynth (fullGalProj g) = cylProj (Finset.range (K + 1)) g` pointwise on `P.E`. -/
lemma fullGalSynth_fullGalProj_eq_cylProj {P : Profile} (hP : P.IsStrip) {N K r : ℕ}
    (hN : 1 ≤ N) (hr : 1 ≤ r) {g : ℝ × ℝ → ℝ} {A : ℝ} (hA : 0 ≤ A)
    (hg_c : ContinuousOn g (univ ×ˢ P.E)) (hg_hm : HmLe (N : ℝ) P r g A) :
    ∀ q : ℝ × ℝ, q.2 ∈ P.E →
      fullGalSynth N K r (fullGalProj P.lo P.hi N K r g) q =
        cylProj N (Finset.range (K + 1) : Set ℕ) g q := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  obtain ⟨_, _, hExt⟩ := fullGalProj_props hP r hr
  obtain ⟨h0, hcs, _, _⟩ := hExt (K := K) hN hA hg_c hg_hm
  have hS_bd : ∀ n ∈ (Finset.range (K + 1) : Set ℕ), (n : ℝ) / N ≤ (K : ℝ) / N := fun n hn => by
    have hle : n ≤ K := Nat.lt_succ_iff.1 (Finset.mem_range.1 hn)
    exact div_le_div_of_nonneg_right (Nat.cast_le.2 hle) hNpos.le
  intro q hq
  rw [cylProj_eq_finset_sum hN (R := (K : ℝ) / N) (by positivity) hS_bd g q]
  have hfl : Nat.floor ((K : ℝ) / (N : ℝ) * (N : ℝ)) = K := by
    rw [div_mul_cancel₀ _ hNpos.ne']; exact Nat.floor_natCast K
  rw [hfl, Finset.sum_filter]
  refine Eq.trans ?_ (Finset.sum_congr rfl fun n hn => (ite_eq_left (Finset.mem_coe.2 hn)).symm)
  rw [Finset.sum_range_succ']
  simp only [↓reduceIte, add_comm]
  unfold fullGalSynth trigSumH1D
  rw [h0 q.2 hq]
  have hm0 : fMode0Raw N g q.2 = cylMode0 N g q.2 := rfl
  rw [hm0]; refine congrArg (fun z : ℝ => cylMode0 N g q.2 + z) ?_
  have hIcc : Finset.Icc 1 K = (Finset.range K).image (· + 1) := by
    ext n; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    constructor
    · intro ⟨h1, h2⟩; exact ⟨n - 1, by omega, by omega⟩
    · rintro ⟨k, hk, rfl⟩; omega
  refine Eq.trans (Finset.sum_congr hIcc fun _ _ => rfl) ?_
  rw [Finset.sum_image (fun _ _ _ _ h => Nat.succ.inj h)]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk_mem : k + 1 ∈ Finset.Icc 1 K := Finset.mem_Icc.2 ⟨by omega, by rw [Finset.mem_range] at hk; omega⟩
  simp only [dite_eq_left hk_mem, Nat.succ_ne_zero, ↓reduceIte]
  rw [(hcs ⟨k + 1, hk_mem⟩ q.2 hq).1, (hcs ⟨k + 1, hk_mem⟩ q.2 hq).2]
  rfl

/-- Exact `H^i_j` contraction of `fullGalProj` (constant `1`!) via `weakL2Raw_cylProj_finite_bernstein`. -/
theorem fullGalProj_hmJSq_le {P : Profile} (hP : P.IsStrip) {N K r i j : ℕ}
    (hN : 1 ≤ N) (hr : 1 ≤ r) (hi : i ≤ r) {g : ℝ × ℝ → ℝ} {A_r A_ij : ℝ}
    (hAr : 0 ≤ A_r) (hAij : 0 ≤ A_ij)
    (hg_c : ContinuousOn g (univ ×ˢ P.E)) (hg_hmr : HmLe (N : ℝ) P r g A_r)
    (hg_hm : HmLeJ (N : ℝ) P i j g A_ij) :
    fullGalHmJSq hP.lo_pos hP.lo_lt_hi N K r i j (fullGalProj P.lo P.hi N K r g) ≤ A_ij ^ 2 ∧
    HmLeJ (N : ℝ) P i j (fullGalSynth N K r (fullGalProj P.lo P.hi N K r g)) A_ij := by
  have hlo := hP.lo_pos
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  have hmeas_eq : cylMeas (N : ℝ) P.lo P.hi = volume.restrict (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE P.lo P.hi) := by
    rw [cylMeas, Measure.prod_restrict, Measure.volume_eq_prod]
  have hae_cyl : ∀ᵐ q ∂(cylMeas (N : ℝ) P.lo P.hi), q.2 ∈ P.E := by
    rw [hmeas_eq]
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (measurableSet_symE hlo))] with q hq; exact hq.2
  have hg_int : IntegrableOn g (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE P.lo P.hi) volume :=
    ((hg_c.mono (prod_mono (subset_univ _) subset_rfl)).integrableOn_compact
      (isCompact_Icc.prod (isCompact_symE (hi := P.hi) hlo))).mono_set (prod_mono Ioc_subset_Icc_self subset_rfl)
  have hS_bd : ∀ n ∈ (Finset.range (K + 1) : Set ℕ), (n : ℝ) / N ≤ (K : ℝ) / N := fun n hn =>
    div_le_div_of_nonneg_right (Nat.cast_le.2 (Nat.lt_succ_iff.1 (Finset.mem_range.1 hn))) hNpos.le
  have hweak_le : ∀ a b : ℕ, a + b ≤ i → b ≤ j →
      weakL2 (N : ℝ) P a b (fullGalSynth N K r (fullGalProj P.lo P.hi N K r g)) ≤
        weakL2 (N : ℝ) P a b g := by
    intro a b hab hb
    rw [weakL2_eq_raw, weakL2_eq_raw]
    have heq : weakL2Raw (N : ℝ) P.lo P.hi a b (fullGalSynth N K r (fullGalProj P.lo P.hi N K r g)) =
        weakL2Raw (N : ℝ) P.lo P.hi a b (cylProj N (Finset.range (K + 1) : Set ℕ) g) := by
      unfold weakL2Raw
      refine iSup_congr fun ψ => congrArg ENNReal.ofReal (congrArg abs (integral_congr_ae ?_))
      filter_upwards [hae_cyl] with q hq
      rw [fullGalSynth_fullGalProj_eq_cylProj hP hN hr hAr hg_c hg_hmr q hq]
    rw [heq]
    have hlt_top : weakL2Raw (N : ℝ) P.lo P.hi a b g ≠ ⊤ := by
      have h1 : weakL2Raw (N : ℝ) P.lo P.hi a b g ≤ ENNReal.ofReal A_ij :=
        weakL2Raw_le_of_HmLeJRaw hAij hg_hm hab hb
      exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top h1
    have h1 := weakL2Raw_cylProj_finite_bernstein hN hlo (R := (K : ℝ) / N) (by positivity)
      ENNReal.toReal_nonneg hS_bd hg_int 0 (by rw [ENNReal.ofReal_toReal hlt_top])
    simpa [ENNReal.ofReal_toReal hlt_top] using h1
  have hhm : HmLeJ (N : ℝ) P i j (fullGalSynth N K r (fullGalProj P.lo P.hi N K r g)) A_ij := by
    refine ⟨(fullGalHmJSq_iff_hmLeJ hP (i := i) (j := j) hN hr hi (fullGalProj P.lo P.hi N K r g)
        (Real.sqrt_nonneg _)).2 (le_of_eq (Real.sq_sqrt (fullGalHmJSq_nonneg _ _ _ _ _ _ _ _)).symm) |>.1, ?_⟩
    calc hmSq (N : ℝ) P i j (fullGalSynth N K r (fullGalProj P.lo P.hi N K r g))
        ≤ hmSq (N : ℝ) P i j g := by
          unfold hmSq
          refine Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb => ?_
          have h1 := hweak_le a b (by rw [Finset.mem_range] at ha hb; omega) (by rw [Finset.mem_range] at hb; omega)
          gcongr
      _ ≤ ENNReal.ofReal (A_ij ^ 2) := hg_hm.2
  exact ⟨(fullGalHmJSq_iff_hmLeJ hP hN hr hi (fullGalProj P.lo P.hi N K r g) hAij).1 hhm, hhm⟩

/-- Mode-`0..K` `IsCylTest` approximation of `fullGalWFun U a b` in `L²(cylMeas)`. -/
private lemma exists_modeK_cylTest_L2_approx {P : Profile} (hP : P.IsStrip) {N K r : ℕ}
    (hN : 1 ≤ N) (U : FullGalH P.lo P.hi K r) (a b : ℕ) (hb : b ≤ r) {δ₀ : ℝ} (hδ₀ : 0 < δ₀) :
    ∃ (ψ : ℝ × ℝ → ℝ) (hψ : IsCylTest (N : ℝ) P.lo P.hi ψ),
      (∀ q : ℝ × ℝ, q.2 ∈ P.E → cylProj N (Finset.range (K + 1) : Set ℕ) ψ q = ψ q) ∧
      ‖(fullGalWFun_memLp hP.lo_pos hP.lo_lt_hi N U a b hb).toLp (fullGalWFun N K r U a b) -
        (isCylTest_memLp hP.lo_pos hψ).toLp ψ‖ ≤ δ₀ := by
  have hlo := hP.lo_pos
  have hlt := hP.lo_lt_hi
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  have h2piN_pos : 0 < 2 * π * (N : ℝ) := by positivity
  have hpiN_pos : 0 < π * (N : ℝ) := by positivity
  have hS_bd : ∀ n ∈ (Finset.range (K + 1) : Set ℕ), (n : ℝ) / N ≤ (K : ℝ) / N := fun n hn =>
    div_le_div_of_nonneg_right (Nat.cast_le.2 (Nat.lt_succ_iff.1 (Finset.mem_range.1 hn))) hNpos.le
  set Ua := fullGalDxPowCLM N K r a U
  set WU_lp := (fullGalWFun_memLp hlo hlt N U a b hb).toLp (fullGalWFun N K r U a b)
  set η0 : ℝ := δ₀ / (√(2 * π * (N : ℝ)) * (2 * (K : ℝ) + 2))
  set η1 : ℝ := δ₀ / (√(π * (N : ℝ)) * (2 * (K : ℝ) + 2))
  have hη0_pos : 0 < η0 := by positivity
  have hη1_pos : 0 < η1 := by positivity
  obtain ⟨φ₀, hφ₀_t, hφ₀_lp, hφ₀_ap⟩ :=
    exists_isTest1D_L2_approx hlo hlt (H1D.derivL2CLM hlo hlt r b Ua.1) hη0_pos
  have hpick : ∀ n : {n : ℕ // n ∈ Finset.Icc 1 K},
      ∃ (φc φs : ℝ → ℝ), IsTest1D P.lo P.hi φc ∧ IsTest1D P.lo P.hi φs ∧
        ∃ (hφc_lp : MemLp φc 2 (volume.restrict (symE P.lo P.hi)))
          (hφs_lp : MemLp φs 2 (volume.restrict (symE P.lo P.hi))),
          ‖H1D.derivL2CLM hlo hlt r b (Ua.2 n).1 - hφc_lp.toLp φc‖ < η1 ∧
          ‖H1D.derivL2CLM hlo hlt r b (Ua.2 n).2 - hφs_lp.toLp φs‖ < η1 := fun n => by
    obtain ⟨φc, h1, h1lp, h1a⟩ := exists_isTest1D_L2_approx hlo hlt (H1D.derivL2CLM hlo hlt r b (Ua.2 n).1) hη1_pos
    obtain ⟨φs, h2, h2lp, h2a⟩ := exists_isTest1D_L2_approx hlo hlt (H1D.derivL2CLM hlo hlt r b (Ua.2 n).2) hη1_pos
    exact ⟨φc, φs, h1, h2, h1lp, h2lp, h1a, h2a⟩
  choose φc φs hφc_t hφs_t hφc_lp hφs_lp hφc_ap hφs_ap using hpick
  let ψ : ℝ × ℝ → ℝ := fun q => φ₀ q.2 +
    ∑ n ∈ Finset.Icc 1 K,
      ((if h : n ∈ Finset.Icc 1 K then φc ⟨n, h⟩ q.2 else 0) * cos ((n : ℝ) * q.1 / (N : ℝ)) +
       (if h : n ∈ Finset.Icc 1 K then φs ⟨n, h⟩ q.2 else 0) * sin ((n : ℝ) * q.1 / (N : ℝ)))
  have hprod_test : ∀ (φ : ℝ → ℝ) (trig : ℝ → ℝ), IsTest1D P.lo P.hi φ →
      ContDiff ℝ ∞ trig → (∀ x, trig (x + 2 * π * (N : ℝ)) = trig x) →
      IsCylTest (N : ℝ) P.lo P.hi (fun q => φ q.2 * trig q.1) := fun φ trig hφ htr hper => by
    obtain ⟨δ, hδ, hsupp⟩ := hφ.2
    exact ⟨(hφ.1.comp contDiff_snd).mul (htr.comp contDiff_fst),
      fun q => by dsimp; rw [hper q.1], ⟨δ, hδ, fun q hq => by dsimp; rw [hsupp q.2 hq, zero_mul]⟩⟩
  have hψ_test : IsCylTest (N : ℝ) P.lo P.hi ψ := by
    have h0 : IsCylTest (N : ℝ) P.lo P.hi (fun q => φ₀ q.2) := by
      simpa using hprod_test φ₀ (fun _ => 1) hφ₀_t contDiff_const (fun _ => rfl)
    have hsum : ∀ (S : Finset ℕ), (∀ n ∈ S, IsCylTest (N : ℝ) P.lo P.hi
        (fun q : ℝ × ℝ => (if h : n ∈ Finset.Icc 1 K then φc ⟨n, h⟩ q.2 else 0) * cos ((n : ℝ) * q.1 / (N : ℝ)) +
          (if h : n ∈ Finset.Icc 1 K then φs ⟨n, h⟩ q.2 else 0) * sin ((n : ℝ) * q.1 / (N : ℝ)))) →
        IsCylTest (N : ℝ) P.lo P.hi (fun q : ℝ × ℝ => ∑ n ∈ S,
          ((if h : n ∈ Finset.Icc 1 K then φc ⟨n, h⟩ q.2 else 0) * cos ((n : ℝ) * q.1 / (N : ℝ)) +
           (if h : n ∈ Finset.Icc 1 K then φs ⟨n, h⟩ q.2 else 0) * sin ((n : ℝ) * q.1 / (N : ℝ)))) := by
      intro S
      induction S using Finset.induction_on with
      | empty => intro _; simpa using isCylTest_zero (N : ℝ) P.lo P.hi
      | insert a s ha ih =>
        intro hS
        have heq : (fun q : ℝ × ℝ => ∑ n ∈ insert a s,
            ((if h : n ∈ Finset.Icc 1 K then φc ⟨n, h⟩ q.2 else 0) * cos ((n : ℝ) * q.1 / (N : ℝ)) +
             (if h : n ∈ Finset.Icc 1 K then φs ⟨n, h⟩ q.2 else 0) * sin ((n : ℝ) * q.1 / (N : ℝ)))) =
            fun q : ℝ × ℝ => ((if h : a ∈ Finset.Icc 1 K then φc ⟨a, h⟩ q.2 else 0) * cos ((a : ℝ) * q.1 / (N : ℝ)) +
              (if h : a ∈ Finset.Icc 1 K then φs ⟨a, h⟩ q.2 else 0) * sin ((a : ℝ) * q.1 / (N : ℝ))) +
              ∑ n ∈ s, ((if h : n ∈ Finset.Icc 1 K then φc ⟨n, h⟩ q.2 else 0) * cos ((n : ℝ) * q.1 / (N : ℝ)) +
               (if h : n ∈ Finset.Icc 1 K then φs ⟨n, h⟩ q.2 else 0) * sin ((n : ℝ) * q.1 / (N : ℝ))) :=
          funext fun q => Finset.sum_insert ha
        rw [heq]
        exact isCylTest_add (hS a (Finset.mem_insert_self a s))
          (ih fun n hn => hS n (Finset.mem_insert_of_mem hn))
    refine isCylTest_add h0 (hsum (Finset.Icc 1 K) fun n hn => ?_)
    have hc_per : ∀ x, cos ((n : ℝ) * (x + 2 * π * (N : ℝ)) / (N : ℝ)) = cos ((n : ℝ) * x / (N : ℝ)) := fun x => by
      rw [show (n : ℝ) * (x + 2 * π * (N : ℝ)) / (N : ℝ) = (n : ℝ) * x / (N : ℝ) + (n : ℕ) * (2 * π) by
        field_simp [hNpos.ne']]
      exact Real.cos_add_nat_mul_two_pi _ n
    have hs_per : ∀ x, sin ((n : ℝ) * (x + 2 * π * (N : ℝ)) / (N : ℝ)) = sin ((n : ℝ) * x / (N : ℝ)) := fun x => by
      rw [show (n : ℝ) * (x + 2 * π * (N : ℝ)) / (N : ℝ) = (n : ℝ) * x / (N : ℝ) + (n : ℕ) * (2 * π) by
        field_simp [hNpos.ne']]
      exact Real.sin_add_nat_mul_two_pi _ n
    simp only [dite_eq_left hn]
    exact isCylTest_add
      (hprod_test (φc ⟨n, hn⟩) _ (hφc_t ⟨n, hn⟩)
        (Real.contDiff_cos.comp ((contDiff_const.mul contDiff_id).div_const _)) hc_per)
      (hprod_test (φs ⟨n, hn⟩) _ (hφs_t ⟨n, hn⟩)
        (Real.contDiff_sin.comp ((contDiff_const.mul contDiff_id).div_const _)) hs_per)
  refine ⟨ψ, hψ_test, ?_, ?_⟩
  · intro q _
    rw [cylProj_eq_finset_sum hN (R := (K : ℝ) / N) (by positivity) hS_bd ψ q]
    have hfl : Nat.floor ((K : ℝ) / (N : ℝ) * (N : ℝ)) = K := by
      rw [div_mul_cancel₀ _ hNpos.ne']; exact Nat.floor_natCast K
    rw [hfl, Finset.sum_filter]
    refine Eq.trans (Finset.sum_congr rfl fun n hn => ite_eq_left (Finset.mem_coe.2 hn)) ?_
    rw [Finset.sum_range_succ']
    simp only [↓reduceIte, add_comm]
    have hcos_zero : ∀ n : ℕ, 1 ≤ n → (∫ x in (0 : ℝ)..(2 * π * N), cos ((n : ℝ) * x / N)) = 0 := fun n hn1 => by
      simpa [Int.cast_natCast] using integral_cos_int_div N hN (n : ℤ) (by omega)
    have hsin_zero : ∀ n : ℕ, (∫ x in (0 : ℝ)..(2 * π * N), sin ((n : ℝ) * x / N)) = 0 := fun n => by
      simpa [Int.cast_natCast] using integral_sin_int_div N hN (n : ℤ)
    have hIcc : Finset.Icc 1 K = (Finset.range K).image (· + 1) := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      constructor
      · intro ⟨h1, h2⟩; exact ⟨n - 1, by omega, by omega⟩
      · rintro ⟨k, hk, rfl⟩; omega
    have hm0 : cylMode0 N ψ q.2 = φ₀ q.2 := by
      unfold cylMode0 ψ; dsimp only
      rw [intervalIntegral.integral_add (continuous_const.intervalIntegrable _ _)
        ((continuous_sum_ra (Finset.Icc 1 K) _ fun n _ => by fun_prop).intervalIntegrable _ _),
        intervalIntegral.integral_const, smul_eq_mul, sub_zero,
        intervalIntegral_sum_ra (Finset.Icc 1 K) _ _ _ fun n _ => (by fun_prop : Continuous fun x => _).intervalIntegrable _ _]
      have hsz : (∑ n ∈ Finset.Icc 1 K, ∫ x in (0 : ℝ)..(2 * π * N),
          ((if h : n ∈ Finset.Icc 1 K then φc ⟨n, h⟩ q.2 else 0) * cos ((n : ℝ) * x / N) +
           (if h : n ∈ Finset.Icc 1 K then φs ⟨n, h⟩ q.2 else 0) * sin ((n : ℝ) * x / N))) = 0 :=
        Finset.sum_eq_zero fun n hn => by
          have hn1 : 1 ≤ n := (Finset.mem_Icc.1 hn).1
          rw [intervalIntegral.integral_add
            ((by fun_prop : Continuous fun x => _ * cos ((n : ℝ) * x / N)).intervalIntegrable _ _)
            ((by fun_prop : Continuous fun x => _ * sin ((n : ℝ) * x / N)).intervalIntegrable _ _),
            intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
            hcos_zero n hn1, hsin_zero n]
          ring
      rw [hsz, add_zero, ← mul_assoc, inv_mul_cancel₀ h2piN_pos.ne', one_mul]
    have hmcs : ∀ n ∈ Finset.Icc 1 K,
        cylModeC N ψ n q.2 = (if h : n ∈ Finset.Icc 1 K then φc ⟨n, h⟩ q.2 else 0) ∧
        cylModeS N ψ n q.2 = (if h : n ∈ Finset.Icc 1 K then φs ⟨n, h⟩ q.2 else 0) := by
      intro n hn
      have hn1 : 1 ≤ n := (Finset.mem_Icc.1 hn).1
      constructor
      · unfold cylModeC ψ; dsimp only
        have hrew : (fun x => (φ₀ q.2 + ∑ k ∈ Finset.Icc 1 K,
            ((if h : k ∈ Finset.Icc 1 K then φc ⟨k, h⟩ q.2 else 0) * cos ((k : ℝ) * x / N) +
             (if h : k ∈ Finset.Icc 1 K then φs ⟨k, h⟩ q.2 else 0) * sin ((k : ℝ) * x / N))) *
            cos ((n : ℝ) * x / N)) = fun x =>
            φ₀ q.2 * cos ((n : ℝ) * x / N) + ∑ k ∈ Finset.Icc 1 K,
              ((if h : k ∈ Finset.Icc 1 K then φc ⟨k, h⟩ q.2 else 0) * (cos ((k : ℝ) * x / N) * cos ((n : ℝ) * x / N)) +
               (if h : k ∈ Finset.Icc 1 K then φs ⟨k, h⟩ q.2 else 0) * (sin ((k : ℝ) * x / N) * cos ((n : ℝ) * x / N))) :=
          funext fun x => by rw [add_mul, Finset.sum_mul]; refine congrArg (_ + ·) (Finset.sum_congr rfl fun k _ => by ring)
        rw [hrew, intervalIntegral.integral_add
          ((by fun_prop : Continuous fun x => φ₀ q.2 * cos ((n : ℝ) * x / N)).intervalIntegrable _ _)
          ((continuous_sum_ra (Finset.Icc 1 K) _ fun k _ => by fun_prop).intervalIntegrable _ _),
          intervalIntegral.integral_const_mul, hcos_zero n hn1, mul_zero, zero_add,
          intervalIntegral_sum_ra (Finset.Icc 1 K) _ _ _ fun k _ => (by fun_prop : Continuous fun x => _).intervalIntegrable _ _,
          Finset.sum_eq_single n]
        · rw [intervalIntegral.integral_add
            ((by fun_prop : Continuous fun x => _ * (cos ((n : ℝ) * x / N) * cos ((n : ℝ) * x / N))).intervalIntegrable _ _)
            ((by fun_prop : Continuous fun x => _ * (sin ((n : ℝ) * x / N) * cos ((n : ℝ) * x / N))).intervalIntegrable _ _),
            intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
            integral_cos_mul_cos N hN n n hn1 hn1, ite_eq_left rfl,
            show (∫ x in (0 : ℝ)..(2 * π * N), sin ((n : ℝ) * x / N) * cos ((n : ℝ) * x / N)) = 0 from by
              simpa [mul_comm] using integral_cos_mul_sin N hN n n]
          field_simp [hpiN_pos.ne']; ring
        · intro k hk hne
          have hk1 : 1 ≤ k := (Finset.mem_Icc.1 hk).1
          rw [intervalIntegral.integral_add
            ((by fun_prop : Continuous fun x => _ * (cos ((k : ℝ) * x / N) * cos ((n : ℝ) * x / N))).intervalIntegrable _ _)
            ((by fun_prop : Continuous fun x => _ * (sin ((k : ℝ) * x / N) * cos ((n : ℝ) * x / N))).intervalIntegrable _ _),
            intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
            integral_cos_mul_cos N hN k n hk1 hn1, ite_eq_right hne,
            show (∫ x in (0 : ℝ)..(2 * π * N), sin ((k : ℝ) * x / N) * cos ((n : ℝ) * x / N)) = 0 from by
              simpa [mul_comm] using integral_cos_mul_sin N hN n k]
          ring
        · intro hnot; exact absurd hn hnot
      · unfold cylModeS ψ; dsimp only
        have hrew : (fun x => (φ₀ q.2 + ∑ k ∈ Finset.Icc 1 K,
            ((if h : k ∈ Finset.Icc 1 K then φc ⟨k, h⟩ q.2 else 0) * cos ((k : ℝ) * x / N) +
             (if h : k ∈ Finset.Icc 1 K then φs ⟨k, h⟩ q.2 else 0) * sin ((k : ℝ) * x / N))) *
            sin ((n : ℝ) * x / N)) = fun x =>
            φ₀ q.2 * sin ((n : ℝ) * x / N) + ∑ k ∈ Finset.Icc 1 K,
              ((if h : k ∈ Finset.Icc 1 K then φc ⟨k, h⟩ q.2 else 0) * (cos ((k : ℝ) * x / N) * sin ((n : ℝ) * x / N)) +
               (if h : k ∈ Finset.Icc 1 K then φs ⟨k, h⟩ q.2 else 0) * (sin ((k : ℝ) * x / N) * sin ((n : ℝ) * x / N))) :=
          funext fun x => by rw [add_mul, Finset.sum_mul]; refine congrArg (_ + ·) (Finset.sum_congr rfl fun k _ => by ring)
        rw [hrew, intervalIntegral.integral_add
          ((by fun_prop : Continuous fun x => φ₀ q.2 * sin ((n : ℝ) * x / N)).intervalIntegrable _ _)
          ((continuous_sum_ra (Finset.Icc 1 K) _ fun k _ => by fun_prop).intervalIntegrable _ _),
          intervalIntegral.integral_const_mul, hsin_zero n, mul_zero, zero_add,
          intervalIntegral_sum_ra (Finset.Icc 1 K) _ _ _ fun k _ => (by fun_prop : Continuous fun x => _).intervalIntegrable _ _,
          Finset.sum_eq_single n]
        · rw [intervalIntegral.integral_add
            ((by fun_prop : Continuous fun x => _ * (cos ((n : ℝ) * x / N) * sin ((n : ℝ) * x / N))).intervalIntegrable _ _)
            ((by fun_prop : Continuous fun x => _ * (sin ((n : ℝ) * x / N) * sin ((n : ℝ) * x / N))).intervalIntegrable _ _),
            intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
            integral_cos_mul_sin N hN n n, integral_sin_mul_sin N hN n n hn1 hn1, ite_eq_left rfl]
          field_simp [hpiN_pos.ne']; ring
        · intro k hk hne
          have hk1 : 1 ≤ k := (Finset.mem_Icc.1 hk).1
          rw [intervalIntegral.integral_add
            ((by fun_prop : Continuous fun x => _ * (cos ((k : ℝ) * x / N) * sin ((n : ℝ) * x / N))).intervalIntegrable _ _)
            ((by fun_prop : Continuous fun x => _ * (sin ((k : ℝ) * x / N) * sin ((n : ℝ) * x / N))).intervalIntegrable _ _),
            intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
            integral_cos_mul_sin N hN k n, integral_sin_mul_sin N hN k n hk1 hn1, ite_eq_right hne]
          ring
        · intro hnot; exact absurd hn hnot
    rw [hm0]; dsimp only [ψ]; refine congrArg (fun z : ℝ => φ₀ q.2 + z) ?_
    refine Eq.trans ?_ (Finset.sum_congr hIcc.symm fun _ _ => rfl)
    rw [Finset.sum_image (fun _ _ _ _ h => Nat.succ.inj h)]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk_mem : k + 1 ∈ Finset.Icc 1 K := Finset.mem_Icc.2 ⟨by omega, by rw [Finset.mem_range] at hk; omega⟩
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    rw [(hmcs (k + 1) hk_mem).1, (hmcs (k + 1) hk_mem).2]
  · have hψ_lp := isCylTest_memLp hlo hψ_test
    have hprod_norm : ∀ (g : ℝ → ℝ) (h : ℝ → ℝ) (hg : MemLp g 2 (volume.restrict (symE P.lo P.hi)))
        (hh_c : Continuous h) (hh1 : ∀ x, |h x| ≤ 1) (hh_sq : ℝ)
        (hhsq : (∫ x in Ioc (0 : ℝ) (2 * π * N), h x ^ 2) = hh_sq) (hhsq_nn : 0 ≤ hh_sq),
        ‖(memLp_cyl_prod_trig (N := (N : ℝ)) (lo := P.lo) (hi := P.hi) hg hh_c hh1).toLp (fun q : ℝ × ℝ => g q.2 * h q.1)‖ =
          √hh_sq * ‖hg.toLp g‖ := fun g h hg hh_c hh1 hh_sq hhsq hhsq_nn => by
      have hsq : ‖(memLp_cyl_prod_trig (N := (N : ℝ)) (lo := P.lo) (hi := P.hi) hg hh_c hh1).toLp (fun q : ℝ × ℝ => g q.2 * h q.1)‖ ^ 2 =
          hh_sq * ‖hg.toLp g‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        have h1 : (∫ q, ⟪((memLp_cyl_prod_trig (N := (N : ℝ)) (lo := P.lo) (hi := P.hi) hg hh_c hh1).toLp (fun q : ℝ × ℝ => g q.2 * h q.1) : ℝ × ℝ → ℝ) q,
            ((memLp_cyl_prod_trig (N := (N : ℝ)) (lo := P.lo) (hi := P.hi) hg hh_c hh1).toLp (fun q : ℝ × ℝ => g q.2 * h q.1) : ℝ × ℝ → ℝ) q⟫ ∂(cylMeas (N : ℝ) P.lo P.hi)) =
            ∫ q, h q.1 ^ 2 * g q.2 ^ 2 ∂(cylMeas (N : ℝ) P.lo P.hi) := by
          refine integral_congr_ae ?_
          filter_upwards [(memLp_cyl_prod_trig (N := (N : ℝ)) (lo := P.lo) (hi := P.hi) hg hh_c hh1).coeFn_toLp] with q hq
          simp only [RCLike.inner_apply, conj_trivial]; rw [hq]; ring
        rw [h1]; unfold cylMeas
        rw [integral_prod_mul (fun x => h x ^ 2) (fun y => g y ^ 2), hhsq, L2E_norm_sq_eq_symE hlo]
        congr 1; refine integral_congr_ae ?_
        filter_upwards [hg.coeFn_toLp] with y hy; rw [hy]
      rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_mul hhsq_nn, Real.sqrt_sq (norm_nonneg _)]
    have hd0_mem : MemLp (fun y => H1D.derivRep P.lo P.hi r Ua.1 b y - φ₀ y) 2 (volume.restrict (symE P.lo P.hi)) :=
      ((Lp.memLp (H1D.derivL2CLM hlo hlt r b Ua.1)).ae_eq (H1D.derivL2CLM_coeFn hlo hlt r b hb Ua.1)).sub hφ₀_lp
    let T0 := (memLp_cyl_prod_trig (N := (N : ℝ)) (lo := P.lo) (hi := P.hi) hd0_mem (h := fun _ => (1 : ℝ))
      continuous_const (fun _ => by simp)).toLp (fun q : ℝ × ℝ => (H1D.derivRep P.lo P.hi r Ua.1 b q.2 - φ₀ q.2) * (1 : ℝ))
    have hdc_mem : ∀ n : {n : ℕ // n ∈ Finset.Icc 1 K},
        MemLp (fun y => H1D.derivRep P.lo P.hi r (Ua.2 n).1 b y - φc n y) 2 (volume.restrict (symE P.lo P.hi)) := fun n =>
      ((Lp.memLp (H1D.derivL2CLM hlo hlt r b (Ua.2 n).1)).ae_eq (H1D.derivL2CLM_coeFn hlo hlt r b hb (Ua.2 n).1)).sub (hφc_lp n)
    have hds_mem : ∀ n : {n : ℕ // n ∈ Finset.Icc 1 K},
        MemLp (fun y => H1D.derivRep P.lo P.hi r (Ua.2 n).2 b y - φs n y) 2 (volume.restrict (symE P.lo P.hi)) := fun n =>
      ((Lp.memLp (H1D.derivL2CLM hlo hlt r b (Ua.2 n).2)).ae_eq (H1D.derivL2CLM_coeFn hlo hlt r b hb (Ua.2 n).2)).sub (hφs_lp n)
    let Tc : {n : ℕ // n ∈ Finset.Icc 1 K} → Lp ℝ 2 (cylMeas (N : ℝ) P.lo P.hi) := fun n =>
      (memLp_cyl_prod_trig (N := (N : ℝ)) (lo := P.lo) (hi := P.hi) (hdc_mem n)
        (h := fun x => cos ((n.1 : ℝ) * x / (N : ℝ))) (by fun_prop) (fun x => abs_cos_le_one _)).toLp _
    let Ts : {n : ℕ // n ∈ Finset.Icc 1 K} → Lp ℝ 2 (cylMeas (N : ℝ) P.lo P.hi) := fun n =>
      (memLp_cyl_prod_trig (N := (N : ℝ)) (lo := P.lo) (hi := P.hi) (hds_mem n)
        (h := fun x => sin ((n.1 : ℝ) * x / (N : ℝ))) (by fun_prop) (fun x => abs_sin_le_one _)).toLp _
    have hdecomp : WU_lp - hψ_lp.toLp ψ = T0 + ∑ n : {n : ℕ // n ∈ Finset.Icc 1 K}, (Tc n + Ts n) := by
      apply Lp.ext
      have hsum_coe : ((∑ n : {n : ℕ // n ∈ Finset.Icc 1 K}, (Tc n + Ts n) : Lp ℝ 2 (cylMeas (N : ℝ) P.lo P.hi)) : ℝ × ℝ → ℝ) =ᵐ[cylMeas (N : ℝ) P.lo P.hi]
          fun q => ∑ n : {n : ℕ // n ∈ Finset.Icc 1 K},
            ((H1D.derivRep P.lo P.hi r (Ua.2 n).1 b q.2 - φc n q.2) * cos ((n.1 : ℝ) * q.1 / (N : ℝ)) +
             (H1D.derivRep P.lo P.hi r (Ua.2 n).2 b q.2 - φs n q.2) * sin ((n.1 : ℝ) * q.1 / (N : ℝ))) := by
        have hall : ∀ n : {n : ℕ // n ∈ Finset.Icc 1 K},
            ((Tc n + Ts n : Lp ℝ 2 (cylMeas (N : ℝ) P.lo P.hi)) : ℝ × ℝ → ℝ) =ᵐ[cylMeas (N : ℝ) P.lo P.hi]
              fun q => (H1D.derivRep P.lo P.hi r (Ua.2 n).1 b q.2 - φc n q.2) * cos ((n.1 : ℝ) * q.1 / (N : ℝ)) +
                (H1D.derivRep P.lo P.hi r (Ua.2 n).2 b q.2 - φs n q.2) * sin ((n.1 : ℝ) * q.1 / (N : ℝ)) := fun n => by
          filter_upwards [Lp.coeFn_add (Tc n) (Ts n),
            (memLp_cyl_prod_trig (N := (N : ℝ)) (lo := P.lo) (hi := P.hi) (hdc_mem n)
              (h := fun x => cos ((n.1 : ℝ) * x / (N : ℝ))) (by fun_prop) (fun x => abs_cos_le_one _)).coeFn_toLp,
            (memLp_cyl_prod_trig (N := (N : ℝ)) (lo := P.lo) (hi := P.hi) (hds_mem n)
              (h := fun x => sin ((n.1 : ℝ) * x / (N : ℝ))) (by fun_prop) (fun x => abs_sin_le_one _)).coeFn_toLp] with q hadd hc hs
          rw [hadd, Pi.add_apply, hc, hs]
        have hLp_sum : ∀ (s : Finset {n : ℕ // n ∈ Finset.Icc 1 K})
            (f : {n : ℕ // n ∈ Finset.Icc 1 K} → Lp ℝ 2 (cylMeas (N : ℝ) P.lo P.hi)),
            ((∑ n ∈ s, f n : Lp ℝ 2 (cylMeas (N : ℝ) P.lo P.hi)) : ℝ × ℝ → ℝ) =ᵐ[cylMeas (N : ℝ) P.lo P.hi]
              fun q => ∑ n ∈ s, (f n : ℝ × ℝ → ℝ) q := by
          intro s f
          classical
          induction s using Finset.induction_on with
          | empty =>
            filter_upwards [Lp.coeFn_zero ℝ 2 (cylMeas (N : ℝ) P.lo P.hi)] with q hq
            rw [Finset.sum_empty, Finset.sum_empty]; exact hq
          | @insert a s ha ih =>
            filter_upwards [Lp.coeFn_add (f a) (∑ n ∈ s, f n), ih] with q hadd hih
            rw [Finset.sum_insert ha, hadd, Pi.add_apply, hih, Finset.sum_insert ha]
        filter_upwards [hLp_sum Finset.univ (fun n => Tc n + Ts n),
          ae_all_iff.2 hall] with q hsum hterms
        rw [hsum]; exact Finset.sum_congr rfl fun n _ => hterms n
      filter_upwards [Lp.coeFn_sub WU_lp (hψ_lp.toLp ψ),
        (fullGalWFun_memLp hlo hlt N U a b hb).coeFn_toLp, hψ_lp.coeFn_toLp,
        Lp.coeFn_add T0 (∑ n : {n : ℕ // n ∈ Finset.Icc 1 K}, (Tc n + Ts n)),
        (memLp_cyl_prod_trig (N := (N : ℝ)) (lo := P.lo) (hi := P.hi) hd0_mem
          (h := fun _ => (1 : ℝ)) continuous_const (fun _ => by simp)).coeFn_toLp,
        hsum_coe] with q hsub hU hψc hadd hT0 hs
      rw [hsub, Pi.sub_apply, hU, hψc, hadd, Pi.add_apply, hT0, hs]
      unfold fullGalWFun fullGalWFun0; dsimp only [ψ, Ua]
      rw [← Finset.sum_attach (Finset.Icc 1 K) (f := fun n => _),
        ← Finset.sum_attach (Finset.Icc 1 K) (f := fun n => _)]
      have hdiff_sum : (∑ n ∈ (Finset.Icc 1 K).attach,
            (H1D.derivRep P.lo P.hi r (if h : n.1 ∈ Finset.Icc 1 K then ((fullGalDxPowCLM N K r a U).2 ⟨n.1, h⟩).1 else 0) b q.2 * cos ((n.1 : ℝ) * q.1 / (N : ℝ)) +
             H1D.derivRep P.lo P.hi r (if h : n.1 ∈ Finset.Icc 1 K then ((fullGalDxPowCLM N K r a U).2 ⟨n.1, h⟩).2 else 0) b q.2 * sin ((n.1 : ℝ) * q.1 / (N : ℝ)))) -
          (∑ n ∈ (Finset.Icc 1 K).attach,
            ((if h : n.1 ∈ Finset.Icc 1 K then φc ⟨n.1, h⟩ q.2 else 0) * cos ((n.1 : ℝ) * q.1 / (N : ℝ)) +
             (if h : n.1 ∈ Finset.Icc 1 K then φs ⟨n.1, h⟩ q.2 else 0) * sin ((n.1 : ℝ) * q.1 / (N : ℝ)))) =
          ∑ n : {n : ℕ // n ∈ Finset.Icc 1 K},
            ((H1D.derivRep P.lo P.hi r ((fullGalDxPowCLM N K r a U).2 n).1 b q.2 - φc n q.2) * cos ((n.1 : ℝ) * q.1 / (N : ℝ)) +
             (H1D.derivRep P.lo P.hi r ((fullGalDxPowCLM N K r a U).2 n).2 b q.2 - φs n q.2) * sin ((n.1 : ℝ) * q.1 / (N : ℝ))) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun n _ => ?_
        simp only [dite_eq_left n.2]; ring
      linarith
    have hT0_le : ‖T0‖ ≤ √(2 * π * (N : ℝ)) * η0 := by
      have heq := hprod_norm _ (fun _ => 1) hd0_mem continuous_const (fun _ => by simp) (2 * π * (N : ℝ))
        (by rw [← intervalIntegral.integral_of_le h2piN_pos.le]; simp) h2piN_pos.le
      have hlp_eq : hd0_mem.toLp _ = H1D.derivL2CLM hlo hlt r b Ua.1 - hφ₀_lp.toLp φ₀ := by
        apply Lp.ext
        filter_upwards [hd0_mem.coeFn_toLp, Lp.coeFn_sub (H1D.derivL2CLM hlo hlt r b Ua.1) (hφ₀_lp.toLp φ₀),
          H1D.derivL2CLM_coeFn hlo hlt r b hb Ua.1, hφ₀_lp.coeFn_toLp] with y h1 h2 h3 h4
        rw [h1, h2, Pi.sub_apply, h3, h4]
      rw [heq, hlp_eq]; exact mul_le_mul_of_nonneg_left hφ₀_ap.le (Real.sqrt_nonneg _)
    have hTc_le : ∀ n : {n : ℕ // n ∈ Finset.Icc 1 K}, ‖Tc n‖ ≤ √(π * (N : ℝ)) * η1 := fun n => by
      have hn1 : 1 ≤ n.1 := (Finset.mem_Icc.1 n.2).1
      have heq := hprod_norm _ (fun x => cos ((n.1 : ℝ) * x / (N : ℝ))) (hdc_mem n) (by fun_prop)
        (fun x => abs_cos_le_one _) (π * (N : ℝ))
        (by rw [← intervalIntegral.integral_of_le h2piN_pos.le]; simp_rw [sq]; rw [integral_cos_mul_cos N hN n.1 n.1 hn1 hn1, ite_eq_left rfl])
        hpiN_pos.le
      have hlp_eq : (hdc_mem n).toLp _ = H1D.derivL2CLM hlo hlt r b (Ua.2 n).1 - (hφc_lp n).toLp (φc n) := by
        apply Lp.ext
        filter_upwards [(hdc_mem n).coeFn_toLp, Lp.coeFn_sub (H1D.derivL2CLM hlo hlt r b (Ua.2 n).1) ((hφc_lp n).toLp (φc n)),
          H1D.derivL2CLM_coeFn hlo hlt r b hb (Ua.2 n).1, (hφc_lp n).coeFn_toLp] with y h1 h2 h3 h4
        rw [h1, h2, Pi.sub_apply, h3, h4]
      rw [heq, hlp_eq]; exact mul_le_mul_of_nonneg_left (hφc_ap n).le (Real.sqrt_nonneg _)
    have hTs_le : ∀ n : {n : ℕ // n ∈ Finset.Icc 1 K}, ‖Ts n‖ ≤ √(π * (N : ℝ)) * η1 := fun n => by
      have hn1 : 1 ≤ n.1 := (Finset.mem_Icc.1 n.2).1
      have heq := hprod_norm _ (fun x => sin ((n.1 : ℝ) * x / (N : ℝ))) (hds_mem n) (by fun_prop)
        (fun x => abs_sin_le_one _) (π * (N : ℝ))
        (by rw [← intervalIntegral.integral_of_le h2piN_pos.le]; simp_rw [sq]; rw [integral_sin_mul_sin N hN n.1 n.1 hn1 hn1, ite_eq_left rfl])
        hpiN_pos.le
      have hlp_eq : (hds_mem n).toLp _ = H1D.derivL2CLM hlo hlt r b (Ua.2 n).2 - (hφs_lp n).toLp (φs n) := by
        apply Lp.ext
        filter_upwards [(hds_mem n).coeFn_toLp, Lp.coeFn_sub (H1D.derivL2CLM hlo hlt r b (Ua.2 n).2) ((hφs_lp n).toLp (φs n)),
          H1D.derivL2CLM_coeFn hlo hlt r b hb (Ua.2 n).2, (hφs_lp n).coeFn_toLp] with y h1 h2 h3 h4
        rw [h1, h2, Pi.sub_apply, h3, h4]
      rw [heq, hlp_eq]; exact mul_le_mul_of_nonneg_left (hφs_ap n).le (Real.sqrt_nonneg _)
    rw [hdecomp]
    calc ‖T0 + ∑ n : {n : ℕ // n ∈ Finset.Icc 1 K}, (Tc n + Ts n)‖
        ≤ ‖T0‖ + ∑ n : {n : ℕ // n ∈ Finset.Icc 1 K}, (‖Tc n‖ + ‖Ts n‖) :=
          (norm_add_le _ _).trans (add_le_add le_rfl ((norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => norm_add_le _ _)))
      _ ≤ √(2 * π * (N : ℝ)) * η0 + ∑ _n : {n : ℕ // n ∈ Finset.Icc 1 K}, (√(π * (N : ℝ)) * η1 + √(π * (N : ℝ)) * η1) :=
          add_le_add hT0_le (Finset.sum_le_sum fun n _ => add_le_add (hTc_le n) (hTs_le n))
      _ = δ₀ / (2 * (K : ℝ) + 2) + ((K : ℝ) * (2 * (δ₀ / (2 * (K : ℝ) + 2)))) := by
          have hcard : (Finset.univ : Finset {n : ℕ // n ∈ Finset.Icc 1 K}).card = K := by
            rw [Finset.card_univ, Fintype.card_coe, Nat.card_Icc]; omega
          rw [Finset.sum_const, nsmul_eq_mul, hcard]
          dsimp only [η0, η1]
          have h1 : √(2 * π * (N : ℝ)) * (δ₀ / (√(2 * π * (N : ℝ)) * (2 * (K : ℝ) + 2))) = δ₀ / (2 * (K : ℝ) + 2) := by
            have hne : √(2 * π * (N : ℝ)) ≠ 0 := (Real.sqrt_pos.2 h2piN_pos).ne'
            field_simp [hne]
          have h2 : √(π * (N : ℝ)) * (δ₀ / (√(π * (N : ℝ)) * (2 * (K : ℝ) + 2))) = δ₀ / (2 * (K : ℝ) + 2) := by
            have hne : √(π * (N : ℝ)) ≠ 0 := (Real.sqrt_pos.2 hpiN_pos).ne'
            field_simp [hne]
          rw [h1, h2]; ring
      _ ≤ δ₀ := by
          have hpos_d : (0 : ℝ) < 2 * (K : ℝ) + 2 := by positivity
          rw [show δ₀ / (2 * (K : ℝ) + 2) + (K : ℝ) * (2 * (δ₀ / (2 * (K : ℝ) + 2))) =
            ((2 * (K : ℝ) + 1) / (2 * (K : ℝ) + 2)) * δ₀ by ring]
          have hle1 : (2 * (K : ℝ) + 1) / (2 * (K : ℝ) + 2) ≤ 1 := (div_le_one hpos_d).2 (by linarith)
          nlinarith [hδ₀]

/-- Exact inner-product self-adjointness of `fullGalProj` against `fullGalSynth U` at derivative `(a, b)`:
`⟪fullGalDerivToL2CLM a b (fullGalProj g), fullL2ParsevalM (fullGalDerivToL2CLM a b U)⟫ = ∫ W_g * W_U ∂cylMeas`. -/
theorem fullGalDerivToL2CLM_inner_proj_eq {P : Profile} (hP : P.IsStrip) {N K r : ℕ}
    (hN : 1 ≤ N) (hr : 1 ≤ r) {g : ℝ × ℝ → ℝ} {A_r : ℝ} (hAr : 0 ≤ A_r)
    (hg_c : ContinuousOn g (univ ×ˢ P.E)) (hg_hmr : HmLe (N : ℝ) P r g A_r)
    (U : FullGalH P.lo P.hi K r) (a b : ℕ) (hb : b ≤ r)
    {W_g : Lp ℝ 2 (cylMeas (N : ℝ) P.lo P.hi)}
    (hWg : HasWeakDxy (N : ℝ) P.lo P.hi a b g W_g) :
    ⟪fullGalDerivToL2CLM hP N K r a b (fullGalProj P.lo P.hi N K r g),
        fullL2ParsevalM P N K (fullGalDerivToL2CLM hP N K r a b U)⟫ =
      ∫ q, (W_g : ℝ × ℝ → ℝ) q * fullGalWFun N K r U a b q ∂(cylMeas (N : ℝ) P.lo P.hi) := by
  have hlo := hP.lo_pos
  have hlt := hP.lo_lt_hi
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  have hmeas_eq : cylMeas (N : ℝ) P.lo P.hi = volume.restrict (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE P.lo P.hi) := by
    rw [cylMeas, Measure.prod_restrict, Measure.volume_eq_prod]
  have hS_bd : ∀ n ∈ (Finset.range (K + 1) : Set ℕ), (n : ℝ) / N ≤ (K : ℝ) / N := fun n hn =>
    div_le_div_of_nonneg_right (Nat.cast_le.2 (Nat.lt_succ_iff.1 (Finset.mem_range.1 hn))) hNpos.le
  have hg_int : IntegrableOn g (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE P.lo P.hi) volume :=
    ((hg_c.mono (prod_mono (subset_univ _) subset_rfl)).integrableOn_compact
      (isCompact_Icc.prod (isCompact_symE (hi := P.hi) hlo))).mono_set (prod_mono Ioc_subset_Icc_self subset_rfl)
  set V := fullGalProj P.lo P.hi N K r g
  rw [← fullGalWFun_inner_eq hP hN V U a b hb]
  set WV_lp := (fullGalWFun_memLp hlo hlt N V a b hb).toLp (fullGalWFun N K r V a b)
  set WU_lp := (fullGalWFun_memLp hlo hlt N U a b hb).toLp (fullGalWFun N K r U a b)
  have hWV_weak : HasWeakDxy (N : ℝ) P.lo P.hi a b (fullGalSynth N K r V) WV_lp :=
    (fullGalSynth_hasWeakDxy_parseval hP hN hr V a b hb).1
  have htest_eq : ∀ ψ : ℝ × ℝ → ℝ, IsCylTest (N : ℝ) P.lo P.hi ψ →
      (∀ q : ℝ × ℝ, q.2 ∈ P.E → cylProj N (Finset.range (K + 1) : Set ℕ) ψ q = ψ q) →
      (∫ q, (WV_lp : ℝ × ℝ → ℝ) q * ψ q ∂(cylMeas (N : ℝ) P.lo P.hi)) =
        ∫ q, (W_g : ℝ × ℝ → ℝ) q * ψ q ∂(cylMeas (N : ℝ) P.lo P.hi) := by
    intro ψ hψ hψ_fix
    have hsq1 : (-1 : ℝ) ^ (a + b) * (-1 : ℝ) ^ (a + b) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    have hL_eq : (∫ q, (WV_lp : ℝ × ℝ → ℝ) q * ψ q ∂(cylMeas (N : ℝ) P.lo P.hi)) =
        (-1 : ℝ) ^ (a + b) * ∫ q, fullGalSynth N K r V q * dxyRaw a b ψ q ∂(cylMeas (N : ℝ) P.lo P.hi) := by
      have h := hWV_weak ψ hψ; rw [h, ← mul_assoc, hsq1, one_mul]
    have hR_eq : (∫ q, (W_g : ℝ × ℝ → ℝ) q * ψ q ∂(cylMeas (N : ℝ) P.lo P.hi)) =
        (-1 : ℝ) ^ (a + b) * ∫ q, g q * dxyRaw a b ψ q ∂(cylMeas (N : ℝ) P.lo P.hi) := by
      have h := hWg ψ hψ; rw [h, ← mul_assoc, hsq1, one_mul]
    rw [hL_eq, hR_eq]
    congr 1
    have h1 : (∫ q, fullGalSynth N K r V q * dxyRaw a b ψ q ∂(cylMeas (N : ℝ) P.lo P.hi)) =
        ∫ q, cylProj N (Finset.range (K + 1) : Set ℕ) g q * dxyRaw a b ψ q ∂(cylMeas (N : ℝ) P.lo P.hi) := by
      refine integral_congr_ae ?_; rw [hmeas_eq]
      filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (measurableSet_symE hlo))] with q hq
      rw [fullGalSynth_fullGalProj_eq_cylProj hP hN hr hAr hg_c hg_hmr q hq.2]
    rw [h1, cylProj_finite_selfAdj hN hlo (R := (K : ℝ) / N) (by positivity) hS_bd hg_int (isCylTest_dxyRaw a b hψ)]
    refine integral_congr_ae ?_; rw [hmeas_eq]
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (measurableSet_symE hlo))] with q hq
    rw [← dxyRaw_cylProj_finite hN (R := (K : ℝ) / N) (by positivity) hS_bd a b hψ q]
    have hψ_all : cylProj N (Finset.range (K + 1) : Set ℕ) ψ = ψ := by
      funext r
      by_cases hrE : r.2 ∈ P.E
      · exact hψ_fix r hrE
      · obtain ⟨δ, hδ, hsupp⟩ := hψ.2.2
        have h0 : ∀ x, ψ (x, r.2) = 0 := fun x => hsupp (x, r.2) (by
          by_contra hnot; push Not at hnot
          exact hrE ⟨by linarith [hnot.1], by linarith [hnot.2]⟩)
        rw [h0 r.1, cylProj_eq_finset_sum hN (R := (K : ℝ) / N) (by positivity) hS_bd ψ r]
        refine Finset.sum_eq_zero fun n _ => ?_
        split_ifs
        · unfold cylMode0; simp [h0]
        · unfold cylModeC cylModeS; simp [h0]
    rw [hψ_all]
  have hdiff_zero : ⟪WV_lp - W_g, WU_lp⟫ = 0 := by
    by_contra hne
    have hpos : 0 < |⟪WV_lp - W_g, WU_lp⟫| := abs_pos.2 hne
    set δ₀ : ℝ := |⟪WV_lp - W_g, WU_lp⟫| / (2 * (‖WV_lp - W_g‖ + 1))
    have hδ₀ : 0 < δ₀ := by positivity
    obtain ⟨ψ, hψ_test, hψ_fix, hdiff_norm⟩ := exists_modeK_cylTest_L2_approx hP hN U a b hb hδ₀
    have hψ_lp := isCylTest_memLp hlo hψ_test
    have hψ_zero : ⟪WV_lp - W_g, hψ_lp.toLp ψ⟫ = 0 := by
      rw [inner_sub_left]
      have h1 : ⟪WV_lp, hψ_lp.toLp ψ⟫ = ∫ q, (WV_lp : ℝ × ℝ → ℝ) q * ψ q ∂(cylMeas (N : ℝ) P.lo P.hi) := by
        rw [L2.inner_def]; refine integral_congr_ae ?_
        filter_upwards [hψ_lp.coeFn_toLp] with q hq; simp only [RCLike.inner_apply, conj_trivial]; rw [hq, mul_comm]
      have h2 : ⟪W_g, hψ_lp.toLp ψ⟫ = ∫ q, (W_g : ℝ × ℝ → ℝ) q * ψ q ∂(cylMeas (N : ℝ) P.lo P.hi) := by
        rw [L2.inner_def]; refine integral_congr_ae ?_
        filter_upwards [hψ_lp.coeFn_toLp] with q hq; simp only [RCLike.inner_apply, conj_trivial]; rw [hq, mul_comm]
      rw [h1, h2, htest_eq ψ hψ_test hψ_fix, sub_self]
    have hcontra : |⟪WV_lp - W_g, WU_lp⟫| ≤ |⟪WV_lp - W_g, WU_lp⟫| / 2 := by
      have heq : ⟪WV_lp - W_g, WU_lp⟫ = ⟪WV_lp - W_g, WU_lp - hψ_lp.toLp ψ⟫ := by
        rw [inner_sub_right, hψ_zero, sub_zero]
      calc |⟪WV_lp - W_g, WU_lp⟫|
          = |⟪WV_lp - W_g, WU_lp - hψ_lp.toLp ψ⟫| := by rw [heq]
        _ ≤ ‖WV_lp - W_g‖ * ‖WU_lp - hψ_lp.toLp ψ‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖WV_lp - W_g‖ * δ₀ := mul_le_mul_of_nonneg_left hdiff_norm (norm_nonneg _)
        _ ≤ (‖WV_lp - W_g‖ + 1) * δ₀ := by nlinarith [hδ₀]
        _ = |⟪WV_lp - W_g, WU_lp⟫| / 2 := by
            dsimp only [δ₀]; field_simp [(show 0 < ‖WV_lp - W_g‖ + 1 by positivity).ne']
    linarith
  have h1 : (∫ q, fullGalWFun N K r V a b q * fullGalWFun N K r U a b q ∂(cylMeas (N : ℝ) P.lo P.hi)) =
      ⟪WV_lp, WU_lp⟫ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(fullGalWFun_memLp hlo hlt N V a b hb).coeFn_toLp,
      (fullGalWFun_memLp hlo hlt N U a b hb).coeFn_toLp] with q h1 h2
    simp only [RCLike.inner_apply, conj_trivial]; rw [h1, h2, mul_comm]
  have h2 : (∫ q, (W_g : ℝ × ℝ → ℝ) q * fullGalWFun N K r U a b q ∂(cylMeas (N : ℝ) P.lo P.hi)) =
      ⟪W_g, WU_lp⟫ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(fullGalWFun_memLp hlo hlt N U a b hb).coeFn_toLp] with q h2
    simp only [RCLike.inner_apply, conj_trivial]; rw [h2, mul_comm]
  rw [h1, h2]; rw [inner_sub_left] at hdiff_zero; linarith

/-! ### Part 2: Weighted horizontal weak derivatives, Leibniz commutator, periodic IBP, flat-operator triangular estimates, and `liftZGal` `H^r` bound -/

private lemma measurable_real_sign_ra : Measurable (fun y : ℝ => Real.sign y) := by
  have heq : (fun y : ℝ => Real.sign y) =
      fun y => if y < 0 then (-1 : ℝ) else if 0 < y then (1 : ℝ) else 0 := by
    funext y
    rcases lt_trichotomy y 0 with h | rfl | h
    · simp [Real.sign_of_neg h, h]
    · simp [Real.sign_zero]
    · simp [Real.sign_of_pos h, h, not_lt.2 h.le]
  rw [heq]
  exact Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
    (Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const measurable_const)

private lemma fullGalDxPowCLM_succ_right {lo hi : ℝ} (N K r : ℕ) (a : ℕ) (U : FullGalH lo hi K r) :
    fullGalDxPowCLM N K r (a + 1) U = fullGalDxPowCLM N K r a (fullGalDxCLM N K r U) := by
  induction a generalizing U with
  | zero => rfl
  | succ a ih =>
    rw [fullGalDxPowCLM_succ, ih, ← fullGalDxPowCLM_succ]

/-- `wtdFn P (fullGalWFun N K r U a 0)` belongs to `L²(cylMeas)` with norm squared `fullGalWtdDxSq`. -/
lemma wtdFn_fullGalWFun_memLp_and_norm_sq {P : Profile} (hP : P.IsStrip) {N K r : ℕ}
    (hN : 1 ≤ N) (hr : 1 ≤ r) (U : FullGalH P.lo P.hi K r) (a : ℕ) :
    ∃ hlp : MemLp (wtdFn P (fullGalWFun N K r U a 0)) 2 (cylMeas (N : ℝ) P.lo P.hi),
      ‖hlp.toLp (wtdFn P (fullGalWFun N K r U a 0))‖ ^ 2 = fullGalWtdDxSq hP N K r a U := by
  have hlo := hP.lo_pos
  have hlt := hP.lo_lt_hi
  have hφ_c : Continuous P.φ := hP.φ_smooth.continuous
  obtain ⟨Mφ, hMφ⟩ := (isCompact_symE hlo (hi := P.hi)).exists_bound_of_continuousOn hφ_c.continuousOn
  set M0 : ℝ := max Mφ 1
  have hM0_nn : 0 ≤ M0 := le_trans zero_le_one (le_max_right _ _)
  have hmeas_eq : cylMeas (N : ℝ) P.lo P.hi = volume.restrict (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE P.lo P.hi) := by
    rw [cylMeas, Measure.prod_restrict, Measure.volume_eq_prod]
  have hU_lp := fullGalWFun_memLp hlo hlt N U a 0 (Nat.zero_le r)
  have hwt_m : AEStronglyMeasurable (fun q : ℝ × ℝ => Real.sign q.2 * P.φ q.2) (cylMeas (N : ℝ) P.lo P.hi) :=
    ((measurable_real_sign_ra.comp measurable_snd).mul (hφ_c.measurable.comp measurable_snd)).aestronglyMeasurable
  have hlp : MemLp (wtdFn P (fullGalWFun N K r U a 0)) 2 (cylMeas (N : ℝ) P.lo P.hi) := by
    refine MemLp.mono' (hU_lp.norm.const_mul M0) (hwt_m.mul hU_lp.aestronglyMeasurable) ?_
    have hae : ∀ᵐ q ∂(cylMeas (N : ℝ) P.lo P.hi), q.2 ∈ P.E := by
      rw [hmeas_eq]
      filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (measurableSet_symE hlo))] with q hq; exact hq.2
    filter_upwards [hae] with q hq
    dsimp only [wtdFn]
    simp only [Real.norm_eq_abs, abs_mul]
    have hs1 : |Real.sign q.2| ≤ 1 := by
      rcases lt_trichotomy q.2 0 with h | h | h
      · simp [Real.sign_of_neg h]
      · simp [h, Real.sign_zero]
      · simp [Real.sign_of_pos h]
    have hφ1 : |P.φ q.2| ≤ M0 := by
      have := hMφ q.2 hq; rw [Real.norm_eq_abs] at this; exact this.trans (le_max_left _ _)
    have hprod : |Real.sign q.2| * |P.φ q.2| ≤ M0 := by nlinarith [abs_nonneg (P.φ q.2)]
    exact mul_le_mul_of_nonneg_right hprod (abs_nonneg _)
  refine ⟨hlp, ?_⟩
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  have h1 : (∫ q, ⟪(hlp.toLp _ : ℝ × ℝ → ℝ) q, (hlp.toLp _ : ℝ × ℝ → ℝ) q⟫ ∂(cylMeas (N : ℝ) P.lo P.hi)) =
      ∫ q, wtdFn P (fullGalWFun N K r U a 0) q ^ 2 ∂(cylMeas (N : ℝ) P.lo P.hi) := by
    refine integral_congr_ae ?_
    filter_upwards [hlp.coeFn_toLp] with q hq
    simp only [RCLike.inner_apply, conj_trivial]; rw [hq, sq]
  rw [h1]
  have hcyl_eq : cylMeas (N : ℝ) P.lo P.hi = cylMeasure (N : ℝ) P := rfl
  rw [hcyl_eq]
  have heq_f : wtdFn P (fullGalWFun N K r U a 0) = wtdFn P (fullGalSynth N K r (fullGalDxPowCLM N K r a U)) := by
    funext q; rfl
  rw [heq_f, ← fullGalWtdDxSq_eq_L2_sq hP hN hr a U]

/-- Exact horizontal weak derivative of `wtdFn P (fullGalSynth N K r U)`:
`HasWeakDxy N P.lo P.hi a 0 (wtdFn P (fullGalSynth N K r U)) (toLp (wtdFn P (fullGalWFun U a 0)))`. -/
lemma wtdFn_fullGalSynth_hasWeakDx {P : Profile} (hP : P.IsStrip) {N K r : ℕ}
    (hN : 1 ≤ N) (hr : 1 ≤ r) (U : FullGalH P.lo P.hi K r) (a : ℕ) :
    HasWeakDxy (N : ℝ) P.lo P.hi a 0 (wtdFn P (fullGalSynth N K r U))
      ((wtdFn_fullGalWFun_memLp_and_norm_sq hP hN hr U a).choose.toLp
        (wtdFn P (fullGalWFun N K r U a 0))) := by
  have hlo := hP.lo_pos
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  have h2piN : (0 : ℝ) < 2 * π * N := by positivity
  induction a generalizing U with
  | zero =>
    intro ψ hψ
    have hlp := (wtdFn_fullGalWFun_memLp_and_norm_sq hP hN hr U 0).choose
    simp only [add_zero, pow_zero, one_mul]
    refine integral_congr_ae ?_
    filter_upwards [hlp.coeFn_toLp] with q hq
    rw [hq, dxyRaw_zero_zero]; rfl
  | succ a ih =>
    intro ψ hψ
    have hψ1_lp := isCylTest_memLp hlo (isCylTest_dxyRaw (a + 1) 0 hψ)
    have hψa_lp := isCylTest_memLp hlo (isCylTest_dxyRaw a 0 hψ)
    have hU0_lp := (wtdFn_fullGalWFun_memLp_and_norm_sq hP hN hr U 0).choose
    have hU1_lp := (wtdFn_fullGalWFun_memLp_and_norm_sq hP hN hr (fullGalDxCLM N K r U) 0).choose
    have hstep := ih (fullGalDxCLM N K r U) ψ hψ
    have hW_eq : (wtdFn_fullGalWFun_memLp_and_norm_sq hP hN hr U (a + 1)).choose.toLp
          (wtdFn P (fullGalWFun N K r U (a + 1) 0)) =
        (wtdFn_fullGalWFun_memLp_and_norm_sq hP hN hr (fullGalDxCLM N K r U) a).choose.toLp
          (wtdFn P (fullGalWFun N K r (fullGalDxCLM N K r U) a 0)) := by
      apply Lp.ext
      filter_upwards [(wtdFn_fullGalWFun_memLp_and_norm_sq hP hN hr U (a + 1)).choose.coeFn_toLp,
        (wtdFn_fullGalWFun_memLp_and_norm_sq hP hN hr (fullGalDxCLM N K r U) a).choose.coeFn_toLp] with q h1 h2
      rw [h1, h2]; unfold wtdFn fullGalWFun
      rw [fullGalDxPowCLM_succ_right]
    rw [hW_eq]
    have hrew1 : wtdFn P (fullGalSynth N K r U) = wtdFn P (fullGalWFun N K r U 0 0) := by
      funext q; rfl
    have hrew2 : wtdFn P (fullGalSynth N K r (fullGalDxCLM N K r U)) =
        wtdFn P (fullGalWFun N K r (fullGalDxCLM N K r U) 0 0) := by
      funext q; rfl
    have hint1 : Integrable (fun q => wtdFn P (fullGalSynth N K r U) q * dxyRaw (a + 1) 0 ψ q)
        (cylMeas (N : ℝ) P.lo P.hi) := by
      rw [hrew1]; exact hU0_lp.integrable_mul hψ1_lp
    have hint2 : Integrable (fun q => wtdFn P (fullGalSynth N K r (fullGalDxCLM N K r U)) q * dxyRaw a 0 ψ q)
        (cylMeas (N : ℝ) P.lo P.hi) := by
      rw [hrew2]; exact hU1_lp.integrable_mul hψa_lp
    have hibp : (∫ q, wtdFn P (fullGalSynth N K r U) q * dxyRaw (a + 1) 0 ψ q ∂(cylMeas (N : ℝ) P.lo P.hi)) =
        -(∫ q, wtdFn P (fullGalSynth N K r (fullGalDxCLM N K r U)) q * dxyRaw a 0 ψ q ∂(cylMeas (N : ℝ) P.lo P.hi)) := by
      unfold cylMeas at hint1 hint2 ⊢
      rw [integral_prod_symm _ hint1, integral_prod_symm _ hint2, ← integral_neg]
      refine setIntegral_congr_fun (measurableSet_symE hlo) fun y hy => ?_
      rw [← intervalIntegral.integral_of_le h2piN.le, ← intervalIntegral.integral_of_le h2piN.le]
      let c_y : ℝ := Real.sign y * P.φ y
      let u_x : ℝ → ℝ := fun x => fullGalSynth N K r U (x, y)
      let v_x : ℝ → ℝ := fun x => dxyRaw a 0 ψ (x, y)
      have hu_d : ∀ x ∈ uIcc (0 : ℝ) (2 * π * N),
          HasDerivAt (fun t => c_y * u_x t) (c_y * fullGalSynth N K r (fullGalDxCLM N K r U) (x, y)) x := by
        intro x _
        have h1 := dxFn_fullGalSynth (N := N) hlo hr U (q := (x, y)) hy
        have hcd : ContDiff ℝ ∞ u_x := by
          unfold u_x fullGalSynth trigSumH1D; dsimp only
          refine contDiff_const.add (ContDiff.sum (f := fun n (x : ℝ) =>
            H1D.derivRep P.lo P.hi r ((fun n => if h : n ∈ Finset.Icc 1 K then (U.2 ⟨n, h⟩).1 else 0) n) 0 y *
              cos ((n : ℝ) * x / (N : ℝ)) +
            H1D.derivRep P.lo P.hi r ((fun n => if h : n ∈ Finset.Icc 1 K then (U.2 ⟨n, h⟩).2 else 0) n) 0 y *
              sin ((n : ℝ) * x / (N : ℝ))) fun n _ => ?_)
          exact (contDiff_const.mul (Real.contDiff_cos.comp ((contDiff_const.mul contDiff_id).div_const _))).add
            (contDiff_const.mul (Real.contDiff_sin.comp ((contDiff_const.mul contDiff_id).div_const _)))
        have hd := (hcd.differentiable (by simp)).differentiableAt (x := x) |>.hasDerivAt
        rw [show deriv u_x x = fullGalSynth N K r (fullGalDxCLM N K r U) (x, y) from h1] at hd
        exact hd.const_mul c_y
      have hv_d : ∀ x ∈ uIcc (0 : ℝ) (2 * π * N), HasDerivAt v_x (dxyRaw (a + 1) 0 ψ (x, y)) x := by
        intro x _
        have hcd : ContDiff ℝ ∞ v_x :=
          (isCylTest_dxyRaw a 0 hψ).1.comp (contDiff_id.prodMk contDiff_const)
        have hd := (hcd.differentiable (by simp)).differentiableAt (x := x) |>.hasDerivAt
        rw [show deriv v_x x = dxyRaw (a + 1) 0 ψ (x, y) from (dxyRaw_eq_deriv_x a 0 hψ.1 (x, y)).symm] at hd
        exact hd
      have hu'_c : Continuous (fun x => c_y * fullGalSynth N K r (fullGalDxCLM N K r U) (x, y)) :=
        continuous_const.mul ((fullGalSynth_continuousOn hP hr (fullGalDxCLM N K r U)).comp_continuous
          (continuous_id.prodMk continuous_const) fun _ => ⟨trivial, hy⟩)
      have hv'_c : Continuous (fun x => dxyRaw (a + 1) 0 ψ (x, y)) :=
        (isCylTest_dxyRaw (a + 1) 0 hψ).1.continuous.comp (continuous_id.prodMk continuous_const)
      have hprod := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu_d hv_d
        (hu'_c.intervalIntegrable _ _) (hv'_c.intervalIntegrable _ _)
      have hper_u : u_x (2 * π * N) = u_x 0 := by
        have h := fullGalSynth_perX hN U (0, y); simpa [u_x] using h
      have hper_v : v_x (2 * π * N) = v_x 0 := by
        have h := (isCylTest_dxyRaw a 0 hψ).2.1 (0, y); simpa [v_x] using h
      rw [hper_u, hper_v, sub_self] at hprod
      dsimp only [wtdFn]
      linarith
    rw [hibp, hstep, add_zero, add_zero, pow_succ]; ring

/-! ### Master Leibniz commutator theorem (`exists_hasWeakDxy_mul_leibniz_comm`) -/

/-- Helper: for any test function `ψ` with `‖ψ‖_{L²} ≤ 1`, bounds the commutator pairing
`|(-1)^(i+j) ∫ (g * f) * dxyRaw i j ψ - ∫ (G0 * wf i j) * ψ|` by the sum of `B_ab` over
`(a, b) ≠ (0, 0)`. -/
private lemma leibniz_comm_test_bound {N lo hi : ℝ} (hN : 1 ≤ N) (hlo : 0 < lo)
    {i j : ℕ} {f g : ℝ × ℝ → ℝ}
    {wf wg : ℕ → ℕ → Lp ℝ 2 (cylMeas N lo hi)}
    (hf_int : IntegrableOn f (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi) volume)
    (hg_per : PerXRaw N g)
    (hg_cont : ContinuousOn g (univ ×ˢ symE lo hi))
    (hg_ae_w : ∀ᵐ q ∂(cylMeas N lo hi), (wg 0 0 : ℝ × ℝ → ℝ) q = g q)
    {Mg0 : ℝ} (_hMg0_nn : 0 ≤ Mg0) (hMg0_bd : ∀ q ∈ (univ : Set ℝ) ×ˢ symE lo hi, |g q| ≤ Mg0)
    (hwf : ∀ a ≤ i, ∀ b ≤ j, HasWeakDxy N lo hi a b f (wf a b))
    (hwg : ∀ a ≤ i, ∀ b ≤ j, HasWeakDxy N lo hi a b g (wg a b))
    (B_ab : ℕ → ℕ → ℝ) (_hB_nn : ∀ a b, 0 ≤ B_ab a b)
    (hcases : ∀ a ≤ i, ∀ b ≤ j, ¬ (a = 0 ∧ b = 0) →
      (∃ G_ab : ℝ × ℝ → ℝ, PerXRaw N G_ab ∧ ContinuousOn G_ab (univ ×ˢ symE lo hi) ∧
        (∀ᵐ q ∂(cylMeas N lo hi), (wg a b : ℝ × ℝ → ℝ) q = G_ab q) ∧
        ∃ M : ℝ, 0 ≤ M ∧ (∀ q ∈ (univ : Set ℝ) ×ˢ symE lo hi, |G_ab q| ≤ M) ∧
          M * ‖wf (i - a) (j - b)‖ ≤ B_ab a b) ∨
      (∃ F_ab : ℝ × ℝ → ℝ, PerXRaw N F_ab ∧ ContinuousOn F_ab (univ ×ˢ symE lo hi) ∧
        (∀ᵐ q ∂(cylMeas N lo hi), (wf (i - a) (j - b) : ℝ × ℝ → ℝ) q = F_ab q) ∧
        ∃ M : ℝ, 0 ≤ M ∧ (∀ q ∈ (univ : Set ℝ) ×ˢ symE lo hi, |F_ab q| ≤ M) ∧
          ‖wg a b‖ * M ≤ B_ab a b))
    {ψ : ℝ × ℝ → ℝ} (hψ : IsCylTest N lo hi ψ)
    (hψ_norm : ‖(isCylTest_memLp hlo hψ).toLp ψ‖ ≤ 1) :
    |(-1 : ℝ) ^ (i + j) * (∫ q, (g q * f q) * dxyRaw i j ψ q ∂(cylMeas N lo hi)) -
        (∫ q, (g q * (wf i j : ℝ × ℝ → ℝ) q) * ψ q ∂(cylMeas N lo hi))| ≤
      ∑ a ∈ Finset.range (i + 1), ∑ b ∈ Finset.range (j + 1),
        if a = 0 ∧ b = 0 then 0 else (i.choose a * j.choose b : ℝ) * B_ab a b := by
  have hNpos : 0 < N := by linarith
  have hmeas_eq : cylMeas N lo hi = volume.restrict (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi) := by
    rw [cylMeas, Measure.prod_restrict, Measure.volume_eq_prod]
  have hae_cyl : ∀ᵐ q ∂(cylMeas N lo hi), q ∈ Ioc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi := by
    rw [hmeas_eq]; exact ae_restrict_mem (measurableSet_Ioc.prod (measurableSet_symE hlo))
  have hg_int : IntegrableOn g (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi) volume :=
    ((hg_cont.mono (prod_mono (subset_univ _) subset_rfl)).integrableOn_compact
      (isCompact_Icc.prod (isCompact_symE hlo))).mono_set (prod_mono Ioc_subset_Icc_self subset_rfl)
  obtain ⟨δ₁, hδ₁, hψ_supp₁⟩ := hψ.2.2
  obtain ⟨δ₂, hδ₂, hdψ_supp₂⟩ := (isCylTest_dxyRaw i j hψ).2.2
  set δ : ℝ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  have hψ_supp : ∀ q : ℝ × ℝ, |q.2| ≤ lo + δ ∨ hi - δ ≤ |q.2| → ψ q = 0 := fun q hq =>
    hψ_supp₁ q (hq.imp (fun h => by linarith [min_le_left δ₁ δ₂]) (fun h => by linarith [min_le_left δ₁ δ₂]))
  have hdψ_supp : ∀ q : ℝ × ℝ, |q.2| ≤ lo + δ ∨ hi - δ ≤ |q.2| → dxyRaw i j ψ q = 0 := fun q hq =>
    hdψ_supp₂ q (hq.imp (fun h => by linarith [min_le_right δ₁ δ₂]) (fun h => by linarith [min_le_right δ₁ δ₂]))
  suffices hη : ∀ η > 0,
      |(-1 : ℝ) ^ (i + j) * (∫ q, (g q * f q) * dxyRaw i j ψ q ∂(cylMeas N lo hi)) -
          (∫ q, (g q * (wf i j : ℝ × ℝ → ℝ) q) * ψ q ∂(cylMeas N lo hi))| ≤
        (∑ a ∈ Finset.range (i + 1), ∑ b ∈ Finset.range (j + 1),
          if a = 0 ∧ b = 0 then 0 else (i.choose a * j.choose b : ℝ) * B_ab a b) + η by
    by_contra hlt; push Not at hlt
    set gap := |(-1 : ℝ) ^ (i + j) * (∫ q, (g q * f q) * dxyRaw i j ψ q ∂(cylMeas N lo hi)) -
        (∫ q, (g q * (wf i j : ℝ × ℝ → ℝ) q) * ψ q ∂(cylMeas N lo hi))| -
        ∑ a ∈ Finset.range (i + 1), ∑ b ∈ Finset.range (j + 1),
          if a = 0 ∧ b = 0 then 0 else (i.choose a * j.choose b : ℝ) * B_ab a b
    linarith [hη (gap / 2) (by linarith)]
  intro η hη_pos
  set C_sum : ℝ := (∑ a ∈ Finset.range (i + 1), ∑ b ∈ Finset.range (j + 1), (i.choose a * j.choose b : ℝ)) + 2
  have hCsum_pos : 0 < C_sum := by
    have : 0 ≤ ∑ a ∈ Finset.range (i + 1), ∑ b ∈ Finset.range (j + 1), (i.choose a * j.choose b : ℝ) :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
    linarith
  set η' : ℝ := η / C_sum
  have hη'_pos : 0 < η' := div_pos hη_pos hCsum_pos
  have hterm_ex : ∀ a ∈ Finset.range (i + 1), ∀ b ∈ Finset.range (j + 1),
      ∃ ε_ab > 0, ∀ ε : ℝ, 0 < ε → ε < ε_ab →
        (¬ (a = 0 ∧ b = 0) →
          |∫ q, (dxyRaw a b (moll2D lo hi ε g) q * (wf (i - a) (j - b) : ℝ × ℝ → ℝ) q) * ψ q ∂(cylMeas N lo hi)| ≤
            B_ab a b + η') := fun a ha b hb => by
    by_cases h00 : a = 0 ∧ b = 0
    · exact ⟨1, zero_lt_one, fun _ _ _ h => absurd h00 h⟩
    · have ha' : a ≤ i := Nat.lt_succ_iff.1 (Finset.mem_range.1 ha)
      have hb' : b ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hb)
      rcases hcases a ha' b hb' h00 with ⟨G_ab, hG_per, hG_cont, hG_ae, M, hM0, hM_bd, hM_B⟩ |
          ⟨F_ab, hF_per, hF_cont, hF_ae, M, hM0, hM_bd, hM_B⟩
      · obtain ⟨ε_ab, hε_pos, hε⟩ := leibniz_term_case1 hN hlo hδ hη'_pos hg_per hg_int
          (hwg a ha' b hb') hψ hψ_supp hψ_norm hG_per hG_cont hG_ae hM0 hM_bd hM_B
        exact ⟨ε_ab, hε_pos, fun ε h1 h2 _ => hε ε h1 h2⟩
      · obtain ⟨ε_ab, hε_pos, hε⟩ := leibniz_term_case2 hN hlo hδ hη'_pos hg_per hg_int
          (hwg a ha' b hb') hψ hψ_supp hψ_norm hF_per hF_cont hF_ae hM0 hM_bd hM_B
        exact ⟨ε_ab, hε_pos, fun ε h1 h2 _ => hε ε h1 h2⟩
  have hL1_f : Integrable (fun q => |f q * dxyRaw i j ψ q|) (cylMeas N lo hi) := by
    have hc := (isCylTest_dxyRaw i j hψ).1.continuous
    obtain ⟨Mψ, hMψ⟩ := (isCompact_Icc.prod (isCompact_symE hlo)).exists_bound_of_continuousOn
      (s := Icc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi) hc.continuousOn
    rw [hmeas_eq]
    refine ((hf_int.norm.const_mul (max Mψ 0)).mono'
      ((hf_int.aestronglyMeasurable.mul hc.aestronglyMeasurable).norm) ?_)
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (measurableSet_symE hlo))] with q hq
    rw [Real.norm_eq_abs, abs_abs, abs_mul, Real.norm_eq_abs]
    have h1 := (hMψ q ⟨Ioc_subset_Icc_self hq.1, hq.2⟩).trans (le_max_left Mψ 0)
    rw [Real.norm_eq_abs] at h1
    nlinarith [abs_nonneg (f q)]
  have hL1_w : Integrable (fun q => |(wf i j : ℝ × ℝ → ℝ) q * ψ q|) (cylMeas N lo hi) :=
    ((Lp.memLp (wf i j)).integrable_mul (isCylTest_memLp hlo hψ)).abs
  set L1_f : ℝ := ∫ q, |f q * dxyRaw i j ψ q| ∂(cylMeas N lo hi)
  set L1_w : ℝ := ∫ q, |(wf i j : ℝ × ℝ → ℝ) q * ψ q| ∂(cylMeas N lo hi)
  have hL1f_nn : 0 ≤ L1_f := integral_nonneg fun _ => abs_nonneg _
  have hL1w_nn : 0 ≤ L1_w := integral_nonneg fun _ => abs_nonneg _
  obtain ⟨ε_u, hεu_pos, hεu⟩ := moll2D_tendsto_uniform hNpos hlo hδ hg_per hg_cont
    (η' / (L1_f + L1_w + 1)) (by positivity)
  let epsFn : ℕ × ℕ → ℝ := fun p =>
    if h : p.1 ∈ Finset.range (i + 1) ∧ p.2 ∈ Finset.range (j + 1) then
      (hterm_ex p.1 h.1 p.2 h.2).choose
    else 1
  have heps_pos : ∀ p ∈ (Finset.range (i + 1)) ×ˢ (Finset.range (j + 1)), 0 < epsFn p := fun p hp => by
    have hp' := Finset.mem_product.1 hp
    simp only [epsFn, dite_eq_left hp']
    exact (hterm_ex p.1 hp'.1 p.2 hp'.2).choose_spec.1
  have hmin_ex : ∃ ε : ℝ, 0 < ε ∧ ε < min (min ε_u (δ / 2)) (min (π / 2) 1) ∧
      ∀ p ∈ (Finset.range (i + 1)) ×ˢ (Finset.range (j + 1)), ε < epsFn p := by
    let S_p := (Finset.range (i + 1)) ×ˢ (Finset.range (j + 1))
    have hne : S_p.Nonempty := ⟨(0, 0), Finset.mem_product.2 ⟨Finset.mem_range.2 (Nat.succ_pos _), Finset.mem_range.2 (Nat.succ_pos _)⟩⟩
    set m1 := min (min ε_u (δ / 2)) (min (π / 2) 1)
    have hm1_pos : 0 < m1 := lt_min (lt_min hεu_pos (by linarith)) (lt_min (by positivity) zero_lt_one)
    set m2 := S_p.inf' hne epsFn
    have hm2_pos : 0 < m2 := (Finset.lt_inf'_iff hne).2 fun p hp => heps_pos p hp
    refine ⟨min m1 m2 / 2, by positivity, ?_, ?_⟩
    · linarith [min_le_left m1 m2]
    · intro p hp; have hle := Finset.inf'_le epsFn hp; linarith [min_le_right m1 m2]
  obtain ⟨ε, hε_pos, hε_lt, hε_ab⟩ := hmin_ex
  have hε_u : ε < ε_u := lt_of_lt_of_le hε_lt ((min_le_left _ _).trans (min_le_left _ _))
  have hh_cd : ContDiff ℝ ∞ (moll2D lo hi ε g) := (contDiff_and_dxyRaw_moll2D hNpos hlo hε_pos hg_per hg_int).1
  have hh_per : PerXRaw N (moll2D lo hi ε g) := perXRaw_moll2D hg_per
  have hleib := hasWeakDxy_smooth_mul_leibniz hlo wf hwf hh_cd hh_per hψ
  have hleib' : (-1 : ℝ) ^ (i + j) * (∫ q, (moll2D lo hi ε g q * f q) * dxyRaw i j ψ q ∂(cylMeas N lo hi)) =
      ∑ a ∈ Finset.range (i + 1), ∑ b ∈ Finset.range (j + 1),
        (i.choose a * j.choose b : ℝ) *
          ∫ q, (dxyRaw a b (moll2D lo hi ε g) q * (wf (i - a) (j - b) : ℝ × ℝ → ℝ) q) * ψ q ∂(cylMeas N lo hi) := by
    rw [hleib, ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
  have hg_m : AEStronglyMeasurable g (cylMeas N lo hi) := (Lp.aestronglyMeasurable (wg 0 0)).congr hg_ae_w
  have hf_m : AEStronglyMeasurable f (cylMeas N lo hi) := by rw [hmeas_eq]; exact hf_int.aestronglyMeasurable
  have hgf_int : Integrable (fun q => (g q * f q) * dxyRaw i j ψ q) (cylMeas N lo hi) := by
    refine (hL1_f.const_mul Mg0).mono'
      ((hg_m.mul hf_m).mul (isCylTest_dxyRaw i j hψ).1.continuous.aestronglyMeasurable) ?_
    filter_upwards [hae_cyl] with q hq
    rw [Real.norm_eq_abs, mul_assoc, abs_mul]
    exact mul_le_mul_of_nonneg_right (hMg0_bd q ⟨trivial, hq.2⟩) (abs_nonneg _)
  have hmf_int : Integrable (fun q => (moll2D lo hi ε g q * f q) * dxyRaw i j ψ q) (cylMeas N lo hi) := by
    obtain ⟨Mm, hMm⟩ := (isCompact_Icc.prod (isCompact_symE hlo)).exists_bound_of_continuousOn
      (s := Icc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi) hh_cd.continuous.continuousOn
    refine (hL1_f.const_mul (max Mm 0)).mono'
      ((hh_cd.continuous.aestronglyMeasurable.mul hf_m).mul
        (isCylTest_dxyRaw i j hψ).1.continuous.aestronglyMeasurable) ?_
    filter_upwards [hae_cyl] with q hq
    rw [Real.norm_eq_abs, mul_assoc, abs_mul]
    have h1 := (hMm q ⟨Ioc_subset_Icc_self hq.1, hq.2⟩).trans (le_max_left Mm 0)
    rw [Real.norm_eq_abs] at h1
    exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
  have hdiff1 : |(-1 : ℝ) ^ (i + j) * (∫ q, (g q * f q) * dxyRaw i j ψ q ∂(cylMeas N lo hi)) -
      (-1 : ℝ) ^ (i + j) * (∫ q, (moll2D lo hi ε g q * f q) * dxyRaw i j ψ q ∂(cylMeas N lo hi))| ≤ η' := by
    rw [← mul_sub, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, ← integral_sub hgf_int hmf_int]
    have h1 : |∫ q, ((g q * f q) * dxyRaw i j ψ q - (moll2D lo hi ε g q * f q) * dxyRaw i j ψ q) ∂(cylMeas N lo hi)| ≤
        ∫ q, |(g q - moll2D lo hi ε g q) * (f q * dxyRaw i j ψ q)| ∂(cylMeas N lo hi) := by
      have hrew : (fun q => (g q * f q) * dxyRaw i j ψ q - (moll2D lo hi ε g q * f q) * dxyRaw i j ψ q) =
          fun q => (g q - moll2D lo hi ε g q) * (f q * dxyRaw i j ψ q) := funext fun _ => by ring
      rw [hrew]; simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
        (f := fun q => (g q - moll2D lo hi ε g q) * (f q * dxyRaw i j ψ q)) (μ := cylMeas N lo hi)
    have h2 : (∫ q, |(g q - moll2D lo hi ε g q) * (f q * dxyRaw i j ψ q)| ∂(cylMeas N lo hi)) ≤
        (η' / (L1_f + L1_w + 1)) * L1_f := by
      change _ ≤ (η' / (L1_f + L1_w + 1)) * ∫ q, |f q * dxyRaw i j ψ q| ∂(cylMeas N lo hi)
      rw [← integral_const_mul]
      refine integral_mono ((hgf_int.sub hmf_int).congr (Eventually.of_forall fun _ => by simp only [Pi.sub_apply]; ring) |>.abs)
        (hL1_f.const_mul _) fun q => ?_
      by_cases hq : |q.2| ≤ lo + δ ∨ hi - δ ≤ |q.2|
      · rw [hdψ_supp q hq, mul_zero, mul_zero, abs_zero, mul_zero]
      · rw [not_or] at hq; push Not at hq
        rw [abs_mul, abs_sub_comm]
        exact mul_le_mul_of_nonneg_right (hεu ε hε_pos hε_u q hq.1.le hq.2.le) (abs_nonneg _)
    have h3 : (η' / (L1_f + L1_w + 1)) * L1_f ≤ η' := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith : 0 < L1_f + L1_w + 1)]; nlinarith
    exact h1.trans (h2.trans h3)
  have h00_m_int : Integrable (fun q => (moll2D lo hi ε g q * (wf i j : ℝ × ℝ → ℝ) q) * ψ q) (cylMeas N lo hi) := by
    obtain ⟨Mm, hMm⟩ := (isCompact_Icc.prod (isCompact_symE hlo)).exists_bound_of_continuousOn
      (s := Icc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi) hh_cd.continuous.continuousOn
    refine (hL1_w.const_mul (max Mm 0)).mono'
      ((hh_cd.continuous.aestronglyMeasurable.mul (Lp.aestronglyMeasurable (wf i j))).mul
        hψ.1.continuous.aestronglyMeasurable) ?_
    filter_upwards [hae_cyl] with q hq
    rw [Real.norm_eq_abs, mul_assoc, abs_mul]
    have h1 := (hMm q ⟨Ioc_subset_Icc_self hq.1, hq.2⟩).trans (le_max_left Mm 0)
    rw [Real.norm_eq_abs] at h1
    exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
  have h00_G_int : Integrable (fun q => (g q * (wf i j : ℝ × ℝ → ℝ) q) * ψ q) (cylMeas N lo hi) := by
    refine (hL1_w.const_mul Mg0).mono'
      ((hg_m.mul (Lp.aestronglyMeasurable (wf i j))).mul hψ.1.continuous.aestronglyMeasurable) ?_
    filter_upwards [hae_cyl] with q hq
    rw [Real.norm_eq_abs, mul_assoc, abs_mul]
    exact mul_le_mul_of_nonneg_right (hMg0_bd q ⟨trivial, hq.2⟩) (abs_nonneg _)
  have hdiff2 : |(∫ q, (dxyRaw 0 0 (moll2D lo hi ε g) q * (wf (i - 0) (j - 0) : ℝ × ℝ → ℝ) q) * ψ q ∂(cylMeas N lo hi)) -
      (∫ q, (g q * (wf i j : ℝ × ℝ → ℝ) q) * ψ q ∂(cylMeas N lo hi))| ≤ η' := by
    have h00_eq : (fun q => (dxyRaw 0 0 (moll2D lo hi ε g) q * (wf (i - 0) (j - 0) : ℝ × ℝ → ℝ) q) * ψ q) =
        fun q => (moll2D lo hi ε g q * (wf i j : ℝ × ℝ → ℝ) q) * ψ q :=
      funext fun q => by rw [dxyRaw_zero_zero, Nat.sub_zero, Nat.sub_zero]
    rw [h00_eq, ← integral_sub h00_m_int h00_G_int]
    have hrew : (fun q => (moll2D lo hi ε g q * (wf i j : ℝ × ℝ → ℝ) q) * ψ q -
        (g q * (wf i j : ℝ × ℝ → ℝ) q) * ψ q) =
        fun q => (moll2D lo hi ε g q - g q) * ((wf i j : ℝ × ℝ → ℝ) q * ψ q) := funext fun _ => by ring
    rw [hrew]
    have h1 : |∫ q, (moll2D lo hi ε g q - g q) * ((wf i j : ℝ × ℝ → ℝ) q * ψ q) ∂(cylMeas N lo hi)| ≤
        ∫ q, |(moll2D lo hi ε g q - g q) * ((wf i j : ℝ × ℝ → ℝ) q * ψ q)| ∂(cylMeas N lo hi) := by
      simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
        (f := fun q => (moll2D lo hi ε g q - g q) * ((wf i j : ℝ × ℝ → ℝ) q * ψ q)) (μ := cylMeas N lo hi)
    have h2 : (∫ q, |(moll2D lo hi ε g q - g q) * ((wf i j : ℝ × ℝ → ℝ) q * ψ q)| ∂(cylMeas N lo hi)) ≤
        (η' / (L1_f + L1_w + 1)) * L1_w := by
      change _ ≤ (η' / (L1_f + L1_w + 1)) * ∫ q, |(wf i j : ℝ × ℝ → ℝ) q * ψ q| ∂(cylMeas N lo hi)
      rw [← integral_const_mul]
      refine integral_mono ((h00_m_int.sub h00_G_int).congr (Eventually.of_forall fun _ => by simp only [Pi.sub_apply]; ring) |>.abs)
        (hL1_w.const_mul _) fun q => ?_
      by_cases hq : |q.2| ≤ lo + δ ∨ hi - δ ≤ |q.2|
      · rw [hψ_supp q hq, mul_zero, mul_zero, abs_zero, mul_zero]
      · rw [not_or] at hq; push Not at hq
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (hεu ε hε_pos hε_u q hq.1.le hq.2.le) (abs_nonneg _)
    have h3 : (η' / (L1_f + L1_w + 1)) * L1_w ≤ η' := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith : 0 < L1_f + L1_w + 1)]; nlinarith
    exact h1.trans (h2.trans h3)
  let I_ab : ℕ → ℕ → ℝ := fun a b =>
    ∫ q, (dxyRaw a b (moll2D lo hi ε g) q * (wf (i - a) (j - b) : ℝ × ℝ → ℝ) q) * ψ q ∂(cylMeas N lo hi)
  have hsplit_sum : (∑ a ∈ Finset.range (i + 1), ∑ b ∈ Finset.range (j + 1),
        (i.choose a * j.choose b : ℝ) * I_ab a b) -
      (∫ q, (g q * (wf i j : ℝ × ℝ → ℝ) q) * ψ q ∂(cylMeas N lo hi)) =
      (I_ab 0 0 - ∫ q, (g q * (wf i j : ℝ × ℝ → ℝ) q) * ψ q ∂(cylMeas N lo hi)) +
      ∑ a ∈ Finset.range (i + 1), ∑ b ∈ Finset.range (j + 1),
        if a = 0 ∧ b = 0 then 0 else (i.choose a * j.choose b : ℝ) * I_ab a b := by
    have h00_in : (∑ a ∈ Finset.range (i + 1), ∑ b ∈ Finset.range (j + 1),
        if a = 0 ∧ b = 0 then (i.choose a * j.choose b : ℝ) * I_ab a b else 0) = I_ab 0 0 := by
      rw [Finset.sum_eq_single 0]
      · rw [Finset.sum_eq_single 0]
        · simp [Nat.choose_zero_right]
        · intro b _ hb0; simp [hb0]
        · intro h; exact absurd (Finset.mem_range.2 (Nat.succ_pos j)) h
      · intro a _ ha0; exact Finset.sum_eq_zero fun b _ => by simp [ha0]
      · intro h; exact absurd (Finset.mem_range.2 (Nat.succ_pos i)) h
    have hdecomp : (∑ a ∈ Finset.range (i + 1), ∑ b ∈ Finset.range (j + 1), (i.choose a * j.choose b : ℝ) * I_ab a b) =
        (∑ a ∈ Finset.range (i + 1), ∑ b ∈ Finset.range (j + 1),
          if a = 0 ∧ b = 0 then (i.choose a * j.choose b : ℝ) * I_ab a b else 0) +
        ∑ a ∈ Finset.range (i + 1), ∑ b ∈ Finset.range (j + 1),
          if a = 0 ∧ b = 0 then 0 else (i.choose a * j.choose b : ℝ) * I_ab a b := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ => by split_ifs <;> ring
    rw [hdecomp, h00_in]; ring
  have htail_bd : |∑ a ∈ Finset.range (i + 1), ∑ b ∈ Finset.range (j + 1),
        if a = 0 ∧ b = 0 then 0 else (i.choose a * j.choose b : ℝ) * I_ab a b| ≤
      (∑ a ∈ Finset.range (i + 1), ∑ b ∈ Finset.range (j + 1),
        if a = 0 ∧ b = 0 then 0 else (i.choose a * j.choose b : ℝ) * B_ab a b) +
      (∑ a ∈ Finset.range (i + 1), ∑ b ∈ Finset.range (j + 1), (i.choose a * j.choose b : ℝ)) * η' := by
    calc |∑ a ∈ Finset.range (i + 1), ∑ b ∈ Finset.range (j + 1),
            if a = 0 ∧ b = 0 then 0 else (i.choose a * j.choose b : ℝ) * I_ab a b|
        ≤ ∑ a ∈ Finset.range (i + 1), |∑ b ∈ Finset.range (j + 1),
            if a = 0 ∧ b = 0 then 0 else (i.choose a * j.choose b : ℝ) * I_ab a b| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a ∈ Finset.range (i + 1), ∑ b ∈ Finset.range (j + 1),
            |if a = 0 ∧ b = 0 then 0 else (i.choose a * j.choose b : ℝ) * I_ab a b| :=
          Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a ∈ Finset.range (i + 1), ∑ b ∈ Finset.range (j + 1),
            ((if a = 0 ∧ b = 0 then 0 else (i.choose a * j.choose b : ℝ) * B_ab a b) +
              (i.choose a * j.choose b : ℝ) * η') := by
          refine Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb => ?_
          by_cases h00 : a = 0 ∧ b = 0
          · simp only [h00, and_self, ite_true, abs_zero, zero_add]; positivity
          · simp only [h00, ite_false, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ i.choose a * j.choose b)]
            have hε_this : ε < (hterm_ex a ha b hb).choose := by
              have h1 := hε_ab (a, b) (Finset.mem_product.2 ⟨ha, hb⟩)
              dsimp only [epsFn] at h1
              rw [dite_eq_left (And.intro ha hb)] at h1
              exact h1
            have hterm := (hterm_ex a ha b hb).choose_spec.2 ε hε_pos hε_this h00
            have hcc : (0 : ℝ) ≤ (i.choose a * j.choose b : ℝ) := by positivity
            nlinarith
      _ = (∑ a ∈ Finset.range (i + 1), ∑ b ∈ Finset.range (j + 1),
            if a = 0 ∧ b = 0 then 0 else (i.choose a * j.choose b : ℝ) * B_ab a b) +
          (∑ a ∈ Finset.range (i + 1), ∑ b ∈ Finset.range (j + 1), (i.choose a * j.choose b : ℝ)) * η' := by
          simp_rw [Finset.sum_add_distrib, ← Finset.sum_mul]
  have htri : |(-1 : ℝ) ^ (i + j) * (∫ q, (g q * f q) * dxyRaw i j ψ q ∂(cylMeas N lo hi)) -
        (∫ q, (g q * (wf i j : ℝ × ℝ → ℝ) q) * ψ q ∂(cylMeas N lo hi))| ≤
      |(-1 : ℝ) ^ (i + j) * (∫ q, (g q * f q) * dxyRaw i j ψ q ∂(cylMeas N lo hi)) -
        (-1 : ℝ) ^ (i + j) * (∫ q, (moll2D lo hi ε g q * f q) * dxyRaw i j ψ q ∂(cylMeas N lo hi))| +
      |(-1 : ℝ) ^ (i + j) * (∫ q, (moll2D lo hi ε g q * f q) * dxyRaw i j ψ q ∂(cylMeas N lo hi)) -
        (∫ q, (g q * (wf i j : ℝ × ℝ → ℝ) q) * ψ q ∂(cylMeas N lo hi))| := by
    have := abs_add_le
      ((-1 : ℝ) ^ (i + j) * (∫ q, (g q * f q) * dxyRaw i j ψ q ∂(cylMeas N lo hi)) -
        (-1 : ℝ) ^ (i + j) * (∫ q, (moll2D lo hi ε g q * f q) * dxyRaw i j ψ q ∂(cylMeas N lo hi)))
      ((-1 : ℝ) ^ (i + j) * (∫ q, (moll2D lo hi ε g q * f q) * dxyRaw i j ψ q ∂(cylMeas N lo hi)) -
        (∫ q, (g q * (wf i j : ℝ × ℝ → ℝ) q) * ψ q ∂(cylMeas N lo hi)))
    simpa [sub_add_sub_cancel] using this
  have htri2 : |(-1 : ℝ) ^ (i + j) * (∫ q, (moll2D lo hi ε g q * f q) * dxyRaw i j ψ q ∂(cylMeas N lo hi)) -
        (∫ q, (g q * (wf i j : ℝ × ℝ → ℝ) q) * ψ q ∂(cylMeas N lo hi))| ≤
      |I_ab 0 0 - ∫ q, (g q * (wf i j : ℝ × ℝ → ℝ) q) * ψ q ∂(cylMeas N lo hi)| +
      |∑ a ∈ Finset.range (i + 1), ∑ b ∈ Finset.range (j + 1),
        if a = 0 ∧ b = 0 then 0 else (i.choose a * j.choose b : ℝ) * I_ab a b| := by
    rw [hleib']; change |(∑ a ∈ _, ∑ b ∈ _, _ * I_ab a b) - _| ≤ _
    rw [hsplit_sum]; exact abs_add_le _ _
  have hCsum_mul : C_sum * η' = η := mul_div_cancel₀ η hCsum_pos.ne'
  dsimp only [C_sum] at hCsum_mul
  linarith [htri, htri2, hdiff1, hdiff2, htail_bd, hCsum_mul]

/-- **Master Leibniz `L²` commutator existence & bound:**
given continuous `2πN`-periodic `g` and integrable `f` with weak derivatives `wg a b` and `wf a b`
for `a ≤ i, b ≤ j`, where each non-top Leibniz term `(a, b) ≠ (0, 0)` satisfies either a
`C⁰ × L²` or `L² × C⁰` bound `B_ab a b`, there exists a strong weak derivative `W` of `g * f` of
order `(i, j)` such that `‖W - (g * wf i j)‖_{L²} ≤ ∑_{(a,b)≠(0,0)} C(i,a) C(j,b) B_ab a b`! -/
theorem exists_hasWeakDxy_mul_leibniz_comm {N lo hi : ℝ} (hN : 1 ≤ N) (hlo : 0 < lo) (hlt : lo < hi)
    {i j : ℕ} {f g : ℝ × ℝ → ℝ}
    {wf wg : ℕ → ℕ → Lp ℝ 2 (cylMeas N lo hi)}
    (hf_int : IntegrableOn f (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi) volume)
    (hg_per : PerXRaw N g)
    (hg_cont : ContinuousOn g (univ ×ˢ symE lo hi))
    (hg_ae_w : ∀ᵐ q ∂(cylMeas N lo hi), (wg 0 0 : ℝ × ℝ → ℝ) q = g q)
    {Mg0 : ℝ} (hMg0_nn : 0 ≤ Mg0) (hMg0_bd : ∀ q ∈ (univ : Set ℝ) ×ˢ symE lo hi, |g q| ≤ Mg0)
    (hwf : ∀ a ≤ i, ∀ b ≤ j, HasWeakDxy N lo hi a b f (wf a b))
    (hwg : ∀ a ≤ i, ∀ b ≤ j, HasWeakDxy N lo hi a b g (wg a b))
    (B_ab : ℕ → ℕ → ℝ) (hB_nn : ∀ a b, 0 ≤ B_ab a b)
    (hcases : ∀ a ≤ i, ∀ b ≤ j, ¬ (a = 0 ∧ b = 0) →
      (∃ G_ab : ℝ × ℝ → ℝ, PerXRaw N G_ab ∧ ContinuousOn G_ab (univ ×ˢ symE lo hi) ∧
        (∀ᵐ q ∂(cylMeas N lo hi), (wg a b : ℝ × ℝ → ℝ) q = G_ab q) ∧
        ∃ M : ℝ, 0 ≤ M ∧ (∀ q ∈ (univ : Set ℝ) ×ˢ symE lo hi, |G_ab q| ≤ M) ∧
          M * ‖wf (i - a) (j - b)‖ ≤ B_ab a b) ∨
      (∃ F_ab : ℝ × ℝ → ℝ, PerXRaw N F_ab ∧ ContinuousOn F_ab (univ ×ˢ symE lo hi) ∧
        (∀ᵐ q ∂(cylMeas N lo hi), (wf (i - a) (j - b) : ℝ × ℝ → ℝ) q = F_ab q) ∧
        ∃ M : ℝ, 0 ≤ M ∧ (∀ q ∈ (univ : Set ℝ) ×ˢ symE lo hi, |F_ab q| ≤ M) ∧
          ‖wg a b‖ * M ≤ B_ab a b)) :
    ∃ (W : Lp ℝ 2 (cylMeas N lo hi))
      (htop_lp : MemLp (fun q => g q * (wf i j : ℝ × ℝ → ℝ) q) 2 (cylMeas N lo hi)),
      HasWeakDxy N lo hi i j (fun q => g q * f q) W ∧
      ‖W - htop_lp.toLp (fun q => g q * (wf i j : ℝ × ℝ → ℝ) q)‖ ≤
        ∑ a ∈ Finset.range (i + 1), ∑ b ∈ Finset.range (j + 1),
          if a = 0 ∧ b = 0 then 0 else (i.choose a * j.choose b : ℝ) * B_ab a b := by
  have hNpos : 0 < N := by linarith
  have hmeas_eq : cylMeas N lo hi = volume.restrict (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi) := by
    rw [cylMeas, Measure.prod_restrict, Measure.volume_eq_prod]
  have hae_cyl : ∀ᵐ q ∂(cylMeas N lo hi), q ∈ Ioc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi := by
    rw [hmeas_eq]; exact ae_restrict_mem (measurableSet_Ioc.prod (measurableSet_symE hlo))
  have hg_m : AEStronglyMeasurable g (cylMeas N lo hi) :=
    (Lp.aestronglyMeasurable (wg 0 0)).congr hg_ae_w
  have htop_lp : MemLp (fun q => g q * (wf i j : ℝ × ℝ → ℝ) q) 2 (cylMeas N lo hi) := by
    refine MemLp.mono' ((Lp.memLp (wf i j)).norm.const_mul Mg0)
      (hg_m.mul (Lp.aestronglyMeasurable (wf i j))) ?_
    filter_upwards [hae_cyl] with q hq
    simp only [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (hMg0_bd q ⟨trivial, hq.2⟩) (abs_nonneg _)
  set W_top := htop_lp.toLp (fun q => g q * (wf i j : ℝ × ℝ → ℝ) q)
  set B_tot : ℝ := ∑ a ∈ Finset.range (i + 1), ∑ b ∈ Finset.range (j + 1),
    if a = 0 ∧ b = 0 then 0 else (i.choose a * j.choose b : ℝ) * B_ab a b
  have hBtot_nn : 0 ≤ B_tot := Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => by
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (by positivity) (hB_nn a b)
  have hgf_int : IntegrableOn (fun q => g q * f q) (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi) volume := by
    change Integrable (fun q => g q * f q) (volume.restrict (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi))
    rw [← hmeas_eq]
    refine (Integrable.const_mul (by rw [hmeas_eq]; exact hf_int.norm) Mg0).mono'
      (hg_m.mul (by rw [hmeas_eq]; exact hf_int.aestronglyMeasurable)) ?_
    filter_upwards [hae_cyl] with q hq
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hMg0_bd q ⟨trivial, hq.2⟩) (abs_nonneg _)
  have hweak_gf : weakL2Raw N lo hi i j (fun q => g q * f q) ≤ ENNReal.ofReal (‖W_top‖ + B_tot) := by
    unfold weakL2Raw
    refine iSup_le fun ⟨ψ, hψ_t, hψ_sq⟩ => ?_
    have hψ_lp := isCylTest_memLp hlo hψ_t
    have hψ_norm : ‖hψ_lp.toLp ψ‖ ≤ 1 := by
      have hsq : ‖hψ_lp.toLp ψ‖ ^ 2 ≤ 1 := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        have heq : (∫ q, ⟪(hψ_lp.toLp ψ : ℝ × ℝ → ℝ) q, (hψ_lp.toLp ψ : ℝ × ℝ → ℝ) q⟫ ∂(cylMeas N lo hi)) =
            ∫ q, ψ q ^ 2 ∂(cylMeas N lo hi) := by
          refine integral_congr_ae ?_
          filter_upwards [hψ_lp.coeFn_toLp] with q hq
          simp only [RCLike.inner_apply, conj_trivial]; rw [hq, sq]
        rw [heq]; exact hψ_sq
      nlinarith [norm_nonneg (hψ_lp.toLp ψ)]
    have hcomm := leibniz_comm_test_bound hN hlo hf_int hg_per hg_cont hg_ae_w
      hMg0_nn hMg0_bd hwf hwg B_ab hB_nn hcases hψ_t hψ_norm
    have htop_pair : |∫ q, (g q * (wf i j : ℝ × ℝ → ℝ) q) * ψ q ∂(cylMeas N lo hi)| ≤ ‖W_top‖ := by
      have heq : (∫ q, (g q * (wf i j : ℝ × ℝ → ℝ) q) * ψ q ∂(cylMeas N lo hi)) = ⟪W_top, hψ_lp.toLp ψ⟫ := by
        rw [L2.inner_def]; refine integral_congr_ae ?_
        filter_upwards [htop_lp.coeFn_toLp, hψ_lp.coeFn_toLp] with q h1 h2
        simp only [RCLike.inner_apply, conj_trivial]; rw [h1, h2, mul_comm]
      rw [heq]
      calc |⟪W_top, hψ_lp.toLp ψ⟫| ≤ ‖W_top‖ * ‖hψ_lp.toLp ψ‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖W_top‖ * 1 := mul_le_mul_of_nonneg_left hψ_norm (norm_nonneg _)
        _ = ‖W_top‖ := mul_one _
    have habs : |∫ q, (g q * f q) * dxyRaw i j ψ q ∂(cylMeas N lo hi)| ≤ ‖W_top‖ + B_tot := by
      have hsign : |(-1 : ℝ) ^ (i + j) * ∫ q, (g q * f q) * dxyRaw i j ψ q ∂(cylMeas N lo hi)| =
          |∫ q, (g q * f q) * dxyRaw i j ψ q ∂(cylMeas N lo hi)| := by
        rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      linarith [abs_sub_abs_le_abs_sub
        ((-1 : ℝ) ^ (i + j) * ∫ q, (g q * f q) * dxyRaw i j ψ q ∂(cylMeas N lo hi))
        (∫ q, (g q * (wf i j : ℝ × ℝ → ℝ) q) * ψ q ∂(cylMeas N lo hi))]
    exact ENNReal.ofReal_le_ofReal habs
  obtain ⟨W, _, hW⟩ := exists_hasWeakDxy_of_weakL2Raw hlo (by positivity) hgf_int hweak_gf
  refine ⟨W, htop_lp, hW, ?_⟩
  have hfin : IsFiniteMeasure (cylMeas N lo hi) := by
    rw [hmeas_eq]
    exact ⟨by rw [Measure.restrict_apply_univ, Measure.volume_eq_prod, Measure.prod_prod]; exact ENNReal.mul_lt_top (by simp) (isCompact_symE hlo).measure_lt_top⟩
  have hdiff_int : IntegrableOn (fun q => ((W - W_top : Lp ℝ 2 (cylMeas N lo hi)) : ℝ × ℝ → ℝ) q)
      (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi) volume := by
    change Integrable _ (volume.restrict (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi))
    rw [← hmeas_eq]; exact (Lp.memLp (W - W_top)).integrable one_le_two
  have hdiff_weak : HasWeakDxy N lo hi 0 0 (fun q => ((W - W_top : Lp ℝ 2 (cylMeas N lo hi)) : ℝ × ℝ → ℝ) q) (W - W_top) := by
    intro ψ _
    simp only [add_zero, pow_zero, one_mul]
    exact integral_congr_ae (Eventually.of_forall fun q => by dsimp only; rw [dxyRaw_zero_zero])
  refine norm_le_of_hasWeakDxy_weakL2Raw hNpos hlo hlt hBtot_nn hdiff_int hdiff_weak ?_
  unfold weakL2Raw
  refine iSup_le fun ⟨ψ, hψ_t, hψ_sq⟩ => ?_
  have hψ_lp := isCylTest_memLp hlo hψ_t
  have hψ_norm : ‖hψ_lp.toLp ψ‖ ≤ 1 := by
    have hsq : ‖hψ_lp.toLp ψ‖ ^ 2 ≤ 1 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      have heq : (∫ q, ⟪(hψ_lp.toLp ψ : ℝ × ℝ → ℝ) q, (hψ_lp.toLp ψ : ℝ × ℝ → ℝ) q⟫ ∂(cylMeas N lo hi)) =
          ∫ q, ψ q ^ 2 ∂(cylMeas N lo hi) := by
        refine integral_congr_ae ?_
        filter_upwards [hψ_lp.coeFn_toLp] with q hq
        simp only [RCLike.inner_apply, conj_trivial]; rw [hq, sq]
      rw [heq]; exact hψ_sq
    nlinarith [norm_nonneg (hψ_lp.toLp ψ)]
  have heq_int : (∫ q, ((W - W_top : Lp ℝ 2 (cylMeas N lo hi)) : ℝ × ℝ → ℝ) q * dxyRaw 0 0 ψ q ∂(cylMeas N lo hi)) =
      (-1 : ℝ) ^ (i + j) * (∫ q, (g q * f q) * dxyRaw i j ψ q ∂(cylMeas N lo hi)) -
      (∫ q, (g q * (wf i j : ℝ × ℝ → ℝ) q) * ψ q ∂(cylMeas N lo hi)) := by
    have h1 : (∫ q, ((W - W_top : Lp ℝ 2 (cylMeas N lo hi)) : ℝ × ℝ → ℝ) q * dxyRaw 0 0 ψ q ∂(cylMeas N lo hi)) =
        (∫ q, (W : ℝ × ℝ → ℝ) q * ψ q ∂(cylMeas N lo hi)) -
        (∫ q, (W_top : ℝ × ℝ → ℝ) q * ψ q ∂(cylMeas N lo hi)) := by
      have hiW : Integrable (fun q => (W : ℝ × ℝ → ℝ) q * ψ q) (cylMeas N lo hi) :=
        (Lp.memLp W).integrable_mul hψ_lp
      have hiWt : Integrable (fun q => (W_top : ℝ × ℝ → ℝ) q * ψ q) (cylMeas N lo hi) :=
        (Lp.memLp W_top).integrable_mul hψ_lp
      rw [← integral_sub hiW hiWt]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub W W_top] with q hq
      rw [dxyRaw_zero_zero, hq, Pi.sub_apply]; ring
    have hW_eq : (∫ q, (W : ℝ × ℝ → ℝ) q * ψ q ∂(cylMeas N lo hi)) =
        (-1 : ℝ) ^ (i + j) * ∫ q, (g q * f q) * dxyRaw i j ψ q ∂(cylMeas N lo hi) := by
      have h := hW ψ hψ_t
      calc (∫ q, (W : ℝ × ℝ → ℝ) q * ψ q ∂(cylMeas N lo hi))
          = ((-1 : ℝ) ^ (i + j) * (-1 : ℝ) ^ (i + j)) * ∫ q, (W : ℝ × ℝ → ℝ) q * ψ q ∂(cylMeas N lo hi) := by
            rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
        _ = (-1 : ℝ) ^ (i + j) * ((-1 : ℝ) ^ (i + j) * ∫ q, (W : ℝ × ℝ → ℝ) q * ψ q ∂(cylMeas N lo hi)) := by ring
        _ = (-1 : ℝ) ^ (i + j) * ∫ q, (g q * f q) * dxyRaw i j ψ q ∂(cylMeas N lo hi) := by rw [← h]
    rw [h1, hW_eq]
    refine congrArg (fun z : ℝ => (-1 : ℝ) ^ (i + j) * (∫ q, (g q * f q) * dxyRaw i j ψ q ∂(cylMeas N lo hi)) - z)
      (integral_congr_ae ?_)
    filter_upwards [htop_lp.coeFn_toLp] with q hq; rw [hq]
  rw [heq_int]
  exact ENNReal.ofReal_le_ofReal (leibniz_comm_test_bound hN hlo hf_int hg_per hg_cont hg_ae_w
    hMg0_nn hMg0_bd hwf hwg B_ab hB_nn hcases hψ_t hψ_norm)

/-! ### 1D periodic transport integration by parts (`transport_top_ibp_weighted_le`) -/

/-- Weighted 1D periodic IBP on `[0, 2πN] × P.E`:
`|∫ (-c * (w(y) * ∂_x^{a+1} ∂_y^b U)) * (w(y) * ∂_x^a ∂_y^b U)| ≤ (M_cx / 2) * ∫ (w(y) * ∂_x^a ∂_y^b U)^2`. -/
lemma transport_top_ibp_weighted_le {P : Profile} (hP : P.IsStrip) {N K r : ℕ}
    (hN : 1 ≤ N) (U : FullGalH P.lo P.hi K r) (a b : ℕ) (hb : b ≤ r)
    {w : ℝ → ℝ} (hw_m : Measurable w) {Mw : ℝ} (_hMw_nn : 0 ≤ Mw) (hw_bd : ∀ y ∈ P.E, |w y| ≤ Mw)
    {c cx : ℝ × ℝ → ℝ} (hc_per : PerXRaw (N : ℝ) c)
    (hc_cont : ContinuousOn c (univ ×ˢ P.E)) (hcx_cont : ContinuousOn cx (univ ×ˢ P.E))
    (hc_deriv : ∀ y ∈ P.E, ∀ x : ℝ, HasDerivAt (fun t => c (t, y)) (cx (x, y)) x)
    {M_cx : ℝ} (_hMcx_nn : 0 ≤ M_cx) (hcx_bd : ∀ q ∈ (univ : Set ℝ) ×ˢ P.E, |cx q| ≤ M_cx) :
    |∫ q, (-c q * (w q.2 * fullGalWFun N K r U (a + 1) b q)) *
        (w q.2 * fullGalWFun N K r U a b q) ∂(cylMeas (N : ℝ) P.lo P.hi)| ≤
      (M_cx / 2) * ∫ q, (w q.2 * fullGalWFun N K r U a b q) ^ 2 ∂(cylMeas (N : ℝ) P.lo P.hi) := by
  have hlo := hP.lo_pos
  have hlt := hP.lo_lt_hi
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  have h2piN : (0 : ℝ) < 2 * π * N := by positivity
  have hmeas_eq : cylMeas (N : ℝ) P.lo P.hi = volume.restrict (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE P.lo P.hi) := by
    rw [cylMeas, Measure.prod_restrict, Measure.volume_eq_prod]
  have hae_cyl : ∀ᵐ q ∂(cylMeas (N : ℝ) P.lo P.hi), q ∈ Ioc (0 : ℝ) (2 * π * N) ×ˢ symE P.lo P.hi := by
    rw [hmeas_eq]; exact ae_restrict_mem (measurableSet_Ioc.prod (measurableSet_symE hlo))
  have hUa_lp := fullGalWFun_memLp hlo hlt N U a b hb
  have hUa1_lp := fullGalWFun_memLp hlo hlt N U (a + 1) b hb
  have hwUa_lp : MemLp (fun q => w q.2 * fullGalWFun N K r U a b q) 2 (cylMeas (N : ℝ) P.lo P.hi) := by
    refine MemLp.mono' (hUa_lp.norm.const_mul Mw) ((hw_m.comp measurable_snd).aestronglyMeasurable.mul hUa_lp.aestronglyMeasurable) ?_
    filter_upwards [hae_cyl] with q hq
    simp only [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (hw_bd q.2 hq.2) (abs_nonneg _)
  have hwUa1_lp : MemLp (fun q => w q.2 * fullGalWFun N K r U (a + 1) b q) 2 (cylMeas (N : ℝ) P.lo P.hi) := by
    refine MemLp.mono' (hUa1_lp.norm.const_mul Mw) ((hw_m.comp measurable_snd).aestronglyMeasurable.mul hUa1_lp.aestronglyMeasurable) ?_
    filter_upwards [hae_cyl] with q hq
    simp only [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (hw_bd q.2 hq.2) (abs_nonneg _)
  obtain ⟨Mc, hMc⟩ := (isCompact_Icc.prod (isCompact_symE hlo (hi := P.hi))).exists_bound_of_continuousOn
    (hc_cont.mono (prod_mono (subset_univ _) subset_rfl))
  have hc_m : AEStronglyMeasurable c (cylMeas (N : ℝ) P.lo P.hi) := by
    rw [hmeas_eq]
    exact (hc_cont.mono (prod_mono (subset_univ _) subset_rfl)).aestronglyMeasurable
      (measurableSet_Ioc.prod (measurableSet_symE hlo))
  have hcx_m : AEStronglyMeasurable cx (cylMeas (N : ℝ) P.lo P.hi) := by
    rw [hmeas_eq]
    exact (hcx_cont.mono (prod_mono (subset_univ _) subset_rfl)).aestronglyMeasurable
      (measurableSet_Ioc.prod (measurableSet_symE hlo))
  have hLHS_int : Integrable (fun q => (-c q * (w q.2 * fullGalWFun N K r U (a + 1) b q)) *
      (w q.2 * fullGalWFun N K r U a b q)) (cylMeas (N : ℝ) P.lo P.hi) := by
    refine ((hwUa1_lp.integrable_mul hwUa_lp).norm.const_mul (max Mc 0)).mono'
      (((hc_m.neg.mul hwUa1_lp.aestronglyMeasurable).mul hwUa_lp.aestronglyMeasurable)) ?_
    filter_upwards [hae_cyl] with q hq
    rw [Real.norm_eq_abs, mul_assoc, abs_mul, abs_neg, Real.norm_eq_abs]
    have h1 := (hMc q ⟨Ioc_subset_Icc_self hq.1, hq.2⟩).trans (le_max_left Mc 0)
    rw [Real.norm_eq_abs] at h1
    exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
  have hRHS_int : Integrable (fun q => (1 / 2 : ℝ) * cx q * (w q.2 * fullGalWFun N K r U a b q) ^ 2)
      (cylMeas (N : ℝ) P.lo P.hi) := by
    refine ((hwUa_lp.integrable_sq.const_mul ((1 / 2 : ℝ) * M_cx))).mono'
      ((hcx_m.const_mul (1 / 2 : ℝ)).mul (hwUa_lp.aestronglyMeasurable.pow 2)) ?_
    filter_upwards [hae_cyl] with q hq
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
      abs_of_nonneg (sq_nonneg (w q.2 * fullGalWFun N K r U a b q)), mul_assoc]
    have h1 := hcx_bd q ⟨trivial, hq.2⟩
    nlinarith [sq_nonneg (w q.2 * fullGalWFun N K r U a b q)]
  have hibp_eq : (∫ q, (-c q * (w q.2 * fullGalWFun N K r U (a + 1) b q)) *
        (w q.2 * fullGalWFun N K r U a b q) ∂(cylMeas (N : ℝ) P.lo P.hi)) =
      ∫ q, (1 / 2 : ℝ) * cx q * (w q.2 * fullGalWFun N K r U a b q) ^ 2 ∂(cylMeas (N : ℝ) P.lo P.hi) := by
    unfold cylMeas at hLHS_int hRHS_int ⊢
    rw [integral_prod_symm _ hLHS_int, integral_prod_symm _ hRHS_int]
    set Ua := fullGalDxPowCLM N K r a U
    have h0_ae : ∀ᵐ y ∂(volume.restrict (symE P.lo P.hi)),
        H1D.derivRep P.lo P.hi r (fullGalDxCLM N K r Ua).1 b y = 0 := by
      have hzero : (fullGalDxCLM N K r Ua).1 = 0 := rfl
      rw [hzero]
      filter_upwards [H1D.derivL2CLM_coeFn hlo hlt r b hb (0 : H1D P.lo P.hi r),
        Lp.coeFn_zero ℝ 2 (volume.restrict (symE P.lo P.hi))] with y h1 h2
      rw [map_zero] at h1; rw [← h1, h2]; rfl
    have hn_ae : ∀ n : {n : ℕ // n ∈ Finset.Icc 1 K}, ∀ᵐ y ∂(volume.restrict (symE P.lo P.hi)),
        H1D.derivRep P.lo P.hi r ((fullGalDxCLM N K r Ua).2 n).1 b y =
          ((n.1 : ℝ) / (N : ℝ)) * H1D.derivRep P.lo P.hi r (Ua.2 n).2 b y ∧
        H1D.derivRep P.lo P.hi r ((fullGalDxCLM N K r Ua).2 n).2 b y =
          -(((n.1 : ℝ) / (N : ℝ)) * H1D.derivRep P.lo P.hi r (Ua.2 n).1 b y) := fun n => by
      have hf1 : ((fullGalDxCLM N K r Ua).2 n).1 = ((n.1 : ℝ) / (N : ℝ)) • (Ua.2 n).2 := rfl
      have hf2 : ((fullGalDxCLM N K r Ua).2 n).2 = -(((n.1 : ℝ) / (N : ℝ)) • (Ua.2 n).1) := by
        simp [fullGalDxCLM, neg_smul]
      rw [hf1, hf2]
      filter_upwards [H1D.derivL2CLM_coeFn hlo hlt r b hb (((n.1 : ℝ) / (N : ℝ)) • (Ua.2 n).2),
        H1D.derivL2CLM_coeFn hlo hlt r b hb (Ua.2 n).2,
        Lp.coeFn_smul ((n.1 : ℝ) / (N : ℝ)) (H1D.derivL2CLM hlo hlt r b (Ua.2 n).2),
        H1D.derivL2CLM_coeFn hlo hlt r b hb (-(((n.1 : ℝ) / (N : ℝ)) • (Ua.2 n).1)),
        H1D.derivL2CLM_coeFn hlo hlt r b hb (Ua.2 n).1,
        Lp.coeFn_neg (H1D.derivL2CLM hlo hlt r b (((n.1 : ℝ) / (N : ℝ)) • (Ua.2 n).1)),
        Lp.coeFn_smul ((n.1 : ℝ) / (N : ℝ)) (H1D.derivL2CLM hlo hlt r b (Ua.2 n).1)]
        with y h1 h2 h3 h4 h5 h6 h7
      rw [map_smul] at h1
      rw [map_neg, map_smul] at h4
      rw [map_smul] at h6
      constructor
      · rw [← h1, h3, Pi.smul_apply, smul_eq_mul, h2]
      · rw [← h4, h6, Pi.neg_apply, h7, Pi.smul_apply, smul_eq_mul, h5]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem (measurableSet_symE hlo), h0_ae, ae_all_iff.2 hn_ae] with y hy h0y hny
    rw [← intervalIntegral.integral_of_le h2piN.le, ← intervalIntegral.integral_of_le h2piN.le]
    let v : ℝ → ℝ := fun x => w y * fullGalWFun N K r U a b (x, y)
    let v' : ℝ → ℝ := fun x => w y * fullGalWFun N K r U (a + 1) b (x, y)
    have hv_d : ∀ x : ℝ, HasDerivAt v (v' x) x := fun x => by
      have hderiv_raw : HasDerivAt (fun t => fullGalWFun N K r U a b (t, y))
          (fullGalWFun N K r U (a + 1) b (x, y)) x := by
        unfold fullGalWFun fullGalWFun0; dsimp only
        rw [fullGalDxPowCLM_succ]
        change HasDerivAt (fun t => H1D.derivRep P.lo P.hi r Ua.1 b y +
          ∑ n ∈ Finset.Icc 1 K,
            (H1D.derivRep P.lo P.hi r (if h : n ∈ Finset.Icc 1 K then (Ua.2 ⟨n, h⟩).1 else 0) b y * cos ((n : ℝ) * t / (N : ℝ)) +
             H1D.derivRep P.lo P.hi r (if h : n ∈ Finset.Icc 1 K then (Ua.2 ⟨n, h⟩).2 else 0) b y * sin ((n : ℝ) * t / (N : ℝ)))) _ x
        have hsum_d : HasDerivAt (fun t => ∑ n ∈ Finset.Icc 1 K,
            (H1D.derivRep P.lo P.hi r (if h : n ∈ Finset.Icc 1 K then (Ua.2 ⟨n, h⟩).1 else 0) b y * cos ((n : ℝ) * t / (N : ℝ)) +
             H1D.derivRep P.lo P.hi r (if h : n ∈ Finset.Icc 1 K then (Ua.2 ⟨n, h⟩).2 else 0) b y * sin ((n : ℝ) * t / (N : ℝ))))
            (∑ n ∈ Finset.Icc 1 K,
              (H1D.derivRep P.lo P.hi r (if h : n ∈ Finset.Icc 1 K then ((fullGalDxCLM N K r Ua).2 ⟨n, h⟩).1 else 0) b y * cos ((n : ℝ) * x / (N : ℝ)) +
               H1D.derivRep P.lo P.hi r (if h : n ∈ Finset.Icc 1 K then ((fullGalDxCLM N K r Ua).2 ⟨n, h⟩).2 else 0) b y * sin ((n : ℝ) * x / (N : ℝ)))) x := by
          have hterm : ∀ n ∈ Finset.Icc 1 K, HasDerivAt
              (fun t => H1D.derivRep P.lo P.hi r (if h : n ∈ Finset.Icc 1 K then (Ua.2 ⟨n, h⟩).1 else 0) b y * cos ((n : ℝ) * t / (N : ℝ)) +
                H1D.derivRep P.lo P.hi r (if h : n ∈ Finset.Icc 1 K then (Ua.2 ⟨n, h⟩).2 else 0) b y * sin ((n : ℝ) * t / (N : ℝ)))
              (H1D.derivRep P.lo P.hi r (if h : n ∈ Finset.Icc 1 K then ((fullGalDxCLM N K r Ua).2 ⟨n, h⟩).1 else 0) b y * cos ((n : ℝ) * x / (N : ℝ)) +
               H1D.derivRep P.lo P.hi r (if h : n ∈ Finset.Icc 1 K then ((fullGalDxCLM N K r Ua).2 ⟨n, h⟩).2 else 0) b y * sin ((n : ℝ) * x / (N : ℝ))) x := by
            intro n hn
            have harg : HasDerivAt (fun t : ℝ => (n : ℝ) * t / (N : ℝ)) ((n : ℝ) / (N : ℝ)) x := by
              have h1 := ((hasDerivAt_id x).const_mul (n : ℝ)).div_const (N : ℝ)
              simpa [mul_one] using h1
            have hc : HasDerivAt (fun t => cos ((n : ℝ) * t / (N : ℝ))) (-sin ((n : ℝ) * x / (N : ℝ)) * ((n : ℝ) / (N : ℝ))) x :=
              HasDerivAt.cos harg
            have hs : HasDerivAt (fun t => sin ((n : ℝ) * t / (N : ℝ))) (cos ((n : ℝ) * x / (N : ℝ)) * ((n : ℝ) / (N : ℝ))) x :=
              HasDerivAt.sin harg
            have hadd := (hc.const_mul (H1D.derivRep P.lo P.hi r (if h : n ∈ Finset.Icc 1 K then (Ua.2 ⟨n, h⟩).1 else 0) b y)).fun_add
              (hs.const_mul (H1D.derivRep P.lo P.hi r (if h : n ∈ Finset.Icc 1 K then (Ua.2 ⟨n, h⟩).2 else 0) b y))
            simp only [dite_eq_left hn] at hadd ⊢
            rw [(hny ⟨n, hn⟩).1, (hny ⟨n, hn⟩).2]
            convert hadd using 1; ring
          exact HasDerivAt.fun_sum hterm
        have htot := (hasDerivAt_const x (H1D.derivRep P.lo P.hi r Ua.1 b y)).fun_add hsum_d
        rw [h0y, zero_add]
        simpa only [zero_add] using htot
      exact hderiv_raw.const_mul (w y)
    have hF_d : ∀ x ∈ uIcc (0 : ℝ) (2 * π * N),
        HasDerivAt (fun t => (1 / 2 : ℝ) * c (t, y) * v t ^ 2)
          ((1 / 2 : ℝ) * cx (x, y) * v x ^ 2 + c (x, y) * v' x * v x) x := fun x _ => by
      have h1 := ((hc_deriv y hy x).const_mul (1 / 2 : ℝ)).mul ((hv_d x).pow 2)
      convert h1 using 1; dsimp only [Pi.pow_apply]; ring
    have hc_x : Continuous (fun x => c (x, y)) :=
      hc_cont.comp_continuous (continuous_id.prodMk continuous_const) fun x => ⟨trivial, hy⟩
    have hcx_x : Continuous (fun x => cx (x, y)) :=
      hcx_cont.comp_continuous (continuous_id.prodMk continuous_const) fun x => ⟨trivial, hy⟩
    have hv_c : Continuous v := by
      unfold v fullGalWFun fullGalWFun0; dsimp only
      exact continuous_const.mul (continuous_const.add (continuous_sum_ra (Finset.Icc 1 K) _ fun n _ => by fun_prop))
    have hv'_c : Continuous v' := by
      unfold v' fullGalWFun fullGalWFun0; dsimp only
      exact continuous_const.mul (continuous_const.add (continuous_sum_ra (Finset.Icc 1 K) _ fun n _ => by fun_prop))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_d
      ((((hcx_x.const_mul (1 / 2 : ℝ)).mul (hv_c.pow 2)).add ((hc_x.mul hv'_c).mul hv_c)).intervalIntegrable _ _)
    have hper_c : c (2 * π * N, y) = c (0, y) := by simpa using hc_per (0, y)
    have hper_v : v (2 * π * N) = v 0 := by
      dsimp only [v, fullGalWFun, fullGalWFun0]
      refine congrArg (fun z : ℝ => w y * (H1D.derivRep P.lo P.hi r (fullGalDxPowCLM N K r a U).1 b y + z))
        (Finset.sum_congr rfl fun n _ => ?_)
      have harg : (n : ℝ) * (2 * π * (N : ℝ)) / (N : ℝ) = 0 + (n : ℝ) * (2 * π) := by
        field_simp [hNpos.ne']; ring
      have harg0 : (n : ℝ) * (0 : ℝ) / (N : ℝ) = 0 := by ring
      rw [harg, harg0, Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi]
    rw [hper_c, hper_v, sub_self] at hftc
    have hsplit : (∫ x in (0 : ℝ)..(2 * π * N), ((1 / 2 : ℝ) * cx (x, y) * v x ^ 2 + c (x, y) * v' x * v x)) =
        (∫ x in (0 : ℝ)..(2 * π * N), (1 / 2 : ℝ) * cx (x, y) * v x ^ 2) +
        (∫ x in (0 : ℝ)..(2 * π * N), c (x, y) * v' x * v x) :=
      intervalIntegral.integral_add
        (((hcx_x.const_mul (1 / 2 : ℝ)).mul (hv_c.pow 2)).intervalIntegrable _ _)
        (((hc_x.mul hv'_c).mul hv_c).intervalIntegrable _ _)
    have hneg_eq : (∫ x in (0 : ℝ)..(2 * π * N), (-c (x, y) * v' x) * v x) =
        -(∫ x in (0 : ℝ)..(2 * π * N), c (x, y) * v' x * v x) := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun x _ => by ring
    change (∫ x in (0 : ℝ)..(2 * π * N), (-c (x, y) * v' x) * v x) =
      ∫ x in (0 : ℝ)..(2 * π * N), (1 / 2 : ℝ) * cx (x, y) * v x ^ 2
    rw [hneg_eq]
    linarith [hftc, hsplit]
  rw [hibp_eq]
  have hnorm_le : |∫ q, (1 / 2 : ℝ) * cx q * (w q.2 * fullGalWFun N K r U a b q) ^ 2 ∂(cylMeas (N : ℝ) P.lo P.hi)| ≤
      ∫ q, |(1 / 2 : ℝ) * cx q * (w q.2 * fullGalWFun N K r U a b q) ^ 2| ∂(cylMeas (N : ℝ) P.lo P.hi) := by
    have h := norm_integral_le_integral_norm
      (f := fun q => (1 / 2 : ℝ) * cx q * (w q.2 * fullGalWFun N K r U a b q) ^ 2) (μ := cylMeas (N : ℝ) P.lo P.hi)
    simpa only [Real.norm_eq_abs] using h
  calc |∫ q, (1 / 2 : ℝ) * cx q * (w q.2 * fullGalWFun N K r U a b q) ^ 2 ∂(cylMeas (N : ℝ) P.lo P.hi)|
      ≤ ∫ q, |(1 / 2 : ℝ) * cx q * (w q.2 * fullGalWFun N K r U a b q) ^ 2| ∂(cylMeas (N : ℝ) P.lo P.hi) := hnorm_le
    _ ≤ ∫ q, (M_cx / 2) * (w q.2 * fullGalWFun N K r U a b q) ^ 2 ∂(cylMeas (N : ℝ) P.lo P.hi) := by
        refine integral_mono_ae hRHS_int.abs (hwUa_lp.integrable_sq.const_mul (M_cx / 2)) ?_
        filter_upwards [hae_cyl] with q hq
        rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
          abs_of_nonneg (sq_nonneg (w q.2 * fullGalWFun N K r U a b q))]
        have h1 := hcx_bd q ⟨trivial, hq.2⟩
        nlinarith [sq_nonneg (w q.2 * fullGalWFun N K r U a b q)]
    _ = (M_cx / 2) * ∫ q, (w q.2 * fullGalWFun N K r U a b q) ^ 2 ∂(cylMeas (N : ℝ) P.lo P.hi) :=
        integral_const_mul _ _

/-- Unweighted 1D periodic transport IBP:
`|∫ (-c * fullGalWFun U (a+1) b) * fullGalWFun U a b| ≤ (M_cx / 2) * fullGalDxySq a b U`. -/
lemma transport_top_ibp_le {P : Profile} (hP : P.IsStrip) {N K r : ℕ}
    (hN : 1 ≤ N) (U : FullGalH P.lo P.hi K r) (a b : ℕ) (hb : b ≤ r)
    {c cx : ℝ × ℝ → ℝ} (hc_per : PerXRaw (N : ℝ) c)
    (hc_cont : ContinuousOn c (univ ×ˢ P.E)) (hcx_cont : ContinuousOn cx (univ ×ˢ P.E))
    (hc_deriv : ∀ y ∈ P.E, ∀ x : ℝ, HasDerivAt (fun t => c (t, y)) (cx (x, y)) x)
    {M_cx : ℝ} (hMcx_nn : 0 ≤ M_cx) (hcx_bd : ∀ q ∈ (univ : Set ℝ) ×ˢ P.E, |cx q| ≤ M_cx) :
    |∫ q, (-c q * fullGalWFun N K r U (a + 1) b q) * fullGalWFun N K r U a b q ∂(cylMeas (N : ℝ) P.lo P.hi)| ≤
      (M_cx / 2) * fullGalDxySq hP.lo_pos hP.lo_lt_hi N K r a b U := by
  have h1 := transport_top_ibp_weighted_le hP hN U a b hb (w := fun _ => (1 : ℝ)) measurable_const
    zero_le_one (fun _ _ => by simp) hc_per hc_cont hcx_cont hc_deriv hMcx_nn hcx_bd
  simp only [one_mul] at h1
  have hsq : (∫ q, fullGalWFun N K r U a b q ^ 2 ∂(cylMeas (N : ℝ) P.lo P.hi)) =
      fullGalDxySq hP.lo_pos hP.lo_lt_hi N K r a b U := by
    have h := fullGalWFun_inner_eq hP hN U U a b hb
    rw [fullGalDerivToL2CLM_inner_self] at h
    simpa [sq] using h
  rwa [hsq] at h1

/-- Weighted 1D periodic transport IBP for `wtdFn`:
`|∫ (-c * wtdFn (fullGalWFun U (a+1) 0)) * wtdFn (fullGalWFun U a 0)| ≤ (M_cx / 2) * fullGalWtdDxSq a U`. -/
lemma wtd_transport_top_ibp_le {P : Profile} (hP : P.IsStrip) {N K r : ℕ}
    (hN : 1 ≤ N) (hr : 1 ≤ r) (U : FullGalH P.lo P.hi K r) (a : ℕ)
    {c cx : ℝ × ℝ → ℝ} (hc_per : PerXRaw (N : ℝ) c)
    (hc_cont : ContinuousOn c (univ ×ˢ P.E)) (hcx_cont : ContinuousOn cx (univ ×ˢ P.E))
    (hc_deriv : ∀ y ∈ P.E, ∀ x : ℝ, HasDerivAt (fun t => c (t, y)) (cx (x, y)) x)
    {M_cx : ℝ} (hMcx_nn : 0 ≤ M_cx) (hcx_bd : ∀ q ∈ (univ : Set ℝ) ×ˢ P.E, |cx q| ≤ M_cx) :
    |∫ q, (-c q * wtdFn P (fullGalWFun N K r U (a + 1) 0) q) *
        wtdFn P (fullGalWFun N K r U a 0) q ∂(cylMeas (N : ℝ) P.lo P.hi)| ≤
      (M_cx / 2) * fullGalWtdDxSq hP N K r a U := by
  have hlo := hP.lo_pos
  obtain ⟨Mφ, hMφ⟩ := (isCompact_symE hlo (hi := P.hi)).exists_bound_of_continuousOn hP.φ_smooth.continuous.continuousOn
  set Mw : ℝ := max Mφ 1
  have hMw_nn : 0 ≤ Mw := le_trans zero_le_one (le_max_right _ _)
  have hw_m : Measurable (fun y : ℝ => Real.sign y * P.φ y) := measurable_real_sign_ra.mul hP.φ_smooth.continuous.measurable
  have hw_bd : ∀ y ∈ P.E, |Real.sign y * P.φ y| ≤ Mw := fun y hy => by
    rw [abs_mul]
    have hs1 : |Real.sign y| ≤ 1 := by
      rcases lt_trichotomy y 0 with h | rfl | h
      · simp [Real.sign_of_neg h]
      · simp [Real.sign_zero]
      · simp [Real.sign_of_pos h]
    have hφ1 : |P.φ y| ≤ Mw := by
      have := hMφ y hy; rw [Real.norm_eq_abs] at this; exact this.trans (le_max_left _ _)
    nlinarith [abs_nonneg (P.φ y)]
  have h1 := transport_top_ibp_weighted_le hP hN U a 0 (Nat.zero_le r) hw_m hMw_nn hw_bd
    hc_per hc_cont hcx_cont hc_deriv hMcx_nn hcx_bd
  have hsq : (∫ q, (Real.sign q.2 * P.φ q.2 * fullGalWFun N K r U a 0 q) ^ 2 ∂(cylMeas (N : ℝ) P.lo P.hi)) =
      fullGalWtdDxSq hP N K r a U := by
    have hcyl : cylMeas (N : ℝ) P.lo P.hi = cylMeasure (N : ℝ) P := rfl
    rw [hcyl]
    have heq : (fun q => (Real.sign q.2 * P.φ q.2 * fullGalWFun N K r U a 0 q) ^ 2) =
        fun q => wtdFn P (fullGalSynth N K r (fullGalDxPowCLM N K r a U)) q ^ 2 := funext fun _ => rfl
    rw [heq, ← fullGalWtdDxSq_eq_L2_sq hP hN hr a U]
  rw [hsq] at h1
  exact h1

/-! ### Section 7: Flat-operator `∂_x` commutation and exact horizontal/triangular inner-product bounds -/

/-- Exact commutation of `fullGalFlatOp` with `fullGalDxCLM`. -/
lemma fullGalFlatOp_dx_comm {S : Shear} {c C : ℝ} (hS : GoodShear S c C) {N K r : ℕ}
    (hN : 1 ≤ N) {lam : ℝ} (hlam : 0 < lam) (B : ℝ) (U : FullGalH S.P.lo S.P.hi K r) :
    fullGalFlatOp hS N K r hN hlam B (fullGalDxCLM N K r U) =
      fullGalDxCLM N K r (fullGalFlatOp hS N K r hN hlam B U) := by
  apply Prod.ext
  · change (0 : H1D S.P.lo S.P.hi r) = 0; rfl
  · funext n
    have hn1 : 1 ≤ n.1 := (Finset.mem_Icc.1 n.2).1
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (by omega)
    have hκ : 0 < lam * (n.1 : ℝ) / (N : ℝ) := by positivity
    simp only [fullGalFlatOp, fullGalDxCLM, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.pi_apply,
      ContinuousLinearMap.proj_apply, ContinuousLinearMap.coe_snd',
      graphOpPair_apply]
    apply Prod.ext
    · have hL : ((-((n.1 : ℝ) / (N : ℝ)) • ContinuousLinearMap.fst ℝ (H1D S.P.lo S.P.hi r) (H1D S.P.lo S.P.hi r)) (U.2 n)) =
          (-((n.1 : ℝ) / (N : ℝ))) • (U.2 n).1 := rfl
      have hR : ((((n.1 : ℝ) / (N : ℝ)) • ContinuousLinearMap.snd ℝ (H1D S.P.lo S.P.hi r) (H1D S.P.lo S.P.hi r))
          (-((lam * (n.1 : ℝ) / (N : ℝ)) • graphOpSingle hS r hκ B (U.2 n).2),
           (lam * (n.1 : ℝ) / (N : ℝ)) • graphOpSingle hS r hκ B (U.2 n).1)) =
          ((n.1 : ℝ) / (N : ℝ)) • ((lam * (n.1 : ℝ) / (N : ℝ)) • graphOpSingle hS r hκ B (U.2 n).1) := rfl
      rw [hL, hR, map_smul, neg_smul, smul_neg, neg_neg, smul_comm]
    · dsimp only
      have hL : ((((n.1 : ℝ) / (N : ℝ)) • ContinuousLinearMap.snd ℝ (H1D S.P.lo S.P.hi r) (H1D S.P.lo S.P.hi r)) (U.2 n)) =
          ((n.1 : ℝ) / (N : ℝ)) • (U.2 n).2 := rfl
      have hR : ((-((n.1 : ℝ) / (N : ℝ)) • ContinuousLinearMap.fst ℝ (H1D S.P.lo S.P.hi r) (H1D S.P.lo S.P.hi r))
          (-((lam * (n.1 : ℝ) / (N : ℝ)) • graphOpSingle hS r hκ B (U.2 n).2),
           (lam * (n.1 : ℝ) / (N : ℝ)) • graphOpSingle hS r hκ B (U.2 n).1)) =
          (-((n.1 : ℝ) / (N : ℝ))) • (-((lam * (n.1 : ℝ) / (N : ℝ)) • graphOpSingle hS r hκ B (U.2 n).2)) := rfl
      rw [hL, hR, map_smul, smul_neg, neg_smul, neg_neg, smul_comm]

/-- Iterated commutation of `fullGalFlatOp` with `fullGalDxPowCLM`. -/
lemma fullGalFlatOp_dxPow_comm {S : Shear} {c C : ℝ} (hS : GoodShear S c C) {N K r : ℕ}
    (hN : 1 ≤ N) {lam : ℝ} (hlam : 0 < lam) (B : ℝ) (a : ℕ) (U : FullGalH S.P.lo S.P.hi K r) :
    fullGalFlatOp hS N K r hN hlam B (fullGalDxPowCLM N K r a U) =
      fullGalDxPowCLM N K r a (fullGalFlatOp hS N K r hN hlam B U) := by
  induction a with
  | zero => rfl
  | succ a ih =>
    rw [fullGalDxPowCLM_succ, fullGalDxPowCLM_succ, fullGalFlatOp_dx_comm hS hN hlam B, ih]

/-- **Base vertical order (`b = 0`) flat-operator inner-product bound:**
the `S.UB B` top-order skew term cancels identically, and `gkerConvH1D_L2_zero_le` bounds the
nonlocal term by `M_φ * √(fullGalWtdDxSq a U) * √(fullGalDxySq a 0 U)` (independent of `B, lam, N, K`!). -/
theorem fullGalFlatOp_inner_b0_le {S : Shear} {c C : ℝ} (hS : GoodShear S c C) :
    ∃ M_φ : ℝ, 0 < M_φ ∧
      ∀ {N K r : ℕ} (hN : 1 ≤ N) {lam : ℝ} (hlam : 0 < lam) (B : ℝ)
        (a : ℕ) (U : FullGalH S.P.lo S.P.hi K r),
        |⟪fullGalDerivToL2CLM hS.strip N K r a 0 (fullGalFlatOp hS N K r hN hlam B U),
            fullL2ParsevalM S.P N K (fullGalDerivToL2CLM hS.strip N K r a 0 U)⟫| ≤
          M_φ * √(fullGalWtdDxSq hS.strip N K r a U) * √(fullGalDxySq hS.strip.lo_pos hS.strip.lo_lt_hi N K r a 0 U) := by
  have hP := hS.strip
  have hlo := hP.lo_pos
  have hlt := hP.lo_lt_hi
  obtain ⟨M0, hM0⟩ := (isCompact_symE hlo (hi := S.P.hi)).exists_bound_of_continuousOn hP.φ_smooth.continuous.continuousOn
  set M_φ : ℝ := max M0 1
  have hMφ_pos : 0 < M_φ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hφ_bd : ∀ y ∈ S.P.E, |S.P.φ y| ≤ M_φ := fun y hy => by
    have := hM0 y hy; rw [Real.norm_eq_abs] at this; exact this.trans (le_max_left _ _)
  refine ⟨M_φ, hMφ_pos, fun {N K r} hN {lam} hlam B a U => ?_⟩
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  have hpiN_nn : 0 ≤ π * (N : ℝ) := by positivity
  set V := fullGalDxPowCLM N K r a U
  have hcomm : fullGalDxPowCLM N K r a (fullGalFlatOp hS N K r hN hlam B U) =
      fullGalFlatOp hS N K r hN hlam B V := (fullGalFlatOp_dxPow_comm hS hN hlam B a U).symm
  rw [fullGalDerivToL2CLM_inner_eq, hcomm]
  have h0_zero : (fullGalFlatOp hS N K r hN hlam B U).1 = 0 := rfl
  rw [h0_zero, map_zero, inner_zero_left, mul_zero, ite_self, zero_add]
  have hp_cd := profileP_contDiff hP
  have hp_z := profileP_zero_outside hP
  -- Mode-by-mode bound: the `S.UB B` skew term cancels identically!
  have hmode_le : ∀ n : {n : ℕ // n ∈ Finset.Icc 1 K},
      |⟪H1D.derivL2CLM hlo hlt r 0 ((fullGalFlatOp hS N K r hN hlam B V).2 n).1,
          H1D.derivL2CLM hlo hlt r 0 (V.2 n).1⟫ +
       ⟪H1D.derivL2CLM hlo hlt r 0 ((fullGalFlatOp hS N K r hN hlam B V).2 n).2,
          H1D.derivL2CLM hlo hlt r 0 (V.2 n).2⟫| ≤
        M_φ * (‖wtdH1DCLM hP r (V.2 n).2‖ * ‖H1D.derivL2CLM hlo hlt r 0 (V.2 n).1‖ +
          ‖wtdH1DCLM hP r (V.2 n).1‖ * ‖H1D.derivL2CLM hlo hlt r 0 (V.2 n).2‖) := by
    intro n
    have hn1 : 1 ≤ n.1 := (Finset.mem_Icc.1 n.2).1
    set κ : ℝ := lam * (n.1 : ℝ) / (N : ℝ)
    have hκ : 0 < κ := by positivity
    set u₁ := (V.2 n).1
    set u₂ := (V.2 n).2
    have hpair : (fullGalFlatOp hS N K r hN hlam B V).2 n =
        (-(κ • graphOpSingle hS r hκ B u₂), κ • graphOpSingle hS r hκ B u₁) :=
      graphOpPair_apply hS r hκ B (V.2 n)
    rw [hpair]
    dsimp only
    have hmul_sym : ⟪H1D.derivL2CLM hlo hlt r 0 (H1D.mulSmoothCLM hlo hlt r (S.UB B) (stripUB_contDiff hS B) u₂),
        H1D.derivL2CLM hlo hlt r 0 u₁⟫ =
        ⟪H1D.derivL2CLM hlo hlt r 0 (H1D.mulSmoothCLM hlo hlt r (S.UB B) (stripUB_contDiff hS B) u₁),
        H1D.derivL2CLM hlo hlt r 0 u₂⟫ := by
      rw [L2.inner_def, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [H1D.derivL2CLM_coeFn hlo hlt r 0 (Nat.zero_le r) (H1D.mulSmoothCLM hlo hlt r (S.UB B) (stripUB_contDiff hS B) u₂),
        H1D.derivL2CLM_coeFn hlo hlt r 0 (Nat.zero_le r) (H1D.mulSmoothCLM hlo hlt r (S.UB B) (stripUB_contDiff hS B) u₁),
        H1D.derivL2CLM_coeFn hlo hlt r 0 (Nat.zero_le r) u₁,
        H1D.derivL2CLM_coeFn hlo hlt r 0 (Nat.zero_le r) u₂,
        (H1D.mulSmoothCLM_derivRep hlo hlt r (S.UB B) (stripUB_contDiff hS B) u₂ 0 (Nat.zero_le r)).1,
        (H1D.mulSmoothCLM_derivRep hlo hlt r (S.UB B) (stripUB_contDiff hS B) u₁ 0 (Nat.zero_le r)).1]
        with y h1 h2 h3 h4 hm2 hm1
      simp only [RCLike.inner_apply, conj_trivial]
      rw [h1, h2, h3, h4, hm2, hm1]
      simp only [zero_add, Finset.range_one, Finset.sum_singleton, Nat.choose_self, Nat.sub_self,
        iteratedDeriv_zero, Nat.cast_one, one_mul]
      ring
    have hgs : ∀ u : H1D S.P.lo S.P.hi r,
        graphOpSingle hS r hκ B u =
          H1D.mulSmoothCLM hlo hlt r (S.UB B) (stripUB_contDiff hS B) u -
          gkerConvH1D hlo hlt r hκ S.P.p hp_cd u := fun _ => rfl
    rw [hgs u₂, hgs u₁, smul_sub, smul_sub, neg_sub, map_sub, map_sub, map_smul, map_smul,
      map_smul, map_smul, inner_sub_left, inner_sub_left, inner_smul_left, inner_smul_left,
      inner_smul_left, inner_smul_left, hmul_sym]
    simp only [conj_trivial]
    have hcancel :
        (κ * ⟪H1D.derivL2CLM hlo hlt r 0 (gkerConvH1D hlo hlt r hκ S.P.p hp_cd u₂), H1D.derivL2CLM hlo hlt r 0 u₁⟫ -
          κ * ⟪H1D.derivL2CLM hlo hlt r 0 (H1D.mulSmoothCLM hlo hlt r (S.UB B) (stripUB_contDiff hS B) u₁), H1D.derivL2CLM hlo hlt r 0 u₂⟫) +
        (κ * ⟪H1D.derivL2CLM hlo hlt r 0 (H1D.mulSmoothCLM hlo hlt r (S.UB B) (stripUB_contDiff hS B) u₁), H1D.derivL2CLM hlo hlt r 0 u₂⟫ -
          κ * ⟪H1D.derivL2CLM hlo hlt r 0 (gkerConvH1D hlo hlt r hκ S.P.p hp_cd u₁), H1D.derivL2CLM hlo hlt r 0 u₂⟫) =
        ⟪κ • H1D.derivL2CLM hlo hlt r 0 (gkerConvH1D hlo hlt r hκ S.P.p hp_cd u₂), H1D.derivL2CLM hlo hlt r 0 u₁⟫ -
        ⟪κ • H1D.derivL2CLM hlo hlt r 0 (gkerConvH1D hlo hlt r hκ S.P.p hp_cd u₁), H1D.derivL2CLM hlo hlt r 0 u₂⟫ := by
      rw [inner_smul_left, inner_smul_left]; simp only [conj_trivial]; ring
    rw [hcancel]
    have hp_wtd : ∀ u : H1D S.P.lo S.P.hi r,
        ‖H1D.derivL2CLM hlo hlt r 0 (H1D.mulSmoothCLM hlo hlt r S.P.p hp_cd u)‖ ≤
          M_φ * ‖wtdH1DCLM hP r u‖ := fun u => by
      have hsq : ‖H1D.derivL2CLM hlo hlt r 0 (H1D.mulSmoothCLM hlo hlt r S.P.p hp_cd u)‖ ^ 2 ≤
          (M_φ * ‖wtdH1DCLM hP r u‖) ^ 2 := by
        rw [mul_pow, L2E_norm_sq_eq_symE hlo, L2E_norm_sq_eq_symE hlo, ← integral_const_mul]
        refine integral_mono_ae ((Lp.memLp _).integrable_sq) (((Lp.memLp _).integrable_sq).const_mul _) ?_
        filter_upwards [ae_restrict_mem (measurableSet_symE hlo),
          H1D.derivL2CLM_coeFn hlo hlt r 0 (Nat.zero_le r) (H1D.mulSmoothCLM hlo hlt r S.P.p hp_cd u),
          (H1D.mulSmoothCLM_derivRep hlo hlt r S.P.p hp_cd u 0 (Nat.zero_le r)).1,
          wtdH1DCLM_coeFn hP r u] with y hy h1 hm hw
        rw [h1, hm, hw]
        simp only [zero_add, Finset.range_one, Finset.sum_singleton, Nat.choose_self, Nat.sub_self,
          iteratedDeriv_zero, Nat.cast_one, one_mul, Profile.p]
        have hrew : (Real.sign y * S.P.φ y ^ 2 * H1D.derivRep S.P.lo S.P.hi r u 0 y) ^ 2 =
            S.P.φ y ^ 2 * (Real.sign y * S.P.φ y * H1D.derivRep S.P.lo S.P.hi r u 0 y) ^ 2 := by ring
        rw [hrew]
        have hφ2 : S.P.φ y ^ 2 ≤ M_φ ^ 2 := by
          rw [← sq_abs (S.P.φ y)]
          exact pow_le_pow_left₀ (abs_nonneg _) (hφ_bd y hy) 2
        exact mul_le_mul_of_nonneg_right hφ2 (sq_nonneg _)
      nlinarith [norm_nonneg (H1D.derivL2CLM hlo hlt r 0 (H1D.mulSmoothCLM hlo hlt r S.P.p hp_cd u)),
        mul_nonneg hMφ_pos.le (norm_nonneg (wtdH1DCLM hP r u))]
    have hb2 : ‖κ • H1D.derivL2CLM hlo hlt r 0 (gkerConvH1D hlo hlt r hκ S.P.p hp_cd u₂)‖ ≤ M_φ * ‖wtdH1DCLM hP r u₂‖ :=
      (gkerConvH1D_L2_zero_le hlo hlt r hκ S.P.p hp_cd hp_z u₂).trans (hp_wtd u₂)
    have hb1 : ‖κ • H1D.derivL2CLM hlo hlt r 0 (gkerConvH1D hlo hlt r hκ S.P.p hp_cd u₁)‖ ≤ M_φ * ‖wtdH1DCLM hP r u₁‖ :=
      (gkerConvH1D_L2_zero_le hlo hlt r hκ S.P.p hp_cd hp_z u₁).trans (hp_wtd u₁)
    calc |⟪κ • H1D.derivL2CLM hlo hlt r 0 (gkerConvH1D hlo hlt r hκ S.P.p hp_cd u₂), H1D.derivL2CLM hlo hlt r 0 u₁⟫ -
          ⟪κ • H1D.derivL2CLM hlo hlt r 0 (gkerConvH1D hlo hlt r hκ S.P.p hp_cd u₁), H1D.derivL2CLM hlo hlt r 0 u₂⟫|
        ≤ |⟪κ • H1D.derivL2CLM hlo hlt r 0 (gkerConvH1D hlo hlt r hκ S.P.p hp_cd u₂), H1D.derivL2CLM hlo hlt r 0 u₁⟫| +
          |⟪κ • H1D.derivL2CLM hlo hlt r 0 (gkerConvH1D hlo hlt r hκ S.P.p hp_cd u₁), H1D.derivL2CLM hlo hlt r 0 u₂⟫| :=
          abs_sub _ _
      _ ≤ ‖κ • H1D.derivL2CLM hlo hlt r 0 (gkerConvH1D hlo hlt r hκ S.P.p hp_cd u₂)‖ * ‖H1D.derivL2CLM hlo hlt r 0 u₁‖ +
          ‖κ • H1D.derivL2CLM hlo hlt r 0 (gkerConvH1D hlo hlt r hκ S.P.p hp_cd u₁)‖ * ‖H1D.derivL2CLM hlo hlt r 0 u₂‖ :=
          add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
      _ ≤ M_φ * ‖wtdH1DCLM hP r u₂‖ * ‖H1D.derivL2CLM hlo hlt r 0 u₁‖ +
          M_φ * ‖wtdH1DCLM hP r u₁‖ * ‖H1D.derivL2CLM hlo hlt r 0 u₂‖ :=
          add_le_add (mul_le_mul_of_nonneg_right hb2 (norm_nonneg _)) (mul_le_mul_of_nonneg_right hb1 (norm_nonneg _))
      _ = M_φ * (‖wtdH1DCLM hP r u₂‖ * ‖H1D.derivL2CLM hlo hlt r 0 u₁‖ +
          ‖wtdH1DCLM hP r u₁‖ * ‖H1D.derivL2CLM hlo hlt r 0 u₂‖) := by ring
  -- Sum over modes `n ∈ Icc 1 K` using Cauchy–Schwarz!
  have hsum_cs : (∑ n : {n : ℕ // n ∈ Finset.Icc 1 K},
        (‖wtdH1DCLM hP r (V.2 n).2‖ * ‖H1D.derivL2CLM hlo hlt r 0 (V.2 n).1‖ +
         ‖wtdH1DCLM hP r (V.2 n).1‖ * ‖H1D.derivL2CLM hlo hlt r 0 (V.2 n).2‖)) ^ 2 ≤
      (∑ n : {n : ℕ // n ∈ Finset.Icc 1 K}, (‖wtdH1DCLM hP r (V.2 n).1‖ ^ 2 + ‖wtdH1DCLM hP r (V.2 n).2‖ ^ 2)) *
      (∑ n : {n : ℕ // n ∈ Finset.Icc 1 K}, (‖H1D.derivL2CLM hlo hlt r 0 (V.2 n).1‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt r 0 (V.2 n).2‖ ^ 2)) := by
    let s1 : {n : ℕ // n ∈ Finset.Icc 1 K} × Fin 2 → ℝ := fun p =>
      if p.2 = 0 then ‖wtdH1DCLM hP r (V.2 p.1).2‖ else ‖wtdH1DCLM hP r (V.2 p.1).1‖
    let s2 : {n : ℕ // n ∈ Finset.Icc 1 K} × Fin 2 → ℝ := fun p =>
      if p.2 = 0 then ‖H1D.derivL2CLM hlo hlt r 0 (V.2 p.1).1‖ else ‖H1D.derivL2CLM hlo hlt r 0 (V.2 p.1).2‖
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ({n : ℕ // n ∈ Finset.Icc 1 K} × Fin 2)) s1 s2
    have hL : (∑ p : {n : ℕ // n ∈ Finset.Icc 1 K} × Fin 2, s1 p * s2 p) =
        ∑ n : {n : ℕ // n ∈ Finset.Icc 1 K},
          (‖wtdH1DCLM hP r (V.2 n).2‖ * ‖H1D.derivL2CLM hlo hlt r 0 (V.2 n).1‖ +
           ‖wtdH1DCLM hP r (V.2 n).1‖ * ‖H1D.derivL2CLM hlo hlt r 0 (V.2 n).2‖) := by
      rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun n _ => by simp [s1, s2, Fin.sum_univ_two]
    have hR1 : (∑ p : {n : ℕ // n ∈ Finset.Icc 1 K} × Fin 2, s1 p ^ 2) =
        ∑ n : {n : ℕ // n ∈ Finset.Icc 1 K}, (‖wtdH1DCLM hP r (V.2 n).1‖ ^ 2 + ‖wtdH1DCLM hP r (V.2 n).2‖ ^ 2) := by
      rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun n _ => by simp [s1, Fin.sum_univ_two, add_comm]
    have hR2 : (∑ p : {n : ℕ // n ∈ Finset.Icc 1 K} × Fin 2, s2 p ^ 2) =
        ∑ n : {n : ℕ // n ∈ Finset.Icc 1 K}, (‖H1D.derivL2CLM hlo hlt r 0 (V.2 n).1‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt r 0 (V.2 n).2‖ ^ 2) := by
      rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun n _ => by simp [s2, Fin.sum_univ_two]
    rw [hL, hR1, hR2] at hcs; exact hcs
  have hsum_wtd_le : π * (N : ℝ) * (∑ n : {n : ℕ // n ∈ Finset.Icc 1 K},
        (‖wtdH1DCLM hP r (V.2 n).1‖ ^ 2 + ‖wtdH1DCLM hP r (V.2 n).2‖ ^ 2)) ≤
      fullGalWtdDxSq hP N K r a U := by
    unfold fullGalWtdDxSq
    have h0_nn : 0 ≤ if a = 0 then 2 * π * (N : ℝ) * ‖wtdH1DCLM hP r U.1‖ ^ 2 else 0 := by split_ifs <;> positivity
    have hmode_sq : ∀ n : {n : ℕ // n ∈ Finset.Icc 1 K},
        ‖wtdH1DCLM hP r (V.2 n).1‖ ^ 2 + ‖wtdH1DCLM hP r (V.2 n).2‖ ^ 2 =
          ((n.1 : ℝ) / (N : ℝ)) ^ (2 * a) * (‖wtdH1DCLM hP r (U.2 n).1‖ ^ 2 + ‖wtdH1DCLM hP r (U.2 n).2‖ ^ 2) := fun n =>
      fullGalDxPowCLM_mode_wtd_norm_sq hP N K r a U n
    simp_rw [hmode_sq]; linarith
  have hsum_dxy_le : π * (N : ℝ) * (∑ n : {n : ℕ // n ∈ Finset.Icc 1 K},
        (‖H1D.derivL2CLM hlo hlt r 0 (V.2 n).1‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt r 0 (V.2 n).2‖ ^ 2)) ≤
      fullGalDxySq hlo hlt N K r a 0 U := by
    unfold fullGalDxySq
    have h0_nn : 0 ≤ if a = 0 then 2 * π * (N : ℝ) * ‖H1D.derivL2CLM hlo hlt r 0 U.1‖ ^ 2 else 0 := by split_ifs <;> positivity
    have hmode_sq : ∀ n : {n : ℕ // n ∈ Finset.Icc 1 K},
        ‖H1D.derivL2CLM hlo hlt r 0 (V.2 n).1‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt r 0 (V.2 n).2‖ ^ 2 =
          ((n.1 : ℝ) / (N : ℝ)) ^ (2 * a) * (‖H1D.derivL2CLM hlo hlt r 0 (U.2 n).1‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt r 0 (U.2 n).2‖ ^ 2) := fun n =>
      fullGalDxPowCLM_mode_deriv_norm_sq hlo hlt N K r a 0 U n
    simp_rw [hmode_sq]; linarith
  have hS_nn : 0 ≤ ∑ n : {n : ℕ // n ∈ Finset.Icc 1 K},
      (‖wtdH1DCLM hP r (V.2 n).2‖ * ‖H1D.derivL2CLM hlo hlt r 0 (V.2 n).1‖ +
       ‖wtdH1DCLM hP r (V.2 n).1‖ * ‖H1D.derivL2CLM hlo hlt r 0 (V.2 n).2‖) :=
    Finset.sum_nonneg fun _ _ => by positivity
  have hpi_cs : π * (N : ℝ) * (∑ n : {n : ℕ // n ∈ Finset.Icc 1 K},
        (‖wtdH1DCLM hP r (V.2 n).2‖ * ‖H1D.derivL2CLM hlo hlt r 0 (V.2 n).1‖ +
         ‖wtdH1DCLM hP r (V.2 n).1‖ * ‖H1D.derivL2CLM hlo hlt r 0 (V.2 n).2‖)) ≤
      √(fullGalWtdDxSq hP N K r a U) * √(fullGalDxySq hlo hlt N K r a 0 U) := by
    have hsq : (π * (N : ℝ) * ∑ n : {n : ℕ // n ∈ Finset.Icc 1 K},
          (‖wtdH1DCLM hP r (V.2 n).2‖ * ‖H1D.derivL2CLM hlo hlt r 0 (V.2 n).1‖ +
           ‖wtdH1DCLM hP r (V.2 n).1‖ * ‖H1D.derivL2CLM hlo hlt r 0 (V.2 n).2‖)) ^ 2 ≤
        (√(fullGalWtdDxSq hP N K r a U) * √(fullGalDxySq hlo hlt N K r a 0 U)) ^ 2 := by
      rw [mul_pow (π * (N : ℝ)), mul_pow (√(fullGalWtdDxSq hP N K r a U)),
        Real.sq_sqrt (fullGalWtdDxSq_nonneg hP N K r a U),
        Real.sq_sqrt (fullGalDxySq_nonneg hlo hlt N K r a 0 U)]
      calc (π * (N : ℝ)) ^ 2 * (∑ n : {n : ℕ // n ∈ Finset.Icc 1 K}, _) ^ 2
          ≤ (π * (N : ℝ)) ^ 2 * ((∑ n : {n : ℕ // n ∈ Finset.Icc 1 K}, (‖wtdH1DCLM hP r (V.2 n).1‖ ^ 2 + ‖wtdH1DCLM hP r (V.2 n).2‖ ^ 2)) *
              (∑ n : {n : ℕ // n ∈ Finset.Icc 1 K}, (‖H1D.derivL2CLM hlo hlt r 0 (V.2 n).1‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt r 0 (V.2 n).2‖ ^ 2))) :=
            mul_le_mul_of_nonneg_left hsum_cs (sq_nonneg _)
        _ = (π * (N : ℝ) * ∑ n : {n : ℕ // n ∈ Finset.Icc 1 K}, (‖wtdH1DCLM hP r (V.2 n).1‖ ^ 2 + ‖wtdH1DCLM hP r (V.2 n).2‖ ^ 2)) *
            (π * (N : ℝ) * ∑ n : {n : ℕ // n ∈ Finset.Icc 1 K}, (‖H1D.derivL2CLM hlo hlt r 0 (V.2 n).1‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt r 0 (V.2 n).2‖ ^ 2)) := by ring
        _ ≤ fullGalWtdDxSq hP N K r a U * fullGalDxySq hlo hlt N K r a 0 U :=
            mul_le_mul hsum_wtd_le hsum_dxy_le
              (mul_nonneg hpiN_nn (Finset.sum_nonneg fun _ _ => by positivity))
              (fullGalWtdDxSq_nonneg hP N K r a U)
    have hR_nn : 0 ≤ √(fullGalWtdDxSq hP N K r a U) * √(fullGalDxySq hlo hlt N K r a 0 U) := by positivity
    nlinarith [mul_nonneg hpiN_nn hS_nn]
  calc |π * (N : ℝ) * ∑ n : {n : ℕ // n ∈ Finset.Icc 1 K}, _|
      = π * (N : ℝ) * |∑ n : {n : ℕ // n ∈ Finset.Icc 1 K}, _| := by rw [abs_mul, abs_of_nonneg hpiN_nn]
    _ ≤ π * (N : ℝ) * ∑ n : {n : ℕ // n ∈ Finset.Icc 1 K}, |_ + _| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hpiN_nn
    _ ≤ π * (N : ℝ) * ∑ n : {n : ℕ // n ∈ Finset.Icc 1 K},
          (M_φ * (‖wtdH1DCLM hP r (V.2 n).2‖ * ‖H1D.derivL2CLM hlo hlt r 0 (V.2 n).1‖ +
            ‖wtdH1DCLM hP r (V.2 n).1‖ * ‖H1D.derivL2CLM hlo hlt r 0 (V.2 n).2‖)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ => hmode_le n) hpiN_nn
    _ = M_φ * (π * (N : ℝ) * ∑ n : {n : ℕ // n ∈ Finset.Icc 1 K},
          (‖wtdH1DCLM hP r (V.2 n).2‖ * ‖H1D.derivL2CLM hlo hlt r 0 (V.2 n).1‖ +
            ‖wtdH1DCLM hP r (V.2 n).1‖ * ‖H1D.derivL2CLM hlo hlt r 0 (V.2 n).2‖)) := by
        rw [← Finset.mul_sum]; ring
    _ ≤ M_φ * (√(fullGalWtdDxSq hP N K r a U) * √(fullGalDxySq hlo hlt N K r a 0 U)) :=
        mul_le_mul_of_nonneg_left hpi_cs hMφ_pos.le
    _ = M_φ * √(fullGalWtdDxSq hP N K r a U) * √(fullGalDxySq hlo hlt N K r a 0 U) := by ring

/-- **Triangular vertical-order (`1 ≤ b ≤ r`, `a + b ≤ i`) flat-operator inner-product bound:**
the top `k = b` `S.UB B` skew term cancels identically, and both lower-order `S.UB B` Leibniz terms
and `gkerConvH1D_triangular` drop the vertical derivative order from `b` to `≤ b - 1` while shifting
horizontal order from `a` to `a + 1` (`(a + 1) + (b - 1) = a + b ≤ i`), yielding
`|⟪derivToL2 a b (fullGalFlatOp B U), M (derivToL2 a b U)⟫| ≤ C_flat * (1 + |B|) * lam * √(fullGalHmJSq i (b - 1) U) * √(fullGalDxySq a b U)`! -/
theorem fullGalFlatOp_inner_triangular_le {S : Shear} {c C : ℝ} (hS : GoodShear S c C) (r : ℕ) :
    ∃ C_flat : ℝ, 0 < C_flat ∧
      ∀ {N K i : ℕ} (hN : 1 ≤ N), i ≤ r → ∀ {lam : ℝ} (hlam : 0 < lam) (B : ℝ)
        (a b : ℕ), 1 ≤ b → a + b ≤ i → ∀ (U : FullGalH S.P.lo S.P.hi K r),
        |⟪fullGalDerivToL2CLM hS.strip N K r a b (fullGalFlatOp hS N K r hN hlam B U),
            fullL2ParsevalM S.P N K (fullGalDerivToL2CLM hS.strip N K r a b U)⟫| ≤
          C_flat * (1 + |B|) * lam *
            √(fullGalHmJSq hS.strip.lo_pos hS.strip.lo_lt_hi N K r i (b - 1) U) *
            √(fullGalDxySq hS.strip.lo_pos hS.strip.lo_lt_hi N K r a b U) := by
  have hP := hS.strip
  have hlo := hP.lo_pos
  have hlt := hP.lo_lt_hi
  have hp_cd := profileP_contDiff hP
  have hp_z := profileP_zero_outside hP
  have hU_cd : ContDiff ℝ ∞ S.U := by rw [hS.hU]; exact stripU_contDiff hP
  -- Uniform `C^r` bounds on `S.U`, `id`, and `S.P.p` on `S.P.E`
  have hbd_smooth : ∀ (f : ℝ → ℝ), ContDiff ℝ ∞ f →
      ∃ M : ℝ, 0 < M ∧ ∀ d ≤ r, ∀ y ∈ S.P.E, |iteratedDeriv d f y| ≤ M := fun f hf => by
    have hstep : ∀ d : ℕ, ∃ Md : ℝ, 0 < Md ∧ ∀ y ∈ S.P.E, |iteratedDeriv d f y| ≤ Md := fun d => by
      obtain ⟨M, hM⟩ := (isCompact_symE hlo (hi := S.P.hi)).exists_bound_of_continuousOn
        (contDiff_infty_iteratedDeriv_1d hf d).continuous.continuousOn
      exact ⟨max M 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun y hy => by
        have := hM y hy; rw [Real.norm_eq_abs] at this; exact this.trans (le_max_left _ _)⟩
    let Mf : ℕ → ℝ := fun d => (hstep d).choose
    refine ⟨(∑ d ∈ Finset.range (r + 1), Mf d) + 1, by
      have : 0 ≤ ∑ d ∈ Finset.range (r + 1), Mf d := Finset.sum_nonneg fun d _ => (hstep d).choose_spec.1.le
      linarith, fun d hd y hy => ?_⟩
    have hle1 : |iteratedDeriv d f y| ≤ Mf d := (hstep d).choose_spec.2 y hy
    have hle2 : Mf d ≤ ∑ k ∈ Finset.range (r + 1), Mf k :=
      Finset.single_le_sum (fun k _ => (hstep k).choose_spec.1.le) (Finset.mem_range.2 (Nat.lt_succ_of_le hd))
    linarith
  obtain ⟨MU, hMU_pos, hMU⟩ := hbd_smooth S.U hU_cd
  obtain ⟨Mid, hMid_pos, hMid⟩ := hbd_smooth id contDiff_id
  obtain ⟨Mp, hMp_pos, hMp⟩ := hbd_smooth S.P.p hp_cd
  set M_UB : ℝ := MU + Mid
  have hMUB_pos : 0 < M_UB := by positivity
  have hUB_bd : ∀ B : ℝ, ∀ d ≤ r, ∀ y ∈ S.P.E, |iteratedDeriv d (S.UB B) y| ≤ M_UB * (1 + |B|) := fun B d hd y hy => by
    have hrew : S.UB B = S.U + fun t => B * id t := funext fun _ => rfl
    have hle_inf : ((d : ℕ) : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) := WithTop.coe_le_coe.2 le_top
    rw [hrew, iteratedDeriv_add (hU_cd.contDiffAt.of_le hle_inf) ((contDiff_const.mul contDiff_id).contDiffAt.of_le hle_inf),
      iteratedDeriv_const_mul_field]
    calc |iteratedDeriv d S.U y + B * iteratedDeriv d id y|
        ≤ |iteratedDeriv d S.U y| + |B| * |iteratedDeriv d id y| := by
          simpa [abs_mul] using abs_add_le (iteratedDeriv d S.U y) (B * iteratedDeriv d id y)
      _ ≤ MU + |B| * Mid := add_le_add (hMU d hd y hy) (mul_le_mul_of_nonneg_left (hMid d hd y hy) (abs_nonneg _))
      _ ≤ (MU + Mid) * (1 + |B|) := by nlinarith [abs_nonneg B, hMU_pos, hMid_pos]
  set C_bin : ℝ := (2 : ℝ) ^ r * (M_UB + Mp) * √(r + 1)
  have hCbin_pos : 0 < C_bin := by positivity
  refine ⟨C_bin, hCbin_pos, fun {N K i} hN hi {lam} hlam B a b hb1 hab U => ?_⟩
  have hb_le : b ≤ r := by omega
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  have hpiN_nn : 0 ≤ π * (N : ℝ) := by positivity
  set V := fullGalDxPowCLM N K r a U
  have hcomm : fullGalDxPowCLM N K r a (fullGalFlatOp hS N K r hN hlam B U) =
      fullGalFlatOp hS N K r hN hlam B V := (fullGalFlatOp_dxPow_comm hS hN hlam B a U).symm
  rw [fullGalDerivToL2CLM_inner_eq, hcomm]
  have h0_zero : (fullGalFlatOp hS N K r hN hlam B U).1 = 0 := rfl
  rw [h0_zero, map_zero, inner_zero_left, mul_zero, ite_self, zero_add]
  -- Helper: lower-order `H^b` remainder of `mulSmoothCLM (S.UB B) u` after subtracting `(S.UB B) * derivL2 b u`
  have hUB_rem : ∀ (u : H1D S.P.lo S.P.hi r),
      ∃ R : L2E S.P.lo S.P.hi,
        ((H1D.derivL2CLM hlo hlt r b (H1D.mulSmoothCLM hlo hlt r (S.UB B) (stripUB_contDiff hS B) u) : L2E S.P.lo S.P.hi) : ℝ → ℝ) =ᵐ[volume.restrict (symE S.P.lo S.P.hi)]
          (fun y => S.UB B y * ((H1D.derivL2CLM hlo hlt r b u : L2E S.P.lo S.P.hi) : ℝ → ℝ) y + (R : ℝ → ℝ) y) ∧
        ‖R‖ ≤ (2 : ℝ) ^ r * M_UB * (1 + |B|) * ∑ k ∈ Finset.range b, ‖H1D.derivL2CLM hlo hlt r k u‖ := by
    intro u
    let term : ℕ → L2E S.P.lo S.P.hi := fun k =>
      (b.choose k : ℝ) • mulL2CLM hlo (iteratedDeriv (b - k) (S.UB B))
        (contDiff_infty_iteratedDeriv_1d (stripUB_contDiff hS B) (b - k)).continuous.continuousOn
        (H1D.derivL2CLM hlo hlt r k u)
    set R : L2E S.P.lo S.P.hi := ∑ k ∈ Finset.range b, term k
    have hsum_ae : ∀ (s : Finset ℕ) (f : ℕ → L2E S.P.lo S.P.hi),
        ((∑ k ∈ s, f k : L2E S.P.lo S.P.hi) : ℝ → ℝ) =ᵐ[volume.restrict (symE S.P.lo S.P.hi)]
          fun y => ∑ k ∈ s, (f k : ℝ → ℝ) y := by
      intro s f
      induction s using Finset.induction_on with
      | empty =>
        filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict (symE S.P.lo S.P.hi))] with y hy
        rw [Finset.sum_empty, Finset.sum_empty]; exact hy
      | @insert k s hk ih =>
        filter_upwards [Lp.coeFn_add (f k) (∑ m ∈ s, f m), ih] with y hadd hih
        rw [Finset.sum_insert hk, hadd, Pi.add_apply, hih, Finset.sum_insert hk]
    have hterm_ae : ∀ k ∈ Finset.range b,
        ((term k : L2E S.P.lo S.P.hi) : ℝ → ℝ) =ᵐ[volume.restrict (symE S.P.lo S.P.hi)]
          fun y => (b.choose k : ℝ) * iteratedDeriv (b - k) (S.UB B) y * H1D.derivRep S.P.lo S.P.hi r u k y := fun k hk => by
      have hk_le : k ≤ r := by rw [Finset.mem_range] at hk; omega
      filter_upwards [Lp.coeFn_smul (b.choose k : ℝ)
          (mulL2CLM hlo (iteratedDeriv (b - k) (S.UB B))
            (contDiff_infty_iteratedDeriv_1d (stripUB_contDiff hS B) (b - k)).continuous.continuousOn
            (H1D.derivL2CLM hlo hlt r k u)),
        mulL2CLM_coeFn hlo (iteratedDeriv (b - k) (S.UB B)) _ (H1D.derivL2CLM hlo hlt r k u),
        H1D.derivL2CLM_coeFn hlo hlt r k hk_le u] with y h1 h2 h3
      rw [h1, Pi.smul_apply, smul_eq_mul, h2, h3]; ring
    refine ⟨R, ?_, ?_⟩
    · filter_upwards [H1D.derivL2CLM_coeFn hlo hlt r b hb_le (H1D.mulSmoothCLM hlo hlt r (S.UB B) (stripUB_contDiff hS B) u),
        (H1D.mulSmoothCLM_derivRep hlo hlt r (S.UB B) (stripUB_contDiff hS B) u b hb_le).1,
        H1D.derivL2CLM_coeFn hlo hlt r b hb_le u,
        hsum_ae (Finset.range b) term,
        (ae_ball_iff (Finset.countable_toSet (Finset.range b))).2 hterm_ae] with y h1 hm hu hR ht
      rw [h1, hm, hu, hR, Finset.sum_range_succ, Nat.choose_self, Nat.sub_self, iteratedDeriv_zero,
        Nat.cast_one, one_mul, add_comm]
      refine congrArg (fun z : ℝ => S.UB B y * H1D.derivRep S.P.lo S.P.hi r u b y + z)
        (Finset.sum_congr rfl fun k hk => (ht k hk).symm)
    · calc ‖R‖ ≤ ∑ k ∈ Finset.range b, ‖term k‖ := norm_sum_le _ _
        _ ≤ ∑ k ∈ Finset.range b, ((b.choose k : ℝ) * (M_UB * (1 + |B|)) * ‖H1D.derivL2CLM hlo hlt r k u‖) := by
            refine Finset.sum_le_sum fun k hk => ?_
            have hbk : b - k ≤ r := by omega
            let hc : ContinuousOn (iteratedDeriv (b - k) (S.UB B)) (symE S.P.lo S.P.hi) :=
              (contDiff_infty_iteratedDeriv_1d (stripUB_contDiff hS B) (b - k)).continuous.continuousOn
            let vL2 : L2E S.P.lo S.P.hi := mulL2CLM hlo (iteratedDeriv (b - k) (S.UB B)) hc (H1D.derivL2CLM hlo hlt r k u)
            change ‖(b.choose k : ℝ) • vL2‖ ≤ _
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
            have hml : ‖vL2‖ ≤ M_UB * (1 + |B|) * ‖H1D.derivL2CLM hlo hlt r k u‖ := by
              have hsq : ‖vL2‖ ^ 2 ≤ (M_UB * (1 + |B|) * ‖H1D.derivL2CLM hlo hlt r k u‖) ^ 2 := by
                rw [mul_pow, L2E_norm_sq_eq_symE hlo, L2E_norm_sq_eq_symE hlo, ← integral_const_mul]
                refine integral_mono_ae (Lp.memLp vL2).integrable_sq
                  ((Lp.memLp (H1D.derivL2CLM hlo hlt r k u)).integrable_sq.const_mul _) ?_
                filter_upwards [ae_restrict_mem (measurableSet_symE hlo),
                  mulL2CLM_coeFn hlo (iteratedDeriv (b - k) (S.UB B)) hc (H1D.derivL2CLM hlo hlt r k u)] with y hy hm
                rw [hm, mul_pow]
                have hbd := hUB_bd B (b - k) hbk y hy
                have hsq_bd : iteratedDeriv (b - k) (S.UB B) y ^ 2 ≤ (M_UB * (1 + |B|)) ^ 2 := by
                  rw [← sq_abs]
                  exact pow_le_pow_left₀ (abs_nonneg _) hbd 2
                exact mul_le_mul_of_nonneg_right hsq_bd (sq_nonneg _)
              nlinarith [norm_nonneg vL2,
                mul_nonneg (mul_nonneg hMUB_pos.le (by positivity : 0 ≤ 1 + |B|)) (norm_nonneg (H1D.derivL2CLM hlo hlt r k u))]
            calc (b.choose k : ℝ) * ‖vL2‖
                ≤ (b.choose k : ℝ) * (M_UB * (1 + |B|) * ‖H1D.derivL2CLM hlo hlt r k u‖) :=
                  mul_le_mul_of_nonneg_left hml (Nat.cast_nonneg _)
              _ = (b.choose k : ℝ) * (M_UB * (1 + |B|)) * ‖H1D.derivL2CLM hlo hlt r k u‖ := by ring
        _ ≤ ∑ k ∈ Finset.range b, ((2 : ℝ) ^ r * M_UB * (1 + |B|) * ‖H1D.derivL2CLM hlo hlt r k u‖) := by
            refine Finset.sum_le_sum fun k hk => ?_
            have hk_lt : k < b + 1 := by rw [Finset.mem_range] at hk; omega
            have hch : (b.choose k : ℝ) ≤ (2 : ℝ) ^ r := by
              have h1 : b.choose k ≤ 2 ^ b :=
                (Finset.single_le_sum (f := fun m => b.choose m) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hk_lt)).trans
                  (by rw [Nat.sum_range_choose])
              have h2 : 2 ^ b ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) hb_le
              exact_mod_cast h1.trans h2
            have hfac : 0 ≤ M_UB * (1 + |B|) * ‖H1D.derivL2CLM hlo hlt r k u‖ := by positivity
            nlinarith
        _ = (2 : ℝ) ^ r * M_UB * (1 + |B|) * ∑ k ∈ Finset.range b, ‖H1D.derivL2CLM hlo hlt r k u‖ := by
            rw [Finset.mul_sum]
  -- Bound for the nonlocal term `gkerConvH1D` via `gkerConvH1D_triangular` + `H1D.mulSmoothCLM_derivL2_norm_le`
  have hgker_bd : ∀ (κ : ℝ) (hκ : 0 < κ) (u : H1D S.P.lo S.P.hi r),
      ‖H1D.derivL2CLM hlo hlt r b (κ • gkerConvH1D hlo hlt r hκ S.P.p hp_cd u)‖ ≤
        κ * ((2 : ℝ) ^ r * Mp * ∑ k ∈ Finset.range b, ‖H1D.derivL2CLM hlo hlt r k u‖) := fun κ hκ u => by
    have htri := gkerConvH1D_triangular hlo hlt r hκ S.P.p hp_cd hp_z b hb1 hb_le u
    have hmul := H1D.mulSmoothCLM_derivL2_norm_le hlo hlt r S.P.p hp_cd (b - 1) (by omega)
      (M := fun _ => Mp) (fun _ => hMp_pos.le) (fun k hk y hy => hMp k (by omega) y hy) u
    have hrange_eq : b - 1 + 1 = b := by omega
    rw [hrange_eq] at hmul
    refine htri.trans (mul_le_mul_of_nonneg_left (hmul.trans ?_) hκ.le)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk => ?_
    have hk_lt : k < (b - 1) + 1 := by rw [Finset.mem_range] at hk; omega
    have hch : ((b - 1).choose k : ℝ) ≤ (2 : ℝ) ^ r := by
      have h1 : (b - 1).choose k ≤ 2 ^ (b - 1) :=
        (Finset.single_le_sum (f := fun m => (b - 1).choose m) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hk_lt)).trans
          (by rw [Nat.sum_range_choose])
      have h2 : 2 ^ (b - 1) ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) (by omega)
      exact_mod_cast h1.trans h2
    have hfac : 0 ≤ Mp * ‖H1D.derivL2CLM hlo hlt r k u‖ := by positivity
    nlinarith
  -- Mode-by-mode inner product bound!
  let lowerNorm : H1D S.P.lo S.P.hi r → ℝ := fun u => ∑ k ∈ Finset.range b, ‖H1D.derivL2CLM hlo hlt r k u‖
  have hmode_le : ∀ n : {n : ℕ // n ∈ Finset.Icc 1 K},
      |⟪H1D.derivL2CLM hlo hlt r b ((fullGalFlatOp hS N K r hN hlam B V).2 n).1,
          H1D.derivL2CLM hlo hlt r b (V.2 n).1⟫ +
       ⟪H1D.derivL2CLM hlo hlt r b ((fullGalFlatOp hS N K r hN hlam B V).2 n).2,
          H1D.derivL2CLM hlo hlt r b (V.2 n).2⟫| ≤
        ((2 : ℝ) ^ r * (M_UB + Mp) * (1 + |B|) * lam) *
          (((n.1 : ℝ) / (N : ℝ)) * lowerNorm (V.2 n).2 * ‖H1D.derivL2CLM hlo hlt r b (V.2 n).1‖ +
           ((n.1 : ℝ) / (N : ℝ)) * lowerNorm (V.2 n).1 * ‖H1D.derivL2CLM hlo hlt r b (V.2 n).2‖) := by
    intro n
    have hn1 : 1 ≤ n.1 := (Finset.mem_Icc.1 n.2).1
    set κ : ℝ := lam * (n.1 : ℝ) / (N : ℝ)
    have hκ : 0 < κ := by positivity
    set u₁ := (V.2 n).1
    set u₂ := (V.2 n).2
    have hpair : (fullGalFlatOp hS N K r hN hlam B V).2 n =
        (-(κ • graphOpSingle hS r hκ B u₂), κ • graphOpSingle hS r hκ B u₁) :=
      graphOpPair_apply hS r hκ B (V.2 n)
    rw [hpair]; dsimp only
    obtain ⟨R₁, hR₁_ae, hR₁_bd⟩ := hUB_rem u₁
    obtain ⟨R₂, hR₂_ae, hR₂_bd⟩ := hUB_rem u₂
    have htop_cancel :
        ⟪H1D.derivL2CLM hlo hlt r b (H1D.mulSmoothCLM hlo hlt r (S.UB B) (stripUB_contDiff hS B) u₁),
          H1D.derivL2CLM hlo hlt r b u₂⟫ -
        ⟪H1D.derivL2CLM hlo hlt r b (H1D.mulSmoothCLM hlo hlt r (S.UB B) (stripUB_contDiff hS B) u₂),
          H1D.derivL2CLM hlo hlt r b u₁⟫ =
        ⟪R₁, H1D.derivL2CLM hlo hlt r b u₂⟫ - ⟪R₂, H1D.derivL2CLM hlo hlt r b u₁⟫ := by
      rw [L2.inner_def, L2.inner_def, L2.inner_def, L2.inner_def]
      have hsub1 : (∫ y, ⟪(H1D.derivL2CLM hlo hlt r b (H1D.mulSmoothCLM hlo hlt r (S.UB B) (stripUB_contDiff hS B) u₁) : ℝ → ℝ) y,
            (H1D.derivL2CLM hlo hlt r b u₂ : ℝ → ℝ) y⟫ ∂(volume.restrict (symE S.P.lo S.P.hi))) -
          (∫ y, ⟪(R₁ : ℝ → ℝ) y, (H1D.derivL2CLM hlo hlt r b u₂ : ℝ → ℝ) y⟫ ∂(volume.restrict (symE S.P.lo S.P.hi))) =
          ∫ y, S.UB B y * (H1D.derivL2CLM hlo hlt r b u₁ : ℝ → ℝ) y * (H1D.derivL2CLM hlo hlt r b u₂ : ℝ → ℝ) y ∂(volume.restrict (symE S.P.lo S.P.hi)) := by
        have hi1 : Integrable (fun y => ⟪(H1D.derivL2CLM hlo hlt r b (H1D.mulSmoothCLM hlo hlt r (S.UB B) (stripUB_contDiff hS B) u₁) : ℝ → ℝ) y,
            (H1D.derivL2CLM hlo hlt r b u₂ : ℝ → ℝ) y⟫) (volume.restrict (symE S.P.lo S.P.hi)) :=
          ((Lp.memLp (H1D.derivL2CLM hlo hlt r b (H1D.mulSmoothCLM hlo hlt r (S.UB B) (stripUB_contDiff hS B) u₁))).integrable_mul
            (Lp.memLp (H1D.derivL2CLM hlo hlt r b u₂))).congr (Eventually.of_forall fun _ => by
              simp only [RCLike.inner_apply, conj_trivial]; exact mul_comm _ _)
        have hi2 : Integrable (fun y => ⟪(R₁ : ℝ → ℝ) y, (H1D.derivL2CLM hlo hlt r b u₂ : ℝ → ℝ) y⟫) (volume.restrict (symE S.P.lo S.P.hi)) :=
          ((Lp.memLp R₁).integrable_mul (Lp.memLp (H1D.derivL2CLM hlo hlt r b u₂))).congr
            (Eventually.of_forall fun _ => by simp only [RCLike.inner_apply, conj_trivial]; exact mul_comm _ _)
        rw [← integral_sub hi1 hi2]
        refine integral_congr_ae ?_
        filter_upwards [hR₁_ae] with y hy
        simp only [RCLike.inner_apply, conj_trivial]; rw [hy]; ring
      have hsub2 : (∫ y, ⟪(H1D.derivL2CLM hlo hlt r b (H1D.mulSmoothCLM hlo hlt r (S.UB B) (stripUB_contDiff hS B) u₂) : ℝ → ℝ) y,
            (H1D.derivL2CLM hlo hlt r b u₁ : ℝ → ℝ) y⟫ ∂(volume.restrict (symE S.P.lo S.P.hi))) -
          (∫ y, ⟪(R₂ : ℝ → ℝ) y, (H1D.derivL2CLM hlo hlt r b u₁ : ℝ → ℝ) y⟫ ∂(volume.restrict (symE S.P.lo S.P.hi))) =
          ∫ y, S.UB B y * (H1D.derivL2CLM hlo hlt r b u₁ : ℝ → ℝ) y * (H1D.derivL2CLM hlo hlt r b u₂ : ℝ → ℝ) y ∂(volume.restrict (symE S.P.lo S.P.hi)) := by
        have hi1 : Integrable (fun y => ⟪(H1D.derivL2CLM hlo hlt r b (H1D.mulSmoothCLM hlo hlt r (S.UB B) (stripUB_contDiff hS B) u₂) : ℝ → ℝ) y,
            (H1D.derivL2CLM hlo hlt r b u₁ : ℝ → ℝ) y⟫) (volume.restrict (symE S.P.lo S.P.hi)) :=
          ((Lp.memLp (H1D.derivL2CLM hlo hlt r b (H1D.mulSmoothCLM hlo hlt r (S.UB B) (stripUB_contDiff hS B) u₂))).integrable_mul
            (Lp.memLp (H1D.derivL2CLM hlo hlt r b u₁))).congr (Eventually.of_forall fun _ => by
              simp only [RCLike.inner_apply, conj_trivial]; exact mul_comm _ _)
        have hi2 : Integrable (fun y => ⟪(R₂ : ℝ → ℝ) y, (H1D.derivL2CLM hlo hlt r b u₁ : ℝ → ℝ) y⟫) (volume.restrict (symE S.P.lo S.P.hi)) :=
          ((Lp.memLp R₂).integrable_mul (Lp.memLp (H1D.derivL2CLM hlo hlt r b u₁))).congr
            (Eventually.of_forall fun _ => by simp only [RCLike.inner_apply, conj_trivial]; exact mul_comm _ _)
        rw [← integral_sub hi1 hi2]
        refine integral_congr_ae ?_
        filter_upwards [hR₂_ae] with y hy
        simp only [RCLike.inner_apply, conj_trivial]; rw [hy]; ring
      linarith
    have hgs : ∀ u : H1D S.P.lo S.P.hi r,
        graphOpSingle hS r hκ B u =
          H1D.mulSmoothCLM hlo hlt r (S.UB B) (stripUB_contDiff hS B) u -
          gkerConvH1D hlo hlt r hκ S.P.p hp_cd u := fun _ => rfl
    rw [hgs u₂, hgs u₁, smul_sub, smul_sub, neg_sub, map_sub, map_sub, inner_sub_left, inner_sub_left,
      map_smul (H1D.derivL2CLM hlo hlt r b) κ (H1D.mulSmoothCLM hlo hlt r (S.UB B) (stripUB_contDiff hS B) u₂),
      map_smul (H1D.derivL2CLM hlo hlt r b) κ (H1D.mulSmoothCLM hlo hlt r (S.UB B) (stripUB_contDiff hS B) u₁),
      inner_smul_left, inner_smul_left]
    simp only [conj_trivial]
    have hcomb : (⟪H1D.derivL2CLM hlo hlt r b (κ • gkerConvH1D hlo hlt r hκ S.P.p hp_cd u₂), H1D.derivL2CLM hlo hlt r b u₁⟫ -
          κ * ⟪H1D.derivL2CLM hlo hlt r b (H1D.mulSmoothCLM hlo hlt r (S.UB B) (stripUB_contDiff hS B) u₂), H1D.derivL2CLM hlo hlt r b u₁⟫) +
        (κ * ⟪H1D.derivL2CLM hlo hlt r b (H1D.mulSmoothCLM hlo hlt r (S.UB B) (stripUB_contDiff hS B) u₁), H1D.derivL2CLM hlo hlt r b u₂⟫ -
          ⟪H1D.derivL2CLM hlo hlt r b (κ • gkerConvH1D hlo hlt r hκ S.P.p hp_cd u₁), H1D.derivL2CLM hlo hlt r b u₂⟫) =
        (κ * ⟪R₁, H1D.derivL2CLM hlo hlt r b u₂⟫ - ⟪H1D.derivL2CLM hlo hlt r b (κ • gkerConvH1D hlo hlt r hκ S.P.p hp_cd u₁), H1D.derivL2CLM hlo hlt r b u₂⟫) +
        (⟪H1D.derivL2CLM hlo hlt r b (κ • gkerConvH1D hlo hlt r hκ S.P.p hp_cd u₂), H1D.derivL2CLM hlo hlt r b u₁⟫ - κ * ⟪R₂, H1D.derivL2CLM hlo hlt r b u₁⟫) := by
      linear_combination κ * htop_cancel
    rw [hcomb]
    have h1 : |κ * ⟪R₁, H1D.derivL2CLM hlo hlt r b u₂⟫| ≤
        κ * ((2 : ℝ) ^ r * M_UB * (1 + |B|) * lowerNorm u₁) * ‖H1D.derivL2CLM hlo hlt r b u₂‖ := by
      rw [abs_mul, abs_of_pos hκ]
      calc κ * |⟪R₁, H1D.derivL2CLM hlo hlt r b u₂⟫|
          ≤ κ * (‖R₁‖ * ‖H1D.derivL2CLM hlo hlt r b u₂‖) := mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) hκ.le
        _ ≤ κ * (((2 : ℝ) ^ r * M_UB * (1 + |B|) * lowerNorm u₁) * ‖H1D.derivL2CLM hlo hlt r b u₂‖) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hR₁_bd (norm_nonneg _)) hκ.le
        _ = _ := by ring
    have h2 : |κ * ⟪R₂, H1D.derivL2CLM hlo hlt r b u₁⟫| ≤
        κ * ((2 : ℝ) ^ r * M_UB * (1 + |B|) * lowerNorm u₂) * ‖H1D.derivL2CLM hlo hlt r b u₁‖ := by
      rw [abs_mul, abs_of_pos hκ]
      calc κ * |⟪R₂, H1D.derivL2CLM hlo hlt r b u₁⟫|
          ≤ κ * (‖R₂‖ * ‖H1D.derivL2CLM hlo hlt r b u₁‖) := mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) hκ.le
        _ ≤ κ * (((2 : ℝ) ^ r * M_UB * (1 + |B|) * lowerNorm u₂) * ‖H1D.derivL2CLM hlo hlt r b u₁‖) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hR₂_bd (norm_nonneg _)) hκ.le
        _ = _ := by ring
    have h3 : |⟪H1D.derivL2CLM hlo hlt r b (κ • gkerConvH1D hlo hlt r hκ S.P.p hp_cd u₁), H1D.derivL2CLM hlo hlt r b u₂⟫| ≤
        κ * ((2 : ℝ) ^ r * Mp * lowerNorm u₁) * ‖H1D.derivL2CLM hlo hlt r b u₂‖ :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hgker_bd κ hκ u₁) (norm_nonneg _))
    have h4 : |⟪H1D.derivL2CLM hlo hlt r b (κ • gkerConvH1D hlo hlt r hκ S.P.p hp_cd u₂), H1D.derivL2CLM hlo hlt r b u₁⟫| ≤
        κ * ((2 : ℝ) ^ r * Mp * lowerNorm u₂) * ‖H1D.derivL2CLM hlo hlt r b u₁‖ :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hgker_bd κ hκ u₂) (norm_nonneg _))
    have hκ_eq : κ = lam * ((n.1 : ℝ) / (N : ℝ)) := by dsimp only [κ]; ring
    have h1B : 1 ≤ 1 + |B| := by linarith [abs_nonneg B]
    have hln1 : 0 ≤ lowerNorm u₁ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    have hln2 : 0 ≤ lowerNorm u₂ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    have hMp1 : κ * ((2 : ℝ) ^ r * Mp * lowerNorm u₁) * ‖H1D.derivL2CLM hlo hlt r b u₂‖ ≤
        κ * ((2 : ℝ) ^ r * Mp * (1 + |B|) * lowerNorm u₁) * ‖H1D.derivL2CLM hlo hlt r b u₂‖ := by
      have : 0 ≤ κ * ((2 : ℝ) ^ r * Mp * lowerNorm u₁) * ‖H1D.derivL2CLM hlo hlt r b u₂‖ := by positivity
      nlinarith only [h1B, this]
    have hMp2 : κ * ((2 : ℝ) ^ r * Mp * lowerNorm u₂) * ‖H1D.derivL2CLM hlo hlt r b u₁‖ ≤
        κ * ((2 : ℝ) ^ r * Mp * (1 + |B|) * lowerNorm u₂) * ‖H1D.derivL2CLM hlo hlt r b u₁‖ := by
      have : 0 ≤ κ * ((2 : ℝ) ^ r * Mp * lowerNorm u₂) * ‖H1D.derivL2CLM hlo hlt r b u₁‖ := by positivity
      nlinarith only [h1B, this]
    calc |(κ * ⟪R₁, H1D.derivL2CLM hlo hlt r b u₂⟫ -
            ⟪H1D.derivL2CLM hlo hlt r b (κ • gkerConvH1D hlo hlt r hκ S.P.p hp_cd u₁), H1D.derivL2CLM hlo hlt r b u₂⟫) +
          (⟪H1D.derivL2CLM hlo hlt r b (κ • gkerConvH1D hlo hlt r hκ S.P.p hp_cd u₂), H1D.derivL2CLM hlo hlt r b u₁⟫ -
            κ * ⟪R₂, H1D.derivL2CLM hlo hlt r b u₁⟫)|
        ≤ (|κ * ⟪R₁, H1D.derivL2CLM hlo hlt r b u₂⟫| +
            |⟪H1D.derivL2CLM hlo hlt r b (κ • gkerConvH1D hlo hlt r hκ S.P.p hp_cd u₁), H1D.derivL2CLM hlo hlt r b u₂⟫|) +
          (|⟪H1D.derivL2CLM hlo hlt r b (κ • gkerConvH1D hlo hlt r hκ S.P.p hp_cd u₂), H1D.derivL2CLM hlo hlt r b u₁⟫| +
            |κ * ⟪R₂, H1D.derivL2CLM hlo hlt r b u₁⟫|) :=
          (abs_add_le _ _).trans (add_le_add (abs_sub _ _) (abs_sub _ _))
      _ ≤ κ * ((2 : ℝ) ^ r * M_UB * (1 + |B|) * lowerNorm u₁) * ‖H1D.derivL2CLM hlo hlt r b u₂‖ +
          κ * ((2 : ℝ) ^ r * Mp * (1 + |B|) * lowerNorm u₁) * ‖H1D.derivL2CLM hlo hlt r b u₂‖ +
          (κ * ((2 : ℝ) ^ r * Mp * (1 + |B|) * lowerNorm u₂) * ‖H1D.derivL2CLM hlo hlt r b u₁‖ +
           κ * ((2 : ℝ) ^ r * M_UB * (1 + |B|) * lowerNorm u₂) * ‖H1D.derivL2CLM hlo hlt r b u₁‖) := by linarith
      _ = ((2 : ℝ) ^ r * (M_UB + Mp) * (1 + |B|) * lam) *
          (((n.1 : ℝ) / (N : ℝ)) * lowerNorm u₂ * ‖H1D.derivL2CLM hlo hlt r b u₁‖ +
           ((n.1 : ℝ) / (N : ℝ)) * lowerNorm u₁ * ‖H1D.derivL2CLM hlo hlt r b u₂‖) := by rw [hκ_eq]; ring
  -- Cauchy–Schwarz across modes `n ∈ Icc 1 K`!
  have hlow_sq : ∀ u : H1D S.P.lo S.P.hi r,
      lowerNorm u ^ 2 ≤ ((r + 1 : ℕ) : ℝ) * ∑ k ∈ Finset.range b, ‖H1D.derivL2CLM hlo hlt r k u‖ ^ 2 := fun u => by
    have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.range b) (f := fun k => ‖H1D.derivL2CLM hlo hlt r k u‖)
    rw [Finset.card_range] at hcs
    have hle : (b : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : b ≤ r + 1)
    exact hcs.trans (mul_le_mul_of_nonneg_right hle (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  have hsum_low_le : π * (N : ℝ) * ∑ n : {n : ℕ // n ∈ Finset.Icc 1 K},
        (((n.1 : ℝ) / (N : ℝ)) ^ 2 * (lowerNorm (V.2 n).1 ^ 2 + lowerNorm (V.2 n).2 ^ 2)) ≤
      ((r + 1 : ℕ) : ℝ) * fullGalHmJSq hlo hlt N K r i (b - 1) U := by
    have h1 : ∑ n : {n : ℕ // n ∈ Finset.Icc 1 K},
          (((n.1 : ℝ) / (N : ℝ)) ^ 2 * (lowerNorm (V.2 n).1 ^ 2 + lowerNorm (V.2 n).2 ^ 2)) ≤
        ((r + 1 : ℕ) : ℝ) * ∑ k ∈ Finset.range b, ∑ n : {n : ℕ // n ∈ Finset.Icc 1 K},
          ((n.1 : ℝ) / (N : ℝ)) ^ (2 * (a + 1)) *
            (‖H1D.derivL2CLM hlo hlt r k (U.2 n).1‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt r k (U.2 n).2‖ ^ 2) := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_le_sum fun n _ => ?_
      have hsq1 := hlow_sq (V.2 n).1
      have hsq2 := hlow_sq (V.2 n).2
      have hmode_k : ∀ k ∈ Finset.range b,
          ((n.1 : ℝ) / (N : ℝ)) ^ 2 * (‖H1D.derivL2CLM hlo hlt r k (V.2 n).1‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt r k (V.2 n).2‖ ^ 2) =
            ((n.1 : ℝ) / (N : ℝ)) ^ (2 * (a + 1)) *
              (‖H1D.derivL2CLM hlo hlt r k (U.2 n).1‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt r k (U.2 n).2‖ ^ 2) := fun k _ => by
        dsimp only [V]
        rw [fullGalDxPowCLM_mode_deriv_norm_sq hlo hlt N K r a k U n,
          show 2 * (a + 1) = 2 + 2 * a by omega, pow_add]; ring
      calc ((n.1 : ℝ) / (N : ℝ)) ^ 2 * (lowerNorm (V.2 n).1 ^ 2 + lowerNorm (V.2 n).2 ^ 2)
          ≤ ((n.1 : ℝ) / (N : ℝ)) ^ 2 * (((r + 1 : ℕ) : ℝ) * ∑ k ∈ Finset.range b,
              (‖H1D.derivL2CLM hlo hlt r k (V.2 n).1‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt r k (V.2 n).2‖ ^ 2)) := by
            refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
            rw [Finset.sum_add_distrib, mul_add]
            exact add_le_add hsq1 hsq2
        _ = ((r + 1 : ℕ) : ℝ) * ∑ k ∈ Finset.range b,
              ((n.1 : ℝ) / (N : ℝ)) ^ 2 * (‖H1D.derivL2CLM hlo hlt r k (V.2 n).1‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt r k (V.2 n).2‖ ^ 2) := by
            rw [← mul_assoc, mul_comm (((n.1 : ℝ) / (N : ℝ)) ^ 2) ((r + 1 : ℕ) : ℝ), mul_assoc, Finset.mul_sum]
        _ = ((r + 1 : ℕ) : ℝ) * ∑ k ∈ Finset.range b,
              ((n.1 : ℝ) / (N : ℝ)) ^ (2 * (a + 1)) *
                (‖H1D.derivL2CLM hlo hlt r k (U.2 n).1‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt r k (U.2 n).2‖ ^ 2) := by
            refine congrArg (fun z : ℝ => ((r + 1 : ℕ) : ℝ) * z) (Finset.sum_congr rfl hmode_k)
    have h2 : ∑ k ∈ Finset.range b, (π * (N : ℝ) * ∑ n : {n : ℕ // n ∈ Finset.Icc 1 K},
          ((n.1 : ℝ) / (N : ℝ)) ^ (2 * (a + 1)) *
            (‖H1D.derivL2CLM hlo hlt r k (U.2 n).1‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt r k (U.2 n).2‖ ^ 2)) ≤
        fullGalHmJSq hlo hlt N K r i (b - 1) U := by
      have ha1_mem : a + 1 ∈ Finset.range (i + 1) := Finset.mem_range.2 (by omega)
      have hmin_eq : min (b - 1) (i - (a + 1)) + 1 = b := by omega
      calc ∑ k ∈ Finset.range b, _
          ≤ ∑ k ∈ Finset.range b, fullGalDxySq hlo hlt N K r (a + 1) k U := by
            refine Finset.sum_le_sum fun k _ => ?_
            unfold fullGalDxySq; simp only [Nat.succ_ne_zero, ite_false, zero_add, le_refl]
        _ = ∑ k ∈ Finset.range (min (b - 1) (i - (a + 1)) + 1), fullGalDxySq hlo hlt N K r (a + 1) k U := by
            rw [hmin_eq]
        _ ≤ fullGalHmJSq hlo hlt N K r i (b - 1) U :=
            Finset.single_le_sum (fun a' _ => Finset.sum_nonneg fun k _ => fullGalDxySq_nonneg hlo hlt N K r a' k U) ha1_mem
    calc π * (N : ℝ) * ∑ n : {n : ℕ // n ∈ Finset.Icc 1 K}, _
        ≤ π * (N : ℝ) * (((r + 1 : ℕ) : ℝ) * ∑ k ∈ Finset.range b, ∑ n : {n : ℕ // n ∈ Finset.Icc 1 K}, _) :=
          mul_le_mul_of_nonneg_left h1 hpiN_nn
      _ = ((r + 1 : ℕ) : ℝ) * ∑ k ∈ Finset.range b, (π * (N : ℝ) * ∑ n : {n : ℕ // n ∈ Finset.Icc 1 K}, _) := by
          rw [← mul_assoc, mul_comm (π * (N : ℝ)) ((r + 1 : ℕ) : ℝ), mul_assoc, Finset.mul_sum]
      _ ≤ ((r + 1 : ℕ) : ℝ) * fullGalHmJSq hlo hlt N K r i (b - 1) U :=
          mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
  have hsum_dxy_le : π * (N : ℝ) * ∑ n : {n : ℕ // n ∈ Finset.Icc 1 K},
        (‖H1D.derivL2CLM hlo hlt r b (V.2 n).1‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt r b (V.2 n).2‖ ^ 2) ≤
      fullGalDxySq hlo hlt N K r a b U := by
    unfold fullGalDxySq
    have h0_nn : 0 ≤ if a = 0 then 2 * π * (N : ℝ) * ‖H1D.derivL2CLM hlo hlt r b U.1‖ ^ 2 else 0 := by split_ifs <;> positivity
    have hmode_sq : ∀ n : {n : ℕ // n ∈ Finset.Icc 1 K},
        ‖H1D.derivL2CLM hlo hlt r b (V.2 n).1‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt r b (V.2 n).2‖ ^ 2 =
          ((n.1 : ℝ) / (N : ℝ)) ^ (2 * a) * (‖H1D.derivL2CLM hlo hlt r b (U.2 n).1‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt r b (U.2 n).2‖ ^ 2) := fun n =>
      fullGalDxPowCLM_mode_deriv_norm_sq hlo hlt N K r a b U n
    simp_rw [hmode_sq]; linarith
  have hsum_cs : (∑ n : {n : ℕ // n ∈ Finset.Icc 1 K},
        (((n.1 : ℝ) / (N : ℝ)) * lowerNorm (V.2 n).2 * ‖H1D.derivL2CLM hlo hlt r b (V.2 n).1‖ +
         ((n.1 : ℝ) / (N : ℝ)) * lowerNorm (V.2 n).1 * ‖H1D.derivL2CLM hlo hlt r b (V.2 n).2‖)) ^ 2 ≤
      (∑ n : {n : ℕ // n ∈ Finset.Icc 1 K}, (((n.1 : ℝ) / (N : ℝ)) ^ 2 * (lowerNorm (V.2 n).1 ^ 2 + lowerNorm (V.2 n).2 ^ 2))) *
      (∑ n : {n : ℕ // n ∈ Finset.Icc 1 K}, (‖H1D.derivL2CLM hlo hlt r b (V.2 n).1‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt r b (V.2 n).2‖ ^ 2)) := by
    let s1 : {n : ℕ // n ∈ Finset.Icc 1 K} × Fin 2 → ℝ := fun p =>
      if p.2 = 0 then ((p.1.1 : ℝ) / (N : ℝ)) * lowerNorm (V.2 p.1).2 else ((p.1.1 : ℝ) / (N : ℝ)) * lowerNorm (V.2 p.1).1
    let s2 : {n : ℕ // n ∈ Finset.Icc 1 K} × Fin 2 → ℝ := fun p =>
      if p.2 = 0 then ‖H1D.derivL2CLM hlo hlt r b (V.2 p.1).1‖ else ‖H1D.derivL2CLM hlo hlt r b (V.2 p.1).2‖
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ({n : ℕ // n ∈ Finset.Icc 1 K} × Fin 2)) s1 s2
    have hL : (∑ p : {n : ℕ // n ∈ Finset.Icc 1 K} × Fin 2, s1 p * s2 p) =
        ∑ n : {n : ℕ // n ∈ Finset.Icc 1 K},
          (((n.1 : ℝ) / (N : ℝ)) * lowerNorm (V.2 n).2 * ‖H1D.derivL2CLM hlo hlt r b (V.2 n).1‖ +
           ((n.1 : ℝ) / (N : ℝ)) * lowerNorm (V.2 n).1 * ‖H1D.derivL2CLM hlo hlt r b (V.2 n).2‖) := by
      rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun n _ => by simp [s1, s2, Fin.sum_univ_two]
    have hR1 : (∑ p : {n : ℕ // n ∈ Finset.Icc 1 K} × Fin 2, s1 p ^ 2) =
        ∑ n : {n : ℕ // n ∈ Finset.Icc 1 K}, (((n.1 : ℝ) / (N : ℝ)) ^ 2 * (lowerNorm (V.2 n).1 ^ 2 + lowerNorm (V.2 n).2 ^ 2)) := by
      rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun n _ => by simp [s1, Fin.sum_univ_two]; ring
    have hR2 : (∑ p : {n : ℕ // n ∈ Finset.Icc 1 K} × Fin 2, s2 p ^ 2) =
        ∑ n : {n : ℕ // n ∈ Finset.Icc 1 K}, (‖H1D.derivL2CLM hlo hlt r b (V.2 n).1‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt r b (V.2 n).2‖ ^ 2) := by
      rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun n _ => by simp [s2, Fin.sum_univ_two]
    rw [hL, hR1, hR2] at hcs; exact hcs
  have hpi_cs : π * (N : ℝ) * (∑ n : {n : ℕ // n ∈ Finset.Icc 1 K},
        (((n.1 : ℝ) / (N : ℝ)) * lowerNorm (V.2 n).2 * ‖H1D.derivL2CLM hlo hlt r b (V.2 n).1‖ +
         ((n.1 : ℝ) / (N : ℝ)) * lowerNorm (V.2 n).1 * ‖H1D.derivL2CLM hlo hlt r b (V.2 n).2‖)) ≤
      √(r + 1) * √(fullGalHmJSq hlo hlt N K r i (b - 1) U) * √(fullGalDxySq hlo hlt N K r a b U) := by
    have hS_nn : 0 ≤ ∑ n : {n : ℕ // n ∈ Finset.Icc 1 K},
        (((n.1 : ℝ) / (N : ℝ)) * lowerNorm (V.2 n).2 * ‖H1D.derivL2CLM hlo hlt r b (V.2 n).1‖ +
         ((n.1 : ℝ) / (N : ℝ)) * lowerNorm (V.2 n).1 * ‖H1D.derivL2CLM hlo hlt r b (V.2 n).2‖) :=
      Finset.sum_nonneg fun n _ => by
        have h1 : 0 ≤ lowerNorm (V.2 n).1 := Finset.sum_nonneg fun _ _ => norm_nonneg _
        have h2 : 0 ≤ lowerNorm (V.2 n).2 := Finset.sum_nonneg fun _ _ => norm_nonneg _
        positivity
    let S_cs : ℝ := ∑ n : {n : ℕ // n ∈ Finset.Icc 1 K},
        (((n.1 : ℝ) / (N : ℝ)) * lowerNorm (V.2 n).2 * ‖H1D.derivL2CLM hlo hlt r b (V.2 n).1‖ +
         ((n.1 : ℝ) / (N : ℝ)) * lowerNorm (V.2 n).1 * ‖H1D.derivL2CLM hlo hlt r b (V.2 n).2‖)
    have hsq : (π * (N : ℝ) * S_cs) ^ 2 ≤
        (√(r + 1) * √(fullGalHmJSq hlo hlt N K r i (b - 1) U) * √(fullGalDxySq hlo hlt N K r a b U)) ^ 2 := by
      rw [mul_pow (π * (N : ℝ)),
        mul_pow (√((r : ℝ) + 1) * √(fullGalHmJSq hlo hlt N K r i (b - 1) U)),
        mul_pow (√((r : ℝ) + 1)),
        Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (r : ℝ) + 1),
        Real.sq_sqrt (fullGalHmJSq_nonneg hlo hlt N K r i (b - 1) U),
        Real.sq_sqrt (fullGalDxySq_nonneg hlo hlt N K r a b U)]
      calc (π * (N : ℝ)) ^ 2 * S_cs ^ 2
          ≤ (π * (N : ℝ)) ^ 2 * ((∑ n : {n : ℕ // n ∈ Finset.Icc 1 K}, (((n.1 : ℝ) / (N : ℝ)) ^ 2 * (lowerNorm (V.2 n).1 ^ 2 + lowerNorm (V.2 n).2 ^ 2))) *
              (∑ n : {n : ℕ // n ∈ Finset.Icc 1 K}, (‖H1D.derivL2CLM hlo hlt r b (V.2 n).1‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt r b (V.2 n).2‖ ^ 2))) :=
            mul_le_mul_of_nonneg_left hsum_cs (sq_nonneg _)
        _ = (π * (N : ℝ) * ∑ n : {n : ℕ // n ∈ Finset.Icc 1 K}, (((n.1 : ℝ) / (N : ℝ)) ^ 2 * (lowerNorm (V.2 n).1 ^ 2 + lowerNorm (V.2 n).2 ^ 2))) *
            (π * (N : ℝ) * ∑ n : {n : ℕ // n ∈ Finset.Icc 1 K}, (‖H1D.derivL2CLM hlo hlt r b (V.2 n).1‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt r b (V.2 n).2‖ ^ 2)) := by ring
        _ ≤ (((r + 1 : ℕ) : ℝ) * fullGalHmJSq hlo hlt N K r i (b - 1) U) * fullGalDxySq hlo hlt N K r a b U :=
            mul_le_mul hsum_low_le hsum_dxy_le
              (mul_nonneg hpiN_nn (Finset.sum_nonneg fun _ _ => by positivity))
              (mul_nonneg (Nat.cast_nonneg _) (fullGalHmJSq_nonneg hlo hlt N K r i (b - 1) U))
        _ = ((r : ℝ) + 1) * fullGalHmJSq hlo hlt N K r i (b - 1) U * fullGalDxySq hlo hlt N K r a b U := by push_cast; ring
    have hR_nn : 0 ≤ √(r + 1) * √(fullGalHmJSq hlo hlt N K r i (b - 1) U) * √(fullGalDxySq hlo hlt N K r a b U) := by positivity
    have hL_nn : 0 ≤ π * (N : ℝ) * S_cs := mul_nonneg hpiN_nn hS_nn
    nlinarith only [hsq, hR_nn, hL_nn]
  have hfac_nn : 0 ≤ (2 : ℝ) ^ r * (M_UB + Mp) * (1 + |B|) * lam := by positivity
  calc |π * (N : ℝ) * ∑ n : {n : ℕ // n ∈ Finset.Icc 1 K}, _|
      = π * (N : ℝ) * |∑ n : {n : ℕ // n ∈ Finset.Icc 1 K}, _| := by rw [abs_mul, abs_of_nonneg hpiN_nn]
    _ ≤ π * (N : ℝ) * ∑ n : {n : ℕ // n ∈ Finset.Icc 1 K}, |_ + _| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hpiN_nn
    _ ≤ π * (N : ℝ) * ∑ n : {n : ℕ // n ∈ Finset.Icc 1 K},
          (((2 : ℝ) ^ r * (M_UB + Mp) * (1 + |B|) * lam) *
            (((n.1 : ℝ) / (N : ℝ)) * lowerNorm (V.2 n).2 * ‖H1D.derivL2CLM hlo hlt r b (V.2 n).1‖ +
             ((n.1 : ℝ) / (N : ℝ)) * lowerNorm (V.2 n).1 * ‖H1D.derivL2CLM hlo hlt r b (V.2 n).2‖)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ => hmode_le n) hpiN_nn
    _ = ((2 : ℝ) ^ r * (M_UB + Mp) * (1 + |B|) * lam) *
          (π * (N : ℝ) * ∑ n : {n : ℕ // n ∈ Finset.Icc 1 K}, _) := by rw [← Finset.mul_sum]; ring
    _ ≤ ((2 : ℝ) ^ r * (M_UB + Mp) * (1 + |B|) * lam) *
          (√(r + 1) * √(fullGalHmJSq hlo hlt N K r i (b - 1) U) * √(fullGalDxySq hlo hlt N K r a b U)) :=
        mul_le_mul_of_nonneg_left hpi_cs hfac_nn
    _ = C_bin * (1 + |B|) * lam *
          √(fullGalHmJSq hlo hlt N K r i (b - 1) U) * √(fullGalDxySq hlo hlt N K r a b U) := by
        dsimp only [C_bin]; ring

/-! ### Section 8: Pure power-of-`L` `H^r` bound on `liftZGal` in terms of `ranP` -/

/-- Helper 1 for `liftZGal_hmJSq_le`: identifies the `n`-th mode of `U_lift` (`n ∈ Ap`) as
`(α n • Wre - β n • Wim, -(β n • Wre + α n • Wim))`. -/
private lemma liftZGal_mode_identify {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    {N K r : ℕ} (hN : 1 ≤ N) (hr : 1 ≤ r) {lamf : ℝ} {Ap : Finset ℕ}
    (hAp_Icc : Ap ⊆ Finset.Icc 1 K) (α β : ℕ → ℝ) (U_lift : FullGalH S.P.lo S.P.hi K r)
    (hU_eq : ∀ p : ℝ × ℝ, p.2 ∈ S.P.E → fullGalSynth N K r U_lift p = liftZ S lamf N Ap α β p)
    {n : {n : ℕ // n ∈ Finset.Icc 1 K}} (hnAp : n.1 ∈ Ap)
    {Wre Wim : H1D S.P.lo S.P.hi r}
    (hW_wave : ∀ y ∈ S.P.E,
      H1D.derivRep S.P.lo S.P.hi r Wre 0 y =
        (S.zOf (lamf * (n.1 : ℝ) / (N : ℝ)) 0)⁻¹ *
          waveFre S (lamf * (n.1 : ℝ) / (N : ℝ)) (S.zOf (lamf * (n.1 : ℝ) / (N : ℝ)) 0)
            (S.qOf (lamf * (n.1 : ℝ) / (N : ℝ)) 0) (S.pOf (lamf * (n.1 : ℝ) / (N : ℝ)) 0) y ∧
      H1D.derivRep S.P.lo S.P.hi r Wim 0 y =
        (S.zOf (lamf * (n.1 : ℝ) / (N : ℝ)) 0)⁻¹ *
          waveFim S (lamf * (n.1 : ℝ) / (N : ℝ)) (S.zOf (lamf * (n.1 : ℝ) / (N : ℝ)) 0)
            (S.qOf (lamf * (n.1 : ℝ) / (N : ℝ)) 0) (S.pOf (lamf * (n.1 : ℝ) / (N : ℝ)) 0) y) :
    (U_lift.2 n).1 = α n.1 • Wre - β n.1 • Wim ∧
    (U_lift.2 n).2 = -(β n.1 • Wre + α n.1 • Wim) := by
  have hlo := hS.strip.lo_pos
  have hlt := hS.strip.lo_lt_hi
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  have hpiN_pos : 0 < π * (N : ℝ) := by positivity
  have hU_mode_pt : ∀ y ∈ S.P.E,
      H1D.derivRep S.P.lo S.P.hi r (U_lift.2 n).1 0 y =
        H1D.derivRep S.P.lo S.P.hi r (α n.1 • Wre - β n.1 • Wim) 0 y ∧
      H1D.derivRep S.P.lo S.P.hi r (U_lift.2 n).2 0 y =
        H1D.derivRep S.P.lo S.P.hi r (-(β n.1 • Wre + α n.1 • Wim)) 0 y := by
    intro y hy
    let c0U := H1D.derivRep S.P.lo S.P.hi r U_lift.1 0 y
    let caU : ℕ → ℝ := fun k => H1D.derivRep S.P.lo S.P.hi r (if h : k ∈ Finset.Icc 1 K then (U_lift.2 ⟨k, h⟩).1 else 0) 0 y
    let cbU : ℕ → ℝ := fun k => H1D.derivRep S.P.lo S.P.hi r (if h : k ∈ Finset.Icc 1 K then (U_lift.2 ⟨k, h⟩).2 else 0) 0 y
    let caL : ℕ → ℝ := fun k =>
      if k ∈ Ap then
        (S.zOf (lamf * k / N) 0)⁻¹ *
          (α k * waveFre S (lamf * k / N) (S.zOf (lamf * k / N) 0) (S.qOf (lamf * k / N) 0) (S.pOf (lamf * k / N) 0) y -
           β k * waveFim S (lamf * k / N) (S.zOf (lamf * k / N) 0) (S.qOf (lamf * k / N) 0) (S.pOf (lamf * k / N) 0) y)
      else 0
    let cbL : ℕ → ℝ := fun k =>
      if k ∈ Ap then
        -((S.zOf (lamf * k / N) 0)⁻¹ *
          (β k * waveFre S (lamf * k / N) (S.zOf (lamf * k / N) 0) (S.qOf (lamf * k / N) 0) (S.pOf (lamf * k / N) 0) y +
           α k * waveFim S (lamf * k / N) (S.zOf (lamf * k / N) 0) (S.qOf (lamf * k / N) 0) (S.pOf (lamf * k / N) 0) y))
      else 0
    have heq_x : ∀ x : ℝ,
        (c0U + ∑ k ∈ Finset.Icc 1 K, (caU k * cos ((k : ℝ) * x / N) + cbU k * sin ((k : ℝ) * x / N))) =
        (0 + ∑ k ∈ Finset.Icc 1 K, (caL k * cos ((k : ℝ) * x / N) + cbL k * sin ((k : ℝ) * x / N))) := fun x => by
      have h1 := hU_eq (x, y) hy
      unfold fullGalSynth trigSumH1D liftZ at h1
      have hRHS : (0 + ∑ k ∈ Finset.Icc 1 K, (caL k * cos ((k : ℝ) * x / N) + cbL k * sin ((k : ℝ) * x / N))) =
          ∑ k ∈ Ap, (S.zOf (lamf * k / N) 0)⁻¹ *
            ((α k * waveFre S (lamf * k / N) (S.zOf (lamf * k / N) 0) (S.qOf (lamf * k / N) 0) (S.pOf (lamf * k / N) 0) y -
              β k * waveFim S (lamf * k / N) (S.zOf (lamf * k / N) 0) (S.qOf (lamf * k / N) 0) (S.pOf (lamf * k / N) 0) y) *
                cos ((k : ℝ) * x / N) -
             (β k * waveFre S (lamf * k / N) (S.zOf (lamf * k / N) 0) (S.qOf (lamf * k / N) 0) (S.pOf (lamf * k / N) 0) y +
              α k * waveFim S (lamf * k / N) (S.zOf (lamf * k / N) 0) (S.qOf (lamf * k / N) 0) (S.pOf (lamf * k / N) 0) y) *
                sin ((k : ℝ) * x / N)) := by
        rw [zero_add, ← Finset.sum_subset hAp_Icc (fun k _ hnot => by
          dsimp only [caL, cbL]; rw [ite_eq_right hnot, ite_eq_right hnot]; ring)]
        exact Finset.sum_congr rfl fun k hk => by dsimp only [caL, cbL]; rw [ite_eq_left hk, ite_eq_left hk]; ring
      rw [hRHS]; exact h1
    have hcos_eq : caU n.1 = caL n.1 := by
      have h1 := trig_sum_inner_eq (K := K) hN c0U 0 caU cbU (fun k => if k = n.1 then 1 else 0) (fun _ => 0)
      have h2 := trig_sum_inner_eq (K := K) hN 0 0 caL cbL (fun k => if k = n.1 then 1 else 0) (fun _ => 0)
      have hint_eq : (∫ x in Ioc (0 : ℝ) (2 * π * N),
          (c0U + ∑ k ∈ Finset.Icc 1 K, (caU k * cos ((k : ℝ) * x / N) + cbU k * sin ((k : ℝ) * x / N))) *
          (0 + ∑ k ∈ Finset.Icc 1 K, ((if k = n.1 then (1 : ℝ) else 0) * cos ((k : ℝ) * x / N) + 0 * sin ((k : ℝ) * x / N)))) =
          ∫ x in Ioc (0 : ℝ) (2 * π * N),
          (0 + ∑ k ∈ Finset.Icc 1 K, (caL k * cos ((k : ℝ) * x / N) + cbL k * sin ((k : ℝ) * x / N))) *
          (0 + ∑ k ∈ Finset.Icc 1 K, ((if k = n.1 then (1 : ℝ) else 0) * cos ((k : ℝ) * x / N) + 0 * sin ((k : ℝ) * x / N))) :=
        setIntegral_congr_fun measurableSet_Ioc fun x _ => by rw [heq_x x]
      rw [h1, h2] at hint_eq
      simp only [mul_zero, zero_add, add_zero] at hint_eq
      rw [Finset.sum_eq_single n.1 (fun k _ hne => by simp [hne]) (fun h => absurd n.2 h),
        Finset.sum_eq_single n.1 (fun k _ hne => by simp [hne]) (fun h => absurd n.2 h)] at hint_eq
      simp only [ite_true, mul_one] at hint_eq
      exact mul_left_cancel₀ hpiN_pos.ne' hint_eq
    have hsin_eq : cbU n.1 = cbL n.1 := by
      have h1 := trig_sum_inner_eq (K := K) hN c0U 0 caU cbU (fun _ => 0) (fun k => if k = n.1 then 1 else 0)
      have h2 := trig_sum_inner_eq (K := K) hN 0 0 caL cbL (fun _ => 0) (fun k => if k = n.1 then 1 else 0)
      have hint_eq : (∫ x in Ioc (0 : ℝ) (2 * π * N),
          (c0U + ∑ k ∈ Finset.Icc 1 K, (caU k * cos ((k : ℝ) * x / N) + cbU k * sin ((k : ℝ) * x / N))) *
          (0 + ∑ k ∈ Finset.Icc 1 K, (0 * cos ((k : ℝ) * x / N) + (if k = n.1 then (1 : ℝ) else 0) * sin ((k : ℝ) * x / N)))) =
          ∫ x in Ioc (0 : ℝ) (2 * π * N),
          (0 + ∑ k ∈ Finset.Icc 1 K, (caL k * cos ((k : ℝ) * x / N) + cbL k * sin ((k : ℝ) * x / N))) *
          (0 + ∑ k ∈ Finset.Icc 1 K, (0 * cos ((k : ℝ) * x / N) + (if k = n.1 then (1 : ℝ) else 0) * sin ((k : ℝ) * x / N))) :=
        setIntegral_congr_fun measurableSet_Ioc fun x _ => by rw [heq_x x]
      rw [h1, h2] at hint_eq
      simp only [mul_zero, zero_add] at hint_eq
      rw [Finset.sum_eq_single n.1 (fun k _ hne => by simp [hne]) (fun h => absurd n.2 h),
        Finset.sum_eq_single n.1 (fun k _ hne => by simp [hne]) (fun h => absurd n.2 h)] at hint_eq
      simp only [ite_true, mul_one] at hint_eq
      exact mul_left_cancel₀ hpiN_pos.ne' hint_eq
    dsimp only [caU, cbU, caL, cbL] at hcos_eq hsin_eq
    simp only [dite_eq_left n.2, hnAp, ite_true] at hcos_eq hsin_eq
    have hsub_pt : ∀ u v : H1D S.P.lo S.P.hi r,
        H1D.derivRep S.P.lo S.P.hi r (u - v) 0 y =
          H1D.derivRep S.P.lo S.P.hi r u 0 y - H1D.derivRep S.P.lo S.P.hi r v 0 y := fun u v => by
      rw [sub_eq_add_neg, ← neg_one_smul ℝ v, H1D.derivRep_add_pt hlo hlt r _ _ hr hy,
        H1D.derivRep_smul_pt hlo r _ _ hr hy]; ring
    have hneg_pt : ∀ u : H1D S.P.lo S.P.hi r,
        H1D.derivRep S.P.lo S.P.hi r (-u) 0 y = -H1D.derivRep S.P.lo S.P.hi r u 0 y := fun u => by
      rw [← neg_one_smul ℝ u, H1D.derivRep_smul_pt hlo r _ _ hr hy]; ring
    rw [hsub_pt, hneg_pt, H1D.derivRep_add_pt hlo hlt r _ _ hr hy,
      H1D.derivRep_smul_pt hlo r _ _ hr hy, H1D.derivRep_smul_pt hlo r _ _ hr hy,
      H1D.derivRep_smul_pt hlo r _ _ hr hy, H1D.derivRep_smul_pt hlo r _ _ hr hy,
      (hW_wave y hy).1, (hW_wave y hy).2]
    constructor
    · rw [hcos_eq]; ring
    · rw [hsin_eq]; ring
  constructor
  · exact H1D.ext_of_derivL2_zero hlo hlt r (by
      apply Lp.ext
      filter_upwards [ae_restrict_mem (measurableSet_symE hlo),
        H1D.derivL2CLM_coeFn hlo hlt r 0 (Nat.zero_le r) (U_lift.2 n).1,
        H1D.derivL2CLM_coeFn hlo hlt r 0 (Nat.zero_le r) (α n.1 • Wre - β n.1 • Wim)] with y hy h1 h2
      rw [h1, h2, (hU_mode_pt y hy).1])
  · exact H1D.ext_of_derivL2_zero hlo hlt r (by
      apply Lp.ext
      filter_upwards [ae_restrict_mem (measurableSet_symE hlo),
        H1D.derivL2CLM_coeFn hlo hlt r 0 (Nat.zero_le r) (U_lift.2 n).2,
        H1D.derivL2CLM_coeFn hlo hlt r 0 (Nat.zero_le r) (-(β n.1 • Wre + α n.1 • Wim))] with y hy h1 h2
      rw [h1, h2, (hU_mode_pt y hy).2])

/-- Helper 2 for `liftZGal_hmJSq_le`: pure spectral power-of-`L` bound on a single mode `κ` with
`S.sigma κ 0 > (2/3 * S.lamC) / L^12` and `κ ≤ 3/2 * S.lamC`. -/
private lemma liftZGal_spectral_bounds {S : Shear} {c C : ℝ} (hS : GoodShear S c C) (r : ℕ) :
    ∃ (M_spec : ℝ) (E_spec : ℕ), 0 < M_spec ∧
      ∀ {L κ : ℝ}, 2 ≤ L → 0 < κ → κ ≤ 3 / 2 * S.lamC → (2 / 3 * S.lamC) / L ^ 12 < S.sigma κ 0 →
        S.Delta κ 0 < 0 ∧
        ∃ Wre Wim : H1D S.P.lo S.P.hi r,
          (1 ≤ r → ∀ y ∈ S.P.E,
            H1D.derivRep S.P.lo S.P.hi r Wre 0 y =
              (S.zOf κ 0)⁻¹ * waveFre S κ (S.zOf κ 0) (S.qOf κ 0) (S.pOf κ 0) y ∧
            H1D.derivRep S.P.lo S.P.hi r Wim 0 y =
              (S.zOf κ 0)⁻¹ * waveFim S κ (S.zOf κ 0) (S.qOf κ 0) (S.pOf κ 0) y) ∧
          evenSignL2CLM hS (H1D.derivL2CLM hS.strip.lo_pos hS.strip.lo_lt_hi r 0 Wre) = qOfL2 hS κ 0 ∧
          oddSignL2CLM hS (H1D.derivL2CLM hS.strip.lo_pos hS.strip.lo_lt_hi r 0 Wre) = 0 ∧
          evenSignL2CLM hS (H1D.derivL2CLM hS.strip.lo_pos hS.strip.lo_lt_hi r 0 Wim) = 0 ∧
          oddSignL2CLM hS (H1D.derivL2CLM hS.strip.lo_pos hS.strip.lo_lt_hi r 0 Wim) = pOfL2 hS κ 0 ∧
          S.zOf κ 0 * (‖Wre‖ + ‖Wim‖) ^ 2 ≤ M_spec * L ^ E_spec := by
  have hlamC_pos : 0 < S.lamC := (blocks_crossing hS 0 le_rfl).1
  obtain ⟨C_qp, hCqp_pos, hQP⟩ := crit_qP_norm_le hS
  obtain ⟨C_lift, hClift_pos, hLift⟩ := exists_eigenLiftH1D hS r
  set p_z : ℕ := (2 * r + 1) * r
  obtain ⟨K_sig, hKsig_eq⟩ : ∃ x : ℝ, x = C_qp * (√(3 / 2 * S.lamC) + 2) / (2 / 3 * S.lamC) := ⟨_, rfl⟩
  have hKsig_pos : 0 < K_sig := by rw [hKsig_eq]; positivity
  obtain ⟨C_k, hCk_eq⟩ : ∃ x : ℝ, x = max (K_sig ^ 2) 1 := ⟨_, rfl⟩
  have hCk_pos : 0 < C_k := by rw [hCk_eq]; exact lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  obtain ⟨C_el, hCel_eq⟩ : ∃ x : ℝ, x = 1 + 2 * max K_sig 1 := ⟨_, rfl⟩
  have hCel_pos : 0 < C_el := by rw [hCel_eq]; have : (1 : ℝ) ≤ max K_sig 1 := le_max_right _ _; linarith
  obtain ⟨C_z, hCz_eq⟩ : ∃ x : ℝ, x = C_qp * C_el := ⟨_, rfl⟩
  have hCz_pos : 0 < C_z := by rw [hCz_eq]; positivity
  obtain ⟨C_qp_f, hCqpf_eq⟩ : ∃ x : ℝ, x = C_qp * (1 + 9 / 4) * (1 + C_k) * C_el := ⟨_, rfl⟩
  have hCqpf_pos : 0 < C_qp_f := by rw [hCqpf_eq]; positivity
  obtain ⟨C_W, hCW_eq⟩ : ∃ x : ℝ, x = C_lift * (1 + C_z) ^ p_z * (1 + C_k) ^ (r + 1) * C_qp_f := ⟨_, rfl⟩
  have hCW_pos : 0 < C_W := by rw [hCW_eq]; positivity
  set E_W : ℕ := 12 * (p_z + 2 * (r + 1) + 4)
  refine ⟨C_z * C_W ^ 2, 12 + 2 * E_W, by positivity, ?_⟩
  intro L κ hL2 hκ hκ_le hsig_gt
  have hLpos : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hL12_ge1 : (1 : ℝ) ≤ L ^ 12 := one_le_pow₀ hL1
  have hL24_ge1 : (1 : ℝ) ≤ L ^ 24 := one_le_pow₀ hL1
  have hsig_pos : 0 < S.sigma κ 0 := lt_of_lt_of_le (by positivity) hsig_gt.le
  have hcrit_ex : ∃ z' q' P', S.IsCritical κ 0 z' q' P' := by
    by_contra hno
    have hz0 : S.zOf κ 0 = 0 := by unfold Shear.zOf; exact dite_eq_right_iff.2 fun h => absurd h hno
    have hs0 : S.sigma κ 0 = 0 := by unfold Shear.sigma; rw [hz0, mul_zero]
    linarith
  have hΔ : S.Delta κ 0 < 0 := (critical_iff hS κ 0 hκ le_rfl).1 hcrit_ex
  have htr := crit_triple_props hS hκ le_rfl hΔ
  have hz_pos : 0 < S.zOf κ 0 := htr.1
  have hcr := S.isCritical_choice κ 0 hcrit_ex
  obtain ⟨hqp_bd, hz_bd⟩ := hQP hκ le_rfl hΔ
  have hell_sqrt : ellRaw κ ≤ 1 + 2 / √κ := by
    unfold ellRaw
    have hlog : log (1 / κ) ≤ 2 / √κ := by
      have h1 : log (1 / κ) = 2 * log (√(1 / κ)) := by rw [Real.log_sqrt (by positivity)]; ring
      have h2 : log (√(1 / κ)) ≤ √(1 / κ) - 1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 (by positivity))
      have h3 : √(1 / κ) = 1 / √κ := by rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
      rw [h3] at h1 h2
      have h4 : 2 / √κ = 2 * (1 / √κ) := by ring
      linarith
    have hmax : max (log (1 / κ)) 0 ≤ 2 / √κ := max_le hlog (by positivity)
    linarith
  have hκz_bd : S.sigma κ 0 ≤ C_qp * (√(3 / 2 * S.lamC) + 2) * √κ := by
    have hκ_el : κ * ellRaw κ ≤ (√(3 / 2 * S.lamC) + 2) * √κ := by
      calc κ * ellRaw κ ≤ κ * (1 + 2 / √κ) := mul_le_mul_of_nonneg_left hell_sqrt hκ.le
        _ = (√κ + 2) * √κ := by
            have hs : √κ ≠ 0 := (Real.sqrt_pos.2 hκ).ne'
            have hsq : √κ * √κ = κ := Real.mul_self_sqrt hκ.le
            field_simp [hs]; linarith
        _ ≤ (√(3 / 2 * S.lamC) + 2) * √κ :=
            mul_le_mul_of_nonneg_right (by linarith [Real.sqrt_le_sqrt hκ_le]) (Real.sqrt_nonneg _)
    calc S.sigma κ 0 = κ * S.zOf κ 0 := rfl
      _ ≤ κ * (C_qp * (1 + 0) * ellRaw κ) := mul_le_mul_of_nonneg_left hz_bd hκ.le
      _ = C_qp * (κ * ellRaw κ) := by ring
      _ ≤ C_qp * ((√(3 / 2 * S.lamC) + 2) * √κ) := mul_le_mul_of_nonneg_left hκ_el hCqp_pos.le
      _ = C_qp * (√(3 / 2 * S.lamC) + 2) * √κ := by ring
  have hsqrtκ_inv : (√κ)⁻¹ ≤ K_sig * L ^ 12 := by
    have h1 : (2 / 3 * S.lamC) / L ^ 12 ≤ C_qp * (√(3 / 2 * S.lamC) + 2) * √κ := by linarith
    have h2 : 2 / 3 * S.lamC ≤ C_qp * (√(3 / 2 * S.lamC) + 2) * √κ * L ^ 12 := by
      rwa [div_le_iff₀ (by positivity : (0 : ℝ) < L ^ 12)] at h1
    rw [inv_le_iff_one_le_mul₀ (Real.sqrt_pos.2 hκ), hKsig_eq, mul_assoc, div_mul_eq_mul_div,
      one_le_div (by positivity)]
    linarith
  have hκ_inv : κ⁻¹ ≤ C_k * L ^ 24 := by
    have hsq : (√κ)⁻¹ ^ 2 = κ⁻¹ := by rw [inv_pow, Real.sq_sqrt hκ.le]
    rw [← hsq, hCk_eq]
    calc (√κ)⁻¹ ^ 2 ≤ (K_sig * L ^ 12) ^ 2 := pow_le_pow_left₀ (by positivity) hsqrtκ_inv 2
      _ = K_sig ^ 2 * L ^ 24 := by ring
      _ ≤ max (K_sig ^ 2) 1 * L ^ 24 := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  have hell_bd : ellRaw κ ≤ C_el * L ^ 12 := by
    rw [hCel_eq]
    calc ellRaw κ ≤ 1 + 2 * (√κ)⁻¹ := by simpa [div_eq_mul_inv] using hell_sqrt
      _ ≤ 1 + 2 * (K_sig * L ^ 12) := by linarith
      _ ≤ (1 + 2 * max K_sig 1) * L ^ 12 := by nlinarith [le_max_left K_sig 1, hL12_ge1]
  have hz_L : S.zOf κ 0 ≤ C_z * L ^ 12 := by
    rw [hCz_eq]
    calc S.zOf κ 0 ≤ C_qp * (1 + 0) * ellRaw κ := hz_bd
      _ = C_qp * ellRaw κ := by ring
      _ ≤ C_qp * (C_el * L ^ 12) := mul_le_mul_of_nonneg_left hell_bd hCqp_pos.le
      _ = C_qp * C_el * L ^ 12 := by ring
  have hzi_L : (S.zOf κ 0)⁻¹ ≤ (9 / 4 : ℝ) * L ^ 12 := by
    have h1 : (S.zOf κ 0)⁻¹ = κ / S.sigma κ 0 := by
      have : S.sigma κ 0 = κ * S.zOf κ 0 := rfl
      rw [this]; field_simp [hκ.ne', hz_pos.ne']
    rw [h1]
    calc κ / S.sigma κ 0 ≤ (3 / 2 * S.lamC) / ((2 / 3 * S.lamC) / L ^ 12) :=
          div_le_div₀ (by positivity) hκ_le (by positivity) hsig_gt.le
      _ = (9 / 4 : ℝ) * L ^ 12 := by field_simp [hlamC_pos.ne', hLpos.ne']; ring
  have hqp_L : ‖qOfL2 hS κ 0‖ + ‖pOfL2 hS κ 0‖ ≤ C_qp_f * L ^ 48 := by
    have h1 : 1 + (S.zOf κ 0)⁻¹ ≤ (1 + 9 / 4) * L ^ 12 := by nlinarith [hzi_L, hL12_ge1]
    have h2 : 1 + κ⁻¹ ≤ (1 + C_k) * L ^ 24 := by nlinarith [hκ_inv, hL24_ge1]
    calc ‖qOfL2 hS κ 0‖ + ‖pOfL2 hS κ 0‖
        ≤ C_qp * (1 + (S.zOf κ 0)⁻¹) * (1 + 0) * (1 + κ⁻¹) * ellRaw κ := hqp_bd
      _ = C_qp * (1 + (S.zOf κ 0)⁻¹) * (1 + κ⁻¹) * ellRaw κ := by ring
      _ ≤ C_qp * ((1 + 9 / 4) * L ^ 12) * ((1 + C_k) * L ^ 24) * (C_el * L ^ 12) := by
          have ha := mul_le_mul_of_nonneg_left h1 hCqp_pos.le
          have hb := mul_le_mul ha h2 (by positivity) (by positivity)
          exact mul_le_mul hb hell_bd (ellRaw_pos κ).le (by positivity)
      _ = C_qp_f * L ^ 48 := by rw [hCqpf_eq]; ring
  obtain ⟨Wre, Wim, _, _, hpt, _, _, hev_re, hodd_re, hev_im, hodd_im, hW_norm⟩ :=
    hLift hκ le_rfl htr.1 htr.2.2.1 htr.2.2.2.1
  have hW_L : ‖Wre‖ + ‖Wim‖ ≤ C_W * L ^ E_W := by
    have h1 : 1 + 0 + S.zOf κ 0 ≤ (1 + C_z) * L ^ 12 := by nlinarith [hz_L, hL12_ge1]
    have h2 : 1 + κ⁻¹ ≤ (1 + C_k) * L ^ 24 := by nlinarith [hκ_inv, hL24_ge1]
    have hp1 : (1 + 0 + S.zOf κ 0) ^ p_z ≤ (1 + C_z) ^ p_z * L ^ (12 * p_z) := by
      calc (1 + 0 + S.zOf κ 0) ^ p_z ≤ ((1 + C_z) * L ^ 12) ^ p_z := pow_le_pow_left₀ (by positivity) h1 p_z
        _ = (1 + C_z) ^ p_z * L ^ (12 * p_z) := by rw [mul_pow, ← pow_mul]
    have hp2 : (1 + κ⁻¹) ^ (r + 1) ≤ (1 + C_k) ^ (r + 1) * L ^ (24 * (r + 1)) := by
      calc (1 + κ⁻¹) ^ (r + 1) ≤ ((1 + C_k) * L ^ 24) ^ (r + 1) := pow_le_pow_left₀ (by positivity) h2 (r + 1)
        _ = (1 + C_k) ^ (r + 1) * L ^ (24 * (r + 1)) := by rw [mul_pow, ← pow_mul]
    have hexp : L ^ (12 * p_z) * L ^ (24 * (r + 1)) * L ^ 48 = L ^ E_W := by
      rw [← pow_add, ← pow_add]; congr 1; dsimp only [E_W]; omega
    calc ‖Wre‖ + ‖Wim‖
        ≤ C_lift * (1 + 0 + S.zOf κ 0) ^ p_z * (1 + κ⁻¹) ^ (r + 1) * (‖qOfL2 hS κ 0‖ + ‖pOfL2 hS κ 0‖) := hW_norm
      _ ≤ C_lift * ((1 + C_z) ^ p_z * L ^ (12 * p_z)) * ((1 + C_k) ^ (r + 1) * L ^ (24 * (r + 1))) *
            (C_qp_f * L ^ 48) := by
          have ha := mul_le_mul_of_nonneg_left hp1 hClift_pos.le
          have hb := mul_le_mul ha hp2 (by positivity) (by positivity)
          exact mul_le_mul hb hqp_L (by positivity) (by positivity)
      _ = (C_lift * (1 + C_z) ^ p_z * (1 + C_k) ^ (r + 1) * C_qp_f) *
            (L ^ (12 * p_z) * L ^ (24 * (r + 1)) * L ^ 48) := by ring
      _ = C_W * L ^ E_W := by rw [hexp, ← hCW_eq]
  refine ⟨hΔ, Wre, Wim, fun hr => eigenLiftH1D_eq_waveF hS hκ hcr (hpt hr), hev_re, hodd_re, hev_im, hodd_im, ?_⟩
  have hWsq : (‖Wre‖ + ‖Wim‖) ^ 2 ≤ C_W ^ 2 * L ^ (2 * E_W) := by
    calc (‖Wre‖ + ‖Wim‖) ^ 2 ≤ (C_W * L ^ E_W) ^ 2 := pow_le_pow_left₀ (by positivity) hW_L 2
      _ = C_W ^ 2 * L ^ (2 * E_W) := by rw [mul_pow, ← pow_mul, mul_comm E_W 2]
  calc S.zOf κ 0 * (‖Wre‖ + ‖Wim‖) ^ 2
      ≤ (C_z * L ^ 12) * (C_W ^ 2 * L ^ (2 * E_W)) := mul_le_mul hz_L hWsq (sq_nonneg _) (by positivity)
    _ = C_z * C_W ^ 2 * L ^ (12 + 2 * E_W) := by rw [pow_add]; ring

private lemma wtdH1DCLM_norm_sq_eq_even_odd {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    (r : ℕ) (u : H1D S.P.lo S.P.hi r) :
    ‖wtdH1DCLM hS.strip r u‖ ^ 2 =
      ‖evenSignL2CLM hS (H1D.derivL2CLM hS.strip.lo_pos hS.strip.lo_lt_hi r 0 u)‖ ^ 2 +
      ‖oddSignL2CLM hS (H1D.derivL2CLM hS.strip.lo_pos hS.strip.lo_lt_hi r 0 u)‖ ^ 2 := by
  have hP := hS.strip
  have hlo := hP.lo_pos
  have hlt := hP.lo_lt_hi
  rw [evenSign_oddSign_norm_sq_add hS, L2E_norm_sq_eq_symE hlo]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem (measurableSet_symE hlo), wtdH1DCLM_coeFn hP r u,
    H1D.derivL2CLM_coeFn hlo hlt r 0 (Nat.zero_le r) u] with y hy hw hd
  rw [hw, hd]
  have hne0 : y ≠ 0 := by
    intro h0; rw [h0] at hy; rw [symE_eq_union hlo] at hy
    rcases hy with h | h <;> linarith [h.1, h.2, hlo]
  have hsign2 : Real.sign y ^ 2 = 1 := by
    rcases lt_or_gt_of_ne hne0 with h | h
    · simp [Real.sign_of_neg h]
    · simp [Real.sign_of_pos h]
  calc (Real.sign y * S.P.φ y * H1D.derivRep S.P.lo S.P.hi r u 0 y) ^ 2
      = Real.sign y ^ 2 * (S.P.φ y * H1D.derivRep S.P.lo S.P.hi r u 0 y) ^ 2 := by ring
    _ = (S.P.φ y * H1D.derivRep S.P.lo S.P.hi r u 0 y) ^ 2 := by rw [hsign2, one_mul]

private lemma sq_sum_pair_le (a b w1 w2 : ℝ) (hw1 : 0 ≤ w1) (hw2 : 0 ≤ w2) :
    (|a| * w1 + |b| * w2) ^ 2 + (|b| * w1 + |a| * w2) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) * (w1 + w2) ^ 2 := by
  have h1 : (|a| * w1 + |b| * w2) ^ 2 + (|b| * w1 + |a| * w2) ^ 2 =
      (a ^ 2 + b ^ 2) * (w1 ^ 2 + w2 ^ 2) + 4 * |a| * |b| * w1 * w2 := by
    have ha : |a| ^ 2 = a ^ 2 := sq_abs a
    have hb : |b| ^ 2 = b ^ 2 := sq_abs b
    linear_combination (w1 ^ 2 + w2 ^ 2) * ha + (w1 ^ 2 + w2 ^ 2) * hb
  have h2 : 2 * |a| * |b| ≤ a ^ 2 + b ^ 2 := by
    have ha : |a| ^ 2 = a ^ 2 := sq_abs a
    have hb : |b| ^ 2 = b ^ 2 := sq_abs b
    nlinarith [sq_nonneg (|a| - |b|)]
  have h3 : 4 * |a| * |b| * w1 * w2 ≤ 2 * (a ^ 2 + b ^ 2) * (w1 * w2) := by
    have := mul_le_mul_of_nonneg_right h2 (mul_nonneg hw1 hw2)
    linarith
  nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg w1, sq_nonneg w2, mul_nonneg hw1 hw2]

/-- **Uniform-in-`(N, K)` power-of-`L` `H^r` bound on `U_lift` in terms of `∫ ranP^2`:**
for any `U_lift : FullGalH S.P.lo S.P.hi K r` synthesizing `liftZ S lamf N Ap α β` and supported
on `Ap`, `fullGalHmJSq r r U_lift ≤ (lv.L ^ C_lift_exp)^2 * ∫ (ranP S lamf N Ap α β)^2 ∂cylMeasure`! -/
theorem liftZGal_hmJSq_le {S : Shear} {c C : ℝ} (hS : GoodShear S c C) (r : ℕ) (hr : 1 ≤ r) :
    ∃ (C_exp L_l : ℝ), 0 ≤ C_exp ∧ 2 ≤ L_l ∧
      ∀ {lv : Level} {lamf : ℝ} {q Pv : ℝ → ℝ} {N K : ℕ} {Ap : Finset ℕ}
        (α β : ℕ → ℝ) (U_lift : FullGalH S.P.lo S.P.hi K r),
        L_l ≤ lv.L → LevelOK lv → Tuned S lv.L lamf q Pv →
        1 ≤ N → 3 * N / 2 ≤ K → ApStrict S lv lamf N Ap →
        (∀ p : ℝ × ℝ, p.2 ∈ S.P.E → fullGalSynth N K r U_lift p = liftZ S lamf N Ap α β p) →
        (U_lift.1 = 0 ∧ ∀ n : {n : ℕ // n ∈ Finset.Icc 1 K}, n.1 ∉ Ap → U_lift.2 n = 0) →
        fullGalHmJSq hS.strip.lo_pos hS.strip.lo_lt_hi N K r r r U_lift ≤
          (lv.L ^ C_exp) ^ 2 * ∫ p, ranP S lamf N Ap α β p ^ 2 ∂(cylMeasure (N : ℝ) S.P) := by
  have hP := hS.strip
  have hlo := hP.lo_pos
  have hlt := hP.lo_lt_hi
  have hlamC_pos : 0 < S.lamC := (blocks_crossing hS 0 le_rfl).1
  obtain ⟨L_lam, hLam⟩ := tuned_lamf_ge_two_thirds hS
  obtain ⟨M_spec, E_spec, hMspec_pos, hSpec⟩ := liftZGal_spectral_bounds hS r
  obtain ⟨C_d, hCd_eq⟩ : ∃ x : ℝ, x = (∑ k ∈ Finset.range (r + 1), ‖H1D.derivL2CLM hlo hlt r k‖) + 1 := ⟨_, rfl⟩
  have hCd_pos : 0 < C_d := by
    rw [hCd_eq]
    have : 0 ≤ ∑ k ∈ Finset.range (r + 1), ‖H1D.derivL2CLM hlo hlt r k‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    linarith
  have hderiv_le : ∀ b ≤ r, ∀ u : H1D S.P.lo S.P.hi r, ‖H1D.derivL2CLM hlo hlt r b u‖ ≤ C_d * ‖u‖ := fun b hb u => by
    have hle : ‖H1D.derivL2CLM hlo hlt r b‖ ≤ C_d := by
      rw [hCd_eq]
      have h1 := Finset.single_le_sum (f := fun k => ‖H1D.derivL2CLM hlo hlt r k‖) (fun _ _ => norm_nonneg _)
        (Finset.mem_range.2 (Nat.lt_succ_of_le hb))
      linarith
    exact ((H1D.derivL2CLM hlo hlt r b).le_opNorm u).trans (mul_le_mul_of_nonneg_right hle (norm_nonneg u))
  obtain ⟨C_all, hCall_eq⟩ : ∃ x : ℝ, x = ((r + 1 : ℝ) ^ 2) * (3 / 2 : ℝ) ^ (2 * r) * (C_d ^ 2 * M_spec) + 1 := ⟨_, rfl⟩
  set N_exp : ℕ := E_spec + 1
  set L_l : ℝ := max (max L_lam 2) C_all
  have hLl2 : 2 ≤ L_l := (le_max_right L_lam 2).trans (le_max_left _ _)
  refine ⟨(N_exp : ℝ), L_l, Nat.cast_nonneg N_exp, hLl2, ?_⟩
  intro lv lamf q Pv N K Ap α β U_lift hL _hLv hT hN hK hAp hU_eq hU_supp
  have hL2 : 2 ≤ lv.L := hLl2.trans hL
  have hLpos : 0 < lv.L := by linarith
  have hL1 : 1 ≤ lv.L := by linarith
  have hCall_le : C_all ≤ lv.L := (le_max_right _ _).trans hL
  have hlamf_ge : 2 / 3 * S.lamC ≤ lamf := hLam.2 (((le_max_left L_lam 2).trans (le_max_left _ _)).trans hL) hT
  have hlamf_lt : lamf < S.lamC := hT.lt
  have hlamf_pos : 0 < lamf := by linarith
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  have hpiN_pos : 0 < π * (N : ℝ) := by positivity
  have hμ0 : 0 < (lv.L ^ 12)⁻¹ := by positivity
  have hμ : (lv.L ^ 12)⁻¹ < 1 / 4 := by
    have h4 : (4 : ℝ) < lv.L ^ 12 := by
      have : (2 : ℝ) ^ 12 ≤ lv.L ^ 12 := pow_le_pow_left₀ (by norm_num) hL2 12
      norm_num at this; linarith
    rw [inv_lt_iff_one_lt_mul₀ (by positivity)]; linarith
  obtain ⟨hAp_TO, _, hAp_Icc⟩ := apStrict_subset_T_union_Opos hS hN hLpos hlamf_ge hμ0 hμ hK hAp
  -- Connect `fullGalWtdDxSq 0 U_lift = ∫ ranP^2 ∂cylMeasure`
  have hwtd0_eq_ranP : fullGalWtdDxSq hP N K r 0 U_lift =
      ∫ p, ranP S lamf N Ap α β p ^ 2 ∂(cylMeasure (N : ℝ) S.P) := by
    have hran := (ranP_L2_sq_and_hmLe0 hS hN hr hlamf_pos hLpos hlamf_ge hμ0 hμ hK hAp α β U_lift hU_eq hU_supp).1
    rw [hran]
    unfold fullGalWtdDxSq
    rw [ite_eq_left rfl, hU_supp.1, map_zero, norm_zero, zero_pow two_ne_zero, mul_zero, zero_add]
    refine congrArg (fun z : ℝ => π * (N : ℝ) * z) ?_
    simp only [mul_zero, pow_zero, one_mul]
    set T := bandTFinset N (lv.L ^ 12)⁻¹
    set O := bandOposFinset N (lv.L ^ 12)⁻¹
    have hT_sub := bandTFinset_subset_Icc hN hμ0 hμ hK
    have hO_sub := bandOposFinset_subset_Icc (μ := (lv.L ^ 12)⁻¹) hK
    have hTO_disj : Disjoint T O := (disjoint_bandT_bandO N (lv.L ^ 12)⁻¹).mono_right (Finset.erase_subset 0 _)
    have hnorm_vec : ∀ (B : Finset ℕ) (hB : B ⊆ Finset.Icc 1 K),
        ‖fullGalToModeVec hP K r B hB U_lift‖ ^ 2 =
          ∑ n : {n : ℕ // n ∈ B}, (‖wtdH1DCLM hP r (U_lift.2 ⟨n.1, hB n.2⟩).1‖ ^ 2 +
            ‖wtdH1DCLM hP r (U_lift.2 ⟨n.1, hB n.2⟩).2‖ ^ 2) := fun B hB => by
      rw [PiLp.norm_sq_eq_of_L2]
      refine Finset.sum_congr rfl fun n _ => ?_
      exact WithLp.prod_norm_sq_eq_of_L2 (fullGalToModeVec hP K r B hB U_lift n)
    rw [hnorm_vec T hT_sub, hnorm_vec O hO_sub]
    have hsum_set : ∀ (B : Finset ℕ) (hB : B ⊆ Finset.Icc 1 K),
        (∑ n : {n : ℕ // n ∈ B}, (‖wtdH1DCLM hP r (U_lift.2 ⟨n.1, hB n.2⟩).1‖ ^ 2 +
          ‖wtdH1DCLM hP r (U_lift.2 ⟨n.1, hB n.2⟩).2‖ ^ 2)) =
        ∑ n ∈ B, (if h : n ∈ Finset.Icc 1 K then
          ‖wtdH1DCLM hP r (U_lift.2 ⟨n, h⟩).1‖ ^ 2 + ‖wtdH1DCLM hP r (U_lift.2 ⟨n, h⟩).2‖ ^ 2 else 0) := fun B hB => by
      rw [Finset.univ_eq_attach, ← Finset.sum_attach B]
      refine Finset.sum_congr rfl fun n _ => by simp only [dite_eq_left (hB n.2)]
    rw [hsum_set T hT_sub, hsum_set O hO_sub, ← Finset.sum_union hTO_disj]
    have hLHS_eq : (∑ n : {n : ℕ // n ∈ Finset.Icc 1 K},
          (‖wtdH1DCLM hP r (U_lift.2 n).1‖ ^ 2 + ‖wtdH1DCLM hP r (U_lift.2 n).2‖ ^ 2)) =
        ∑ n ∈ Finset.Icc 1 K, (if h : n ∈ Finset.Icc 1 K then
          ‖wtdH1DCLM hP r (U_lift.2 ⟨n, h⟩).1‖ ^ 2 + ‖wtdH1DCLM hP r (U_lift.2 ⟨n, h⟩).2‖ ^ 2 else 0) := by
      rw [Finset.univ_eq_attach, ← Finset.sum_attach (Finset.Icc 1 K)]
      refine Finset.sum_congr rfl fun n _ => by simp only [dite_eq_left n.2]
    rw [hLHS_eq]
    symm
    refine Finset.sum_subset (Finset.union_subset hT_sub hO_sub) fun n hn hnot => ?_
    have hnotAp : n ∉ Ap := fun h => hnot (hAp_TO h)
    simp only [dite_eq_left hn]
    have h0 : U_lift.2 ⟨n, hn⟩ = 0 := hU_supp.2 ⟨n, hn⟩ hnotAp
    rw [h0]; simp
  -- Mode-by-mode bound on `U_lift.2 n` using `liftZGal_mode_identify` + `liftZGal_spectral_bounds`!
  have hmode_bd : ∀ n : {n : ℕ // n ∈ Finset.Icc 1 K}, ∀ b ≤ r,
      ‖H1D.derivL2CLM hlo hlt r b (U_lift.2 n).1‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt r b (U_lift.2 n).2‖ ^ 2 ≤
        (C_d ^ 2 * M_spec * lv.L ^ E_spec) *
          (‖wtdH1DCLM hP r (U_lift.2 n).1‖ ^ 2 + ‖wtdH1DCLM hP r (U_lift.2 n).2‖ ^ 2) := by
    intro n b hb
    by_cases hnAp : n.1 ∈ Ap
    · set κ : ℝ := lamf * (n.1 : ℝ) / (N : ℝ)
      have hn1 : 1 ≤ n.1 := ((hAp n.1).1 hnAp).1
      have hκ : 0 < κ := by positivity
      have hAp_ok : ApOK S lv lamf N Ap := fun k hk => ⟨((hAp k).1 hk).1, ((hAp k).1 hk).2.le⟩
      have h2n : 2 * n.1 ≤ 3 * N := apOK_le_three_halves hS hN hLpos hlamf_ge hn1 (hAp_ok n.1 hnAp).2
      have hratio_le : (n.1 : ℝ) / (N : ℝ) ≤ 3 / 2 := by
        rw [div_le_iff₀ hNpos]
        have h2nR : (2 : ℝ) * (n.1 : ℝ) ≤ 3 * (N : ℝ) := by exact_mod_cast h2n
        linarith
      have hκ_le : κ ≤ 3 / 2 * S.lamC := by dsimp only [κ]; rw [mul_div_assoc]; nlinarith [hlamf_lt, hlamf_pos]
      have hsig_gt : (2 / 3 * S.lamC) / lv.L ^ 12 < S.sigma κ 0 :=
        lt_of_le_of_lt (div_le_div_of_nonneg_right hlamf_ge (by positivity)) ((hAp n.1).1 hnAp).2
      obtain ⟨hΔ, Wre, Wim, hW_wave, hev_re, hodd_re, hev_im, hodd_im, hzW_le⟩ :=
        hSpec hL2 hκ hκ_le hsig_gt
      have htr := crit_triple_props hS hκ le_rfl hΔ
      have hz_pos : 0 < S.zOf κ 0 := htr.1
      obtain ⟨hU1_eq, hU2_eq⟩ := liftZGal_mode_identify hS hN hr hAp_Icc α β U_lift hU_eq hnAp (hW_wave hr)
      have hwtd_sum : ‖wtdH1DCLM hP r (U_lift.2 n).1‖ ^ 2 + ‖wtdH1DCLM hP r (U_lift.2 n).2‖ ^ 2 =
          (α n.1 ^ 2 + β n.1 ^ 2) * (‖qOfL2 hS κ 0‖ ^ 2 + ‖pOfL2 hS κ 0‖ ^ 2) := by
        rw [wtdH1DCLM_norm_sq_eq_even_odd hS r, wtdH1DCLM_norm_sq_eq_even_odd hS r, hU1_eq, hU2_eq]
        simp only [map_sub, map_neg, map_add, map_smul, hev_re, hodd_re, hev_im, hodd_im,
          smul_zero, sub_zero, zero_sub, zero_add, add_zero, norm_neg, norm_smul, Real.norm_eq_abs,
          mul_pow, sq_abs]
        ring
      have hqP_lo : 2 * (S.zOf κ 0)⁻¹ ≤ ‖qOfL2 hS κ 0‖ ^ 2 + ‖pOfL2 hS κ 0‖ ^ 2 := by
        have h1 : (S.zOf κ 0)⁻¹ ≤ ‖qOfL2 hS κ 0‖ * ‖pOfL2 hS κ 0‖ := by
          rw [← htr.2.2.2.2.2.2.1]; exact le_trans (le_abs_self _) (abs_real_inner_le_norm _ _)
        nlinarith [sq_nonneg (‖qOfL2 hS κ 0‖ - ‖pOfL2 hS κ 0‖)]
      have hαβ_le : 2 * (α n.1 ^ 2 + β n.1 ^ 2) ≤
          S.zOf κ 0 * (‖wtdH1DCLM hP r (U_lift.2 n).1‖ ^ 2 + ‖wtdH1DCLM hP r (U_lift.2 n).2‖ ^ 2) := by
        rw [hwtd_sum]
        have h1 : 2 * (S.zOf κ 0)⁻¹ * (α n.1 ^ 2 + β n.1 ^ 2) ≤
            (α n.1 ^ 2 + β n.1 ^ 2) * (‖qOfL2 hS κ 0‖ ^ 2 + ‖pOfL2 hS κ 0‖ ^ 2) := by
          nlinarith [sq_nonneg (α n.1), sq_nonneg (β n.1)]
        have h2 := mul_le_mul_of_nonneg_left h1 hz_pos.le
        have h3 : S.zOf κ 0 * (2 * (S.zOf κ 0)⁻¹ * (α n.1 ^ 2 + β n.1 ^ 2)) = 2 * (α n.1 ^ 2 + β n.1 ^ 2) := by
          field_simp [hz_pos.ne']
        linarith
      have hd1 : ‖H1D.derivL2CLM hlo hlt r b (U_lift.2 n).1‖ ≤ C_d * (|α n.1| * ‖Wre‖ + |β n.1| * ‖Wim‖) := by
        calc ‖H1D.derivL2CLM hlo hlt r b (U_lift.2 n).1‖
            ≤ C_d * ‖(U_lift.2 n).1‖ := hderiv_le b hb _
          _ = C_d * ‖α n.1 • Wre - β n.1 • Wim‖ := by rw [hU1_eq]
          _ ≤ C_d * (‖α n.1 • Wre‖ + ‖β n.1 • Wim‖) := mul_le_mul_of_nonneg_left (norm_sub_le _ _) hCd_pos.le
          _ = C_d * (|α n.1| * ‖Wre‖ + |β n.1| * ‖Wim‖) := by simp [norm_smul]
      have hd2 : ‖H1D.derivL2CLM hlo hlt r b (U_lift.2 n).2‖ ≤ C_d * (|β n.1| * ‖Wre‖ + |α n.1| * ‖Wim‖) := by
        calc ‖H1D.derivL2CLM hlo hlt r b (U_lift.2 n).2‖
            ≤ C_d * ‖(U_lift.2 n).2‖ := hderiv_le b hb _
          _ = C_d * ‖-(β n.1 • Wre + α n.1 • Wim)‖ := by rw [hU2_eq]
          _ = C_d * ‖β n.1 • Wre + α n.1 • Wim‖ := by rw [norm_neg]
          _ ≤ C_d * (‖β n.1 • Wre‖ + ‖α n.1 • Wim‖) := mul_le_mul_of_nonneg_left (norm_add_le _ _) hCd_pos.le
          _ = C_d * (|β n.1| * ‖Wre‖ + |α n.1| * ‖Wim‖) := by simp [norm_smul]
      have hsq_sum : ‖H1D.derivL2CLM hlo hlt r b (U_lift.2 n).1‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt r b (U_lift.2 n).2‖ ^ 2 ≤
          C_d ^ 2 * (2 * (α n.1 ^ 2 + β n.1 ^ 2) * (‖Wre‖ + ‖Wim‖) ^ 2) := by
        have h1 : ‖H1D.derivL2CLM hlo hlt r b (U_lift.2 n).1‖ ^ 2 ≤ C_d ^ 2 * (|α n.1| * ‖Wre‖ + |β n.1| * ‖Wim‖) ^ 2 := by
          rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hd1 2
        have h2 : ‖H1D.derivL2CLM hlo hlt r b (U_lift.2 n).2‖ ^ 2 ≤ C_d ^ 2 * (|β n.1| * ‖Wre‖ + |α n.1| * ‖Wim‖) ^ 2 := by
          rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hd2 2
        have halg := sq_sum_pair_le (α n.1) (β n.1) ‖Wre‖ ‖Wim‖ (norm_nonneg Wre) (norm_nonneg Wim)
        calc _ ≤ C_d ^ 2 * ((|α n.1| * ‖Wre‖ + |β n.1| * ‖Wim‖) ^ 2 + (|β n.1| * ‖Wre‖ + |α n.1| * ‖Wim‖) ^ 2) := by linarith
          _ ≤ C_d ^ 2 * (2 * (α n.1 ^ 2 + β n.1 ^ 2) * (‖Wre‖ + ‖Wim‖) ^ 2) :=
              mul_le_mul_of_nonneg_left halg (sq_nonneg _)
      calc ‖H1D.derivL2CLM hlo hlt r b (U_lift.2 n).1‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt r b (U_lift.2 n).2‖ ^ 2
          ≤ C_d ^ 2 * (2 * (α n.1 ^ 2 + β n.1 ^ 2) * (‖Wre‖ + ‖Wim‖) ^ 2) := hsq_sum
        _ ≤ C_d ^ 2 * ((S.zOf κ 0 * (‖wtdH1DCLM hP r (U_lift.2 n).1‖ ^ 2 + ‖wtdH1DCLM hP r (U_lift.2 n).2‖ ^ 2)) * (‖Wre‖ + ‖Wim‖) ^ 2) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hαβ_le (sq_nonneg _)) (sq_nonneg _)
        _ = (C_d ^ 2 * (S.zOf κ 0 * (‖Wre‖ + ‖Wim‖) ^ 2)) * (‖wtdH1DCLM hP r (U_lift.2 n).1‖ ^ 2 + ‖wtdH1DCLM hP r (U_lift.2 n).2‖ ^ 2) := by ring
        _ ≤ (C_d ^ 2 * M_spec * lv.L ^ E_spec) * (‖wtdH1DCLM hP r (U_lift.2 n).1‖ ^ 2 + ‖wtdH1DCLM hP r (U_lift.2 n).2‖ ^ 2) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hzW_le (sq_nonneg _)
    · have h0 := hU_supp.2 n hnAp
      rw [h0]; simp
  have hdxy_bd : ∀ a ≤ r, ∀ b ≤ r,
      fullGalDxySq hlo hlt N K r a b U_lift ≤
        ((3 / 2 : ℝ) ^ (2 * r) * (C_d ^ 2 * M_spec * lv.L ^ E_spec)) * fullGalWtdDxSq hP N K r 0 U_lift := by
    intro a ha b hb
    unfold fullGalDxySq fullGalWtdDxSq
    rw [hU_supp.1, map_zero, norm_zero, zero_pow two_ne_zero, mul_zero, ite_self, zero_add]
    rw [ite_eq_left rfl, map_zero, norm_zero, zero_pow two_ne_zero, mul_zero, zero_add]
    simp only [mul_zero, pow_zero, one_mul]
    calc π * (N : ℝ) * ∑ n : {n : ℕ // n ∈ Finset.Icc 1 K},
          ((n.1 : ℝ) / (N : ℝ)) ^ (2 * a) *
            (‖H1D.derivL2CLM hlo hlt r b (U_lift.2 n).1‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt r b (U_lift.2 n).2‖ ^ 2)
        ≤ π * (N : ℝ) * ∑ n : {n : ℕ // n ∈ Finset.Icc 1 K},
          (((3 / 2 : ℝ) ^ (2 * r) * (C_d ^ 2 * M_spec * lv.L ^ E_spec)) *
            (‖wtdH1DCLM hP r (U_lift.2 n).1‖ ^ 2 + ‖wtdH1DCLM hP r (U_lift.2 n).2‖ ^ 2)) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ => ?_) hpiN_pos.le
          by_cases hnAp : n.1 ∈ Ap
          · have hn1 : 1 ≤ n.1 := ((hAp n.1).1 hnAp).1
            have hAp_ok : ApOK S lv lamf N Ap := fun k hk => ⟨((hAp k).1 hk).1, ((hAp k).1 hk).2.le⟩
            have h2n : 2 * n.1 ≤ 3 * N := apOK_le_three_halves hS hN hLpos hlamf_ge hn1 (hAp_ok n.1 hnAp).2
            have hratio_le : (n.1 : ℝ) / (N : ℝ) ≤ 3 / 2 := by
              rw [div_le_iff₀ hNpos]
              have h2nR : (2 : ℝ) * (n.1 : ℝ) ≤ 3 * (N : ℝ) := by exact_mod_cast h2n
              linarith
            have hpow_le : ((n.1 : ℝ) / (N : ℝ)) ^ (2 * a) ≤ (3 / 2 : ℝ) ^ (2 * r) := by
              calc ((n.1 : ℝ) / (N : ℝ)) ^ (2 * a) ≤ (3 / 2 : ℝ) ^ (2 * a) := pow_le_pow_left₀ (by positivity) hratio_le _
                _ ≤ (3 / 2 : ℝ) ^ (2 * r) := pow_le_pow_right₀ (by norm_num) (by omega)
            calc ((n.1 : ℝ) / (N : ℝ)) ^ (2 * a) *
                  (‖H1D.derivL2CLM hlo hlt r b (U_lift.2 n).1‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt r b (U_lift.2 n).2‖ ^ 2)
                ≤ (3 / 2 : ℝ) ^ (2 * r) *
                  ((C_d ^ 2 * M_spec * lv.L ^ E_spec) * (‖wtdH1DCLM hP r (U_lift.2 n).1‖ ^ 2 + ‖wtdH1DCLM hP r (U_lift.2 n).2‖ ^ 2)) :=
                  mul_le_mul hpow_le (hmode_bd n b hb) (by positivity) (by positivity)
              _ = ((3 / 2 : ℝ) ^ (2 * r) * (C_d ^ 2 * M_spec * lv.L ^ E_spec)) *
                    (‖wtdH1DCLM hP r (U_lift.2 n).1‖ ^ 2 + ‖wtdH1DCLM hP r (U_lift.2 n).2‖ ^ 2) := by ring
          · have h0 := hU_supp.2 n hnAp
            rw [h0]; simp
      _ = ((3 / 2 : ℝ) ^ (2 * r) * (C_d ^ 2 * M_spec * lv.L ^ E_spec)) *
          (π * (N : ℝ) * ∑ n : {n : ℕ // n ∈ Finset.Icc 1 K},
            (‖wtdH1DCLM hP r (U_lift.2 n).1‖ ^ 2 + ‖wtdH1DCLM hP r (U_lift.2 n).2‖ ^ 2)) := by
          rw [← Finset.mul_sum]; ring
  rw [← hwtd0_eq_ranP]
  unfold fullGalHmJSq
  have hsum_le : ∑ a ∈ Finset.range (r + 1), ∑ b ∈ Finset.range (min r (r - a) + 1), fullGalDxySq hlo hlt N K r a b U_lift ≤
      ((r + 1 : ℝ) ^ 2) * ((3 / 2 : ℝ) ^ (2 * r) * (C_d ^ 2 * M_spec * lv.L ^ E_spec)) * fullGalWtdDxSq hP N K r 0 U_lift := by
    calc ∑ a ∈ Finset.range (r + 1), ∑ b ∈ Finset.range (min r (r - a) + 1), fullGalDxySq hlo hlt N K r a b U_lift
        ≤ ∑ a ∈ Finset.range (r + 1), ∑ _b ∈ Finset.range (min r (r - a) + 1),
            ((3 / 2 : ℝ) ^ (2 * r) * (C_d ^ 2 * M_spec * lv.L ^ E_spec)) * fullGalWtdDxSq hP N K r 0 U_lift :=
          Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb =>
            hdxy_bd a (Nat.lt_succ_iff.1 (Finset.mem_range.1 ha)) b (by rw [Finset.mem_range] at hb; omega)
      _ ≤ ∑ _a ∈ Finset.range (r + 1), ((r + 1 : ℝ) *
            (((3 / 2 : ℝ) ^ (2 * r) * (C_d ^ 2 * M_spec * lv.L ^ E_spec)) * fullGalWtdDxSq hP N K r 0 U_lift)) := by
          refine Finset.sum_le_sum fun a _ => ?_
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          refine mul_le_mul_of_nonneg_right ?_
            (mul_nonneg (by positivity) (fullGalWtdDxSq_nonneg hP N K r 0 U_lift))
          exact_mod_cast (by omega : min r (r - a) + 1 ≤ r + 1)
      _ = ((r + 1 : ℝ) ^ 2) * ((3 / 2 : ℝ) ^ (2 * r) * (C_d ^ 2 * M_spec * lv.L ^ E_spec)) * fullGalWtdDxSq hP N K r 0 U_lift := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
  refine hsum_le.trans (mul_le_mul_of_nonneg_right ?_ (fullGalWtdDxSq_nonneg hP N K r 0 U_lift))
  have hrpow : (lv.L ^ (N_exp : ℝ)) ^ 2 = lv.L ^ (2 * N_exp) := by rw [Real.rpow_natCast, ← pow_mul, mul_comm]
  rw [hrpow]
  have hfac_le : ((r + 1 : ℝ) ^ 2) * (3 / 2 : ℝ) ^ (2 * r) * (C_d ^ 2 * M_spec) ≤ lv.L ^ 2 := by
    have h1 : ((r + 1 : ℝ) ^ 2) * (3 / 2 : ℝ) ^ (2 * r) * (C_d ^ 2 * M_spec) ≤ C_all := by
      rw [hCall_eq]; linarith only []
    have h2 : lv.L ≤ lv.L ^ 2 := by
      simpa only [pow_two, mul_one] using mul_le_mul_of_nonneg_left hL1 hLpos.le
    exact (h1.trans hCall_le).trans h2
  have hLexp_le : lv.L ^ (2 + E_spec) ≤ lv.L ^ (2 * N_exp) := pow_le_pow_right₀ hL1 (by dsimp only [N_exp]; omega)
  calc ((r + 1 : ℝ) ^ 2) * ((3 / 2 : ℝ) ^ (2 * r) * (C_d ^ 2 * M_spec * lv.L ^ E_spec))
      = (((r + 1 : ℝ) ^ 2) * (3 / 2 : ℝ) ^ (2 * r) * (C_d ^ 2 * M_spec)) * lv.L ^ E_spec := by ring
    _ ≤ lv.L ^ 2 * lv.L ^ E_spec := mul_le_mul_of_nonneg_right hfac_le (by positivity)
    _ = lv.L ^ (2 + E_spec) := (pow_add _ _ _).symm
    _ ≤ lv.L ^ (2 * N_exp) := hLexp_le

end SQG.TermClose
