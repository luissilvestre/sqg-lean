/-
Torus Galerkin engine (`0 ≤ n ≤ K`, period `2π`) for `SQG.first_graph` (`sqg.tex` §11.5):

1. **Galerkin Space `TorusGal a K r`** (`0 < a < π / 4`, `hi = π - a`, `1 ≤ r`):
   mode `0` + cosine/sine modes `1 ≤ n ≤ K` in `H1D a (π - a) r`, using `WaveMode.modeFun`
   (`-(A_n cos(nx)) + B_n sin(nx)`) so that `flatLT` matches `torusModeOp` and `IsPairSol`
   sign-for-sign!
2. **Synthesis, Projection, Horizontal Derivative, Parity (`IsOddTorusGal`), and Exact Parseval:**
   - `torusGalSynth`: `PerX 1`, `ContinuousOn`, zero outside `symE a (π - a)`, `IsOddTorusGal → OddGraph`.
   - `torusGalProj`: canonical `H1D` mode extraction (`cylMode0`, `-cylModeC`, `cylModeS`),
     left-inverse to `torusGalSynth`, preserving `IsOddTorusGal`, `AEStronglyMeasurable` in time.
   - `torusGalDxCLM`, `torusGalDerivModes`, `torusGalSynthL2`, `torusGalNormSqJ`:
     exact `HasWeakDxy` + Parseval isometry (`HmLeJ 1 P m J` with constant `1`!).
3. **Exact `L²` Transport Pairing and Modewise `flatLT` / `SquareFam` Bounds:**
   - `torusGalTransport_weak_split` and `torusGalTransport_L2_pairing_bound` (`4 ≤ r`, `c = csm + cr`).
   - `squareFam_opD_opK_sub_U_L2`: `‖k * (opD k 0 e - |U| e)‖_{L²} ≤ C ‖e‖_{L²}` and
     `‖k * (opK k 0 g - |U| g)‖_{L²} ≤ C ‖g‖_{L²}` uniformly in `μ ∈ Ioc 0 μ₀` and `k ≥ 1`
     (from `flatT0_triangular_L2`!).
   - `flatLT_torusGalSynth_props`: exact modewise action of `flatLT` on `IsOddTorusGal` elements
     and `H^{m, J}` / `H^r` triangular bounds from `flatT0_triangular_L2`.
-/
import Sqg.Strip.NonlinClose2.TorusOpBounds
import Sqg.Strip.Cyl.HighEnergy

set_option maxSynthPendingDepth 3

open Real Set MeasureTheory Filter Topology
open scoped ContDiff RealInnerProductSpace NNReal BigOperators Classical

noncomputable section

namespace SQG.NonlinClose2

open SQG SQG.Cyl SQG.PassageAux

/-! ### Private Finset Sum Helpers -/

private lemma cont_sum_tg {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ k ∈ s, Continuous (f k)) : Continuous (fun x => ∑ k ∈ s, f k x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have hfun : (fun x => ∑ k ∈ insert a s, f k x) = fun x => f a x + ∑ k ∈ s, f k x :=
      funext fun x => Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun k hk => hf k (Finset.mem_insert_of_mem hk))

private lemma contOn_sum_tg {ι α : Type*} [TopologicalSpace α] {S : Set α} (s : Finset ι) {f : ι → α → ℝ}
    (hf : ∀ k ∈ s, ContinuousOn (f k) S) : ContinuousOn (fun x => ∑ k ∈ s, f k x) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a s ha ih =>
    have hfun : (fun x => ∑ k ∈ insert a s, f k x) = fun x => f a x + ∑ k ∈ s, f k x :=
      funext fun x => Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun k hk => hf k (Finset.mem_insert_of_mem hk))

private lemma intervalIntegrable_sum_tg {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {a b : ℝ}
    (hf : ∀ k ∈ s, IntervalIntegrable (f k) volume a b) :
    IntervalIntegrable (fun x => ∑ k ∈ s, f k x) volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert c s hc ih =>
    have hfun : (fun x => ∑ k ∈ insert c s, f k x) = fun x => f c x + ∑ k ∈ s, f k x :=
      funext fun x => Finset.sum_insert hc
    rw [hfun]
    exact (hf c (Finset.mem_insert_self c s)).add (ih fun k hk => hf k (Finset.mem_insert_of_mem hk))

private lemma intInt_sum_tg {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {a b : ℝ}
    (hf : ∀ k ∈ s, IntervalIntegrable (f k) volume a b) :
    (∫ x in a..b, ∑ k ∈ s, f k x) = ∑ k ∈ s, ∫ x in a..b, f k x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert c s hc ih =>
    have hfun : (fun x => ∑ k ∈ insert c s, f k x) = fun x => f c x + ∑ k ∈ s, f k x :=
      funext fun x => Finset.sum_insert hc
    rw [hfun, Finset.sum_insert hc,
      intervalIntegral.integral_add (hf c (Finset.mem_insert_self c s))
        (intervalIntegrable_sum_tg s fun k hk => hf k (Finset.mem_insert_of_mem hk)),
      ih fun k hk => hf k (Finset.mem_insert_of_mem hk)]

private lemma integrable_sum_tg {ι α : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ k ∈ s, Integrable (f k) μ) :
    Integrable (fun x => ∑ k ∈ s, f k x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert c s hc ih =>
    have hfun : (fun x => ∑ k ∈ insert c s, f k x) = fun x => f c x + ∑ k ∈ s, f k x :=
      funext fun x => Finset.sum_insert hc
    rw [hfun]
    exact (hf c (Finset.mem_insert_self c s)).add (ih fun k hk => hf k (Finset.mem_insert_of_mem hk))

private lemma integral_sum_tg {ι α : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ k ∈ s, Integrable (f k) μ) :
    (∫ x, ∑ k ∈ s, f k x ∂μ) = ∑ k ∈ s, ∫ x, f k x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert c s hc ih =>
    have hfun : (fun x => ∑ k ∈ insert c s, f k x) = fun x => f c x + ∑ k ∈ s, f k x :=
      funext fun x => Finset.sum_insert hc
    rw [hfun, Finset.sum_insert hc,
      integral_add (hf c (Finset.mem_insert_self c s))
        (integrable_sum_tg s fun k hk => hf k (Finset.mem_insert_of_mem hk)),
      ih fun k hk => hf k (Finset.mem_insert_of_mem hk)]

private lemma sum_choose_prod_tg (i j : ℕ) :
    (∑ a' ∈ Finset.range (i + 1), ∑ b' ∈ Finset.range (j + 1),
      (i.choose a' * j.choose b' : ℝ)) = (2 : ℝ) ^ (i + j) := by
  have h1 : ∀ a', (∑ b' ∈ Finset.range (j + 1), (i.choose a' * j.choose b' : ℝ)) =
      (i.choose a' : ℝ) * (2 : ℝ) ^ j := fun a' => by
    rw [← Finset.mul_sum]; congr 1
    exact_mod_cast Nat.sum_range_choose j
  simp_rw [h1, ← Finset.sum_mul, pow_add]
  congr 1; exact_mod_cast Nat.sum_range_choose i

private lemma hmLeRaw_neg_tg {N lo hi : ℝ} {m : ℕ} {f : ℝ × ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (h : HmLeRaw N lo hi m f M) : HmLeRaw N lo hi m (fun q => -f q) M := by
  have h1 := hmLeRaw_smul (-1 : ℝ) hM h
  simpa only [neg_one_mul, abs_neg, abs_one, one_mul] using h1

/-! ### Section 1: `TorusGal a K r`, Synthesis, Projection, `∂_x`, and `OddGraph` Parity -/

/-- Finite-mode torus Galerkin space on `E = symE a (π - a)` with modes `0 ≤ n ≤ K` in `H1D a (π - a) r`:
- `U.1` is mode `0`,
- `(U.2 k).1` is the `-cos((k+1)x)` coefficient `A_{k+1}` (matching `WaveMode.modeFun`),
- `(U.2 k).2` is the `+sin((k+1)x)` coefficient `B_{k+1}`. -/
abbrev TorusGal (a : ℝ) (K r : ℕ) :=
  H1D a (π - a) r × (Fin K → H1D a (π - a) r × H1D a (π - a) r)

/-- Raw synthesis of `U : TorusGal a K r` on `ℝ × ℝ`, extended by `0` outside `symE a (π - a)`. -/
def torusGalSynth (a : ℝ) (K r : ℕ) (U : TorusGal a K r) (q : ℝ × ℝ) : ℝ :=
  if q.2 ∈ symE a (π - a) then
    H1D.derivRep a (π - a) r U.1 0 q.2 +
      ∑ k : Fin K, WaveMode.modeFun (k.1 + 1)
        (H1D.derivRep a (π - a) r (U.2 k).1 0)
        (H1D.derivRep a (π - a) r (U.2 k).2 0) q
  else 0

lemma torusGalSynth_of_mem (a : ℝ) (K r : ℕ) (U : TorusGal a K r) {q : ℝ × ℝ}
    (hq : q.2 ∈ symE a (π - a)) :
    torusGalSynth a K r U q =
      H1D.derivRep a (π - a) r U.1 0 q.2 +
        ∑ k : Fin K, WaveMode.modeFun (k.1 + 1)
          (H1D.derivRep a (π - a) r (U.2 k).1 0)
          (H1D.derivRep a (π - a) r (U.2 k).2 0) q := by
  simp only [torusGalSynth, hq, ↓reduceIte]

lemma torusGalSynth_of_not_mem (a : ℝ) (K r : ℕ) (U : TorusGal a K r) {q : ℝ × ℝ}
    (hq : q.2 ∉ symE a (π - a)) :
    torusGalSynth a K r U q = 0 := by
  simp only [torusGalSynth, hq, ↓reduceIte]

lemma torusGalSynth_zero {a : ℝ} (hlo : 0 < a) (K : ℕ) {r : ℕ} (hr : 1 ≤ r) (q : ℝ × ℝ) :
    torusGalSynth a K r 0 q = 0 := by
  by_cases hq : q.2 ∈ symE a (π - a)
  · rw [torusGalSynth_of_mem a K r 0 hq]
    have h0 : H1D.derivRep a (π - a) r (0 : H1D a (π - a) r) 0 q.2 = 0 := by
      have h := H1D.derivRep_smul_pt hlo r 0 (0 : H1D a (π - a) r) hr hq
      simpa using h
    simp [WaveMode.modeFun, h0]
  · exact torusGalSynth_of_not_mem a K r 0 hq

lemma torusGalSynth_add {a : ℝ} (hlo : 0 < a) (hlt : a < π - a) (K : ℕ) {r : ℕ} (hr : 1 ≤ r)
    (U V : TorusGal a K r) (q : ℝ × ℝ) :
    torusGalSynth a K r (U + V) q = torusGalSynth a K r U q + torusGalSynth a K r V q := by
  by_cases hq : q.2 ∈ symE a (π - a)
  · rw [torusGalSynth_of_mem _ _ _ _ hq, torusGalSynth_of_mem _ _ _ _ hq, torusGalSynth_of_mem _ _ _ _ hq]
    have h0 := H1D.derivRep_add_pt hlo hlt r U.1 V.1 hr hq
    have hk : ∀ k : Fin K,
        WaveMode.modeFun (k.1 + 1)
          (H1D.derivRep a (π - a) r ((U + V).2 k).1 0)
          (H1D.derivRep a (π - a) r ((U + V).2 k).2 0) q =
        WaveMode.modeFun (k.1 + 1)
          (H1D.derivRep a (π - a) r (U.2 k).1 0)
          (H1D.derivRep a (π - a) r (U.2 k).2 0) q +
        WaveMode.modeFun (k.1 + 1)
          (H1D.derivRep a (π - a) r (V.2 k).1 0)
          (H1D.derivRep a (π - a) r (V.2 k).2 0) q := fun k => by
      dsimp only [WaveMode.modeFun, Prod.fst_add, Prod.snd_add, Pi.add_apply]
      rw [H1D.derivRep_add_pt hlo hlt r (U.2 k).1 (V.2 k).1 hr hq,
        H1D.derivRep_add_pt hlo hlt r (U.2 k).2 (V.2 k).2 hr hq]
      ring
    simp_rw [hk, Finset.sum_add_distrib]
    change H1D.derivRep a (π - a) r (U.1 + V.1) 0 q.2 + _ = _
    rw [h0]; ring
  · simp [torusGalSynth_of_not_mem _ _ _ _ hq]

lemma torusGalSynth_smul {a : ℝ} (hlo : 0 < a) (K : ℕ) {r : ℕ} (hr : 1 ≤ r)
    (c : ℝ) (U : TorusGal a K r) (q : ℝ × ℝ) :
    torusGalSynth a K r (c • U) q = c * torusGalSynth a K r U q := by
  by_cases hq : q.2 ∈ symE a (π - a)
  · rw [torusGalSynth_of_mem _ _ _ _ hq, torusGalSynth_of_mem _ _ _ _ hq]
    have h0 := H1D.derivRep_smul_pt hlo r c U.1 hr hq
    have hk : ∀ k : Fin K,
        WaveMode.modeFun (k.1 + 1)
          (H1D.derivRep a (π - a) r ((c • U).2 k).1 0)
          (H1D.derivRep a (π - a) r ((c • U).2 k).2 0) q =
        c * WaveMode.modeFun (k.1 + 1)
          (H1D.derivRep a (π - a) r (U.2 k).1 0)
          (H1D.derivRep a (π - a) r (U.2 k).2 0) q := fun k => by
      dsimp only [WaveMode.modeFun, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply]
      rw [H1D.derivRep_smul_pt hlo r c (U.2 k).1 hr hq,
        H1D.derivRep_smul_pt hlo r c (U.2 k).2 hr hq]
      ring
    simp_rw [hk, ← Finset.mul_sum]
    change H1D.derivRep a (π - a) r (c • U.1) 0 q.2 + _ = _
    rw [h0]; ring
  · simp [torusGalSynth_of_not_mem _ _ _ _ hq]

lemma torusGalSynth_sub {a : ℝ} (hlo : 0 < a) (hlt : a < π - a) (K : ℕ) {r : ℕ} (hr : 1 ≤ r)
    (U V : TorusGal a K r) (q : ℝ × ℝ) :
    torusGalSynth a K r (U - V) q = torusGalSynth a K r U q - torusGalSynth a K r V q := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ V, torusGalSynth_add hlo hlt K hr,
    torusGalSynth_smul hlo K hr]; ring

lemma torusGalSynth_perX (a : ℝ) (K r : ℕ) (U : TorusGal a K r) :
    PerX 1 (torusGalSynth a K r U) := fun q => by
  by_cases hq : q.2 ∈ symE a (π - a)
  · rw [torusGalSynth_of_mem a K r U (q := (q.1 + 2 * π * 1, q.2)) hq,
      torusGalSynth_of_mem a K r U (q := q) hq]
    apply congrArg (H1D.derivRep a (π - a) r U.1 0 q.2 + ·)
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold WaveMode.modeFun
    dsimp only
    have harg : ((k.1 + 1 : ℕ) : ℝ) * (q.1 + 2 * π * 1) =
        ((k.1 + 1 : ℕ) : ℝ) * q.1 + ((k.1 + 1 : ℕ) : ℝ) * (2 * π) := by ring
    rw [harg, Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi]
  · rw [torusGalSynth_of_not_mem a K r U (q := (q.1 + 2 * π * 1, q.2)) hq,
      torusGalSynth_of_not_mem a K r U (q := q) hq]

lemma torusGalSynth_continuousOn {a : ℝ} (hlo : 0 < a) (hlt : a < π - a) (K : ℕ) {r : ℕ}
    (hr : 1 ≤ r) (U : TorusGal a K r) :
    ContinuousOn (torusGalSynth a K r U) ((univ : Set ℝ) ×ˢ symE a (π - a)) := by
  have h0 : ContinuousOn (fun q : ℝ × ℝ => H1D.derivRep a (π - a) r U.1 0 q.2)
      ((univ : Set ℝ) ×ˢ symE a (π - a)) :=
    (H1D.derivRep_continuousOn hlo hlt r U.1 0 hr).comp continuousOn_snd fun _ h => h.2
  have hsum : ContinuousOn (fun q : ℝ × ℝ =>
      ∑ k : Fin K, WaveMode.modeFun (k.1 + 1)
        (H1D.derivRep a (π - a) r (U.2 k).1 0)
        (H1D.derivRep a (π - a) r (U.2 k).2 0) q) ((univ : Set ℝ) ×ˢ symE a (π - a)) := by
    refine contOn_sum_tg Finset.univ fun k _ => ?_
    unfold WaveMode.modeFun
    have hc1 : ContinuousOn (fun q : ℝ × ℝ => Real.cos (((k.1 + 1 : ℕ) : ℝ) * q.1))
        ((univ : Set ℝ) ×ˢ symE a (π - a)) :=
      (Real.continuous_cos.comp (continuous_const.mul continuous_fst)).continuousOn
    have hs1 : ContinuousOn (fun q : ℝ × ℝ => Real.sin (((k.1 + 1 : ℕ) : ℝ) * q.1))
        ((univ : Set ℝ) ×ˢ symE a (π - a)) :=
      (Real.continuous_sin.comp (continuous_const.mul continuous_fst)).continuousOn
    have hA : ContinuousOn (fun q : ℝ × ℝ => H1D.derivRep a (π - a) r (U.2 k).1 0 q.2)
        ((univ : Set ℝ) ×ˢ symE a (π - a)) :=
      (H1D.derivRep_continuousOn hlo hlt r (U.2 k).1 0 hr).comp continuousOn_snd fun _ h => h.2
    have hB : ContinuousOn (fun q : ℝ × ℝ => H1D.derivRep a (π - a) r (U.2 k).2 0 q.2)
        ((univ : Set ℝ) ×ˢ symE a (π - a)) :=
      (H1D.derivRep_continuousOn hlo hlt r (U.2 k).2 0 hr).comp continuousOn_snd fun _ h => h.2
    exact (hc1.mul hA).neg.add (hs1.mul hB)
  exact (h0.add hsum).congr fun q hq => torusGalSynth_of_mem a K r U hq.2

/-- Inclusion CLM `TorusGal a K r₂ →L[ℝ] TorusGal a K r₁` for `r₁ ≤ r₂`. -/
def torusGalInclCLM {a : ℝ} (hlo : 0 < a) (hlt : a < π - a) (K : ℕ) {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) :
    TorusGal a K r₂ →L[ℝ] TorusGal a K r₁ :=
  ((H1D.inclCLM hlo hlt hr).comp (ContinuousLinearMap.fst ℝ _ _)).prod
    (ContinuousLinearMap.pi fun k : Fin K =>
      let pk := (ContinuousLinearMap.proj k).comp (ContinuousLinearMap.snd ℝ (H1D a (π - a) r₂) _)
      ((H1D.inclCLM hlo hlt hr).comp ((ContinuousLinearMap.fst ℝ _ _).comp pk)).prod
        ((H1D.inclCLM hlo hlt hr).comp ((ContinuousLinearMap.snd ℝ _ _).comp pk)))

lemma torusGalSynth_inclCLM {a : ℝ} (hlo : 0 < a) (hlt : a < π - a) (K : ℕ) {r₁ r₂ : ℕ}
    (hr1 : 1 ≤ r₁) (hr : r₁ ≤ r₂) (U : TorusGal a K r₂) (q : ℝ × ℝ) :
    torusGalSynth a K r₁ (torusGalInclCLM hlo hlt K hr U) q = torusGalSynth a K r₂ U q := by
  by_cases hq : q.2 ∈ symE a (π - a)
  · rw [torusGalSynth_of_mem _ _ _ _ hq, torusGalSynth_of_mem _ _ _ _ hq]
    have h0 := (H1D.inclCLM_derivRep hlo hlt hr U.1 0 (Nat.zero_le r₁)).2 hr1 q.2 hq
    have hk : ∀ k : Fin K,
        WaveMode.modeFun (k.1 + 1)
          (H1D.derivRep a (π - a) r₁ ((torusGalInclCLM hlo hlt K hr U).2 k).1 0)
          (H1D.derivRep a (π - a) r₁ ((torusGalInclCLM hlo hlt K hr U).2 k).2 0) q =
        WaveMode.modeFun (k.1 + 1)
          (H1D.derivRep a (π - a) r₂ (U.2 k).1 0)
          (H1D.derivRep a (π - a) r₂ (U.2 k).2 0) q := fun k => by
      unfold WaveMode.modeFun
      have h1 := (H1D.inclCLM_derivRep hlo hlt hr (U.2 k).1 0 (Nat.zero_le r₁)).2 hr1 q.2 hq
      have h2 := (H1D.inclCLM_derivRep hlo hlt hr (U.2 k).2 0 (Nat.zero_le r₁)).2 hr1 q.2 hq
      change -(cos _ * H1D.derivRep a (π - a) r₁ (H1D.inclCLM hlo hlt hr (U.2 k).1) 0 q.2) +
        sin _ * H1D.derivRep a (π - a) r₁ (H1D.inclCLM hlo hlt hr (U.2 k).2) 0 q.2 = _
      rw [h1, h2]
    change H1D.derivRep a (π - a) r₁ (H1D.inclCLM hlo hlt hr U.1) 0 q.2 + _ = _
    rw [h0]; congr 1; exact Finset.sum_congr rfl fun k _ => hk k
  · simp [torusGalSynth_of_not_mem _ _ _ _ hq]

/-- Pointwise evaluation CLM `U ↦ torusGalSynth a K r U q` at `q.2 ∈ symE a (π - a)`. -/
def torusGalEvalCLM {a : ℝ} (hlo : 0 < a) (hlt : a < π - a) (K : ℕ) {r : ℕ} (hr : 1 ≤ r)
    (q : ℝ × ℝ) (hq : q.2 ∈ symE a (π - a)) : TorusGal a K r →L[ℝ] ℝ :=
  (H1D.evalCLM hlo hlt r 0 hr q.2 hq).comp (ContinuousLinearMap.fst ℝ _ _) +
    ∑ k : Fin K,
      let pk := (ContinuousLinearMap.proj k).comp (ContinuousLinearMap.snd ℝ (H1D a (π - a) r) _)
      (-Real.cos (((k.1 + 1 : ℕ) : ℝ) * q.1)) •
          ((H1D.evalCLM hlo hlt r 0 hr q.2 hq).comp ((ContinuousLinearMap.fst ℝ _ _).comp pk)) +
      (Real.sin (((k.1 + 1 : ℕ) : ℝ) * q.1)) •
          ((H1D.evalCLM hlo hlt r 0 hr q.2 hq).comp ((ContinuousLinearMap.snd ℝ _ _).comp pk))

lemma torusGalEvalCLM_apply {a : ℝ} (hlo : 0 < a) (hlt : a < π - a) (K : ℕ) {r : ℕ} (hr : 1 ≤ r)
    (q : ℝ × ℝ) (hq : q.2 ∈ symE a (π - a)) (U : TorusGal a K r) :
    torusGalEvalCLM hlo hlt K hr q hq U = torusGalSynth a K r U q := by
  rw [torusGalSynth_of_mem _ _ _ _ hq]
  simp only [torusGalEvalCLM, WaveMode.modeFun, H1D.evalCLM]
  simp [smul_eq_mul]

/-- Horizontal differentiation CLM `∂_x` on `TorusGal a K r`:
- mode `0` maps to `0`,
- mode `n = k + 1` maps `(A, B) ↦ (-n B, n A)` (matching `∂_x (-A cos(nx) + B sin(nx)) = n B cos(nx) + n A sin(nx)`). -/
def torusGalDxCLM (a : ℝ) (K r : ℕ) : TorusGal a K r →L[ℝ] TorusGal a K r :=
  (0 : TorusGal a K r →L[ℝ] H1D a (π - a) r).prod
    (ContinuousLinearMap.pi fun k : Fin K =>
      let pk := (ContinuousLinearMap.proj k).comp (ContinuousLinearMap.snd ℝ (H1D a (π - a) r) _)
      let n : ℝ := ((k.1 + 1 : ℕ) : ℝ)
      ((-n) • ((ContinuousLinearMap.snd ℝ _ _).comp pk)).prod
        (n • ((ContinuousLinearMap.fst ℝ _ _).comp pk)))

lemma torusGalDxCLM_apply_zero (a : ℝ) (K r : ℕ) (U : TorusGal a K r) :
    (torusGalDxCLM a K r U).1 = 0 := rfl

lemma torusGalDxCLM_apply_mode (a : ℝ) (K r : ℕ) (U : TorusGal a K r) (k : Fin K) :
    (torusGalDxCLM a K r U).2 k =
      (-(((k.1 + 1 : ℕ) : ℝ)) • (U.2 k).2, (((k.1 + 1 : ℕ) : ℝ)) • (U.2 k).1) := rfl

lemma dx_torusGalSynth {a : ℝ} (hlo : 0 < a) (K : ℕ) {r : ℕ} (hr : 1 ≤ r)
    (U : TorusGal a K r) (q : ℝ × ℝ) :
    deriv (fun x => torusGalSynth a K r U (x, q.2)) q.1 =
      torusGalSynth a K r (torusGalDxCLM a K r U) q := by
  by_cases hq : q.2 ∈ symE a (π - a)
  · have hfn : (fun x => torusGalSynth a K r U (x, q.2)) =
        fun x => H1D.derivRep a (π - a) r U.1 0 q.2 +
          ∑ k : Fin K, WaveMode.modeFun (k.1 + 1)
            (H1D.derivRep a (π - a) r (U.2 k).1 0)
            (H1D.derivRep a (π - a) r (U.2 k).2 0) (x, q.2) :=
      funext fun x => torusGalSynth_of_mem a K r U hq
    rw [hfn]
    have hhd_k : ∀ k : Fin K,
        HasDerivAt (fun x => WaveMode.modeFun (k.1 + 1)
          (H1D.derivRep a (π - a) r (U.2 k).1 0)
          (H1D.derivRep a (π - a) r (U.2 k).2 0) (x, q.2))
          (WaveMode.modeFun (k.1 + 1)
            (H1D.derivRep a (π - a) r ((torusGalDxCLM a K r U).2 k).1 0)
            (H1D.derivRep a (π - a) r ((torusGalDxCLM a K r U).2 k).2 0) q) q.1 := fun k => by
      set n : ℝ := ((k.1 + 1 : ℕ) : ℝ)
      have hcos : HasDerivAt (fun x => Real.cos (n * x)) (-Real.sin (n * q.1) * n) q.1 := by
        have h := (Real.hasDerivAt_cos (n * q.1)).comp q.1 ((hasDerivAt_id q.1).const_mul n)
        simpa [Function.comp_def, mul_one] using h
      have hsin : HasDerivAt (fun x => Real.sin (n * x)) (Real.cos (n * q.1) * n) q.1 := by
        have h := (Real.hasDerivAt_sin (n * q.1)).comp q.1 ((hasDerivAt_id q.1).const_mul n)
        simpa [Function.comp_def, mul_one] using h
      have hcomb : HasDerivAt (fun x => -(Real.cos (n * x) * H1D.derivRep a (π - a) r (U.2 k).1 0 q.2) +
            Real.sin (n * x) * H1D.derivRep a (π - a) r (U.2 k).2 0 q.2)
          (-((-Real.sin (n * q.1) * n) * H1D.derivRep a (π - a) r (U.2 k).1 0 q.2) +
            (Real.cos (n * q.1) * n) * H1D.derivRep a (π - a) r (U.2 k).2 0 q.2) q.1 :=
        ((hcos.mul_const (H1D.derivRep a (π - a) r (U.2 k).1 0 q.2)).neg).add
          (hsin.mul_const (H1D.derivRep a (π - a) r (U.2 k).2 0 q.2))
      have hfn_k : (fun x => WaveMode.modeFun (k.1 + 1)
            (H1D.derivRep a (π - a) r (U.2 k).1 0)
            (H1D.derivRep a (π - a) r (U.2 k).2 0) (x, q.2)) =
          fun x => -(Real.cos (n * x) * H1D.derivRep a (π - a) r (U.2 k).1 0 q.2) +
            Real.sin (n * x) * H1D.derivRep a (π - a) r (U.2 k).2 0 q.2 := by
        ext x; rfl
      have hval_k : (-((-Real.sin (n * q.1) * n) * H1D.derivRep a (π - a) r (U.2 k).1 0 q.2) +
            (Real.cos (n * q.1) * n) * H1D.derivRep a (π - a) r (U.2 k).2 0 q.2) =
          WaveMode.modeFun (k.1 + 1)
            (H1D.derivRep a (π - a) r ((torusGalDxCLM a K r U).2 k).1 0)
            (H1D.derivRep a (π - a) r ((torusGalDxCLM a K r U).2 k).2 0) q := by
        unfold WaveMode.modeFun
        rw [torusGalDxCLM_apply_mode]
        dsimp only
        rw [H1D.derivRep_smul_pt hlo r (-n) (U.2 k).2 hr hq,
          H1D.derivRep_smul_pt hlo r n (U.2 k).1 hr hq]
        ring
      rw [hfn_k, ← hval_k]; exact hcomb
    have hhd_sum : HasDerivAt (fun x => H1D.derivRep a (π - a) r U.1 0 q.2 +
        ∑ k ∈ (Finset.univ : Finset (Fin K)), WaveMode.modeFun (k.1 + 1)
          (H1D.derivRep a (π - a) r (U.2 k).1 0)
          (H1D.derivRep a (π - a) r (U.2 k).2 0) (x, q.2))
        (0 + ∑ k ∈ (Finset.univ : Finset (Fin K)), WaveMode.modeFun (k.1 + 1)
          (H1D.derivRep a (π - a) r ((torusGalDxCLM a K r U).2 k).1 0)
          (H1D.derivRep a (π - a) r ((torusGalDxCLM a K r U).2 k).2 0) q) q.1 :=
      (hasDerivAt_const q.1 _).add (HasDerivAt.fun_sum (u := Finset.univ) fun k _ => hhd_k k)
    rw [hhd_sum.deriv, torusGalSynth_of_mem _ _ _ _ hq, torusGalDxCLM_apply_zero]
    have h0 : H1D.derivRep a (π - a) r (0 : H1D a (π - a) r) 0 q.2 = 0 := by
      have h := H1D.derivRep_smul_pt hlo r 0 (0 : H1D a (π - a) r) hr hq
      simpa using h
    rw [h0]
  · have hfn : (fun x => torusGalSynth a K r U (x, q.2)) = fun _ => 0 :=
      funext fun x => torusGalSynth_of_not_mem a K r U hq
    rw [hfn, deriv_const', torusGalSynth_of_not_mem _ _ _ _ hq]

/-- `OddGraph` parity predicate on `TorusGal a K r`:
mode `0` and all cosine coefficients `A_n` are odd in `y`; all sine coefficients `B_n` are even in `y`. -/
def IsOddTorusGal (a : ℝ) (K r : ℕ) (U : TorusGal a K r) : Prop :=
  (∀ y ∈ symE a (π - a), H1D.derivRep a (π - a) r U.1 0 (-y) = -H1D.derivRep a (π - a) r U.1 0 y) ∧
  (∀ k : Fin K,
    (∀ y ∈ symE a (π - a), H1D.derivRep a (π - a) r (U.2 k).1 0 (-y) = -H1D.derivRep a (π - a) r (U.2 k).1 0 y) ∧
    (∀ y ∈ symE a (π - a), H1D.derivRep a (π - a) r (U.2 k).2 0 (-y) = H1D.derivRep a (π - a) r (U.2 k).2 0 y))

lemma isOddTorusGal_oddGraph (a : ℝ) (K r : ℕ) {U : TorusGal a K r} (hU : IsOddTorusGal a K r U) :
    OddGraph (torusGalSynth a K r U) := fun q => by
  have hmem_iff : (-q).2 ∈ symE a (π - a) ↔ q.2 ∈ symE a (π - a) := by
    simp [symE, abs_neg]
  by_cases hq : q.2 ∈ symE a (π - a)
  · have hq' : (-q).2 ∈ symE a (π - a) := hmem_iff.2 hq
    rw [torusGalSynth_of_mem _ _ _ _ hq', torusGalSynth_of_mem _ _ _ _ hq]
    have h0 : H1D.derivRep a (π - a) r U.1 0 (-q.2) = -H1D.derivRep a (π - a) r U.1 0 q.2 := hU.1 q.2 hq
    have hk : ∀ k : Fin K,
        WaveMode.modeFun (k.1 + 1)
          (H1D.derivRep a (π - a) r (U.2 k).1 0)
          (H1D.derivRep a (π - a) r (U.2 k).2 0) (-q) =
        -WaveMode.modeFun (k.1 + 1)
          (H1D.derivRep a (π - a) r (U.2 k).1 0)
          (H1D.derivRep a (π - a) r (U.2 k).2 0) q := fun k => by
      unfold WaveMode.modeFun
      dsimp only [Prod.fst_neg, Prod.snd_neg]
      rw [mul_neg, Real.cos_neg, Real.sin_neg, (hU.2 k).1 q.2 hq, (hU.2 k).2 q.2 hq]
      ring
    simp_rw [hk, Finset.sum_neg_distrib]
    change H1D.derivRep a (π - a) r U.1 0 (-q.2) + _ = _
    rw [h0]; ring
  · have hq' : (-q).2 ∉ symE a (π - a) := fun h => hq (hmem_iff.1 h)
    rw [torusGalSynth_of_not_mem _ _ _ _ hq', torusGalSynth_of_not_mem _ _ _ _ hq, neg_zero]

lemma isOddTorusGal_zero {a : ℝ} (hlo : 0 < a) (K : ℕ) {r : ℕ} (hr : 1 ≤ r) :
    IsOddTorusGal a K r 0 := by
  have h0 : ∀ y ∈ symE a (π - a), H1D.derivRep a (π - a) r (0 : H1D a (π - a) r) 0 y = 0 := fun y hy => by
    have h := H1D.derivRep_smul_pt hlo r 0 (0 : H1D a (π - a) r) hr hy; simpa using h
  have hneg : ∀ y ∈ symE a (π - a), -y ∈ symE a (π - a) := fun y hy => by simpa [symE, abs_neg] using hy
  refine ⟨fun y hy => ?_, fun _ => ⟨fun y hy => ?_, fun y hy => ?_⟩⟩
  · change H1D.derivRep a (π - a) r (0 : H1D a (π - a) r) 0 (-y) = -H1D.derivRep a (π - a) r (0 : H1D a (π - a) r) 0 y
    rw [h0 (-y) (hneg y hy), h0 y hy, neg_zero]
  · change H1D.derivRep a (π - a) r (0 : H1D a (π - a) r) 0 (-y) = -H1D.derivRep a (π - a) r (0 : H1D a (π - a) r) 0 y
    rw [h0 (-y) (hneg y hy), h0 y hy, neg_zero]
  · change H1D.derivRep a (π - a) r (0 : H1D a (π - a) r) 0 (-y) = H1D.derivRep a (π - a) r (0 : H1D a (π - a) r) 0 y
    rw [h0 (-y) (hneg y hy), h0 y hy]

lemma isOddTorusGal_add {a : ℝ} (hlo : 0 < a) (hlt : a < π - a) (K : ℕ) {r : ℕ} (hr : 1 ≤ r)
    {U V : TorusGal a K r} (hU : IsOddTorusGal a K r U) (hV : IsOddTorusGal a K r V) :
    IsOddTorusGal a K r (U + V) := by
  have hneg : ∀ y ∈ symE a (π - a), -y ∈ symE a (π - a) := fun y hy => by simpa [symE, abs_neg] using hy
  refine ⟨fun y hy => ?_, fun k => ⟨fun y hy => ?_, fun y hy => ?_⟩⟩
  · change H1D.derivRep a (π - a) r (U.1 + V.1) 0 (-y) = -H1D.derivRep a (π - a) r (U.1 + V.1) 0 y
    rw [H1D.derivRep_add_pt hlo hlt r U.1 V.1 hr (hneg y hy),
      H1D.derivRep_add_pt hlo hlt r U.1 V.1 hr hy, hU.1 y hy, hV.1 y hy]; ring
  · change H1D.derivRep a (π - a) r ((U.2 k).1 + (V.2 k).1) 0 (-y) =
      -H1D.derivRep a (π - a) r ((U.2 k).1 + (V.2 k).1) 0 y
    rw [H1D.derivRep_add_pt hlo hlt r _ _ hr (hneg y hy),
      H1D.derivRep_add_pt hlo hlt r _ _ hr hy, (hU.2 k).1 y hy, (hV.2 k).1 y hy]; ring
  · change H1D.derivRep a (π - a) r ((U.2 k).2 + (V.2 k).2) 0 (-y) =
      H1D.derivRep a (π - a) r ((U.2 k).2 + (V.2 k).2) 0 y
    rw [H1D.derivRep_add_pt hlo hlt r _ _ hr (hneg y hy),
      H1D.derivRep_add_pt hlo hlt r _ _ hr hy, (hU.2 k).2 y hy, (hV.2 k).2 y hy]

lemma isOddTorusGal_smul {a : ℝ} (hlo : 0 < a) (K : ℕ) {r : ℕ} (hr : 1 ≤ r)
    (c : ℝ) {U : TorusGal a K r} (hU : IsOddTorusGal a K r U) :
    IsOddTorusGal a K r (c • U) := by
  have hneg : ∀ y ∈ symE a (π - a), -y ∈ symE a (π - a) := fun y hy => by simpa [symE, abs_neg] using hy
  refine ⟨fun y hy => ?_, fun k => ⟨fun y hy => ?_, fun y hy => ?_⟩⟩
  · change H1D.derivRep a (π - a) r (c • U.1) 0 (-y) = -H1D.derivRep a (π - a) r (c • U.1) 0 y
    rw [H1D.derivRep_smul_pt hlo r c U.1 hr (hneg y hy),
      H1D.derivRep_smul_pt hlo r c U.1 hr hy, hU.1 y hy]; ring
  · change H1D.derivRep a (π - a) r (c • (U.2 k).1) 0 (-y) = -H1D.derivRep a (π - a) r (c • (U.2 k).1) 0 y
    rw [H1D.derivRep_smul_pt hlo r c _ hr (hneg y hy),
      H1D.derivRep_smul_pt hlo r c _ hr hy, (hU.2 k).1 y hy]; ring
  · change H1D.derivRep a (π - a) r (c • (U.2 k).2) 0 (-y) = H1D.derivRep a (π - a) r (c • (U.2 k).2) 0 y
    rw [H1D.derivRep_smul_pt hlo r c _ hr (hneg y hy),
      H1D.derivRep_smul_pt hlo r c _ hr hy, (hU.2 k).2 y hy]

lemma isClosed_isOddTorusGal {a : ℝ} (hlo : 0 < a) (hlt : a < π - a) (K : ℕ) {r : ℕ} (hr : 1 ≤ r) :
    IsClosed {U : TorusGal a K r | IsOddTorusGal a K r U} := by
  have hneg : ∀ y ∈ symE a (π - a), -y ∈ symE a (π - a) := fun y hy => by simpa [symE, abs_neg] using hy
  have h0 : IsClosed {U : TorusGal a K r | ∀ y ∈ symE a (π - a),
      H1D.derivRep a (π - a) r U.1 0 (-y) = -H1D.derivRep a (π - a) r U.1 0 y} := by
    have hset : {U : TorusGal a K r | ∀ y ∈ symE a (π - a),
        H1D.derivRep a (π - a) r U.1 0 (-y) = -H1D.derivRep a (π - a) r U.1 0 y} =
        ⋂ (y : ℝ) (hy : y ∈ symE a (π - a)),
          {U : TorusGal a K r | H1D.evalCLM hlo hlt r 0 hr (-y) (hneg y hy) U.1 =
            -(H1D.evalCLM hlo hlt r 0 hr y hy U.1)} := by
      ext U; simp [H1D.evalCLM]
    rw [hset]
    exact isClosed_iInter fun y => isClosed_iInter fun hy =>
      isClosed_eq ((H1D.evalCLM hlo hlt r 0 hr (-y) (hneg y hy)).continuous.comp continuous_fst)
        ((H1D.evalCLM hlo hlt r 0 hr y hy).continuous.comp continuous_fst).neg
  have h1 : IsClosed {U : TorusGal a K r | ∀ k : Fin K,
      (∀ y ∈ symE a (π - a), H1D.derivRep a (π - a) r (U.2 k).1 0 (-y) = -H1D.derivRep a (π - a) r (U.2 k).1 0 y) ∧
      (∀ y ∈ symE a (π - a), H1D.derivRep a (π - a) r (U.2 k).2 0 (-y) = H1D.derivRep a (π - a) r (U.2 k).2 0 y)} := by
    have hset : {U : TorusGal a K r | ∀ k : Fin K,
        (∀ y ∈ symE a (π - a), H1D.derivRep a (π - a) r (U.2 k).1 0 (-y) = -H1D.derivRep a (π - a) r (U.2 k).1 0 y) ∧
        (∀ y ∈ symE a (π - a), H1D.derivRep a (π - a) r (U.2 k).2 0 (-y) = H1D.derivRep a (π - a) r (U.2 k).2 0 y)} =
        ⋂ k : Fin K,
          ((⋂ (y : ℝ) (hy : y ∈ symE a (π - a)),
            {U : TorusGal a K r | H1D.evalCLM hlo hlt r 0 hr (-y) (hneg y hy) (U.2 k).1 =
              -(H1D.evalCLM hlo hlt r 0 hr y hy (U.2 k).1)}) ∩
          (⋂ (y : ℝ) (hy : y ∈ symE a (π - a)),
            {U : TorusGal a K r | H1D.evalCLM hlo hlt r 0 hr (-y) (hneg y hy) (U.2 k).2 =
              H1D.evalCLM hlo hlt r 0 hr y hy (U.2 k).2})) := by
      ext U; simp [H1D.evalCLM]
    rw [hset]
    refine isClosed_iInter fun k => IsClosed.inter
      (isClosed_iInter fun y => isClosed_iInter fun hy => ?_)
      (isClosed_iInter fun y => isClosed_iInter fun hy => ?_)
    · exact isClosed_eq
        ((H1D.evalCLM hlo hlt r 0 hr (-y) (hneg y hy)).continuous.comp (continuous_fst.comp ((continuous_apply k).comp continuous_snd)))
        ((H1D.evalCLM hlo hlt r 0 hr y hy).continuous.comp (continuous_fst.comp ((continuous_apply k).comp continuous_snd))).neg
    · exact isClosed_eq
        ((H1D.evalCLM hlo hlt r 0 hr (-y) (hneg y hy)).continuous.comp (continuous_snd.comp ((continuous_apply k).comp continuous_snd)))
        ((H1D.evalCLM hlo hlt r 0 hr y hy).continuous.comp (continuous_snd.comp ((continuous_apply k).comp continuous_snd)))
  exact h0.inter h1

/-- Canonical `H1D` lift of a 1D function on `symE a (π - a)`. -/
def liftH1D (a : ℝ) (r : ℕ) (g : ℝ → ℝ) : H1D a (π - a) r :=
  if h : ∃ u : H1D a (π - a) r, ∀ y ∈ symE a (π - a), H1D.derivRep a (π - a) r u 0 y = g y
  then h.choose else 0

lemma liftH1D_eq_unique {a : ℝ} (hlo : 0 < a) (hlt : a < π - a) {r : ℕ}
    {g : ℝ → ℝ} {u : H1D a (π - a) r}
    (hu : ∀ y ∈ symE a (π - a), H1D.derivRep a (π - a) r u 0 y = g y) :
    liftH1D a r g = u := by
  have hex : ∃ v : H1D a (π - a) r, ∀ y ∈ symE a (π - a), H1D.derivRep a (π - a) r v 0 y = g y := ⟨u, hu⟩
  unfold liftH1D; rw [dite_eq_left hex]
  exact H1D.eq_of_derivRep_zero_eq hlo hlt r fun y hy => (hex.choose_spec y hy).trans (hu y hy).symm

/-- Canonical Galerkin projection `f ↦ torusGalProj a K r f` matching `WaveMode.modeFun` signs! -/
def torusGalProj (a : ℝ) (K r : ℕ) (f : ℝ × ℝ → ℝ) : TorusGal a K r :=
  (liftH1D a r (cylMode0 1 f),
   fun k => (-liftH1D a r (cylModeC 1 f (k.1 + 1)),
             liftH1D a r (cylModeS 1 f (k.1 + 1))))

/-- Exact projection specification + Bessel/Parseval bounds from `exists_H1D_modes_of_hmLeJ`! -/
theorem torusGalProj_spec {a : ℝ} (hlo : 0 < a) (hlt : a < π - a) {K m J r : ℕ}
    (hr : 1 ≤ r) (hr_eq : r = min J m) {f : ℝ × ℝ → ℝ} {A : ℝ} (hA : 0 ≤ A)
    (hf_cont : ContinuousOn f ((univ : Set ℝ) ×ˢ symE a (π - a)))
    (hf_hm : HmLeJRaw 1 a (π - a) m J f A) :
    let U := torusGalProj a K r f
    (∀ y ∈ symE a (π - a), H1D.derivRep a (π - a) r U.1 0 y = cylMode0 1 f y) ∧
    (∀ k : Fin K, ∀ y ∈ symE a (π - a),
      H1D.derivRep a (π - a) r (U.2 k).1 0 y = -cylModeC 1 f (k.1 + 1) y ∧
      H1D.derivRep a (π - a) r (U.2 k).2 0 y = cylModeS 1 f (k.1 + 1) y) ∧
    (∀ j ≤ r,
      (2 * π) * ‖H1D.derivL2CLM hlo hlt r j U.1‖ ^ 2 +
      π * ∑ k : Fin K, (‖H1D.derivL2CLM hlo hlt r j (U.2 k).1‖ ^ 2 +
        ‖H1D.derivL2CLM hlo hlt r j (U.2 k).2‖ ^ 2) ≤ A ^ 2) ∧
    (∀ i j : ℕ, 1 ≤ i → i + j ≤ m → j ≤ J →
      π * ∑ k : Fin K, (((k.1 + 1 : ℕ) : ℝ) ^ (2 * i) *
        (‖H1D.derivL2CLM hlo hlt r j (U.2 k).1‖ ^ 2 +
         ‖H1D.derivL2CLM hlo hlt r j (U.2 k).2‖ ^ 2)) ≤ A ^ 2) := by
  subst hr_eq
  obtain ⟨u₀, u, v, _, hu0_pt, huv, hparse0, hparse_i⟩ :=
    exists_H1D_modes_of_hmLeJ (N := 1) (m := m) (J := J) le_rfl hlo hlt hA hf_cont hf_hm
  have hu0_eq : (torusGalProj a K (min J m) f).1 = u₀ :=
    liftH1D_eq_unique hlo hlt (hu0_pt hr)
  have huk_eq : ∀ k : Fin K, ((torusGalProj a K (min J m) f).2 k).1 = -u (k.1 + 1) := fun k => by
    change -liftH1D a (min J m) (cylModeC 1 f (k.1 + 1)) = -u (k.1 + 1)
    rw [liftH1D_eq_unique hlo hlt fun y hy => ((huv (k.1 + 1) (Nat.succ_pos _)).2.2 hr y hy).1]
  have hvk_eq : ∀ k : Fin K, ((torusGalProj a K (min J m) f).2 k).2 = v (k.1 + 1) := fun k =>
    liftH1D_eq_unique hlo hlt fun y hy => ((huv (k.1 + 1) (Nat.succ_pos _)).2.2 hr y hy).2
  refine ⟨fun y hy => by rw [hu0_eq]; exact hu0_pt hr y hy,
    fun k y hy => ⟨?_, ?_⟩, fun j hj => ?_, fun i j hi hij hj => ?_⟩
  · rw [huk_eq k]
    have hneg : -u (k.1 + 1) = (-1 : ℝ) • u (k.1 + 1) := by simp
    rw [hneg, H1D.derivRep_smul_pt hlo _ (-1) _ hr hy, ((huv (k.1 + 1) (Nat.succ_pos _)).2.2 hr y hy).1]
    ring
  · rw [hvk_eq k]; exact ((huv (k.1 + 1) (Nat.succ_pos _)).2.2 hr y hy).2
  · obtain ⟨hsumm, htsum⟩ := hparse0 j hj
    have hfin_le : ∑ k : Fin K, (‖H1D.derivL2CLM hlo hlt (min J m) j ((torusGalProj a K (min J m) f).2 k).1‖ ^ 2 +
          ‖H1D.derivL2CLM hlo hlt (min J m) j ((torusGalProj a K (min J m) f).2 k).2‖ ^ 2) ≤
        ∑' n : ℕ, if n = 0 then (0 : ℝ) else
          ‖H1D.derivL2CLM hlo hlt (min J m) j (u n)‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt (min J m) j (v n)‖ ^ 2 := by
      have hsum_eq : ∑ k : Fin K, (‖H1D.derivL2CLM hlo hlt (min J m) j ((torusGalProj a K (min J m) f).2 k).1‖ ^ 2 +
            ‖H1D.derivL2CLM hlo hlt (min J m) j ((torusGalProj a K (min J m) f).2 k).2‖ ^ 2) =
          ∑ n ∈ Finset.Icc 1 K, (if n = 0 then (0 : ℝ) else
            ‖H1D.derivL2CLM hlo hlt (min J m) j (u n)‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt (min J m) j (v n)‖ ^ 2) := by
        refine Finset.sum_bij (fun (k : Fin K) _ => k.1 + 1)
          (fun k _ => Finset.mem_Icc.2 ⟨Nat.succ_pos _, k.2⟩)
          (fun k₁ _ k₂ _ h => Fin.ext (Nat.succ.inj h))
          (fun n hn => ⟨⟨n - 1, by have := Finset.mem_Icc.1 hn; omega⟩, Finset.mem_univ _, by
            have := Finset.mem_Icc.1 hn; dsimp only; omega⟩)
          fun k _ => ?_
        rw [huk_eq k, hvk_eq k, map_neg, norm_neg]
        simp
      rw [hsum_eq]
      exact hsumm.sum_le_tsum (Finset.Icc 1 K) fun n _ => by split_ifs <;> positivity
    rw [hu0_eq]
    have htsum' : 2 * π * ‖H1D.derivL2CLM hlo hlt (min J m) j u₀‖ ^ 2 +
        π * (∑' n : ℕ, if n = 0 then (0 : ℝ) else
          ‖H1D.derivL2CLM hlo hlt (min J m) j (u n)‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt (min J m) j (v n)‖ ^ 2) ≤ A ^ 2 := by
      simpa using htsum
    nlinarith [pi_pos]
  · obtain ⟨hsumm, htsum⟩ := hparse_i i j hi hij hj
    have hfin_le : ∑ k : Fin K, (((k.1 + 1 : ℕ) : ℝ) ^ (2 * i) *
          (‖H1D.derivL2CLM hlo hlt (min J m) j ((torusGalProj a K (min J m) f).2 k).1‖ ^ 2 +
           ‖H1D.derivL2CLM hlo hlt (min J m) j ((torusGalProj a K (min J m) f).2 k).2‖ ^ 2)) ≤
        ∑' n : ℕ, if n = 0 then (0 : ℝ) else
          ((n : ℝ) / (1 : ℕ)) ^ (2 * i) *
            (‖H1D.derivL2CLM hlo hlt (min J m) j (u n)‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt (min J m) j (v n)‖ ^ 2) := by
      have hsum_eq : ∑ k : Fin K, (((k.1 + 1 : ℕ) : ℝ) ^ (2 * i) *
            (‖H1D.derivL2CLM hlo hlt (min J m) j ((torusGalProj a K (min J m) f).2 k).1‖ ^ 2 +
             ‖H1D.derivL2CLM hlo hlt (min J m) j ((torusGalProj a K (min J m) f).2 k).2‖ ^ 2)) =
          ∑ n ∈ Finset.Icc 1 K, (if n = 0 then (0 : ℝ) else
            ((n : ℝ) / (1 : ℕ)) ^ (2 * i) *
              (‖H1D.derivL2CLM hlo hlt (min J m) j (u n)‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt (min J m) j (v n)‖ ^ 2)) := by
        refine Finset.sum_bij (fun (k : Fin K) _ => k.1 + 1)
          (fun k _ => Finset.mem_Icc.2 ⟨Nat.succ_pos _, k.2⟩)
          (fun k₁ _ k₂ _ h => Fin.ext (Nat.succ.inj h))
          (fun n hn => ⟨⟨n - 1, by have := Finset.mem_Icc.1 hn; omega⟩, Finset.mem_univ _, by
            have := Finset.mem_Icc.1 hn; dsimp only; omega⟩)
          fun k _ => ?_
        rw [huk_eq k, hvk_eq k, map_neg, norm_neg]
        simp
      rw [hsum_eq]
      exact hsumm.sum_le_tsum (Finset.Icc 1 K) fun n _ => by split_ifs <;> positivity
    have htsum' : π * (∑' n : ℕ, if n = 0 then (0 : ℝ) else
        ((n : ℝ) / (1 : ℕ)) ^ (2 * i) *
          (‖H1D.derivL2CLM hlo hlt (min J m) j (u n)‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt (min J m) j (v n)‖ ^ 2)) ≤ A ^ 2 := by
      simpa using htsum
    nlinarith [pi_pos]

lemma torusGalProj_torusGalSynth {a : ℝ} (hlo : 0 < a) (hlt : a < π - a) {K r : ℕ}
    (hr : 1 ≤ r) (U : TorusGal a K r) :
    torusGalProj a K r (torusGalSynth a K r U) = U := by
  have hmode0 : ∀ y ∈ symE a (π - a), cylMode0 1 (torusGalSynth a K r U) y =
      H1D.derivRep a (π - a) r U.1 0 y := fun y hy => by
    unfold cylMode0
    have heq : (fun x => torusGalSynth a K r U (x, y)) =
        fun x => H1D.derivRep a (π - a) r U.1 0 y +
          ∑ k : Fin K, (-(Real.cos (((k.1 + 1 : ℕ) : ℝ) * x) * H1D.derivRep a (π - a) r (U.2 k).1 0 y) +
            Real.sin (((k.1 + 1 : ℕ) : ℝ) * x) * H1D.derivRep a (π - a) r (U.2 k).2 0 y) :=
      funext fun x => torusGalSynth_of_mem a K r U hy
    have hcont_k : ∀ k : Fin K, Continuous (fun x =>
        -(Real.cos (((k.1 + 1 : ℕ) : ℝ) * x) * H1D.derivRep a (π - a) r (U.2 k).1 0 y) +
          Real.sin (((k.1 + 1 : ℕ) : ℝ) * x) * H1D.derivRep a (π - a) r (U.2 k).2 0 y) := fun k =>
      ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul continuous_const).neg.add
        ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).mul continuous_const)
    have hcont_sum : Continuous (fun x => ∑ k : Fin K,
        (-(Real.cos (((k.1 + 1 : ℕ) : ℝ) * x) * H1D.derivRep a (π - a) r (U.2 k).1 0 y) +
          Real.sin (((k.1 + 1 : ℕ) : ℝ) * x) * H1D.derivRep a (π - a) r (U.2 k).2 0 y)) :=
      cont_sum_tg _ fun k _ => hcont_k k
    rw [heq, intervalIntegral.integral_add intervalIntegrable_const (hcont_sum.intervalIntegrable _ _)]
    rw [intInt_sum_tg _ fun k _ => (hcont_k k).intervalIntegrable _ _]
    have hsum0 : ∑ k : Fin K, ∫ x in (0 : ℝ)..(2 * π * (1 : ℕ)),
        (-(Real.cos (((k.1 + 1 : ℕ) : ℝ) * x) * H1D.derivRep a (π - a) r (U.2 k).1 0 y) +
          Real.sin (((k.1 + 1 : ℕ) : ℝ) * x) * H1D.derivRep a (π - a) r (U.2 k).2 0 y) = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      have hi1 : IntervalIntegrable (fun x => -(Real.cos (((k.1 + 1 : ℕ) : ℝ) * x) * H1D.derivRep a (π - a) r (U.2 k).1 0 y))
          volume 0 (2 * π * (1 : ℕ)) :=
        (((Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul continuous_const).neg).intervalIntegrable _ _
      have hi2 : IntervalIntegrable (fun x => Real.sin (((k.1 + 1 : ℕ) : ℝ) * x) * H1D.derivRep a (π - a) r (U.2 k).2 0 y)
          volume 0 (2 * π * (1 : ℕ)) :=
        ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).mul continuous_const).intervalIntegrable _ _
      rw [intervalIntegral.integral_add hi1 hi2,
        intervalIntegral.integral_neg, intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const]
      have hc0 : ∫ x in (0 : ℝ)..(2 * π * (1 : ℕ)), Real.cos (((k.1 + 1 : ℕ) : ℝ) * x) = 0 := by
        simpa using PassageAux.integral_cos_int_div 1 le_rfl ((k.1 + 1 : ℕ) : ℤ) (by positivity)
      have hs0 : ∫ x in (0 : ℝ)..(2 * π * (1 : ℕ)), Real.sin (((k.1 + 1 : ℕ) : ℝ) * x) = 0 := by
        simpa using PassageAux.integral_sin_int_div 1 le_rfl ((k.1 + 1 : ℕ) : ℤ)
      rw [hc0, hs0]; ring
    rw [hsum0, add_zero, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    field_simp [pi_pos.ne']
  have hmodeCS : ∀ k : Fin K, ∀ y ∈ symE a (π - a),
      cylModeC 1 (torusGalSynth a K r U) (k.1 + 1) y = -H1D.derivRep a (π - a) r (U.2 k).1 0 y ∧
      cylModeS 1 (torusGalSynth a K r U) (k.1 + 1) y = H1D.derivRep a (π - a) r (U.2 k).2 0 y := fun k y hy => by
    have htrig : ∀ (w : ℝ → ℝ), Continuous w →
        (∫ x in (0 : ℝ)..(2 * π * (1 : ℕ)), torusGalSynth a K r U (x, y) * w x) =
        H1D.derivRep a (π - a) r U.1 0 y * (∫ x in (0 : ℝ)..(2 * π * (1 : ℕ)), w x) +
        ∑ j : Fin K, (-(H1D.derivRep a (π - a) r (U.2 j).1 0 y) *
            (∫ x in (0 : ℝ)..(2 * π * (1 : ℕ)), Real.cos (((j.1 + 1 : ℕ) : ℝ) * x) * w x) +
          H1D.derivRep a (π - a) r (U.2 j).2 0 y *
            (∫ x in (0 : ℝ)..(2 * π * (1 : ℕ)), Real.sin (((j.1 + 1 : ℕ) : ℝ) * x) * w x)) := fun w hw => by
      have heq : (fun x => torusGalSynth a K r U (x, y) * w x) =
          fun x => H1D.derivRep a (π - a) r U.1 0 y * w x +
            ∑ j : Fin K, (-(H1D.derivRep a (π - a) r (U.2 j).1 0 y) * (Real.cos (((j.1 + 1 : ℕ) : ℝ) * x) * w x) +
              H1D.derivRep a (π - a) r (U.2 j).2 0 y * (Real.sin (((j.1 + 1 : ℕ) : ℝ) * x) * w x)) := by
        ext x; rw [torusGalSynth_of_mem a K r U hy, add_mul, Finset.sum_mul]
        apply congrArg (H1D.derivRep a (π - a) r U.1 0 y * w x + ·)
        refine Finset.sum_congr rfl fun j _ => by unfold WaveMode.modeFun; ring
      have hi_0 : IntervalIntegrable (fun x => H1D.derivRep a (π - a) r U.1 0 y * w x) volume 0 (2 * π * (1 : ℕ)) :=
        (hw.const_mul _).intervalIntegrable _ _
      have hi_j : ∀ j : Fin K, IntervalIntegrable
          (fun x => -(H1D.derivRep a (π - a) r (U.2 j).1 0 y) * (Real.cos (((j.1 + 1 : ℕ) : ℝ) * x) * w x) +
            H1D.derivRep a (π - a) r (U.2 j).2 0 y * (Real.sin (((j.1 + 1 : ℕ) : ℝ) * x) * w x))
          volume 0 (2 * π * (1 : ℕ)) := fun j =>
        ((((Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul hw).const_mul _).add
          (((Real.continuous_sin.comp (continuous_const.mul continuous_id)).mul hw).const_mul _)).intervalIntegrable _ _
      rw [heq, intervalIntegral.integral_add hi_0 (intervalIntegrable_sum_tg Finset.univ fun j _ => hi_j j),
        intervalIntegral.integral_const_mul, intInt_sum_tg Finset.univ fun j _ => hi_j j]
      congr 1; refine Finset.sum_congr rfl fun j _ => ?_
      have hi_c : IntervalIntegrable (fun x => -(H1D.derivRep a (π - a) r (U.2 j).1 0 y) * (Real.cos (((j.1 + 1 : ℕ) : ℝ) * x) * w x))
          volume 0 (2 * π * (1 : ℕ)) :=
        (((Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul hw).const_mul _).intervalIntegrable _ _
      have hi_s : IntervalIntegrable (fun x => H1D.derivRep a (π - a) r (U.2 j).2 0 y * (Real.sin (((j.1 + 1 : ℕ) : ℝ) * x) * w x))
          volume 0 (2 * π * (1 : ℕ)) :=
        (((Real.continuous_sin.comp (continuous_const.mul continuous_id)).mul hw).const_mul _).intervalIntegrable _ _
      rw [intervalIntegral.integral_add hi_c hi_s, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    constructor
    · unfold cylModeC
      have h1 := htrig (fun x => Real.cos (((k.1 + 1 : ℕ) : ℝ) * x / (1 : ℕ)))
        (Real.continuous_cos.comp ((continuous_const.mul continuous_id).div_const _))
      simp only [Nat.cast_one, div_one] at h1 ⊢
      rw [h1]
      have hc0 : ∫ x in (0 : ℝ)..(2 * π * 1), Real.cos (((k.1 + 1 : ℕ) : ℝ) * x) = 0 := by
        simpa using PassageAux.integral_cos_int_div 1 le_rfl ((k.1 + 1 : ℕ) : ℤ) (by positivity)
      have hsum : ∑ j : Fin K, (-(H1D.derivRep a (π - a) r (U.2 j).1 0 y) *
            (∫ x in (0 : ℝ)..(2 * π * 1), Real.cos (((j.1 + 1 : ℕ) : ℝ) * x) * Real.cos (((k.1 + 1 : ℕ) : ℝ) * x)) +
          H1D.derivRep a (π - a) r (U.2 j).2 0 y *
            (∫ x in (0 : ℝ)..(2 * π * 1), Real.sin (((j.1 + 1 : ℕ) : ℝ) * x) * Real.cos (((k.1 + 1 : ℕ) : ℝ) * x))) =
          -(H1D.derivRep a (π - a) r (U.2 k).1 0 y) * π := by
        rw [Finset.sum_eq_single k]
        · have hcc : ∫ x in (0 : ℝ)..(2 * π * 1), Real.cos (((k.1 + 1 : ℕ) : ℝ) * x) * Real.cos (((k.1 + 1 : ℕ) : ℝ) * x) = π := by
            simpa using PassageAux.integral_cos_mul_cos 1 le_rfl (k.1 + 1) (k.1 + 1) (Nat.succ_pos _) (Nat.succ_pos _)
          have hsc : ∫ x in (0 : ℝ)..(2 * π * 1), Real.sin (((k.1 + 1 : ℕ) : ℝ) * x) * Real.cos (((k.1 + 1 : ℕ) : ℝ) * x) = 0 := by
            have := PassageAux.integral_cos_mul_sin 1 le_rfl (k.1 + 1) (k.1 + 1)
            simpa [mul_comm] using this
          rw [hcc, hsc]; ring
        · intro j _ hjk
          have hne : j.1 ≠ k.1 := fun h => hjk (Fin.ext h)
          have hcc : ∫ x in (0 : ℝ)..(2 * π * 1), Real.cos (((j.1 + 1 : ℕ) : ℝ) * x) * Real.cos (((k.1 + 1 : ℕ) : ℝ) * x) = 0 := by
            have h0 := PassageAux.integral_cos_mul_cos 1 le_rfl (j.1 + 1) (k.1 + 1) (Nat.succ_pos _) (Nat.succ_pos _)
            simpa [hne] using h0
          have hsc : ∫ x in (0 : ℝ)..(2 * π * 1), Real.sin (((j.1 + 1 : ℕ) : ℝ) * x) * Real.cos (((k.1 + 1 : ℕ) : ℝ) * x) = 0 := by
            have := PassageAux.integral_cos_mul_sin 1 le_rfl (k.1 + 1) (j.1 + 1)
            simpa [mul_comm] using this
          rw [hcc, hsc]; ring
        · intro hk; exact (hk (Finset.mem_univ k)).elim
      rw [hc0, hsum]; field_simp [pi_pos.ne']; ring
    · unfold cylModeS
      have h1 := htrig (fun x => Real.sin (((k.1 + 1 : ℕ) : ℝ) * x / (1 : ℕ)))
        (Real.continuous_sin.comp ((continuous_const.mul continuous_id).div_const _))
      simp only [Nat.cast_one, div_one] at h1 ⊢
      rw [h1]
      have hs0 : ∫ x in (0 : ℝ)..(2 * π * 1), Real.sin (((k.1 + 1 : ℕ) : ℝ) * x) = 0 := by
        simpa using PassageAux.integral_sin_int_div 1 le_rfl ((k.1 + 1 : ℕ) : ℤ)
      have hsum : ∑ j : Fin K, (-(H1D.derivRep a (π - a) r (U.2 j).1 0 y) *
            (∫ x in (0 : ℝ)..(2 * π * 1), Real.cos (((j.1 + 1 : ℕ) : ℝ) * x) * Real.sin (((k.1 + 1 : ℕ) : ℝ) * x)) +
          H1D.derivRep a (π - a) r (U.2 j).2 0 y *
            (∫ x in (0 : ℝ)..(2 * π * 1), Real.sin (((j.1 + 1 : ℕ) : ℝ) * x) * Real.sin (((k.1 + 1 : ℕ) : ℝ) * x))) =
          H1D.derivRep a (π - a) r (U.2 k).2 0 y * π := by
        rw [Finset.sum_eq_single k]
        · have hcs : ∫ x in (0 : ℝ)..(2 * π * 1), Real.cos (((k.1 + 1 : ℕ) : ℝ) * x) * Real.sin (((k.1 + 1 : ℕ) : ℝ) * x) = 0 := by
            simpa using PassageAux.integral_cos_mul_sin 1 le_rfl (k.1 + 1) (k.1 + 1)
          have hss : ∫ x in (0 : ℝ)..(2 * π * 1), Real.sin (((k.1 + 1 : ℕ) : ℝ) * x) * Real.sin (((k.1 + 1 : ℕ) : ℝ) * x) = π := by
            simpa using PassageAux.integral_sin_mul_sin 1 le_rfl (k.1 + 1) (k.1 + 1) (Nat.succ_pos _) (Nat.succ_pos _)
          rw [hcs, hss]; ring
        · intro j _ hjk
          have hne : j.1 ≠ k.1 := fun h => hjk (Fin.ext h)
          have hcs : ∫ x in (0 : ℝ)..(2 * π * 1), Real.cos (((j.1 + 1 : ℕ) : ℝ) * x) * Real.sin (((k.1 + 1 : ℕ) : ℝ) * x) = 0 := by
            simpa using PassageAux.integral_cos_mul_sin 1 le_rfl (j.1 + 1) (k.1 + 1)
          have hss : ∫ x in (0 : ℝ)..(2 * π * 1), Real.sin (((j.1 + 1 : ℕ) : ℝ) * x) * Real.sin (((k.1 + 1 : ℕ) : ℝ) * x) = 0 := by
            have h0 := PassageAux.integral_sin_mul_sin 1 le_rfl (j.1 + 1) (k.1 + 1) (Nat.succ_pos _) (Nat.succ_pos _)
            simpa [hne] using h0
          rw [hcs, hss]; ring
        · intro hk; exact (hk (Finset.mem_univ k)).elim
      rw [hs0, hsum]; field_simp [pi_pos.ne']; ring
  apply Prod.ext
  · exact liftH1D_eq_unique hlo hlt fun y hy => (hmode0 y hy).symm
  · ext k : 1
    apply Prod.ext
    · change -liftH1D a r (cylModeC 1 (torusGalSynth a K r U) (k.1 + 1)) = (U.2 k).1
      have hlift : liftH1D a r (cylModeC 1 (torusGalSynth a K r U) (k.1 + 1)) = -(U.2 k).1 := by
        refine liftH1D_eq_unique hlo hlt fun y hy => ?_
        have hneg : -(U.2 k).1 = (-1 : ℝ) • (U.2 k).1 := by simp
        rw [hneg, H1D.derivRep_smul_pt hlo r (-1) _ hr hy, (hmodeCS k y hy).1]; ring
      rw [hlift, neg_neg]
    · exact liftH1D_eq_unique hlo hlt fun y hy => (hmodeCS k y hy).2.symm

lemma torusGalProj_add {a : ℝ} (hlo : 0 < a) (hlt : a < π - a) {K r : ℕ} (hr : 1 ≤ r)
    {f g : ℝ × ℝ → ℝ} {Af Ag : ℝ} (hAf : 0 ≤ Af) (hAg : 0 ≤ Ag)
    (hf_cont : ContinuousOn f ((univ : Set ℝ) ×ˢ symE a (π - a)))
    (hg_cont : ContinuousOn g ((univ : Set ℝ) ×ˢ symE a (π - a)))
    (hf_hm : HmLeRaw 1 a (π - a) r f Af) (hg_hm : HmLeRaw 1 a (π - a) r g Ag) :
    torusGalProj a K r (fun q => f q + g q) = torusGalProj a K r f + torusGalProj a K r g := by
  have h1 := torusGalProj_spec hlo hlt (K := K) hr (min_self r).symm hAf hf_cont hf_hm
  have h2 := torusGalProj_spec hlo hlt (K := K) hr (min_self r).symm hAg hg_cont hg_hm
  have hint_fg : ∀ (w : ℝ → ℝ), Continuous w → ∀ y ∈ symE a (π - a),
      IntervalIntegrable (fun x => f (x, y) * w x) volume 0 (2 * π * (1 : ℕ)) ∧
      IntervalIntegrable (fun x => g (x, y) * w x) volume 0 (2 * π * (1 : ℕ)) := fun w hw y hy =>
    ⟨((hf_cont.comp (continuousOn_id.prodMk continuousOn_const) fun _ _ => ⟨trivial, hy⟩).mul hw.continuousOn).intervalIntegrable,
     ((hg_cont.comp (continuousOn_id.prodMk continuousOn_const) fun _ _ => ⟨trivial, hy⟩).mul hw.continuousOn).intervalIntegrable⟩
  apply Prod.ext
  · refine liftH1D_eq_unique hlo hlt fun y hy => ?_
    change H1D.derivRep a (π - a) r ((torusGalProj a K r f).1 + (torusGalProj a K r g).1) 0 y = _
    rw [H1D.derivRep_add_pt hlo hlt r _ _ hr hy, h1.1 y hy, h2.1 y hy]
    unfold cylMode0
    have ⟨hi1, hi2⟩ := hint_fg (fun _ => 1) continuous_const y hy
    simp only [mul_one] at hi1 hi2
    rw [intervalIntegral.integral_add hi1 hi2, mul_add]
  · ext k : 1
    apply Prod.ext
    · change -liftH1D a r (cylModeC 1 (fun q => f q + g q) (k.1 + 1)) =
        ((torusGalProj a K r f).2 k).1 + ((torusGalProj a K r g).2 k).1
      have hlift : liftH1D a r (cylModeC 1 (fun q => f q + g q) (k.1 + 1)) =
          -((torusGalProj a K r f).2 k).1 + -((torusGalProj a K r g).2 k).1 := by
        refine liftH1D_eq_unique hlo hlt fun y hy => ?_
        rw [H1D.derivRep_add_pt hlo hlt r _ _ hr hy]
        have hn1 : -((torusGalProj a K r f).2 k).1 = (-1 : ℝ) • ((torusGalProj a K r f).2 k).1 := by simp
        have hn2 : -((torusGalProj a K r g).2 k).1 = (-1 : ℝ) • ((torusGalProj a K r g).2 k).1 := by simp
        rw [hn1, hn2, H1D.derivRep_smul_pt hlo r (-1) _ hr hy, H1D.derivRep_smul_pt hlo r (-1) _ hr hy,
          (h1.2.1 k y hy).1, (h2.2.1 k y hy).1]
        unfold cylModeC
        have ⟨hi1, hi2⟩ := hint_fg (fun x => Real.cos (((k.1 + 1 : ℕ) : ℝ) * x / (1 : ℕ)))
          (Real.continuous_cos.comp ((continuous_const.mul continuous_id).div_const _)) y hy
        simp_rw [add_mul]
        rw [intervalIntegral.integral_add hi1 hi2, mul_add]; ring
      rw [hlift]; abel
    · refine liftH1D_eq_unique hlo hlt fun y hy => ?_
      change H1D.derivRep a (π - a) r (((torusGalProj a K r f).2 k).2 + ((torusGalProj a K r g).2 k).2) 0 y = _
      rw [H1D.derivRep_add_pt hlo hlt r _ _ hr hy, (h1.2.1 k y hy).2, (h2.2.1 k y hy).2]
      unfold cylModeS
      have ⟨hi1, hi2⟩ := hint_fg (fun x => Real.sin (((k.1 + 1 : ℕ) : ℝ) * x / (1 : ℕ)))
        (Real.continuous_sin.comp ((continuous_const.mul continuous_id).div_const _)) y hy
      simp_rw [add_mul]
      rw [intervalIntegral.integral_add hi1 hi2, mul_add]

lemma torusGalProj_smul {a : ℝ} (hlo : 0 < a) (hlt : a < π - a) {K r : ℕ} (hr : 1 ≤ r)
    (c : ℝ) {f : ℝ × ℝ → ℝ} {Af : ℝ} (hAf : 0 ≤ Af)
    (hf_cont : ContinuousOn f ((univ : Set ℝ) ×ˢ symE a (π - a)))
    (hf_hm : HmLeRaw 1 a (π - a) r f Af) :
    torusGalProj a K r (fun q => c * f q) = c • torusGalProj a K r f := by
  have h1 := torusGalProj_spec hlo hlt (K := K) hr (min_self r).symm hAf hf_cont hf_hm
  apply Prod.ext
  · refine liftH1D_eq_unique hlo hlt fun y hy => ?_
    change H1D.derivRep a (π - a) r (c • (torusGalProj a K r f).1) 0 y = _
    rw [H1D.derivRep_smul_pt hlo r c _ hr hy, h1.1 y hy]
    unfold cylMode0; rw [intervalIntegral.integral_const_mul]; ring
  · ext k : 1
    apply Prod.ext
    · change -liftH1D a r (cylModeC 1 (fun q => c * f q) (k.1 + 1)) = c • ((torusGalProj a K r f).2 k).1
      have hlift : liftH1D a r (cylModeC 1 (fun q => c * f q) (k.1 + 1)) = (-c) • ((torusGalProj a K r f).2 k).1 := by
        refine liftH1D_eq_unique hlo hlt fun y hy => ?_
        rw [H1D.derivRep_smul_pt hlo r (-c) _ hr hy, (h1.2.1 k y hy).1]
        unfold cylModeC; simp_rw [mul_assoc]; rw [intervalIntegral.integral_const_mul]; ring
      rw [hlift, neg_smul, neg_neg]
    · refine liftH1D_eq_unique hlo hlt fun y hy => ?_
      change H1D.derivRep a (π - a) r (c • ((torusGalProj a K r f).2 k).2) 0 y = _
      rw [H1D.derivRep_smul_pt hlo r c _ hr hy, (h1.2.1 k y hy).2]
      unfold cylModeS; simp_rw [mul_assoc]; rw [intervalIntegral.integral_const_mul]; ring

lemma torusGalProj_odd {a : ℝ} (hlo : 0 < a) (hlt : a < π - a) {K r : ℕ} (hr : 1 ≤ r)
    {f : ℝ × ℝ → ℝ} {Af : ℝ} (hAf : 0 ≤ Af)
    (hf_per : PerX 1 f) (hf_odd : OddGraph f)
    (hf_cont : ContinuousOn f ((univ : Set ℝ) ×ˢ symE a (π - a)))
    (hf_hm : HmLeRaw 1 a (π - a) r f Af) :
    IsOddTorusGal a K r (torusGalProj a K r f) := by
  have h1 := torusGalProj_spec hlo hlt (K := K) hr (min_self r).symm hAf hf_cont hf_hm
  have hneg : ∀ y ∈ symE a (π - a), -y ∈ symE a (π - a) := fun y hy => by simpa [symE, abs_neg] using hy
  have hper_x : ∀ (y : ℝ), Function.Periodic (fun x => f (x, y)) (2 * π) := fun y x => by
    have := hf_per (x, y); simpa only [mul_one] using this
  refine ⟨fun y hy => ?_, fun k => ⟨fun y hy => ?_, fun y hy => ?_⟩⟩
  · rw [h1.1 (-y) (hneg y hy), h1.1 y hy]
    unfold cylMode0
    simp only [Nat.cast_one, mul_one]
    have hsub := intervalIntegral.integral_comp_sub_left (fun t => f (t, -y)) (2 * π) (a := (0 : ℝ)) (b := 2 * π)
    rw [show 2 * π - 0 = 2 * π by ring, show 2 * π - 2 * π = 0 by ring] at hsub
    have heq : (fun x => f (2 * π - x, -y)) = fun x => -f (x, y) := funext fun x => by
      have h1' : f (2 * π - x, -y) = f (-x, -y) := by
        have := hper_x (-y) (-x); rwa [show -x + 2 * π = 2 * π - x by ring] at this
      rw [h1']; exact hf_odd (x, y)
    rw [← hsub, heq, intervalIntegral.integral_neg]; ring
  · rw [(h1.2.1 k (-y) (hneg y hy)).1, (h1.2.1 k y hy).1]
    unfold cylModeC; simp only [Nat.cast_one, mul_one, div_one]
    have hsub := intervalIntegral.integral_comp_sub_left
      (fun t => f (t, -y) * Real.cos (((k.1 + 1 : ℕ) : ℝ) * t)) (2 * π) (a := (0 : ℝ)) (b := 2 * π)
    rw [show 2 * π - 0 = 2 * π by ring, show 2 * π - 2 * π = 0 by ring] at hsub
    have heq : (fun x => f (2 * π - x, -y) * Real.cos (((k.1 + 1 : ℕ) : ℝ) * (2 * π - x))) =
        fun x => -(f (x, y) * Real.cos (((k.1 + 1 : ℕ) : ℝ) * x)) := funext fun x => by
      have h1' : f (2 * π - x, -y) = f (-x, -y) := by
        have := hper_x (-y) (-x); rwa [show -x + 2 * π = 2 * π - x by ring] at this
      have h2' : f (-x, -y) = -f (x, y) := hf_odd (x, y)
      have hc' : Real.cos (((k.1 + 1 : ℕ) : ℝ) * (2 * π - x)) = Real.cos (((k.1 + 1 : ℕ) : ℝ) * x) := by
        rw [show ((k.1 + 1 : ℕ) : ℝ) * (2 * π - x) = -(((k.1 + 1 : ℕ) : ℝ) * x) + ((k.1 + 1 : ℕ) : ℝ) * (2 * π) by ring,
          Real.cos_add_nat_mul_two_pi, Real.cos_neg]
      rw [h1', h2', hc']; ring
    rw [← hsub, heq, intervalIntegral.integral_neg]; ring
  · rw [(h1.2.1 k (-y) (hneg y hy)).2, (h1.2.1 k y hy).2]
    unfold cylModeS; simp only [Nat.cast_one, mul_one, div_one]
    have hsub := intervalIntegral.integral_comp_sub_left
      (fun t => f (t, -y) * Real.sin (((k.1 + 1 : ℕ) : ℝ) * t)) (2 * π) (a := (0 : ℝ)) (b := 2 * π)
    rw [show 2 * π - 0 = 2 * π by ring, show 2 * π - 2 * π = 0 by ring] at hsub
    have heq : (fun x => f (2 * π - x, -y) * Real.sin (((k.1 + 1 : ℕ) : ℝ) * (2 * π - x))) =
        fun x => f (x, y) * Real.sin (((k.1 + 1 : ℕ) : ℝ) * x) := funext fun x => by
      have h1' : f (2 * π - x, -y) = f (-x, -y) := by
        have := hper_x (-y) (-x); rwa [show -x + 2 * π = 2 * π - x by ring] at this
      have h2' : f (-x, -y) = -f (x, y) := hf_odd (x, y)
      have hs' : Real.sin (((k.1 + 1 : ℕ) : ℝ) * (2 * π - x)) = -Real.sin (((k.1 + 1 : ℕ) : ℝ) * x) := by
        rw [show ((k.1 + 1 : ℕ) : ℝ) * (2 * π - x) = -(((k.1 + 1 : ℕ) : ℝ) * x) + ((k.1 + 1 : ℕ) : ℝ) * (2 * π) by ring,
          Real.sin_add_nat_mul_two_pi, Real.sin_neg]
      rw [h1', h2', hs']; ring
    rw [← hsub, heq]

/-- Time-measurability of `τ ↦ torusGalProj a K r (F τ)` from joint Carathéodory continuity/measurability. -/
theorem aestronglyMeasurable_torusGalProj {a : ℝ} (hlo : 0 < a) (hlt : a < π - a)
    {K r : ℕ} (hr : 1 ≤ r) {t₁ t₂ M : ℝ} (_ht : t₁ ≤ t₂) (hM : 0 ≤ M)
    (F : ℝ → ℝ × ℝ → ℝ)
    (hF_cont : ∀ τ ∈ Icc t₁ t₂, ContinuousOn (F τ) ((univ : Set ℝ) ×ˢ symE a (π - a)))
    (hF_hm : ∀ τ ∈ Icc t₁ t₂, HmLeRaw 1 a (π - a) r (F τ) M)
    (hF_meas : ∀ q : ℝ × ℝ, q.2 ∈ symE a (π - a) →
      AEStronglyMeasurable (fun τ => F τ q) (volume.restrict (Icc t₁ t₂))) :
    AEStronglyMeasurable (fun τ => torusGalProj a K r (F τ)) (volume.restrict (Icc t₁ t₂)) := by
  have hspec := fun τ hτ => torusGalProj_spec hlo hlt (K := K) hr (min_self r).symm hM (hF_cont τ hτ) (hF_hm τ hτ)
  have hmode_meas : ∀ (w : ℝ → ℝ), Continuous w → ∀ y ∈ symE a (π - a),
      AEStronglyMeasurable (fun τ => ∫ x in (0 : ℝ)..(2 * π * (1 : ℕ)), F τ (x, y) * w x)
        (volume.restrict (Icc t₁ t₂)) := fun w hw y hy =>
    aestronglyMeasurable_intervalIntegral_of_caratheodory (by positivity) measurableSet_Icc
      (fun τ hτ => ((hF_cont τ hτ).comp (continuousOn_id.prodMk continuousOn_const) fun _ _ => ⟨trivial, hy⟩).mul hw.continuousOn)
      (fun x _ => (hF_meas (x, y) hy).mul_const (w x))
  have hm0 : AEStronglyMeasurable (fun τ => (torusGalProj a K r (F τ)).1) (volume.restrict (Icc t₁ t₂)) := by
    refine aestronglyMeasurable_H1D_of_pointwise hlo hlt hr measurableSet_Icc fun y hy => ?_
    refine ((hmode_meas (fun _ => 1) continuous_const y hy).const_mul (2 * π * (1 : ℕ))⁻¹).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
    dsimp only [cylMode0] at hspec; simp only [mul_one]; exact ((hspec τ hτ).1 y hy).symm
  have hmk : ∀ k : Fin K, AEStronglyMeasurable (fun τ => (torusGalProj a K r (F τ)).2 k) (volume.restrict (Icc t₁ t₂)) := fun k => by
    have hm1 : AEStronglyMeasurable (fun τ => ((torusGalProj a K r (F τ)).2 k).1) (volume.restrict (Icc t₁ t₂)) := by
      refine aestronglyMeasurable_H1D_of_pointwise hlo hlt hr measurableSet_Icc fun y hy => ?_
      refine (((hmode_meas (fun x => Real.cos (((k.1 + 1 : ℕ) : ℝ) * x / (1 : ℕ)))
          (Real.continuous_cos.comp ((continuous_const.mul continuous_id).div_const _)) y hy).const_mul (π * (1 : ℕ))⁻¹).neg).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
      exact ((hspec τ hτ).2.1 k y hy).1.symm
    have hm2 : AEStronglyMeasurable (fun τ => ((torusGalProj a K r (F τ)).2 k).2) (volume.restrict (Icc t₁ t₂)) := by
      refine aestronglyMeasurable_H1D_of_pointwise hlo hlt hr measurableSet_Icc fun y hy => ?_
      refine ((hmode_meas (fun x => Real.sin (((k.1 + 1 : ℕ) : ℝ) * x / (1 : ℕ)))
          (Real.continuous_sin.comp ((continuous_const.mul continuous_id).div_const _)) y hy).const_mul (π * (1 : ℕ))⁻¹).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
      exact ((hspec τ hτ).2.1 k y hy).2.symm
    exact hm1.prodMk hm2
  exact hm0.prodMk (aestronglyMeasurable_finPi hmk)

/-! ### Section 2: `L²` Synthesis, Exact `HasWeakDxy`, and `H^{m, J}` Parseval Norms -/

/-- Finite-mode `L²` vector type (`0 ≤ n ≤ K`) matching `TorusGal a K r`. -/
abbrev TorusGalL2 (a : ℝ) (K : ℕ) :=
  L2E a (π - a) × (Fin K → L2E a (π - a) × L2E a (π - a))

/-- `L²(cylMeas 1 a (π - a))` synthesis of a mode vector `V : TorusGalL2 a K`, using `WaveMode.modeFun` signs
(`V.1 + ∑ k, (-(V.2 k).1 * cos((k+1)x) + (V.2 k).2 * sin((k+1)x))`). -/
def torusGalSynthL2 {a : ℝ} (K : ℕ) (V : TorusGalL2 a K) :
    Lp ℝ 2 (cylMeas 1 a (π - a)) :=
  (memLp_cyl_prod_trig (N := (1 : ℝ)) (h := fun _ => (1 : ℝ))
      (Lp.memLp V.1) continuous_const (fun _ => by simp)).toLp _ +
  ∑ k : Fin K,
    (-((memLp_cyl_prod_trig (N := (1 : ℝ)) (h := fun x => Real.cos (((k.1 + 1 : ℕ) : ℝ) * x))
        (Lp.memLp (V.2 k).1) (by fun_prop) (fun x => abs_cos_le_one _)).toLp _) +
     (memLp_cyl_prod_trig (N := (1 : ℝ)) (h := fun x => Real.sin (((k.1 + 1 : ℕ) : ℝ) * x))
        (Lp.memLp (V.2 k).2) (by fun_prop) (fun x => abs_sin_le_one _)).toLp _)

lemma torusGalSynthL2_coeFn {a : ℝ} (K : ℕ) (V : TorusGalL2 a K) :
    (torusGalSynthL2 K V : ℝ × ℝ → ℝ) =ᵐ[cylMeas 1 a (π - a)]
      fun q => (V.1 : ℝ → ℝ) q.2 +
        ∑ k : Fin K, (-(Real.cos (((k.1 + 1 : ℕ) : ℝ) * q.1) * ((V.2 k).1 : ℝ → ℝ) q.2) +
          Real.sin (((k.1 + 1 : ℕ) : ℝ) * q.1) * ((V.2 k).2 : ℝ → ℝ) q.2) := by
  have hsum_ae : ∀ (s : Finset (Fin K)) (f : Fin K → Lp ℝ 2 (cylMeas 1 a (π - a))),
      ((∑ k ∈ s, f k : Lp ℝ 2 (cylMeas 1 a (π - a))) : ℝ × ℝ → ℝ) =ᵐ[cylMeas 1 a (π - a)]
        fun q => ∑ k ∈ s, (f k : ℝ × ℝ → ℝ) q := by
    intro s f
    induction s using Finset.induction_on with
    | empty =>
      filter_upwards [Lp.coeFn_zero ℝ 2 (cylMeas 1 a (π - a))] with q hq; simpa using hq
    | insert x s hx ih =>
      rw [Finset.sum_insert hx]
      filter_upwards [Lp.coeFn_add (f x) (∑ b ∈ s, f b), ih] with q h1 h2
      rw [h1, Pi.add_apply, h2, Finset.sum_insert hx]
  have h0_lp := memLp_cyl_prod_trig (N := (1 : ℝ)) (h := fun _ => (1 : ℝ))
    (Lp.memLp V.1) continuous_const (fun _ => by simp)
  have hterm : ∀ k : Fin K,
      (((-((memLp_cyl_prod_trig (N := (1 : ℝ)) (h := fun x => Real.cos (((k.1 + 1 : ℕ) : ℝ) * x))
            (Lp.memLp (V.2 k).1) (by fun_prop) (fun x => abs_cos_le_one _)).toLp _) +
         (memLp_cyl_prod_trig (N := (1 : ℝ)) (h := fun x => Real.sin (((k.1 + 1 : ℕ) : ℝ) * x))
            (Lp.memLp (V.2 k).2) (by fun_prop) (fun x => abs_sin_le_one _)).toLp _) :
          Lp ℝ 2 (cylMeas 1 a (π - a))) : ℝ × ℝ → ℝ) =ᵐ[cylMeas 1 a (π - a)]
        fun q => -(Real.cos (((k.1 + 1 : ℕ) : ℝ) * q.1) * ((V.2 k).1 : ℝ → ℝ) q.2) +
          Real.sin (((k.1 + 1 : ℕ) : ℝ) * q.1) * ((V.2 k).2 : ℝ → ℝ) q.2 := fun k => by
    have h1_lp := memLp_cyl_prod_trig (N := (1 : ℝ)) (h := fun x => Real.cos (((k.1 + 1 : ℕ) : ℝ) * x))
      (Lp.memLp (V.2 k).1) (by fun_prop) (fun x => abs_cos_le_one _)
    have h2_lp := memLp_cyl_prod_trig (N := (1 : ℝ)) (h := fun x => Real.sin (((k.1 + 1 : ℕ) : ℝ) * x))
      (Lp.memLp (V.2 k).2) (by fun_prop) (fun x => abs_sin_le_one _)
    filter_upwards [Lp.coeFn_add (-(h1_lp.toLp _)) (h2_lp.toLp _), Lp.coeFn_neg (h1_lp.toLp _),
      h1_lp.coeFn_toLp, h2_lp.coeFn_toLp] with q ha hn h1 h2
    rw [ha, Pi.add_apply, hn, Pi.neg_apply, h1, h2]; ring
  have hall := Filter.eventually_all.2 hterm
  filter_upwards [Lp.coeFn_add (h0_lp.toLp _) _, h0_lp.coeFn_toLp, hsum_ae Finset.univ _, hall] with q ha h0 hs hk
  rw [torusGalSynthL2, ha, Pi.add_apply, h0, mul_one, hs]
  congr 1; exact Finset.sum_congr rfl fun k _ => hk k

/-- Exact Parseval inner product on `torusGalSynthL2`. -/
lemma torusGalSynthL2_inner {a : ℝ} (hlo : 0 < a) (K : ℕ) (V W : TorusGalL2 a K) :
    ⟪torusGalSynthL2 K V, torusGalSynthL2 K W⟫ =
      (2 * π) * ⟪V.1, W.1⟫ + π * ∑ k : Fin K, (⟪(V.2 k).1, (W.2 k).1⟫ + ⟪(V.2 k).2, (W.2 k).2⟫) := by
  have : IsFiniteMeasure (volume.restrict (symE a (π - a))) := isFiniteMeasure_symE hlo
  rw [L2.inner_def]
  have hprod_int : Integrable (fun q : ℝ × ℝ =>
      ((V.1 : ℝ → ℝ) q.2 + ∑ k : Fin K, (-(Real.cos (((k.1 + 1 : ℕ) : ℝ) * q.1) * ((V.2 k).1 : ℝ → ℝ) q.2) +
          Real.sin (((k.1 + 1 : ℕ) : ℝ) * q.1) * ((V.2 k).2 : ℝ → ℝ) q.2)) *
      ((W.1 : ℝ → ℝ) q.2 + ∑ k : Fin K, (-(Real.cos (((k.1 + 1 : ℕ) : ℝ) * q.1) * ((W.2 k).1 : ℝ → ℝ) q.2) +
          Real.sin (((k.1 + 1 : ℕ) : ℝ) * q.1) * ((W.2 k).2 : ℝ → ℝ) q.2))) (cylMeas 1 a (π - a)) := by
    refine ((Lp.memLp (torusGalSynthL2 K V)).integrable_mul (Lp.memLp (torusGalSynthL2 K W))).congr ?_
    filter_upwards [torusGalSynthL2_coeFn K V, torusGalSynthL2_coeFn K W] with q h1 h2
    change (torusGalSynthL2 K V : ℝ × ℝ → ℝ) q * (torusGalSynthL2 K W : ℝ × ℝ → ℝ) q = _
    rw [h1, h2]
  have hcongr : (∫ q, ⟪(torusGalSynthL2 K V : ℝ × ℝ → ℝ) q, (torusGalSynthL2 K W : ℝ × ℝ → ℝ) q⟫ ∂(cylMeas 1 a (π - a))) =
      ∫ q, ((V.1 : ℝ → ℝ) q.2 + ∑ k : Fin K, (-(Real.cos (((k.1 + 1 : ℕ) : ℝ) * q.1) * ((V.2 k).1 : ℝ → ℝ) q.2) +
          Real.sin (((k.1 + 1 : ℕ) : ℝ) * q.1) * ((V.2 k).2 : ℝ → ℝ) q.2)) *
        ((W.1 : ℝ → ℝ) q.2 + ∑ k : Fin K, (-(Real.cos (((k.1 + 1 : ℕ) : ℝ) * q.1) * ((W.2 k).1 : ℝ → ℝ) q.2) +
          Real.sin (((k.1 + 1 : ℕ) : ℝ) * q.1) * ((W.2 k).2 : ℝ → ℝ) q.2)) ∂(cylMeas 1 a (π - a)) := by
    refine integral_congr_ae ?_
    filter_upwards [torusGalSynthL2_coeFn K V, torusGalSynthL2_coeFn K W] with q h1 h2
    rw [h1, h2, real_inner_eq_re_inner, mul_comm]; rfl
  rw [hcongr, cylMeas, integral_prod_symm _ hprod_int]
  have hinner : ∀ y : ℝ,
      (∫ x in Ioc (0 : ℝ) (2 * π * 1),
        ((V.1 : ℝ → ℝ) y + ∑ k : Fin K, (-(Real.cos (((k.1 + 1 : ℕ) : ℝ) * x) * ((V.2 k).1 : ℝ → ℝ) y) +
            Real.sin (((k.1 + 1 : ℕ) : ℝ) * x) * ((V.2 k).2 : ℝ → ℝ) y)) *
        ((W.1 : ℝ → ℝ) y + ∑ k : Fin K, (-(Real.cos (((k.1 + 1 : ℕ) : ℝ) * x) * ((W.2 k).1 : ℝ → ℝ) y) +
            Real.sin (((k.1 + 1 : ℕ) : ℝ) * x) * ((W.2 k).2 : ℝ → ℝ) y))) =
      (2 * π) * ((V.1 : ℝ → ℝ) y * (W.1 : ℝ → ℝ) y) +
        π * ∑ k : Fin K, (((V.2 k).1 : ℝ → ℝ) y * ((W.2 k).1 : ℝ → ℝ) y +
          ((V.2 k).2 : ℝ → ℝ) y * ((W.2 k).2 : ℝ → ℝ) y) := fun y => by
    rw [← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * π * 1), mul_one]
    set a0 := (V.1 : ℝ → ℝ) y
    set b0 := (W.1 : ℝ → ℝ) y
    set av : Fin K → ℝ := fun k => ((V.2 k).1 : ℝ → ℝ) y
    set bv : Fin K → ℝ := fun k => ((V.2 k).2 : ℝ → ℝ) y
    set aw : Fin K → ℝ := fun k => ((W.2 k).1 : ℝ → ℝ) y
    set bw : Fin K → ℝ := fun k => ((W.2 k).2 : ℝ → ℝ) y
    have hcont_c : ∀ k : Fin K, Continuous (fun x => Real.cos (((k.1 + 1 : ℕ) : ℝ) * x)) := fun k => by fun_prop
    have hcont_s : ∀ k : Fin K, Continuous (fun x => Real.sin (((k.1 + 1 : ℕ) : ℝ) * x)) := fun k => by fun_prop
    have hexp : (fun x => (a0 + ∑ k : Fin K, (-(Real.cos (((k.1 + 1 : ℕ) : ℝ) * x) * av k) +
          Real.sin (((k.1 + 1 : ℕ) : ℝ) * x) * bv k)) *
        (b0 + ∑ k : Fin K, (-(Real.cos (((k.1 + 1 : ℕ) : ℝ) * x) * aw k) +
          Real.sin (((k.1 + 1 : ℕ) : ℝ) * x) * bw k))) =
        fun x => a0 * b0 +
          ∑ k : Fin K, ((b0 * (-(av k)) + a0 * (-(aw k))) * Real.cos (((k.1 + 1 : ℕ) : ℝ) * x) +
            (b0 * bv k + a0 * bw k) * Real.sin (((k.1 + 1 : ℕ) : ℝ) * x)) +
          ∑ j : Fin K, ∑ k : Fin K,
            (av j * aw k * (Real.cos (((j.1 + 1 : ℕ) : ℝ) * x) * Real.cos (((k.1 + 1 : ℕ) : ℝ) * x)) -
             av j * bw k * (Real.cos (((j.1 + 1 : ℕ) : ℝ) * x) * Real.sin (((k.1 + 1 : ℕ) : ℝ) * x)) -
             bv j * aw k * (Real.sin (((j.1 + 1 : ℕ) : ℝ) * x) * Real.cos (((k.1 + 1 : ℕ) : ℝ) * x)) +
             bv j * bw k * (Real.sin (((j.1 + 1 : ℕ) : ℝ) * x) * Real.sin (((k.1 + 1 : ℕ) : ℝ) * x))) := by
      ext x
      rw [add_mul, mul_add, mul_add, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
      have h1 : ∑ k : Fin K, a0 * (-(Real.cos (((k.1 + 1 : ℕ) : ℝ) * x) * aw k) +
            Real.sin (((k.1 + 1 : ℕ) : ℝ) * x) * bw k) +
          ∑ k : Fin K, (-(Real.cos (((k.1 + 1 : ℕ) : ℝ) * x) * av k) +
            Real.sin (((k.1 + 1 : ℕ) : ℝ) * x) * bv k) * b0 =
          ∑ k : Fin K, ((b0 * (-(av k)) + a0 * (-(aw k))) * Real.cos (((k.1 + 1 : ℕ) : ℝ) * x) +
            (b0 * bv k + a0 * bw k) * Real.sin (((k.1 + 1 : ℕ) : ℝ) * x)) := by
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun k _ => by ring
      have h2 : ∑ j : Fin K, (-(Real.cos (((j.1 + 1 : ℕ) : ℝ) * x) * av j) +
            Real.sin (((j.1 + 1 : ℕ) : ℝ) * x) * bv j) *
            ∑ k : Fin K, (-(Real.cos (((k.1 + 1 : ℕ) : ℝ) * x) * aw k) +
              Real.sin (((k.1 + 1 : ℕ) : ℝ) * x) * bw k) =
          ∑ j : Fin K, ∑ k : Fin K,
            (av j * aw k * (Real.cos (((j.1 + 1 : ℕ) : ℝ) * x) * Real.cos (((k.1 + 1 : ℕ) : ℝ) * x)) -
             av j * bw k * (Real.cos (((j.1 + 1 : ℕ) : ℝ) * x) * Real.sin (((k.1 + 1 : ℕ) : ℝ) * x)) -
             bv j * aw k * (Real.sin (((j.1 + 1 : ℕ) : ℝ) * x) * Real.cos (((k.1 + 1 : ℕ) : ℝ) * x)) +
             bv j * bw k * (Real.sin (((j.1 + 1 : ℕ) : ℝ) * x) * Real.sin (((k.1 + 1 : ℕ) : ℝ) * x))) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
      linarith
    rw [hexp]
    have hi_lin : IntervalIntegrable (fun x => ∑ k : Fin K,
        ((b0 * -av k + a0 * -aw k) * Real.cos (((k.1 + 1 : ℕ) : ℝ) * x) +
          (b0 * bv k + a0 * bw k) * Real.sin (((k.1 + 1 : ℕ) : ℝ) * x))) volume 0 (2 * π) :=
      (cont_sum_tg Finset.univ fun k _ => (continuous_const.mul (hcont_c k)).add (continuous_const.mul (hcont_s k))).intervalIntegrable _ _
    have hi_quad : IntervalIntegrable (fun x => ∑ j : Fin K, ∑ k : Fin K,
        (av j * aw k * (Real.cos (((j.1 + 1 : ℕ) : ℝ) * x) * Real.cos (((k.1 + 1 : ℕ) : ℝ) * x)) -
         av j * bw k * (Real.cos (((j.1 + 1 : ℕ) : ℝ) * x) * Real.sin (((k.1 + 1 : ℕ) : ℝ) * x)) -
         bv j * aw k * (Real.sin (((j.1 + 1 : ℕ) : ℝ) * x) * Real.cos (((k.1 + 1 : ℕ) : ℝ) * x)) +
         bv j * bw k * (Real.sin (((j.1 + 1 : ℕ) : ℝ) * x) * Real.sin (((k.1 + 1 : ℕ) : ℝ) * x)))) volume 0 (2 * π) :=
      (cont_sum_tg Finset.univ fun j _ => cont_sum_tg Finset.univ fun k _ =>
        (((continuous_const.mul ((hcont_c j).mul (hcont_c k))).sub
          (continuous_const.mul ((hcont_c j).mul (hcont_s k)))).sub
          (continuous_const.mul ((hcont_s j).mul (hcont_c k)))).add
          (continuous_const.mul ((hcont_s j).mul (hcont_s k)))).intervalIntegrable _ _
    rw [intervalIntegral.integral_add (intervalIntegrable_const.add hi_lin) hi_quad,
      intervalIntegral.integral_add intervalIntegrable_const hi_lin,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    have hlin0 : (∫ x in (0 : ℝ)..(2 * π), ∑ k : Fin K,
        ((b0 * -av k + a0 * -aw k) * Real.cos (((k.1 + 1 : ℕ) : ℝ) * x) +
          (b0 * bv k + a0 * bw k) * Real.sin (((k.1 + 1 : ℕ) : ℝ) * x))) = 0 := by
      have hi_lin_k : ∀ k : Fin K, IntervalIntegrable (fun x =>
          (b0 * -av k + a0 * -aw k) * Real.cos (((k.1 + 1 : ℕ) : ℝ) * x) +
            (b0 * bv k + a0 * bw k) * Real.sin (((k.1 + 1 : ℕ) : ℝ) * x)) volume 0 (2 * π) := fun k =>
        ((continuous_const.mul (hcont_c k)).add (continuous_const.mul (hcont_s k))).intervalIntegrable _ _
      rw [intInt_sum_tg Finset.univ fun k _ => hi_lin_k k]
      refine Finset.sum_eq_zero fun k _ => ?_
      have hi_c : IntervalIntegrable (fun x => (b0 * -av k + a0 * -aw k) * Real.cos (((k.1 + 1 : ℕ) : ℝ) * x)) volume 0 (2 * π) :=
        (continuous_const.mul (hcont_c k)).intervalIntegrable _ _
      have hi_s : IntervalIntegrable (fun x => (b0 * bv k + a0 * bw k) * Real.sin (((k.1 + 1 : ℕ) : ℝ) * x)) volume 0 (2 * π) :=
        (continuous_const.mul (hcont_s k)).intervalIntegrable _ _
      rw [intervalIntegral.integral_add hi_c hi_s,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      have hc0 : ∫ x in (0 : ℝ)..(2 * π), Real.cos (((k.1 + 1 : ℕ) : ℝ) * x) = 0 := by
        simpa using PassageAux.integral_cos_int_div 1 le_rfl ((k.1 + 1 : ℕ) : ℤ) (by positivity)
      have hs0 : ∫ x in (0 : ℝ)..(2 * π), Real.sin (((k.1 + 1 : ℕ) : ℝ) * x) = 0 := by
        simpa using PassageAux.integral_sin_int_div 1 le_rfl ((k.1 + 1 : ℕ) : ℤ)
      rw [hc0, hs0]; ring
    have hquad_eq : (∫ x in (0 : ℝ)..(2 * π), ∑ j : Fin K, ∑ k : Fin K,
        (av j * aw k * (Real.cos (((j.1 + 1 : ℕ) : ℝ) * x) * Real.cos (((k.1 + 1 : ℕ) : ℝ) * x)) -
         av j * bw k * (Real.cos (((j.1 + 1 : ℕ) : ℝ) * x) * Real.sin (((k.1 + 1 : ℕ) : ℝ) * x)) -
         bv j * aw k * (Real.sin (((j.1 + 1 : ℕ) : ℝ) * x) * Real.cos (((k.1 + 1 : ℕ) : ℝ) * x)) +
         bv j * bw k * (Real.sin (((j.1 + 1 : ℕ) : ℝ) * x) * Real.sin (((k.1 + 1 : ℕ) : ℝ) * x)))) =
        π * ∑ k : Fin K, (av k * aw k + bv k * bw k) := by
      have hi_jk : ∀ j k : Fin K, IntervalIntegrable (fun x =>
          av j * aw k * (Real.cos (((j.1 + 1 : ℕ) : ℝ) * x) * Real.cos (((k.1 + 1 : ℕ) : ℝ) * x)) -
          av j * bw k * (Real.cos (((j.1 + 1 : ℕ) : ℝ) * x) * Real.sin (((k.1 + 1 : ℕ) : ℝ) * x)) -
          bv j * aw k * (Real.sin (((j.1 + 1 : ℕ) : ℝ) * x) * Real.cos (((k.1 + 1 : ℕ) : ℝ) * x)) +
          bv j * bw k * (Real.sin (((j.1 + 1 : ℕ) : ℝ) * x) * Real.sin (((k.1 + 1 : ℕ) : ℝ) * x))) volume 0 (2 * π) := fun j k =>
        ((((continuous_const.mul ((hcont_c j).mul (hcont_c k))).sub
          (continuous_const.mul ((hcont_c j).mul (hcont_s k)))).sub
          (continuous_const.mul ((hcont_s j).mul (hcont_c k)))).add
          (continuous_const.mul ((hcont_s j).mul (hcont_s k)))).intervalIntegrable _ _
      rw [intInt_sum_tg Finset.univ fun j _ => intervalIntegrable_sum_tg Finset.univ fun k _ => hi_jk j k, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [intInt_sum_tg Finset.univ fun k _ => hi_jk j k]
      rw [Finset.sum_eq_single j]
      · have h1 : IntervalIntegrable (fun x => av j * aw j * (Real.cos (((j.1 + 1 : ℕ) : ℝ) * x) * Real.cos (((j.1 + 1 : ℕ) : ℝ) * x))) volume 0 (2 * π) :=
          (continuous_const.mul ((hcont_c j).mul (hcont_c j))).intervalIntegrable _ _
        have h2 : IntervalIntegrable (fun x => av j * bw j * (Real.cos (((j.1 + 1 : ℕ) : ℝ) * x) * Real.sin (((j.1 + 1 : ℕ) : ℝ) * x))) volume 0 (2 * π) :=
          (continuous_const.mul ((hcont_c j).mul (hcont_s j))).intervalIntegrable _ _
        have h3 : IntervalIntegrable (fun x => bv j * aw j * (Real.sin (((j.1 + 1 : ℕ) : ℝ) * x) * Real.cos (((j.1 + 1 : ℕ) : ℝ) * x))) volume 0 (2 * π) :=
          (continuous_const.mul ((hcont_s j).mul (hcont_c j))).intervalIntegrable _ _
        have h4 : IntervalIntegrable (fun x => bv j * bw j * (Real.sin (((j.1 + 1 : ℕ) : ℝ) * x) * Real.sin (((j.1 + 1 : ℕ) : ℝ) * x))) volume 0 (2 * π) :=
          (continuous_const.mul ((hcont_s j).mul (hcont_s j))).intervalIntegrable _ _
        rw [intervalIntegral.integral_add ((h1.sub h2).sub h3) h4,
          intervalIntegral.integral_sub (h1.sub h2) h3,
          intervalIntegral.integral_sub h1 h2,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
        have hcc : ∫ x in (0 : ℝ)..(2 * π), Real.cos (((j.1 + 1 : ℕ) : ℝ) * x) * Real.cos (((j.1 + 1 : ℕ) : ℝ) * x) = π := by
          simpa using PassageAux.integral_cos_mul_cos 1 le_rfl (j.1 + 1) (j.1 + 1) (Nat.succ_pos _) (Nat.succ_pos _)
        have hss : ∫ x in (0 : ℝ)..(2 * π), Real.sin (((j.1 + 1 : ℕ) : ℝ) * x) * Real.sin (((j.1 + 1 : ℕ) : ℝ) * x) = π := by
          simpa using PassageAux.integral_sin_mul_sin 1 le_rfl (j.1 + 1) (j.1 + 1) (Nat.succ_pos _) (Nat.succ_pos _)
        have hcs : ∫ x in (0 : ℝ)..(2 * π), Real.cos (((j.1 + 1 : ℕ) : ℝ) * x) * Real.sin (((j.1 + 1 : ℕ) : ℝ) * x) = 0 := by
          simpa using PassageAux.integral_cos_mul_sin 1 le_rfl (j.1 + 1) (j.1 + 1)
        have hsc : ∫ x in (0 : ℝ)..(2 * π), Real.sin (((j.1 + 1 : ℕ) : ℝ) * x) * Real.cos (((j.1 + 1 : ℕ) : ℝ) * x) = 0 := by
          have := PassageAux.integral_cos_mul_sin 1 le_rfl (j.1 + 1) (j.1 + 1); simpa [mul_comm] using this
        rw [hcc, hss, hcs, hsc]; ring
      · intro k _ hkj
        have hne : j.1 ≠ k.1 := fun h => hkj (Fin.ext h).symm
        have h1 : IntervalIntegrable (fun x => av j * aw k * (Real.cos (((j.1 + 1 : ℕ) : ℝ) * x) * Real.cos (((k.1 + 1 : ℕ) : ℝ) * x))) volume 0 (2 * π) :=
          (continuous_const.mul ((hcont_c j).mul (hcont_c k))).intervalIntegrable _ _
        have h2 : IntervalIntegrable (fun x => av j * bw k * (Real.cos (((j.1 + 1 : ℕ) : ℝ) * x) * Real.sin (((k.1 + 1 : ℕ) : ℝ) * x))) volume 0 (2 * π) :=
          (continuous_const.mul ((hcont_c j).mul (hcont_s k))).intervalIntegrable _ _
        have h3 : IntervalIntegrable (fun x => bv j * aw k * (Real.sin (((j.1 + 1 : ℕ) : ℝ) * x) * Real.cos (((k.1 + 1 : ℕ) : ℝ) * x))) volume 0 (2 * π) :=
          (continuous_const.mul ((hcont_s j).mul (hcont_c k))).intervalIntegrable _ _
        have h4 : IntervalIntegrable (fun x => bv j * bw k * (Real.sin (((j.1 + 1 : ℕ) : ℝ) * x) * Real.sin (((k.1 + 1 : ℕ) : ℝ) * x))) volume 0 (2 * π) :=
          (continuous_const.mul ((hcont_s j).mul (hcont_s k))).intervalIntegrable _ _
        rw [intervalIntegral.integral_add ((h1.sub h2).sub h3) h4,
          intervalIntegral.integral_sub (h1.sub h2) h3,
          intervalIntegral.integral_sub h1 h2,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
        have hcc : ∫ x in (0 : ℝ)..(2 * π), Real.cos (((j.1 + 1 : ℕ) : ℝ) * x) * Real.cos (((k.1 + 1 : ℕ) : ℝ) * x) = 0 := by
          have h0 := PassageAux.integral_cos_mul_cos 1 le_rfl (j.1 + 1) (k.1 + 1) (Nat.succ_pos _) (Nat.succ_pos _)
          simpa [hne] using h0
        have hss : ∫ x in (0 : ℝ)..(2 * π), Real.sin (((j.1 + 1 : ℕ) : ℝ) * x) * Real.sin (((k.1 + 1 : ℕ) : ℝ) * x) = 0 := by
          have h0 := PassageAux.integral_sin_mul_sin 1 le_rfl (j.1 + 1) (k.1 + 1) (Nat.succ_pos _) (Nat.succ_pos _)
          simpa [hne] using h0
        have hcs : ∫ x in (0 : ℝ)..(2 * π), Real.cos (((j.1 + 1 : ℕ) : ℝ) * x) * Real.sin (((k.1 + 1 : ℕ) : ℝ) * x) = 0 := by
          simpa using PassageAux.integral_cos_mul_sin 1 le_rfl (j.1 + 1) (k.1 + 1)
        have hsc : ∫ x in (0 : ℝ)..(2 * π), Real.sin (((j.1 + 1 : ℕ) : ℝ) * x) * Real.cos (((k.1 + 1 : ℕ) : ℝ) * x) = 0 := by
          have := PassageAux.integral_cos_mul_sin 1 le_rfl (k.1 + 1) (j.1 + 1); simpa [mul_comm] using this
        rw [hcc, hss, hcs, hsc]; ring
      · intro hj; exact (hj (Finset.mem_univ j)).elim
    rw [hlin0, add_zero, hquad_eq]
  simp_rw [hinner]
  have hi0 : Integrable (fun y => (2 * π) * ((V.1 : ℝ → ℝ) y * (W.1 : ℝ → ℝ) y)) (volume.restrict (symE a (π - a))) :=
    ((Lp.memLp V.1).integrable_mul (Lp.memLp W.1)).const_mul _
  have hik : ∀ k : Fin K, Integrable (fun y => ((V.2 k).1 : ℝ → ℝ) y * ((W.2 k).1 : ℝ → ℝ) y +
      ((V.2 k).2 : ℝ → ℝ) y * ((W.2 k).2 : ℝ → ℝ) y) (volume.restrict (symE a (π - a))) := fun k =>
    ((Lp.memLp (V.2 k).1).integrable_mul (Lp.memLp (W.2 k).1)).add
      ((Lp.memLp (V.2 k).2).integrable_mul (Lp.memLp (W.2 k).2))
  rw [integral_add hi0 ((integrable_sum_tg _ fun k _ => hik k).const_mul _),
    integral_const_mul, integral_const_mul, integral_sum_tg _ fun k _ => hik k]
  have hip : ∀ x y : L2E a (π - a), (∫ t in symE a (π - a), (x : ℝ → ℝ) t * (y : ℝ → ℝ) t) = ⟪x, y⟫ := fun x y => by
    rw [L2.inner_def]; refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    change (x : ℝ → ℝ) t * (y : ℝ → ℝ) t = ⟪(x : ℝ → ℝ) t, (y : ℝ → ℝ) t⟫
    rw [real_inner_eq_re_inner]; simp [RCLike.inner_apply, mul_comm]
  rw [hip V.1 W.1]
  congr 2; refine Finset.sum_congr rfl fun k _ => ?_
  have hi1 : Integrable (fun y => ((V.2 k).1 : ℝ → ℝ) y * ((W.2 k).1 : ℝ → ℝ) y) (volume.restrict (symE a (π - a))) :=
    (Lp.memLp (V.2 k).1).integrable_mul (Lp.memLp (W.2 k).1)
  have hi2 : Integrable (fun y => ((V.2 k).2 : ℝ → ℝ) y * ((W.2 k).2 : ℝ → ℝ) y) (volume.restrict (symE a (π - a))) :=
    (Lp.memLp (V.2 k).2).integrable_mul (Lp.memLp (W.2 k).2)
  rw [integral_add hi1 hi2, hip, hip]

lemma torusGalSynthL2_norm_sq {a : ℝ} (hlo : 0 < a) (K : ℕ) (V : TorusGalL2 a K) :
    ‖torusGalSynthL2 K V‖ ^ 2 =
      (2 * π) * ‖V.1‖ ^ 2 + π * ∑ k : Fin K, (‖(V.2 k).1‖ ^ 2 + ‖(V.2 k).2‖ ^ 2) := by
  rw [← real_inner_self_eq_norm_sq, torusGalSynthL2_inner hlo K V V]
  simp only [real_inner_self_eq_norm_sq]

/-- `i`-th iterate of `torusGalDxCLM` as a CLM (without `NormedRing` `pow` instance overhead). -/
def torusGalDxPow (a : ℝ) (K r : ℕ) : ℕ → (TorusGal a K r →L[ℝ] TorusGal a K r)
  | 0 => ContinuousLinearMap.id ℝ _
  | i + 1 => (torusGalDxPow a K r i).comp (torusGalDxCLM a K r)

lemma torusGalDxPow_succ_left (a : ℝ) (K r : ℕ) (t : ℕ) (U : TorusGal a K r) :
    torusGalDxPow a K r (t + 1) U = torusGalDxCLM a K r (torusGalDxPow a K r t U) := by
  induction t generalizing U with
  | zero => rfl
  | succ t ih => exact ih (torusGalDxCLM a K r U)

/-- Modewise `(i, j)`-derivative `L²` vector `torusGalDerivModes` as a CLM on `TorusGal a K r`!
Uses `torusGalDxPow` so there is zero `i % 4` case splitting! -/
def torusGalDerivModes {a : ℝ} (hlo : 0 < a) (hlt : a < π - a) (K r i j : ℕ) :
    TorusGal a K r →L[ℝ] TorusGalL2 a K :=
  let DxI : TorusGal a K r →L[ℝ] TorusGal a K r := torusGalDxPow a K r i
  ((H1D.derivL2CLM hlo hlt r j).comp ((ContinuousLinearMap.fst ℝ _ _).comp DxI)).prod
    (ContinuousLinearMap.pi fun k : Fin K =>
      let pk := (ContinuousLinearMap.proj k).comp ((ContinuousLinearMap.snd ℝ (H1D a (π - a) r) _).comp DxI)
      ((H1D.derivL2CLM hlo hlt r j).comp ((ContinuousLinearMap.fst ℝ _ _).comp pk)).prod
        ((H1D.derivL2CLM hlo hlt r j).comp ((ContinuousLinearMap.snd ℝ _ _).comp pk)))

lemma torusGalDerivModes_zero_fst {a : ℝ} (hlo : 0 < a) (hlt : a < π - a) (K r j : ℕ) (V : TorusGal a K r) :
    (torusGalDerivModes hlo hlt K r 0 j V).1 = H1D.derivL2CLM hlo hlt r j V.1 := by
  simp only [torusGalDerivModes, torusGalDxPow, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.id_apply]

lemma torusGalDerivModes_zero_snd {a : ℝ} (hlo : 0 < a) (hlt : a < π - a) (K r j : ℕ) (V : TorusGal a K r) (k : Fin K) :
    (torusGalDerivModes hlo hlt K r 0 j V).2 k =
      (H1D.derivL2CLM hlo hlt r j (V.2 k).1, H1D.derivL2CLM hlo hlt r j (V.2 k).2) := by
  simp only [torusGalDerivModes, torusGalDxPow, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    ContinuousLinearMap.pi_apply, ContinuousLinearMap.proj_apply, ContinuousLinearMap.id_apply]

/-- Squared `L²` norm of the `(i, j)`-th weak derivative of `torusGalSynth U`. -/
def torusGalDerivSq {a : ℝ} (hlo : 0 < a) (hlt : a < π - a) (K r i j : ℕ) (U : TorusGal a K r) : ℝ :=
  let V := torusGalDerivModes hlo hlt K r i j U
  (2 * π) * ‖V.1‖ ^ 2 + π * ∑ k : Fin K, (‖(V.2 k).1‖ ^ 2 + ‖(V.2 k).2‖ ^ 2)

lemma torusGalDerivSq_eq_norm_sq {a : ℝ} (hlo : 0 < a) (hlt : a < π - a) (K r i j : ℕ) (U : TorusGal a K r) :
    torusGalDerivSq hlo hlt K r i j U = ‖torusGalSynthL2 K (torusGalDerivModes hlo hlt K r i j U)‖ ^ 2 :=
  (torusGalSynthL2_norm_sq hlo K _).symm

lemma torusGalDerivSq_nonneg {a : ℝ} (hlo : 0 < a) (hlt : a < π - a) (K r i j : ℕ) (U : TorusGal a K r) :
    0 ≤ torusGalDerivSq hlo hlt K r i j U := by
  rw [torusGalDerivSq_eq_norm_sq]; exact sq_nonneg _

/-- Exact modewise formula for `torusGalDerivSq`:
- For `i = 0`: `(2π) ‖∂_y^j U.1‖² + π ∑ k (‖∂_y^j A_k‖² + ‖∂_y^j B_k‖²)`,
- For `1 ≤ i`: `π ∑ k (k+1)^{2i} (‖∂_y^j A_k‖² + ‖∂_y^j B_k‖²)`! -/
lemma torusGalDerivSq_formula {a : ℝ} (hlo : 0 < a) (hlt : a < π - a) (K r i j : ℕ) (U : TorusGal a K r) :
    torusGalDerivSq hlo hlt K r i j U =
      (if i = 0 then (2 * π) * ‖H1D.derivL2CLM hlo hlt r j U.1‖ ^ 2 else 0) +
      π * ∑ k : Fin K, (((k.1 + 1 : ℕ) : ℝ) ^ (2 * i) *
        (‖H1D.derivL2CLM hlo hlt r j (U.2 k).1‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt r j (U.2 k).2‖ ^ 2)) := by
  have hmode0 : ∀ t : ℕ, (torusGalDxPow a K r t U).1 = if t = 0 then U.1 else 0 := by
    intro t; cases t with
    | zero => rfl
    | succ t' =>
      rw [torusGalDxPow_succ_left]
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      exact torusGalDxCLM_apply_zero a K r (torusGalDxPow a K r t' U)
  have hmode_k : ∀ (t : ℕ) (k : Fin K),
      ‖H1D.derivL2CLM hlo hlt r j ((torusGalDxPow a K r t U).2 k).1‖ ^ 2 +
      ‖H1D.derivL2CLM hlo hlt r j ((torusGalDxPow a K r t U).2 k).2‖ ^ 2 =
      (((k.1 + 1 : ℕ) : ℝ) ^ (2 * t)) *
        (‖H1D.derivL2CLM hlo hlt r j (U.2 k).1‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt r j (U.2 k).2‖ ^ 2) := by
    intro t k
    induction t with
    | zero => simp [torusGalDxPow]
    | succ t ih =>
      have hstep : (torusGalDxPow a K r (t + 1) U).2 k =
          (-(((k.1 + 1 : ℕ) : ℝ)) • ((torusGalDxPow a K r t U).2 k).2,
           (((k.1 + 1 : ℕ) : ℝ)) • ((torusGalDxPow a K r t U).2 k).1) := by
        rw [torusGalDxPow_succ_left]
        exact torusGalDxCLM_apply_mode a K r (torusGalDxPow a K r t U) k
      rw [hstep]
      dsimp only
      rw [map_smul, map_smul, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_neg, abs_of_nonneg (Nat.cast_nonneg _), mul_pow, mul_pow]
      have hpow : (((k.1 + 1 : ℕ) : ℝ) ^ (2 * (t + 1))) = (((k.1 + 1 : ℕ) : ℝ) ^ 2) * (((k.1 + 1 : ℕ) : ℝ) ^ (2 * t)) := by
        rw [show 2 * (t + 1) = 2 + 2 * t by omega, pow_add]
      rw [hpow]
      linear_combination (((k.1 + 1 : ℕ) : ℝ) ^ 2) * ih
  unfold torusGalDerivSq torusGalDerivModes
  dsimp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', ContinuousLinearMap.pi_apply,
    ContinuousLinearMap.proj_apply]
  rw [hmode0 i]
  have h0_eq : (2 * π) * ‖H1D.derivL2CLM hlo hlt r j (if i = 0 then U.1 else 0)‖ ^ 2 =
      if i = 0 then (2 * π) * ‖H1D.derivL2CLM hlo hlt r j U.1‖ ^ 2 else 0 := by
    split_ifs <;> simp
  rw [h0_eq]
  congr 2; exact Finset.sum_congr rfl fun k _ => hmode_k i k

/-- Exact `H^{m, J}` squared Parseval norm on `TorusGal a K r`. -/
def torusGalNormSqJ {a : ℝ} (hlo : 0 < a) (hlt : a < π - a) (K r m J : ℕ) (U : TorusGal a K r) : ℝ :=
  ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (min J (m - i) + 1),
    torusGalDerivSq hlo hlt K r i j U

/-- Exact `H^m` squared Parseval norm on `TorusGal a K r`. -/
def torusGalNormSq {a : ℝ} (hlo : 0 < a) (hlt : a < π - a) (K r m : ℕ) (U : TorusGal a K r) : ℝ :=
  torusGalNormSqJ hlo hlt K r m m U

lemma torusGalNormSqJ_nonneg {a : ℝ} (hlo : 0 < a) (hlt : a < π - a) (K r m J : ℕ) (U : TorusGal a K r) :
    0 ≤ torusGalNormSqJ hlo hlt K r m J U :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => torusGalDerivSq_nonneg hlo hlt K r _ _ U

lemma torusGalDerivSq_le_normSqJ {a : ℝ} (hlo : 0 < a) (hlt : a < π - a) (K r m J i j : ℕ)
    (hij : i + j ≤ m) (hj : j ≤ J) (U : TorusGal a K r) :
    torusGalDerivSq hlo hlt K r i j U ≤ torusGalNormSqJ hlo hlt K r m J U := by
  unfold torusGalNormSqJ
  have hi_mem : i ∈ Finset.range (m + 1) := Finset.mem_range.2 (by omega)
  have hj_mem : j ∈ Finset.range (min J (m - i) + 1) := Finset.mem_range.2 (by omega)
  exact le_trans
    (Finset.single_le_sum (f := fun j' => torusGalDerivSq hlo hlt K r i j' U)
      (fun _ _ => torusGalDerivSq_nonneg hlo hlt K r _ _ U) hj_mem)
    (Finset.single_le_sum (f := fun i' => ∑ j' ∈ Finset.range (min J (m - i') + 1), torusGalDerivSq hlo hlt K r i' j' U)
      (fun _ _ => Finset.sum_nonneg fun _ _ => torusGalDerivSq_nonneg hlo hlt K r _ _ U) hi_mem)

private lemma torusGalSynth_hasWeakDxy_term {a : ℝ} (hlo : 0 < a) (hlt : a < π - a) {r j : ℕ}
    (hr : 1 ≤ r) (hj : j ≤ r) (w : H1D a (π - a) r) (trig : ℝ → ℝ) (htrig_cd : ContDiff ℝ ∞ trig)
    (htrig_bd : ∀ x, |trig x| ≤ 1) {ψ : ℝ × ℝ → ℝ} (hψ : IsCylTest 1 a (π - a) ψ) :
    ∫ q, (H1D.derivRep a (π - a) r w 0 q.2 * trig q.1) * dxyRaw 0 j ψ q ∂(cylMeas 1 a (π - a)) =
      (-1 : ℝ) ^ (0 + j) *
        ∫ q, ((H1D.derivL2CLM hlo hlt r j w : ℝ → ℝ) q.2 * trig q.1) * ψ q ∂(cylMeas 1 a (π - a)) := by
  have : IsFiniteMeasure (volume.restrict (symE a (π - a))) := isFiniteMeasure_symE hlo
  have hW_lp := memLp_cyl_prod_trig (N := (1 : ℝ)) (h := trig)
    (Lp.memLp (H1D.derivL2CLM hlo hlt r j w)) htrig_cd.continuous htrig_bd
  have hψ_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ q ∈ Ioc (0 : ℝ) (2 * π * 1) ×ˢ symE a (π - a), |ψ q| ≤ M ∧ |dxyRaw 0 j ψ q| ≤ M := by
    have hcomp : IsCompact (Icc (0 : ℝ) (2 * π * 1) ×ˢ symE a (π - a)) := isCompact_Icc.prod (isCompact_symE hlo)
    obtain ⟨M1, hM1⟩ := hcomp.exists_bound_of_continuousOn hψ.1.continuous.continuousOn
    obtain ⟨M2, hM2⟩ := hcomp.exists_bound_of_continuousOn (contDiff_dxyRaw 0 j hψ.1).continuous.continuousOn
    refine ⟨max (max M1 M2) 0, le_max_right _ _, fun q hq => ?_⟩
    have hq' : q ∈ Icc (0 : ℝ) (2 * π * 1) ×ˢ symE a (π - a) := ⟨Ioc_subset_Icc_self hq.1, hq.2⟩
    exact ⟨(hM1 q hq').trans ((le_max_left M1 M2).trans (le_max_left _ _)),
      (hM2 q hq').trans ((le_max_right M1 M2).trans (le_max_left _ _))⟩
  obtain ⟨Mψ, _hMψ_nn, hMψ⟩ := hψ_bdd
  have hL_int : Integrable (fun q : ℝ × ℝ => (H1D.derivRep a (π - a) r w 0 q.2 * trig q.1) * dxyRaw 0 j ψ q)
      (cylMeas 1 a (π - a)) := by
    have hcont : ContinuousOn (fun q : ℝ × ℝ => (H1D.derivRep a (π - a) r w 0 q.2 * trig q.1) * dxyRaw 0 j ψ q)
        ((univ : Set ℝ) ×ˢ symE a (π - a)) :=
      (((H1D.derivRep_continuousOn hlo hlt r w 0 hr).comp continuousOn_snd
          fun _ (h : _ ∈ (univ : Set ℝ) ×ˢ symE a (π - a)) => h.2).mul
        (htrig_cd.continuous.comp continuous_fst).continuousOn).mul (contDiff_dxyRaw 0 j hψ.1).continuous.continuousOn
    have hcyl_eq : cylMeas 1 a (π - a) = volume.restrict (Ioc (0 : ℝ) (2 * π * 1) ×ˢ symE a (π - a)) := by
      rw [cylMeas, Measure.prod_restrict, Measure.volume_eq_prod]
    rw [hcyl_eq]
    exact (hcont.mono (prod_mono (subset_univ _) subset_rfl) |>.integrableOn_compact
      (isCompact_Icc.prod (isCompact_symE hlo))).mono_set (prod_mono Ioc_subset_Icc_self subset_rfl)
  have hR_int : Integrable (fun q : ℝ × ℝ => ((H1D.derivL2CLM hlo hlt r j w : ℝ → ℝ) q.2 * trig q.1) * ψ q)
      (cylMeas 1 a (π - a)) := by
    have hψ_lp : MemLp ψ 2 (cylMeas 1 a (π - a)) := by
      have hcyl_eq : cylMeas 1 a (π - a) = volume.restrict (Ioc (0 : ℝ) (2 * π * 1) ×ˢ symE a (π - a)) := by
        rw [cylMeas, Measure.prod_restrict, Measure.volume_eq_prod]
      have : IsFiniteMeasure (cylMeas 1 a (π - a)) := isFiniteMeasure_cylMeas hlo
      refine MemLp.of_bound hψ.1.continuous.aestronglyMeasurable Mψ ?_
      rw [hcyl_eq]; filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (measurableSet_symE hlo))] with q hq
      rw [Real.norm_eq_abs]; exact (hMψ q hq).1
    exact hW_lp.integrable_mul hψ_lp
  rw [cylMeas, integral_prod _ hL_int, integral_prod _ hR_int, zero_add]
  have hsign_pull : (-1 : ℝ) ^ j * ∫ x in Ioc (0 : ℝ) (2 * π * 1),
      ∫ y in symE a (π - a), ((H1D.derivL2CLM hlo hlt r j w : ℝ → ℝ) y * trig x) * ψ (x, y) =
      ∫ x in Ioc (0 : ℝ) (2 * π * 1),
        (-1 : ℝ) ^ j * ∫ y in symE a (π - a), ((H1D.derivL2CLM hlo hlt r j w : ℝ → ℝ) y * trig x) * ψ (x, y) := by
    rw [integral_const_mul]
  rw [hsign_pull]
  refine setIntegral_congr_fun measurableSet_Ioc fun x _ => ?_
  have htest1d : IsTest1D a (π - a) (fun y => ψ (x, y)) := by
    obtain ⟨hψ_cd, _, δ, hδ, hsupp⟩ := hψ
    exact ⟨hψ_cd.comp (contDiff_const.prodMk contDiff_id), δ, hδ, fun y hy => hsupp (x, y) hy⟩
  have hdxy_eq : ∀ (k : ℕ) (y : ℝ), dxyRaw 0 k ψ (x, y) = iteratedDeriv k (fun t => ψ (x, t)) y := fun k => by
    induction k with
    | zero => intro y; simp [dxyRaw]
    | succ k ih =>
      intro y
      rw [dxyRaw_eq_deriv_y 0 k hψ.1, iteratedDeriv_succ]
      congr 1; exact funext ih
  have hibp := H1D.ibp hlo hlt r w j hj htest1d
  have hL_x : (∫ y in symE a (π - a), (H1D.derivRep a (π - a) r w 0 y * trig x) * dxyRaw 0 j ψ (x, y)) =
      trig x * ∫ y in symE a (π - a), H1D.derivRep a (π - a) r w 0 y * iteratedDeriv j (fun t => ψ (x, t)) y := by
    rw [← integral_const_mul]; refine setIntegral_congr_fun (measurableSet_symE hlo) fun y _ => ?_
    rw [hdxy_eq j y]; ring
  have hR_x : (∫ y in symE a (π - a), ((H1D.derivL2CLM hlo hlt r j w : ℝ → ℝ) y * trig x) * ψ (x, y)) =
      trig x * ∫ y in symE a (π - a), H1D.derivRep a (π - a) r w j y * ψ (x, y) := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [H1D.derivL2CLM_coeFn hlo hlt r j hj w] with y hy
    rw [hy]; ring
  rw [hL_x, hR_x, hibp]; ring

private lemma torusGalSynthL2_mul_integral {a : ℝ} (hlo : 0 < a) {K : ℕ} (W : TorusGalL2 a K)
    {ψ : ℝ × ℝ → ℝ} (hψ_lp : MemLp ψ 2 (cylMeas 1 a (π - a))) :
    (∫ q, (torusGalSynthL2 K W : ℝ × ℝ → ℝ) q * ψ q ∂(cylMeas 1 a (π - a))) =
      (∫ q, ((W.1 : ℝ → ℝ) q.2 * 1) * ψ q ∂(cylMeas 1 a (π - a))) +
      ∑ k : Fin K,
        (-(∫ q, (((W.2 k).1 : ℝ → ℝ) q.2 * Real.cos (((k.1 + 1 : ℕ) : ℝ) * q.1)) * ψ q ∂(cylMeas 1 a (π - a))) +
         (∫ q, (((W.2 k).2 : ℝ → ℝ) q.2 * Real.sin (((k.1 + 1 : ℕ) : ℝ) * q.1)) * ψ q ∂(cylMeas 1 a (π - a)))) := by
  have : IsFiniteMeasure (volume.restrict (symE a (π - a))) := isFiniteMeasure_symE hlo
  have hcos_c : ∀ k : Fin K, Continuous (fun x => Real.cos (((k.1 + 1 : ℕ) : ℝ) * x)) := fun k =>
    Real.continuous_cos.comp (continuous_const.mul continuous_id)
  have hsin_c : ∀ k : Fin K, Continuous (fun x => Real.sin (((k.1 + 1 : ℕ) : ℝ) * x)) := fun k =>
    Real.continuous_sin.comp (continuous_const.mul continuous_id)
  have h0_lp := memLp_cyl_prod_trig (N := (1 : ℝ)) (h := fun _ => (1 : ℝ))
    (Lp.memLp W.1) continuous_const (fun _ => by simp)
  have hc_lp := fun k : Fin K => memLp_cyl_prod_trig (N := (1 : ℝ)) (h := fun x => Real.cos (((k.1 + 1 : ℕ) : ℝ) * x))
    (Lp.memLp (W.2 k).1) (hcos_c k) (fun x => abs_cos_le_one _)
  have hs_lp := fun k : Fin K => memLp_cyl_prod_trig (N := (1 : ℝ)) (h := fun x => Real.sin (((k.1 + 1 : ℕ) : ℝ) * x))
    (Lp.memLp (W.2 k).2) (hsin_c k) (fun x => abs_sin_le_one _)
  have hae_all : (fun q => (torusGalSynthL2 K W : ℝ × ℝ → ℝ) q * ψ q) =ᵐ[cylMeas 1 a (π - a)]
      fun q => ((W.1 : ℝ → ℝ) q.2 * 1) * ψ q +
        ∑ k : Fin K, (-((((W.2 k).1 : ℝ → ℝ) q.2 * Real.cos (((k.1 + 1 : ℕ) : ℝ) * q.1)) * ψ q) +
          (((W.2 k).2 : ℝ → ℝ) q.2 * Real.sin (((k.1 + 1 : ℕ) : ℝ) * q.1)) * ψ q) := by
    filter_upwards [torusGalSynthL2_coeFn K W] with q ht
    rw [ht, add_mul, Finset.sum_mul, mul_one]
    apply congrArg ((W.1 : ℝ → ℝ) q.2 * ψ q + ·)
    refine Finset.sum_congr rfl fun k _ => by ring
  have hi0_R : Integrable (fun q => ((W.1 : ℝ → ℝ) q.2 * 1) * ψ q) (cylMeas 1 a (π - a)) :=
    h0_lp.integrable_mul hψ_lp
  have hik_R : ∀ k : Fin K, Integrable (fun q =>
      -((((W.2 k).1 : ℝ → ℝ) q.2 * Real.cos (((k.1 + 1 : ℕ) : ℝ) * q.1)) * ψ q) +
        (((W.2 k).2 : ℝ → ℝ) q.2 * Real.sin (((k.1 + 1 : ℕ) : ℝ) * q.1)) * ψ q)
      (cylMeas 1 a (π - a)) := fun k =>
    (((hc_lp k).integrable_mul hψ_lp).neg.add ((hs_lp k).integrable_mul hψ_lp)).congr (Eventually.of_forall fun _ => rfl)
  rw [integral_congr_ae hae_all,
    integral_add hi0_R (integrable_sum_tg Finset.univ fun k _ => hik_R k),
    integral_sum_tg Finset.univ fun k _ => hik_R k]
  apply congrArg ((∫ q, ((W.1 : ℝ → ℝ) q.2 * 1) * ψ q ∂(cylMeas 1 a (π - a))) + ·)
  refine Finset.sum_congr rfl fun k _ => ?_
  have hic_R : Integrable (fun q => -((((W.2 k).1 : ℝ → ℝ) q.2 * Real.cos (((k.1 + 1 : ℕ) : ℝ) * q.1)) * ψ q))
      (cylMeas 1 a (π - a)) := (((hc_lp k).integrable_mul hψ_lp).neg).congr (Eventually.of_forall fun _ => rfl)
  have his_R : Integrable (fun q => (((W.2 k).2 : ℝ → ℝ) q.2 * Real.sin (((k.1 + 1 : ℕ) : ℝ) * q.1)) * ψ q)
      (cylMeas 1 a (π - a)) := (hs_lp k).integrable_mul hψ_lp
  rw [integral_add hic_R his_R, integral_neg]

private lemma torusGalSynth_mul_cont_integral_aux {a : ℝ} (hlo : 0 < a) {K : ℕ}
    {f0 : ℝ → ℝ} {fA fB : Fin K → ℝ → ℝ} {g : ℝ × ℝ → ℝ}
    (hf0 : ContinuousOn f0 (symE a (π - a)))
    (hfA : ∀ k : Fin K, ContinuousOn (fA k) (symE a (π - a)))
    (hfB : ∀ k : Fin K, ContinuousOn (fB k) (symE a (π - a)))
    (hg_cont : ContinuousOn g ((univ : Set ℝ) ×ˢ symE a (π - a))) :
    (∫ q, (f0 q.2 + ∑ k : Fin K, WaveMode.modeFun (k.1 + 1) (fA k) (fB k) q) * g q ∂(cylMeas 1 a (π - a))) =
      (∫ q, (f0 q.2 * 1) * g q ∂(cylMeas 1 a (π - a))) +
      ∑ k : Fin K,
        (-(∫ q, (fA k q.2 * Real.cos (((k.1 + 1 : ℕ) : ℝ) * q.1)) * g q ∂(cylMeas 1 a (π - a))) +
         (∫ q, (fB k q.2 * Real.sin (((k.1 + 1 : ℕ) : ℝ) * q.1)) * g q ∂(cylMeas 1 a (π - a)))) := by
  have hcyl_eq : cylMeas 1 a (π - a) = volume.restrict (Ioc (0 : ℝ) (2 * π * 1) ×ˢ symE a (π - a)) := by
    rw [cylMeas, Measure.prod_restrict, Measure.volume_eq_prod]
  have hcos_c : ∀ k : Fin K, Continuous (fun x => Real.cos (((k.1 + 1 : ℕ) : ℝ) * x)) := fun k =>
    Real.continuous_cos.comp (continuous_const.mul continuous_id)
  have hsin_c : ∀ k : Fin K, Continuous (fun x => Real.sin (((k.1 + 1 : ℕ) : ℝ) * x)) := fun k =>
    Real.continuous_sin.comp (continuous_const.mul continuous_id)
  have hfun : (fun q : ℝ × ℝ => (f0 q.2 + ∑ k : Fin K, WaveMode.modeFun (k.1 + 1) (fA k) (fB k) q) * g q) =
      fun q => (f0 q.2 * 1) * g q +
        ∑ k : Fin K, (-((fA k q.2 * Real.cos (((k.1 + 1 : ℕ) : ℝ) * q.1)) * g q) +
          (fB k q.2 * Real.sin (((k.1 + 1 : ℕ) : ℝ) * q.1)) * g q) := funext fun q => by
    rw [add_mul, Finset.sum_mul, mul_one]
    apply congrArg (f0 q.2 * g q + ·)
    exact Finset.sum_congr rfl fun k _ => by unfold WaveMode.modeFun; ring
  have hint_term : ∀ (u : ℝ → ℝ) (trig : ℝ → ℝ), ContinuousOn u (symE a (π - a)) → Continuous trig →
      Integrable (fun q : ℝ × ℝ => (u q.2 * trig q.1) * g q) (cylMeas 1 a (π - a)) := fun u trig hu htr => by
    have hcont : ContinuousOn (fun q : ℝ × ℝ => (u q.2 * trig q.1) * g q) ((univ : Set ℝ) ×ˢ symE a (π - a)) :=
      ((hu.comp continuousOn_snd fun _ (h : _ ∈ (univ : Set ℝ) ×ˢ symE a (π - a)) => h.2).mul
        (htr.comp continuous_fst).continuousOn).mul hg_cont
    rw [hcyl_eq]
    exact (hcont.mono (prod_mono (subset_univ _) subset_rfl) |>.integrableOn_compact
      (isCompact_Icc (a := (0 : ℝ)) (b := 2 * π * 1) |>.prod (isCompact_symE hlo))).mono_set
      (prod_mono Ioc_subset_Icc_self subset_rfl)
  have hi_c : ∀ k : Fin K, Integrable (fun q => (fA k q.2 * Real.cos (((k.1 + 1 : ℕ) : ℝ) * q.1)) * g q) (cylMeas 1 a (π - a)) :=
    fun k => hint_term (fA k) (fun x => Real.cos (((k.1 + 1 : ℕ) : ℝ) * x)) (hfA k) (hcos_c k)
  have hi_s : ∀ k : Fin K, Integrable (fun q => (fB k q.2 * Real.sin (((k.1 + 1 : ℕ) : ℝ) * q.1)) * g q) (cylMeas 1 a (π - a)) :=
    fun k => hint_term (fB k) (fun x => Real.sin (((k.1 + 1 : ℕ) : ℝ) * x)) (hfB k) (hsin_c k)
  have hik_L : ∀ k : Fin K, Integrable (fun q =>
      -((fA k q.2 * Real.cos (((k.1 + 1 : ℕ) : ℝ) * q.1)) * g q) +
        (fB k q.2 * Real.sin (((k.1 + 1 : ℕ) : ℝ) * q.1)) * g q) (cylMeas 1 a (π - a)) := fun k =>
    (hi_c k).neg.add (hi_s k)
  rw [hfun,
    integral_add (hint_term f0 (fun _ => 1) hf0 continuous_const) (integrable_sum_tg Finset.univ fun k _ => hik_L k),
    integral_sum_tg Finset.univ fun k _ => hik_L k]
  apply congrArg ((∫ q, (f0 q.2 * 1) * g q ∂(cylMeas 1 a (π - a))) + ·)
  refine Finset.sum_congr rfl fun k _ => ?_
  have hic_L : Integrable (fun q => -((fA k q.2 * Real.cos (((k.1 + 1 : ℕ) : ℝ) * q.1)) * g q)) (cylMeas 1 a (π - a)) :=
    (hi_c k).neg
  rw [integral_add hic_L (hi_s k), integral_neg]

private lemma torusGalSynth_mul_cont_integral {a : ℝ} (hlo : 0 < a) (hlt : a < π - a) {K r : ℕ}
    (hr : 1 ≤ r) (V : TorusGal a K r) {g : ℝ × ℝ → ℝ}
    (hg_cont : ContinuousOn g ((univ : Set ℝ) ×ˢ symE a (π - a))) :
    (∫ q, torusGalSynth a K r V q * g q ∂(cylMeas 1 a (π - a))) =
      (∫ q, (H1D.derivRep a (π - a) r V.1 0 q.2 * 1) * g q ∂(cylMeas 1 a (π - a))) +
      ∑ k : Fin K,
        (-(∫ q, (H1D.derivRep a (π - a) r (V.2 k).1 0 q.2 * Real.cos (((k.1 + 1 : ℕ) : ℝ) * q.1)) * g q ∂(cylMeas 1 a (π - a))) +
         (∫ q, (H1D.derivRep a (π - a) r (V.2 k).2 0 q.2 * Real.sin (((k.1 + 1 : ℕ) : ℝ) * q.1)) * g q ∂(cylMeas 1 a (π - a)))) := by
  have hcyl_eq : cylMeas 1 a (π - a) = volume.restrict (Ioc (0 : ℝ) (2 * π * 1) ×ˢ symE a (π - a)) := by
    rw [cylMeas, Measure.prod_restrict, Measure.volume_eq_prod]
  have hcongr : (∫ q, torusGalSynth a K r V q * g q ∂(cylMeas 1 a (π - a))) =
      ∫ q, (H1D.derivRep a (π - a) r V.1 0 q.2 +
        ∑ k : Fin K, WaveMode.modeFun (k.1 + 1) (H1D.derivRep a (π - a) r (V.2 k).1 0)
          (H1D.derivRep a (π - a) r (V.2 k).2 0) q) * g q ∂(cylMeas 1 a (π - a)) := by
    refine integral_congr_ae ?_; rw [hcyl_eq]
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (measurableSet_symE hlo))] with q hq
    rw [torusGalSynth_of_mem a K r V hq.2]
  rw [hcongr]
  exact torusGalSynth_mul_cont_integral_aux hlo
    (H1D.derivRep_continuousOn hlo hlt r V.1 0 hr)
    (fun k => H1D.derivRep_continuousOn hlo hlt r (V.2 k).1 0 hr)
    (fun k => H1D.derivRep_continuousOn hlo hlt r (V.2 k).2 0 hr) hg_cont

private lemma torusGalSynth_hasWeakDxy_zero {a : ℝ} (hlo : 0 < a) (hlt : a < π - a) {K r : ℕ}
    (hr : 1 ≤ r) (V : TorusGal a K r) {j : ℕ} (hj : j ≤ r) :
    HasWeakDxy 1 a (π - a) 0 j (torusGalSynth a K r V)
      (torusGalSynthL2 K (torusGalDerivModes hlo hlt K r 0 j V)) := by
  intro ψ hψ
  set W := torusGalDerivModes hlo hlt K r 0 j V
  have hcyl_eq : cylMeas 1 a (π - a) = volume.restrict (Ioc (0 : ℝ) (2 * π * 1) ×ˢ symE a (π - a)) := by
    rw [cylMeas, Measure.prod_restrict, Measure.volume_eq_prod]
  have hψ_lp : MemLp ψ 2 (cylMeas 1 a (π - a)) := by
    have : IsFiniteMeasure (cylMeas 1 a (π - a)) := isFiniteMeasure_cylMeas hlo
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * π * 1) |>.prod (isCompact_symE hlo)).exists_bound_of_continuousOn
      hψ.1.continuous.continuousOn
    refine MemLp.of_bound hψ.1.continuous.aestronglyMeasurable (max M 0) ?_
    rw [hcyl_eq]; filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (measurableSet_symE hlo))] with q hq
    rw [Real.norm_eq_abs]; exact (hM q ⟨Ioc_subset_Icc_self hq.1, hq.2⟩).trans (le_max_left _ _)
  have hW1 : W.1 = H1D.derivL2CLM hlo hlt r j V.1 := torusGalDerivModes_zero_fst hlo hlt K r j V
  rw [torusGalSynth_mul_cont_integral hlo hlt hr V (contDiff_dxyRaw 0 j hψ.1).continuous.continuousOn,
    torusGalSynthL2_mul_integral hlo W hψ_lp,
    mul_add, Finset.mul_sum, hW1,
    torusGalSynth_hasWeakDxy_term hlo hlt hr hj V.1 (fun _ => 1) contDiff_const (fun _ => by simp) hψ]
  apply congrArg ((-1 : ℝ) ^ (0 + j) * (∫ q, ((H1D.derivL2CLM hlo hlt r j V.1 : ℝ → ℝ) q.2 * 1) * ψ q ∂(cylMeas 1 a (π - a))) + ·)
  refine Finset.sum_congr rfl fun k _ => ?_
  have hWk : W.2 k = (H1D.derivL2CLM hlo hlt r j (V.2 k).1, H1D.derivL2CLM hlo hlt r j (V.2 k).2) :=
    torusGalDerivModes_zero_snd hlo hlt K r j V k
  rw [hWk,
    torusGalSynth_hasWeakDxy_term hlo hlt hr hj (V.2 k).1 (fun x => Real.cos (((k.1 + 1 : ℕ) : ℝ) * x))
      (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)) (fun x => abs_cos_le_one _) hψ,
    torusGalSynth_hasWeakDxy_term hlo hlt hr hj (V.2 k).2 (fun x => Real.sin (((k.1 + 1 : ℕ) : ℝ) * x))
      (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)) (fun x => abs_sin_le_one _) hψ,
    ← mul_neg, ← mul_add]

/-- Exact weak derivative `HasWeakDxy 1 a (π - a) i j` for `torusGalSynth U`! -/
theorem torusGalSynth_hasWeakDxy {a : ℝ} (hlo : 0 < a) (hlt : a < π - a) {K r : ℕ}
    (hr : 1 ≤ r) (U : TorusGal a K r) {i j : ℕ} (hj : j ≤ r) :
    HasWeakDxy 1 a (π - a) i j (torusGalSynth a K r U)
      (torusGalSynthL2 K (torusGalDerivModes hlo hlt K r i j U)) := by
  have : IsFiniteMeasure (volume.restrict (symE a (π - a))) := isFiniteMeasure_symE hlo
  induction i generalizing U with
  | zero => exact torusGalSynth_hasWeakDxy_zero hlo hlt hr U hj
  | succ i ih =>
    have hpow : torusGalDerivModes hlo hlt K r (i + 1) j U =
        torusGalDerivModes hlo hlt K r i j (torusGalDxCLM a K r U) :=
      Prod.ext rfl (funext fun _ => Prod.ext rfl rfl)
    rw [hpow]
    have hdx_weak := ih (torusGalDxCLM a K r U)
    intro ψ hψ
    have hstep_clean := hdx_weak ψ hψ
    have hdx_ibp : ∫ q, torusGalSynth a K r U q * dxyRaw (i + 1) j ψ q ∂(cylMeas 1 a (π - a)) =
        -(∫ q, torusGalSynth a K r (torusGalDxCLM a K r U) q * dxyRaw i j ψ q ∂(cylMeas 1 a (π - a))) := by
      have hφ_cd : ContDiff ℝ ∞ (dxyRaw i j ψ) := contDiff_dxyRaw i j hψ.1
      have hφ_per : PerXRaw 1 (dxyRaw i j ψ) := (isCylTest_dxyRaw i j hψ).2.1
      have hφ_x : ∀ q, dxyRaw (i + 1) j ψ q = deriv (fun x => dxyRaw i j ψ (x, q.2)) q.1 :=
        fun q => dxyRaw_eq_deriv_x i j hψ.1 q
      have hcyl_eq : cylMeas 1 a (π - a) = volume.restrict (Ioc (0 : ℝ) (2 * π * 1) ×ˢ symE a (π - a)) := by
        rw [cylMeas, Measure.prod_restrict, Measure.volume_eq_prod]
      have hL_int : Integrable (fun q => torusGalSynth a K r U q * dxyRaw (i + 1) j ψ q) (cylMeas 1 a (π - a)) := by
        rw [hcyl_eq]
        exact (((torusGalSynth_continuousOn hlo hlt K hr U).mul (contDiff_dxyRaw (i + 1) j hψ.1).continuous.continuousOn).mono
          (prod_mono (subset_univ _) subset_rfl) |>.integrableOn_compact
          (isCompact_Icc.prod (isCompact_symE hlo))).mono_set (prod_mono Ioc_subset_Icc_self subset_rfl)
      have hR_int : Integrable (fun q => torusGalSynth a K r (torusGalDxCLM a K r U) q * dxyRaw i j ψ q)
          (cylMeas 1 a (π - a)) := by
        rw [hcyl_eq]
        exact (((torusGalSynth_continuousOn hlo hlt K hr _).mul hφ_cd.continuous.continuousOn).mono
          (prod_mono (subset_univ _) subset_rfl) |>.integrableOn_compact
          (isCompact_Icc.prod (isCompact_symE hlo))).mono_set (prod_mono Ioc_subset_Icc_self subset_rfl)
      rw [cylMeas, integral_prod_symm _ hL_int, integral_prod_symm _ hR_int, ← integral_neg]
      refine setIntegral_congr_fun (measurableSet_symE hlo) fun y hy => ?_
      rw [← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * π * 1),
        ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * π * 1)]
      have hf_diff : ∀ x ∈ uIcc (0 : ℝ) (2 * π * 1),
          HasDerivAt (fun t => torusGalSynth a K r U (t, y)) (torusGalSynth a K r (torusGalDxCLM a K r U) (x, y)) x := fun x _ => by
        rw [← dx_torusGalSynth hlo K hr U (x, y)]
        have hfn : (fun t => torusGalSynth a K r U (t, y)) =
            fun t => H1D.derivRep a (π - a) r U.1 0 y +
              ∑ k : Fin K, (-(Real.cos (((k.1 + 1 : ℕ) : ℝ) * t) * H1D.derivRep a (π - a) r (U.2 k).1 0 y) +
                Real.sin (((k.1 + 1 : ℕ) : ℝ) * t) * H1D.derivRep a (π - a) r (U.2 k).2 0 y) :=
          funext fun t => torusGalSynth_of_mem a K r U hy
        rw [hfn]
        exact ((differentiableAt_const _).add (DifferentiableAt.fun_sum fun k _ =>
          (((Real.differentiableAt_cos.comp _ ((differentiableAt_id).const_mul _)).mul_const _).neg).add
          ((Real.differentiableAt_sin.comp _ ((differentiableAt_id).const_mul _)).mul_const _))).hasDerivAt
      have hg_diff : ∀ x ∈ uIcc (0 : ℝ) (2 * π * 1),
          HasDerivAt (fun t => dxyRaw i j ψ (t, y)) (dxyRaw (i + 1) j ψ (x, y)) x := fun x _ => by
        rw [hφ_x (x, y)]
        exact ((hφ_cd.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) x).hasDerivAt
      have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hf_diff hg_diff
        (((torusGalSynth_continuousOn hlo hlt K hr _).comp (continuousOn_id.prodMk continuousOn_const) fun _ _ => ⟨trivial, hy⟩).intervalIntegrable)
        ((contDiff_dxyRaw (i + 1) j hψ.1).continuous.comp (continuous_id.prodMk continuous_const) |>.intervalIntegrable _ _)
      have hbdry : torusGalSynth a K r U (2 * π * 1, y) * dxyRaw i j ψ (2 * π * 1, y) -
          torusGalSynth a K r U (0, y) * dxyRaw i j ψ (0, y) = 0 := by
        have h1 := torusGalSynth_perX a K r U (0, y)
        have h2 := hφ_per (0, y)
        simp only [zero_add] at h1 h2
        rw [h1, h2, sub_self]
      rw [hibp, hbdry, zero_sub]
    rw [hdx_ibp, hstep_clean, show i + 1 + j = (i + j) + 1 by omega, pow_succ]
    ring

/-- **Exact `H^{m, J}` synthesis with constant `1`:**
`HmLeJRaw 1 a (π - a) m J (torusGalSynth a K r U) (√(torusGalNormSqJ hlo hlt K r m J U))`! -/
theorem torusGalSynth_hmLeJRaw {a : ℝ} (hlo : 0 < a) (hlt : a < π - a) {K r m J : ℕ}
    (hr : 1 ≤ r) (hJr : min J m ≤ r) (U : TorusGal a K r) :
    HmLeJRaw 1 a (π - a) m J (torusGalSynth a K r U) (√(torusGalNormSqJ hlo hlt K r m J U)) := by
  have hcyl_eq : cylMeas 1 a (π - a) = volume.restrict (Ioc (0 : ℝ) (2 * π * 1) ×ˢ symE a (π - a)) := by
    rw [cylMeas, Measure.prod_restrict, Measure.volume_eq_prod]
  have hint : Integrable (torusGalSynth a K r U) (cylMeas 1 a (π - a)) := by
    rw [hcyl_eq]
    exact ((torusGalSynth_continuousOn hlo hlt K hr U).mono (prod_mono (subset_univ _) subset_rfl)
      |>.integrableOn_compact (isCompact_Icc.prod (isCompact_symE hlo))).mono_set (prod_mono Ioc_subset_Icc_self subset_rfl)
  refine ⟨hint, ?_⟩
  unfold hmSqRaw
  rw [Real.sq_sqrt (torusGalNormSqJ_nonneg hlo hlt K r m J U)]
  unfold torusGalNormSqJ
  have hterm : ∀ i ∈ Finset.range (m + 1), ∀ j ∈ Finset.range (min J (m - i) + 1),
      weakL2Raw 1 a (π - a) i j (torusGalSynth a K r U) ^ 2 ≤
        ENNReal.ofReal (torusGalDerivSq hlo hlt K r i j U) := fun i hi j hj => by
    have hj_le : j ≤ r := by
      have hi' := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
      have hj' := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
      omega
    have hw := torusGalSynth_hasWeakDxy hlo hlt hr U (i := i) hj_le
    have hle : weakL2Raw 1 a (π - a) i j (torusGalSynth a K r U) ≤
        ENNReal.ofReal ‖torusGalSynthL2 K (torusGalDerivModes hlo hlt K r i j U)‖ := by
      refine iSup_le fun ⟨ψ, hψ_t, hψ_n⟩ => ?_
      rw [hw ψ hψ_t, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      have hψ_lp : MemLp ψ 2 (cylMeas 1 a (π - a)) := by
        have : IsFiniteMeasure (cylMeas 1 a (π - a)) := isFiniteMeasure_cylMeas hlo
        obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * π * 1) |>.prod (isCompact_symE hlo)).exists_bound_of_continuousOn
          hψ_t.1.continuous.continuousOn
        refine MemLp.of_bound hψ_t.1.continuous.aestronglyMeasurable (max M 0) ?_
        rw [hcyl_eq]; filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (measurableSet_symE hlo))] with q hq
        rw [Real.norm_eq_abs]; exact (hM q ⟨Ioc_subset_Icc_self hq.1, hq.2⟩).trans (le_max_left _ _)
      have hip : ∫ q, (torusGalSynthL2 K (torusGalDerivModes hlo hlt K r i j U) : ℝ × ℝ → ℝ) q * ψ q ∂(cylMeas 1 a (π - a)) =
          ⟪torusGalSynthL2 K (torusGalDerivModes hlo hlt K r i j U), hψ_lp.toLp ψ⟫ := by
        rw [L2.inner_def]; refine integral_congr_ae ?_
        filter_upwards [hψ_lp.coeFn_toLp] with q hq; rw [hq, real_inner_eq_re_inner, mul_comm]; rfl
      have hψ_norm : ‖hψ_lp.toLp ψ‖ ≤ 1 := by
        have hsq : ‖hψ_lp.toLp ψ‖ ^ 2 ≤ 1 := by
          rw [← real_inner_self_eq_norm_sq, L2.inner_def]
          have hcongr : ∫ q, ⟪(hψ_lp.toLp ψ : ℝ × ℝ → ℝ) q, (hψ_lp.toLp ψ : ℝ × ℝ → ℝ) q⟫ ∂(cylMeas 1 a (π - a)) =
              ∫ q, ψ q ^ 2 ∂(cylMeas 1 a (π - a)) := by
            refine integral_congr_ae ?_; filter_upwards [hψ_lp.coeFn_toLp] with q hq
            rw [hq, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
          rw [hcongr]; exact hψ_n
        nlinarith [norm_nonneg (hψ_lp.toLp ψ)]
      rw [hip]
      refine ENNReal.ofReal_le_ofReal ?_
      calc |⟪torusGalSynthL2 K (torusGalDerivModes hlo hlt K r i j U), hψ_lp.toLp ψ⟫|
          ≤ ‖torusGalSynthL2 K (torusGalDerivModes hlo hlt K r i j U)‖ * ‖hψ_lp.toLp ψ‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖torusGalSynthL2 K (torusGalDerivModes hlo hlt K r i j U)‖ * 1 :=
            mul_le_mul_of_nonneg_left hψ_norm (norm_nonneg _)
        _ = ‖torusGalSynthL2 K (torusGalDerivModes hlo hlt K r i j U)‖ := mul_one _
    calc weakL2Raw 1 a (π - a) i j (torusGalSynth a K r U) ^ 2
        ≤ (ENNReal.ofReal ‖torusGalSynthL2 K (torusGalDerivModes hlo hlt K r i j U)‖) ^ 2 :=
          pow_le_pow_left hle 2
      _ = ENNReal.ofReal (‖torusGalSynthL2 K (torusGalDerivModes hlo hlt K r i j U)‖ ^ 2) := by
          rw [← ENNReal.ofReal_pow (norm_nonneg _)]
      _ = ENNReal.ofReal (torusGalDerivSq hlo hlt K r i j U) := by
          rw [torusGalDerivSq_eq_norm_sq]
  calc ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (min J (m - i) + 1),
        weakL2Raw 1 a (π - a) i j (torusGalSynth a K r U) ^ 2
      ≤ ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (min J (m - i) + 1),
        ENNReal.ofReal (torusGalDerivSq hlo hlt K r i j U) :=
        Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => hterm i hi j hj
    _ = ENNReal.ofReal (∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (min J (m - i) + 1),
        torusGalDerivSq hlo hlt K r i j U) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun i _ => Finset.sum_nonneg fun j _ => torusGalDerivSq_nonneg hlo hlt K r i j U]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [ENNReal.ofReal_sum_of_nonneg fun j _ => torusGalDerivSq_nonneg hlo hlt K r i j U]

/-- **Exact `H^{m, J}` Bessel bound for `torusGalProj` (per `(i, j)`):**
`torusGalDerivSq i j (torusGalProj f) ≤ A²` and `torusGalNormSqJ m J (torusGalProj f) ≤ ((m+1)*(J+1)) * A²`! -/
lemma torusGalProj_derivSq_le {a : ℝ} (hlo : 0 < a) (hlt : a < π - a) {K r m J i j : ℕ}
    (hr : 1 ≤ r) (hr_eq : r = min J m) (hij : i + j ≤ m) (hj : j ≤ J)
    {f : ℝ × ℝ → ℝ} {A : ℝ} (hA : 0 ≤ A)
    (hf_cont : ContinuousOn f ((univ : Set ℝ) ×ˢ symE a (π - a)))
    (hf_hm : HmLeJRaw 1 a (π - a) m J f A) :
    torusGalDerivSq hlo hlt K r i j (torusGalProj a K r f) ≤ A ^ 2 := by
  have hspec := torusGalProj_spec hlo hlt (K := K) hr hr_eq hA hf_cont hf_hm
  rw [torusGalDerivSq_formula]
  rcases Nat.eq_zero_or_pos i with rfl | hipos
  · simp only [↓reduceIte, mul_zero, pow_zero, one_mul]
    exact hspec.2.2.1 j (by omega)
  · simp only [hipos.ne', ↓reduceIte, zero_add]
    exact hspec.2.2.2 i j hipos hij hj

lemma torusGalProj_normSqJ_le {a : ℝ} (hlo : 0 < a) (hlt : a < π - a) {K r m J : ℕ}
    (hr : 1 ≤ r) (hr_eq : r = min J m) {f : ℝ × ℝ → ℝ} {A : ℝ} (hA : 0 ≤ A)
    (hf_cont : ContinuousOn f ((univ : Set ℝ) ×ˢ symE a (π - a)))
    (hf_hm : HmLeJRaw 1 a (π - a) m J f A) :
    torusGalNormSqJ hlo hlt K r m J (torusGalProj a K r f) ≤ ((m + 1 : ℝ) * (J + 1 : ℝ)) * A ^ 2 := by
  unfold torusGalNormSqJ
  calc ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (min J (m - i) + 1),
        torusGalDerivSq hlo hlt K r i j (torusGalProj a K r f)
      ≤ ∑ i ∈ Finset.range (m + 1), ∑ _j ∈ Finset.range (min J (m - i) + 1), A ^ 2 := by
        refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => ?_
        have hi' := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
        have hj' := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
        exact torusGalProj_derivSq_le hlo hlt hr hr_eq (by omega) (by omega) hA hf_cont hf_hm
    _ ≤ ∑ _i ∈ Finset.range (m + 1), ((J + 1 : ℝ) * A ^ 2) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg A)
        exact_mod_cast Nat.succ_le_succ (min_le_left J (m - i))
    _ = ((m + 1 : ℝ) * (J + 1 : ℝ)) * A ^ 2 := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring

/-- **Exact `L²` inner-product identity with `torusGalProj`:**
For any `V : TorusGalL2 a K`, any `h` continuous on `univ ×ˢ symE a (π - a)` with `HmLeRaw 1 a (π - a) r h A`
and weak derivative `HasWeakDxy 1 a (π - a) i j h Wh` (`i + j ≤ r`),
`⟪torusGalSynthL2 K V, torusGalSynthL2 K (torusGalDerivModes i j (torusGalProj h))⟫ =
  ⟪torusGalSynthL2 K V, Wh⟫`! -/
theorem torusGalSynthL2_inner_proj {a : ℝ} (hlo : 0 < a) (hlt : a < π - a) {K r : ℕ}
    (hr : 1 ≤ r) (V : TorusGalL2 a K) {h : ℝ × ℝ → ℝ} {A : ℝ} (hA : 0 ≤ A)
    (_hh_per : PerX 1 h)
    (hh_cont : ContinuousOn h ((univ : Set ℝ) ×ˢ symE a (π - a)))
    (hh_hm : HmLeRaw 1 a (π - a) r h A)
    {i j : ℕ} (hij : i + j ≤ r) {Wh : Lp ℝ 2 (cylMeas 1 a (π - a))}
    (hWh : HasWeakDxy 1 a (π - a) i j h Wh) :
    ⟪torusGalSynthL2 K V,
      torusGalSynthL2 K (torusGalDerivModes hlo hlt K r i j (torusGalProj a K r h))⟫ =
    ⟪torusGalSynthL2 K V, Wh⟫ := by
  -- Use density of `IsTest1D` in `L2E` (`H1D.dense_isTest1D` or directly via `galDerivModes`!):
  -- Since `torusGalSynthL2 K V` is a finite linear combination of `(u(y) * 1)`, `(-a_k(y) * cos(kx))`, `(b_k(y) * sin(kx))`,
  -- it suffices to show `⟪g(y) * trig(x), Wh⟫ = ⟪g(y) * trig(x), torusGalSynthL2 (torusGalDerivModes i j (torusGalProj h))⟫`
  -- for every `g : L2E a (π - a)` and `trig ∈ {1, cos(kx), sin(kx)}` (`1 ≤ k ≤ K`)!
  -- By continuity of `⟪·, Wh - Wproj⟫` on `L2E` and density of `IsTest1D` in `L2E` (already proved via `H1D.derivL2CLM_ibp` + `IsCylTest`!),
  -- it suffices to check `g = φ` for `IsTest1D a (π - a) φ`!
  set Wp := torusGalSynthL2 K (torusGalDerivModes hlo hlt K r i j (torusGalProj a K r h))
  have hWp_weak : HasWeakDxy 1 a (π - a) i j (torusGalSynth a K r (torusGalProj a K r h)) Wp :=
    torusGalSynth_hasWeakDxy hlo hlt hr _ (by omega)
  have hspec := torusGalProj_spec hlo hlt (K := K) hr (min_self r).symm hA hh_cont hh_hm
  -- Check `∫ (torusGalSynth (torusGalProj h) - h) * dxyRaw i j (φ(y) * trig(x)) = 0` for any `IsTest1D φ` and `trig ∈ {1, cos(kx), sin(kx)}`!
  have horth_test : ∀ (φ : ℝ → ℝ) (trig : ℝ → ℝ),
      IsTest1D a (π - a) φ → ContDiff ℝ ∞ trig → (∀ x, trig (x + 2 * π) = trig x) →
      (∀ y ∈ symE a (π - a), ∫ x in (0 : ℝ)..(2 * π * 1),
        (torusGalSynth a K r (torusGalProj a K r h) (x, y) - h (x, y)) * iteratedDeriv i trig x = 0) →
      ∫ q, ((Wp : ℝ × ℝ → ℝ) q - (Wh : ℝ × ℝ → ℝ) q) * (φ q.2 * trig q.1) ∂(cylMeas 1 a (π - a)) = 0 := by
    intro φ trig hφ htrig_cd htrig_per hmode_eq
    have hψ : IsCylTest 1 a (π - a) (fun q => φ q.2 * trig q.1) := by
      obtain ⟨hφ_cd, δ, hδ, hφ_supp⟩ := hφ
      refine ⟨(hφ_cd.comp contDiff_snd).mul (htrig_cd.comp contDiff_fst),
        fun q => by dsimp only; rw [mul_one, htrig_per q.1], δ, hδ, fun q hq => by simp [hφ_supp q.2 hq]⟩
    have h1 := hWp_weak (fun q => φ q.2 * trig q.1) hψ
    have h2 := hWh (fun q => φ q.2 * trig q.1) hψ
    have hψ_lp : MemLp (fun q : ℝ × ℝ => φ q.2 * trig q.1) 2 (cylMeas 1 a (π - a)) := by
      have : IsFiniteMeasure (cylMeas 1 a (π - a)) := isFiniteMeasure_cylMeas hlo
      have hcyl_eq : cylMeas 1 a (π - a) = volume.restrict (Ioc (0 : ℝ) (2 * π * 1) ×ˢ symE a (π - a)) := by
        rw [cylMeas, Measure.prod_restrict, Measure.volume_eq_prod]
      obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * π * 1) |>.prod (isCompact_symE hlo)).exists_bound_of_continuousOn
        hψ.1.continuous.continuousOn
      refine MemLp.of_bound hψ.1.continuous.aestronglyMeasurable (max M 0) ?_
      rw [hcyl_eq]; filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (measurableSet_symE hlo))] with q hq
      rw [Real.norm_eq_abs]; exact (hM q ⟨Ioc_subset_Icc_self hq.1, hq.2⟩).trans (le_max_left _ _)
    have hdiff_R : (-1 : ℝ) ^ (i + j) *
        ∫ q, ((Wp : ℝ × ℝ → ℝ) q - (Wh : ℝ × ℝ → ℝ) q) * (φ q.2 * trig q.1) ∂(cylMeas 1 a (π - a)) =
        ∫ q, (torusGalSynth a K r (torusGalProj a K r h) q - h q) *
          dxyRaw i j (fun q => φ q.2 * trig q.1) q ∂(cylMeas 1 a (π - a)) := by
      have hi1 := (Lp.memLp Wp).integrable_mul hψ_lp
      have hi2 := (Lp.memLp Wh).integrable_mul hψ_lp
      have hsub_R : (∫ q, ((Wp : ℝ × ℝ → ℝ) q - (Wh : ℝ × ℝ → ℝ) q) * (φ q.2 * trig q.1) ∂(cylMeas 1 a (π - a))) =
          (∫ q, (Wp : ℝ × ℝ → ℝ) q * (φ q.2 * trig q.1) ∂(cylMeas 1 a (π - a))) -
          (∫ q, (Wh : ℝ × ℝ → ℝ) q * (φ q.2 * trig q.1) ∂(cylMeas 1 a (π - a))) := by
        simp_rw [sub_mul]; exact integral_sub hi1 hi2
      have hcyl_eq : cylMeas 1 a (π - a) = volume.restrict (Ioc (0 : ℝ) (2 * π * 1) ×ˢ symE a (π - a)) := by
        rw [cylMeas, Measure.prod_restrict, Measure.volume_eq_prod]
      have hL1 : Integrable (fun q => torusGalSynth a K r (torusGalProj a K r h) q * dxyRaw i j (fun q => φ q.2 * trig q.1) q)
          (cylMeas 1 a (π - a)) := by
        rw [hcyl_eq]
        exact (((torusGalSynth_continuousOn hlo hlt K hr _).mul (contDiff_dxyRaw i j hψ.1).continuous.continuousOn).mono
          (prod_mono (subset_univ _) subset_rfl) |>.integrableOn_compact
          (isCompact_Icc.prod (isCompact_symE hlo))).mono_set (prod_mono Ioc_subset_Icc_self subset_rfl)
      have hL2 : Integrable (fun q => h q * dxyRaw i j (fun q => φ q.2 * trig q.1) q) (cylMeas 1 a (π - a)) := by
        rw [hcyl_eq]
        exact ((hh_cont.mul (contDiff_dxyRaw i j hψ.1).continuous.continuousOn).mono
          (prod_mono (subset_univ _) subset_rfl) |>.integrableOn_compact
          (isCompact_Icc.prod (isCompact_symE hlo))).mono_set (prod_mono Ioc_subset_Icc_self subset_rfl)
      have hsub_L : (∫ q, (torusGalSynth a K r (torusGalProj a K r h) q - h q) * dxyRaw i j (fun q => φ q.2 * trig q.1) q ∂(cylMeas 1 a (π - a))) =
          (∫ q, torusGalSynth a K r (torusGalProj a K r h) q * dxyRaw i j (fun q => φ q.2 * trig q.1) q ∂(cylMeas 1 a (π - a))) -
          (∫ q, h q * dxyRaw i j (fun q => φ q.2 * trig q.1) q ∂(cylMeas 1 a (π - a))) := by
        simp_rw [sub_mul]; exact integral_sub hL1 hL2
      rw [hsub_R, hsub_L, mul_sub, ← h1, ← h2]
    have hL_zero : ∫ q, (torusGalSynth a K r (torusGalProj a K r h) q - h q) *
        dxyRaw i j (fun q => φ q.2 * trig q.1) q ∂(cylMeas 1 a (π - a)) = 0 := by
      have hsep : ∀ q, dxyRaw i j (fun p : ℝ × ℝ => φ p.2 * trig p.1) q =
          iteratedDeriv i trig q.1 * iteratedDeriv j φ q.2 := fun q => by
        have hcomm : (fun p : ℝ × ℝ => φ p.2 * trig p.1) = fun p => trig p.1 * φ p.2 := funext fun _ => mul_comm _ _
        rw [hcomm, dxyRaw_sep_mul i j htrig_cd hφ.1]
      have hcyl_eq : cylMeas 1 a (π - a) = volume.restrict (Ioc (0 : ℝ) (2 * π * 1) ×ˢ symE a (π - a)) := by
        rw [cylMeas, Measure.prod_restrict, Measure.volume_eq_prod]
      have hint_sub : Integrable (fun q => (torusGalSynth a K r (torusGalProj a K r h) q - h q) *
          dxyRaw i j (fun p => φ p.2 * trig p.1) q) (cylMeas 1 a (π - a)) := by
        rw [hcyl_eq]
        exact ((((torusGalSynth_continuousOn hlo hlt K hr _).sub hh_cont).mul
          (contDiff_dxyRaw i j hψ.1).continuous.continuousOn).mono
          (prod_mono (subset_univ _) subset_rfl) |>.integrableOn_compact
          (isCompact_Icc.prod (isCompact_symE hlo))).mono_set (prod_mono Ioc_subset_Icc_self subset_rfl)
      rw [cylMeas, integral_prod_symm _ hint_sub]
      refine setIntegral_eq_zero_of_forall_eq_zero fun y hy => ?_
      rw [← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * π * 1)]
      have heq_y : (fun x => (torusGalSynth a K r (torusGalProj a K r h) (x, y) - h (x, y)) *
          dxyRaw i j (fun p => φ p.2 * trig p.1) (x, y)) =
          fun x => iteratedDeriv j φ y * ((torusGalSynth a K r (torusGalProj a K r h) (x, y) - h (x, y)) *
            iteratedDeriv i trig x) := funext fun x => by rw [hsep (x, y)]; ring
      rw [heq_y, intervalIntegral.integral_const_mul, hmode_eq y hy, mul_zero]
    rw [hL_zero] at hdiff_R
    have hsign_ne : (-1 : ℝ) ^ (i + j) ≠ 0 := by simp
    exact (mul_eq_zero.1 hdiff_R).resolve_left hsign_ne
  -- Upgrade from `IsTest1D φ` to arbitrary `u : L2E a (π - a)` via `Cyl.ae_eq_zero_of_integral_mul_isTest1D_eq_zero` (or 1D density)!
  have horth_L2 : ∀ (u : L2E a (π - a)) (trig : ℝ → ℝ) (htrig_cd : ContDiff ℝ ∞ trig)
      (htrig_per : ∀ x, trig (x + 2 * π) = trig x) (htrig_bd : ∀ x, |trig x| ≤ 1),
      (∀ y ∈ symE a (π - a), ∫ x in (0 : ℝ)..(2 * π * 1),
        (torusGalSynth a K r (torusGalProj a K r h) (x, y) - h (x, y)) * iteratedDeriv i trig x = 0) →
      ⟪(memLp_cyl_prod_trig (N := (1 : ℝ)) (h := trig) (Lp.memLp u) htrig_cd.continuous htrig_bd).toLp _, Wp - Wh⟫ = 0 := by
    intro u trig htrig_cd htrig_per htrig_bd hmode_eq
    have : IsFiniteMeasure (volume.restrict (symE a (π - a))) := isFiniteMeasure_symE hlo
    have hD_int : Integrable (fun q : ℝ × ℝ => ((Wp : ℝ × ℝ → ℝ) q - (Wh : ℝ × ℝ → ℝ) q) * trig q.1)
        (cylMeas 1 a (π - a)) := by
      have h1 : MemLp (fun q : ℝ × ℝ => (Wp : ℝ × ℝ → ℝ) q - (Wh : ℝ × ℝ → ℝ) q) 2 (cylMeas 1 a (π - a)) :=
        (Lp.memLp Wp).sub (Lp.memLp Wh)
      have h2 : MemLp (fun q : ℝ × ℝ => trig q.1) 2 (cylMeas 1 a (π - a)) := by
        have : IsFiniteMeasure (cylMeas 1 a (π - a)) := isFiniteMeasure_cylMeas hlo
        exact MemLp.of_bound (htrig_cd.continuous.comp continuous_fst).aestronglyMeasurable 1
          (Eventually.of_forall fun q => by rw [Real.norm_eq_abs]; exact htrig_bd q.1)
      exact h1.integrable_mul h2
    -- Define `G(y) = ∫ x in Ioc 0 (2π), ((Wp - Wh)(x, y) * trig x) dx ∈ L²(symE)`:
    let G : ℝ → ℝ := fun y => ∫ x in Ioc (0 : ℝ) (2 * π * 1), ((Wp : ℝ × ℝ → ℝ) (x, y) - (Wh : ℝ × ℝ → ℝ) (x, y)) * trig x
    have hG_int : Integrable G (volume.restrict (symE a (π - a))) := by
      have hD_int' : Integrable (fun q : ℝ × ℝ => ((Wp : ℝ × ℝ → ℝ) q - (Wh : ℝ × ℝ → ℝ) q) * trig q.1)
          ((volume.restrict (Ioc (0 : ℝ) (2 * π * 1))).prod (volume.restrict (symE a (π - a)))) := hD_int
      exact hD_int'.integral_prod_right
    have hG_orth : ∀ φ : ℝ → ℝ, IsTest1D a (π - a) φ → ∫ y in symE a (π - a), G y * φ y = 0 := by
      intro φ hφ
      have hφ_bd : ∃ M : ℝ, 0 ≤ M ∧ ∀ y, |φ y| ≤ M := by
        obtain ⟨hφ_cd, δ, hδ, hφ_supp⟩ := hφ
        obtain ⟨M, hM⟩ := (isCompact_symE (hi := π - a) hlo).exists_bound_of_continuousOn hφ_cd.continuous.continuousOn
        refine ⟨max M 0, le_max_right _ _, fun y => ?_⟩
        by_cases hy : y ∈ symE a (π - a)
        · exact (hM y hy).trans (le_max_left _ _)
        · have hy' : |y| ≤ a + δ ∨ (π - a) - δ ≤ |y| := by
            simp only [symE, mem_ofPred_eq, not_and_or, not_le] at hy
            rcases hy with h1 | h2 <;> [left; right] <;> linarith
          rw [hφ_supp y hy', abs_zero]; exact le_max_right _ _
      obtain ⟨Mφ, hMφ_nn, hMφ⟩ := hφ_bd
      have hprod_int : Integrable (fun q : ℝ × ℝ => ((Wp : ℝ × ℝ → ℝ) q - (Wh : ℝ × ℝ → ℝ) q) * (φ q.2 * trig q.1))
          (cylMeas 1 a (π - a)) := by
        refine (hD_int.norm.mul_const Mφ).mono'
          ((hD_int.aestronglyMeasurable.mul (hφ.1.continuous.comp continuous_snd).aestronglyMeasurable).congr
            (Eventually.of_forall fun q => by
              change (((Wp : ℝ × ℝ → ℝ) q - (Wh : ℝ × ℝ → ℝ) q) * trig q.1) * φ q.2 = _; ring))
          (Eventually.of_forall fun q => ?_)
        rw [Real.norm_eq_abs, Real.norm_eq_abs, show ((Wp : ℝ × ℝ → ℝ) q - (Wh : ℝ × ℝ → ℝ) q) * (φ q.2 * trig q.1) =
          (((Wp : ℝ × ℝ → ℝ) q - (Wh : ℝ × ℝ → ℝ) q) * trig q.1) * φ q.2 by ring, abs_mul]
        exact mul_le_mul_of_nonneg_left (hMφ q.2) (abs_nonneg _)
      have h0 : ∫ q, ((Wp : ℝ × ℝ → ℝ) q - (Wh : ℝ × ℝ → ℝ) q) * (φ q.2 * trig q.1)
          ∂((volume.restrict (Ioc (0 : ℝ) (2 * π * 1))).prod (volume.restrict (symE a (π - a)))) = 0 :=
        horth_test φ trig hφ htrig_cd htrig_per hmode_eq
      have hprod_int' : Integrable (fun q : ℝ × ℝ => ((Wp : ℝ × ℝ → ℝ) q - (Wh : ℝ × ℝ → ℝ) q) * (φ q.2 * trig q.1))
          ((volume.restrict (Ioc (0 : ℝ) (2 * π * 1))).prod (volume.restrict (symE a (π - a)))) := hprod_int
      rw [integral_prod_symm _ hprod_int'] at h0
      rw [← h0]; refine setIntegral_congr_fun (measurableSet_symE hlo) fun y _ => ?_
      dsimp only [G]; rw [← integral_mul_const]
      refine setIntegral_congr_fun measurableSet_Ioc fun x _ => by ring
    have hG_ae : G =ᵐ[volume.restrict (symE a (π - a))] 0 := by
      have hE_union : symE a (π - a) = Icc (-(π - a)) (-a) ∪ Icc a (π - a) := symE_eq_union hlo
      have hopen : ∀ (c₁ c₂ : ℝ), (c₁ = -(π - a) ∧ c₂ = -a) ∨ (c₁ = a ∧ c₂ = π - a) →
          G =ᵐ[volume.restrict (Ioo c₁ c₂)] 0 := fun c₁ c₂ hcase => by
        have hsub : Ioo c₁ c₂ ⊆ symE a (π - a) := fun y hy => by
          rw [hE_union]; rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [left; right] <;> exact Ioo_subset_Icc_self hy
        have hG_on : IntegrableOn G (Ioo c₁ c₂) volume :=
          hG_int.mono_measure (Measure.restrict_mono hsub le_rfl)
        rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
        refine isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero
          hG_on.locallyIntegrableOn fun φ hφ_cd hφ_cs hφ_ts => ?_
        have htest : IsTest1D a (π - a) φ := by
          refine ⟨hφ_cd, ?_⟩
          by_cases hne : (tsupport φ).Nonempty
          · have hcont_d : Continuous (fun y : ℝ => min (y - c₁) (c₂ - y)) :=
              (continuous_id.sub continuous_const).min (continuous_const.sub continuous_id)
            obtain ⟨y₀, hy₀, hmin⟩ := hφ_cs.exists_isMinOn hne hcont_d.continuousOn
            have hd_pos : 0 < min (y₀ - c₁) (c₂ - y₀) :=
              lt_min (sub_pos.2 (hφ_ts hy₀).1) (sub_pos.2 (hφ_ts hy₀).2)
            refine ⟨min (y₀ - c₁) (c₂ - y₀) / 2, by linarith, fun y hy => ?_⟩
            by_contra hnz
            have hy_mem := hφ_ts (subset_tsupport φ hnz)
            have hle : min (y₀ - c₁) (c₂ - y₀) ≤ min (y - c₁) (c₂ - y) := hmin (subset_tsupport φ hnz)
            rcases hcase with ⟨hc1, hc2⟩ | ⟨hc1, hc2⟩
            · rw [hc1, hc2] at hy_mem hle hd_pos hy
              have habs : |y| = -y := abs_of_neg (by linarith [hy_mem.2])
              rw [habs] at hy
              rcases hy with h1 | h2
              · have : min (y - -(π - a)) (-a - y) ≤ -a - y := min_le_right _ _; linarith
              · have : min (y - -(π - a)) (-a - y) ≤ y - -(π - a) := min_le_left _ _; linarith
            · rw [hc1, hc2] at hy_mem hle hd_pos hy
              have habs : |y| = y := abs_of_pos (by linarith [hy_mem.1])
              rw [habs] at hy
              rcases hy with h1 | h2
              · have : min (y - a) (π - a - y) ≤ y - a := min_le_left _ _; linarith
              · have : min (y - a) (π - a - y) ≤ π - a - y := min_le_right _ _; linarith
          · rw [Set.not_nonempty_iff_eq_empty] at hne
            refine ⟨1, zero_lt_one, fun y _ => ?_⟩
            by_contra hnz; have : y ∈ tsupport φ := subset_tsupport φ hnz; rw [hne] at this; exact this
        have h0 := hG_orth φ htest
        have hzero_out : ∀ y, y ∉ symE a (π - a) → φ y • G y = 0 := fun y hy => by
          have : φ y = 0 := by by_contra hnz; exact hy (hsub (hφ_ts (subset_tsupport φ hnz)))
          simp [this]
        rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero_out]
        have hcomm : (fun y => φ y • G y) = fun y => G y * φ y := funext fun y => by rw [smul_eq_mul, mul_comm]
        rw [hcomm, h0]
      have hae_E : (symE a (π - a) : Set ℝ) =ᵐ[volume] Ioo (-(π - a)) (-a) ∪ Ioo a (π - a) := by
        rw [hE_union]; exact Ioo_ae_eq_Icc.symm.union Ioo_ae_eq_Icc.symm
      rw [Measure.restrict_congr_set hae_E]
      have h1 := hopen (-(π - a)) (-a) (Or.inl ⟨rfl, rfl⟩)
      have h2 := hopen a (π - a) (Or.inr ⟨rfl, rfl⟩)
      rw [Filter.EventuallyEq, ae_restrict_iff' (measurableSet_Ioo.union measurableSet_Ioo)]
      rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioo] at h1 h2
      filter_upwards [h1, h2] with y hy1 hy2 hy
      rcases hy with h | h <;> [exact hy1 h; exact hy2 h]
    have hu_lp := memLp_cyl_prod_trig (N := (1 : ℝ)) (h := trig) (Lp.memLp u) htrig_cd.continuous htrig_bd
    rw [L2.inner_def]
    have hcongr : ∫ q, ⟪(hu_lp.toLp _ : ℝ × ℝ → ℝ) q, ((Wp - Wh : Lp ℝ 2 _) : ℝ × ℝ → ℝ) q⟫ ∂(cylMeas 1 a (π - a)) =
        ∫ q, (u : ℝ → ℝ) q.2 * (((Wp : ℝ × ℝ → ℝ) q - (Wh : ℝ × ℝ → ℝ) q) * trig q.1) ∂(cylMeas 1 a (π - a)) := by
      refine integral_congr_ae ?_
      filter_upwards [hu_lp.coeFn_toLp, Lp.coeFn_sub Wp Wh] with q h1 h2
      rw [h1, h2, Pi.sub_apply, real_inner_eq_re_inner]; simp only [RCLike.inner_apply, conj_trivial, RCLike.re_to_real]; ring
    have hint_u : Integrable (fun q : ℝ × ℝ => (u : ℝ → ℝ) q.2 * (((Wp : ℝ × ℝ → ℝ) q - (Wh : ℝ × ℝ → ℝ) q) * trig q.1))
        ((volume.restrict (Ioc (0 : ℝ) (2 * π * 1))).prod (volume.restrict (symE a (π - a)))) := by
      refine (hu_lp.integrable_mul (Lp.memLp (Wp - Wh))).congr ?_
      filter_upwards [Lp.coeFn_sub Wp Wh] with q hq
      change ((u : ℝ → ℝ) q.2 * trig q.1) * ((Wp - Wh : Lp ℝ 2 _) : ℝ × ℝ → ℝ) q = _
      rw [hq, Pi.sub_apply]; ring
    rw [hcongr]
    change ∫ q, (u : ℝ → ℝ) q.2 * (((Wp : ℝ × ℝ → ℝ) q - (Wh : ℝ × ℝ → ℝ) q) * trig q.1)
      ∂((volume.restrict (Ioc (0 : ℝ) (2 * π * 1))).prod (volume.restrict (symE a (π - a)))) = 0
    rw [integral_prod_symm _ hint_u]
    have heq_y : ∀ y : ℝ, (∫ x in Ioc (0 : ℝ) (2 * π * 1),
        (u : ℝ → ℝ) y * (((Wp : ℝ × ℝ → ℝ) (x, y) - (Wh : ℝ × ℝ → ℝ) (x, y)) * trig x)) = (u : ℝ → ℝ) y * G y := fun y =>
      integral_const_mul _ _
    simp_rw [heq_y]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hG_ae] with y hy
    change (u : ℝ → ℝ) y * G y = 0
    rw [hy, Pi.zero_apply, mul_zero]
  -- Apply `horth_L2` to mode `0` (`trig = 1`) and every mode `1 ≤ k + 1 ≤ K` (`cos`, `sin`)!
  -- Notice `iteratedDeriv i` of `1`, `cos((k+1)x)`, `sin((k+1)x)` is a scalar multiple of `1`, `cos((k+1)x)`, or `sin((k+1)x)`,
  -- and `torusGalSynth (torusGalProj h) - h` has ZERO modes `0, 1, ..., K`!
  have hmode0_zero : ∀ y ∈ symE a (π - a),
      ∫ x in (0 : ℝ)..(2 * π * 1), (torusGalSynth a K r (torusGalProj a K r h) (x, y) - h (x, y)) = 0 := fun y hy => by
    have hproj_same := torusGalProj_torusGalSynth hlo hlt hr (torusGalProj a K r h)
    have h1 := (torusGalProj_spec hlo hlt (K := K) hr (min_self r).symm
      (Real.sqrt_nonneg _) (torusGalSynth_continuousOn hlo hlt K hr _)
      (torusGalSynth_hmLeJRaw hlo hlt hr (by rw [min_self]) (torusGalProj a K r h))).1 y hy
    rw [hproj_same, hspec.1 y hy] at h1
    unfold cylMode0 at h1
    have hi1 : IntervalIntegrable (fun x => torusGalSynth a K r (torusGalProj a K r h) (x, y)) volume 0 (2 * π * 1) :=
      ((torusGalSynth_continuousOn hlo hlt K hr _).comp (continuousOn_id.prodMk continuousOn_const) fun _ _ => ⟨trivial, hy⟩).intervalIntegrable
    have hi2 : IntervalIntegrable (fun x => h (x, y)) volume 0 (2 * π * 1) :=
      (hh_cont.comp (continuousOn_id.prodMk continuousOn_const) fun _ _ => ⟨trivial, hy⟩).intervalIntegrable
    rw [intervalIntegral.integral_sub hi1 hi2]
    have hne : (2 * π * (1 : ℕ) : ℝ)⁻¹ ≠ 0 := by positivity
    have h1' := mul_left_cancel₀ hne h1.symm
    simp only [Nat.cast_one] at h1'
    linarith
  have hmodeCS_zero : ∀ k : Fin K, ∀ y ∈ symE a (π - a),
      (∫ x in (0 : ℝ)..(2 * π * 1), (torusGalSynth a K r (torusGalProj a K r h) (x, y) - h (x, y)) *
        Real.cos (((k.1 + 1 : ℕ) : ℝ) * x)) = 0 ∧
      (∫ x in (0 : ℝ)..(2 * π * 1), (torusGalSynth a K r (torusGalProj a K r h) (x, y) - h (x, y)) *
        Real.sin (((k.1 + 1 : ℕ) : ℝ) * x)) = 0 := fun k y hy => by
    have hproj_same := torusGalProj_torusGalSynth hlo hlt hr (torusGalProj a K r h)
    have h1 := (torusGalProj_spec hlo hlt (K := K) hr (min_self r).symm
      (Real.sqrt_nonneg _) (torusGalSynth_continuousOn hlo hlt K hr _)
      (torusGalSynth_hmLeJRaw hlo hlt hr (by rw [min_self]) (torusGalProj a K r h))).2.1 k y hy
    rw [hproj_same, (hspec.2.1 k y hy).1, (hspec.2.1 k y hy).2] at h1
    have hc_eq : cylModeC 1 (torusGalSynth a K r (torusGalProj a K r h)) (k.1 + 1) y = cylModeC 1 h (k.1 + 1) y := by
      linarith [h1.1]
    have hs_eq : cylModeS 1 (torusGalSynth a K r (torusGalProj a K r h)) (k.1 + 1) y = cylModeS 1 h (k.1 + 1) y := h1.2.symm
    unfold cylModeC at hc_eq; unfold cylModeS at hs_eq
    have hne : (π * (1 : ℕ) : ℝ)⁻¹ ≠ 0 := by positivity
    have hc' := mul_left_cancel₀ hne hc_eq
    have hs' := mul_left_cancel₀ hne hs_eq
    simp only [Nat.cast_one, div_one] at hc' hs'
    constructor
    · simp_rw [sub_mul]
      have hi1 : IntervalIntegrable (fun x => torusGalSynth a K r (torusGalProj a K r h) (x, y) *
          Real.cos (((k.1 + 1 : ℕ) : ℝ) * x)) volume 0 (2 * π * 1) :=
        (((torusGalSynth_continuousOn hlo hlt K hr _).comp (continuousOn_id.prodMk continuousOn_const)
            fun _ _ => ⟨trivial, hy⟩).mul
          (Real.continuous_cos.comp (continuous_const.mul continuous_id)).continuousOn).intervalIntegrable
      have hi2 : IntervalIntegrable (fun x => h (x, y) * Real.cos (((k.1 + 1 : ℕ) : ℝ) * x)) volume 0 (2 * π * 1) :=
        ((hh_cont.comp (continuousOn_id.prodMk continuousOn_const) fun _ _ => ⟨trivial, hy⟩).mul
          (Real.continuous_cos.comp (continuous_const.mul continuous_id)).continuousOn).intervalIntegrable
      rw [intervalIntegral.integral_sub hi1 hi2]
      linarith
    · simp_rw [sub_mul]
      have hi1 : IntervalIntegrable (fun x => torusGalSynth a K r (torusGalProj a K r h) (x, y) *
          Real.sin (((k.1 + 1 : ℕ) : ℝ) * x)) volume 0 (2 * π * 1) :=
        (((torusGalSynth_continuousOn hlo hlt K hr _).comp (continuousOn_id.prodMk continuousOn_const)
            fun _ _ => ⟨trivial, hy⟩).mul
          (Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn).intervalIntegrable
      have hi2 : IntervalIntegrable (fun x => h (x, y) * Real.sin (((k.1 + 1 : ℕ) : ℝ) * x)) volume 0 (2 * π * 1) :=
        ((hh_cont.comp (continuousOn_id.prodMk continuousOn_const) fun _ _ => ⟨trivial, hy⟩).mul
          (Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn).intervalIntegrable
      rw [intervalIntegral.integral_sub hi1 hi2]
      linarith
  -- Compute `iteratedDeriv i` of `cos(nx)` and `sin(nx)`: always a linear combination of `cos(nx)` and `sin(nx)`!
  have hiter_cs : ∀ (n : ℕ) (t : ℕ),
      (∃ a₁ b₁ : ℝ, ∀ x, iteratedDeriv t (fun x => Real.cos ((n : ℝ) * x)) x =
        a₁ * Real.cos ((n : ℝ) * x) + b₁ * Real.sin ((n : ℝ) * x)) ∧
      (∃ a₂ b₂ : ℝ, ∀ x, iteratedDeriv t (fun x => Real.sin ((n : ℝ) * x)) x =
        a₂ * Real.cos ((n : ℝ) * x) + b₂ * Real.sin ((n : ℝ) * x)) := fun n t => by
    induction t with
    | zero =>
      exact ⟨⟨1, 0, fun x => by simp⟩, ⟨0, 1, fun x => by simp⟩⟩
    | succ t ih =>
      obtain ⟨⟨a₁, b₁, h₁⟩, ⟨a₂, b₂, h₂⟩⟩ := ih
      have hcos_d : ∀ x, HasDerivAt (fun t => Real.cos ((n : ℝ) * t)) (-Real.sin ((n : ℝ) * x) * n) x := fun x => by
        simpa [Function.comp_def, mul_one] using (Real.hasDerivAt_cos ((n : ℝ) * x)).comp x ((hasDerivAt_id x).const_mul (n : ℝ))
      have hsin_d : ∀ x, HasDerivAt (fun t => Real.sin ((n : ℝ) * t)) (Real.cos ((n : ℝ) * x) * n) x := fun x => by
        simpa [Function.comp_def, mul_one] using (Real.hasDerivAt_sin ((n : ℝ) * x)).comp x ((hasDerivAt_id x).const_mul (n : ℝ))
      constructor
      · refine ⟨b₁ * n, -(a₁ * n), fun x => ?_⟩
        rw [iteratedDeriv_succ, show iteratedDeriv t (fun x => Real.cos ((n : ℝ) * x)) =
          fun x => a₁ * Real.cos ((n : ℝ) * x) + b₁ * Real.sin ((n : ℝ) * x) from funext h₁]
        have hd : HasDerivAt (fun t => a₁ * Real.cos ((n : ℝ) * t) + b₁ * Real.sin ((n : ℝ) * t))
            (a₁ * (-Real.sin ((n : ℝ) * x) * n) + b₁ * (Real.cos ((n : ℝ) * x) * n)) x :=
          ((hcos_d x).const_mul a₁).add ((hsin_d x).const_mul b₁)
        rw [hd.deriv]; ring
      · refine ⟨b₂ * n, -(a₂ * n), fun x => ?_⟩
        rw [iteratedDeriv_succ, show iteratedDeriv t (fun x => Real.sin ((n : ℝ) * x)) =
          fun x => a₂ * Real.cos ((n : ℝ) * x) + b₂ * Real.sin ((n : ℝ) * x) from funext h₂]
        have hd : HasDerivAt (fun t => a₂ * Real.cos ((n : ℝ) * t) + b₂ * Real.sin ((n : ℝ) * t))
            (a₂ * (-Real.sin ((n : ℝ) * x) * n) + b₂ * (Real.cos ((n : ℝ) * x) * n)) x :=
          ((hcos_d x).const_mul a₂).add ((hsin_d x).const_mul b₂)
        rw [hd.deriv]; ring
  have hsub_zero : ⟪torusGalSynthL2 K V, Wp - Wh⟫ = 0 := by
    unfold torusGalSynthL2
    rw [inner_add_left, sum_inner]
    have h0_z : ⟪(memLp_cyl_prod_trig (N := (1 : ℝ)) (h := fun _ => (1 : ℝ))
        (Lp.memLp V.1) continuous_const (fun _ => by simp)).toLp _, Wp - Wh⟫ = 0 := by
      refine horth_L2 _ (fun _ => 1) contDiff_const (fun _ => rfl) (fun _ => by simp) fun y hy => ?_
      cases i with
      | zero => simpa using hmode0_zero y hy
      | succ i' =>
        have hzero0 : ∀ t : ℕ, iteratedDeriv t (fun _ : ℝ => (0 : ℝ)) = fun _ => 0 := fun t => by
          induction t with
          | zero => rfl
          | succ t ih => rw [iteratedDeriv_succ, ih]; ext x; simp
        have hzero : ∀ x, iteratedDeriv (i' + 1) (fun _ : ℝ => (1 : ℝ)) x = 0 := fun x => by
          rw [iteratedDeriv_succ', deriv_const', hzero0 i']
        simp [hzero]
    have hk_z : ∀ k : Fin K, ⟪-((memLp_cyl_prod_trig (N := (1 : ℝ)) (h := fun x => Real.cos (((k.1 + 1 : ℕ) : ℝ) * x))
          (Lp.memLp (V.2 k).1) (by fun_prop) (fun x => abs_cos_le_one _)).toLp _) +
        (memLp_cyl_prod_trig (N := (1 : ℝ)) (h := fun x => Real.sin (((k.1 + 1 : ℕ) : ℝ) * x))
          (Lp.memLp (V.2 k).2) (by fun_prop) (fun x => abs_sin_le_one _)).toLp _,
        Wp - Wh⟫ = 0 := fun k => by
      rw [inner_add_left, inner_neg_left]
      obtain ⟨⟨a₁, b₁, hc⟩, ⟨a₂, b₂, hs⟩⟩ := hiter_cs (k.1 + 1) i
      have h1 : ⟪(memLp_cyl_prod_trig (N := (1 : ℝ)) (h := fun x => Real.cos (((k.1 + 1 : ℕ) : ℝ) * x))
          (Lp.memLp (V.2 k).1) (by fun_prop) (fun x => abs_cos_le_one _)).toLp _, Wp - Wh⟫ = 0 := by
        refine horth_L2 _ (fun x => Real.cos (((k.1 + 1 : ℕ) : ℝ) * x))
          (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))
          (fun x => by rw [mul_add, Real.cos_add_nat_mul_two_pi]) (fun x => abs_cos_le_one _) fun y hy => ?_
        have heq : (fun x => (torusGalSynth a K r (torusGalProj a K r h) (x, y) - h (x, y)) *
            iteratedDeriv i (fun x => Real.cos (((k.1 + 1 : ℕ) : ℝ) * x)) x) =
            fun x => a₁ * ((torusGalSynth a K r (torusGalProj a K r h) (x, y) - h (x, y)) * Real.cos (((k.1 + 1 : ℕ) : ℝ) * x)) +
              b₁ * ((torusGalSynth a K r (torusGalProj a K r h) (x, y) - h (x, y)) * Real.sin (((k.1 + 1 : ℕ) : ℝ) * x)) :=
          funext fun x => by rw [hc x]; ring
        have hi1 : IntervalIntegrable (fun x => a₁ * ((torusGalSynth a K r (torusGalProj a K r h) (x, y) - h (x, y)) *
            Real.cos (((k.1 + 1 : ℕ) : ℝ) * x))) volume 0 (2 * π * 1) :=
          (((((torusGalSynth_continuousOn hlo hlt K hr _).sub hh_cont).comp
              (continuousOn_id.prodMk continuousOn_const) fun _ _ => ⟨trivial, hy⟩).mul
            (Real.continuous_cos.comp (continuous_const.mul continuous_id)).continuousOn).const_mul a₁).intervalIntegrable
        have hi2 : IntervalIntegrable (fun x => b₁ * ((torusGalSynth a K r (torusGalProj a K r h) (x, y) - h (x, y)) *
            Real.sin (((k.1 + 1 : ℕ) : ℝ) * x))) volume 0 (2 * π * 1) :=
          (((((torusGalSynth_continuousOn hlo hlt K hr _).sub hh_cont).comp
              (continuousOn_id.prodMk continuousOn_const) fun _ _ => ⟨trivial, hy⟩).mul
            (Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn).const_mul b₁).intervalIntegrable
        rw [heq, intervalIntegral.integral_add hi1 hi2,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          (hmodeCS_zero k y hy).1, (hmodeCS_zero k y hy).2]; ring
      have h2 : ⟪(memLp_cyl_prod_trig (N := (1 : ℝ)) (h := fun x => Real.sin (((k.1 + 1 : ℕ) : ℝ) * x))
          (Lp.memLp (V.2 k).2) (by fun_prop) (fun x => abs_sin_le_one _)).toLp _, Wp - Wh⟫ = 0 := by
        refine horth_L2 _ (fun x => Real.sin (((k.1 + 1 : ℕ) : ℝ) * x))
          (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))
          (fun x => by rw [mul_add, Real.sin_add_nat_mul_two_pi]) (fun x => abs_sin_le_one _) fun y hy => ?_
        have heq : (fun x => (torusGalSynth a K r (torusGalProj a K r h) (x, y) - h (x, y)) *
            iteratedDeriv i (fun x => Real.sin (((k.1 + 1 : ℕ) : ℝ) * x)) x) =
            fun x => a₂ * ((torusGalSynth a K r (torusGalProj a K r h) (x, y) - h (x, y)) * Real.cos (((k.1 + 1 : ℕ) : ℝ) * x)) +
              b₂ * ((torusGalSynth a K r (torusGalProj a K r h) (x, y) - h (x, y)) * Real.sin (((k.1 + 1 : ℕ) : ℝ) * x)) :=
          funext fun x => by rw [hs x]; ring
        have hi1 : IntervalIntegrable (fun x => a₂ * ((torusGalSynth a K r (torusGalProj a K r h) (x, y) - h (x, y)) *
            Real.cos (((k.1 + 1 : ℕ) : ℝ) * x))) volume 0 (2 * π * 1) :=
          (((((torusGalSynth_continuousOn hlo hlt K hr _).sub hh_cont).comp
              (continuousOn_id.prodMk continuousOn_const) fun _ _ => ⟨trivial, hy⟩).mul
            (Real.continuous_cos.comp (continuous_const.mul continuous_id)).continuousOn).const_mul a₂).intervalIntegrable
        have hi2 : IntervalIntegrable (fun x => b₂ * ((torusGalSynth a K r (torusGalProj a K r h) (x, y) - h (x, y)) *
            Real.sin (((k.1 + 1 : ℕ) : ℝ) * x))) volume 0 (2 * π * 1) :=
          (((((torusGalSynth_continuousOn hlo hlt K hr _).sub hh_cont).comp
              (continuousOn_id.prodMk continuousOn_const) fun _ _ => ⟨trivial, hy⟩).mul
            (Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn).const_mul b₂).intervalIntegrable
        rw [heq, intervalIntegral.integral_add hi1 hi2,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          (hmodeCS_zero k y hy).1, (hmodeCS_zero k y hy).2]; ring
      rw [h1, h2]; ring
    rw [h0_z, Finset.sum_eq_zero fun k _ => hk_z k, add_zero]
  rw [inner_sub_right] at hsub_zero
  linarith

theorem torusGalDerivModes_inner_proj {a : ℝ} (hlo : 0 < a) (hlt : a < π - a) {K r : ℕ}
    (hr : 1 ≤ r) (U : TorusGal a K r) {h : ℝ × ℝ → ℝ} {A : ℝ} (hA : 0 ≤ A)
    (hh_per : PerX 1 h)
    (hh_cont : ContinuousOn h ((univ : Set ℝ) ×ˢ symE a (π - a)))
    (hh_hm : HmLeRaw 1 a (π - a) r h A)
    {i j : ℕ} (hij : i + j ≤ r) {Wh : Lp ℝ 2 (cylMeas 1 a (π - a))}
    (hWh : HasWeakDxy 1 a (π - a) i j h Wh) :
    ⟪torusGalSynthL2 K (torusGalDerivModes hlo hlt K r i j U),
      torusGalSynthL2 K (torusGalDerivModes hlo hlt K r i j (torusGalProj a K r h))⟫ =
    ⟪torusGalSynthL2 K (torusGalDerivModes hlo hlt K r i j U), Wh⟫ :=
  torusGalSynthL2_inner_proj hlo hlt hr (torusGalDerivModes hlo hlt K r i j U) hA hh_per hh_cont hh_hm hij hWh

/-! ### Section 3A: Weighted `L²` Transport Pairing and `SquareTorus` Spectral Operators -/

/-- Modewise `y`-multiplication on `TorusGalL2 a K` by a continuous function `w` on `symE a (π - a)`. -/
def torusGalMulL2 {a : ℝ} (hlo : 0 < a) (K : ℕ) (w : ℝ → ℝ)
    (hw : ContinuousOn w (symE a (π - a))) (V : TorusGalL2 a K) : TorusGalL2 a K :=
  (mulL2CLM hlo w hw V.1, fun k => (mulL2CLM hlo w hw (V.2 k).1, mulL2CLM hlo w hw (V.2 k).2))

lemma torusGalSynthL2_mulL2_coeFn {a : ℝ} (hlo : 0 < a) (K : ℕ) (w : ℝ → ℝ)
    (hw : ContinuousOn w (symE a (π - a))) (V : TorusGalL2 a K) :
    (torusGalSynthL2 K (torusGalMulL2 hlo K w hw V) : ℝ × ℝ → ℝ) =ᵐ[cylMeas 1 a (π - a)]
      fun q => w q.2 * (torusGalSynthL2 K V : ℝ × ℝ → ℝ) q := by
  have : IsFiniteMeasure (volume.restrict (symE a (π - a))) := isFiniteMeasure_symE hlo
  have h1 := torusGalSynthL2_coeFn K (torusGalMulL2 hlo K w hw V)
  have h2 := torusGalSynthL2_coeFn K V
  have h0_y : ∀ᵐ q ∂(cylMeas 1 a (π - a)),
      ((mulL2CLM hlo w hw V.1 : L2E a (π - a)) : ℝ → ℝ) q.2 = w q.2 * (V.1 : ℝ → ℝ) q.2 :=
    Measure.quasiMeasurePreserving_snd.ae (mulL2CLM_coeFn hlo w hw V.1)
  have hk1_y : ∀ᵐ q ∂(cylMeas 1 a (π - a)), ∀ k : Fin K,
      ((mulL2CLM hlo w hw (V.2 k).1 : L2E a (π - a)) : ℝ → ℝ) q.2 = w q.2 * ((V.2 k).1 : ℝ → ℝ) q.2 :=
    Filter.eventually_all.2 fun k => Measure.quasiMeasurePreserving_snd.ae (mulL2CLM_coeFn hlo w hw (V.2 k).1)
  have hk2_y : ∀ᵐ q ∂(cylMeas 1 a (π - a)), ∀ k : Fin K,
      ((mulL2CLM hlo w hw (V.2 k).2 : L2E a (π - a)) : ℝ → ℝ) q.2 = w q.2 * ((V.2 k).2 : ℝ → ℝ) q.2 :=
    Filter.eventually_all.2 fun k => Measure.quasiMeasurePreserving_snd.ae (mulL2CLM_coeFn hlo w hw (V.2 k).2)
  filter_upwards [h1, h2, h0_y, hk1_y, hk2_y] with q hq1 hq2 hq0 hqk1 hqk2
  rw [hq1, hq2, mul_add, Finset.mul_sum]
  dsimp only [torusGalMulL2]
  rw [hq0]
  apply congrArg (w q.2 * (V.1 : ℝ → ℝ) q.2 + ·)
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hqk1 k, hqk2 k]; ring

lemma torusGalSynthL2_mulL2_norm_le {a : ℝ} (hlo : 0 < a) (K : ℕ) (w : ℝ → ℝ)
    (hw : ContinuousOn w (symE a (π - a))) {Mw : ℝ} (hMw : 0 ≤ Mw)
    (hw_bd : ∀ y ∈ symE a (π - a), |w y| ≤ Mw) (V : TorusGalL2 a K) :
    ‖torusGalSynthL2 K (torusGalMulL2 hlo K w hw V)‖ ≤ Mw * ‖torusGalSynthL2 K V‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hMw (norm_nonneg _)), mul_pow,
    torusGalSynthL2_norm_sq hlo K, torusGalSynthL2_norm_sq hlo K]
  dsimp only [torusGalMulL2]
  have h0 : ‖mulL2CLM hlo w hw V.1‖ ^ 2 ≤ Mw ^ 2 * ‖V.1‖ ^ 2 := by
    have h := mulL2CLM_norm_le hlo hw hMw hw_bd V.1
    nlinarith [norm_nonneg (mulL2CLM hlo w hw V.1), mul_nonneg hMw (norm_nonneg V.1)]
  have hk : ∀ k : Fin K, ‖mulL2CLM hlo w hw (V.2 k).1‖ ^ 2 + ‖mulL2CLM hlo w hw (V.2 k).2‖ ^ 2 ≤
      Mw ^ 2 * (‖(V.2 k).1‖ ^ 2 + ‖(V.2 k).2‖ ^ 2) := fun k => by
    have h1 := mulL2CLM_norm_le hlo hw hMw hw_bd (V.2 k).1
    have h2 := mulL2CLM_norm_le hlo hw hMw hw_bd (V.2 k).2
    nlinarith [norm_nonneg (mulL2CLM hlo w hw (V.2 k).1), norm_nonneg (mulL2CLM hlo w hw (V.2 k).2),
      mul_nonneg hMw (norm_nonneg (V.2 k).1), mul_nonneg hMw (norm_nonneg (V.2 k).2)]
  have hsum : ∑ k : Fin K, (‖mulL2CLM hlo w hw (V.2 k).1‖ ^ 2 + ‖mulL2CLM hlo w hw (V.2 k).2‖ ^ 2) ≤
      Mw ^ 2 * ∑ k : Fin K, (‖(V.2 k).1‖ ^ 2 + ‖(V.2 k).2‖ ^ 2) := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun k _ => hk k
  nlinarith [pi_pos]

/-- Modewise `∂_x` on `TorusGalL2 a K` (matching `torusGalDxCLM`). -/
def torusGalDxL2 {a : ℝ} (K : ℕ) (V : TorusGalL2 a K) : TorusGalL2 a K :=
  (0, fun k => (-(((k.1 + 1 : ℕ) : ℝ)) • (V.2 k).2, (((k.1 + 1 : ℕ) : ℝ)) • (V.2 k).1))

lemma torusGalDxL2_derivModes {a : ℝ} (hlo : 0 < a) (hlt : a < π - a) (K r i j : ℕ)
    (U : TorusGal a K r) :
    torusGalDxL2 K (torusGalDerivModes hlo hlt K r i j U) =
      torusGalDerivModes hlo hlt K r (i + 1) j U := by
  refine Prod.ext ?_ (funext fun k => Prod.ext ?_ ?_)
  · change (0 : L2E a (π - a)) = H1D.derivL2CLM hlo hlt r j (torusGalDxPow a K r (i + 1) U).1
    rw [torusGalDxPow_succ_left, torusGalDxCLM_apply_zero, map_zero]
  · change -(((k.1 + 1 : ℕ) : ℝ)) • H1D.derivL2CLM hlo hlt r j ((torusGalDxPow a K r i U).2 k).2 =
        H1D.derivL2CLM hlo hlt r j ((torusGalDxPow a K r (i + 1) U).2 k).1
    rw [torusGalDxPow_succ_left, torusGalDxCLM_apply_mode, map_smul]
  · change (((k.1 + 1 : ℕ) : ℝ)) • H1D.derivL2CLM hlo hlt r j ((torusGalDxPow a K r i U).2 k).1 =
        H1D.derivL2CLM hlo hlt r j ((torusGalDxPow a K r (i + 1) U).2 k).2
    rw [torusGalDxPow_succ_left, torusGalDxCLM_apply_mode, map_smul]

/-- **Weighted `x`-IBP identity on `torusGalSynthL2`:**
For any `w` continuous on `symE a (π - a)` and any `c` (`PerX 1`, `C^1_x` with derivative `cx`),
`∫ q, w q.2 * c q * (torusGalSynthL2 K V q) * (torusGalSynthL2 K (torusGalDxL2 K V) q) ∂cylMeas
  = -(1/2) ∫ q, w q.2 * cx q * (torusGalSynthL2 K V q)² ∂cylMeas`! -/
theorem torusGalSynthL2_weighted_ibp_x {a : ℝ} (hlo : 0 < a) (K : ℕ)
    {w : ℝ → ℝ} (hw : ContinuousOn w (symE a (π - a)))
    {c cx : ℝ × ℝ → ℝ} (hc_per : PerX 1 c)
    (hc_cont : ContinuousOn c ((univ : Set ℝ) ×ˢ symE a (π - a)))
    (hcx_cont : ContinuousOn cx ((univ : Set ℝ) ×ˢ symE a (π - a)))
    (hcd : ∀ x y, y ∈ symE a (π - a) → HasDerivAt (fun x' => c (x', y)) (cx (x, y)) x)
    (V : TorusGalL2 a K) :
    ∫ q, w q.2 * c q * (torusGalSynthL2 K V : ℝ × ℝ → ℝ) q *
        (torusGalSynthL2 K (torusGalDxL2 K V) : ℝ × ℝ → ℝ) q ∂(cylMeas 1 a (π - a)) =
      -(1 / 2 : ℝ) * ∫ q, w q.2 * cx q * ((torusGalSynthL2 K V : ℝ × ℝ → ℝ) q) ^ 2
        ∂(cylMeas 1 a (π - a)) := by
  have : IsFiniteMeasure (volume.restrict (symE a (π - a))) := isFiniteMeasure_symE hlo
  have hcyl_eq : cylMeas 1 a (π - a) = volume.restrict (Ioc (0 : ℝ) (2 * π * 1) ×ˢ symE a (π - a)) := by
    rw [cylMeas, Measure.prod_restrict, Measure.volume_eq_prod]
  obtain ⟨Mw, hMw⟩ := (isCompact_symE (hi := π - a) hlo).exists_bound_of_continuousOn hw
  obtain ⟨Mc, hMc⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * π * 1) |>.prod (isCompact_symE hlo)).exists_bound_of_continuousOn
    (hc_cont.mono (prod_mono (subset_univ _) subset_rfl))
  obtain ⟨Mcx, hMcx⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * π * 1) |>.prod (isCompact_symE hlo)).exists_bound_of_continuousOn
    (hcx_cont.mono (prod_mono (subset_univ _) subset_rfl))
  let F : ℝ → ℝ → ℝ := fun y x => (V.1 : ℝ → ℝ) y +
    ∑ k : Fin K, (-(Real.cos (((k.1 + 1 : ℕ) : ℝ) * x) * ((V.2 k).1 : ℝ → ℝ) y) +
      Real.sin (((k.1 + 1 : ℕ) : ℝ) * x) * ((V.2 k).2 : ℝ → ℝ) y)
  let Fx : ℝ → ℝ → ℝ := fun y x =>
    ∑ k : Fin K, (((k.1 + 1 : ℕ) : ℝ) * Real.sin (((k.1 + 1 : ℕ) : ℝ) * x) * ((V.2 k).1 : ℝ → ℝ) y +
      ((k.1 + 1 : ℕ) : ℝ) * Real.cos (((k.1 + 1 : ℕ) : ℝ) * x) * ((V.2 k).2 : ℝ → ℝ) y)
  have hV_ae : (torusGalSynthL2 K V : ℝ × ℝ → ℝ) =ᵐ[cylMeas 1 a (π - a)] fun q => F q.2 q.1 :=
    torusGalSynthL2_coeFn K V
  have hVx_ae : (torusGalSynthL2 K (torusGalDxL2 K V) : ℝ × ℝ → ℝ) =ᵐ[cylMeas 1 a (π - a)] fun q => Fx q.2 q.1 := by
    have h0 : ((0 : L2E a (π - a)) : ℝ → ℝ) =ᵐ[volume.restrict (symE a (π - a))] fun _ => 0 :=
      Lp.coeFn_zero ℝ 2 _
    have h0_q : ∀ᵐ q ∂(cylMeas 1 a (π - a)), ((0 : L2E a (π - a)) : ℝ → ℝ) q.2 = 0 :=
      Measure.quasiMeasurePreserving_snd.ae h0
    have hk1_q : ∀ᵐ q ∂(cylMeas 1 a (π - a)), ∀ k : Fin K,
        ((-(((k.1 + 1 : ℕ) : ℝ)) • (V.2 k).2 : L2E a (π - a)) : ℝ → ℝ) q.2 =
          -(((k.1 + 1 : ℕ) : ℝ)) * ((V.2 k).2 : ℝ → ℝ) q.2 :=
      Filter.eventually_all.2 fun k => Measure.quasiMeasurePreserving_snd.ae
        (Lp.coeFn_smul (-(((k.1 + 1 : ℕ) : ℝ))) (V.2 k).2)
    have hk2_q : ∀ᵐ q ∂(cylMeas 1 a (π - a)), ∀ k : Fin K,
        ((((k.1 + 1 : ℕ) : ℝ) • (V.2 k).1 : L2E a (π - a)) : ℝ → ℝ) q.2 =
          (((k.1 + 1 : ℕ) : ℝ)) * ((V.2 k).1 : ℝ → ℝ) q.2 :=
      Filter.eventually_all.2 fun k => Measure.quasiMeasurePreserving_snd.ae
        (Lp.coeFn_smul (((k.1 + 1 : ℕ) : ℝ)) (V.2 k).1)
    filter_upwards [torusGalSynthL2_coeFn K (torusGalDxL2 K V), h0_q, hk1_q, hk2_q] with q hq h0' h1' h2'
    rw [hq]; dsimp only [torusGalDxL2]
    rw [h0', zero_add]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [h1' k, h2' k]; ring
  have hae_cyl : ∀ᵐ q ∂(cylMeas 1 a (π - a)), q ∈ Ioc (0 : ℝ) (2 * π * 1) ×ˢ symE a (π - a) := by
    rw [hcyl_eq]; exact ae_restrict_mem (measurableSet_Ioc.prod (measurableSet_symE hlo))
  have hmem_wc : ∀ {g : ℝ × ℝ → ℝ} {Mg : ℝ}, 0 ≤ Mg →
      ContinuousOn g ((univ : Set ℝ) ×ˢ symE a (π - a)) →
      (∀ q ∈ Icc (0 : ℝ) (2 * π * 1) ×ˢ symE a (π - a), |g q| ≤ Mg) →
      ∀ (X Y : Lp ℝ 2 (cylMeas 1 a (π - a))),
        Integrable (fun q => w q.2 * g q * (X : ℝ × ℝ → ℝ) q * (Y : ℝ × ℝ → ℝ) q) (cylMeas 1 a (π - a)) := by
    intro g Mg hMg hg_cont hg_bd X Y
    have hXY : Integrable (fun q => (X : ℝ × ℝ → ℝ) q * (Y : ℝ × ℝ → ℝ) q) (cylMeas 1 a (π - a)) :=
      (Lp.memLp X).integrable_mul (Lp.memLp Y)
    have hwg_m : AEStronglyMeasurable (fun q : ℝ × ℝ => w q.2 * g q) (cylMeas 1 a (π - a)) := by
      rw [hcyl_eq]
      exact ((hw.comp continuousOn_snd fun _ (h : _ ∈ Ioc (0 : ℝ) (2 * π * 1) ×ˢ symE a (π - a)) => h.2).mul
        (hg_cont.mono (prod_mono (subset_univ _) subset_rfl))).aestronglyMeasurable
        (measurableSet_Ioc.prod (measurableSet_symE hlo))
    refine (hXY.norm.const_mul (max Mw 0 * Mg)).mono'
      ((hwg_m.mul hXY.aestronglyMeasurable).congr (Eventually.of_forall fun q => by
        change (w q.2 * g q) * ((X : ℝ × ℝ → ℝ) q * (Y : ℝ × ℝ → ℝ) q) = _; ring)) ?_
    filter_upwards [hae_cyl] with q hq
    rw [Real.norm_eq_abs, Real.norm_eq_abs, show w q.2 * g q * (X : ℝ × ℝ → ℝ) q * (Y : ℝ × ℝ → ℝ) q =
      (w q.2 * g q) * ((X : ℝ × ℝ → ℝ) q * (Y : ℝ × ℝ → ℝ) q) by ring, abs_mul, abs_mul]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    exact mul_le_mul ((hMw q.2 hq.2).trans (le_max_left _ _)) (hg_bd q ⟨Ioc_subset_Icc_self hq.1, hq.2⟩)
      (abs_nonneg _) (le_max_right _ _)
  have hL_int0 := hmem_wc (le_max_right Mc 0) hc_cont (fun q hq => (hMc q hq).trans (le_max_left _ _))
    (torusGalSynthL2 K V) (torusGalSynthL2 K (torusGalDxL2 K V))
  have hR_int0 := hmem_wc (le_max_right Mcx 0) hcx_cont (fun q hq => (hMcx q hq).trans (le_max_left _ _))
    (torusGalSynthL2 K V) (torusGalSynthL2 K V)
  have hL_int : Integrable (fun q : ℝ × ℝ => w q.2 * c q * F q.2 q.1 * Fx q.2 q.1) (cylMeas 1 a (π - a)) :=
    hL_int0.congr (by filter_upwards [hV_ae, hVx_ae] with q h1 h2; rw [h1, h2])
  have hR_int : Integrable (fun q : ℝ × ℝ => w q.2 * cx q * F q.2 q.1 ^ 2) (cylMeas 1 a (π - a)) :=
    hR_int0.congr (by filter_upwards [hV_ae] with q h1; rw [h1, sq]; ring)
  have hL_congr : (∫ q, w q.2 * c q * (torusGalSynthL2 K V : ℝ × ℝ → ℝ) q *
        (torusGalSynthL2 K (torusGalDxL2 K V) : ℝ × ℝ → ℝ) q ∂(cylMeas 1 a (π - a))) =
      ∫ q, w q.2 * c q * F q.2 q.1 * Fx q.2 q.1 ∂(cylMeas 1 a (π - a)) :=
    integral_congr_ae (by filter_upwards [hV_ae, hVx_ae] with q h1 h2; rw [h1, h2])
  have hR_congr : (∫ q, w q.2 * cx q * ((torusGalSynthL2 K V : ℝ × ℝ → ℝ) q) ^ 2 ∂(cylMeas 1 a (π - a))) =
      ∫ q, w q.2 * cx q * F q.2 q.1 ^ 2 ∂(cylMeas 1 a (π - a)) :=
    integral_congr_ae (by filter_upwards [hV_ae] with q h1; rw [h1])
  rw [hL_congr, hR_congr]
  change (∫ q, w q.2 * c q * F q.2 q.1 * Fx q.2 q.1
      ∂((volume.restrict (Ioc (0 : ℝ) (2 * π * 1))).prod (volume.restrict (symE a (π - a))))) =
    -(1 / 2 : ℝ) * ∫ q, w q.2 * cx q * F q.2 q.1 ^ 2
      ∂((volume.restrict (Ioc (0 : ℝ) (2 * π * 1))).prod (volume.restrict (symE a (π - a))))
  rw [integral_prod_symm _ hL_int, integral_prod_symm _ hR_int, ← integral_const_mul]
  refine setIntegral_congr_fun (measurableSet_symE hlo) fun y hy => ?_
  rw [← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * π * 1),
    ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * π * 1)]
  have hF_deriv : ∀ x : ℝ, HasDerivAt (fun t => F y t) (Fx y x) x := fun x => by
    have hk_d : ∀ k : Fin K, HasDerivAt
        (fun t => -(Real.cos (((k.1 + 1 : ℕ) : ℝ) * t) * ((V.2 k).1 : ℝ → ℝ) y) +
          Real.sin (((k.1 + 1 : ℕ) : ℝ) * t) * ((V.2 k).2 : ℝ → ℝ) y)
        (((k.1 + 1 : ℕ) : ℝ) * Real.sin (((k.1 + 1 : ℕ) : ℝ) * x) * ((V.2 k).1 : ℝ → ℝ) y +
          ((k.1 + 1 : ℕ) : ℝ) * Real.cos (((k.1 + 1 : ℕ) : ℝ) * x) * ((V.2 k).2 : ℝ → ℝ) y) x := fun k => by
      set n : ℝ := ((k.1 + 1 : ℕ) : ℝ)
      have hc : HasDerivAt (fun t => Real.cos (n * t)) (-Real.sin (n * x) * n) x := by
        simpa [Function.comp_def, mul_one] using (Real.hasDerivAt_cos (n * x)).comp x ((hasDerivAt_id x).const_mul n)
      have hs : HasDerivAt (fun t => Real.sin (n * t)) (Real.cos (n * x) * n) x := by
        simpa [Function.comp_def, mul_one] using (Real.hasDerivAt_sin (n * x)).comp x ((hasDerivAt_id x).const_mul n)
      have h := ((hc.mul_const (((V.2 k).1 : ℝ → ℝ) y)).neg).add (hs.mul_const (((V.2 k).2 : ℝ → ℝ) y))
      convert h using 1; ring
    have hsum : HasDerivAt (fun t => (V.1 : ℝ → ℝ) y + ∑ k : Fin K,
        (-(Real.cos (((k.1 + 1 : ℕ) : ℝ) * t) * ((V.2 k).1 : ℝ → ℝ) y) +
          Real.sin (((k.1 + 1 : ℕ) : ℝ) * t) * ((V.2 k).2 : ℝ → ℝ) y))
        (0 + ∑ k : Fin K,
          (((k.1 + 1 : ℕ) : ℝ) * Real.sin (((k.1 + 1 : ℕ) : ℝ) * x) * ((V.2 k).1 : ℝ → ℝ) y +
            ((k.1 + 1 : ℕ) : ℝ) * Real.cos (((k.1 + 1 : ℕ) : ℝ) * x) * ((V.2 k).2 : ℝ → ℝ) y)) x :=
      (hasDerivAt_const x ((V.1 : ℝ → ℝ) y)).add (HasDerivAt.fun_sum (u := Finset.univ) fun k _ => hk_d k)
    rw [zero_add] at hsum; exact hsum
  have hF_cont : Continuous (fun t => F y t) := continuous_iff_continuousAt.2 fun x => (hF_deriv x).continuousAt
  have hFx_cont : Continuous (fun t => Fx y t) :=
    cont_sum_tg Finset.univ fun k _ =>
      ((continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))).mul continuous_const).add
      ((continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).mul continuous_const)
  have hF_per : F y (2 * π * 1) = F y 0 := by
    dsimp only [F]; apply congrArg ((V.1 : ℝ → ℝ) y + ·)
    refine Finset.sum_congr rfl fun k _ => ?_
    have h1 : ((k.1 + 1 : ℕ) : ℝ) * (2 * π * 1) = 0 + ((k.1 + 1 : ℕ) : ℝ) * (2 * π) := by ring
    rw [h1, Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi, mul_zero]
  have hG_deriv : ∀ x ∈ uIcc (0 : ℝ) (2 * π * 1),
      HasDerivAt (fun t => (1 / 2 : ℝ) * (w y * c (t, y) * F y t ^ 2))
        (w y * c (x, y) * F y x * Fx y x + (1 / 2 : ℝ) * (w y * cx (x, y) * F y x ^ 2)) x := fun x _ => by
    have h1 : HasDerivAt (fun t => w y * c (t, y)) (w y * cx (x, y)) x := (hcd x y hy).const_mul (w y)
    have h2 : HasDerivAt (fun t => F y t ^ 2) (2 * F y x * Fx y x) x := by
      have := (hF_deriv x).pow 2; convert this using 1; ring
    have h3 := (h1.mul h2).const_mul (1 / 2 : ℝ)
    convert h3 using 1; ring
  have hi1 : IntervalIntegrable (fun x => w y * c (x, y) * F y x * Fx y x) volume 0 (2 * π * 1) :=
    ((((hc_cont.comp (continuousOn_id.prodMk continuousOn_const) fun _ _ => ⟨trivial, hy⟩).const_mul (w y)).mul
      hF_cont.continuousOn).mul hFx_cont.continuousOn).intervalIntegrable
  have hi2 : IntervalIntegrable (fun x => (1 / 2 : ℝ) * (w y * cx (x, y) * F y x ^ 2)) volume 0 (2 * π * 1) :=
    ((((hcx_cont.comp (continuousOn_id.prodMk continuousOn_const) fun _ _ => ⟨trivial, hy⟩).const_mul (w y)).mul
      (hF_cont.pow 2).continuousOn).const_mul (1 / 2 : ℝ)).intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hG_deriv (hi1.add hi2)
  have hc_per_y : c (2 * π * 1, y) = c (0, y) := by
    have h := hc_per (0, y); simpa only [zero_add] using h
  rw [hc_per_y, hF_per, sub_self, intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul] at hftc
  linarith

/-- **Smooth transport weak split (`1 ≤ r`, `i + j ≤ r`):**
Decomposes weak `(i, j)`-derivative of `-(csm * ∂_x (torusGalSynth U))` into `-csm * ∂_x (∂^{i,j} f) + W_comm`,
with `‖W_comm‖ ≤ 2^r * ε * √(torusGalNormSqJ r j U)` — and if `csm` is independent of `x`, `W_comm = 0` when `j = 0`
and `‖W_comm‖ ≤ 2^r * ε * √(torusGalNormSqJ r (j - 1) U)` when `1 ≤ j`! -/
theorem torusGalTransport_smooth_weak_split {a : ℝ} (hlo : 0 < a) (hlt : a < π - a)
    {K r : ℕ} (hr : 1 ≤ r) {ε : ℝ} (hε : 0 ≤ ε)
    {csm : ℝ × ℝ → ℝ} (hcsm_per : PerX 1 csm)
    (hcsm_cd : ContDiffOn ℝ (r : ℕ) csm ((univ : Set ℝ) ×ˢ symE a (π - a)))
    (hcsm_bd : ∀ k ≤ r, ∀ q ∈ (univ : Set ℝ) ×ˢ symE a (π - a),
      ‖iteratedFDerivWithin ℝ k csm ((univ : Set ℝ) ×ˢ symE a (π - a)) q‖ ≤ ε)
    (U : TorusGal a K r) {i j : ℕ} (hij : i + j ≤ r) :
    ∃ (W_T W_comm : Lp ℝ 2 (cylMeas 1 a (π - a))),
      HasWeakDxy 1 a (π - a) i j
        (fun q => -(csm q * deriv (fun x => torusGalSynth a K r U (x, q.2)) q.1)) W_T ∧
      ((W_T : ℝ × ℝ → ℝ) =ᵐ[cylMeas 1 a (π - a)] fun q =>
        -(csm q * (torusGalSynthL2 K (torusGalDerivModes hlo hlt K r (i + 1) j U) : ℝ × ℝ → ℝ) q) +
          (W_comm : ℝ × ℝ → ℝ) q) ∧
      ‖W_comm‖ ≤ (2 : ℝ) ^ (i + j) * ε * √(torusGalNormSqJ hlo hlt K r r j U) ∧
      ((∀ x y, y ∈ symE a (π - a) → csm (x, y) = csm (0, y)) →
        (j = 0 → W_comm = 0) ∧
        (1 ≤ j → ‖W_comm‖ ≤ (2 : ℝ) ^ (i + j) * ε * √(torusGalNormSqJ hlo hlt K r r (j - 1) U))) := by
  have hmeas_eq : cylMeas 1 a (π - a) = volume.restrict (Ioc (0 : ℝ) (2 * π * 1) ×ˢ symE a (π - a)) := by
    rw [cylMeas, Measure.prod_restrict, Measure.volume_eq_prod]
  set fx : ℝ × ℝ → ℝ := torusGalSynth a K r (torusGalDxCLM a K r U)
  have hdx_eq : ∀ q, deriv (fun x => torusGalSynth a K r U (x, q.2)) q.1 = fx q :=
    dx_torusGalSynth hlo K hr U
  have hfx_cont : ContinuousOn fx ((univ : Set ℝ) ×ˢ symE a (π - a)) :=
    torusGalSynth_continuousOn hlo hlt K hr (torusGalDxCLM a K r U)
  have hfx_int : IntegrableOn fx (Ioc (0 : ℝ) (2 * π * 1) ×ˢ symE a (π - a)) volume :=
    ((hfx_cont.mono (prod_mono (subset_univ _) subset_rfl)).integrableOn_compact
      (isCompact_Icc (a := (0 : ℝ)) (b := 2 * π * 1) |>.prod (isCompact_symE hlo))).mono_set
      (prod_mono Ioc_subset_Icc_self subset_rfl)
  have hfx_hm : HmLeRaw 1 a (π - a) r fx (√(torusGalNormSq hlo hlt K r r (torusGalDxCLM a K r U))) :=
    torusGalSynth_hmLeJRaw hlo hlt hr (by rw [min_self]) (torusGalDxCLM a K r U)
  have hsm_hm := hmLeRaw_mul_cm (N := (1 : ℝ)) le_rfl hlo hlt hε (Real.sqrt_nonneg _)
    hcsm_per hcsm_cd hcsm_bd hfx_int hfx_hm
  have hsm_int : IntegrableOn (fun q => csm q * fx q) (Ioc (0 : ℝ) (2 * π * 1) ×ˢ symE a (π - a)) volume := by
    show Integrable _ (volume.restrict _); rw [← hmeas_eq]; exact hsm_hm.1
  obtain ⟨W_sm, _, hW_sm⟩ := exists_hasWeakDxy_of_weakL2Raw hlo (by positivity) hsm_int
    (weakL2Raw_le_of_hmLeRaw (by positivity) hij hsm_hm)
  let wf : ℕ → ℕ → Lp ℝ 2 (cylMeas 1 a (π - a)) := fun a' b' =>
    torusGalSynthL2 K (torusGalDerivModes hlo hlt K r (a' + 1) b' U)
  have hwf_weak : ∀ a' ≤ i, ∀ b' ≤ j, HasWeakDxy 1 a (π - a) a' b' fx (wf a' b') := fun a' _ b' hb' => by
    have hpow : torusGalDerivModes hlo hlt K r (a' + 1) b' U =
        torusGalDerivModes hlo hlt K r a' b' (torusGalDxCLM a K r U) :=
      Prod.ext rfl (funext fun _ => Prod.ext rfl rfl)
    dsimp only [wf]; rw [hpow]
    exact torusGalSynth_hasWeakDxy hlo hlt hr (torusGalDxCLM a K r U) (by omega)
  have hcsm_wf_lp : MemLp (fun q => csm q * (wf i j : ℝ × ℝ → ℝ) q) 2 (cylMeas 1 a (π - a)) := by
    obtain ⟨Mg, hMg⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * π * 1) |>.prod (isCompact_symE hlo)).exists_bound_of_continuousOn
      (hcsm_cd.continuousOn.mono (prod_mono (subset_univ _) subset_rfl))
    have hg_m : AEStronglyMeasurable csm (cylMeas 1 a (π - a)) := by
      rw [hmeas_eq]
      exact (hcsm_cd.continuousOn.mono (prod_mono (subset_univ _) subset_rfl)).aestronglyMeasurable
        (measurableSet_Ioc.prod (measurableSet_symE hlo))
    refine ((Lp.memLp (wf i j)).norm.const_mul (max Mg 0)).mono' (hg_m.mul (Lp.aestronglyMeasurable (wf i j))) ?_
    have hae : ∀ᵐ q ∂(cylMeas 1 a (π - a)), q ∈ Ioc (0 : ℝ) (2 * π * 1) ×ˢ symE a (π - a) := by
      rw [hmeas_eq]; exact ae_restrict_mem (measurableSet_Ioc.prod (measurableSet_symE hlo))
    filter_upwards [hae] with q hq
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right ((hMg q ⟨Ioc_subset_Icc_self hq.1, hq.2⟩).trans (le_max_left Mg 0)) (norm_nonneg _)
  set gwf_sm : Lp ℝ 2 (cylMeas 1 a (π - a)) := hcsm_wf_lp.toLp _
  have hwg_sm_ex : ∀ a' b' : ℕ, ∃ w : Lp ℝ 2 (cylMeas 1 a (π - a)),
      (a' + b' ≤ r → HasWeakDxy 1 a (π - a) a' b' csm w ∧
        (w : ℝ × ℝ → ℝ) =ᵐ[cylMeas 1 a (π - a)] dxyWithinRaw a (π - a) a' b' csm) := fun a' b' => by
    by_cases hab : a' + b' ≤ r
    · obtain ⟨hmem, hw⟩ := hasWeakDxy_of_contDiffOn zero_lt_one hlo hlt hcsm_per a' b'
        (hcsm_cd.of_le (by exact_mod_cast hab))
      exact ⟨hmem.toLp _, fun _ => ⟨hw, hmem.coeFn_toLp⟩⟩
    · exact ⟨0, fun h => (hab h).elim⟩
  choose wg_sm hwg_sm using hwg_sm_ex
  have hnorm_wf : ∀ a' b', (a' + 1) + b' ≤ r → ∀ J, b' ≤ J →
      ‖wf a' b'‖ ≤ √(torusGalNormSqJ hlo hlt K r r J U) := fun a' b' hab J hbJ => by
    have hsq : ‖wf a' b'‖ ^ 2 ≤ torusGalNormSqJ hlo hlt K r r J U := by
      dsimp only [wf]; rw [← torusGalDerivSq_eq_norm_sq]
      exact torusGalDerivSq_le_normSqJ hlo hlt K r r J (a' + 1) b' hab hbJ U
    rw [← Real.sqrt_sq (norm_nonneg _)]
    exact Real.sqrt_le_sqrt hsq
  have hcomm_bd : ‖W_sm - gwf_sm‖ ≤ (2 : ℝ) ^ (i + j) * ε * √(torusGalNormSqJ hlo hlt K r r j U) := by
    have hle := norm_sub_mul_of_hasWeakDxy_leibniz (N := (1 : ℝ)) le_rfl hlo hlt hcsm_per hcsm_cd.continuousOn hfx_int
      wg_sm wf (fun a' ha' b' hb' => (hwg_sm a' b' (by omega)).1) hwf_weak hW_sm hcsm_wf_lp.coeFn_toLp
      (fun _ _ => ε * √(torusGalNormSqJ hlo hlt K r r j U)) (fun _ _ _ _ => by positivity)
      (fun a' ha' b' hb' hne => by
        left
        have hab_le : a' + b' ≤ r := by omega
        refine ⟨dxyWithinRaw a (π - a) a' b' csm, dxyWithinRaw_perX hcsm_per,
          continuousOn_dxyWithinRaw hlo hlt (hcsm_cd.of_le (by exact_mod_cast hab_le)),
          (hwg_sm a' b' hab_le).2, ε, hε,
          fun q hq => (abs_dxyWithinRaw_le_norm_iteratedFDerivWithin a (π - a) a' b' csm q).trans
            (hcsm_bd (a' + b') hab_le q hq), ?_⟩
        exact mul_le_mul_of_nonneg_left (hnorm_wf (i - a') (j - b') (by omega) j (by omega)) hε)
    refine hle.trans ?_
    calc ∑ a' ∈ Finset.range (i + 1), ∑ b' ∈ Finset.range (j + 1),
          (if a' = 0 ∧ b' = 0 then 0 else (i.choose a' * j.choose b' : ℝ) * (ε * √(torusGalNormSqJ hlo hlt K r r j U)))
        ≤ ∑ a' ∈ Finset.range (i + 1), ∑ b' ∈ Finset.range (j + 1),
            (i.choose a' * j.choose b' : ℝ) * (ε * √(torusGalNormSqJ hlo hlt K r r j U)) :=
          Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => by split_ifs <;> [positivity; exact le_rfl]
      _ = (2 : ℝ) ^ (i + j) * ε * √(torusGalNormSqJ hlo hlt K r r j U) := by
          have h1 : ∀ a', (∑ b' ∈ Finset.range (j + 1),
              (i.choose a' * j.choose b' : ℝ) * (ε * √(torusGalNormSqJ hlo hlt K r r j U))) =
              (∑ b' ∈ Finset.range (j + 1), (i.choose a' * j.choose b' : ℝ)) * (ε * √(torusGalNormSqJ hlo hlt K r r j U)) :=
            fun _ => (Finset.sum_mul _ _ _).symm
          simp_rw [h1, ← Finset.sum_mul, sum_choose_prod_tg i j]; ring
  refine ⟨-W_sm, -(W_sm - gwf_sm), ?_, ?_, by rw [norm_neg]; exact hcomm_bd, ?_⟩
  · intro ψ hψ
    have hfun : (fun q => -(csm q * deriv (fun x => torusGalSynth a K r U (x, q.2)) q.1) * dxyRaw i j ψ q) =
        fun q => -((csm q * fx q) * dxyRaw i j ψ q) := funext fun q => by rw [hdx_eq q]; ring
    rw [hfun, integral_neg, hW_sm ψ hψ]
    have hR : (∫ q, ((-W_sm : Lp ℝ 2 _) : ℝ × ℝ → ℝ) q * ψ q ∂(cylMeas 1 a (π - a))) =
        -(∫ q, (W_sm : ℝ × ℝ → ℝ) q * ψ q ∂(cylMeas 1 a (π - a))) := by
      rw [← integral_neg]; refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_neg W_sm] with q hq; rw [hq, Pi.neg_apply]; ring
    rw [hR]; ring
  · filter_upwards [Lp.coeFn_neg W_sm, Lp.coeFn_neg (W_sm - gwf_sm), Lp.coeFn_sub W_sm gwf_sm, hcsm_wf_lp.coeFn_toLp]
      with q h1 h2 h3 h4
    rw [h1, h2, Pi.neg_apply, Pi.neg_apply, h3, Pi.sub_apply, h4]; ring
  · intro hindep
    -- If `csm(x, y) = csm(0, y)` on `univ ×ˢ symE`, then `dxyWithinRaw a' b' csm = 0` for all `1 ≤ a'`!
    have hdxy_zero : ∀ a' b', 1 ≤ a' → a' + b' ≤ r →
        ∀ q ∈ (univ : Set ℝ) ×ˢ symE a (π - a), dxyWithinRaw a (π - a) a' b' csm q = 0 := by
      intro a' b' ha' hab q hq
      have hweak_zero : HasWeakDxy 1 a (π - a) a' b' csm (0 : Lp ℝ 2 (cylMeas 1 a (π - a))) := fun ψ hψ => by
        have hR0 : ∫ q, ((0 : Lp ℝ 2 (cylMeas 1 a (π - a))) : ℝ × ℝ → ℝ) q * ψ q ∂(cylMeas 1 a (π - a)) = 0 := by
          refine integral_eq_zero_of_ae ?_
          filter_upwards [Lp.coeFn_zero ℝ 2 (cylMeas 1 a (π - a))] with p hp
          change ((0 : Lp ℝ 2 (cylMeas 1 a (π - a))) : ℝ × ℝ → ℝ) p * ψ p = 0
          rw [hp, Pi.zero_apply, zero_mul]
        rw [hR0, mul_zero]
        have hL_int : Integrable (fun p : ℝ × ℝ => csm p * dxyRaw a' b' ψ p) (cylMeas 1 a (π - a)) := by
          rw [hmeas_eq]
          exact ((hcsm_cd.continuousOn.mul (contDiff_dxyRaw a' b' hψ.1).continuous.continuousOn).mono
            (prod_mono (subset_univ _) subset_rfl) |>.integrableOn_compact
            (isCompact_Icc (a := (0 : ℝ)) (b := 2 * π * 1) |>.prod (isCompact_symE hlo))).mono_set
            (prod_mono Ioc_subset_Icc_self subset_rfl)
        change ∫ p, csm p * dxyRaw a' b' ψ p
            ∂((volume.restrict (Ioc (0 : ℝ) (2 * π * 1))).prod (volume.restrict (symE a (π - a)))) = 0
        rw [integral_prod_symm _ hL_int]
        refine setIntegral_eq_zero_of_forall_eq_zero fun y hy => ?_
        rw [← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * π * 1)]
        have heq_y : (fun x => csm (x, y) * dxyRaw a' b' ψ (x, y)) =
            fun x => csm (0, y) * deriv (fun t => dxyRaw (a' - 1) b' ψ (t, y)) x := funext fun x => by
          rw [hindep x y hy]
          have ha'_eq : a' = (a' - 1) + 1 := by omega
          conv_lhs => rw [ha'_eq]
          rw [dxyRaw_eq_deriv_x (a' - 1) b' hψ.1]
        rw [heq_y, intervalIntegral.integral_const_mul]
        have hhd : ∀ x ∈ uIcc (0 : ℝ) (2 * π * 1),
            HasDerivAt (fun t => dxyRaw (a' - 1) b' ψ (t, y)) (deriv (fun t => dxyRaw (a' - 1) b' ψ (t, y)) x) x :=
          fun x _ => (((contDiff_dxyRaw (a' - 1) b' hψ.1).comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) x).hasDerivAt
        have hcont_d : Continuous (fun x => deriv (fun t => dxyRaw (a' - 1) b' ψ (t, y)) x) := by
          have : (fun x => deriv (fun t => dxyRaw (a' - 1) b' ψ (t, y)) x) = fun x => dxyRaw ((a' - 1) + 1) b' ψ (x, y) :=
            funext fun x => (dxyRaw_eq_deriv_x (a' - 1) b' hψ.1 (x, y)).symm
          rw [this]; exact (contDiff_dxyRaw _ _ hψ.1).continuous.comp (continuous_id.prodMk continuous_const)
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hhd (hcont_d.intervalIntegrable _ _)]
        have hper := (isCylTest_dxyRaw (a' - 1) b' hψ).2.1 (0, y)
        simp only [zero_add] at hper; rw [hper, sub_self, mul_zero]
      have huniq : wg_sm a' b' = 0 := hasWeakDxy_unique zero_lt_one hlo hlt (hwg_sm a' b' hab).1 hweak_zero
      have hae0 : (dxyWithinRaw a (π - a) a' b' csm) =ᵐ[cylMeas 1 a (π - a)] fun _ => 0 := by
        filter_upwards [(hwg_sm a' b' hab).2, Lp.coeFn_zero ℝ 2 (cylMeas 1 a (π - a))] with p hp h0
        rw [← hp, huniq, h0, Pi.zero_apply]
      -- From `dxyWithinRaw =ᵐ 0` on `Ioc 0 (2π) ×ˢ symE`, continuity + `PerX 1` gives `= 0` everywhere on `univ ×ˢ symE`!
      have hcont_d := continuousOn_dxyWithinRaw hlo hlt (hcsm_cd.of_le (by exact_mod_cast hab))
      have hper_d : PerX 1 (dxyWithinRaw a (π - a) a' b' csm) := dxyWithinRaw_perX hcsm_per
      -- Translate `q.1` into `Ioo 0 (2π)` or `Icc 0 (2π)`: since `dxyWithinRaw` is continuous on `univ ×ˢ symE`,
      -- if `dxyWithinRaw q ≠ 0` then it is nonzero on an open rectangle intersecting `Ioc 0 (2π) ×ˢ (Ioo (-(π-a)) (-a) ∪ Ioo a (π-a))`, contradiction!
      by_contra hnz
      have hpos : 0 < |dxyWithinRaw a (π - a) a' b' csm q| := abs_pos.2 hnz
      -- Shift `q.1` by `2π * ⌊q.1 / (2π)⌋` into `[0, 2π)`:
      let k : ℤ := ⌊q.1 / (2 * π)⌋
      let x₀ : ℝ := q.1 - (k : ℝ) * (2 * π)
      have hx₀_mem : x₀ ∈ Ico (0 : ℝ) (2 * π) := by
        have h1 : (k : ℝ) ≤ q.1 / (2 * π) := Int.floor_le _
        have h2 : q.1 / (2 * π) < (k : ℝ) + 1 := Int.lt_floor_add_one _
        exact ⟨by nlinarith [pi_pos, div_mul_cancel₀ q.1 Real.two_pi_pos.ne'],
               by nlinarith [pi_pos, div_mul_cancel₀ q.1 Real.two_pi_pos.ne']⟩
      have hper_int : ∀ m : ℤ, dxyWithinRaw a (π - a) a' b' csm (q.1 + (m : ℝ) * (2 * π), q.2) =
          dxyWithinRaw a (π - a) a' b' csm q := fun m => by
        have hp : Function.Periodic (fun t => dxyWithinRaw a (π - a) a' b' csm (t, q.2)) (2 * π) := fun t => by
          have := hper_d (t, q.2); simpa only [mul_one] using this
        simpa [mul_comm] using hp.int_mul m q.1
      have hval_x₀ : dxyWithinRaw a (π - a) a' b' csm (x₀, q.2) = dxyWithinRaw a (π - a) a' b' csm q := by
        have := hper_int (-k)
        simpa [x₀, sub_eq_add_neg] using this
      have hcont_at := hcont_d (x₀, q.2) ⟨trivial, hq.2⟩
      rw [Metric.continuousWithinAt_iff] at hcont_at
      obtain ⟨δ, hδ_pos, hδ⟩ := hcont_at (|dxyWithinRaw a (π - a) a' b' csm q| / 2) (by linarith)
      let δ' : ℝ := min (δ / 4) (min ((2 * π - x₀) / 4) (((π - a) - a) / 4))
      have hδ'_pos : 0 < δ' := lt_min (by linarith) (lt_min (by linarith [hx₀_mem.2]) (by linarith))
      -- Choose a small box inside `Ioc 0 (2π) ×ˢ symE` within distance `< δ` of `(x₀, q.2)`:
      have hE_u : symE a (π - a) = Icc (-(π - a)) (-a) ∪ Icc a (π - a) := symE_eq_union hlo
      have hbox_ex : ∃ (y₁ y₂ : ℝ), y₁ < y₂ ∧ Ioo y₁ y₂ ⊆ symE a (π - a) ∧ ∀ y ∈ Ioo y₁ y₂, |y - q.2| < δ / 2 := by
        have hq2 := hq.2; rw [hE_u] at hq2
        rcases hq2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · by_cases hm : q.2 ≤ (-(π - a) + -a) / 2
          · refine ⟨q.2, q.2 + δ', by linarith, fun y hy => ?_, fun y hy => ?_⟩
            · rw [hE_u]; left; exact ⟨by linarith [hy.1], by have : δ' ≤ ((π - a) - a) / 4 := (min_le_right _ _).trans (min_le_right _ _); linarith [hy.2]⟩
            · rw [abs_lt]; have : δ' ≤ δ / 4 := min_le_left _ _; exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
          · refine ⟨q.2 - δ', q.2, by linarith, fun y hy => ?_, fun y hy => ?_⟩
            · rw [hE_u]; left; exact ⟨by have : δ' ≤ ((π - a) - a) / 4 := (min_le_right _ _).trans (min_le_right _ _); linarith [hy.1], by linarith [hy.2]⟩
            · rw [abs_lt]; have : δ' ≤ δ / 4 := min_le_left _ _; exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
        · by_cases hm : q.2 ≤ (a + (π - a)) / 2
          · refine ⟨q.2, q.2 + δ', by linarith, fun y hy => ?_, fun y hy => ?_⟩
            · rw [hE_u]; right; exact ⟨by linarith [hy.1], by have : δ' ≤ ((π - a) - a) / 4 := (min_le_right _ _).trans (min_le_right _ _); linarith [hy.2]⟩
            · rw [abs_lt]; have : δ' ≤ δ / 4 := min_le_left _ _; exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
          · refine ⟨q.2 - δ', q.2, by linarith, fun y hy => ?_, fun y hy => ?_⟩
            · rw [hE_u]; right; exact ⟨by have : δ' ≤ ((π - a) - a) / 4 := (min_le_right _ _).trans (min_le_right _ _); linarith [hy.1], by linarith [hy.2]⟩
            · rw [abs_lt]; have : δ' ≤ δ / 4 := min_le_left _ _; exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
      obtain ⟨y₁, y₂, hy₁₂, hy_sub, hy_close⟩ := hbox_ex
      let B : Set (ℝ × ℝ) := Ioo x₀ (x₀ + δ') ×ˢ Ioo y₁ y₂
      have hB_sub : B ⊆ Ioc (0 : ℝ) (2 * π * 1) ×ˢ symE a (π - a) := fun p hp => by
        have hδx : δ' ≤ (2 * π - x₀) / 4 := (min_le_right _ _).trans (min_le_left _ _)
        exact ⟨⟨by linarith [hp.1.1, hx₀_mem.1], by linarith [hp.1.2, hδx]⟩, hy_sub hp.2⟩
      have hB_pos : 0 < cylMeas 1 a (π - a) B := by
        rw [hmeas_eq, Measure.restrict_apply (measurableSet_Ioo.prod measurableSet_Ioo),
          inter_eq_left.2 hB_sub, Measure.volume_eq_prod, Measure.prod_prod,
          Real.volume_Ioo, Real.volume_Ioo]
        exact ENNReal.mul_pos (ENNReal.ofReal_pos.2 (by linarith)).ne' (ENNReal.ofReal_pos.2 (sub_pos.2 hy₁₂)).ne'
      have hB_nonempty : (B ∩ {p | dxyWithinRaw a (π - a) a' b' csm p = 0}).Nonempty := by
        by_contra hemp
        rw [Set.not_nonempty_iff_eq_empty] at hemp
        have hsub0 : B ⊆ {p | dxyWithinRaw a (π - a) a' b' csm p ≠ 0} := fun p hp h0 => by
          have : p ∈ (∅ : Set (ℝ × ℝ)) := hemp ▸ ⟨hp, h0⟩; exact this
        have hle0 : cylMeas 1 a (π - a) B ≤ 0 :=
          (measure_mono hsub0).trans (le_of_eq (ae_iff.1 hae0))
        exact hB_pos.not_ge hle0
      obtain ⟨p, hpB, hp0⟩ := hB_nonempty
      have hdist : dist p (x₀, q.2) < δ := by
        rw [Prod.dist_eq, max_lt_iff]
        have hδx : δ' ≤ δ / 4 := min_le_left _ _
        refine ⟨?_, ?_⟩
        · rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hpB.1.1], by linarith [hpB.1.2, hδx]⟩
        · rw [Real.dist_eq]; exact (hy_close p.2 hpB.2).trans (by linarith)
      have hfar := hδ ⟨trivial, hy_sub hpB.2⟩ hdist
      rw [Real.dist_eq, hp0, hval_x₀, zero_sub, abs_neg] at hfar
      linarith
    constructor
    · intro hj0
      subst hj0
      have hle0 := norm_sub_mul_of_hasWeakDxy_leibniz (N := (1 : ℝ)) le_rfl hlo hlt hcsm_per hcsm_cd.continuousOn hfx_int
        wg_sm wf (fun a' ha' b' hb' => (hwg_sm a' b' (by omega)).1) hwf_weak hW_sm hcsm_wf_lp.coeFn_toLp
        (fun _ _ => 0) (fun _ _ _ _ => le_rfl)
        (fun a' ha' b' hb' hne => by
          left
          have hb0 : b' = 0 := by omega
          have ha1 : 1 ≤ a' := by omega
          have hab_le : a' + b' ≤ r := by omega
          refine ⟨dxyWithinRaw a (π - a) a' b' csm, dxyWithinRaw_perX hcsm_per,
            continuousOn_dxyWithinRaw hlo hlt (hcsm_cd.of_le (by exact_mod_cast hab_le)),
            (hwg_sm a' b' hab_le).2, 0, le_rfl,
            fun q hq => by rw [hdxy_zero a' b' ha1 hab_le q hq, abs_zero], by simp⟩)
      have hnorm0 : ‖W_sm - gwf_sm‖ ≤ 0 := by simpa using hle0
      have heq0 : W_sm - gwf_sm = 0 := norm_le_zero_iff.1 hnorm0
      rw [heq0, neg_zero]
    · intro hj1
      have hle1 := norm_sub_mul_of_hasWeakDxy_leibniz (N := (1 : ℝ)) le_rfl hlo hlt hcsm_per hcsm_cd.continuousOn hfx_int
        wg_sm wf (fun a' ha' b' hb' => (hwg_sm a' b' (by omega)).1) hwf_weak hW_sm hcsm_wf_lp.coeFn_toLp
        (fun _ _ => ε * √(torusGalNormSqJ hlo hlt K r r (j - 1) U)) (fun _ _ _ _ => by positivity)
        (fun a' ha' b' hb' hne => by
          left
          have hab_le : a' + b' ≤ r := by omega
          by_cases ha0 : a' = 0
          · have hb1 : 1 ≤ b' := by omega
            refine ⟨dxyWithinRaw a (π - a) a' b' csm, dxyWithinRaw_perX hcsm_per,
              continuousOn_dxyWithinRaw hlo hlt (hcsm_cd.of_le (by exact_mod_cast hab_le)),
              (hwg_sm a' b' hab_le).2, ε, hε,
              fun q hq => (abs_dxyWithinRaw_le_norm_iteratedFDerivWithin a (π - a) a' b' csm q).trans
                (hcsm_bd (a' + b') hab_le q hq), ?_⟩
            exact mul_le_mul_of_nonneg_left (hnorm_wf (i - a') (j - b') (by omega) (j - 1) (by omega)) hε
          · have ha1 : 1 ≤ a' := by omega
            refine ⟨dxyWithinRaw a (π - a) a' b' csm, dxyWithinRaw_perX hcsm_per,
              continuousOn_dxyWithinRaw hlo hlt (hcsm_cd.of_le (by exact_mod_cast hab_le)),
              (hwg_sm a' b' hab_le).2, 0, le_rfl,
              fun q hq => by rw [hdxy_zero a' b' ha1 hab_le q hq, abs_zero], by simp; positivity⟩)
      rw [norm_neg]
      refine hle1.trans ?_
      calc ∑ a' ∈ Finset.range (i + 1), ∑ b' ∈ Finset.range (j + 1),
            (if a' = 0 ∧ b' = 0 then 0 else (i.choose a' * j.choose b' : ℝ) * (ε * √(torusGalNormSqJ hlo hlt K r r (j - 1) U)))
          ≤ ∑ a' ∈ Finset.range (i + 1), ∑ b' ∈ Finset.range (j + 1),
              (i.choose a' * j.choose b' : ℝ) * (ε * √(torusGalNormSqJ hlo hlt K r r (j - 1) U)) :=
            Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => by split_ifs <;> [positivity; exact le_rfl]
        _ = (2 : ℝ) ^ (i + j) * ε * √(torusGalNormSqJ hlo hlt K r r (j - 1) U) := by
            have h1 : ∀ a', (∑ b' ∈ Finset.range (j + 1),
                (i.choose a' * j.choose b' : ℝ) * (ε * √(torusGalNormSqJ hlo hlt K r r (j - 1) U))) =
                (∑ b' ∈ Finset.range (j + 1), (i.choose a' * j.choose b' : ℝ)) * (ε * √(torusGalNormSqJ hlo hlt K r r (j - 1) U)) :=
              fun _ => (Finset.sum_mul _ _ _).symm
            simp_rw [h1, ← Finset.sum_mul, sum_choose_prod_tg i j]; ring

/-- **Weighted smooth transport `L²` pairing bound (`1 ≤ r`, `i + j ≤ r`):**
Works for ANY bounded continuous `y`-weight `w` (e.g. `w = 1`, `w = P.φ²`, `w = |torusU P| * P.φ²`)! -/
theorem torusGalTransport_smooth_L2_pairing {a : ℝ} (hlo : 0 < a) (hlt : a < π - a)
    {K r : ℕ} (hr : 1 ≤ r) {ε Mw : ℝ} (hε : 0 ≤ ε) (hMw : 0 ≤ Mw)
    {w : ℝ → ℝ} (hw : ContinuousOn w (symE a (π - a))) (hw_bd : ∀ y ∈ symE a (π - a), |w y| ≤ Mw)
    {csm : ℝ × ℝ → ℝ} (hcsm_per : PerX 1 csm)
    (hcsm_cd : ContDiffOn ℝ (r : ℕ) csm ((univ : Set ℝ) ×ˢ symE a (π - a)))
    (hcsm_bd : ∀ k ≤ r, ∀ q ∈ (univ : Set ℝ) ×ˢ symE a (π - a),
      ‖iteratedFDerivWithin ℝ k csm ((univ : Set ℝ) ×ˢ symE a (π - a)) q‖ ≤ ε)
    (U : TorusGal a K r) {i j : ℕ} (hij : i + j ≤ r) :
    let T_U := torusGalProj a K r (fun q => -(csm q * deriv (fun x => torusGalSynth a K r U (x, q.2)) q.1))
    let V_ij := torusGalDerivModes hlo hlt K r i j U
    let T_ij := torusGalDerivModes hlo hlt K r i j T_U
    |⟪torusGalSynthL2 K (torusGalMulL2 hlo K w hw V_ij), torusGalSynthL2 K T_ij⟫| ≤
      ((2 : ℝ) ^ (i + j) + 1) * Mw * ε * √(torusGalDerivSq hlo hlt K r i j U) *
        √(torusGalNormSqJ hlo hlt K r r j U) ∧
    ((∀ x y, y ∈ symE a (π - a) → csm (x, y) = csm (0, y)) →
      (j = 0 → ⟪torusGalSynthL2 K (torusGalMulL2 hlo K w hw V_ij), torusGalSynthL2 K T_ij⟫ = 0) ∧
      (1 ≤ j → |⟪torusGalSynthL2 K (torusGalMulL2 hlo K w hw V_ij), torusGalSynthL2 K T_ij⟫| ≤
        (2 : ℝ) ^ (i + j) * Mw * ε * √(torusGalDerivSq hlo hlt K r i j U) *
          √(torusGalNormSqJ hlo hlt K r r (j - 1) U))) := by
  intro T_U V_ij T_ij
  obtain ⟨W_T, W_comm, hWT_weak, hWT_ae, hWcomm_bd, hindep_comm⟩ :=
    torusGalTransport_smooth_weak_split hlo hlt hr hε hcsm_per hcsm_cd hcsm_bd U hij
  set h : ℝ × ℝ → ℝ := fun q => -(csm q * deriv (fun x => torusGalSynth a K r U (x, q.2)) q.1)
  have hdx_eq : ∀ q, deriv (fun x => torusGalSynth a K r U (x, q.2)) q.1 =
      torusGalSynth a K r (torusGalDxCLM a K r U) q := dx_torusGalSynth hlo K hr U
  have hh_per : PerX 1 h := fun q => by
    dsimp only [h]; rw [hcsm_per q, hdx_eq (q.1 + 2 * π * 1, q.2), hdx_eq q, torusGalSynth_perX a K r _ q]
  have hh_cont : ContinuousOn h ((univ : Set ℝ) ×ˢ symE a (π - a)) :=
    (hcsm_cd.continuousOn.mul ((torusGalSynth_continuousOn hlo hlt K hr _).congr fun q _ => hdx_eq q)).neg
  have hmeas_eq : cylMeas 1 a (π - a) = volume.restrict (Ioc (0 : ℝ) (2 * π * 1) ×ˢ symE a (π - a)) := by
    rw [cylMeas, Measure.prod_restrict, Measure.volume_eq_prod]
  have hae_cyl : ∀ᵐ q ∂(cylMeas 1 a (π - a)), q ∈ Ioc (0 : ℝ) (2 * π * 1) ×ˢ symE a (π - a) := by
    rw [hmeas_eq]; exact ae_restrict_mem (measurableSet_Ioc.prod (measurableSet_symE hlo))
  have hfx_int : IntegrableOn (torusGalSynth a K r (torusGalDxCLM a K r U))
      (Ioc (0 : ℝ) (2 * π * 1) ×ˢ symE a (π - a)) volume :=
    (((torusGalSynth_continuousOn hlo hlt K hr _).mono (prod_mono (subset_univ _) subset_rfl)).integrableOn_compact
      (isCompact_Icc (a := (0 : ℝ)) (b := 2 * π * 1) |>.prod (isCompact_symE hlo))).mono_set
      (prod_mono Ioc_subset_Icc_self subset_rfl)
  have hsm_hm := hmLeRaw_mul_cm (N := (1 : ℝ)) le_rfl hlo hlt hε (Real.sqrt_nonneg _)
    hcsm_per hcsm_cd hcsm_bd hfx_int (torusGalSynth_hmLeJRaw hlo hlt hr (by rw [min_self]) (torusGalDxCLM a K r U))
  have hh_hm : HmLeRaw 1 a (π - a) r h
      (((r + 1 : ℕ) : ℝ) * 2 ^ r * ε * √(torusGalNormSq hlo hlt K r r (torusGalDxCLM a K r U))) := by
    have hneg_hm := hmLeRaw_neg_tg (by positivity) hsm_hm
    have hfeq : (fun q => -(csm q * torusGalSynth a K r (torusGalDxCLM a K r U) q)) = h :=
      funext fun q => by dsimp only [h]; rw [hdx_eq q]
    rwa [hfeq] at hneg_hm
  have hip_eq : ⟪torusGalSynthL2 K (torusGalMulL2 hlo K w hw V_ij), torusGalSynthL2 K T_ij⟫ =
      ⟪torusGalSynthL2 K (torusGalMulL2 hlo K w hw V_ij), W_T⟫ :=
    torusGalSynthL2_inner_proj hlo hlt hr (torusGalMulL2 hlo K w hw V_ij) (by positivity) hh_per hh_cont hh_hm hij hWT_weak
  have hcsm_cd1 : ContDiffOn ℝ (1 : ℕ) csm ((univ : Set ℝ) ×ˢ symE a (π - a)) :=
    hcsm_cd.of_le (by exact_mod_cast hr)
  set cx : ℝ × ℝ → ℝ := dxyWithinRaw a (π - a) 1 0 csm
  have hcx_cont : ContinuousOn cx ((univ : Set ℝ) ×ˢ symE a (π - a)) :=
    continuousOn_dxyWithinRaw hlo hlt (by simpa using hcsm_cd1)
  have hcd : ∀ x y, y ∈ symE a (π - a) → HasDerivAt (fun x' => csm (x', y)) (cx (x, y)) x :=
    fun x y hy => hasDerivAt_x_dxyWithinRaw hlo hlt hcsm_cd1 x y hy
  have hsplit_ip : ⟪torusGalSynthL2 K (torusGalMulL2 hlo K w hw V_ij), W_T⟫ =
      (1 / 2 : ℝ) * (∫ q, w q.2 * cx q * ((torusGalSynthL2 K V_ij : ℝ × ℝ → ℝ) q) ^ 2 ∂(cylMeas 1 a (π - a))) +
      ⟪torusGalSynthL2 K (torusGalMulL2 hlo K w hw V_ij), W_comm⟫ := by
    set wV := torusGalSynthL2 K (torusGalMulL2 hlo K w hw V_ij)
    have hibp := torusGalSynthL2_weighted_ibp_x hlo K hw hcsm_per hcsm_cd.continuousOn hcx_cont hcd V_ij
    rw [torusGalDxL2_derivModes] at hibp
    have hWT_int : Integrable (fun q => (wV : ℝ × ℝ → ℝ) q * (W_T : ℝ × ℝ → ℝ) q) (cylMeas 1 a (π - a)) :=
      (Lp.memLp wV).integrable_mul (Lp.memLp W_T)
    have hWc_int : Integrable (fun q => (wV : ℝ × ℝ → ℝ) q * (W_comm : ℝ × ℝ → ℝ) q) (cylMeas 1 a (π - a)) :=
      (Lp.memLp wV).integrable_mul (Lp.memLp W_comm)
    have hlead_int : Integrable (fun q => -(w q.2 * csm q * (torusGalSynthL2 K V_ij : ℝ × ℝ → ℝ) q *
        (torusGalSynthL2 K (torusGalDerivModes hlo hlt K r (i + 1) j U) : ℝ × ℝ → ℝ) q)) (cylMeas 1 a (π - a)) := by
      refine (hWT_int.sub hWc_int).congr ?_
      filter_upwards [hWT_ae, torusGalSynthL2_mulL2_coeFn hlo K w hw V_ij] with q h1 h2
      change (wV : ℝ × ℝ → ℝ) q * (W_T : ℝ × ℝ → ℝ) q - (wV : ℝ × ℝ → ℝ) q * (W_comm : ℝ × ℝ → ℝ) q = _
      rw [h1, h2]; ring
    have hae_ip : (fun q => ⟪(wV : ℝ × ℝ → ℝ) q, (W_T : ℝ × ℝ → ℝ) q⟫) =ᵐ[cylMeas 1 a (π - a)]
        fun q => -(w q.2 * csm q * (torusGalSynthL2 K V_ij : ℝ × ℝ → ℝ) q *
            (torusGalSynthL2 K (torusGalDerivModes hlo hlt K r (i + 1) j U) : ℝ × ℝ → ℝ) q) +
          (wV : ℝ × ℝ → ℝ) q * (W_comm : ℝ × ℝ → ℝ) q := by
      filter_upwards [hWT_ae, torusGalSynthL2_mulL2_coeFn hlo K w hw V_ij] with q h1 h2
      rw [real_inner_eq_re_inner]; simp only [RCLike.inner_apply, conj_trivial, RCLike.re_to_real]
      rw [h1, h2]; ring
    rw [L2.inner_def, integral_congr_ae hae_ip, integral_add hlead_int hWc_int, integral_neg, hibp]
    have hcomm_ip : (∫ q, (wV : ℝ × ℝ → ℝ) q * (W_comm : ℝ × ℝ → ℝ) q ∂(cylMeas 1 a (π - a))) = ⟪wV, W_comm⟫ := by
      rw [L2.inner_def]; refine integral_congr_ae (Eventually.of_forall fun q => ?_)
      change (wV : ℝ × ℝ → ℝ) q * (W_comm : ℝ × ℝ → ℝ) q = ⟪(wV : ℝ × ℝ → ℝ) q, (W_comm : ℝ × ℝ → ℝ) q⟫
      rw [real_inner_eq_re_inner]; simp only [RCLike.inner_apply, conj_trivial, RCLike.re_to_real]; ring
    rw [hcomm_ip]; ring
  have hwV_norm : ‖torusGalSynthL2 K (torusGalMulL2 hlo K w hw V_ij)‖ ≤
      Mw * √(torusGalDerivSq hlo hlt K r i j U) := by
    calc ‖torusGalSynthL2 K (torusGalMulL2 hlo K w hw V_ij)‖
        ≤ Mw * ‖torusGalSynthL2 K V_ij‖ := torusGalSynthL2_mulL2_norm_le hlo K w hw hMw hw_bd V_ij
      _ = Mw * √(torusGalDerivSq hlo hlt K r i j U) := by
          rw [torusGalDerivSq_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
  have hcomm_term : |⟪torusGalSynthL2 K (torusGalMulL2 hlo K w hw V_ij), W_comm⟫| ≤
      Mw * √(torusGalDerivSq hlo hlt K r i j U) * ‖W_comm‖ :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hwV_norm (norm_nonneg _))
  have hlead_term : |(1 / 2 : ℝ) * ∫ q, w q.2 * cx q * ((torusGalSynthL2 K V_ij : ℝ × ℝ → ℝ) q) ^ 2 ∂(cylMeas 1 a (π - a))| ≤
      Mw * ε * √(torusGalDerivSq hlo hlt K r i j U) * √(torusGalNormSqJ hlo hlt K r r j U) := by
    have hVsq_int : Integrable (fun q => ((torusGalSynthL2 K V_ij : ℝ × ℝ → ℝ) q) ^ 2) (cylMeas 1 a (π - a)) := by
      have hsq : (fun q => ((torusGalSynthL2 K V_ij : ℝ × ℝ → ℝ) q) ^ 2) =
          (torusGalSynthL2 K V_ij : ℝ × ℝ → ℝ) * (torusGalSynthL2 K V_ij : ℝ × ℝ → ℝ) := funext fun q => sq _
      rw [hsq]; exact (Lp.memLp (torusGalSynthL2 K V_ij)).integrable_mul (Lp.memLp (torusGalSynthL2 K V_ij))
    have hVsq_eq : ∫ q, ((torusGalSynthL2 K V_ij : ℝ × ℝ → ℝ) q) ^ 2 ∂(cylMeas 1 a (π - a)) =
        torusGalDerivSq hlo hlt K r i j U := by
      rw [torusGalDerivSq_eq_norm_sq, ← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae (Eventually.of_forall fun q => ?_)
      change ((torusGalSynthL2 K V_ij : ℝ × ℝ → ℝ) q) ^ 2 = ⟪(torusGalSynthL2 K V_ij : ℝ × ℝ → ℝ) q, (torusGalSynthL2 K V_ij : ℝ × ℝ → ℝ) q⟫
      rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
    have hwcx_m : AEStronglyMeasurable (fun q : ℝ × ℝ => w q.2 * cx q) (cylMeas 1 a (π - a)) := by
      rw [hmeas_eq]
      exact ((hw.comp continuousOn_snd fun _ (h : _ ∈ Ioc (0 : ℝ) (2 * π * 1) ×ˢ symE a (π - a)) => h.2).mul
        (hcx_cont.mono (prod_mono (subset_univ _) subset_rfl))).aestronglyMeasurable
        (measurableSet_Ioc.prod (measurableSet_symE hlo))
    have hpt : ∀ᵐ q ∂(cylMeas 1 a (π - a)),
        ‖w q.2 * cx q * ((torusGalSynthL2 K V_ij : ℝ × ℝ → ℝ) q) ^ 2‖ ≤
          (Mw * ε) * ((torusGalSynthL2 K V_ij : ℝ × ℝ → ℝ) q) ^ 2 := by
      filter_upwards [hae_cyl] with q hq
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg ((torusGalSynthL2 K V_ij : ℝ × ℝ → ℝ) q))]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      exact mul_le_mul (hw_bd q.2 hq.2)
        ((abs_dxyWithinRaw_le_norm_iteratedFDerivWithin a (π - a) 1 0 csm q).trans (hcsm_bd 1 hr q ⟨trivial, hq.2⟩))
        (abs_nonneg _) hMw
    have hint_le : |∫ q, w q.2 * cx q * ((torusGalSynthL2 K V_ij : ℝ × ℝ → ℝ) q) ^ 2 ∂(cylMeas 1 a (π - a))| ≤
        (Mw * ε) * torusGalDerivSq hlo hlt K r i j U := by
      calc |∫ q, w q.2 * cx q * ((torusGalSynthL2 K V_ij : ℝ × ℝ → ℝ) q) ^ 2 ∂(cylMeas 1 a (π - a))|
          ≤ ∫ q, ‖w q.2 * cx q * ((torusGalSynthL2 K V_ij : ℝ × ℝ → ℝ) q) ^ 2‖ ∂(cylMeas 1 a (π - a)) :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ q, (Mw * ε) * ((torusGalSynthL2 K V_ij : ℝ × ℝ → ℝ) q) ^ 2 ∂(cylMeas 1 a (π - a)) :=
            integral_mono_ae ((hVsq_int.const_mul (Mw * ε)).mono'
              ((hwcx_m.mul hVsq_int.aestronglyMeasurable).norm)
              (by filter_upwards [hpt] with q hq; rw [norm_norm]; exact hq))
              (hVsq_int.const_mul (Mw * ε)) hpt
        _ = (Mw * ε) * torusGalDerivSq hlo hlt K r i j U := by rw [integral_const_mul, hVsq_eq]
    have hsqrt_le : √(torusGalDerivSq hlo hlt K r i j U) ≤ √(torusGalNormSqJ hlo hlt K r r j U) :=
      Real.sqrt_le_sqrt (torusGalDerivSq_le_normSqJ hlo hlt K r r j i j hij le_rfl U)
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    calc (1 / 2 : ℝ) * |∫ q, w q.2 * cx q * ((torusGalSynthL2 K V_ij : ℝ × ℝ → ℝ) q) ^ 2 ∂(cylMeas 1 a (π - a))|
        ≤ (1 / 2 : ℝ) * ((Mw * ε) * torusGalDerivSq hlo hlt K r i j U) :=
          mul_le_mul_of_nonneg_left hint_le (by norm_num)
      _ ≤ Mw * ε * (√(torusGalDerivSq hlo hlt K r i j U) * √(torusGalDerivSq hlo hlt K r i j U)) := by
          rw [Real.mul_self_sqrt (torusGalDerivSq_nonneg hlo hlt K r i j U)]
          nlinarith [mul_nonneg (mul_nonneg hMw hε) (torusGalDerivSq_nonneg hlo hlt K r i j U)]
      _ ≤ Mw * ε * (√(torusGalDerivSq hlo hlt K r i j U) * √(torusGalNormSqJ hlo hlt K r r j U)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsqrt_le (Real.sqrt_nonneg _)) (mul_nonneg hMw hε)
      _ = Mw * ε * √(torusGalDerivSq hlo hlt K r i j U) * √(torusGalNormSqJ hlo hlt K r r j U) := by ring
  rw [hip_eq, hsplit_ip]
  constructor
  · calc |(1 / 2 : ℝ) * (∫ q, w q.2 * cx q * ((torusGalSynthL2 K V_ij : ℝ × ℝ → ℝ) q) ^ 2 ∂(cylMeas 1 a (π - a))) +
            ⟪torusGalSynthL2 K (torusGalMulL2 hlo K w hw V_ij), W_comm⟫|
        ≤ |(1 / 2 : ℝ) * ∫ q, w q.2 * cx q * ((torusGalSynthL2 K V_ij : ℝ × ℝ → ℝ) q) ^ 2 ∂(cylMeas 1 a (π - a))| +
            |⟪torusGalSynthL2 K (torusGalMulL2 hlo K w hw V_ij), W_comm⟫| := abs_add_le _ _
      _ ≤ Mw * ε * √(torusGalDerivSq hlo hlt K r i j U) * √(torusGalNormSqJ hlo hlt K r r j U) +
            Mw * √(torusGalDerivSq hlo hlt K r i j U) * ((2 : ℝ) ^ (i + j) * ε * √(torusGalNormSqJ hlo hlt K r r j U)) :=
          add_le_add hlead_term (hcomm_term.trans (mul_le_mul_of_nonneg_left hWcomm_bd (mul_nonneg hMw (Real.sqrt_nonneg _))))
      _ = ((2 : ℝ) ^ (i + j) + 1) * Mw * ε * √(torusGalDerivSq hlo hlt K r i j U) *
            √(torusGalNormSqJ hlo hlt K r r j U) := by ring
  · intro hindep
    have hcx_zero : ∀ q ∈ (univ : Set ℝ) ×ˢ symE a (π - a), cx q = 0 := fun q hq => by
      have hhd := hcd q.1 q.2 hq.2
      have hfn : (fun x' => csm (x', q.2)) = fun _ => csm (0, q.2) := funext fun x' => hindep x' q.2 hq.2
      rw [hfn] at hhd
      exact hhd.unique (hasDerivAt_const q.1 (csm (0, q.2)))
    have hlead0 : (∫ q, w q.2 * cx q * ((torusGalSynthL2 K V_ij : ℝ × ℝ → ℝ) q) ^ 2 ∂(cylMeas 1 a (π - a))) = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hae_cyl] with q hq
      change w q.2 * cx q * _ = 0; rw [hcx_zero q ⟨trivial, hq.2⟩]; ring
    rw [hlead0, mul_zero, zero_add]
    constructor
    · intro hj0; rw [(hindep_comm hindep).1 hj0, inner_zero_right]
    · intro hj1
      calc |⟪torusGalSynthL2 K (torusGalMulL2 hlo K w hw V_ij), W_comm⟫|
          ≤ Mw * √(torusGalDerivSq hlo hlt K r i j U) * ‖W_comm‖ := hcomm_term
        _ ≤ Mw * √(torusGalDerivSq hlo hlt K r i j U) *
              ((2 : ℝ) ^ (i + j) * ε * √(torusGalNormSqJ hlo hlt K r r (j - 1) U)) :=
            mul_le_mul_of_nonneg_left ((hindep_comm hindep).2 hj1) (mul_nonneg hMw (Real.sqrt_nonneg _))
        _ = (2 : ℝ) ^ (i + j) * Mw * ε * √(torusGalDerivSq hlo hlt K r i j U) *
              √(torusGalNormSqJ hlo hlt K r r (j - 1) U) := by ring

/-- **Weighted `H^r` transport `L²` pairing bound (`4 ≤ r`, `i + j ≤ r`):**
For `cr ∈ H^r` (`HmLeRaw 1 a (π - a) r cr ε`), bounds the weighted `L²` transport pairing by
`C_r * Mw * ε * √(torusGalDerivSq i j U) * √(torusGalNormSq r U)`! -/
theorem torusGalTransport_Hr_L2_pairing {a : ℝ} (hlo : 0 < a) (hlt : a < π - a)
    {r : ℕ} (hr : 4 ≤ r) :
    ∃ C_r > 0, ∀ {K : ℕ} {ε Mw : ℝ}, 0 ≤ ε → 0 ≤ Mw →
      ∀ {w : ℝ → ℝ} (hw : ContinuousOn w (symE a (π - a))), (∀ y ∈ symE a (π - a), |w y| ≤ Mw) →
      ∀ {cr : ℝ × ℝ → ℝ}, PerX 1 cr → ContinuousOn cr ((univ : Set ℝ) ×ˢ symE a (π - a)) →
        HmLeRaw 1 a (π - a) r cr ε →
        ∀ (U : TorusGal a K r) {i j : ℕ}, i + j ≤ r →
          let T_U := torusGalProj a K r (fun q => -(cr q * deriv (fun x => torusGalSynth a K r U (x, q.2)) q.1))
          let V_ij := torusGalDerivModes hlo hlt K r i j U
          let T_ij := torusGalDerivModes hlo hlt K r i j T_U
          |⟪torusGalSynthL2 K (torusGalMulL2 hlo K w hw V_ij), torusGalSynthL2 K T_ij⟫| ≤
            C_r * Mw * ε * √(torusGalDerivSq hlo hlt K r i j U) *
              √(torusGalNormSq hlo hlt K r r U) := by
  obtain ⟨C_sob, hCsob_pos, hsob⟩ := cyl_sobolev_Ck_embedding hlo hlt (r - 2)
  obtain ⟨C_alg, hCalg_pos, hCalg⟩ := hmLeRaw_mul_hm hlo hlt (m := r) (by omega)
  refine ⟨((2 : ℝ) ^ r + 1) * C_sob, by positivity, ?_⟩
  intro K ε Mw hε hMw w hw hw_bd cr hcr_per hcr_cont hcr_hm U i j hij T_U V_ij T_ij
  have hr1 : 1 ≤ r := by omega
  have hmeas_eq : cylMeas 1 a (π - a) = volume.restrict (Ioc (0 : ℝ) (2 * π * 1) ×ˢ symE a (π - a)) := by
    rw [cylMeas, Measure.prod_restrict, Measure.volume_eq_prod]
  have hae_cyl : ∀ᵐ q ∂(cylMeas 1 a (π - a)), q ∈ Ioc (0 : ℝ) (2 * π * 1) ×ˢ symE a (π - a) := by
    rw [hmeas_eq]; exact ae_restrict_mem (measurableSet_Ioc.prod (measurableSet_symE hlo))
  have hsob_cr := hsob 1 cr ε le_rfl hε hcr_per hcr_cont (by simpa [show r - 2 + 2 = r by omega] using hcr_hm)
  set fx : ℝ × ℝ → ℝ := torusGalSynth a K r (torusGalDxCLM a K r U)
  have hdx_eq : ∀ q, deriv (fun x => torusGalSynth a K r U (x, q.2)) q.1 = fx q := dx_torusGalSynth hlo K hr1 U
  have hfx_per : PerX 1 fx := torusGalSynth_perX a K r _
  have hfx_cont : ContinuousOn fx ((univ : Set ℝ) ×ˢ symE a (π - a)) := torusGalSynth_continuousOn hlo hlt K hr1 _
  have hfx_int : IntegrableOn fx (Ioc (0 : ℝ) (2 * π * 1) ×ˢ symE a (π - a)) volume :=
    ((hfx_cont.mono (prod_mono (subset_univ _) subset_rfl)).integrableOn_compact
      (isCompact_Icc (a := (0 : ℝ)) (b := 2 * π * 1) |>.prod (isCompact_symE hlo))).mono_set
      (prod_mono Ioc_subset_Icc_self subset_rfl)
  have hfx_hm := torusGalSynth_hmLeJRaw hlo hlt hr1 (by rw [min_self]) (torusGalDxCLM a K r U)
  have hcr_mul_hm := hCalg 1 le_rfl cr fx ε (√(torusGalNormSq hlo hlt K r r (torusGalDxCLM a K r U)))
    hε (Real.sqrt_nonneg _) hcr_per hcr_cont hcr_hm hfx_per hfx_cont hfx_hm
  have hcr_mul_int : IntegrableOn (fun q => cr q * fx q) (Ioc (0 : ℝ) (2 * π * 1) ×ˢ symE a (π - a)) volume := by
    show Integrable _ (volume.restrict _); rw [← hmeas_eq]; exact hcr_mul_hm.1
  obtain ⟨W_r, _, hW_r⟩ := exists_hasWeakDxy_of_weakL2Raw hlo (by positivity) hcr_mul_int
    (weakL2Raw_le_of_hmLeRaw (by positivity) hij hcr_mul_hm)
  let wf : ℕ → ℕ → Lp ℝ 2 (cylMeas 1 a (π - a)) := fun a' b' =>
    torusGalSynthL2 K (torusGalDerivModes hlo hlt K r (a' + 1) b' U)
  have hwf_weak : ∀ a' ≤ i, ∀ b' ≤ j, HasWeakDxy 1 a (π - a) a' b' fx (wf a' b') := fun a' _ b' hb' => by
    have hpow : torusGalDerivModes hlo hlt K r (a' + 1) b' U =
        torusGalDerivModes hlo hlt K r a' b' (torusGalDxCLM a K r U) :=
      Prod.ext rfl (funext fun _ => Prod.ext rfl rfl)
    dsimp only [wf]; rw [hpow]; exact torusGalSynth_hasWeakDxy hlo hlt hr1 _ (by omega)
  have hcr_wf_lp : MemLp (fun q => cr q * (wf i j : ℝ × ℝ → ℝ) q) 2 (cylMeas 1 a (π - a)) := by
    have hcr_bd0 : ∀ q ∈ (univ : Set ℝ) ×ˢ symE a (π - a), |cr q| ≤ C_sob * ε := fun q hq => by
      have h0 := abs_dxyWithinRaw_le_norm_iteratedFDerivWithin a (π - a) 0 0 cr q
      have h0_eq : dxyWithinRaw a (π - a) 0 0 cr q = cr q := by unfold dxyWithinRaw; simp [iteratedFDerivWithin_zero_apply]
      rw [h0_eq] at h0; exact h0.trans (hsob_cr.2 0 (Nat.zero_le _) q hq)
    have hg_m : AEStronglyMeasurable cr (cylMeas 1 a (π - a)) := by
      rw [hmeas_eq]
      exact (hcr_cont.mono (prod_mono (subset_univ _) subset_rfl)).aestronglyMeasurable
        (measurableSet_Ioc.prod (measurableSet_symE hlo))
    refine ((Lp.memLp (wf i j)).norm.const_mul (C_sob * ε)).mono' (hg_m.mul (Lp.aestronglyMeasurable (wf i j))) ?_
    filter_upwards [hae_cyl] with q hq
    rw [norm_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hcr_bd0 q ⟨trivial, hq.2⟩) (norm_nonneg _)
  set gwf_r : Lp ℝ 2 (cylMeas 1 a (π - a)) := hcr_wf_lp.toLp _
  have hwg_r_ex : ∀ a' b' : ℕ, ∃ w : Lp ℝ 2 (cylMeas 1 a (π - a)),
      (a' + b' ≤ r → HasWeakDxy 1 a (π - a) a' b' cr w ∧ ‖w‖ ≤ ε ∧
        (a' + b' ≤ r - 2 → (w : ℝ × ℝ → ℝ) =ᵐ[cylMeas 1 a (π - a)] dxyWithinRaw a (π - a) a' b' cr)) := fun a' b' => by
    by_cases hab : a' + b' ≤ r
    · have hcr_int : IntegrableOn cr (Ioc (0 : ℝ) (2 * π * 1) ×ˢ symE a (π - a)) volume := by
        show Integrable _ (volume.restrict _); rw [← hmeas_eq]; exact hcr_hm.1
      obtain ⟨w, hw_norm, hw_weak⟩ := exists_hasWeakDxy_of_weakL2Raw hlo hε hcr_int
        (weakL2Raw_le_of_hmLeRaw hε hab hcr_hm)
      refine ⟨w, fun _ => ⟨hw_weak, hw_norm, fun hab2 => ?_⟩⟩
      obtain ⟨hmem, hw2⟩ := hasWeakDxy_of_contDiffOn zero_lt_one hlo hlt hcr_per a' b'
        (hsob_cr.1.of_le (by exact_mod_cast hab2))
      have heq := hasWeakDxy_unique zero_lt_one hlo hlt hw_weak hw2
      rw [heq]; exact hmem.coeFn_toLp
    · exact ⟨0, fun h => (hab h).elim⟩
  choose wg_r hwg_r using hwg_r_ex
  -- Also Sobolev embed `torusGalSynth U` to `C^{r-2}` (`|dxyWithinRaw k l fx| ≤ C_sob * √(torusGalNormSq r U)` when `k + 1 + l ≤ r - 2`):
  have hU_hm : HmLeRaw 1 a (π - a) r (torusGalSynth a K r U) (√(torusGalNormSq hlo hlt K r r U)) :=
    torusGalSynth_hmLeJRaw hlo hlt hr1 (by rw [min_self]) U
  have hsob_U := hsob 1 (torusGalSynth a K r U) (√(torusGalNormSq hlo hlt K r r U)) le_rfl (Real.sqrt_nonneg _)
    (torusGalSynth_perX a K r U) (torusGalSynth_continuousOn hlo hlt K hr1 U)
    (by simpa [show r - 2 + 2 = r by omega] using hU_hm)
  have hcomm_bd : ‖W_r - gwf_r‖ ≤ (2 : ℝ) ^ (i + j) * C_sob * ε * √(torusGalNormSq hlo hlt K r r U) := by
    have hle := norm_sub_mul_of_hasWeakDxy_leibniz (N := (1 : ℝ)) le_rfl hlo hlt hcr_per hcr_cont hfx_int
      wg_r wf (fun a' ha' b' hb' => (hwg_r a' b' (by omega)).1) hwf_weak hW_r hcr_wf_lp.coeFn_toLp
      (fun _ _ => C_sob * ε * √(torusGalNormSq hlo hlt K r r U)) (fun _ _ _ _ => by positivity)
      (fun a' ha' b' hb' hne => by
        by_cases hlow : a' + b' ≤ r - 2
        · left
          refine ⟨dxyWithinRaw a (π - a) a' b' cr, dxyWithinRaw_perX hcr_per,
            continuousOn_dxyWithinRaw hlo hlt (hsob_cr.1.of_le (by exact_mod_cast hlow)),
            (hwg_r a' b' (by omega)).2.2 hlow, C_sob * ε, by positivity,
            fun q hq => (abs_dxyWithinRaw_le_norm_iteratedFDerivWithin a (π - a) a' b' cr q).trans
              (hsob_cr.2 (a' + b') hlow q hq), ?_⟩
          have hnorm : ‖wf (i - a') (j - b')‖ ≤ √(torusGalNormSq hlo hlt K r r U) := by
            rw [← Real.sqrt_sq (norm_nonneg _)]
            exact Real.sqrt_le_sqrt (by
              dsimp only [wf]; rw [← torusGalDerivSq_eq_norm_sq]
              exact torusGalDerivSq_le_normSqJ hlo hlt K r r r (i - a' + 1) (j - b') (by omega) (by omega) U)
          exact mul_le_mul_of_nonneg_left hnorm (by positivity)
        · right
          -- Since `a' + b' ≥ r - 1` and `a' + b' ≤ r`, we have `(i - a' + 1) + (j - b') ≤ 2 ≤ r - 2`!
          have hrem : (i - a' + 1) + (j - b') ≤ r - 2 := by omega
          obtain ⟨hmem_f, hw_f⟩ := hasWeakDxy_of_contDiffOn zero_lt_one hlo hlt (torusGalSynth_perX a K r U)
            (i - a' + 1) (j - b') (hsob_U.1.of_le (by exact_mod_cast hrem))
          have hwf_eq : wf (i - a') (j - b') = hmem_f.toLp _ :=
            hasWeakDxy_unique zero_lt_one hlo hlt (torusGalSynth_hasWeakDxy (i := i - a' + 1) (j := j - b') hlo hlt hr1 U (by omega)) hw_f
          refine ⟨dxyWithinRaw a (π - a) (i - a' + 1) (j - b') (torusGalSynth a K r U),
            dxyWithinRaw_perX (torusGalSynth_perX a K r U),
            continuousOn_dxyWithinRaw hlo hlt (hsob_U.1.of_le (by exact_mod_cast hrem)),
            by rw [hwf_eq]; exact hmem_f.coeFn_toLp,
            C_sob * √(torusGalNormSq hlo hlt K r r U), by positivity,
            fun q hq => (abs_dxyWithinRaw_le_norm_iteratedFDerivWithin a (π - a) _ _ _ q).trans
              (hsob_U.2 _ hrem q hq), ?_⟩
          calc ‖wg_r a' b'‖ * (C_sob * √(torusGalNormSq hlo hlt K r r U))
              ≤ ε * (C_sob * √(torusGalNormSq hlo hlt K r r U)) :=
                mul_le_mul_of_nonneg_right (hwg_r a' b' (by omega)).2.1 (by positivity)
            _ = C_sob * ε * √(torusGalNormSq hlo hlt K r r U) := by ring)
    refine hle.trans ?_
    calc ∑ a' ∈ Finset.range (i + 1), ∑ b' ∈ Finset.range (j + 1),
          (if a' = 0 ∧ b' = 0 then 0 else (i.choose a' * j.choose b' : ℝ) * (C_sob * ε * √(torusGalNormSq hlo hlt K r r U)))
        ≤ ∑ a' ∈ Finset.range (i + 1), ∑ b' ∈ Finset.range (j + 1),
            (i.choose a' * j.choose b' : ℝ) * (C_sob * ε * √(torusGalNormSq hlo hlt K r r U)) :=
          Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => by split_ifs <;> [positivity; exact le_rfl]
      _ = (2 : ℝ) ^ (i + j) * C_sob * ε * √(torusGalNormSq hlo hlt K r r U) := by
          have h1 : ∀ a', (∑ b' ∈ Finset.range (j + 1),
              (i.choose a' * j.choose b' : ℝ) * (C_sob * ε * √(torusGalNormSq hlo hlt K r r U))) =
              (∑ b' ∈ Finset.range (j + 1), (i.choose a' * j.choose b' : ℝ)) * (C_sob * ε * √(torusGalNormSq hlo hlt K r r U)) :=
            fun _ => (Finset.sum_mul _ _ _).symm
          simp_rw [h1, ← Finset.sum_mul, sum_choose_prod_tg i j]; ring
  set h : ℝ × ℝ → ℝ := fun q => -(cr q * deriv (fun x => torusGalSynth a K r U (x, q.2)) q.1)
  have hh_per : PerX 1 h := fun q => by
    dsimp only [h]; rw [hcr_per q, hdx_eq (q.1 + 2 * π * 1, q.2), hdx_eq q, hfx_per q]
  have hh_cont : ContinuousOn h ((univ : Set ℝ) ×ˢ symE a (π - a)) :=
    (hcr_cont.mul (hfx_cont.congr fun q _ => hdx_eq q)).neg
  have hh_hm : HmLeRaw 1 a (π - a) r h (C_alg * ε * √(torusGalNormSq hlo hlt K r r (torusGalDxCLM a K r U))) := by
    have hneg_hm := hmLeRaw_neg_tg (by positivity) hcr_mul_hm
    have hfeq : (fun q => -(cr q * fx q)) = h := funext fun q => by dsimp only [h]; rw [hdx_eq q]
    rwa [hfeq] at hneg_hm
  have hWT_weak : HasWeakDxy 1 a (π - a) i j h (-W_r) := fun ψ hψ => by
    have hfun : (fun q => h q * dxyRaw i j ψ q) = fun q => -((cr q * fx q) * dxyRaw i j ψ q) :=
      funext fun q => by dsimp only [h]; rw [hdx_eq q]; ring
    rw [hfun, integral_neg, hW_r ψ hψ]
    have hR : (∫ q, ((-W_r : Lp ℝ 2 _) : ℝ × ℝ → ℝ) q * ψ q ∂(cylMeas 1 a (π - a))) =
        -(∫ q, (W_r : ℝ × ℝ → ℝ) q * ψ q ∂(cylMeas 1 a (π - a))) := by
      rw [← integral_neg]; refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_neg W_r] with q hq; rw [hq, Pi.neg_apply]; ring
    rw [hR]; ring
  have hip_eq : ⟪torusGalSynthL2 K (torusGalMulL2 hlo K w hw V_ij), torusGalSynthL2 K T_ij⟫ =
      ⟪torusGalSynthL2 K (torusGalMulL2 hlo K w hw V_ij), -W_r⟫ :=
    torusGalSynthL2_inner_proj hlo hlt hr1 (torusGalMulL2 hlo K w hw V_ij) (by positivity) hh_per hh_cont hh_hm hij hWT_weak
  have hcr_cd1 : ContDiffOn ℝ (1 : ℕ) cr ((univ : Set ℝ) ×ˢ symE a (π - a)) :=
    hsob_cr.1.of_le (by exact_mod_cast (show 1 ≤ r - 2 by omega))
  set cx : ℝ × ℝ → ℝ := dxyWithinRaw a (π - a) 1 0 cr
  have hcx_cont : ContinuousOn cx ((univ : Set ℝ) ×ˢ symE a (π - a)) :=
    continuousOn_dxyWithinRaw hlo hlt (by simpa using hcr_cd1)
  have hcd : ∀ x y, y ∈ symE a (π - a) → HasDerivAt (fun x' => cr (x', y)) (cx (x, y)) x :=
    fun x y hy => hasDerivAt_x_dxyWithinRaw hlo hlt hcr_cd1 x y hy
  set wV := torusGalSynthL2 K (torusGalMulL2 hlo K w hw V_ij)
  have hsplit_ip : ⟪wV, -W_r⟫ =
      (1 / 2 : ℝ) * (∫ q, w q.2 * cx q * ((torusGalSynthL2 K V_ij : ℝ × ℝ → ℝ) q) ^ 2 ∂(cylMeas 1 a (π - a))) +
      ⟪wV, -(W_r - gwf_r)⟫ := by
    have hibp := torusGalSynthL2_weighted_ibp_x hlo K hw hcr_per hcr_cont hcx_cont hcd V_ij
    rw [torusGalDxL2_derivModes] at hibp
    have hWT_int : Integrable (fun q => (wV : ℝ × ℝ → ℝ) q * ((-W_r : Lp ℝ 2 _) : ℝ × ℝ → ℝ) q) (cylMeas 1 a (π - a)) :=
      (Lp.memLp wV).integrable_mul (Lp.memLp (-W_r))
    have hWc_int : Integrable (fun q => (wV : ℝ × ℝ → ℝ) q * ((-(W_r - gwf_r) : Lp ℝ 2 _) : ℝ × ℝ → ℝ) q) (cylMeas 1 a (π - a)) :=
      (Lp.memLp wV).integrable_mul (Lp.memLp (-(W_r - gwf_r)))
    have hWT_ae : ((-W_r : Lp ℝ 2 _) : ℝ × ℝ → ℝ) =ᵐ[cylMeas 1 a (π - a)] fun q =>
        -(cr q * (wf i j : ℝ × ℝ → ℝ) q) + ((-(W_r - gwf_r) : Lp ℝ 2 _) : ℝ × ℝ → ℝ) q := by
      filter_upwards [Lp.coeFn_neg W_r, Lp.coeFn_neg (W_r - gwf_r), Lp.coeFn_sub W_r gwf_r, hcr_wf_lp.coeFn_toLp]
        with q h1 h2 h3 h4
      rw [h1, h2, Pi.neg_apply, Pi.neg_apply, h3, Pi.sub_apply, h4]; ring
    have hlead_int : Integrable (fun q => -(w q.2 * cr q * (torusGalSynthL2 K V_ij : ℝ × ℝ → ℝ) q *
        (wf i j : ℝ × ℝ → ℝ) q)) (cylMeas 1 a (π - a)) := by
      refine (hWT_int.sub hWc_int).congr ?_
      filter_upwards [hWT_ae, torusGalSynthL2_mulL2_coeFn hlo K w hw V_ij] with q h1 h2
      change (wV : ℝ × ℝ → ℝ) q * ((-W_r : Lp ℝ 2 _) : ℝ × ℝ → ℝ) q -
        (wV : ℝ × ℝ → ℝ) q * ((-(W_r - gwf_r) : Lp ℝ 2 _) : ℝ × ℝ → ℝ) q = _
      rw [h1, h2]; ring
    have hae_ip : (fun q => ⟪(wV : ℝ × ℝ → ℝ) q, ((-W_r : Lp ℝ 2 _) : ℝ × ℝ → ℝ) q⟫) =ᵐ[cylMeas 1 a (π - a)]
        fun q => -(w q.2 * cr q * (torusGalSynthL2 K V_ij : ℝ × ℝ → ℝ) q * (wf i j : ℝ × ℝ → ℝ) q) +
          (wV : ℝ × ℝ → ℝ) q * ((-(W_r - gwf_r) : Lp ℝ 2 _) : ℝ × ℝ → ℝ) q := by
      filter_upwards [hWT_ae, torusGalSynthL2_mulL2_coeFn hlo K w hw V_ij] with q h1 h2
      rw [real_inner_eq_re_inner]; simp only [RCLike.inner_apply, conj_trivial, RCLike.re_to_real]
      rw [h1, h2]; ring
    rw [L2.inner_def, integral_congr_ae hae_ip, integral_add hlead_int hWc_int, integral_neg]
    have hibp' : (∫ q, w q.2 * cr q * (torusGalSynthL2 K V_ij : ℝ × ℝ → ℝ) q * (wf i j : ℝ × ℝ → ℝ) q ∂(cylMeas 1 a (π - a))) =
        -(1 / 2 : ℝ) * ∫ q, w q.2 * cx q * ((torusGalSynthL2 K V_ij : ℝ × ℝ → ℝ) q) ^ 2 ∂(cylMeas 1 a (π - a)) := hibp
    have hcomm_ip : (∫ q, (wV : ℝ × ℝ → ℝ) q * ((-(W_r - gwf_r) : Lp ℝ 2 _) : ℝ × ℝ → ℝ) q ∂(cylMeas 1 a (π - a))) =
        ⟪wV, -(W_r - gwf_r)⟫ := by
      rw [L2.inner_def]; refine integral_congr_ae (Eventually.of_forall fun q => ?_)
      change (wV : ℝ × ℝ → ℝ) q * ((-(W_r - gwf_r) : Lp ℝ 2 _) : ℝ × ℝ → ℝ) q =
        ⟪(wV : ℝ × ℝ → ℝ) q, ((-(W_r - gwf_r) : Lp ℝ 2 _) : ℝ × ℝ → ℝ) q⟫
      rw [real_inner_eq_re_inner]; simp only [RCLike.inner_apply, conj_trivial, RCLike.re_to_real]; ring
    rw [hibp', hcomm_ip]; ring
  have hwV_norm : ‖wV‖ ≤ Mw * √(torusGalDerivSq hlo hlt K r i j U) := by
    calc ‖wV‖ ≤ Mw * ‖torusGalSynthL2 K V_ij‖ := torusGalSynthL2_mulL2_norm_le hlo K w hw hMw hw_bd V_ij
      _ = Mw * √(torusGalDerivSq hlo hlt K r i j U) := by rw [torusGalDerivSq_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
  have hVsq_int : Integrable (fun q => ((torusGalSynthL2 K V_ij : ℝ × ℝ → ℝ) q) ^ 2) (cylMeas 1 a (π - a)) := by
    have hsq : (fun q => ((torusGalSynthL2 K V_ij : ℝ × ℝ → ℝ) q) ^ 2) =
        (torusGalSynthL2 K V_ij : ℝ × ℝ → ℝ) * (torusGalSynthL2 K V_ij : ℝ × ℝ → ℝ) := funext fun q => sq _
    rw [hsq]; exact (Lp.memLp (torusGalSynthL2 K V_ij)).integrable_mul (Lp.memLp (torusGalSynthL2 K V_ij))
  have hVsq_eq : ∫ q, ((torusGalSynthL2 K V_ij : ℝ × ℝ → ℝ) q) ^ 2 ∂(cylMeas 1 a (π - a)) =
      torusGalDerivSq hlo hlt K r i j U := by
    rw [torusGalDerivSq_eq_norm_sq, ← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae (Eventually.of_forall fun q => ?_)
    change ((torusGalSynthL2 K V_ij : ℝ × ℝ → ℝ) q) ^ 2 =
      ⟪(torusGalSynthL2 K V_ij : ℝ × ℝ → ℝ) q, (torusGalSynthL2 K V_ij : ℝ × ℝ → ℝ) q⟫
    rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  have hwcx_m : AEStronglyMeasurable (fun q : ℝ × ℝ => w q.2 * cx q) (cylMeas 1 a (π - a)) := by
    rw [hmeas_eq]
    exact ((hw.comp continuousOn_snd fun _ (h : _ ∈ Ioc (0 : ℝ) (2 * π * 1) ×ˢ symE a (π - a)) => h.2).mul
      (hcx_cont.mono (prod_mono (subset_univ _) subset_rfl))).aestronglyMeasurable
      (measurableSet_Ioc.prod (measurableSet_symE hlo))
  have hpt : ∀ᵐ q ∂(cylMeas 1 a (π - a)),
      ‖w q.2 * cx q * ((torusGalSynthL2 K V_ij : ℝ × ℝ → ℝ) q) ^ 2‖ ≤
        (Mw * (C_sob * ε)) * ((torusGalSynthL2 K V_ij : ℝ × ℝ → ℝ) q) ^ 2 := by
    filter_upwards [hae_cyl] with q hq
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg ((torusGalSynthL2 K V_ij : ℝ × ℝ → ℝ) q))]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    exact mul_le_mul (hw_bd q.2 hq.2)
      ((abs_dxyWithinRaw_le_norm_iteratedFDerivWithin a (π - a) 1 0 cr q).trans (hsob_cr.2 1 (by omega) q ⟨trivial, hq.2⟩))
      (abs_nonneg _) hMw
  have hlead_term : |(1 / 2 : ℝ) * ∫ q, w q.2 * cx q * ((torusGalSynthL2 K V_ij : ℝ × ℝ → ℝ) q) ^ 2 ∂(cylMeas 1 a (π - a))| ≤
      C_sob * Mw * ε * √(torusGalDerivSq hlo hlt K r i j U) * √(torusGalNormSq hlo hlt K r r U) := by
    have hint_le : |∫ q, w q.2 * cx q * ((torusGalSynthL2 K V_ij : ℝ × ℝ → ℝ) q) ^ 2 ∂(cylMeas 1 a (π - a))| ≤
        (Mw * (C_sob * ε)) * torusGalDerivSq hlo hlt K r i j U := by
      calc |∫ q, w q.2 * cx q * ((torusGalSynthL2 K V_ij : ℝ × ℝ → ℝ) q) ^ 2 ∂(cylMeas 1 a (π - a))|
          ≤ ∫ q, ‖w q.2 * cx q * ((torusGalSynthL2 K V_ij : ℝ × ℝ → ℝ) q) ^ 2‖ ∂(cylMeas 1 a (π - a)) :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ q, (Mw * (C_sob * ε)) * ((torusGalSynthL2 K V_ij : ℝ × ℝ → ℝ) q) ^ 2 ∂(cylMeas 1 a (π - a)) :=
            integral_mono_ae ((hVsq_int.const_mul (Mw * (C_sob * ε))).mono'
              ((hwcx_m.mul hVsq_int.aestronglyMeasurable).norm)
              (by filter_upwards [hpt] with q hq; rw [norm_norm]; exact hq))
              (hVsq_int.const_mul (Mw * (C_sob * ε))) hpt
        _ = (Mw * (C_sob * ε)) * torusGalDerivSq hlo hlt K r i j U := by rw [integral_const_mul, hVsq_eq]
    have hsqrt_le : √(torusGalDerivSq hlo hlt K r i j U) ≤ √(torusGalNormSq hlo hlt K r r U) :=
      Real.sqrt_le_sqrt (torusGalDerivSq_le_normSqJ hlo hlt K r r r i j hij (by omega) U)
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    calc (1 / 2 : ℝ) * |∫ q, w q.2 * cx q * ((torusGalSynthL2 K V_ij : ℝ × ℝ → ℝ) q) ^ 2 ∂(cylMeas 1 a (π - a))|
        ≤ (1 / 2 : ℝ) * ((Mw * (C_sob * ε)) * torusGalDerivSq hlo hlt K r i j U) :=
          mul_le_mul_of_nonneg_left hint_le (by norm_num)
      _ ≤ C_sob * Mw * ε * (√(torusGalDerivSq hlo hlt K r i j U) * √(torusGalDerivSq hlo hlt K r i j U)) := by
          rw [Real.mul_self_sqrt (torusGalDerivSq_nonneg hlo hlt K r i j U)]
          nlinarith [mul_nonneg (mul_nonneg hMw (mul_nonneg hCsob_pos.le hε)) (torusGalDerivSq_nonneg hlo hlt K r i j U)]
      _ ≤ C_sob * Mw * ε * (√(torusGalDerivSq hlo hlt K r i j U) * √(torusGalNormSq hlo hlt K r r U)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsqrt_le (Real.sqrt_nonneg _)) (by positivity)
      _ = C_sob * Mw * ε * √(torusGalDerivSq hlo hlt K r i j U) * √(torusGalNormSq hlo hlt K r r U) := by ring
  have hpow_le : (2 : ℝ) ^ (i + j) ≤ (2 : ℝ) ^ r := by
    exact_mod_cast Nat.pow_le_pow_right (by norm_num) hij
  rw [hip_eq, hsplit_ip]
  calc |(1 / 2 : ℝ) * (∫ q, w q.2 * cx q * ((torusGalSynthL2 K V_ij : ℝ × ℝ → ℝ) q) ^ 2 ∂(cylMeas 1 a (π - a))) +
          ⟪wV, -(W_r - gwf_r)⟫|
      ≤ |(1 / 2 : ℝ) * ∫ q, w q.2 * cx q * ((torusGalSynthL2 K V_ij : ℝ × ℝ → ℝ) q) ^ 2 ∂(cylMeas 1 a (π - a))| +
          |⟪wV, -(W_r - gwf_r)⟫| := abs_add_le _ _
    _ ≤ C_sob * Mw * ε * √(torusGalDerivSq hlo hlt K r i j U) * √(torusGalNormSq hlo hlt K r r U) +
          Mw * √(torusGalDerivSq hlo hlt K r i j U) * ((2 : ℝ) ^ (i + j) * C_sob * ε * √(torusGalNormSq hlo hlt K r r U)) := by
        refine add_le_add hlead_term ?_
        calc |⟪wV, -(W_r - gwf_r)⟫|
            ≤ ‖wV‖ * ‖-(W_r - gwf_r)‖ := abs_real_inner_le_norm _ _
          _ ≤ Mw * √(torusGalDerivSq hlo hlt K r i j U) * ((2 : ℝ) ^ (i + j) * C_sob * ε * √(torusGalNormSq hlo hlt K r r U)) :=
              mul_le_mul hwV_norm (by rw [norm_neg]; exact hcomm_bd) (norm_nonneg _) (mul_nonneg hMw (Real.sqrt_nonneg _))
    _ = ((2 : ℝ) ^ (i + j) + 1) * C_sob * Mw * ε * √(torusGalDerivSq hlo hlt K r i j U) * √(torusGalNormSq hlo hlt K r r U) := by ring
    _ ≤ ((2 : ℝ) ^ r + 1) * C_sob * Mw * ε * √(torusGalDerivSq hlo hlt K r i j U) * √(torusGalNormSq hlo hlt K r r U) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hCsob_pos.le) hMw) hε)
          (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)

/-! ### Section 3B: `SquareTorus.HA` Restriction and `opD`/`opK` CLM Bounds (`‖k • (opD - |U|)‖ ≤ M_φ²`) -/

private lemma restrictEplus_memLp {a : ℝ} (ha0 : 0 < a) (u : L2E a (π - a)) :
    MemLp (u : ℝ → ℝ) 2 (SquareTorus.μA a) := by
  have hsub : Icc a (π - a) ⊆ symE a (π - a) := fun y hy => by
    rw [symE_eq_union ha0]; exact Or.inr hy
  exact SquareTorus.memLp_μA_iff.2 ((Lp.memLp u).mono_measure (Measure.restrict_mono hsub le_rfl))

/-- Bounded linear restriction `L2E a (π - a) →L[ℝ] SquareTorus.HA a` (`‖restrictEplusCLM u‖ ≤ √2 ‖u‖`,
and an exact isometry on odd or even functions!). -/
def restrictEplusCLM {a : ℝ} (ha0 : 0 < a) (ha : a < π / 2) :
    L2E a (π - a) →L[ℝ] SquareTorus.HA a := by
  have hsub : Icc a (π - a) ⊆ symE a (π - a) := fun y hy => by
    rw [symE_eq_union ha0]; exact Or.inr hy
  have hnorm : ∀ u : L2E a (π - a), ‖(restrictEplus_memLp ha0 u).toLp (u : ℝ → ℝ)‖ ≤ √2 * ‖u‖ := fun u => by
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, Real.sq_sqrt two_pos.le,
      SquareTorus.norm_sq_HA ha, ← real_inner_self_eq_norm_sq, L2.inner_def]
    have h1 : (∫ t in a..(π - a), ((restrictEplus_memLp ha0 u).toLp (u : ℝ → ℝ) : ℝ → ℝ) t ^ 2) =
        ∫ t in Icc a (π - a), (u : ℝ → ℝ) t ^ 2 := by
      rw [intervalIntegral.integral_of_le (by linarith), Measure.restrict_congr_set Ioc_ae_eq_Icc]
      refine integral_congr_ae ?_
      filter_upwards [SquareTorus.ae_μA_iff.1 (restrictEplus_memLp ha0 u).coeFn_toLp] with y hy; rw [hy]
    have h2 : (∫ t in symE a (π - a), ⟪(u : ℝ → ℝ) t, (u : ℝ → ℝ) t⟫) =
        ∫ t in symE a (π - a), (u : ℝ → ℝ) t ^ 2 := by
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      change ⟪(u : ℝ → ℝ) t, (u : ℝ → ℝ) t⟫ = (u : ℝ → ℝ) t ^ 2
      rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
    rw [h1, h2]
    refine mul_le_mul_of_nonneg_left ?_ two_pos.le
    have hu_sq : IntegrableOn (fun t => (u : ℝ → ℝ) t ^ 2) (symE a (π - a)) volume := by
      have hsq : (fun t => (u : ℝ → ℝ) t ^ 2) = (u : ℝ → ℝ) * (u : ℝ → ℝ) := funext fun t => sq _
      rw [hsq]; exact (Lp.memLp u).integrable_mul (Lp.memLp u)
    exact setIntegral_mono_set hu_sq (Eventually.of_forall fun _ => sq_nonneg _)
      (ae_subset.2 (by rw [sdiff_eq_empty.2 hsub, measure_empty]))
  exact LinearMap.mkContinuous
    { toFun := fun u => (restrictEplus_memLp ha0 u).toLp (u : ℝ → ℝ)
      map_add' := fun u v => by
        apply Lp.ext
        filter_upwards [(restrictEplus_memLp ha0 (u + v)).coeFn_toLp,
          Lp.coeFn_add ((restrictEplus_memLp ha0 u).toLp _) ((restrictEplus_memLp ha0 v).toLp _),
          (restrictEplus_memLp ha0 u).coeFn_toLp, (restrictEplus_memLp ha0 v).coeFn_toLp,
          SquareTorus.ae_μA_iff.2 (ae_mono (Measure.restrict_mono hsub le_rfl) (Lp.coeFn_add u v))]
          with y h1 h2 h3 h4 h5
        rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply]
      map_smul' := fun c u => by
        apply Lp.ext
        filter_upwards [(restrictEplus_memLp ha0 (c • u)).coeFn_toLp,
          Lp.coeFn_smul c ((restrictEplus_memLp ha0 u).toLp _),
          (restrictEplus_memLp ha0 u).coeFn_toLp,
          SquareTorus.ae_μA_iff.2 (ae_mono (Measure.restrict_mono hsub le_rfl) (Lp.coeFn_smul c u))]
          with y h1 h2 h3 h4
        dsimp only [RingHom.id_apply]
        rw [h1, h2, Pi.smul_apply, h3, h4, Pi.smul_apply] }
    (√2) hnorm

lemma restrictEplusCLM_coeFn {a : ℝ} (ha0 : 0 < a) (ha : a < π / 2) (u : L2E a (π - a)) :
    (restrictEplusCLM ha0 ha u : ℝ → ℝ) =ᵐ[SquareTorus.μA a] (u : ℝ → ℝ) :=
  (restrictEplus_memLp ha0 u).coeFn_toLp

/-- Exact isometry of `restrictEplusCLM` on two a.e.-odd or two a.e.-even `L2E` functions! -/
lemma restrictEplusCLM_inner_of_same_parity {a : ℝ} (ha0 : 0 < a) (ha : a < π / 2)
    {u v : L2E a (π - a)}
    (hsym : (∀ᵐ y ∂(volume.restrict (Icc a (π - a))), (u : ℝ → ℝ) (-y) * (v : ℝ → ℝ) (-y) = (u : ℝ → ℝ) y * (v : ℝ → ℝ) y)) :
    ⟪restrictEplusCLM ha0 ha u, restrictEplusCLM ha0 ha v⟫ = ⟪u, v⟫ := by
  rw [SquareTorus.ipA_eq ha, L2.inner_def]
  have h1 : (∫ t in a..(π - a), (restrictEplusCLM ha0 ha u : ℝ → ℝ) t * (restrictEplusCLM ha0 ha v : ℝ → ℝ) t) =
      ∫ t in Icc a (π - a), (u : ℝ → ℝ) t * (v : ℝ → ℝ) t := by
    rw [intervalIntegral.integral_of_le (by linarith), Measure.restrict_congr_set Ioc_ae_eq_Icc]
    refine integral_congr_ae ?_
    filter_upwards [SquareTorus.ae_μA_iff.1 (restrictEplusCLM_coeFn ha0 ha u),
      SquareTorus.ae_μA_iff.1 (restrictEplusCLM_coeFn ha0 ha v)] with y hu hv
    rw [hu, hv]
  have h2 : (∫ t in symE a (π - a), ⟪(u : ℝ → ℝ) t, (v : ℝ → ℝ) t⟫) =
      ∫ t in symE a (π - a), (u : ℝ → ℝ) t * (v : ℝ → ℝ) t := by
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    change ⟪(u : ℝ → ℝ) t, (v : ℝ → ℝ) t⟫ = (u : ℝ → ℝ) t * (v : ℝ → ℝ) t
    rw [real_inner_eq_re_inner]; simp only [RCLike.inner_apply, conj_trivial, RCLike.re_to_real]; ring
  rw [h1, h2]
  let f : ℝ → ℝ := fun t => (u : ℝ → ℝ) t * (v : ℝ → ℝ) t
  change 2 * ∫ t in Icc a (π - a), f t = ∫ t in symE a (π - a), f t
  have hE_eq : symE a (π - a) = Icc (-(π - a)) (-a) ∪ Icc a (π - a) := symE_eq_union ha0
  have hint_E : IntegrableOn f (Icc (-(π - a)) (-a) ∪ Icc a (π - a)) volume := by
    rw [← hE_eq]; exact (Lp.memLp u).integrable_mul (Lp.memLp v)
  have hdisj : Disjoint (Icc (-(π - a)) (-a)) (Icc a (π - a)) :=
    Set.disjoint_left.2 fun y h1 h2 => by linarith [h1.2, h2.1]
  rw [hE_eq, setIntegral_union hdisj measurableSet_Icc (hint_E.mono_set subset_union_left) (hint_E.mono_set subset_union_right)]
  have hneg_eq : (∫ t in Icc (-(π - a)) (-a), f t) = ∫ t in Icc a (π - a), f t := by
    rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc, ← Measure.restrict_congr_set Ioc_ae_eq_Icc,
      ← intervalIntegral.integral_of_le (by linarith : -(π - a) ≤ -a),
      ← intervalIntegral.integral_of_le (by linarith : a ≤ π - a)]
    have hcomp := intervalIntegral.integral_comp_neg f (a := a) (b := π - a)
    rw [← hcomp, intervalIntegral.integral_of_le (by linarith : a ≤ π - a),
      intervalIntegral.integral_of_le (by linarith : a ≤ π - a),
      Measure.restrict_congr_set Ioc_ae_eq_Icc]
    exact integral_congr_ae hsym
  rw [hneg_eq]; ring

/-- Multiplication by any continuous `w` on `Icc a (π - a)` as a CLM on `SquareTorus.HA a`. -/
def multOpHA {a : ℝ} (w : ℝ → ℝ) (hw : ContinuousOn w (Icc a (π - a))) :
    SquareTorus.HA a →L[ℝ] SquareTorus.HA a :=
  let hbd := (isCompact_Icc (a := a) (b := π - a)).exists_bound_of_continuousOn hw
  SquareTorus.multOpCont w hw (le_max_right hbd.choose 0)
    fun y hy => (Real.norm_eq_abs (w y) ▸ hbd.choose_spec y hy).trans (le_max_left _ _)

lemma multOpHA_apply_ae {a : ℝ} {w : ℝ → ℝ} (hw : ContinuousOn w (Icc a (π - a)))
    (x : SquareTorus.HA a) : ∀ᵐ y ∂(SquareTorus.μA a), (multOpHA w hw x : ℝ → ℝ) y = w y * x y := by
  unfold multOpHA; exact SquareTorus.multOpCont_apply_ae hw _ _ x

lemma multOpHA_symm {a : ℝ} {w : ℝ → ℝ} (hw : ContinuousOn w (Icc a (π - a)))
    (x y : SquareTorus.HA a) : ⟪multOpHA w hw x, y⟫ = ⟪x, multOpHA w hw y⟫ := by
  unfold multOpHA; exact (SquareTorus.multOpCont_symm hw _ _ x y).symm

lemma multOpHA_opNorm_le {a : ℝ} {w : ℝ → ℝ} (hw : ContinuousOn w (Icc a (π - a)))
    {M : ℝ} (hM : 0 ≤ M) (hw_bd : ∀ y ∈ Icc a (π - a), |w y| ≤ M) :
    ‖multOpHA w hw‖ ≤ M := by
  have heq : multOpHA w hw = SquareTorus.multOpCont w hw hM hw_bd := by
    ext x
    filter_upwards [multOpHA_apply_ae hw x, SquareTorus.multOpCont_apply_ae hw hM hw_bd x] with y h1 h2
    rw [h1, h2]
  rw [heq]; exact SquareTorus.multOpCont_opNorm_le hw hM hw_bd

/-- Bounded self-adjoint spectral operators `opDCLMTorus P k` and `opKCLMTorus P k` on `SquareTorus.HA a`,
matching `(torusShear P).opD k 0` and `(torusShear P).opK k 0` a.e. on `Icc a (π - a)`! -/
def opDCLMTorus {a : ℝ} (ha0 : 0 < a) (ha : a < π / 2) {P : Profile} (hP : P.IsTorus)
    (k : ℕ) (hk : 1 ≤ k) : SquareTorus.HA a →L[ℝ] SquareTorus.HA a :=
  let hU_cont : ContinuousOn (fun y => |torusU P y|) (Icc a (π - a)) :=
    ((torusU_contDiff_and_periodic hP).1.continuous.abs).continuousOn
  let hφ_cont : ContinuousOn P.φ (Icc a (π - a)) := hP.φ_smooth.continuous.continuousOn
  multOpHA (fun y => |torusU P y|) hU_cont -
    (multOpHA P.φ hφ_cont).comp
      ((SquareTorus.GevOp ha0 ha (k : ℝ) (by positivity)).comp (multOpHA P.φ hφ_cont))

def opKCLMTorus {a : ℝ} (ha0 : 0 < a) (ha : a < π / 2) {P : Profile} (hP : P.IsTorus)
    (k : ℕ) (hk : 1 ≤ k) : SquareTorus.HA a →L[ℝ] SquareTorus.HA a :=
  let hU_cont : ContinuousOn (fun y => |torusU P y|) (Icc a (π - a)) :=
    ((torusU_contDiff_and_periodic hP).1.continuous.abs).continuousOn
  let hφ_cont : ContinuousOn P.φ (Icc a (π - a)) := hP.φ_smooth.continuous.continuousOn
  multOpHA (fun y => |torusU P y|) hU_cont -
    (multOpHA P.φ hφ_cont).comp
      ((SquareTorus.GodOp ha0 ha (k : ℝ) (by positivity)).comp (multOpHA P.φ hφ_cont))

lemma opDCLMTorus_symm {a : ℝ} (ha0 : 0 < a) (ha : a < π / 2) {P : Profile} (hP : P.IsTorus)
    (k : ℕ) (hk : 1 ≤ k) (x y : SquareTorus.HA a) :
    ⟪opDCLMTorus ha0 ha hP k hk x, y⟫ = ⟪x, opDCLMTorus ha0 ha hP k hk y⟫ := by
  have hsub : ∀ z : SquareTorus.HA a, opDCLMTorus ha0 ha hP k hk z =
      multOpHA (fun y => |torusU P y|) ((torusU_contDiff_and_periodic hP).1.continuous.abs).continuousOn z -
        multOpHA P.φ hP.φ_smooth.continuous.continuousOn
          (SquareTorus.GevOp ha0 ha (k : ℝ) (by positivity) (multOpHA P.φ hP.φ_smooth.continuous.continuousOn z)) :=
    fun _ => rfl
  rw [hsub x, hsub y, inner_sub_left, inner_sub_right, multOpHA_symm _ x y, multOpHA_symm _ _ y,
    ← SquareTorus.GevOp_symm ha0 ha (κ := (k : ℝ)) (by positivity), multOpHA_symm _ x]

lemma opKCLMTorus_symm {a : ℝ} (ha0 : 0 < a) (ha : a < π / 2) {P : Profile} (hP : P.IsTorus)
    (k : ℕ) (hk : 1 ≤ k) (x y : SquareTorus.HA a) :
    ⟪opKCLMTorus ha0 ha hP k hk x, y⟫ = ⟪x, opKCLMTorus ha0 ha hP k hk y⟫ := by
  have hsub : ∀ z : SquareTorus.HA a, opKCLMTorus ha0 ha hP k hk z =
      multOpHA (fun y => |torusU P y|) ((torusU_contDiff_and_periodic hP).1.continuous.abs).continuousOn z -
        multOpHA P.φ hP.φ_smooth.continuous.continuousOn
          (SquareTorus.GodOp ha0 ha (k : ℝ) (by positivity) (multOpHA P.φ hP.φ_smooth.continuous.continuousOn z)) :=
    fun _ => rfl
  rw [hsub x, hsub y, inner_sub_left, inner_sub_right, multOpHA_symm _ x y, multOpHA_symm _ _ y,
    ← SquareTorus.GodOp_symm ha0 ha (κ := (k : ℝ)) (by positivity), multOpHA_symm _ x]

lemma opDCLMTorus_apply_ae {a : ℝ} (ha0 : 0 < a) (ha : a < π / 2) {P : Profile} (hP : P.IsTorus)
    (hlo_eq : P.lo = a) (hhi_eq : P.hi = π - a) (k : ℕ) (hk : 1 ≤ k) (x : SquareTorus.HA a) :
    (opDCLMTorus ha0 ha hP k hk x : ℝ → ℝ) =ᵐ[SquareTorus.μA a] (torusShear P).opD (k : ℝ) 0 x := by
  have hU_cont : ContinuousOn (fun y => |torusU P y|) (Icc a (π - a)) :=
    ((torusU_contDiff_and_periodic hP).1.continuous.abs).continuousOn
  have hφ_cont : ContinuousOn P.φ (Icc a (π - a)) := hP.φ_smooth.continuous.continuousOn
  set φx := multOpHA P.φ hφ_cont x
  filter_upwards [Lp.coeFn_sub (multOpHA (fun y => |torusU P y|) hU_cont x)
      (multOpHA P.φ hφ_cont (SquareTorus.GevOp ha0 ha (k : ℝ) (by positivity) φx)),
    multOpHA_apply_ae hU_cont x,
    multOpHA_apply_ae hφ_cont (SquareTorus.GevOp ha0 ha (k : ℝ) (by positivity) φx),
    SquareTorus.GevOp_apply_formula_ae ha0 ha (κ := (k : ℝ)) (by positivity) φx] with y hsub hU hφG hG
  change (multOpHA (fun y => |torusU P y|) hU_cont x -
      multOpHA P.φ hφ_cont (SquareTorus.GevOp ha0 ha (k : ℝ) (by positivity) φx) : SquareTorus.HA a) y = _
  rw [hsub, Pi.sub_apply, hU, hφG, hG]
  unfold Shear.opD Shear.UB Shear.Gev torusShear
  simp only [zero_mul, add_zero, hlo_eq, hhi_eq]
  congr 2
  rw [intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_of_le (by linarith),
    Measure.restrict_congr_set Ioc_ae_eq_Icc]
  refine integral_congr_ae ?_
  filter_upwards [SquareTorus.ae_μA_iff.1 (multOpHA_apply_ae hφ_cont x)] with z hz
  rw [hz]; rfl

lemma opKCLMTorus_apply_ae {a : ℝ} (ha0 : 0 < a) (ha : a < π / 2) {P : Profile} (hP : P.IsTorus)
    (hlo_eq : P.lo = a) (hhi_eq : P.hi = π - a) (k : ℕ) (hk : 1 ≤ k) (x : SquareTorus.HA a) :
    (opKCLMTorus ha0 ha hP k hk x : ℝ → ℝ) =ᵐ[SquareTorus.μA a] (torusShear P).opK (k : ℝ) 0 x := by
  have hU_cont : ContinuousOn (fun y => |torusU P y|) (Icc a (π - a)) :=
    ((torusU_contDiff_and_periodic hP).1.continuous.abs).continuousOn
  have hφ_cont : ContinuousOn P.φ (Icc a (π - a)) := hP.φ_smooth.continuous.continuousOn
  set φx := multOpHA P.φ hφ_cont x
  filter_upwards [Lp.coeFn_sub (multOpHA (fun y => |torusU P y|) hU_cont x)
      (multOpHA P.φ hφ_cont (SquareTorus.GodOp ha0 ha (k : ℝ) (by positivity) φx)),
    multOpHA_apply_ae hU_cont x,
    multOpHA_apply_ae hφ_cont (SquareTorus.GodOp ha0 ha (k : ℝ) (by positivity) φx),
    SquareTorus.GodOp_apply_formula_ae ha0 ha (κ := (k : ℝ)) (by positivity) φx] with y hsub hU hφG hG
  change (multOpHA (fun y => |torusU P y|) hU_cont x -
      multOpHA P.φ hφ_cont (SquareTorus.GodOp ha0 ha (k : ℝ) (by positivity) φx) : SquareTorus.HA a) y = _
  rw [hsub, Pi.sub_apply, hU, hφG, hG]
  unfold Shear.opK Shear.UB Shear.God torusShear
  simp only [zero_mul, add_zero, hlo_eq, hhi_eq]
  congr 2
  rw [intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_of_le (by linarith),
    Measure.restrict_congr_set Ioc_ae_eq_Icc]
  refine integral_congr_ae ?_
  filter_upwards [SquareTorus.ae_μA_iff.1 (multOpHA_apply_ae hφ_cont x)] with z hz
  rw [hz]; rfl

/-- **Uniform `1/k` nonlocal remainder bound for `opDCLMTorus` and `opKCLMTorus`:**
`‖k • (opDCLMTorus - |U|)‖ ≤ M_φ²` and `‖k • (opKCLMTorus - |U|)‖ ≤ M_φ²` uniformly in `k ≥ 1` and `P`! -/
theorem opD_opK_sub_U_opNorm_le {a : ℝ} (ha0 : 0 < a) (ha : a < π / 2) {P : Profile} (hP : P.IsTorus)
    {Mφ : ℝ} (hMφ : 0 ≤ Mφ) (hφ_bd : ∀ y ∈ Icc a (π - a), |P.φ y| ≤ Mφ)
    (k : ℕ) (hk : 1 ≤ k) :
    let hU_cont : ContinuousOn (fun y => |torusU P y|) (Icc a (π - a)) :=
      ((torusU_contDiff_and_periodic hP).1.continuous.abs).continuousOn
    (k : ℝ) * ‖opDCLMTorus ha0 ha hP k hk - multOpHA (fun y => |torusU P y|) hU_cont‖ ≤ Mφ ^ 2 ∧
    (k : ℝ) * ‖opKCLMTorus ha0 ha hP k hk - multOpHA (fun y => |torusU P y|) hU_cont‖ ≤ Mφ ^ 2 := by
  intro hU_cont
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hφ_cont : ContinuousOn P.φ (Icc a (π - a)) := hP.φ_smooth.continuous.continuousOn
  have hφ_op : ‖multOpHA P.φ hφ_cont‖ ≤ Mφ :=
    multOpHA_opNorm_le hφ_cont hMφ hφ_bd
  have hGev_op : ‖SquareTorus.GevOp ha0 ha (k : ℝ) hk_pos‖ ≤ 1 / (k : ℝ) :=
    SquareTorus.GevOp_opNorm_le ha0 ha hk_pos
  have hGod_op : ‖SquareTorus.GodOp ha0 ha (k : ℝ) hk_pos‖ ≤ 1 / (k : ℝ) := by
    unfold SquareTorus.GodOp
    exact LinearMap.mkContinuous_norm_le _ (by positivity) _
  constructor
  · have hsub : opDCLMTorus ha0 ha hP k hk - multOpHA (fun y => |torusU P y|) hU_cont =
        -((multOpHA P.φ hφ_cont).comp
          ((SquareTorus.GevOp ha0 ha (k : ℝ) hk_pos).comp (multOpHA P.φ hφ_cont))) := by
      unfold opDCLMTorus; exact sub_sub_cancel_left _ _
    rw [hsub, norm_neg]
    calc (k : ℝ) * ‖(multOpHA P.φ hφ_cont).comp
            ((SquareTorus.GevOp ha0 ha (k : ℝ) hk_pos).comp (multOpHA P.φ hφ_cont))‖
        ≤ (k : ℝ) * (‖multOpHA P.φ hφ_cont‖ *
            (‖SquareTorus.GevOp ha0 ha (k : ℝ) hk_pos‖ * ‖multOpHA P.φ hφ_cont‖)) := by
          refine mul_le_mul_of_nonneg_left ((ContinuousLinearMap.opNorm_comp_le _ _).trans ?_) hk_pos.le
          exact mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
      _ ≤ (k : ℝ) * (Mφ * ((1 / (k : ℝ)) * Mφ)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul hφ_op (mul_le_mul hGev_op hφ_op (norm_nonneg _) (by positivity))
            (by positivity) hMφ) hk_pos.le
      _ = Mφ ^ 2 := by field_simp [hk_pos.ne']
  · have hsub : opKCLMTorus ha0 ha hP k hk - multOpHA (fun y => |torusU P y|) hU_cont =
        -((multOpHA P.φ hφ_cont).comp
          ((SquareTorus.GodOp ha0 ha (k : ℝ) hk_pos).comp (multOpHA P.φ hφ_cont))) := by
      unfold opKCLMTorus; exact sub_sub_cancel_left _ _
    rw [hsub, norm_neg]
    calc (k : ℝ) * ‖(multOpHA P.φ hφ_cont).comp
            ((SquareTorus.GodOp ha0 ha (k : ℝ) hk_pos).comp (multOpHA P.φ hφ_cont))‖
        ≤ (k : ℝ) * (‖multOpHA P.φ hφ_cont‖ *
            (‖SquareTorus.GodOp ha0 ha (k : ℝ) hk_pos‖ * ‖multOpHA P.φ hφ_cont‖)) := by
          refine mul_le_mul_of_nonneg_left ((ContinuousLinearMap.opNorm_comp_le _ _).trans ?_) hk_pos.le
          exact mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
      _ ≤ (k : ℝ) * (Mφ * ((1 / (k : ℝ)) * Mφ)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul hφ_op (mul_le_mul hGod_op hφ_op (norm_nonneg _) (by positivity))
            (by positivity) hMφ) hk_pos.le
      _ = Mφ ^ 2 := by field_simp [hk_pos.ne']

/-! ### Section 3C: `gkerTModeCLM`, `flatT0GalCLM`, `flatLTGalCLM`, Triangular `L²` Bounds, and Modewise `opD`/`opK` -/

/-- Zero-extension of a function on `symE a (π - a)` to `ℝ`. -/
private def extSymE (a : ℝ) (f : ℝ → ℝ) (y : ℝ) : ℝ :=
  if y ∈ symE a (π - a) then f y else 0

private lemma contOn_memLp_compact {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set ℝ} (hs_comp : IsCompact s) (hs_meas : MeasurableSet s)
    {f : ℝ → E} (hf : ContinuousOn f s) : MemLp f 2 (volume.restrict s) := by
  have : IsFiniteMeasure (volume.restrict s) := ⟨by rw [Measure.restrict_apply_univ]; exact hs_comp.measure_lt_top⟩
  obtain ⟨M, hM⟩ := hs_comp.exists_bound_of_continuousOn hf
  exact MemLp.of_bound (hf.aestronglyMeasurable hs_meas) (max M 0)
    ((ae_restrict_mem hs_meas).mono fun y hy => (hM y hy).trans (le_max_left M 0))

private lemma extSymE_memLp_pi {a : ℝ} (hlo : 0 < a) {f : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (symE a (π - a)))) :
    MemLp (extSymE a f) 2 (volume.restrict (Icc (-π) π)) := by
  have hsub : symE a (π - a) ⊆ Icc (-π) π := fun y hy => by
    have ⟨h1, h2⟩ := abs_le.1 hy.2; exact ⟨by linarith, by linarith⟩
  have hind : extSymE a f = (symE a (π - a)).indicator f := by
    ext y; simp [extSymE, Set.indicator]
  rw [hind]
  refine (memLp_indicator_iff_restrict (measurableSet_symE hlo).nullMeasurableSet).2 ?_
  rw [Measure.restrict_restrict (measurableSet_symE hlo), inter_eq_left.2 hsub]
  exact hf

private lemma integral_extSymE_pi {a : ℝ} (hlo : 0 < a) (f : ℝ → ℝ) :
    (∫ y in (-π)..π, extSymE a f y) = ∫ y in symE a (π - a), f y := by
  have hsub : symE a (π - a) ⊆ Icc (-π) π := fun y hy => by
    have ⟨h1, h2⟩ := abs_le.1 hy.2; exact ⟨by linarith, by linarith⟩
  rw [intervalIntegral.integral_of_le (by linarith [pi_pos]), Measure.restrict_congr_set Ioc_ae_eq_Icc]
  have hind : extSymE a f = (symE a (π - a)).indicator f := by
    ext y; simp [extSymE, Set.indicator]
  rw [hind, integral_indicator (measurableSet_symE hlo), Measure.restrict_restrict (measurableSet_symE hlo),
    inter_eq_left.2 hsub]

private lemma fcoeff_extSymE_sq_sum {a : ℝ} (hlo : 0 < a) {f : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (symE a (π - a)))) :
    HasSum (fun n : ℤ => ‖WaveFourier.fcoeff (fun y => (extSymE a f y : ℂ)) n‖ ^ 2)
      ((2 * π)⁻¹ * ∫ y in symE a (π - a), f y ^ 2) := by
  have hf_pi : MemLp (fun y => (extSymE a f y : ℂ)) 2 (volume.restrict (Icc (-π) π)) :=
    (extSymE_memLp_pi hlo hf).mono
      (Complex.continuous_ofReal.comp_aestronglyMeasurable (extSymE_memLp_pi hlo hf).aestronglyMeasurable)
      (Eventually.of_forall fun _ => by simp)
  have hpar := WaveFourier.hasSum_sq_fcoeff hf_pi
  have hsq_eq : (∫ y in (-π)..π, ‖(extSymE a f y : ℂ)‖ ^ 2) = ∫ y in symE a (π - a), f y ^ 2 := by
    have hfun : (fun y => ‖(extSymE a f y : ℂ)‖ ^ 2) = extSymE a (fun y => f y ^ 2) := funext fun y => by
      dsimp only [extSymE]; split_ifs <;> simp
    rw [hfun, integral_extSymE_pi hlo]
  rwa [hsq_eq] at hpar

private lemma iteratedDeriv_pStrip_eq_zero_at_bd {a : ℝ} (hlo : 0 < a) (hlt : a < π - a)
    {P : Profile} (hP : P.IsTorus) (hlo_eq : P.lo = a) (hhi_eq : P.hi = π - a) (l : ℕ) :
    iteratedDeriv l (pStrip P) a = 0 ∧ iteratedDeriv l (pStrip P) (π - a) = 0 ∧
    iteratedDeriv l (pStrip P) (-a) = 0 ∧ iteratedDeriv l (pStrip P) (-(π - a)) = 0 := by
  have hp_zero_off : ∀ y, y ∈ Ioo (-a) a ∪ Ioo (π - a) π ∪ Ioo (-π) (-(π - a)) → pStrip P y = 0 := by
    intro y hy
    have habs : |y| ≤ π := by
      rcases hy with (⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩ <;> rw [abs_le] <;> constructor <;> linarith
    rw [pStrip_eq_p_of_abs_le habs, Profile.p]
    have hφ0 : P.φ y = 0 := by
      rcases hy with (⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩
      · by_cases hy0 : 0 ≤ y
        · exact hP.φ_zero y ⟨hy0, by linarith⟩ (fun h => by linarith [h.1, hlo_eq])
        · rw [← hP.φ_even y]
          exact hP.φ_zero (-y) ⟨by linarith, by linarith⟩ (fun h => by linarith [h.1, hlo_eq])
      · exact hP.φ_zero y ⟨by linarith, h2.le⟩ (fun h => by linarith [h.2, hhi_eq])
      · rw [← hP.φ_even y]
        exact hP.φ_zero (-y) ⟨by linarith, by linarith⟩ (fun h => by linarith [h.2, hhi_eq])
    simp [hφ0]
  have hvanish_on : ∀ {u v : ℝ}, u < v → Ioo u v ⊆ Ioo (-a) a ∪ Ioo (π - a) π ∪ Ioo (-π) (-(π - a)) →
      ∀ y ∈ Ioo u v, iteratedDeriv l (pStrip P) y = 0 := fun {u v} _ hsub y hy => by
    have hev : pStrip P =ᶠ[𝓝 y] fun _ => (0 : ℝ) :=
      Filter.eventuallyEq_iff_exists_mem.2 ⟨Ioo u v, isOpen_Ioo.mem_nhds hy, fun z hz => hp_zero_off z (hsub hz)⟩
    rw [hev.iteratedDeriv_eq l]; simp
  have hcont : Continuous (iteratedDeriv l (pStrip P)) :=
    (contDiff_infty_iteratedDeriv_1d (pStrip_contDiff hP) l).continuous
  have hlim_zero : ∀ {u v x₀ : ℝ}, u < v → (x₀ = u ∨ x₀ = v) →
      Ioo u v ⊆ Ioo (-a) a ∪ Ioo (π - a) π ∪ Ioo (-π) (-(π - a)) →
      iteratedDeriv l (pStrip P) x₀ = 0 := fun {u v x₀} huv hx₀ hsub => by
    have hmem : x₀ ∈ closure (Ioo u v) := by
      rw [closure_Ioo huv.ne]; rcases hx₀ with rfl | rfl <;> simp [huv.le]
    have hclosed : IsClosed {y | iteratedDeriv l (pStrip P) y = 0} :=
      isClosed_eq hcont continuous_const
    exact closure_minimal (fun y hy => hvanish_on huv hsub y hy) hclosed hmem
  refine ⟨hlim_zero (by linarith) (Or.inr rfl) (fun _ h => Or.inl (Or.inl h)),
    hlim_zero (by linarith) (Or.inl rfl) (fun _ h => Or.inl (Or.inr h)),
    hlim_zero (by linarith) (Or.inl rfl) (fun _ h => Or.inl (Or.inl h)),
    hlim_zero (by linarith) (Or.inr rfl) (fun _ h => Or.inr h)⟩

private lemma fcoeff_iteratedDeriv_test1D {a : ℝ} (hlo : 0 < a) (_hlt : a < π - a)
    {φ : ℝ → ℝ} (hφ : IsTest1D a (π - a) φ) (t : ℕ) (n : ℤ) :
    WaveFourier.fcoeff (fun y => ((iteratedDeriv t φ y : ℝ) : ℂ)) n =
      (Complex.I * (n : ℂ)) ^ t * WaveFourier.fcoeff (fun y => (φ y : ℂ)) n := by
  have hstep : ∀ (ψ : ℝ → ℝ), IsTest1D a (π - a) ψ →
      WaveFourier.fcoeff (fun y => ((deriv ψ y : ℝ) : ℂ)) n =
        (Complex.I * (n : ℂ)) * WaveFourier.fcoeff (fun y => (ψ y : ℂ)) n := fun ψ hψ => by
    obtain ⟨hψ_cd, δ, hδ, hψ_supp⟩ := hψ
    have hψ_pi : ψ π = 0 := hψ_supp π (Or.inr (by rw [abs_of_pos pi_pos]; linarith))
    have hψ_npi : ψ (-π) = 0 := hψ_supp (-π) (Or.inr (by rw [abs_neg, abs_of_pos pi_pos]; linarith))
    unfold WaveFourier.fcoeff
    rw [← mul_assoc, mul_comm (Complex.I * (n : ℂ)), mul_assoc]
    congr 1
    have hd_e : ∀ y ∈ uIcc (-π) π,
        HasDerivAt (fun t : ℝ => Complex.exp (-Complex.I * (n : ℂ) * (t : ℂ)))
          ((-Complex.I * (n : ℂ)) * Complex.exp (-Complex.I * (n : ℂ) * (y : ℂ))) y := fun y _ => by
      have h1 : HasDerivAt (fun t : ℝ => -Complex.I * (n : ℂ) * (t : ℂ)) (-Complex.I * (n : ℂ)) y := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := y)).const_mul (-Complex.I * (n : ℂ))
      simpa [mul_comm] using h1.cexp
    have hd_ψ : ∀ y ∈ uIcc (-π) π, HasDerivAt (fun t : ℝ => (ψ t : ℂ)) ((deriv ψ y : ℝ) : ℂ) y := fun y _ =>
      ((hψ_cd.differentiable (by simp) y).hasDerivAt).ofReal_comp
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hd_ψ hd_e
      ((Complex.continuous_ofReal.comp (hψ_cd.continuous_deriv (by simp))).intervalIntegrable _ _)
      ((continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))).intervalIntegrable _ _)
    rw [hψ_pi, hψ_npi, Complex.ofReal_zero, zero_mul, zero_mul, sub_self] at hibp
    have hpull : (∫ y in (-π)..π, (ψ y : ℂ) * ((-Complex.I * (n : ℂ)) * Complex.exp (-Complex.I * (n : ℂ) * (y : ℂ)))) =
        -(Complex.I * (n : ℂ)) * ∫ y in (-π)..π, (ψ y : ℂ) * Complex.exp (-Complex.I * (n : ℂ) * (y : ℂ)) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun y _ => by ring
    rw [hpull] at hibp
    have hgoal : (∫ y in (-π)..π, ((deriv ψ y : ℝ) : ℂ) * Complex.exp (-Complex.I * (n : ℂ) * (y : ℂ))) =
        (Complex.I * (n : ℂ)) * ∫ y in (-π)..π, (ψ y : ℂ) * Complex.exp (-Complex.I * (n : ℂ) * (y : ℂ)) := by
      linear_combination hibp
    exact hgoal
  have hisTest_iter : ∀ k : ℕ, IsTest1D a (π - a) (iteratedDeriv k φ) := fun k => by
    obtain ⟨hφ_cd, δ, hδ, hφ_supp⟩ := hφ
    refine ⟨contDiff_infty_iteratedDeriv_1d hφ_cd k, δ / 2, by linarith, fun y hy => ?_⟩
    have hsub : Ioo (y - δ / 2) (y + δ / 2) ⊆ {z | |z| ≤ a + δ ∨ π - a - δ ≤ |z|} := fun z hz => by
      have hdist : |z - y| < δ / 2 := abs_lt.2 ⟨by linarith [hz.1], by linarith [hz.2]⟩
      rcases hy with h1 | h2
      · left; have := abs_sub_abs_le_abs_sub z y; linarith
      · right; have := abs_sub_abs_le_abs_sub y z; rw [abs_sub_comm] at this; linarith
    have hev : φ =ᶠ[𝓝 y] fun _ => (0 : ℝ) :=
      Filter.eventuallyEq_iff_exists_mem.2 ⟨Ioo (y - δ / 2) (y + δ / 2),
        isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩, fun z hz => hφ_supp z (hsub hz)⟩
    rw [hev.iteratedDeriv_eq k]; simp
  induction t with
  | zero => simp [iteratedDeriv_zero]
  | succ t ih =>
    rw [iteratedDeriv_succ, hstep _ (hisTest_iter t), ih, pow_succ']; ring

private lemma integral_cexp_antideriv_ibp {y₀ y : ℝ} {g : ℝ → ℝ}
    (hg : IntervalIntegrable g volume y₀ y) (c : ℝ) (n : ℤ)
    (h0 : c = 0) (h1 : c + ∫ t in y₀..y, g t = 0) :
    (∫ t in y₀..y, (g t : ℂ) * Complex.exp (-Complex.I * (n : ℂ) * (t : ℂ))) =
      (Complex.I * (n : ℂ)) * ∫ t in y₀..y, ((c + ∫ s in y₀..t, g s : ℝ) : ℂ) *
        Complex.exp (-Complex.I * (n : ℂ) * (t : ℂ)) := by
  subst h0
  have hcos_cd : ContDiff ℝ ∞ (fun t : ℝ => Real.cos ((n : ℝ) * t)) :=
    Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)
  have hsin_cd : ContDiff ℝ ∞ (fun t : ℝ => -Real.sin ((n : ℝ) * t)) :=
    (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).neg
  have hcos_pr := integral_product_rule_antideriv hcos_cd hg 0
  have hsin_pr := integral_product_rule_antideriv hsin_cd hg 0
  rw [h1, mul_zero, mul_zero, sub_self] at hcos_pr hsin_pr
  have hd_cos : ∀ t : ℝ, deriv (fun s => Real.cos ((n : ℝ) * s)) t = -(n : ℝ) * Real.sin ((n : ℝ) * t) := fun t => by
    have := ((Real.hasDerivAt_cos ((n : ℝ) * t)).comp t ((hasDerivAt_id t).const_mul (n : ℝ))).deriv
    simp [mul_one, mul_comm, neg_mul]
  have hd_sin : ∀ t : ℝ, deriv (fun s => -Real.sin ((n : ℝ) * s)) t = -(n : ℝ) * Real.cos ((n : ℝ) * t) := fun t => by
    have := (((Real.hasDerivAt_sin ((n : ℝ) * t)).comp t ((hasDerivAt_id t).const_mul (n : ℝ))).neg).deriv
    simp [mul_one, mul_comm, neg_mul]
  have hg_uIcc : IntegrableOn g (uIcc y₀ y) volume := by
    rw [intervalIntegrable_iff] at hg
    have hae : (uIoc y₀ y : Set ℝ) =ᵐ[volume] uIcc y₀ y := Ioc_ae_eq_Icc
    unfold IntegrableOn
    rwa [← Measure.restrict_congr_set hae]
  have hF_cont : ContinuousOn (fun t => (0 : ℝ) + ∫ s in y₀..t, g s) (uIcc y₀ y) :=
    continuousOn_const.add (intervalIntegral.continuousOn_primitive_interval hg_uIcc)
  have h1c : IntervalIntegrable (fun t => -(n : ℝ) * Real.sin ((n : ℝ) * t) * ((0 : ℝ) + ∫ s in y₀..t, g s)) volume y₀ y :=
    (((continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))).continuousOn).mul hF_cont).intervalIntegrable
  have h2c : IntervalIntegrable (fun t => Real.cos ((n : ℝ) * t) * g t) volume y₀ y :=
    hg.continuousOn_mul (Real.continuous_cos.comp (continuous_const.mul continuous_id)).continuousOn
  have h1s : IntervalIntegrable (fun t => -(n : ℝ) * Real.cos ((n : ℝ) * t) * ((0 : ℝ) + ∫ s in y₀..t, g s)) volume y₀ y :=
    (((continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).continuousOn).mul hF_cont).intervalIntegrable
  have h2s : IntervalIntegrable (fun t => -Real.sin ((n : ℝ) * t) * g t) volume y₀ y :=
    hg.continuousOn_mul (Real.continuous_sin.comp (continuous_const.mul continuous_id)).neg.continuousOn
  simp_rw [hd_cos] at hcos_pr
  simp_rw [hd_sin] at hsin_pr
  rw [intervalIntegral.integral_add h1c h2c] at hcos_pr
  rw [intervalIntegral.integral_add h1s h2s] at hsin_pr
  have hre : (∫ t in y₀..y, Real.cos ((n : ℝ) * t) * g t) =
      (n : ℝ) * ∫ t in y₀..y, Real.sin ((n : ℝ) * t) * ((0 : ℝ) + ∫ s in y₀..t, g s) := by
    have hpull : (∫ t in y₀..y, -(n : ℝ) * Real.sin ((n : ℝ) * t) * ((0 : ℝ) + ∫ s in y₀..t, g s)) =
        -(n : ℝ) * ∫ t in y₀..y, Real.sin ((n : ℝ) * t) * ((0 : ℝ) + ∫ s in y₀..t, g s) := by
      rw [← intervalIntegral.integral_const_mul]; refine intervalIntegral.integral_congr fun t _ => by ring
    linarith [hcos_pr, hpull]
  have him : (∫ t in y₀..y, -Real.sin ((n : ℝ) * t) * g t) =
      (n : ℝ) * ∫ t in y₀..y, Real.cos ((n : ℝ) * t) * ((0 : ℝ) + ∫ s in y₀..t, g s) := by
    have hpull : (∫ t in y₀..y, -(n : ℝ) * Real.cos ((n : ℝ) * t) * ((0 : ℝ) + ∫ s in y₀..t, g s)) =
        -(n : ℝ) * ∫ t in y₀..y, Real.cos ((n : ℝ) * t) * ((0 : ℝ) + ∫ s in y₀..t, g s) := by
      rw [← intervalIntegral.integral_const_mul]; refine intervalIntegral.integral_congr fun t _ => by ring
    linarith [hsin_pr, hpull]
  have hexp_split : ∀ t : ℝ, Complex.exp (-Complex.I * (n : ℂ) * (t : ℂ)) =
      (Real.cos ((n : ℝ) * t) : ℂ) + (-Real.sin ((n : ℝ) * t) : ℂ) * Complex.I := fun t => by
    rw [show -Complex.I * (n : ℂ) * (t : ℂ) = (((-(n : ℝ) * t : ℝ) : ℂ)) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, neg_mul, Real.cos_neg, Real.sin_neg,
      Complex.ofReal_neg]
  have hint_g_re : IntervalIntegrable (fun t => g t * Real.cos ((n : ℝ) * t)) volume y₀ y :=
    hg.mul_continuousOn (Real.continuous_cos.comp (continuous_const.mul continuous_id)).continuousOn
  have hint_g_im : IntervalIntegrable (fun t => g t * (-Real.sin ((n : ℝ) * t))) volume y₀ y :=
    hg.mul_continuousOn (Real.continuous_sin.comp (continuous_const.mul continuous_id)).neg.continuousOn
  have hint_F_re : IntervalIntegrable (fun t => ((0 : ℝ) + ∫ s in y₀..t, g s) * Real.cos ((n : ℝ) * t)) volume y₀ y :=
    (hF_cont.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id)).continuousOn).intervalIntegrable
  have hint_F_im : IntervalIntegrable (fun t => ((0 : ℝ) + ∫ s in y₀..t, g s) * (-Real.sin ((n : ℝ) * t))) volume y₀ y :=
    (hF_cont.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id)).neg.continuousOn).intervalIntegrable
  have hofR : ∀ {f : ℝ → ℝ}, IntervalIntegrable f volume y₀ y →
      IntervalIntegrable (fun t => (f t : ℂ)) volume y₀ y := fun h =>
    ⟨Complex.ofRealCLM.integrable_comp h.1, Complex.ofRealCLM.integrable_comp h.2⟩
  have hLHS : (∫ t in y₀..y, (g t : ℂ) * Complex.exp (-Complex.I * (n : ℂ) * (t : ℂ))) =
      ((∫ t in y₀..y, g t * Real.cos ((n : ℝ) * t) : ℝ) : ℂ) +
      ((∫ t in y₀..y, g t * (-Real.sin ((n : ℝ) * t)) : ℝ) : ℂ) * Complex.I := by
    have hcongr : ∀ t : ℝ, (g t : ℂ) * Complex.exp (-Complex.I * (n : ℂ) * (t : ℂ)) =
        ((g t * Real.cos ((n : ℝ) * t) : ℝ) : ℂ) + ((g t * (-Real.sin ((n : ℝ) * t)) : ℝ) : ℂ) * Complex.I := fun t => by
      rw [hexp_split t]; push_cast; ring
    simp_rw [hcongr]
    rw [intervalIntegral.integral_add (hofR hint_g_re) ((hofR hint_g_im).mul_const Complex.I),
      intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal]
  have hRHS : (∫ t in y₀..y, (((0 : ℝ) + ∫ s in y₀..t, g s : ℝ) : ℂ) * Complex.exp (-Complex.I * (n : ℂ) * (t : ℂ))) =
      ((∫ t in y₀..y, ((0 : ℝ) + ∫ s in y₀..t, g s) * Real.cos ((n : ℝ) * t) : ℝ) : ℂ) +
      ((∫ t in y₀..y, ((0 : ℝ) + ∫ s in y₀..t, g s) * (-Real.sin ((n : ℝ) * t)) : ℝ) : ℂ) * Complex.I := by
    have hcongr : ∀ t : ℝ, (((0 : ℝ) + ∫ s in y₀..t, g s : ℝ) : ℂ) * Complex.exp (-Complex.I * (n : ℂ) * (t : ℂ)) =
        ((((0 : ℝ) + ∫ s in y₀..t, g s) * Real.cos ((n : ℝ) * t) : ℝ) : ℂ) +
          ((((0 : ℝ) + ∫ s in y₀..t, g s) * (-Real.sin ((n : ℝ) * t)) : ℝ) : ℂ) * Complex.I := fun t => by
      rw [hexp_split t]; push_cast; ring
    simp_rw [hcongr]
    rw [intervalIntegral.integral_add (hofR hint_F_re) ((hofR hint_F_im).mul_const Complex.I),
      intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal]
  rw [hLHS, hRHS]
  have hre' : (∫ t in y₀..y, g t * Real.cos ((n : ℝ) * t)) =
      -(n : ℝ) * ∫ t in y₀..y, ((0 : ℝ) + ∫ s in y₀..t, g s) * (-Real.sin ((n : ℝ) * t)) := by
    rw [show (∫ t in y₀..y, g t * Real.cos ((n : ℝ) * t)) = ∫ t in y₀..y, Real.cos ((n : ℝ) * t) * g t from
      intervalIntegral.integral_congr fun t _ => mul_comm _ _, hre, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun t _ => by ring
  have him' : (∫ t in y₀..y, g t * (-Real.sin ((n : ℝ) * t))) =
      (n : ℝ) * ∫ t in y₀..y, ((0 : ℝ) + ∫ s in y₀..t, g s) * Real.cos ((n : ℝ) * t) := by
    rw [show (∫ t in y₀..y, g t * (-Real.sin ((n : ℝ) * t))) = ∫ t in y₀..y, -Real.sin ((n : ℝ) * t) * g t from
      intervalIntegral.integral_congr fun t _ => mul_comm _ _, him, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun t _ => by ring
  rw [hre', him']; push_cast; ring_nf; rw [Complex.I_sq]; ring

private lemma fcoeff_mulP_derivRep {a : ℝ} (hlo : 0 < a) (hlt : a < π - a)
    {P : Profile} (hP : P.IsTorus) (hlo_eq : P.lo = a) (hhi_eq : P.hi = π - a)
    {r : ℕ} (w : H1D a (π - a) r) :
    let hw := H1D.mulSmoothCLM hlo hlt r (pStrip P) (pStrip_contDiff hP) w
    ∀ (t : ℕ) (_ht : t < r) (n : ℤ),
      WaveFourier.fcoeff (fun y => (extSymE a (H1D.derivRep a (π - a) r hw t) y : ℂ)) n =
        (Complex.I * (n : ℂ)) ^ t *
          WaveFourier.fcoeff (fun y => (extSymE a (H1D.derivRep a (π - a) r hw 0) y : ℂ)) n := by
  intro hw t ht n
  have hbd_zero : ∀ k < r,
      H1D.derivRep a (π - a) r hw k a = 0 ∧ H1D.derivRep a (π - a) r hw k (π - a) = 0 ∧
      H1D.derivRep a (π - a) r hw k (-a) = 0 ∧ H1D.derivRep a (π - a) r hw k (-(π - a)) = 0 := fun k hk => by
    have hrep := (H1D.mulSmoothCLM_derivRep hlo hlt r (pStrip P) (pStrip_contDiff hP) w k (le_of_lt hk)).2 hk
    have ha_m : a ∈ symE a (π - a) := ⟨by rw [abs_of_pos hlo], by rw [abs_of_pos hlo]; exact hlt.le⟩
    have hhi_m : π - a ∈ symE a (π - a) := ⟨by rw [abs_of_pos (hlo.trans hlt)]; exact hlt.le, by rw [abs_of_pos (hlo.trans hlt)]⟩
    have hna_m : -a ∈ symE a (π - a) := ⟨by rw [abs_neg, abs_of_pos hlo], by rw [abs_neg, abs_of_pos hlo]; exact hlt.le⟩
    have hnhi_m : -(π - a) ∈ symE a (π - a) := ⟨by rw [abs_neg, abs_of_pos (hlo.trans hlt)]; exact hlt.le, by rw [abs_neg, abs_of_pos (hlo.trans hlt)]⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hrep a ha_m]; exact Finset.sum_eq_zero fun j _ => by
        rw [(iteratedDeriv_pStrip_eq_zero_at_bd hlo hlt hP hlo_eq hhi_eq (k - j)).1, mul_zero, zero_mul]
    · rw [hrep (π - a) hhi_m]; exact Finset.sum_eq_zero fun j _ => by
        rw [(iteratedDeriv_pStrip_eq_zero_at_bd hlo hlt hP hlo_eq hhi_eq (k - j)).2.1, mul_zero, zero_mul]
    · rw [hrep (-a) hna_m]; exact Finset.sum_eq_zero fun j _ => by
        rw [(iteratedDeriv_pStrip_eq_zero_at_bd hlo hlt hP hlo_eq hhi_eq (k - j)).2.2.1, mul_zero, zero_mul]
    · rw [hrep (-(π - a)) hnhi_m]; exact Finset.sum_eq_zero fun j _ => by
        rw [(iteratedDeriv_pStrip_eq_zero_at_bd hlo hlt hP hlo_eq hhi_eq (k - j)).2.2.2, mul_zero, zero_mul]
  induction t with
  | zero => simp
  | succ t ih =>
    have ht_lt : t < r := Nat.lt_of_succ_lt ht
    rw [pow_succ', mul_assoc, ← ih ht_lt]
    unfold WaveFourier.fcoeff
    rw [← mul_assoc, mul_comm (Complex.I * (n : ℂ)), mul_assoc]
    congr 1
    have hsub : symE a (π - a) ⊆ Icc (-π) π := fun y hy => by
      have ⟨h1, h2⟩ := abs_le.1 hy.2; exact ⟨by linarith, by linarith⟩
    have hsplit_int : ∀ (f : ℝ → ℝ), IntegrableOn f (symE a (π - a)) volume →
        (∫ y in (-π)..π, (extSymE a f y : ℂ) * Complex.exp (-Complex.I * (n : ℂ) * (y : ℂ))) =
          (∫ y in (-(π - a))..(-a), (f y : ℂ) * Complex.exp (-Complex.I * (n : ℂ) * (y : ℂ))) +
          (∫ y in a..(π - a), (f y : ℂ) * Complex.exp (-Complex.I * (n : ℂ) * (y : ℂ))) := fun f hf_int => by
      have hdisj : Disjoint (Icc (-(π - a)) (-a)) (Icc a (π - a)) :=
        Set.disjoint_left.2 fun y h1 h2 => by linarith [h1.2, h2.1]
      rw [intervalIntegral.integral_of_le (by linarith [pi_pos]), Measure.restrict_congr_set Ioc_ae_eq_Icc]
      have hind : (fun y => (extSymE a f y : ℂ) * Complex.exp (-Complex.I * (n : ℂ) * (y : ℂ))) =
          (symE a (π - a)).indicator (fun y => (f y : ℂ) * Complex.exp (-Complex.I * (n : ℂ) * (y : ℂ))) := by
        ext y; by_cases hy : y ∈ symE a (π - a) <;> simp [extSymE, hy]
      have hint : IntegrableOn (fun y => (f y : ℂ) * Complex.exp (-Complex.I * (n : ℂ) * (y : ℂ)))
          (Icc (-(π - a)) (-a) ∪ Icc a (π - a)) volume := by
        rw [← symE_eq_union hlo]
        refine (Complex.ofRealCLM.integrable_comp hf_int).norm.mono'
          ((Complex.continuous_ofReal.comp_aestronglyMeasurable hf_int.aestronglyMeasurable).mul
            (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable) ?_
        refine Eventually.of_forall fun y => ?_
        rw [norm_mul, show -Complex.I * (n : ℂ) * (y : ℂ) = (((-(n : ℝ) * y : ℝ) : ℂ)) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, mul_one]; exact le_rfl
      rw [hind, integral_indicator (measurableSet_symE hlo), Measure.restrict_restrict (measurableSet_symE hlo),
        inter_eq_left.2 hsub, symE_eq_union hlo,
        setIntegral_union hdisj measurableSet_Icc (hint.mono_set subset_union_left) (hint.mono_set subset_union_right),
        intervalIntegral.integral_of_le (by linarith : -(π - a) ≤ -a),
        intervalIntegral.integral_of_le (by linarith : a ≤ π - a),
        Measure.restrict_congr_set Ioc_ae_eq_Icc, Measure.restrict_congr_set Ioc_ae_eq_Icc]
    have : IsFiniteMeasure (volume.restrict (symE a (π - a))) := isFiniteMeasure_symE hlo
    have hint_t : IntegrableOn (H1D.derivRep a (π - a) r hw t) (symE a (π - a)) volume :=
      (H1D.derivRep_memLp hlo hlt r hw t (le_of_lt ht_lt)).integrable one_le_two
    have hint_t1 : IntegrableOn (H1D.derivRep a (π - a) r hw (t + 1)) (symE a (π - a)) volume :=
      (H1D.derivRep_memLp hlo hlt r hw (t + 1) (le_of_lt ht)).integrable one_le_two
    rw [hsplit_int _ hint_t1, hsplit_int _ hint_t, mul_add]
    have hstep_eq := H1D.derivRep_step a (π - a) r hw ht_lt
    have hpos_int : IntervalIntegrable (H1D.derivRep a (π - a) r hw (t + 1)) volume a (π - a) :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hlt.le).2
        (hint_t1.mono_set fun y hy => by rw [symE_eq_union hlo]; exact Or.inr hy)
    have hneg_int : IntervalIntegrable (H1D.derivRep a (π - a) r hw (t + 1)) volume (-a) (-(π - a)) :=
      ((intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith : -(π - a) ≤ -a)).2
        (hint_t1.mono_set fun y hy => by rw [symE_eq_union hlo]; exact Or.inl hy)).symm
    have hc2_zero : (hw.2 ⟨t, ht_lt⟩).2 = 0 := by
      have := (hbd_zero t ht_lt).1; rw [hstep_eq] at this
      simpa [H1D.antiderivStep, hlo.le] using this
    have hc2_end : (hw.2 ⟨t, ht_lt⟩).2 + ∫ s in a..(π - a), H1D.derivRep a (π - a) r hw (t + 1) s = 0 := by
      have := (hbd_zero t ht_lt).2.1; rw [hstep_eq] at this
      simpa [H1D.antiderivStep, (hlo.trans hlt).le] using this
    have hc1_zero : (hw.2 ⟨t, ht_lt⟩).1 = 0 := by
      have := (hbd_zero t ht_lt).2.2.1; rw [hstep_eq] at this
      have hna : ¬(0 ≤ -a) := by linarith
      simpa [H1D.antiderivStep, hna] using this
    have hc1_end : (hw.2 ⟨t, ht_lt⟩).1 + ∫ s in (-a)..(-(π - a)), H1D.derivRep a (π - a) r hw (t + 1) s = 0 := by
      have := (hbd_zero t ht_lt).2.2.2; rw [hstep_eq] at this
      have hnhi : ¬(π ≤ a) := by linarith
      simpa [H1D.antiderivStep, hnhi] using this
    have hpos_eq : (∫ y in a..(π - a), (H1D.derivRep a (π - a) r hw (t + 1) y : ℂ) *
          Complex.exp (-Complex.I * (n : ℂ) * (y : ℂ))) =
        (Complex.I * (n : ℂ)) * ∫ y in a..(π - a), (H1D.derivRep a (π - a) r hw t y : ℂ) *
          Complex.exp (-Complex.I * (n : ℂ) * (y : ℂ)) := by
      rw [integral_cexp_antideriv_ibp hpos_int _ n hc2_zero hc2_end]
      congr 1; refine intervalIntegral.integral_congr fun y hy => ?_
      rw [uIcc_of_le hlt.le] at hy
      rw [hstep_eq]; simp [H1D.antiderivStep, hlo.le.trans hy.1]
    have hneg_eq : (∫ y in (-(π - a))..(-a), (H1D.derivRep a (π - a) r hw (t + 1) y : ℂ) *
          Complex.exp (-Complex.I * (n : ℂ) * (y : ℂ))) =
        (Complex.I * (n : ℂ)) * ∫ y in (-(π - a))..(-a), (H1D.derivRep a (π - a) r hw t y : ℂ) *
          Complex.exp (-Complex.I * (n : ℂ) * (y : ℂ)) := by
      rw [intervalIntegral.integral_symm (-a) (-(π - a)),
        intervalIntegral.integral_symm (-a) (-(π - a)),
        integral_cexp_antideriv_ibp hneg_int _ n hc1_zero hc1_end, mul_neg]
      congr 2; refine intervalIntegral.integral_congr fun y hy => ?_
      rw [uIcc_of_ge (by linarith : -(π - a) ≤ -a)] at hy
      rw [hstep_eq]; have hny : ¬(0 ≤ y) := by linarith [hy.2]
      simp [H1D.antiderivStep, hny]
    rw [hneg_eq, hpos_eq]

/-- Key weak-derivative bound for `k * gkerTRawConv k (extSymE a (derivRep (mulP w) 0))` against any `IsTest1D`! -/
private lemma gkerTMode_weak_bound {a : ℝ} (hlo : 0 < a) (hlt : a < π - a)
    {P : Profile} (hP : P.IsTorus) (hlo_eq : P.lo = a) (hhi_eq : P.hi = π - a)
    {k r : ℕ} (hk : 1 ≤ k) (hr : 1 ≤ r) (w : H1D a (π - a) r) :
    let hw := H1D.mulSmoothCLM hlo hlt r (pStrip P) (pStrip_contDiff hP) w
    let G : ℝ → ℝ := fun y => (k : ℝ) * WaveFourier.gkerTRawConv (k : ℝ) (extSymE a (H1D.derivRep a (π - a) r hw 0)) y
    ∀ (t : Fin (r + 1)) (φ : ℝ → ℝ), IsTest1D a (π - a) φ →
      |∫ y in symE a (π - a), G y * iteratedDeriv t.1 φ y| ≤
        (if t.1 = 0 then ‖H1D.derivL2CLM hlo hlt r 0 hw‖
          else (k : ℝ) * ‖H1D.derivL2CLM hlo hlt r (t.1 - 1) hw‖) * √(∫ y in symE a (π - a), φ y ^ 2) := by
  intro hw G t φ hφ
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  set h0 : ℝ → ℝ := extSymE a (H1D.derivRep a (π - a) r hw 0)
  have hh0_lp : MemLp h0 2 (volume.restrict (Icc (-π) π)) :=
    extSymE_memLp_pi hlo (H1D.derivRep_memLp hlo hlt r hw 0 (Nat.zero_le _))
  have hG_cont : Continuous (WaveFourier.gkerTRawConv (k : ℝ) h0) :=
    WaveFourier.continuous_gkerTRawConv hk_pos hh0_lp
  have hG_lpC : MemLp (fun y => (WaveFourier.gkerTRawConv (k : ℝ) h0 y : ℂ)) 2 (volume.restrict (Icc (-π) π)) :=
    contOn_memLp_compact isCompact_Icc measurableSet_Icc (Complex.continuous_ofReal.comp hG_cont).continuousOn
  have hφt_lpC : MemLp (fun y => ((iteratedDeriv t.1 φ y : ℝ) : ℂ)) 2 (volume.restrict (Icc (-π) π)) :=
    contOn_memLp_compact isCompact_Icc measurableSet_Icc
      (Complex.continuous_ofReal.comp (contDiff_infty_iteratedDeriv_1d hφ.1 t.1).continuous).continuousOn
  -- `∫_{symE} G * φ^(t) = k * ∫_{-π}^π gkerTRawConv k h0 * φ^(t)` since `φ^(t)` vanishes outside `symE`:
  have hφt_zero_off : ∀ y, y ∉ symE a (π - a) → iteratedDeriv t.1 φ y = 0 := fun y hy => by
    obtain ⟨hφ_cd, δ, hδ, hφ_supp⟩ := hφ
    have hy' : |y| ≤ a + δ / 2 ∨ π - a - δ / 2 ≤ |y| := by
      by_contra hnot
      rw [not_or, not_le, not_le] at hnot
      exact hy ⟨by linarith [hnot.1], by linarith [hnot.2]⟩
    have hsub : Ioo (y - δ / 2) (y + δ / 2) ⊆ {z | |z| ≤ a + δ ∨ π - a - δ ≤ |z|} := fun z hz => by
      have hdist : |z - y| < δ / 2 := abs_lt.2 ⟨by linarith [hz.1], by linarith [hz.2]⟩
      rcases hy' with h1 | h2
      · left; have := abs_sub_abs_le_abs_sub z y; linarith
      · right; have := abs_sub_abs_le_abs_sub y z; rw [abs_sub_comm] at this; linarith
    have hev : φ =ᶠ[𝓝 y] fun _ => (0 : ℝ) :=
      Filter.eventuallyEq_iff_exists_mem.2 ⟨Ioo (y - δ / 2) (y + δ / 2),
        isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩, fun z hz => hφ_supp z (hsub hz)⟩
    rw [hev.iteratedDeriv_eq t.1]; simp
  have hint_eq : (∫ y in symE a (π - a), G y * iteratedDeriv t.1 φ y) =
      (k : ℝ) * ∫ y in (-π)..π, WaveFourier.gkerTRawConv (k : ℝ) h0 y * iteratedDeriv t.1 φ y := by
    rw [← integral_extSymE_pi hlo, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun y _ => ?_
    dsimp only [extSymE, G]
    by_cases hy : y ∈ symE a (π - a)
    · simp only [hy, ↓reduceIte]; ring
    · simp only [hy, ↓reduceIte, hφt_zero_off y hy, mul_zero]
  have hpar := (WaveFourier.hasSum_mul_conj_fcoeff hG_lpC hφt_lpC).mul_left (2 * π : ℂ)
  have hpiC : (2 * π : ℂ) ≠ 0 := mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.2 pi_ne_zero)
  have hpar_rhs : (2 * π : ℂ) * ((2 * π : ℂ)⁻¹ *
      ∫ y in (-π)..π, (WaveFourier.gkerTRawConv (k : ℝ) h0 y : ℂ) * starRingEnd ℂ ((iteratedDeriv t.1 φ y : ℝ) : ℂ)) =
      ((∫ y in (-π)..π, WaveFourier.gkerTRawConv (k : ℝ) h0 y * iteratedDeriv t.1 φ y : ℝ) : ℂ) := by
    rw [← mul_assoc, mul_inv_cancel₀ hpiC, one_mul, ← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr fun y _ => by simp
  rw [hpar_rhs] at hpar
  -- Index `s = if t.1 = 0 then 0 else t.1 - 1 < r`:
  set s : ℕ := if t.1 = 0 then 0 else t.1 - 1
  have hs_lt : s < r := by dsimp only [s]; split_ifs <;> omega
  set hs_f : ℝ → ℝ := extSymE a (H1D.derivRep a (π - a) r hw s)
  set Ck : ℝ := if t.1 = 0 then 1 else (k : ℝ)
  have hCk_nonneg : 0 ≤ Ck := by dsimp only [Ck]; split_ifs <;> positivity
  -- Pointwise Fourier bound: `k * ‖fcoeff (gkerTRawConv k h0) n * conj (fcoeff (φ^(t)) n)‖ ≤ Ck * ‖fcoeff hs_f n‖ * ‖fcoeff φ n‖`:
  have hterm_le : ∀ n : ℤ,
      (k : ℝ) * ‖(2 * π : ℂ) * (WaveFourier.fcoeff (fun y => (WaveFourier.gkerTRawConv (k : ℝ) h0 y : ℂ)) n *
          starRingEnd ℂ (WaveFourier.fcoeff (fun y => ((iteratedDeriv t.1 φ y : ℝ) : ℂ)) n))‖ ≤
        (2 * π) * Ck * (‖WaveFourier.fcoeff (fun y => (hs_f y : ℂ)) n‖ *
          ‖WaveFourier.fcoeff (fun y => (φ y : ℂ)) n‖) := fun n => by
    rw [WaveFourier.fcoeff_gkerTRawConv hk_pos hh0_lp n,
      fcoeff_iteratedDeriv_test1D hlo hlt hφ t.1 n,
      norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_conj, norm_mul, norm_pow,
      Complex.norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast,
      Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (rpow_nonneg (by positivity) _),
      Real.norm_of_nonneg pi_pos.le, Complex.norm_ofNat]
    have hnorm_hs : ‖WaveFourier.fcoeff (fun y => (hs_f y : ℂ)) n‖ =
        |(n : ℝ)| ^ s * ‖WaveFourier.fcoeff (fun y => (h0 y : ℂ)) n‖ := by
      have hf := fcoeff_mulP_derivRep hlo hlt hP hlo_eq hhi_eq w s hs_lt n
      dsimp only [hs_f, h0]
      rw [hf, norm_mul, norm_pow, Complex.norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast]
    have hden_pos : 0 < (k : ℝ) ^ 2 + (n : ℝ) ^ 2 := by positivity
    have hrpow : ((k : ℝ) ^ 2 + (n : ℝ) ^ 2) ^ (-(1 / 2 : ℝ)) = (√((k : ℝ) ^ 2 + (n : ℝ) ^ 2))⁻¹ := by
      rw [Real.rpow_neg hden_pos.le, Real.sqrt_eq_rpow]
    rw [hnorm_hs, hrpow]
    by_cases ht0 : t.1 = 0
    · have hs0 : s = 0 := by simp [s, ht0]
      have hCk1 : Ck = 1 := by simp [Ck, ht0]
      rw [ht0, hs0, hCk1, pow_zero, one_mul, one_mul, mul_one]
      have hfrac : (k : ℝ) * (√((k : ℝ) ^ 2 + (n : ℝ) ^ 2))⁻¹ ≤ 1 := by
        rw [← div_eq_mul_inv, div_le_one (Real.sqrt_pos.2 hden_pos)]
        calc (k : ℝ) = √((k : ℝ) ^ 2) := (Real.sqrt_sq hk_pos.le).symm
          _ ≤ √((k : ℝ) ^ 2 + (n : ℝ) ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg (n : ℝ)])
      calc (k : ℝ) * ((2 * π) * (((√((k : ℝ) ^ 2 + (n : ℝ) ^ 2))⁻¹ *
              ‖WaveFourier.fcoeff (fun y => (h0 y : ℂ)) n‖) *
              ‖WaveFourier.fcoeff (fun y => (φ y : ℂ)) n‖))
          = (2 * π) * ((k : ℝ) * (√((k : ℝ) ^ 2 + (n : ℝ) ^ 2))⁻¹) *
              (‖WaveFourier.fcoeff (fun y => (h0 y : ℂ)) n‖ * ‖WaveFourier.fcoeff (fun y => (φ y : ℂ)) n‖) := by ring
        _ ≤ (2 * π) * 1 * (‖WaveFourier.fcoeff (fun y => (h0 y : ℂ)) n‖ *
              ‖WaveFourier.fcoeff (fun y => (φ y : ℂ)) n‖) := by
            gcongr
        _ = (2 * π) * (‖WaveFourier.fcoeff (fun y => (h0 y : ℂ)) n‖ *
              ‖WaveFourier.fcoeff (fun y => (φ y : ℂ)) n‖) := by ring
    · have hs_eq : t.1 = s + 1 := by simp [s, ht0]; omega
      have hCkk : Ck = (k : ℝ) := by simp [Ck, ht0]
      rw [hs_eq, hCkk, pow_succ]
      have hfrac : |(n : ℝ)| * (√((k : ℝ) ^ 2 + (n : ℝ) ^ 2))⁻¹ ≤ 1 := by
        rw [← div_eq_mul_inv, div_le_one (Real.sqrt_pos.2 hden_pos), ← Real.sqrt_sq (abs_nonneg (n : ℝ)), sq_abs]
        exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (k : ℝ)])
      calc (k : ℝ) * ((2 * π) * (((√((k : ℝ) ^ 2 + (n : ℝ) ^ 2))⁻¹ *
              ‖WaveFourier.fcoeff (fun y => (h0 y : ℂ)) n‖) *
              (|(n : ℝ)| ^ s * |(n : ℝ)| * ‖WaveFourier.fcoeff (fun y => (φ y : ℂ)) n‖)))
          = (2 * π) * (k : ℝ) * (|(n : ℝ)| * (√((k : ℝ) ^ 2 + (n : ℝ) ^ 2))⁻¹) *
              (|(n : ℝ)| ^ s * ‖WaveFourier.fcoeff (fun y => (h0 y : ℂ)) n‖ *
                ‖WaveFourier.fcoeff (fun y => (φ y : ℂ)) n‖) := by ring
        _ ≤ (2 * π) * (k : ℝ) * 1 *
              (|(n : ℝ)| ^ s * ‖WaveFourier.fcoeff (fun y => (h0 y : ℂ)) n‖ *
                ‖WaveFourier.fcoeff (fun y => (φ y : ℂ)) n‖) := by
            gcongr
        _ = (2 * π) * (k : ℝ) * (|(n : ℝ)| ^ s * ‖WaveFourier.fcoeff (fun y => (h0 y : ℂ)) n‖ *
              ‖WaveFourier.fcoeff (fun y => (φ y : ℂ)) n‖) := by ring
  -- Parseval `L²` sums for `hs_f` and `φ`:
  have hsum_hs := fcoeff_extSymE_sq_sum hlo (H1D.derivRep_memLp hlo hlt r hw s (le_of_lt hs_lt))
  have hφ_lp_E : MemLp φ 2 (volume.restrict (symE a (π - a))) :=
    contOn_memLp_compact (isCompact_symE hlo) (measurableSet_symE hlo) hφ.1.continuous.continuousOn
  have hsum_φ : HasSum (fun n : ℤ => ‖WaveFourier.fcoeff (fun y => (φ y : ℂ)) n‖ ^ 2)
      ((2 * π)⁻¹ * ∫ y in symE a (π - a), φ y ^ 2) := by
    have h1 := fcoeff_extSymE_sq_sum hlo hφ_lp_E
    have hφ_eq : extSymE a φ = φ := funext fun y => by
      dsimp only [extSymE]; split_ifs with hy
      · rfl
      · have := hφt_zero_off y hy
        -- Directly from `hφ`: `φ` vanishes off `symE`!
        obtain ⟨_, δ, hδ, hφ_supp⟩ := hφ
        symm; exact hφ_supp y (by
          by_contra hnot; rw [not_or, not_le, not_le] at hnot
          exact hy ⟨by linarith [hnot.1], by linarith [hnot.2]⟩)
    rwa [hφ_eq] at h1
  -- Cauchy-Schwarz for `∑' n, |a_n| * |b_n|`:
  have hab_summ : Summable (fun n : ℤ =>
      ‖WaveFourier.fcoeff (fun y => (hs_f y : ℂ)) n‖ * ‖WaveFourier.fcoeff (fun y => (φ y : ℂ)) n‖) := by
    refine ((hsum_hs.summable.add hsum_φ.summable).mul_left (1 / 2 : ℝ)).of_nonneg_of_le
      (fun _ => by positivity) fun n => by
        nlinarith [sq_nonneg (‖WaveFourier.fcoeff (fun y => (hs_f y : ℂ)) n‖ -
          ‖WaveFourier.fcoeff (fun y => (φ y : ℂ)) n‖)]
  have hcs : ∑' n : ℤ, ‖WaveFourier.fcoeff (fun y => (hs_f y : ℂ)) n‖ * ‖WaveFourier.fcoeff (fun y => (φ y : ℂ)) n‖ ≤
      √((2 * π)⁻¹ * ∫ y in symE a (π - a), H1D.derivRep a (π - a) r hw s y ^ 2) *
        √((2 * π)⁻¹ * ∫ y in symE a (π - a), φ y ^ 2) := by
    set A : ℝ := √((2 * π)⁻¹ * ∫ y in symE a (π - a), H1D.derivRep a (π - a) r hw s y ^ 2)
    set B : ℝ := √((2 * π)⁻¹ * ∫ y in symE a (π - a), φ y ^ 2)
    have hA_nn : 0 ≤ A := Real.sqrt_nonneg _
    have hB_nn : 0 ≤ B := Real.sqrt_nonneg _
    have hAsq : ∑' n : ℤ, ‖WaveFourier.fcoeff (fun y => (hs_f y : ℂ)) n‖ ^ 2 = A ^ 2 := by
      rw [hsum_hs.tsum_eq, Real.sq_sqrt (mul_nonneg (inv_nonneg.2 Real.two_pi_pos.le)
        (setIntegral_nonneg (measurableSet_symE hlo) fun _ _ => sq_nonneg _))]
    have hBsq : ∑' n : ℤ, ‖WaveFourier.fcoeff (fun y => (φ y : ℂ)) n‖ ^ 2 = B ^ 2 := by
      rw [hsum_φ.tsum_eq, Real.sq_sqrt (mul_nonneg (inv_nonneg.2 Real.two_pi_pos.le)
        (setIntegral_nonneg (measurableSet_symE hlo) fun _ _ => sq_nonneg _))]
    by_cases hA0 : A = 0
    · rw [hA0, zero_mul]
      have ha0 : ∀ n : ℤ, ‖WaveFourier.fcoeff (fun y => (hs_f y : ℂ)) n‖ = 0 := fun n => by
        have hle : ‖WaveFourier.fcoeff (fun y => (hs_f y : ℂ)) n‖ ^ 2 ≤ 0 := by
          rw [← zero_pow (by norm_num : 2 ≠ 0), ← hA0, ← hAsq]
          exact Summable.le_tsum hsum_hs.summable n fun _ _ => sq_nonneg _
        exact sq_eq_zero_iff.1 (le_antisymm hle (sq_nonneg _))
      simp [ha0]
    · by_cases hB0 : B = 0
      · rw [hB0, mul_zero]
        have hb0 : ∀ n : ℤ, ‖WaveFourier.fcoeff (fun y => (φ y : ℂ)) n‖ = 0 := fun n => by
          have hle : ‖WaveFourier.fcoeff (fun y => (φ y : ℂ)) n‖ ^ 2 ≤ 0 := by
            rw [← zero_pow (by norm_num : 2 ≠ 0), ← hB0, ← hBsq]
            exact Summable.le_tsum hsum_φ.summable n fun _ _ => sq_nonneg _
          exact sq_eq_zero_iff.1 (le_antisymm hle (sq_nonneg _))
        simp [hb0]
      · have hAp : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hA0)
        have hBp : 0 < B := lt_of_le_of_ne hB_nn (Ne.symm hB0)
        have hpt : ∀ n : ℤ, ‖WaveFourier.fcoeff (fun y => (hs_f y : ℂ)) n‖ *
              ‖WaveFourier.fcoeff (fun y => (φ y : ℂ)) n‖ ≤
            (B / (2 * A)) * ‖WaveFourier.fcoeff (fun y => (hs_f y : ℂ)) n‖ ^ 2 +
            (A / (2 * B)) * ‖WaveFourier.fcoeff (fun y => (φ y : ℂ)) n‖ ^ 2 := fun n => by
          set x := ‖WaveFourier.fcoeff (fun y => (hs_f y : ℂ)) n‖
          set y' := ‖WaveFourier.fcoeff (fun y => (φ y : ℂ)) n‖
          have hsq := sq_nonneg (√(B / A) * x - √(A / B) * y')
          have h1 : √(B / A) ^ 2 = B / A := Real.sq_sqrt (by positivity)
          have h2 : √(A / B) ^ 2 = A / B := Real.sq_sqrt (by positivity)
          have h3 : √(B / A) * √(A / B) = 1 := by
            rw [← Real.sqrt_mul (by positivity), show (B / A) * (A / B) = 1 by field_simp [hAp.ne', hBp.ne'], Real.sqrt_one]
          have hexp : (√(B / A) * x - √(A / B) * y') ^ 2 =
              (B / A) * x ^ 2 - 2 * (x * y') + (A / B) * y' ^ 2 := by
            calc (√(B / A) * x - √(A / B) * y') ^ 2
                = √(B / A) ^ 2 * x ^ 2 - 2 * (√(B / A) * √(A / B)) * (x * y') + √(A / B) ^ 2 * y' ^ 2 := by ring
              _ = (B / A) * x ^ 2 - 2 * (x * y') + (A / B) * y' ^ 2 := by rw [h1, h2, h3, mul_one]
          have hd1 : B / (2 * A) = (B / A) / 2 := by ring
          have hd2 : A / (2 * B) = (A / B) / 2 := by ring
          rw [hd1, hd2]; linarith
        calc ∑' n : ℤ, ‖WaveFourier.fcoeff (fun y => (hs_f y : ℂ)) n‖ * ‖WaveFourier.fcoeff (fun y => (φ y : ℂ)) n‖
            ≤ ∑' n : ℤ, ((B / (2 * A)) * ‖WaveFourier.fcoeff (fun y => (hs_f y : ℂ)) n‖ ^ 2 +
                (A / (2 * B)) * ‖WaveFourier.fcoeff (fun y => (φ y : ℂ)) n‖ ^ 2) :=
              Summable.tsum_le_tsum hpt hab_summ ((hsum_hs.summable.mul_left _).add (hsum_φ.summable.mul_left _))
          _ = (B / (2 * A)) * A ^ 2 + (A / (2 * B)) * B ^ 2 := by
              rw [Summable.tsum_add (hsum_hs.summable.mul_left _) (hsum_φ.summable.mul_left _),
                tsum_mul_left, tsum_mul_left, hAsq, hBsq]
          _ = A * B := by field_simp [hAp.ne', hBp.ne']; ring
  -- Summability of norms of `hpar` terms:
  have hnorm_summ : Summable (fun n : ℤ =>
      ‖(2 * π : ℂ) * (WaveFourier.fcoeff (fun y => (WaveFourier.gkerTRawConv (k : ℝ) h0 y : ℂ)) n *
        starRingEnd ℂ (WaveFourier.fcoeff (fun y => ((iteratedDeriv t.1 φ y : ℝ) : ℂ)) n))‖) := by
    refine ((hab_summ.mul_left ((2 * π) * Ck / (k : ℝ)))).of_nonneg_of_le (fun _ => norm_nonneg _) fun n => ?_
    have hle := hterm_le n
    rw [div_mul_eq_mul_div, le_div_iff₀ hk_pos]
    linarith
  have hL2_hs : √(∫ y in symE a (π - a), H1D.derivRep a (π - a) r hw s y ^ 2) = ‖H1D.derivL2CLM hlo hlt r s hw‖ := by
    have hsq : ∫ y in symE a (π - a), H1D.derivRep a (π - a) r hw s y ^ 2 = ‖H1D.derivL2CLM hlo hlt r s hw‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [H1D.derivL2CLM_coeFn hlo hlt r s (le_of_lt hs_lt) hw] with y hy
      change H1D.derivRep a (π - a) r hw s y ^ 2 =
        ⟪(H1D.derivL2CLM hlo hlt r s hw : ℝ → ℝ) y, (H1D.derivL2CLM hlo hlt r s hw : ℝ → ℝ) y⟫
      rw [hy, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
    rw [hsq, Real.sqrt_sq (norm_nonneg _)]
  have hbound : |∫ y in symE a (π - a), G y * iteratedDeriv t.1 φ y| ≤
      Ck * ‖H1D.derivL2CLM hlo hlt r s hw‖ * √(∫ y in symE a (π - a), φ y ^ 2) := by
    rw [hint_eq, abs_mul, abs_of_pos hk_pos]
    have hnorm_int : |∫ y in (-π)..π, WaveFourier.gkerTRawConv (k : ℝ) h0 y * iteratedDeriv t.1 φ y| =
        ‖((∫ y in (-π)..π, WaveFourier.gkerTRawConv (k : ℝ) h0 y * iteratedDeriv t.1 φ y : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs]
    rw [hnorm_int, ← hpar.tsum_eq]
    calc (k : ℝ) * ‖∑' n : ℤ, (2 * π : ℂ) * (WaveFourier.fcoeff (fun y => (WaveFourier.gkerTRawConv (k : ℝ) h0 y : ℂ)) n *
            starRingEnd ℂ (WaveFourier.fcoeff (fun y => ((iteratedDeriv t.1 φ y : ℝ) : ℂ)) n))‖
        ≤ (k : ℝ) * ∑' n : ℤ, ‖(2 * π : ℂ) * (WaveFourier.fcoeff (fun y => (WaveFourier.gkerTRawConv (k : ℝ) h0 y : ℂ)) n *
            starRingEnd ℂ (WaveFourier.fcoeff (fun y => ((iteratedDeriv t.1 φ y : ℝ) : ℂ)) n))‖ :=
          mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hnorm_summ) hk_pos.le
      _ = ∑' n : ℤ, (k : ℝ) * ‖(2 * π : ℂ) * (WaveFourier.fcoeff (fun y => (WaveFourier.gkerTRawConv (k : ℝ) h0 y : ℂ)) n *
            starRingEnd ℂ (WaveFourier.fcoeff (fun y => ((iteratedDeriv t.1 φ y : ℝ) : ℂ)) n))‖ := tsum_mul_left.symm
      _ ≤ ∑' n : ℤ, (2 * π) * Ck * (‖WaveFourier.fcoeff (fun y => (hs_f y : ℂ)) n‖ *
            ‖WaveFourier.fcoeff (fun y => (φ y : ℂ)) n‖) :=
          Summable.tsum_le_tsum hterm_le (hnorm_summ.mul_left _) (hab_summ.mul_left _)
      _ = (2 * π) * Ck * ∑' n : ℤ, ‖WaveFourier.fcoeff (fun y => (hs_f y : ℂ)) n‖ *
            ‖WaveFourier.fcoeff (fun y => (φ y : ℂ)) n‖ := tsum_mul_left
      _ ≤ (2 * π) * Ck * (√((2 * π)⁻¹ * ∫ y in symE a (π - a), H1D.derivRep a (π - a) r hw s y ^ 2) *
            √((2 * π)⁻¹ * ∫ y in symE a (π - a), φ y ^ 2)) :=
          mul_le_mul_of_nonneg_left hcs (by positivity)
      _ = Ck * ‖H1D.derivL2CLM hlo hlt r s hw‖ * √(∫ y in symE a (π - a), φ y ^ 2) := by
          rw [Real.sqrt_mul (inv_nonneg.2 Real.two_pi_pos.le), Real.sqrt_mul (inv_nonneg.2 Real.two_pi_pos.le), hL2_hs]
          have h2pi : (2 * π) * (√((2 * π)⁻¹) * √((2 * π)⁻¹)) = 1 := by
            rw [Real.mul_self_sqrt (inv_nonneg.2 Real.two_pi_pos.le), mul_inv_cancel₀ Real.two_pi_pos.ne']
          calc (2 * π) * Ck * (√(2 * π)⁻¹ * ‖H1D.derivL2CLM hlo hlt r s hw‖ * (√(2 * π)⁻¹ * √(∫ y in symE a (π - a), φ y ^ 2)))
              = ((2 * π) * (√(2 * π)⁻¹ * √(2 * π)⁻¹)) * (Ck * ‖H1D.derivL2CLM hlo hlt r s hw‖ * √(∫ y in symE a (π - a), φ y ^ 2)) := by ring
            _ = Ck * ‖H1D.derivL2CLM hlo hlt r s hw‖ * √(∫ y in symE a (π - a), φ y ^ 2) := by rw [h2pi, one_mul]
  refine hbound.trans (le_of_eq ?_)
  dsimp only [Ck, s]; split_ifs <;> ring

private lemma gkerTMode_exists {a : ℝ} (hlo : 0 < a) (hlt : a < π - a)
    {P : Profile} (hP : P.IsTorus) (hlo_eq : P.lo = a) (hhi_eq : P.hi = π - a)
    {k r : ℕ} (hk : 1 ≤ k) (hr : 1 ≤ r) (w : H1D a (π - a) r) :
    let hw := H1D.mulSmoothCLM hlo hlt r (pStrip P) (pStrip_contDiff hP) w
    ∃ u : H1D a (π - a) r,
      (∀ y ∈ symE a (π - a), H1D.derivRep a (π - a) r u 0 y =
        (k : ℝ) * WaveFourier.gkerTRawConv (k : ℝ) (extSymE a (H1D.derivRep a (π - a) r hw 0)) y) ∧
      ‖H1D.derivL2CLM hlo hlt r 0 u‖ ≤ ‖H1D.derivL2CLM hlo hlt r 0 hw‖ ∧
      ∀ t : ℕ, 1 ≤ t → t ≤ r →
        ‖H1D.derivL2CLM hlo hlt r t u‖ ≤ (k : ℝ) * ‖H1D.derivL2CLM hlo hlt r (t - 1) hw‖ := by
  intro hw
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  set G : ℝ → ℝ := fun y => (k : ℝ) * WaveFourier.gkerTRawConv (k : ℝ) (extSymE a (H1D.derivRep a (π - a) r hw 0)) y
  have hG_cont : ContinuousOn G (symE a (π - a)) :=
    (continuous_const.mul (WaveFourier.continuous_gkerTRawConv hk_pos
      (extSymE_memLp_pi hlo (H1D.derivRep_memLp hlo hlt r hw 0 (Nat.zero_le _))))).continuousOn
  let A : Fin (r + 1) → ℝ := fun t =>
    if t.1 = 0 then ‖H1D.derivL2CLM hlo hlt r 0 hw‖
    else (k : ℝ) * ‖H1D.derivL2CLM hlo hlt r (t.1 - 1) hw‖
  obtain ⟨u, _, hu_rep, hu_bd⟩ := H1D.exists_of_weak_bounds hlo hlt r hG_cont
    (fun t => by show 0 ≤ if t.1 = 0 then _ else _; split_ifs <;> positivity)
    (gkerTMode_weak_bound hlo hlt hP hlo_eq hhi_eq hk hr w)
  refine ⟨u, hu_rep hr, ?_, ?_⟩
  · simpa [A] using hu_bd ⟨0, Nat.zero_lt_succ r⟩
  · intro t ht1 htr
    have h := hu_bd ⟨t, Nat.lt_succ_of_le htr⟩
    have ht0 : t ≠ 0 := by omega
    simpa [A, ht0] using h

/-- **Exact 1D torus `G_k` kernel mode CLM on `H1D a (π - a) r` (`1 ≤ k`, `1 ≤ r`):**
maps `w ↦ k * gkerTRawConv k (pStrip P * w)` with exact constant-1 triangular `L²` bounds! -/
def gkerTModeCLM {a : ℝ} (hlo : 0 < a) (hlt : a < π - a)
    {P : Profile} (hP : P.IsTorus) (hlo_eq : P.lo = a) (hhi_eq : P.hi = π - a)
    (k r : ℕ) (hk : 1 ≤ k) (hr : 1 ≤ r) :
    H1D a (π - a) r →L[ℝ] H1D a (π - a) r :=
  let mulP := H1D.mulSmoothCLM hlo hlt r (pStrip P) (pStrip_contDiff hP)
  let toFun : H1D a (π - a) r → H1D a (π - a) r := fun w =>
    (gkerTMode_exists hlo hlt hP hlo_eq hhi_eq hk hr w).choose
  let hC0_ex := H1D.norm_le_sum_derivL2 hlo hlt r
  let C0 : ℝ := hC0_ex.choose
  let C_op : ℝ := C0 * (1 + (k : ℝ)) * ((r + 1 : ℕ) : ℝ) * (∑ t : Fin (r + 1), ‖H1D.derivL2CLM hlo hlt r t.1‖) * ‖mulP‖
  LinearMap.mkContinuous
    { toFun := toFun
      map_add' := fun u v => by
        have hspec : ∀ w,
            (∀ y ∈ symE a (π - a), H1D.derivRep a (π - a) r (toFun w) 0 y =
              (k : ℝ) * WaveFourier.gkerTRawConv (k : ℝ) (extSymE a (H1D.derivRep a (π - a) r (mulP w) 0)) y) :=
          fun w => (gkerTMode_exists hlo hlt hP hlo_eq hhi_eq hk hr w).choose_spec.1
        have hker_add : ∀ (h₁ h₂ : ℝ → ℝ) (y : ℝ),
            MemLp h₁ 2 (volume.restrict (Icc (-π) π)) → MemLp h₂ 2 (volume.restrict (Icc (-π) π)) →
            WaveFourier.gkerTRawConv (k : ℝ) (fun t => h₁ t + h₂ t) y =
              WaveFourier.gkerTRawConv (k : ℝ) h₁ y + WaveFourier.gkerTRawConv (k : ℝ) h₂ y := fun h₁ h₂ y hh₁ hh₂ => by
          have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
          have hg_lp : MemLp (fun t => WaveFourier.gkerTRaw (k : ℝ) (y - t)) 2 (volume.restrict (Icc (-π) π)) := by
            have hgC := WaveFourier.gkerTRaw_sub_memLp hk_pos y
            exact hgC.mono (Complex.reCLM.continuous.comp_aestronglyMeasurable hgC.aestronglyMeasurable)
              (Eventually.of_forall fun t => by simp [Real.norm_eq_abs, Complex.norm_real])
          have hi1 : IntervalIntegrable (fun t => WaveFourier.gkerTRaw (k : ℝ) (y - t) * h₁ t) volume (-π) π :=
            (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith [pi_pos])).2 (hg_lp.integrable_mul hh₁)
          have hi2 : IntervalIntegrable (fun t => WaveFourier.gkerTRaw (k : ℝ) (y - t) * h₂ t) volume (-π) π :=
            (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith [pi_pos])).2 (hg_lp.integrable_mul hh₂)
          unfold WaveFourier.gkerTRawConv; simp_rw [mul_add]; exact intervalIntegral.integral_add hi1 hi2
        apply H1D.ext_of_derivL2_zero hlo hlt r
        rw [map_add]; apply Lp.ext
        filter_upwards [H1D.derivL2CLM_coeFn hlo hlt r 0 (Nat.zero_le _) (toFun (u + v)),
          Lp.coeFn_add (H1D.derivL2CLM hlo hlt r 0 (toFun u)) (H1D.derivL2CLM hlo hlt r 0 (toFun v)),
          H1D.derivL2CLM_coeFn hlo hlt r 0 (Nat.zero_le _) (toFun u),
          H1D.derivL2CLM_coeFn hlo hlt r 0 (Nat.zero_le _) (toFun v),
          ae_restrict_mem (measurableSet_symE hlo)] with y h1 h2 h3 h4 hy
        rw [h1, h2, Pi.add_apply, h3, h4, hspec (u + v) y hy, hspec u y hy, hspec v y hy]
        have hadd_ext : extSymE a (H1D.derivRep a (π - a) r (mulP (u + v)) 0) =
            fun t => extSymE a (H1D.derivRep a (π - a) r (mulP u) 0) t +
              extSymE a (H1D.derivRep a (π - a) r (mulP v) 0) t := funext fun t => by
          dsimp only [extSymE]; split_ifs with ht
          · rw [map_add, H1D.derivRep_add_pt hlo hlt r (mulP u) (mulP v) hr ht]
          · simp
        rw [hadd_ext, hker_add _ _ y
          (extSymE_memLp_pi hlo (H1D.derivRep_memLp hlo hlt r (mulP u) 0 (Nat.zero_le _)))
          (extSymE_memLp_pi hlo (H1D.derivRep_memLp hlo hlt r (mulP v) 0 (Nat.zero_le _))), mul_add]
      map_smul' := fun c u => by
        have hspec : ∀ w,
            (∀ y ∈ symE a (π - a), H1D.derivRep a (π - a) r (toFun w) 0 y =
              (k : ℝ) * WaveFourier.gkerTRawConv (k : ℝ) (extSymE a (H1D.derivRep a (π - a) r (mulP w) 0)) y) :=
          fun w => (gkerTMode_exists hlo hlt hP hlo_eq hhi_eq hk hr w).choose_spec.1
        have hker_smul : ∀ (c : ℝ) (h : ℝ → ℝ) (y : ℝ),
            WaveFourier.gkerTRawConv (k : ℝ) (fun t => c * h t) y = c * WaveFourier.gkerTRawConv (k : ℝ) h y := fun c h y => by
          unfold WaveFourier.gkerTRawConv; rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr fun t _ => by ring
        apply H1D.ext_of_derivL2_zero hlo hlt r
        dsimp only [RingHom.id_apply]; rw [map_smul]; apply Lp.ext
        filter_upwards [H1D.derivL2CLM_coeFn hlo hlt r 0 (Nat.zero_le _) (toFun (c • u)),
          Lp.coeFn_smul c (H1D.derivL2CLM hlo hlt r 0 (toFun u)),
          H1D.derivL2CLM_coeFn hlo hlt r 0 (Nat.zero_le _) (toFun u),
          ae_restrict_mem (measurableSet_symE hlo)] with y h1 h2 h3 hy
        rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3, hspec (c • u) y hy, hspec u y hy]
        have hsmul_ext : extSymE a (H1D.derivRep a (π - a) r (mulP (c • u)) 0) =
            fun t => c * extSymE a (H1D.derivRep a (π - a) r (mulP u) 0) t := funext fun t => by
          dsimp only [extSymE]; split_ifs with ht
          · rw [map_smul, H1D.derivRep_smul_pt hlo r c (mulP u) hr ht]
          · simp
        rw [hsmul_ext, hker_smul]; ring }
    C_op fun w => by
      have hspec := (gkerTMode_exists hlo hlt hP hlo_eq hhi_eq hk hr w).choose_spec
      set S : ℝ := ∑ s : Fin (r + 1), ‖H1D.derivL2CLM hlo hlt r s.1‖
      have hterm : ∀ t : Fin (r + 1), ‖H1D.derivL2CLM hlo hlt r t.1 (toFun w)‖ ≤
          (1 + (k : ℝ)) * S * ‖mulP‖ * ‖w‖ := fun t => by
        have hbd_idx : ∀ s : Fin (r + 1), ‖H1D.derivL2CLM hlo hlt r s.1 (mulP w)‖ ≤ S * ‖mulP‖ * ‖w‖ := fun s => by
          have hs_le : ‖H1D.derivL2CLM hlo hlt r s.1‖ ≤ S :=
            Finset.single_le_sum (f := fun i : Fin (r + 1) => ‖H1D.derivL2CLM hlo hlt r i.1‖)
              (fun _ _ => norm_nonneg _) (Finset.mem_univ s)
          calc ‖H1D.derivL2CLM hlo hlt r s.1 (mulP w)‖
              ≤ ‖H1D.derivL2CLM hlo hlt r s.1‖ * ‖mulP w‖ := ContinuousLinearMap.le_opNorm _ _
            _ ≤ S * (‖mulP‖ * ‖w‖) := mul_le_mul hs_le (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _) (Finset.sum_nonneg fun _ _ => norm_nonneg _)
            _ = S * ‖mulP‖ * ‖w‖ := by ring
        by_cases ht0 : t.1 = 0
        · rw [ht0]
          calc ‖H1D.derivL2CLM hlo hlt r 0 (toFun w)‖
              ≤ ‖H1D.derivL2CLM hlo hlt r 0 (mulP w)‖ := hspec.2.1
            _ ≤ S * ‖mulP‖ * ‖w‖ := hbd_idx ⟨0, Nat.zero_lt_succ r⟩
            _ ≤ (1 + (k : ℝ)) * S * ‖mulP‖ * ‖w‖ := by
                have hnn : 0 ≤ S * ‖mulP‖ * ‖w‖ := mul_nonneg (mul_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)
                nlinarith [show (0 : ℝ) ≤ (k : ℝ) by positivity]
        · calc ‖H1D.derivL2CLM hlo hlt r t.1 (toFun w)‖
              ≤ (k : ℝ) * ‖H1D.derivL2CLM hlo hlt r (t.1 - 1) (mulP w)‖ := hspec.2.2 t.1 (by omega) (by omega)
            _ ≤ (1 + (k : ℝ)) * (S * ‖mulP‖ * ‖w‖) :=
                mul_le_mul (by linarith) (hbd_idx ⟨t.1 - 1, by omega⟩) (norm_nonneg _) (by positivity)
            _ = (1 + (k : ℝ)) * S * ‖mulP‖ * ‖w‖ := by ring
      calc ‖toFun w‖ ≤ C0 * ∑ t : Fin (r + 1), ‖H1D.derivL2CLM hlo hlt r t.1 (toFun w)‖ := hC0_ex.choose_spec.2 (toFun w)
        _ ≤ C0 * ∑ _t : Fin (r + 1), ((1 + (k : ℝ)) * S * ‖mulP‖ * ‖w‖) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ => hterm t) hC0_ex.choose_spec.1
        _ = C_op * ‖w‖ := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, C_op, S]
            ring

lemma gkerTModeCLM_derivRep0 {a : ℝ} (hlo : 0 < a) (hlt : a < π - a)
    {P : Profile} (hP : P.IsTorus) (hlo_eq : P.lo = a) (hhi_eq : P.hi = π - a)
    {k r : ℕ} (hk : 1 ≤ k) (hr : 1 ≤ r) (w : H1D a (π - a) r) {y : ℝ} (hy : y ∈ symE a (π - a)) :
    H1D.derivRep a (π - a) r (gkerTModeCLM hlo hlt hP hlo_eq hhi_eq k r hk hr w) 0 y =
      (k : ℝ) * WaveFourier.gkerTRawConv (k : ℝ)
        (extSymE a (H1D.derivRep a (π - a) r (H1D.mulSmoothCLM hlo hlt r (pStrip P) (pStrip_contDiff hP) w) 0)) y :=
  (gkerTMode_exists hlo hlt hP hlo_eq hhi_eq hk hr w).choose_spec.1 y hy

lemma gkerTModeCLM_derivL2_zero_le {a : ℝ} (hlo : 0 < a) (hlt : a < π - a)
    {P : Profile} (hP : P.IsTorus) (hlo_eq : P.lo = a) (hhi_eq : P.hi = π - a)
    {k r : ℕ} (hk : 1 ≤ k) (hr : 1 ≤ r) (w : H1D a (π - a) r) :
    ‖H1D.derivL2CLM hlo hlt r 0 (gkerTModeCLM hlo hlt hP hlo_eq hhi_eq k r hk hr w)‖ ≤
      ‖H1D.derivL2CLM hlo hlt r 0 (H1D.mulSmoothCLM hlo hlt r (pStrip P) (pStrip_contDiff hP) w)‖ :=
  (gkerTMode_exists hlo hlt hP hlo_eq hhi_eq hk hr w).choose_spec.2.1

lemma gkerTModeCLM_derivL2_succ_le {a : ℝ} (hlo : 0 < a) (hlt : a < π - a)
    {P : Profile} (hP : P.IsTorus) (hlo_eq : P.lo = a) (hhi_eq : P.hi = π - a)
    {k r : ℕ} (hk : 1 ≤ k) (hr : 1 ≤ r) (w : H1D a (π - a) r) {t : ℕ} (ht1 : 1 ≤ t) (htr : t ≤ r) :
    ‖H1D.derivL2CLM hlo hlt r t (gkerTModeCLM hlo hlt hP hlo_eq hhi_eq k r hk hr w)‖ ≤
      (k : ℝ) * ‖H1D.derivL2CLM hlo hlt r (t - 1) (H1D.mulSmoothCLM hlo hlt r (pStrip P) (pStrip_contDiff hP) w)‖ :=
  (gkerTMode_exists hlo hlt hP hlo_eq hhi_eq hk hr w).choose_spec.2.2 t ht1 htr

/-- On an odd function `A` on `symE`, `gkerTModeCLM` produces the EVEN function `k * Gev k (φ² A) |y|`;
on an even function `B` on `symE`, `gkerTModeCLM` produces the ODD function `k * sign y * God k (φ² B) |y|`! -/
lemma gkerTModeCLM_parity_and_Gev_God {a : ℝ} (hlo : 0 < a) (hlt : a < π - a)
    {P : Profile} (hP : P.IsTorus) (hlo_eq : P.lo = a) (hhi_eq : P.hi = π - a)
    {k r : ℕ} (hk : 1 ≤ k) (hr : 1 ≤ r) (w : H1D a (π - a) r) :
    ((∀ y ∈ symE a (π - a), H1D.derivRep a (π - a) r w 0 (-y) = -H1D.derivRep a (π - a) r w 0 y) →
      ∀ y ∈ symE a (π - a),
        H1D.derivRep a (π - a) r (gkerTModeCLM hlo hlt hP hlo_eq hhi_eq k r hk hr w) 0 y =
          (k : ℝ) * (torusShear P).Gev (k : ℝ) (fun t => P.φ t ^ 2 * H1D.derivRep a (π - a) r w 0 t) |y| ∧
        H1D.derivRep a (π - a) r (gkerTModeCLM hlo hlt hP hlo_eq hhi_eq k r hk hr w) 0 (-y) =
          H1D.derivRep a (π - a) r (gkerTModeCLM hlo hlt hP hlo_eq hhi_eq k r hk hr w) 0 y) ∧
    ((∀ y ∈ symE a (π - a), H1D.derivRep a (π - a) r w 0 (-y) = H1D.derivRep a (π - a) r w 0 y) →
      ∀ y ∈ symE a (π - a),
        H1D.derivRep a (π - a) r (gkerTModeCLM hlo hlt hP hlo_eq hhi_eq k r hk hr w) 0 y =
          (k : ℝ) * Real.sign y * (torusShear P).God (k : ℝ) (fun t => P.φ t ^ 2 * H1D.derivRep a (π - a) r w 0 t) |y| ∧
        H1D.derivRep a (π - a) r (gkerTModeCLM hlo hlt hP hlo_eq hhi_eq k r hk hr w) 0 (-y) =
          -H1D.derivRep a (π - a) r (gkerTModeCLM hlo hlt hP hlo_eq hhi_eq k r hk hr w) 0 y) := by
  have hconv_split : ∀ (y : ℝ),
      let hw := H1D.mulSmoothCLM hlo hlt r (pStrip P) (pStrip_contDiff hP) w
      WaveFourier.gkerTRawConv (k : ℝ) (extSymE a (H1D.derivRep a (π - a) r hw 0)) y =
        (∫ t in a..(π - a), WaveFourier.gkerTRaw (k : ℝ) (y + t) * (-(P.φ t ^ 2) * H1D.derivRep a (π - a) r w 0 (-t))) +
        (∫ t in a..(π - a), WaveFourier.gkerTRaw (k : ℝ) (y - t) * (P.φ t ^ 2 * H1D.derivRep a (π - a) r w 0 t)) := by
    intro y hw
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have hsub : symE a (π - a) ⊆ Icc (-π) π := fun z hz => by
      have ⟨h1, h2⟩ := abs_le.1 hz.2; exact ⟨by linarith, by linarith⟩
    have hrep0 : ∀ z ∈ symE a (π - a), H1D.derivRep a (π - a) r hw 0 z = pStrip P z * H1D.derivRep a (π - a) r w 0 z := by
      intro z hz
      have h := (H1D.mulSmoothCLM_derivRep hlo hlt r (pStrip P) (pStrip_contDiff hP) w 0 (Nat.zero_le _)).2 hr z hz
      simpa using h
    have hg_lp : MemLp (fun z => WaveFourier.gkerTRaw (k : ℝ) (y - z)) 2 (volume.restrict (Icc (-π) π)) := by
      have hgC := WaveFourier.gkerTRaw_sub_memLp hk_pos y
      exact hgC.mono (Complex.reCLM.continuous.comp_aestronglyMeasurable hgC.aestronglyMeasurable)
        (Eventually.of_forall fun z => by simp [Real.norm_eq_abs, Complex.norm_real])
    have hint_E : IntegrableOn (fun z => WaveFourier.gkerTRaw (k : ℝ) (y - z) * H1D.derivRep a (π - a) r hw 0 z)
        (symE a (π - a)) volume := by
      have hh_lp := extSymE_memLp_pi hlo (H1D.derivRep_memLp hlo hlt r hw 0 (Nat.zero_le _))
      have hint_pi : IntegrableOn (fun z => WaveFourier.gkerTRaw (k : ℝ) (y - z) *
            extSymE a (H1D.derivRep a (π - a) r hw 0) z) (Icc (-π) π) volume :=
        hg_lp.integrable_mul hh_lp
      refine (hint_pi.mono_set hsub).congr_fun (fun z hz => by simp [extSymE, hz]) (measurableSet_symE hlo)
    have hdisj : Disjoint (Icc (-(π - a)) (-a)) (Icc a (π - a)) :=
      Set.disjoint_left.2 fun z h1 h2 => by linarith [h1.2, h2.1]
    unfold WaveFourier.gkerTRawConv
    rw [intervalIntegral.integral_of_le (by linarith [pi_pos]), Measure.restrict_congr_set Ioc_ae_eq_Icc]
    have hind : (fun z => WaveFourier.gkerTRaw (k : ℝ) (y - z) * extSymE a (H1D.derivRep a (π - a) r hw 0) z) =
        (symE a (π - a)).indicator (fun z => WaveFourier.gkerTRaw (k : ℝ) (y - z) * H1D.derivRep a (π - a) r hw 0 z) := by
      ext z; by_cases hz : z ∈ symE a (π - a) <;> simp [extSymE, hz]
    rw [hind, integral_indicator (measurableSet_symE hlo), Measure.restrict_restrict (measurableSet_symE hlo),
      inter_eq_left.2 hsub]
    have hint_U : IntegrableOn (fun z => WaveFourier.gkerTRaw (k : ℝ) (y - z) * H1D.derivRep a (π - a) r hw 0 z)
        (Icc (-(π - a)) (-a) ∪ Icc a (π - a)) volume := by
      rwa [← symE_eq_union hlo]
    rw [symE_eq_union hlo, setIntegral_union hdisj measurableSet_Icc (hint_U.mono_set subset_union_left)
      (hint_U.mono_set subset_union_right), ← Measure.restrict_congr_set Ioc_ae_eq_Icc,
      ← Measure.restrict_congr_set Ioc_ae_eq_Icc,
      ← intervalIntegral.integral_of_le (by linarith : -(π - a) ≤ -a),
      ← intervalIntegral.integral_of_le hlt.le]
    have hneg_part : (∫ z in (-(π - a))..(-a), WaveFourier.gkerTRaw (k : ℝ) (y - z) * H1D.derivRep a (π - a) r hw 0 z) =
        ∫ t in a..(π - a), WaveFourier.gkerTRaw (k : ℝ) (y + t) * (-(P.φ t ^ 2) * H1D.derivRep a (π - a) r w 0 (-t)) := by
      rw [← intervalIntegral.integral_comp_neg (a := a) (b := π - a)]
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le hlt.le] at ht
      have hnt_mem : -t ∈ symE a (π - a) := ⟨by rw [abs_neg, abs_of_pos (by linarith [ht.1])]; exact ht.1,
        by rw [abs_neg, abs_of_pos (by linarith [ht.1])]; exact ht.2⟩
      have hp_nt : pStrip P (-t) = -(P.φ t ^ 2) := by
        rw [pStrip_eq_p_of_abs_le (by rw [abs_neg, abs_of_pos (by linarith [ht.1])]; linarith [ht.2]),
          Profile.p, Real.sign_of_neg (by linarith [ht.1]), hP.φ_even]; ring
      rw [sub_neg_eq_add, hrep0 (-t) hnt_mem, hp_nt]
    have hpos_part : (∫ z in a..(π - a), WaveFourier.gkerTRaw (k : ℝ) (y - z) * H1D.derivRep a (π - a) r hw 0 z) =
        ∫ t in a..(π - a), WaveFourier.gkerTRaw (k : ℝ) (y - t) * (P.φ t ^ 2 * H1D.derivRep a (π - a) r w 0 t) := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le hlt.le] at ht
      have ht_mem : t ∈ symE a (π - a) := ⟨by rw [abs_of_pos (by linarith [ht.1])]; exact ht.1,
        by rw [abs_of_pos (by linarith [ht.1])]; exact ht.2⟩
      have hp_t : pStrip P t = P.φ t ^ 2 := by
        rw [pStrip_eq_p_of_abs_le (by rw [abs_of_pos (by linarith [ht.1])]; linarith [ht.2]),
          Profile.p, Real.sign_of_pos (by linarith [ht.1]), one_mul]
      rw [hrep0 t ht_mem, hp_t]
    rw [hneg_part, hpos_part]
  have hgk_even : ∀ v : ℝ, WaveFourier.gkerTRaw (k : ℝ) (-v) = WaveFourier.gkerTRaw (k : ℝ) v :=
    WaveFourier.gkerTRaw_even (k : ℝ)
  have hgk_eq : ∀ v : ℝ, gkerT (k : ℝ) v = WaveFourier.gkerTRaw (k : ℝ) v := fun _ => rfl
  have hint_pos_neg : ∀ y : ℝ,
      IntervalIntegrable (fun t => WaveFourier.gkerTRaw (k : ℝ) (y + t) * (P.φ t ^ 2 * H1D.derivRep a (π - a) r w 0 t)) volume a (π - a) ∧
      IntervalIntegrable (fun t => WaveFourier.gkerTRaw (k : ℝ) (y - t) * (P.φ t ^ 2 * H1D.derivRep a (π - a) r w 0 t)) volume a (π - a) := fun y => by
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have hsub : Icc a (π - a) ⊆ Icc (-π) π := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hsubE : Icc a (π - a) ⊆ symE a (π - a) := fun t ht => by rw [symE_eq_union hlo]; exact Or.inr ht
    have hφw_lp : MemLp (fun t => P.φ t ^ 2 * H1D.derivRep a (π - a) r w 0 t) 2 (volume.restrict (Icc a (π - a))) := by
      have hcont : ContinuousOn (fun t => P.φ t ^ 2 * H1D.derivRep a (π - a) r w 0 t) (Icc a (π - a)) :=
        (hP.φ_smooth.continuous.pow 2).continuousOn.mul ((H1D.derivRep_continuousOn hlo hlt r w 0 hr).mono hsubE)
      exact contOn_memLp_compact isCompact_Icc measurableSet_Icc hcont
    have hgk_lp : ∀ z : ℝ, MemLp (fun t => WaveFourier.gkerTRaw (k : ℝ) (z - t)) 2 (volume.restrict (Icc a (π - a))) := fun z => by
      have hgC := WaveFourier.gkerTRaw_sub_memLp hk_pos z
      exact (hgC.mono (Complex.reCLM.continuous.comp_aestronglyMeasurable hgC.aestronglyMeasurable)
        (Eventually.of_forall fun _ => by simp [Real.norm_eq_abs, Complex.norm_real])).mono_measure
        (Measure.restrict_mono hsub le_rfl)
    refine ⟨(intervalIntegrable_iff_integrableOn_Icc_of_le hlt.le).2 ?_,
            (intervalIntegrable_iff_integrableOn_Icc_of_le hlt.le).2 ((hgk_lp y).integrable_mul hφw_lp)⟩
    have h1 : IntegrableOn (fun t => WaveFourier.gkerTRaw (k : ℝ) (-y - t) * (P.φ t ^ 2 * H1D.derivRep a (π - a) r w 0 t))
        (Icc a (π - a)) volume := (hgk_lp (-y)).integrable_mul hφw_lp
    refine h1.congr_fun (fun t _ => ?_) measurableSet_Icc
    dsimp only; rw [show -y - t = -(y + t) by ring, hgk_even]
  constructor
  · intro hodd y hy
    have heq_y : ∀ z ∈ symE a (π - a),
        H1D.derivRep a (π - a) r (gkerTModeCLM hlo hlt hP hlo_eq hhi_eq k r hk hr w) 0 z =
          (k : ℝ) * (torusShear P).Gev (k : ℝ) (fun t => P.φ t ^ 2 * H1D.derivRep a (π - a) r w 0 t) |z| := fun z hz => by
      rw [gkerTModeCLM_derivRep0 hlo hlt hP hlo_eq hhi_eq hk hr w hz, hconv_split z]
      congr 1
      have h1 : (∫ t in a..(π - a), WaveFourier.gkerTRaw (k : ℝ) (z + t) * (-(P.φ t ^ 2) * H1D.derivRep a (π - a) r w 0 (-t))) =
          ∫ t in a..(π - a), WaveFourier.gkerTRaw (k : ℝ) (z + t) * (P.φ t ^ 2 * H1D.derivRep a (π - a) r w 0 t) := by
        refine intervalIntegral.integral_congr fun t ht => ?_
        rw [uIcc_of_le hlt.le] at ht
        rw [hodd t (by rw [symE_eq_union hlo]; exact Or.inr ht)]; ring
      rw [h1, ← intervalIntegral.integral_add (hint_pos_neg z).1 (hint_pos_neg z).2]
      unfold Shear.Gev torusShear; simp only [hlo_eq, hhi_eq, hgk_eq]
      refine intervalIntegral.integral_congr fun t _ => ?_
      rcases le_total 0 z with hz0 | hz0
      · rw [abs_of_nonneg hz0]; ring
      · rw [abs_of_nonpos hz0, show -z - t = -(z + t) by ring, show -z + t = -(z - t) by ring, hgk_even, hgk_even]; ring
    have hny : -y ∈ symE a (π - a) := ⟨by rw [abs_neg]; exact hy.1, by rw [abs_neg]; exact hy.2⟩
    exact ⟨heq_y y hy, by rw [heq_y (-y) hny, heq_y y hy, abs_neg]⟩
  · intro heven y hy
    have heq_y : ∀ z ∈ symE a (π - a),
        H1D.derivRep a (π - a) r (gkerTModeCLM hlo hlt hP hlo_eq hhi_eq k r hk hr w) 0 z =
          (k : ℝ) * Real.sign z * (torusShear P).God (k : ℝ) (fun t => P.φ t ^ 2 * H1D.derivRep a (π - a) r w 0 t) |z| := fun z hz => by
      rw [gkerTModeCLM_derivRep0 hlo hlt hP hlo_eq hhi_eq hk hr w hz, hconv_split z, mul_assoc]
      congr 1
      have h1 : (∫ t in a..(π - a), WaveFourier.gkerTRaw (k : ℝ) (z + t) * (-(P.φ t ^ 2) * H1D.derivRep a (π - a) r w 0 (-t))) =
          -(∫ t in a..(π - a), WaveFourier.gkerTRaw (k : ℝ) (z + t) * (P.φ t ^ 2 * H1D.derivRep a (π - a) r w 0 t)) := by
        rw [← intervalIntegral.integral_neg]
        refine intervalIntegral.integral_congr fun t ht => ?_
        rw [uIcc_of_le hlt.le] at ht
        rw [heven t (by rw [symE_eq_union hlo]; exact Or.inr ht)]; ring
      rw [h1, neg_add_eq_sub, ← intervalIntegral.integral_sub (hint_pos_neg z).2 (hint_pos_neg z).1]
      unfold Shear.God torusShear; simp only [hlo_eq, hhi_eq, hgk_eq]
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ => ?_
      rcases lt_or_gt_of_ne (show z ≠ 0 by intro h0; have := hz.1; rw [h0, abs_zero] at this; linarith) with hz0 | hz0
      · rw [Real.sign_of_neg hz0, abs_of_neg hz0]
        have h1' : -z - t = -(z + t) := by ring
        have h2' : -z + t = -(z - t) := by ring
        rw [h1', h2', hgk_even, hgk_even]; ring
      · rw [Real.sign_of_pos hz0, abs_of_pos hz0]; ring
    have hny : -y ∈ symE a (π - a) := ⟨by rw [abs_neg]; exact hy.1, by rw [abs_neg]; exact hy.2⟩
    exact ⟨heq_y y hy, by rw [heq_y (-y) hny, heq_y y hy, abs_neg, Real.sign_neg]; ring⟩

/-- Modewise multiplication of `U : TorusGal a K r` by a smooth `y`-only function `g : ℝ → ℝ`. -/
def mulSmoothGalCLM {a : ℝ} (hlo : 0 < a) (hlt : a < π - a) (K r : ℕ)
    (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g) : TorusGal a K r →L[ℝ] TorusGal a K r :=
  let m := H1D.mulSmoothCLM hlo hlt r g hg
  ContinuousLinearMap.prod
    (m.comp (ContinuousLinearMap.fst ℝ _ _))
    (ContinuousLinearMap.pi fun k : Fin K =>
      ContinuousLinearMap.prod
        (m.comp ((ContinuousLinearMap.fst ℝ _ _).comp ((ContinuousLinearMap.proj k).comp (ContinuousLinearMap.snd ℝ _ _))))
        (m.comp ((ContinuousLinearMap.snd ℝ _ _).comp ((ContinuousLinearMap.proj k).comp (ContinuousLinearMap.snd ℝ _ _)))))

lemma torusGalSynth_mulSmoothGalCLM {a : ℝ} (hlo : 0 < a) (hlt : a < π - a) {K r : ℕ} (hr : 1 ≤ r)
    (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g) (U : TorusGal a K r) {q : ℝ × ℝ} (hq : q.2 ∈ symE a (π - a)) :
    torusGalSynth a K r (mulSmoothGalCLM hlo hlt K r g hg U) q = g q.2 * torusGalSynth a K r U q := by
  have hrep : ∀ u : H1D a (π - a) r,
      H1D.derivRep a (π - a) r (H1D.mulSmoothCLM hlo hlt r g hg u) 0 q.2 = g q.2 * H1D.derivRep a (π - a) r u 0 q.2 := fun u => by
    have h := (H1D.mulSmoothCLM_derivRep hlo hlt r g hg u 0 (Nat.zero_le _)).2 hr q.2 hq
    simpa using h
  have h0 : (mulSmoothGalCLM hlo hlt K r g hg U).1 = H1D.mulSmoothCLM hlo hlt r g hg U.1 := rfl
  have hk1 : ∀ k : Fin K, ((mulSmoothGalCLM hlo hlt K r g hg U).2 k).1 = H1D.mulSmoothCLM hlo hlt r g hg (U.2 k).1 := fun _ => rfl
  have hk2 : ∀ k : Fin K, ((mulSmoothGalCLM hlo hlt K r g hg U).2 k).2 = H1D.mulSmoothCLM hlo hlt r g hg (U.2 k).2 := fun _ => rfl
  unfold torusGalSynth
  simp only [hq, ↓reduceIte, h0, hk1, hk2, hrep, mul_add, Finset.mul_sum]
  congr 1; refine Finset.sum_congr rfl fun k _ => ?_
  dsimp only [WaveMode.modeFun]; rw [hrep, hrep]; ring

lemma mulSmoothGalCLM_derivSq_zero_le {a : ℝ} (hlo : 0 < a) (hlt : a < π - a) {K r : ℕ}
    (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g) {Mg : ℝ} (hMg : 0 ≤ Mg) (hg_bd : ∀ y ∈ symE a (π - a), |g y| ≤ Mg)
    (i : ℕ) (U : TorusGal a K r) :
    torusGalDerivSq hlo hlt K r i 0 (mulSmoothGalCLM hlo hlt K r g hg U) ≤
      Mg ^ 2 * torusGalDerivSq hlo hlt K r i 0 U := by
  have hcomm_dx : ∀ (n : ℕ) (V : TorusGal a K r),
      torusGalDxPow a K r n (mulSmoothGalCLM hlo hlt K r g hg V) =
        mulSmoothGalCLM hlo hlt K r g hg (torusGalDxPow a K r n V) := by
    intro n; induction n with
    | zero => intro V; rfl
    | succ n ih =>
      intro V
      rw [torusGalDxPow_succ_left, torusGalDxPow_succ_left, ih]
      refine Prod.ext ?_ (funext fun k => Prod.ext ?_ ?_)
      · change (0 : H1D a (π - a) r) = H1D.mulSmoothCLM hlo hlt r g hg 0; rw [map_zero]
      · change -(((k.1 + 1 : ℕ) : ℝ)) • H1D.mulSmoothCLM hlo hlt r g hg ((torusGalDxPow a K r n V).2 k).2 =
            H1D.mulSmoothCLM hlo hlt r g hg (-(((k.1 + 1 : ℕ) : ℝ)) • ((torusGalDxPow a K r n V).2 k).2)
        rw [map_smul]
      · change (((k.1 + 1 : ℕ) : ℝ)) • H1D.mulSmoothCLM hlo hlt r g hg ((torusGalDxPow a K r n V).2 k).1 =
            H1D.mulSmoothCLM hlo hlt r g hg ((((k.1 + 1 : ℕ) : ℝ)) • ((torusGalDxPow a K r n V).2 k).1)
        rw [map_smul]
  have hmul_L2 : ∀ u : H1D a (π - a) r,
      ‖H1D.derivL2CLM hlo hlt r 0 (H1D.mulSmoothCLM hlo hlt r g hg u)‖ ≤ Mg * ‖H1D.derivL2CLM hlo hlt r 0 u‖ := fun u => by
    have heq : H1D.derivL2CLM hlo hlt r 0 (H1D.mulSmoothCLM hlo hlt r g hg u) =
        mulL2CLM hlo g hg.continuous.continuousOn (H1D.derivL2CLM hlo hlt r 0 u) := by
      apply Lp.ext
      filter_upwards [H1D.derivL2CLM_coeFn hlo hlt r 0 (Nat.zero_le _) (H1D.mulSmoothCLM hlo hlt r g hg u),
        mulL2CLM_coeFn hlo g hg.continuous.continuousOn (H1D.derivL2CLM hlo hlt r 0 u),
        H1D.derivL2CLM_coeFn hlo hlt r 0 (Nat.zero_le _) u,
        (H1D.mulSmoothCLM_derivRep hlo hlt r g hg u 0 (Nat.zero_le _)).1] with y h1 h2 h3 h4
      rw [h1, h2, h3, h4]; simp
    rw [heq]; exact mulL2CLM_norm_le hlo hg.continuous.continuousOn hMg hg_bd _
  rw [torusGalDerivSq_eq_norm_sq, torusGalDerivSq_eq_norm_sq,
    torusGalSynthL2_norm_sq hlo K, torusGalSynthL2_norm_sq hlo K]
  have hmodes_comm : torusGalDerivModes hlo hlt K r i 0 (mulSmoothGalCLM hlo hlt K r g hg U) =
      (H1D.derivL2CLM hlo hlt r 0 (H1D.mulSmoothCLM hlo hlt r g hg (torusGalDxPow a K r i U).1),
       fun k => (H1D.derivL2CLM hlo hlt r 0 (H1D.mulSmoothCLM hlo hlt r g hg ((torusGalDxPow a K r i U).2 k).1),
                 H1D.derivL2CLM hlo hlt r 0 (H1D.mulSmoothCLM hlo hlt r g hg ((torusGalDxPow a K r i U).2 k).2))) := by
    refine Prod.ext ?_ (funext fun k => Prod.ext ?_ ?_)
    · change H1D.derivL2CLM hlo hlt r 0 (torusGalDxPow a K r i (mulSmoothGalCLM hlo hlt K r g hg U)).1 = _
      rw [hcomm_dx]; rfl
    · change H1D.derivL2CLM hlo hlt r 0 ((torusGalDxPow a K r i (mulSmoothGalCLM hlo hlt K r g hg U)).2 k).1 = _
      rw [hcomm_dx]; rfl
    · change H1D.derivL2CLM hlo hlt r 0 ((torusGalDxPow a K r i (mulSmoothGalCLM hlo hlt K r g hg U)).2 k).2 = _
      rw [hcomm_dx]; rfl
  rw [hmodes_comm]
  change 2 * π * ‖H1D.derivL2CLM hlo hlt r 0 (H1D.mulSmoothCLM hlo hlt r g hg (torusGalDxPow a K r i U).1)‖ ^ 2 +
      π * ∑ k : Fin K, (‖H1D.derivL2CLM hlo hlt r 0 (H1D.mulSmoothCLM hlo hlt r g hg ((torusGalDxPow a K r i U).2 k).1)‖ ^ 2 +
        ‖H1D.derivL2CLM hlo hlt r 0 (H1D.mulSmoothCLM hlo hlt r g hg ((torusGalDxPow a K r i U).2 k).2)‖ ^ 2) ≤
    Mg ^ 2 * (2 * π * ‖H1D.derivL2CLM hlo hlt r 0 (torusGalDxPow a K r i U).1‖ ^ 2 +
      π * ∑ k : Fin K, (‖H1D.derivL2CLM hlo hlt r 0 ((torusGalDxPow a K r i U).2 k).1‖ ^ 2 +
        ‖H1D.derivL2CLM hlo hlt r 0 ((torusGalDxPow a K r i U).2 k).2‖ ^ 2))
  have h0 : ‖H1D.derivL2CLM hlo hlt r 0 (H1D.mulSmoothCLM hlo hlt r g hg (torusGalDxPow a K r i U).1)‖ ^ 2 ≤
      Mg ^ 2 * ‖H1D.derivL2CLM hlo hlt r 0 (torusGalDxPow a K r i U).1‖ ^ 2 := by
    have h := hmul_L2 (torusGalDxPow a K r i U).1
    nlinarith [norm_nonneg (H1D.derivL2CLM hlo hlt r 0 (H1D.mulSmoothCLM hlo hlt r g hg (torusGalDxPow a K r i U).1)),
      mul_nonneg hMg (norm_nonneg (H1D.derivL2CLM hlo hlt r 0 (torusGalDxPow a K r i U).1))]
  have hk : ∀ k : Fin K,
      ‖H1D.derivL2CLM hlo hlt r 0 (H1D.mulSmoothCLM hlo hlt r g hg ((torusGalDxPow a K r i U).2 k).1)‖ ^ 2 +
      ‖H1D.derivL2CLM hlo hlt r 0 (H1D.mulSmoothCLM hlo hlt r g hg ((torusGalDxPow a K r i U).2 k).2)‖ ^ 2 ≤
      Mg ^ 2 * (‖H1D.derivL2CLM hlo hlt r 0 ((torusGalDxPow a K r i U).2 k).1‖ ^ 2 +
        ‖H1D.derivL2CLM hlo hlt r 0 ((torusGalDxPow a K r i U).2 k).2‖ ^ 2) := fun k => by
    have h1 := hmul_L2 ((torusGalDxPow a K r i U).2 k).1
    have h2 := hmul_L2 ((torusGalDxPow a K r i U).2 k).2
    nlinarith [norm_nonneg (H1D.derivL2CLM hlo hlt r 0 (H1D.mulSmoothCLM hlo hlt r g hg ((torusGalDxPow a K r i U).2 k).1)),
      norm_nonneg (H1D.derivL2CLM hlo hlt r 0 (H1D.mulSmoothCLM hlo hlt r g hg ((torusGalDxPow a K r i U).2 k).2)),
      mul_nonneg hMg (norm_nonneg (H1D.derivL2CLM hlo hlt r 0 ((torusGalDxPow a K r i U).2 k).1)),
      mul_nonneg hMg (norm_nonneg (H1D.derivL2CLM hlo hlt r 0 ((torusGalDxPow a K r i U).2 k).2))]
  have hsum : ∑ k : Fin K,
        (‖H1D.derivL2CLM hlo hlt r 0 (H1D.mulSmoothCLM hlo hlt r g hg ((torusGalDxPow a K r i U).2 k).1)‖ ^ 2 +
         ‖H1D.derivL2CLM hlo hlt r 0 (H1D.mulSmoothCLM hlo hlt r g hg ((torusGalDxPow a K r i U).2 k).2)‖ ^ 2) ≤
      Mg ^ 2 * ∑ k : Fin K,
        (‖H1D.derivL2CLM hlo hlt r 0 ((torusGalDxPow a K r i U).2 k).1‖ ^ 2 +
         ‖H1D.derivL2CLM hlo hlt r 0 ((torusGalDxPow a K r i U).2 k).2‖ ^ 2) := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun k _ => hk k
  nlinarith [pi_pos]

/-- **Exact Galerkin nonlocal `flatT0` CLM on `TorusGal a K r`** (`1 ≤ r`):
mode `0 ↦ 0`, mode `k+1 ↦ (-gkerTMode (k+1) B_k, +gkerTMode (k+1) A_k)`. -/
def flatT0GalCLM {a : ℝ} (hlo : 0 < a) (hlt : a < π - a)
    {P : Profile} (hP : P.IsTorus) (hlo_eq : P.lo = a) (hhi_eq : P.hi = π - a)
    (K r : ℕ) (hr : 1 ≤ r) : TorusGal a K r →L[ℝ] TorusGal a K r :=
  ContinuousLinearMap.prod 0
    (ContinuousLinearMap.pi fun k : Fin K =>
      let G := gkerTModeCLM hlo hlt hP hlo_eq hhi_eq (k.1 + 1) r (Nat.succ_pos _) hr
      ContinuousLinearMap.prod
        ((-G).comp ((ContinuousLinearMap.snd ℝ _ _).comp ((ContinuousLinearMap.proj k).comp (ContinuousLinearMap.snd ℝ _ _))))
        (G.comp ((ContinuousLinearMap.fst ℝ _ _).comp ((ContinuousLinearMap.proj k).comp (ContinuousLinearMap.snd ℝ _ _)))))

/-- **Exact Galerkin linearized flat torus operator `flatLT` CLM on `TorusGal a K r`:**
`flatLTGalCLM = flatT0GalCLM - mulTorusU_Gal ∘ torusGalDxCLM`! -/
def flatLTGalCLM {a : ℝ} (hlo : 0 < a) (hlt : a < π - a)
    {P : Profile} (hP : P.IsTorus) (hlo_eq : P.lo = a) (hhi_eq : P.hi = π - a)
    (K r : ℕ) (hr : 1 ≤ r) : TorusGal a K r →L[ℝ] TorusGal a K r :=
  flatT0GalCLM hlo hlt hP hlo_eq hhi_eq K r hr -
    (mulSmoothGalCLM hlo hlt K r (torusU P) (torusU_contDiff_and_periodic hP).1).comp (torusGalDxCLM a K r)

lemma flatT0GalCLM_eq_flatLT_add_mulU_dx {a : ℝ} (hlo : 0 < a) (hlt : a < π - a)
    {P : Profile} (hP : P.IsTorus) (hlo_eq : P.lo = a) (hhi_eq : P.hi = π - a)
    (K r : ℕ) (hr : 1 ≤ r) :
    flatT0GalCLM hlo hlt hP hlo_eq hhi_eq K r hr =
      flatLTGalCLM hlo hlt hP hlo_eq hhi_eq K r hr +
        (mulSmoothGalCLM hlo hlt K r (torusU P) (torusU_contDiff_and_periodic hP).1).comp (torusGalDxCLM a K r) := by
  unfold flatLTGalCLM; abel

/-- **Exact constant-1 triangular `L²` bounds on `flatT0GalCLM`:**
- At `j = 0`: `torusGalDerivSq i 0 (flatT0GalCLM U) ≤ torusGalDerivSq i 0 (mulP U) ≤ M_φ² * torusGalDerivSq i 0 (mulPhi U)`,
- At `1 ≤ j ≤ r`: `torusGalDerivSq i j (flatT0GalCLM U) ≤ torusGalDerivSq (i + 1) (j - 1) (mulP U)`! -/
theorem flatT0GalCLM_derivSq_bounds {a : ℝ} (hlo : 0 < a) (hlt : a < π - a)
    {P : Profile} (hP : P.IsTorus) (hlo_eq : P.lo = a) (hhi_eq : P.hi = π - a)
    {K r : ℕ} (hr : 1 ≤ r) (U : TorusGal a K r) (i : ℕ) :
    torusGalDerivSq hlo hlt K r i 0 (flatT0GalCLM hlo hlt hP hlo_eq hhi_eq K r hr U) ≤
      torusGalDerivSq hlo hlt K r i 0 (mulSmoothGalCLM hlo hlt K r (pStrip P) (pStrip_contDiff hP) U) ∧
    ∀ {j : ℕ}, 1 ≤ j → j ≤ r →
      torusGalDerivSq hlo hlt K r i j (flatT0GalCLM hlo hlt hP hlo_eq hhi_eq K r hr U) ≤
        torusGalDerivSq hlo hlt K r (i + 1) (j - 1) (mulSmoothGalCLM hlo hlt K r (pStrip P) (pStrip_contDiff hP) U) := by
  let mulP := H1D.mulSmoothCLM hlo hlt r (pStrip P) (pStrip_contDiff hP)
  have hmode_dx : ∀ (j : ℕ) (k : Fin K),
      ‖H1D.derivL2CLM hlo hlt r j ((flatT0GalCLM hlo hlt hP hlo_eq hhi_eq K r hr U).2 k).1‖ ^ 2 +
      ‖H1D.derivL2CLM hlo hlt r j ((flatT0GalCLM hlo hlt hP hlo_eq hhi_eq K r hr U).2 k).2‖ ^ 2 =
      ‖H1D.derivL2CLM hlo hlt r j (gkerTModeCLM hlo hlt hP hlo_eq hhi_eq (k.1 + 1) r (Nat.succ_pos _) hr (U.2 k).2)‖ ^ 2 +
      ‖H1D.derivL2CLM hlo hlt r j (gkerTModeCLM hlo hlt hP hlo_eq hhi_eq (k.1 + 1) r (Nat.succ_pos _) hr (U.2 k).1)‖ ^ 2 := fun j k => by
    have h1 : ((flatT0GalCLM hlo hlt hP hlo_eq hhi_eq K r hr U).2 k).1 =
        -(gkerTModeCLM hlo hlt hP hlo_eq hhi_eq (k.1 + 1) r (Nat.succ_pos _) hr (U.2 k).2) := rfl
    have h2 : ((flatT0GalCLM hlo hlt hP hlo_eq hhi_eq K r hr U).2 k).2 =
        gkerTModeCLM hlo hlt hP hlo_eq hhi_eq (k.1 + 1) r (Nat.succ_pos _) hr (U.2 k).1 := rfl
    rw [h1, h2, map_neg, norm_neg]
  have hm1 : ∀ k : Fin K, ((mulSmoothGalCLM hlo hlt K r (pStrip P) (pStrip_contDiff hP) U).2 k).1 = mulP (U.2 k).1 := fun _ => rfl
  have hm2 : ∀ k : Fin K, ((mulSmoothGalCLM hlo hlt K r (pStrip P) (pStrip_contDiff hP) U).2 k).2 = mulP (U.2 k).2 := fun _ => rfl
  have hzero0 : (flatT0GalCLM hlo hlt hP hlo_eq hhi_eq K r hr U).1 = 0 := rfl
  constructor
  · rw [torusGalDerivSq_formula, torusGalDerivSq_formula, hzero0, map_zero, norm_zero, zero_pow (by norm_num : 2 ≠ 0)]
    have hsum_le : ∑ k : Fin K, ((k.1 + 1 : ℕ) : ℝ) ^ (2 * i) *
          (‖H1D.derivL2CLM hlo hlt r 0 ((flatT0GalCLM hlo hlt hP hlo_eq hhi_eq K r hr U).2 k).1‖ ^ 2 +
           ‖H1D.derivL2CLM hlo hlt r 0 ((flatT0GalCLM hlo hlt hP hlo_eq hhi_eq K r hr U).2 k).2‖ ^ 2) ≤
        ∑ k : Fin K, ((k.1 + 1 : ℕ) : ℝ) ^ (2 * i) *
          (‖H1D.derivL2CLM hlo hlt r 0 ((mulSmoothGalCLM hlo hlt K r (pStrip P) (pStrip_contDiff hP) U).2 k).1‖ ^ 2 +
           ‖H1D.derivL2CLM hlo hlt r 0 ((mulSmoothGalCLM hlo hlt K r (pStrip P) (pStrip_contDiff hP) U).2 k).2‖ ^ 2) := by
      refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [hmode_dx 0 k, hm1 k, hm2 k]
      have h1 := gkerTModeCLM_derivL2_zero_le hlo hlt hP hlo_eq hhi_eq (Nat.succ_pos k.1) hr (U.2 k).2
      have h2 := gkerTModeCLM_derivL2_zero_le hlo hlt hP hlo_eq hhi_eq (Nat.succ_pos k.1) hr (U.2 k).1
      have hs1 : ‖H1D.derivL2CLM hlo hlt r 0 (gkerTModeCLM hlo hlt hP hlo_eq hhi_eq (k.1 + 1) r (Nat.succ_pos _) hr (U.2 k).2)‖ ^ 2 ≤
          ‖H1D.derivL2CLM hlo hlt r 0 (mulP (U.2 k).2)‖ ^ 2 := by nlinarith [norm_nonneg (H1D.derivL2CLM hlo hlt r 0 (gkerTModeCLM hlo hlt hP hlo_eq hhi_eq (k.1 + 1) r (Nat.succ_pos _) hr (U.2 k).2))]
      have hs2 : ‖H1D.derivL2CLM hlo hlt r 0 (gkerTModeCLM hlo hlt hP hlo_eq hhi_eq (k.1 + 1) r (Nat.succ_pos _) hr (U.2 k).1)‖ ^ 2 ≤
          ‖H1D.derivL2CLM hlo hlt r 0 (mulP (U.2 k).1)‖ ^ 2 := by nlinarith [norm_nonneg (H1D.derivL2CLM hlo hlt r 0 (gkerTModeCLM hlo hlt hP hlo_eq hhi_eq (k.1 + 1) r (Nat.succ_pos _) hr (U.2 k).1))]
      linarith
    have h0_nn : 0 ≤ (if i = 0 then (2 * π) * ‖H1D.derivL2CLM hlo hlt r 0 ((mulSmoothGalCLM hlo hlt K r (pStrip P) (pStrip_contDiff hP) U).1)‖ ^ 2 else 0) := by
      split_ifs <;> positivity
    simp only [mul_zero, ite_self, zero_add]
    nlinarith [pi_pos]
  · intro j hj1 hjr
    rw [torusGalDerivSq_formula, torusGalDerivSq_formula, hzero0, map_zero, norm_zero, zero_pow (by norm_num : 2 ≠ 0)]
    have hsum_le : ∑ k : Fin K, ((k.1 + 1 : ℕ) : ℝ) ^ (2 * i) *
          (‖H1D.derivL2CLM hlo hlt r j ((flatT0GalCLM hlo hlt hP hlo_eq hhi_eq K r hr U).2 k).1‖ ^ 2 +
           ‖H1D.derivL2CLM hlo hlt r j ((flatT0GalCLM hlo hlt hP hlo_eq hhi_eq K r hr U).2 k).2‖ ^ 2) ≤
        ∑ k : Fin K, ((k.1 + 1 : ℕ) : ℝ) ^ (2 * (i + 1)) *
          (‖H1D.derivL2CLM hlo hlt r (j - 1) ((mulSmoothGalCLM hlo hlt K r (pStrip P) (pStrip_contDiff hP) U).2 k).1‖ ^ 2 +
           ‖H1D.derivL2CLM hlo hlt r (j - 1) ((mulSmoothGalCLM hlo hlt K r (pStrip P) (pStrip_contDiff hP) U).2 k).2‖ ^ 2) := by
      refine Finset.sum_le_sum fun k _ => ?_
      rw [hmode_dx j k, hm1 k, hm2 k]
      have h1 := gkerTModeCLM_derivL2_succ_le hlo hlt hP hlo_eq hhi_eq (Nat.succ_pos k.1) hr (U.2 k).2 hj1 hjr
      have h2 := gkerTModeCLM_derivL2_succ_le hlo hlt hP hlo_eq hhi_eq (Nat.succ_pos k.1) hr (U.2 k).1 hj1 hjr
      have hs1 : ‖H1D.derivL2CLM hlo hlt r j (gkerTModeCLM hlo hlt hP hlo_eq hhi_eq (k.1 + 1) r (Nat.succ_pos _) hr (U.2 k).2)‖ ^ 2 ≤
          ((k.1 + 1 : ℕ) : ℝ) ^ 2 * ‖H1D.derivL2CLM hlo hlt r (j - 1) (mulP (U.2 k).2)‖ ^ 2 := by
        nlinarith [norm_nonneg (H1D.derivL2CLM hlo hlt r j (gkerTModeCLM hlo hlt hP hlo_eq hhi_eq (k.1 + 1) r (Nat.succ_pos _) hr (U.2 k).2)),
          mul_nonneg (show (0 : ℝ) ≤ ((k.1 + 1 : ℕ) : ℝ) by positivity) (norm_nonneg (H1D.derivL2CLM hlo hlt r (j - 1) (mulP (U.2 k).2)))]
      have hs2 : ‖H1D.derivL2CLM hlo hlt r j (gkerTModeCLM hlo hlt hP hlo_eq hhi_eq (k.1 + 1) r (Nat.succ_pos _) hr (U.2 k).1)‖ ^ 2 ≤
          ((k.1 + 1 : ℕ) : ℝ) ^ 2 * ‖H1D.derivL2CLM hlo hlt r (j - 1) (mulP (U.2 k).1)‖ ^ 2 := by
        nlinarith [norm_nonneg (H1D.derivL2CLM hlo hlt r j (gkerTModeCLM hlo hlt hP hlo_eq hhi_eq (k.1 + 1) r (Nat.succ_pos _) hr (U.2 k).1)),
          mul_nonneg (show (0 : ℝ) ≤ ((k.1 + 1 : ℕ) : ℝ) by positivity) (norm_nonneg (H1D.derivL2CLM hlo hlt r (j - 1) (mulP (U.2 k).1)))]
      have hpow : ((k.1 + 1 : ℕ) : ℝ) ^ (2 * (i + 1)) = ((k.1 + 1 : ℕ) : ℝ) ^ (2 * i) * ((k.1 + 1 : ℕ) : ℝ) ^ 2 := by
        rw [mul_add, pow_add]
      rw [hpow, mul_assoc]
      refine mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h0_nn : 0 ≤ (if i + 1 = 0 then (2 * π) * ‖H1D.derivL2CLM hlo hlt r (j - 1) ((mulSmoothGalCLM hlo hlt K r (pStrip P) (pStrip_contDiff hP) U).1)‖ ^ 2 else 0) := by
      split_ifs <;> positivity
    simp only [mul_zero, ite_self, zero_add]
    nlinarith [pi_pos]

/-- `flatLTGalCLM` preserves `IsOddTorusGal` when `torusU P` is odd! -/
lemma flatLTGalCLM_odd {a : ℝ} (hlo : 0 < a) (hlt : a < π - a)
    {P : Profile} (hP : P.IsTorus) (hlo_eq : P.lo = a) (hhi_eq : P.hi = π - a)
    (hU_odd : ∀ y, torusU P (-y) = -torusU P y)
    {K r : ℕ} (hr : 1 ≤ r) {U : TorusGal a K r} (hU : IsOddTorusGal a K r U) :
    IsOddTorusGal a K r (flatLTGalCLM hlo hlt hP hlo_eq hhi_eq K r hr U) := by
  have hrep_neg : ∀ (u : H1D a (π - a) r) (y : ℝ), y ∈ symE a (π - a) →
      H1D.derivRep a (π - a) r (-u) 0 y = -H1D.derivRep a (π - a) r u 0 y := fun u y hy => by
    have h := H1D.derivRep_smul_pt hlo r (-1 : ℝ) u hr hy
    rw [neg_one_smul] at h; linarith
  have hrep_sub : ∀ (u v : H1D a (π - a) r) (y : ℝ), y ∈ symE a (π - a) →
      H1D.derivRep a (π - a) r (u - v) 0 y = H1D.derivRep a (π - a) r u 0 y - H1D.derivRep a (π - a) r v 0 y := fun u v y hy => by
    rw [show u - v = u + (-v) from sub_eq_add_neg u v, H1D.derivRep_add_pt hlo hlt r u (-v) hr hy, hrep_neg v y hy]; ring
  have hrep_zero : ∀ y ∈ symE a (π - a), H1D.derivRep a (π - a) r (0 : H1D a (π - a) r) 0 y = 0 := fun y hy => by
    have h := H1D.derivRep_smul_pt hlo r (0 : ℝ) (0 : H1D a (π - a) r) hr hy
    simpa using h
  have hrep_smul : ∀ (c : ℝ) (u : H1D a (π - a) r) (y : ℝ), y ∈ symE a (π - a) →
      H1D.derivRep a (π - a) r (c • u) 0 y = c * H1D.derivRep a (π - a) r u 0 y := fun c u y hy =>
    H1D.derivRep_smul_pt hlo r c u hr hy
  have hrep_mulU : ∀ (u : H1D a (π - a) r) (y : ℝ), y ∈ symE a (π - a) →
      H1D.derivRep a (π - a) r (H1D.mulSmoothCLM hlo hlt r (torusU P) (torusU_contDiff_and_periodic hP).1 u) 0 y =
        torusU P y * H1D.derivRep a (π - a) r u 0 y := fun u y hy => by
    have h := (H1D.mulSmoothCLM_derivRep hlo hlt r (torusU P) (torusU_contDiff_and_periodic hP).1 u 0 (Nat.zero_le _)).2 hr y hy
    simpa using h
  refine ⟨fun y hy => ?_, fun k => ⟨fun y hy => ?_, fun y hy => ?_⟩⟩
  · have h0 : (flatLTGalCLM hlo hlt hP hlo_eq hhi_eq K r hr U).1 = 0 := by
      change (0 : H1D a (π - a) r) - H1D.mulSmoothCLM hlo hlt r (torusU P) (torusU_contDiff_and_periodic hP).1 0 = 0
      rw [map_zero, sub_self]
    have hny : -y ∈ symE a (π - a) := ⟨by rw [abs_neg]; exact hy.1, by rw [abs_neg]; exact hy.2⟩
    rw [h0, hrep_zero (-y) hny, hrep_zero y hy, neg_zero]
  · have hny : -y ∈ symE a (π - a) := ⟨by rw [abs_neg]; exact hy.1, by rw [abs_neg]; exact hy.2⟩
    change H1D.derivRep a (π - a) r (-gkerTModeCLM hlo hlt hP hlo_eq hhi_eq (k.1 + 1) r (Nat.succ_pos _) hr (U.2 k).2 -
        H1D.mulSmoothCLM hlo hlt r (torusU P) (torusU_contDiff_and_periodic hP).1 (-(((k.1 + 1 : ℕ) : ℝ)) • (U.2 k).2)) 0 (-y) =
      -H1D.derivRep a (π - a) r (-gkerTModeCLM hlo hlt hP hlo_eq hhi_eq (k.1 + 1) r (Nat.succ_pos _) hr (U.2 k).2 -
        H1D.mulSmoothCLM hlo hlt r (torusU P) (torusU_contDiff_and_periodic hP).1 (-(((k.1 + 1 : ℕ) : ℝ)) • (U.2 k).2)) 0 y
    rw [hrep_sub _ _ (-y) hny, hrep_sub _ _ y hy, hrep_neg _ (-y) hny, hrep_neg _ y hy,
      hrep_mulU _ (-y) hny, hrep_mulU _ y hy, hrep_smul _ _ (-y) hny, hrep_smul _ _ y hy,
      ((gkerTModeCLM_parity_and_Gev_God hlo hlt hP hlo_eq hhi_eq (Nat.succ_pos k.1) hr (U.2 k).2).2 (hU.2 k).2 y hy).2,
      hU_odd y, (hU.2 k).2 y hy]
    ring
  · have hny : -y ∈ symE a (π - a) := ⟨by rw [abs_neg]; exact hy.1, by rw [abs_neg]; exact hy.2⟩
    change H1D.derivRep a (π - a) r (gkerTModeCLM hlo hlt hP hlo_eq hhi_eq (k.1 + 1) r (Nat.succ_pos _) hr (U.2 k).1 -
        H1D.mulSmoothCLM hlo hlt r (torusU P) (torusU_contDiff_and_periodic hP).1 ((((k.1 + 1 : ℕ) : ℝ)) • (U.2 k).1)) 0 (-y) =
      H1D.derivRep a (π - a) r (gkerTModeCLM hlo hlt hP hlo_eq hhi_eq (k.1 + 1) r (Nat.succ_pos _) hr (U.2 k).1 -
        H1D.mulSmoothCLM hlo hlt r (torusU P) (torusU_contDiff_and_periodic hP).1 ((((k.1 + 1 : ℕ) : ℝ)) • (U.2 k).1)) 0 y
    rw [hrep_sub _ _ (-y) hny, hrep_sub _ _ y hy, hrep_mulU _ (-y) hny, hrep_mulU _ y hy,
      hrep_smul _ _ (-y) hny, hrep_smul _ _ y hy,
      ((gkerTModeCLM_parity_and_Gev_God hlo hlt hP hlo_eq hhi_eq (Nat.succ_pos k.1) hr (U.2 k).1).1 (hU.2 k).1 y hy).2,
      hU_odd y, (hU.2 k).1 y hy]
    ring

/-- **Exact `opK`/`opD` modewise identity for `flatLTGalCLM` on `SquareTorus.HA a`:**
for `IsOddTorusGal U` and `0 ≤ torusU P` on `Icc a (π - a)`, multiplying mode `k + 1` of `flatLTGalCLM U`
by `P.φ` and restricting to `E₊` gives EXACTLY `(k+1) • opK (φ B_k)` and `-(k+1) • opD (φ A_k)`! -/
theorem flatLTGalCLM_mode_opK_opD {a : ℝ} (ha0 : 0 < a) (ha : a < π / 2)
    {P : Profile} (hP : P.IsTorus) (hlo_eq : P.lo = a) (hhi_eq : P.hi = π - a)
    (hU_nonneg : ∀ y ∈ Icc a (π - a), 0 ≤ torusU P y)
    {K r : ℕ} (hr : 1 ≤ r) {U : TorusGal a K r} (hU : IsOddTorusGal a K r U) (k : Fin K) :
    let hlt : a < π - a := by linarith
    let mulφ := H1D.mulSmoothCLM ha0 hlt r P.φ hP.φ_smooth
    let R := restrictEplusCLM ha0 ha
    let e_k : SquareTorus.HA a := R (H1D.derivL2CLM ha0 hlt r 0 (mulφ (U.2 k).1))
    let g_k : SquareTorus.HA a := R (H1D.derivL2CLM ha0 hlt r 0 (mulφ (U.2 k).2))
    R (H1D.derivL2CLM ha0 hlt r 0 (mulφ ((flatLTGalCLM ha0 hlt hP hlo_eq hhi_eq K r hr U).2 k).1)) =
      (((k.1 + 1 : ℕ) : ℝ)) • opKCLMTorus ha0 ha hP (k.1 + 1) (Nat.succ_pos _) g_k ∧
    R (H1D.derivL2CLM ha0 hlt r 0 (mulφ ((flatLTGalCLM ha0 hlt hP hlo_eq hhi_eq K r hr U).2 k).2)) =
      -((((k.1 + 1 : ℕ) : ℝ)) • opDCLMTorus ha0 ha hP (k.1 + 1) (Nat.succ_pos _) e_k) := by
  intro hlt mulφ R e_k g_k
  have hsubE : Icc a (π - a) ⊆ symE a (π - a) := fun y hy => by rw [symE_eq_union ha0]; exact Or.inr hy
  have hR_deriv : ∀ u : H1D a (π - a) r,
      (R (H1D.derivL2CLM ha0 hlt r 0 (mulφ u)) : ℝ → ℝ) =ᵐ[SquareTorus.μA a]
        fun y => P.φ y * H1D.derivRep a (π - a) r u 0 y := fun u => by
    filter_upwards [restrictEplusCLM_coeFn ha0 ha (H1D.derivL2CLM ha0 hlt r 0 (mulφ u)),
      SquareTorus.ae_μA_iff.2 (ae_mono (Measure.restrict_mono hsubE le_rfl)
        (H1D.derivL2CLM_coeFn ha0 hlt r 0 (Nat.zero_le _) (mulφ u))),
      SquareTorus.ae_μA_iff.2 (ae_restrict_mem measurableSet_Icc)] with y h1 h2 hy
    rw [h1, h2]
    have h := (H1D.mulSmoothCLM_derivRep ha0 hlt r P.φ hP.φ_smooth u 0 (Nat.zero_le _)).2 hr y (hsubE hy)
    simpa using h
  have hrep_neg : ∀ (u : H1D a (π - a) r) (y : ℝ), y ∈ symE a (π - a) →
      H1D.derivRep a (π - a) r (-u) 0 y = -H1D.derivRep a (π - a) r u 0 y := fun u y hy => by
    have h := H1D.derivRep_smul_pt ha0 r (-1 : ℝ) u hr hy
    rw [neg_one_smul] at h; linarith
  have hrep_sub : ∀ (u v : H1D a (π - a) r) (y : ℝ), y ∈ symE a (π - a) →
      H1D.derivRep a (π - a) r (u - v) 0 y = H1D.derivRep a (π - a) r u 0 y - H1D.derivRep a (π - a) r v 0 y := fun u v y hy => by
    rw [show u - v = u + (-v) from sub_eq_add_neg u v, H1D.derivRep_add_pt ha0 hlt r u (-v) hr hy, hrep_neg v y hy]; ring
  have hrep_smul : ∀ (c : ℝ) (u : H1D a (π - a) r) (y : ℝ), y ∈ symE a (π - a) →
      H1D.derivRep a (π - a) r (c • u) 0 y = c * H1D.derivRep a (π - a) r u 0 y := fun c u y hy =>
    H1D.derivRep_smul_pt ha0 r c u hr hy
  have hrep_mulU : ∀ (u : H1D a (π - a) r) (y : ℝ), y ∈ symE a (π - a) →
      H1D.derivRep a (π - a) r (H1D.mulSmoothCLM ha0 hlt r (torusU P) (torusU_contDiff_and_periodic hP).1 u) 0 y =
        torusU P y * H1D.derivRep a (π - a) r u 0 y := fun u y hy => by
    have h := (H1D.mulSmoothCLM_derivRep ha0 hlt r (torusU P) (torusU_contDiff_and_periodic hP).1 u 0 (Nat.zero_le _)).2 hr y hy
    simpa using h
  constructor
  · apply Lp.ext
    filter_upwards [hR_deriv ((flatLTGalCLM ha0 hlt hP hlo_eq hhi_eq K r hr U).2 k).1,
      Lp.coeFn_smul (((k.1 + 1 : ℕ) : ℝ)) (opKCLMTorus ha0 ha hP (k.1 + 1) (Nat.succ_pos _) g_k),
      opKCLMTorus_apply_ae ha0 ha hP hlo_eq hhi_eq (k.1 + 1) (Nat.succ_pos _) g_k,
      hR_deriv (U.2 k).2,
      SquareTorus.ae_μA_iff.2 (ae_restrict_mem measurableSet_Icc)] with y hL hsmul hopK hg hy
    rw [hL, hsmul, Pi.smul_apply, smul_eq_mul, hopK]
    have hL_pt : H1D.derivRep a (π - a) r ((flatLTGalCLM ha0 hlt hP hlo_eq hhi_eq K r hr U).2 k).1 0 y =
        (((k.1 + 1 : ℕ) : ℝ)) * (torusU P y * H1D.derivRep a (π - a) r (U.2 k).2 0 y -
          (torusShear P).God (((k.1 + 1 : ℕ) : ℝ)) (fun t => P.φ t ^ 2 * H1D.derivRep a (π - a) r (U.2 k).2 0 t) y) := by
      change H1D.derivRep a (π - a) r (-gkerTModeCLM ha0 hlt hP hlo_eq hhi_eq (k.1 + 1) r (Nat.succ_pos _) hr (U.2 k).2 -
          H1D.mulSmoothCLM ha0 hlt r (torusU P) (torusU_contDiff_and_periodic hP).1 (-(((k.1 + 1 : ℕ) : ℝ)) • (U.2 k).2)) 0 y = _
      rw [hrep_sub _ _ y (hsubE hy), hrep_neg _ y (hsubE hy), hrep_mulU _ y (hsubE hy), hrep_smul _ _ y (hsubE hy),
        ((gkerTModeCLM_parity_and_Gev_God ha0 hlt hP hlo_eq hhi_eq (Nat.succ_pos k.1) hr (U.2 k).2).2 (hU.2 k).2 y (hsubE hy)).1,
        Real.sign_of_pos (by linarith [hy.1]), abs_of_pos (by linarith [hy.1])]
      ring
    rw [hL_pt]
    unfold Shear.opK Shear.UB Shear.God torusShear
    simp only [zero_mul, add_zero, hlo_eq, hhi_eq, abs_of_nonneg (hU_nonneg y hy)]
    have hGod_eq : (∫ t in a..(π - a), (gkerT (((k.1 + 1 : ℕ) : ℝ)) (y - t) - gkerT (((k.1 + 1 : ℕ) : ℝ)) (y + t)) *
          (P.φ t ^ 2 * H1D.derivRep a (π - a) r (U.2 k).2 0 t)) =
        ∫ t in a..(π - a), (gkerT (((k.1 + 1 : ℕ) : ℝ)) (y - t) - gkerT (((k.1 + 1 : ℕ) : ℝ)) (y + t)) *
          (P.φ t * (g_k : ℝ → ℝ) t) := by
      rw [intervalIntegral.integral_of_le hlt.le, intervalIntegral.integral_of_le hlt.le,
        Measure.restrict_congr_set Ioc_ae_eq_Icc]
      refine integral_congr_ae ?_
      filter_upwards [SquareTorus.ae_μA_iff.1 (hR_deriv (U.2 k).2)] with t ht
      rw [ht]; ring
    rw [hGod_eq, show (g_k : ℝ → ℝ) y = P.φ y * H1D.derivRep a (π - a) r (U.2 k).2 0 y from hg]; ring
  · apply Lp.ext
    filter_upwards [hR_deriv ((flatLTGalCLM ha0 hlt hP hlo_eq hhi_eq K r hr U).2 k).2,
      Lp.coeFn_neg ((((k.1 + 1 : ℕ) : ℝ)) • opDCLMTorus ha0 ha hP (k.1 + 1) (Nat.succ_pos _) e_k),
      Lp.coeFn_smul (((k.1 + 1 : ℕ) : ℝ)) (opDCLMTorus ha0 ha hP (k.1 + 1) (Nat.succ_pos _) e_k),
      opDCLMTorus_apply_ae ha0 ha hP hlo_eq hhi_eq (k.1 + 1) (Nat.succ_pos _) e_k,
      hR_deriv (U.2 k).1,
      SquareTorus.ae_μA_iff.2 (ae_restrict_mem measurableSet_Icc)] with y hL hneg hsmul hopD he hy
    rw [hL, hneg, Pi.neg_apply, hsmul, Pi.smul_apply, smul_eq_mul, hopD]
    have hL_pt : H1D.derivRep a (π - a) r ((flatLTGalCLM ha0 hlt hP hlo_eq hhi_eq K r hr U).2 k).2 0 y =
        -((((k.1 + 1 : ℕ) : ℝ)) * (torusU P y * H1D.derivRep a (π - a) r (U.2 k).1 0 y -
          (torusShear P).Gev (((k.1 + 1 : ℕ) : ℝ)) (fun t => P.φ t ^ 2 * H1D.derivRep a (π - a) r (U.2 k).1 0 t) y)) := by
      change H1D.derivRep a (π - a) r (gkerTModeCLM ha0 hlt hP hlo_eq hhi_eq (k.1 + 1) r (Nat.succ_pos _) hr (U.2 k).1 -
          H1D.mulSmoothCLM ha0 hlt r (torusU P) (torusU_contDiff_and_periodic hP).1 ((((k.1 + 1 : ℕ) : ℝ)) • (U.2 k).1)) 0 y = _
      rw [hrep_sub _ _ y (hsubE hy), hrep_mulU _ y (hsubE hy), hrep_smul _ _ y (hsubE hy),
        ((gkerTModeCLM_parity_and_Gev_God ha0 hlt hP hlo_eq hhi_eq (Nat.succ_pos k.1) hr (U.2 k).1).1 (hU.2 k).1 y (hsubE hy)).1,
        abs_of_pos (by linarith [hy.1])]
      ring
    rw [hL_pt]
    unfold Shear.opD Shear.UB Shear.Gev torusShear
    simp only [zero_mul, add_zero, hlo_eq, hhi_eq, abs_of_nonneg (hU_nonneg y hy)]
    have hGev_eq : (∫ t in a..(π - a), (gkerT (((k.1 + 1 : ℕ) : ℝ)) (y - t) + gkerT (((k.1 + 1 : ℕ) : ℝ)) (y + t)) *
          (P.φ t ^ 2 * H1D.derivRep a (π - a) r (U.2 k).1 0 t)) =
        ∫ t in a..(π - a), (gkerT (((k.1 + 1 : ℕ) : ℝ)) (y - t) + gkerT (((k.1 + 1 : ℕ) : ℝ)) (y + t)) *
          (P.φ t * (e_k : ℝ → ℝ) t) := by
      rw [intervalIntegral.integral_of_le hlt.le, intervalIntegral.integral_of_le hlt.le,
        Measure.restrict_congr_set Ioc_ae_eq_Icc]
      refine integral_congr_ae ?_
      filter_upwards [SquareTorus.ae_μA_iff.1 (hR_deriv (U.2 k).1)] with t ht
      rw [ht]; ring
    rw [hGev_eq, show (e_k : ℝ → ℝ) y = P.φ y * H1D.derivRep a (π - a) r (U.2 k).1 0 y from he]; ring

/-! ### Section 3D: `flatLT_torusGalSynth_eq`, Mode-1 IBP & Half-Periodicity, and Nonlocal `ℬ` Transport Pairing -/

private lemma hasDerivWithinAt_antideriv_Icc {u v y₀ y : ℝ} (huv : u < v) (hy₀ : y₀ ∈ Icc u v)
    (hy : y ∈ Icc u v) {g : ℝ → ℝ} (hg : ContinuousOn g (Icc u v)) (c : ℝ) :
    HasDerivWithinAt (fun t => c + ∫ s in y₀..t, g s) (g y) (Icc u v) y := by
  have hint : IntervalIntegrable g volume u v := hg.intervalIntegrable_of_Icc huv.le
  have hint_y : IntervalIntegrable g volume y₀ y :=
    hint.mono_set (uIcc_subset_uIcc (by rw [uIcc_of_le huv.le]; exact hy₀) (by rw [uIcc_of_le huv.le]; exact hy))
  have hhd : HasDerivWithinAt (fun t => ∫ s in y₀..t, g s) (g y) (Icc u v) y := by
    rw [hasDerivWithinAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    have hcont_at := hg y hy
    rw [Metric.continuousWithinAt_iff] at hcont_at
    obtain ⟨δ, hδ, hδ_bd⟩ := hcont_at (ε / 2) (half_pos hε)
    refine ⟨δ, hδ, fun t ⟨ht_mem, ht_ne⟩ hdist => ?_⟩
    rw [slope_def_field, Real.dist_eq]
    have hyt : IntervalIntegrable g volume y t :=
      hint.mono_set (uIcc_subset_uIcc (by rw [uIcc_of_le huv.le]; exact hy) (by rw [uIcc_of_le huv.le]; exact ht_mem))
    have hsub_int : (∫ s in y₀..t, g s) - (∫ s in y₀..y, g s) = ∫ s in y..t, g s := by
      linarith [intervalIntegral.integral_add_adjacent_intervals hint_y hyt]
    have hconst_int : (t - y) * g y = ∫ _s in y..t, g y := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
    have hne : t - y ≠ 0 := sub_ne_zero.2 ht_ne
    have hdiff_eq : ((∫ s in y₀..t, g s) - (∫ s in y₀..y, g s)) / (t - y) - g y =
        (∫ s in y..t, (g s - g y)) / (t - y) := by
      rw [hsub_int, intervalIntegral.integral_sub hyt intervalIntegrable_const, ← hconst_int]
      field_simp [hne]
    rw [hdiff_eq, abs_div]
    have hbound : |∫ s in y..t, (g s - g y)| ≤ (ε / 2) * |t - y| := by
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (C := ε / 2) fun s hs => by
        have hs_u : s ∈ uIcc y t := Ioc_subset_Icc_self hs
        have hs_Icc : s ∈ Icc u v := uIcc_subset_Icc hy ht_mem hs_u
        have hs_dist : dist s y < δ := by
          rw [Real.dist_eq] at hdist ⊢
          rcases le_total y t with hyt_le | hty_le
          · rw [uIcc_of_le hyt_le] at hs_u
            rw [abs_of_nonneg (by linarith [hyt_le])] at hdist
            rw [abs_of_nonneg (by linarith [hs_u.1])]
            linarith [hs_u.2]
          · rw [uIcc_of_ge hty_le] at hs_u
            rw [abs_of_nonpos (by linarith [hty_le])] at hdist
            rw [abs_of_nonpos (by linarith [hs_u.2])]
            linarith [hs_u.1]
        rw [Real.norm_eq_abs]
        exact (Real.dist_eq (g s) (g y) ▸ hδ_bd hs_Icc hs_dist).le
      rw [Real.norm_eq_abs] at h1
      exact h1
    rw [div_lt_iff₀ (abs_pos.2 hne)]
    nlinarith [abs_pos.2 hne]
  have hadd := (hasDerivWithinAt_const y (Icc u v) c).add hhd
  rw [zero_add] at hadd; exact hadd

private lemma h1d_derivRep0_contDiffOn_one {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi)
    {r : ℕ} (hr : 2 ≤ r) (u : H1D lo hi r) :
    ContDiffOn ℝ 1 (H1D.derivRep lo hi r u 0) (symE lo hi) := by
  have hcont1 : ContinuousOn (H1D.derivRep lo hi r u 1) (symE lo hi) :=
    H1D.derivRep_continuousOn hlo hlt r u 1 (by omega)
  have hstep := H1D.derivRep_step lo hi r u (by omega : 0 < r)
  have hcd_pos : ContDiffOn ℝ 1 (H1D.derivRep lo hi r u 0) (Icc lo hi) := by
    have hcont1_p : ContinuousOn (H1D.derivRep lo hi r u 1) (Icc lo hi) :=
      hcont1.mono fun t ht => by rw [symE_eq_union hlo]; exact Or.inr ht
    have hhd : ∀ y ∈ Icc lo hi, HasDerivWithinAt (H1D.derivRep lo hi r u 0)
        (H1D.derivRep lo hi r u 1 y) (Icc lo hi) y := fun y hy => by
      have h := hasDerivWithinAt_antideriv_Icc hlt (left_mem_Icc.2 hlt.le) hy hcont1_p (u.2 ⟨0, by omega⟩).2
      refine h.congr (fun t ht => ?_) ?_
      · rw [hstep]; simp [H1D.antiderivStep, hlo.le.trans ht.1]
      · rw [hstep]; simp [H1D.antiderivStep, hlo.le.trans hy.1]
    exact (contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc hlt)).2
      ⟨fun y hy => (hhd y hy).differentiableWithinAt,
       hcont1_p.congr fun y hy => (hhd y hy).derivWithin (uniqueDiffOn_Icc hlt y hy)⟩
  have hcd_neg : ContDiffOn ℝ 1 (H1D.derivRep lo hi r u 0) (Icc (-hi) (-lo)) := by
    have hcont1_n : ContinuousOn (H1D.derivRep lo hi r u 1) (Icc (-hi) (-lo)) :=
      hcont1.mono fun t ht => by rw [symE_eq_union hlo]; exact Or.inl ht
    have hhd : ∀ y ∈ Icc (-hi) (-lo), HasDerivWithinAt (H1D.derivRep lo hi r u 0)
        (H1D.derivRep lo hi r u 1 y) (Icc (-hi) (-lo)) y := fun y hy => by
      have h := hasDerivWithinAt_antideriv_Icc (by linarith : -hi < -lo) (right_mem_Icc.2 (by linarith)) hy hcont1_n (u.2 ⟨0, by omega⟩).1
      refine h.congr (fun t ht => ?_) ?_
      · rw [hstep]; have hnt : ¬(0 ≤ t) := by linarith [ht.2, hlo]
        simp [H1D.antiderivStep, hnt]
      · rw [hstep]; have hny : ¬(0 ≤ y) := by linarith [hy.2, hlo]
        simp [H1D.antiderivStep, hny]
    exact (contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc (by linarith : -hi < -lo))).2
      ⟨fun y hy => (hhd y hy).differentiableWithinAt,
       hcont1_n.congr fun y hy => (hhd y hy).derivWithin (uniqueDiffOn_Icc (by linarith : -hi < -lo) y hy)⟩
  rw [symE_eq_union hlo]
  intro y hy
  rcases hy with hy_neg | hy_pos
  · have hnhds : Icc (-hi) (-lo) ∈ 𝓝[Icc (-hi) (-lo) ∪ Icc lo hi] y := by
      rw [mem_nhdsWithin]
      refine ⟨Iio 0, isOpen_Iio, show y < 0 by linarith [hy_neg.2, hlo], fun z ⟨hz0, hz⟩ => ?_⟩
      rcases hz with h1 | h2
      · exact h1
      · exfalso; have : z < 0 := hz0; linarith [h2.1, hlo]
    exact (hcd_neg y hy_neg).mono_of_mem_nhdsWithin hnhds
  · have hnhds : Icc lo hi ∈ 𝓝[Icc (-hi) (-lo) ∪ Icc lo hi] y := by
      rw [mem_nhdsWithin]
      refine ⟨Ioi 0, isOpen_Ioi, show 0 < y by linarith [hy_pos.1, hlo], fun z ⟨hz0, hz⟩ => ?_⟩
      rcases hz with h1 | h2
      · exfalso; have : 0 < z := hz0; linarith [h1.2, hlo]
      · exact h2
    exact (hcd_pos y hy_pos).mono_of_mem_nhdsWithin hnhds

private lemma flatLT_mode0_eq_zero (ϱ : GevreyBump) {d₀ : ℝ} (hd₀ : 0 < d₀) (hd₀' : d₀ < 1 / 4)
    {P : Profile} (hP : P.IsTorus) {u : ℝ → ℝ} (hu_cont : ContinuousOn u P.E)
    {q : ℝ × ℝ} (hq : q.2 ∈ P.E) :
    flatLT ϱ d₀ P (fun p => if p.2 ∈ P.E then u p.2 else 0) q = 0 := by
  have hderiv0 : ∀ p : ℝ × ℝ, deriv (fun x => if p.2 ∈ P.E then u p.2 else 0) p.1 = 0 := fun _ => deriv_const _ _
  have hTcut0 : Tcut ϱ d₀ 1 P 0 (fun r => P.p r.2 * deriv (fun x => if r.2 ∈ P.E then u r.2 else 0) r.1) q = 0 := by
    unfold Tcut; simp
  have hKfar0 : ∫ x' in (-π)..π, ∫ y' in P.E,
      P.p y' * ((if q.2 ∈ P.E then u q.2 else 0) - (if y' ∈ P.E then u y' else 0)) *
        (WaveTorusVel.Kfar ϱ d₀ (q.1 - x', q.2 - y')).2 = 0 := by
    have hK_cd := (WaveTorusVel.Kfar_contDiff_and_bound ϱ hd₀ hd₀').1
    have hK2_cont : Continuous (fun z : ℝ × ℝ => (WaveTorusVel.Kfar ϱ d₀ z).2) :=
      continuous_snd.comp hK_cd.continuous
    have hp_cont : ContinuousOn P.p P.E := by
      refine (pStrip_contDiff hP).continuous.continuousOn.congr fun y hy => ?_
      exact (pStrip_eq_p_of_mem_E hP hy).symm
    have hE_eq : P.E = symE P.lo P.hi := rfl
    have hE_comp : IsCompact P.E := hE_eq ▸ isCompact_symE hP.lo_pos
    have hE_meas : MeasurableSet P.E := hE_eq ▸ measurableSet_symE hP.lo_pos
    have hF_cont : ContinuousOn (fun p : ℝ × ℝ => P.p p.2 * (u q.2 - u p.2) * (WaveTorusVel.Kfar ϱ d₀ (q.1 - p.1, q.2 - p.2)).2)
        (Icc (-π) π ×ˢ P.E) :=
      ((hp_cont.comp continuousOn_snd fun _ (h : _ ∈ Icc (-π) π ×ˢ P.E) => h.2).mul
        (continuousOn_const.sub (hu_cont.comp continuousOn_snd fun _ (h : _ ∈ Icc (-π) π ×ˢ P.E) => h.2))).mul
        (hK2_cont.comp ((continuous_const.sub continuous_fst).prodMk (continuous_const.sub continuous_snd))).continuousOn
    have hF_int : Integrable (fun p : ℝ × ℝ => P.p p.2 * (u q.2 - u p.2) * (WaveTorusVel.Kfar ϱ d₀ (q.1 - p.1, q.2 - p.2)).2)
        ((volume.restrict (Icc (-π) π)).prod (volume.restrict P.E)) := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
      exact hF_cont.integrableOn_compact (isCompact_Icc.prod hE_comp)
    have hcongr1 : (∫ x' in (-π)..π, ∫ y' in P.E,
        P.p y' * ((if q.2 ∈ P.E then u q.2 else 0) - (if y' ∈ P.E then u y' else 0)) * (WaveTorusVel.Kfar ϱ d₀ (q.1 - x', q.2 - y')).2) =
        ∫ x' in Icc (-π) π, ∫ y' in P.E, P.p y' * (u q.2 - u y') * (WaveTorusVel.Kfar ϱ d₀ (q.1 - x', q.2 - y')).2 := by
      rw [intervalIntegral.integral_of_le (by linarith [pi_pos]), Measure.restrict_congr_set Ioc_ae_eq_Icc]
      refine setIntegral_congr_fun measurableSet_Icc fun x' _ => ?_
      refine setIntegral_congr_fun hE_meas fun y' hy' => by simp [hq, hy']
    rw [hcongr1, ← integral_prod _ hF_int, integral_prod_symm _ hF_int]
    refine setIntegral_eq_zero_of_forall_eq_zero fun y' _ => ?_
    rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le (by linarith [pi_pos])]
    have hpull : (∫ x' in (-π)..π, P.p y' * (u q.2 - u y') * (WaveTorusVel.Kfar ϱ d₀ (q.1 - x', q.2 - y')).2) =
        (P.p y' * (u q.2 - u y')) * ∫ x' in (-π)..π, (WaveTorusVel.Kfar ϱ d₀ (q.1 - x', q.2 - y')).2 := by
      rw [intervalIntegral.integral_const_mul]
    rw [hpull]
    have hodd_int : ∫ x' in (-π)..π, (WaveTorusVel.Kfar ϱ d₀ (q.1 - x', q.2 - y')).2 = 0 := by
      let g : ℝ → ℝ := fun t => (WaveTorusVel.Kfar ϱ d₀ (t, q.2 - y')).2
      have hg_per : Function.Periodic g (2 * π) := fun t => by
        dsimp only [g]; exact congrArg Prod.snd (WaveTorusVel.Kfar_periodic2 ϱ d₀ t (q.2 - y')).1
      have hg_odd : ∀ t, g (-t) = -g t := fun t => by
        dsimp only [g]; exact congrArg Prod.snd (WaveTorusVel.Kfar_refl_fst ϱ hd₀ hd₀' t (q.2 - y'))
      have hcomp : ∫ x' in (-π)..π, g (q.1 - x') = ∫ t in (q.1 - π)..(q.1 + π), g t := by
        have h := intervalIntegral.integral_comp_sub_left g q.1 (a := -π) (b := π)
        rwa [sub_neg_eq_add] at h
      have hshift : ∫ t in (q.1 - π)..(q.1 + π), g t = ∫ t in (-π)..π, g t := by
        have h := hg_per.intervalIntegral_add_eq (q.1 - π) (-π)
        rwa [show q.1 - π + 2 * π = q.1 + π by ring, show -π + 2 * π = π by ring] at h
      have hneg : ∫ t in (-π)..π, g t = -(∫ t in (-π)..π, g t) := by
        have h := intervalIntegral.integral_comp_neg g (a := -π) (b := π)
        simp only [neg_neg] at h
        simp_rw [hg_odd] at h
        rw [intervalIntegral.integral_neg] at h
        linarith
      change ∫ x' in (-π)..π, g (q.1 - x') = 0
      rw [hcomp, hshift]; linarith
    rw [hodd_int, mul_zero]
  unfold flatLT flatT0
  rw [hTcut0, hKfar0, hderiv0 q]; ring

private lemma flatLT_add_of_bdd (ϱ : GevreyBump) {d₀ : ℝ} (hd₀ : 0 < d₀) (hd₀' : d₀ < 1 / 4)
    {P : Profile} (hP : P.IsTorus) {f g : ℝ × ℝ → ℝ}
    (hf_cont : ContinuousOn f ((univ : Set ℝ) ×ˢ P.E)) (hg_cont : ContinuousOn g ((univ : Set ℝ) ×ˢ P.E))
    (hf_dx : ∀ y ∈ P.E, ∀ x, DifferentiableAt ℝ (fun t => f (t, y)) x)
    (hg_dx : ∀ y ∈ P.E, ∀ x, DifferentiableAt ℝ (fun t => g (t, y)) x)
    (hf_dx_cont : ContinuousOn (fun r : ℝ × ℝ => deriv (fun t => f (t, r.2)) r.1) ((univ : Set ℝ) ×ˢ P.E))
    (hg_dx_cont : ContinuousOn (fun r : ℝ × ℝ => deriv (fun t => g (t, r.2)) r.1) ((univ : Set ℝ) ×ˢ P.E))
    (hf_per : PerX 1 f) (hg_per : PerX 1 g)
    {q : ℝ × ℝ} (hq : q.2 ∈ P.E) :
    flatLT ϱ d₀ P (fun p => f p + g p) q = flatLT ϱ d₀ P f q + flatLT ϱ d₀ P g q := by
  have hE_eq : P.E = symE P.lo P.hi := rfl
  have hE_comp : IsCompact P.E := hE_eq ▸ isCompact_symE hP.lo_pos
  have hE_meas : MeasurableSet P.E := hE_eq ▸ measurableSet_symE hP.lo_pos
  have hp_cont : ContinuousOn P.p P.E :=
    (pStrip_contDiff hP).continuous.continuousOn.congr fun y hy => (pStrip_eq_p_of_mem_E hP hy).symm
  have hTcut_int : ∀ (h : ℝ × ℝ → ℝ),
      ContinuousOn h ((univ : Set ℝ) ×ˢ P.E) → PerX 1 h →
      Integrable (fun p : ℝ × ℝ => Gcut ϱ d₀ (q.1 - p.1, q.2 - p.2) * (P.p p.2 * h p))
        (volume.prod (volume.restrict P.E)) := fun h hh_cont hh_per => by
    obtain ⟨Mh, hMh⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 2 * π)).prod hE_comp).exists_bound_of_continuousOn
      (hh_cont.mono (prod_mono (subset_univ _) subset_rfl))
    obtain ⟨Mp, hMp⟩ := hE_comp.exists_bound_of_continuousOn hp_cont
    have hh_glob : ∀ p : ℝ × ℝ, p.2 ∈ P.E → ‖h p‖ ≤ max Mh 0 := fun p hp => by
      have hper' : Function.Periodic (fun t => h (t, p.2)) (2 * π) := fun t => by
        have := hh_per (t, p.2); simpa only [mul_one] using this
      let k : ℤ := ⌊p.1 / (2 * π)⌋
      have hx0 : p.1 - (k : ℝ) * (2 * π) ∈ Icc (0 : ℝ) (2 * π) := by
        have h1 : (k : ℝ) ≤ p.1 / (2 * π) := Int.floor_le _
        have h2 : p.1 / (2 * π) < (k : ℝ) + 1 := Int.lt_floor_add_one _
        exact ⟨by nlinarith [pi_pos, div_mul_cancel₀ p.1 Real.two_pi_pos.ne'],
               by nlinarith [pi_pos, div_mul_cancel₀ p.1 Real.two_pi_pos.ne']⟩
      have heq : h (p.1 - (k : ℝ) * (2 * π), p.2) = h p := by
        have := hper'.int_mul (-k) p.1
        simpa [sub_eq_add_neg, mul_comm] using this
      rw [← heq]
      exact (hMh (p.1 - (k : ℝ) * (2 * π), p.2) ⟨hx0, hp⟩).trans (le_max_left _ _)
    have hGint : IntegrableOn (Gcut ϱ d₀) cell volume :=
      FarKernelAux.integrableOn_Gcut_cell ϱ (d := d₀)
    have hGint_vol : Integrable (fun y : ℝ × ℝ => Gcut ϱ d₀ y) volume := by
      have hind : Gcut ϱ d₀ = cell.indicator (Gcut ϱ d₀) := by
        ext y; by_cases hy : y ∈ cell
        · simp [hy]
        · simp [hy, FarKernelAux.Gcut_zero_of_not_mem_cell ϱ hd₀ hd₀' hy]
      rw [hind]
      exact hGint.integrable_indicator (by unfold cell; exact measurableSet_Icc.prod measurableSet_Icc)
    have hGshift : Integrable (fun p : ℝ × ℝ => Gcut ϱ d₀ (q - p)) volume :=
      hGint_vol.comp_sub_left q
    have hmeas_E : (volume : Measure ℝ).prod (volume.restrict P.E) = volume.restrict ((univ : Set ℝ) ×ˢ P.E) := by
      calc (volume : Measure ℝ).prod (volume.restrict P.E)
          = (volume.restrict (univ : Set ℝ)).prod (volume.restrict P.E) := by rw [Measure.restrict_univ]
        _ = ((volume : Measure ℝ).prod volume).restrict ((univ : Set ℝ) ×ˢ P.E) := Measure.prod_restrict _ _
        _ = volume.restrict ((univ : Set ℝ) ×ˢ P.E) := by rw [← Measure.volume_eq_prod]
    have hGshift_E : Integrable (fun p : ℝ × ℝ => Gcut ϱ d₀ (q.1 - p.1, q.2 - p.2)) (volume.prod (volume.restrict P.E)) := by
      rw [hmeas_E]; exact hGshift.integrableOn
    refine (hGshift_E.norm.const_mul (max Mp 0 * max Mh 0)).mono' ?_ ?_
    · rw [hmeas_E]
      exact (hGshift.integrableOn (s := (univ : Set ℝ) ×ˢ P.E)).aestronglyMeasurable.mul
        (((hp_cont.comp continuousOn_snd fun _ (h : _ ∈ (univ : Set ℝ) ×ˢ P.E) => h.2).mul hh_cont).aestronglyMeasurable
          (MeasurableSet.univ.prod hE_meas))
    · have hae : ∀ᵐ p ∂((volume : Measure ℝ).prod (volume.restrict P.E)), p.2 ∈ P.E := by
        rw [hmeas_E]
        exact (ae_restrict_mem (MeasurableSet.univ.prod hE_meas)).mono fun _ h => h.2
      filter_upwards [hae] with p hp
      rw [norm_mul, norm_mul, mul_comm (‖Gcut ϱ d₀ (q.1 - p.1, q.2 - p.2)‖)]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      exact mul_le_mul ((hMp p.2 hp).trans (le_max_left _ _)) (hh_glob p hp) (norm_nonneg _) (le_max_right _ _)
  have hdx_per : ∀ (h : ℝ × ℝ → ℝ), PerX 1 h → PerX 1 (fun r => deriv (fun t => h (t, r.2)) r.1) := fun h hh_per r => by
    dsimp only
    have hcomp := deriv_comp_add_const (fun t => h (t, r.2)) (2 * π * 1) r.1
    rw [← hcomp]
    congr 1; funext t; exact hh_per (t, r.2)
  have hi_f := hTcut_int _ hf_dx_cont (hdx_per f hf_per)
  have hi_g := hTcut_int _ hg_dx_cont (hdx_per g hg_per)
  have hTcut_add : Tcut ϱ d₀ 1 P 0 (fun r => P.p r.2 * deriv (fun t => f (t, r.2) + g (t, r.2)) r.1) q =
      Tcut ϱ d₀ 1 P 0 (fun r => P.p r.2 * deriv (fun t => f (t, r.2)) r.1) q +
      Tcut ϱ d₀ 1 P 0 (fun r => P.p r.2 * deriv (fun t => g (t, r.2)) r.1) q := by
    unfold Tcut
    simp only [div_one, Pi.zero_apply, sub_zero, add_zero]
    have hcongr : ∀ x', (∫ y' in P.E, Gcut ϱ d₀ (q.1 - x', q.2 - y') * (P.p y' * deriv (fun t => f (t, y') + g (t, y')) x')) =
        ∫ y' in P.E, (Gcut ϱ d₀ (q.1 - x', q.2 - y') * (P.p y' * deriv (fun t => f (t, y')) x') +
          Gcut ϱ d₀ (q.1 - x', q.2 - y') * (P.p y' * deriv (fun t => g (t, y')) x')) := fun x' => by
      refine setIntegral_congr_fun hE_meas fun y' hy' => ?_
      rw [deriv_fun_add (hf_dx y' hy' x') (hg_dx y' hy' x')]; ring
    simp_rw [hcongr]
    have hadd_f : Integrable (fun p : ℝ × ℝ =>
        Gcut ϱ d₀ (q.1 - p.1, q.2 - p.2) * (P.p p.2 * deriv (fun t => f (t, p.2)) p.1) +
        Gcut ϱ d₀ (q.1 - p.1, q.2 - p.2) * (P.p p.2 * deriv (fun t => g (t, p.2)) p.1))
        (volume.prod (volume.restrict P.E)) := hi_f.add hi_g
    rw [← integral_prod _ hadd_f, ← integral_prod _ hi_f, ← integral_prod _ hi_g]
    exact integral_add hi_f hi_g
  have hK_cd := (WaveTorusVel.Kfar_contDiff_and_bound ϱ hd₀ hd₀').1
  have hK2_cont : Continuous (fun z : ℝ × ℝ => (WaveTorusVel.Kfar ϱ d₀ z).2) := continuous_snd.comp hK_cd.continuous
  have hK_int : ∀ (h : ℝ × ℝ → ℝ), ContinuousOn h ((univ : Set ℝ) ×ˢ P.E) →
      Integrable (fun p : ℝ × ℝ => P.p p.2 * (h q - h p) * (WaveTorusVel.Kfar ϱ d₀ (q.1 - p.1, q.2 - p.2)).2)
        ((volume.restrict (Icc (-π) π)).prod (volume.restrict P.E)) := fun h hh_cont => by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact (((hp_cont.comp continuousOn_snd fun _ (h : _ ∈ Icc (-π) π ×ˢ P.E) => h.2).mul
      (continuousOn_const.sub (hh_cont.mono (prod_mono (subset_univ _) subset_rfl)))).mul
      (hK2_cont.comp ((continuous_const.sub continuous_fst).prodMk (continuous_const.sub continuous_snd))).continuousOn).integrableOn_compact
      (isCompact_Icc.prod hE_comp)
  have hKf := hK_int f hf_cont
  have hKg := hK_int g hg_cont
  have hK_add : (∫ x' in (-π)..π, ∫ y' in P.E, P.p y' * ((f q + g q) - (f (x', y') + g (x', y'))) * (WaveTorusVel.Kfar ϱ d₀ (q.1 - x', q.2 - y')).2) =
      (∫ x' in (-π)..π, ∫ y' in P.E, P.p y' * (f q - f (x', y')) * (WaveTorusVel.Kfar ϱ d₀ (q.1 - x', q.2 - y')).2) +
      (∫ x' in (-π)..π, ∫ y' in P.E, P.p y' * (g q - g (x', y')) * (WaveTorusVel.Kfar ϱ d₀ (q.1 - x', q.2 - y')).2) := by
    rw [intervalIntegral.integral_of_le (by linarith [pi_pos]), intervalIntegral.integral_of_le (by linarith [pi_pos]),
      intervalIntegral.integral_of_le (by linarith [pi_pos]), Measure.restrict_congr_set Ioc_ae_eq_Icc]
    have hcongr : ∀ x' y', P.p y' * ((f q + g q) - (f (x', y') + g (x', y'))) * (WaveTorusVel.Kfar ϱ d₀ (q.1 - x', q.2 - y')).2 =
        P.p y' * (f q - f (x', y')) * (WaveTorusVel.Kfar ϱ d₀ (q.1 - x', q.2 - y')).2 +
        P.p y' * (g q - g (x', y')) * (WaveTorusVel.Kfar ϱ d₀ (q.1 - x', q.2 - y')).2 := fun _ _ => by ring
    simp_rw [hcongr]
    have hadd_K : Integrable (fun p : ℝ × ℝ =>
        P.p p.2 * (f q - f p) * (WaveTorusVel.Kfar ϱ d₀ (q.1 - p.1, q.2 - p.2)).2 +
        P.p p.2 * (g q - g p) * (WaveTorusVel.Kfar ϱ d₀ (q.1 - p.1, q.2 - p.2)).2)
        ((volume.restrict (Icc (-π) π)).prod (volume.restrict P.E)) := hKf.add hKg
    rw [← integral_prod _ hadd_K, ← integral_prod _ hKf, ← integral_prod _ hKg]
    exact integral_add hKf hKg
  unfold flatLT flatT0
  rw [hTcut_add, hK_add, deriv_fun_add (hf_dx q.2 hq q.1) (hg_dx q.2 hq q.1)]
  ring

/-- **Exact pointwise identification of `flatLTGalCLM` with `flatLT` on `torusGalSynth` (`2 ≤ r`, `IsOddTorusGal`):**
for `q.2 ∈ P.E`, `torusGalSynth (flatLTGalCLM U) q = flatLT ϱ d₀ P (torusGalSynth U) q`! -/
theorem flatLT_torusGalSynth_eq (ϱ : GevreyBump) {d₀ a : ℝ} (hd₀ : 0 < d₀) (hd₀' : d₀ < 1 / 4)
    (hlo : 0 < a) (hlt : a < π - a) {P : Profile} (hP : P.IsTorus)
    (hlo_eq : P.lo = a) (hhi_eq : P.hi = π - a) (hd₀_hi : d₀ ≤ (π - P.hi) / 4)
    {K r : ℕ} (hr : 2 ≤ r) {U : TorusGal a K r} (hU : IsOddTorusGal a K r U)
    {q : ℝ × ℝ} (hq : q.2 ∈ P.E) :
    torusGalSynth a K r (flatLTGalCLM hlo hlt hP hlo_eq hhi_eq K r (by omega) U) q =
      flatLT ϱ d₀ P (torusGalSynth a K r U) q := by
  have hE_eq : P.E = symE a (π - a) := by
    ext y; simp only [Profile.E, symE, hlo_eq, hhi_eq, mem_ofPred_eq]
  have hqE : q.2 ∈ symE a (π - a) := hE_eq ▸ hq
  have hr1 : 1 ≤ r := by omega
  -- Decompose `torusGalSynth a K r U` into mode `0` + finite sum of `modeFun (k + 1) A_k B_k`:
  let g0 : ℝ × ℝ → ℝ := fun p => if p.2 ∈ P.E then H1D.derivRep a (π - a) r U.1 0 p.2 else 0
  let gk : Fin K → ℝ × ℝ → ℝ := fun k p =>
    WaveMode.modeFun (k.1 + 1) (H1D.derivRep a (π - a) r (U.2 k).1 0) (H1D.derivRep a (π - a) r (U.2 k).2 0) p
  have hsynth_eq_on : ∀ p : ℝ × ℝ, p.2 ∈ P.E →
      torusGalSynth a K r U p = g0 p + ∑ k : Fin K, gk k p := fun p hp => by
    have hpE : p.2 ∈ symE a (π - a) := hE_eq ▸ hp
    simp [torusGalSynth, g0, gk, hp, hpE]
  -- `flatLT` only depends on values on `ℝ × P.E`:
  have hflatLT_congr : ∀ {f₁ f₂ : ℝ × ℝ → ℝ}, (∀ p : ℝ × ℝ, p.2 ∈ P.E → f₁ p = f₂ p) →
      flatLT ϱ d₀ P f₁ q = flatLT ϱ d₀ P f₂ q := fun {f₁ f₂} hfeq => by
    have hdx : ∀ r : ℝ × ℝ, r.2 ∈ P.E → deriv (fun t => f₁ (t, r.2)) r.1 = deriv (fun t => f₂ (t, r.2)) r.1 := fun r hr' => by
      congr 1; funext t; exact hfeq (t, r.2) hr'
    unfold flatLT flatT0 Tcut
    have hT : (∫ x', ∫ y' in P.E, Gcut ϱ d₀ ((q.1 - x') / 1, q.2 - y' + (0 : ℝ × ℝ → ℝ) q - (0 : ℝ × ℝ → ℝ) (x', y')) *
          (P.p y' * deriv (fun x => f₁ (x, y')) x') / 1) =
        ∫ x', ∫ y' in P.E, Gcut ϱ d₀ ((q.1 - x') / 1, q.2 - y' + (0 : ℝ × ℝ → ℝ) q - (0 : ℝ × ℝ → ℝ) (x', y')) *
          (P.p y' * deriv (fun x => f₂ (x, y')) x') / 1 := by
      congr 1; funext x'
      refine setIntegral_congr_fun (hE_eq ▸ measurableSet_symE hlo) fun y' hy' => by rw [hdx (x', y') hy']
    have hK : (∫ x' in (-π)..π, ∫ y' in P.E, P.p y' * (f₁ q - f₁ (x', y')) * (WaveTorusVel.Kfar ϱ d₀ (q.1 - x', q.2 - y')).2) =
        ∫ x' in (-π)..π, ∫ y' in P.E, P.p y' * (f₂ q - f₂ (x', y')) * (WaveTorusVel.Kfar ϱ d₀ (q.1 - x', q.2 - y')).2 := by
      refine intervalIntegral.integral_congr fun x' _ => ?_
      refine setIntegral_congr_fun (hE_eq ▸ measurableSet_symE hlo) fun y' hy' => by
        rw [hfeq q hq, hfeq (x', y') hy']
    rw [hT, hK, hdx q hq]
  rw [hflatLT_congr hsynth_eq_on]
  have hgk_props : ∀ k : Fin K,
      ContinuousOn (gk k) ((univ : Set ℝ) ×ˢ P.E) ∧
      (∀ y ∈ P.E, ∀ x, DifferentiableAt ℝ (fun t => gk k (t, y)) x) ∧
      ContinuousOn (fun p : ℝ × ℝ => deriv (fun t => gk k (t, p.2)) p.1) ((univ : Set ℝ) ×ˢ P.E) ∧
      PerX 1 (gk k) := fun k => by
    have hA_cont : ContinuousOn (H1D.derivRep a (π - a) r (U.2 k).1 0) P.E :=
      hE_eq ▸ H1D.derivRep_continuousOn hlo hlt r (U.2 k).1 0 hr1
    have hB_cont : ContinuousOn (H1D.derivRep a (π - a) r (U.2 k).2 0) P.E :=
      hE_eq ▸ H1D.derivRep_continuousOn hlo hlt r (U.2 k).2 0 hr1
    have hd_eq : ∀ y x, HasDerivAt (fun t => gk k (t, y))
        ((((k.1 + 1 : ℕ) : ℝ)) * Real.sin (((k.1 + 1 : ℕ) : ℝ) * x) * H1D.derivRep a (π - a) r (U.2 k).1 0 y +
          (((k.1 + 1 : ℕ) : ℝ)) * Real.cos (((k.1 + 1 : ℕ) : ℝ) * x) * H1D.derivRep a (π - a) r (U.2 k).2 0 y) x := fun y x => by
      set n : ℝ := ((k.1 + 1 : ℕ) : ℝ)
      have hc : HasDerivAt (fun t => Real.cos (n * t)) (-Real.sin (n * x) * n) x := by
        simpa [Function.comp_def, mul_one] using (Real.hasDerivAt_cos (n * x)).comp x ((hasDerivAt_id x).const_mul n)
      have hs : HasDerivAt (fun t => Real.sin (n * t)) (Real.cos (n * x) * n) x := by
        simpa [Function.comp_def, mul_one] using (Real.hasDerivAt_sin (n * x)).comp x ((hasDerivAt_id x).const_mul n)
      have h := ((hc.mul_const (H1D.derivRep a (π - a) r (U.2 k).1 0 y)).neg).add
        (hs.mul_const (H1D.derivRep a (π - a) r (U.2 k).2 0 y))
      have hfn : (fun t => gk k (t, y)) =
          (-fun t => Real.cos (n * t) * H1D.derivRep a (π - a) r (U.2 k).1 0 y) +
            fun t => Real.sin (n * t) * H1D.derivRep a (π - a) r (U.2 k).2 0 y :=
        funext fun t => by dsimp only [gk, WaveMode.modeFun, n, Pi.add_apply, Pi.neg_apply]
      rw [hfn]
      convert h using 1; ring
    refine ⟨?_, fun y _ x => (hd_eq y x).differentiableAt, ?_, fun p => ?_⟩
    · refine ((Real.continuous_cos.comp (continuous_const.mul continuous_fst)).continuousOn.mul
        (hA_cont.comp continuousOn_snd fun _ (h : _ ∈ (univ : Set ℝ) ×ˢ P.E) => h.2)).neg.add
        ((Real.continuous_sin.comp (continuous_const.mul continuous_fst)).continuousOn.mul
          (hB_cont.comp continuousOn_snd fun _ (h : _ ∈ (univ : Set ℝ) ×ˢ P.E) => h.2))
    · have hfeq : EqOn (fun p : ℝ × ℝ => deriv (fun t => gk k (t, p.2)) p.1)
          (fun p : ℝ × ℝ => (((k.1 + 1 : ℕ) : ℝ)) * Real.sin (((k.1 + 1 : ℕ) : ℝ) * p.1) * H1D.derivRep a (π - a) r (U.2 k).1 0 p.2 +
            (((k.1 + 1 : ℕ) : ℝ)) * Real.cos (((k.1 + 1 : ℕ) : ℝ) * p.1) * H1D.derivRep a (π - a) r (U.2 k).2 0 p.2)
          ((univ : Set ℝ) ×ˢ P.E) := fun p _ => (hd_eq p.2 p.1).deriv
      refine ContinuousOn.congr ?_ hfeq
      exact (((continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_fst))).continuousOn).mul
        (hA_cont.comp continuousOn_snd fun _ (h : _ ∈ (univ : Set ℝ) ×ˢ P.E) => h.2)).add
        (((continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_fst))).continuousOn).mul
          (hB_cont.comp continuousOn_snd fun _ (h : _ ∈ (univ : Set ℝ) ×ˢ P.E) => h.2))
    · dsimp only [gk, WaveMode.modeFun]
      have h1 : ((k.1 + 1 : ℕ) : ℝ) * (p.1 + 2 * π * 1) = ((k.1 + 1 : ℕ) : ℝ) * p.1 + ((k.1 + 1 : ℕ) : ℝ) * (2 * π) := by ring
      rw [h1, Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi]
  have hsum_props : ∀ s : Finset (Fin K),
      ContinuousOn (fun p => ∑ k ∈ s, gk k p) ((univ : Set ℝ) ×ˢ P.E) ∧
      (∀ y ∈ P.E, ∀ x, DifferentiableAt ℝ (fun t => ∑ k ∈ s, gk k (t, y)) x) ∧
      ContinuousOn (fun r : ℝ × ℝ => deriv (fun t => ∑ k ∈ s, gk k (t, r.2)) r.1) ((univ : Set ℝ) ×ˢ P.E) ∧
      PerX 1 (fun p => ∑ k ∈ s, gk k p) ∧
      flatLT ϱ d₀ P (fun p => ∑ k ∈ s, gk k p) q = ∑ k ∈ s, flatLT ϱ d₀ P (gk k) q := by
    intro s; induction s using Finset.induction_on with
    | empty =>
      refine ⟨by simp; exact continuousOn_const, fun _ _ _ => by simp,
        by simp; exact continuousOn_const, fun _ => by simp, ?_⟩
      simp only [Finset.sum_empty]
      have h0 := flatLT_mode0_eq_zero ϱ hd₀ hd₀' hP (u := fun _ => 0) continuousOn_const hq
      have heq0 : (fun p : ℝ × ℝ => if p.2 ∈ P.E then (0 : ℝ) else 0) = fun _ => 0 := by ext; simp
      rwa [heq0] at h0
    | insert c s hc ih =>
      have hfun : (fun p => ∑ k ∈ insert c s, gk k p) = fun p => gk c p + ∑ k ∈ s, gk k p :=
        funext fun p => Finset.sum_insert hc
      have hfun_t : ∀ y, (fun t => ∑ k ∈ insert c s, gk k (t, y)) = fun t => gk c (t, y) + ∑ k ∈ s, gk k (t, y) :=
        fun y => funext fun t => Finset.sum_insert hc
      rw [hfun, Finset.sum_insert hc]
      refine ⟨(hgk_props c).1.add ih.1,
        fun y hy x => by rw [hfun_t y]; exact ((hgk_props c).2.1 y hy x).fun_add (ih.2.1 y hy x),
        ?_, fun p => by
          change gk c (p.1 + 2 * π * 1, p.2) + ∑ k ∈ s, gk k (p.1 + 2 * π * 1, p.2) = gk c p + ∑ k ∈ s, gk k p
          rw [(hgk_props c).2.2.2 p, show (∑ k ∈ s, gk k (p.1 + 2 * π * 1, p.2)) = ∑ k ∈ s, gk k p from ih.2.2.2.1 p],
        by rw [flatLT_add_of_bdd ϱ hd₀ hd₀' hP (hgk_props c).1 ih.1 (hgk_props c).2.1 ih.2.1
          (hgk_props c).2.2.1 ih.2.2.1 (hgk_props c).2.2.2 ih.2.2.2.1 hq, ih.2.2.2.2]⟩
      refine ((hgk_props c).2.2.1.add ih.2.2.1).congr fun p hp' => ?_
      change deriv (fun t => ∑ k ∈ insert c s, gk k (t, p.2)) p.1 =
        deriv (fun t => gk c (t, p.2)) p.1 + deriv (fun t => ∑ k ∈ s, gk k (t, p.2)) p.1
      rw [hfun_t p.2]
      exact deriv_fun_add ((hgk_props c).2.1 p.2 hp'.2 p.1) (ih.2.1 p.2 hp'.2 p.1)
  have hg0_cont : ContinuousOn g0 ((univ : Set ℝ) ×ˢ P.E) :=
    ((hE_eq ▸ H1D.derivRep_continuousOn hlo hlt r U.1 0 hr1).comp continuousOn_snd fun _ (h : _ ∈ (univ : Set ℝ) ×ˢ P.E) => h.2).congr
      fun p hp => by simp [g0, hp.2]
  have hg0_dx : ∀ y ∈ P.E, ∀ x, DifferentiableAt ℝ (fun t => g0 (t, y)) x := fun y _ _ =>
    differentiableAt_const (if y ∈ P.E then H1D.derivRep a (π - a) r U.1 0 y else 0)
  have hg0_dx_cont : ContinuousOn (fun p : ℝ × ℝ => deriv (fun t => g0 (t, p.2)) p.1) ((univ : Set ℝ) ×ˢ P.E) := by
    have : (fun p : ℝ × ℝ => deriv (fun t => g0 (t, p.2)) p.1) = fun _ => 0 :=
      funext fun p => deriv_const p.1 (if p.2 ∈ P.E then H1D.derivRep a (π - a) r U.1 0 p.2 else 0)
    rw [this]; exact continuousOn_const
  have hg0_per : PerX 1 g0 := fun _ => rfl
  have hS := hsum_props Finset.univ
  rw [flatLT_add_of_bdd ϱ hd₀ hd₀' hP hg0_cont hS.1 hg0_dx hS.2.1 hg0_dx_cont hS.2.2.1 hg0_per hS.2.2.2.1 hq,
    flatLT_mode0_eq_zero ϱ hd₀ hd₀' hP (hE_eq ▸ H1D.derivRep_continuousOn hlo hlt r U.1 0 hr1) hq,
    zero_add, hS.2.2.2.2]
  have hrep_neg : ∀ (u : H1D a (π - a) r) (y : ℝ), y ∈ symE a (π - a) →
      H1D.derivRep a (π - a) r (-u) 0 y = -H1D.derivRep a (π - a) r u 0 y := fun u y hy => by
    have h := H1D.derivRep_smul_pt hlo r (-1 : ℝ) u hr1 hy; rw [neg_one_smul] at h; linarith
  have hrep_sub : ∀ (u v : H1D a (π - a) r) (y : ℝ), y ∈ symE a (π - a) →
      H1D.derivRep a (π - a) r (u - v) 0 y = H1D.derivRep a (π - a) r u 0 y - H1D.derivRep a (π - a) r v 0 y := fun u v y hy => by
    rw [show u - v = u + (-v) from sub_eq_add_neg u v, H1D.derivRep_add_pt hlo hlt r u (-v) hr1 hy, hrep_neg v y hy]; ring
  have hrep_zero : H1D.derivRep a (π - a) r (0 : H1D a (π - a) r) 0 q.2 = 0 := by
    have h := H1D.derivRep_smul_pt hlo r (0 : ℝ) (0 : H1D a (π - a) r) hr1 hqE; simpa using h
  have hrep_mulU : ∀ (u : H1D a (π - a) r),
      H1D.derivRep a (π - a) r (H1D.mulSmoothCLM hlo hlt r (torusU P) (torusU_contDiff_and_periodic hP).1 u) 0 q.2 =
        torusU P q.2 * H1D.derivRep a (π - a) r u 0 q.2 := fun u => by
    simpa using (H1D.mulSmoothCLM_derivRep hlo hlt r (torusU P) (torusU_contDiff_and_periodic hP).1 u 0 (Nat.zero_le _)).2 hr1 q.2 hqE
  unfold torusGalSynth
  simp only [hqE, ↓reduceIte]
  have h0_flat : (flatLTGalCLM hlo hlt hP hlo_eq hhi_eq K r hr1 U).1 = 0 := by
    change (0 : H1D a (π - a) r) - H1D.mulSmoothCLM hlo hlt r (torusU P) (torusU_contDiff_and_periodic hP).1 0 = 0
    rw [map_zero, sub_self]
  rw [h0_flat, hrep_zero, zero_add]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [flatLT_modeFun_eq_torusModeOp ϱ hd₀ hd₀' hP hd₀_hi (Nat.succ_pos k.1)
    (fun y hy => (hU.2 k).1 y (hE_eq ▸ hy)) (fun y hy => (hU.2 k).2 y (hE_eq ▸ hy))
    (hE_eq ▸ h1d_derivRep0_contDiffOn_one hlo hlt hr (U.2 k).1)
    (hE_eq ▸ h1d_derivRep0_contDiffOn_one hlo hlt hr (U.2 k).2) hq]
  unfold WaveMode.modeFun WaveTorusVel.torusModeOp
  have hA : H1D.derivRep a (π - a) r ((flatLTGalCLM hlo hlt hP hlo_eq hhi_eq K r hr1 U).2 k).1 0 q.2 =
      (((k.1 + 1 : ℕ) : ℝ)) * (torusU P q.2 * H1D.derivRep a (π - a) r (U.2 k).2 0 q.2 -
        Real.sign q.2 * (torusShear P).God (((k.1 + 1 : ℕ) : ℝ))
          (fun t => P.φ t ^ 2 * H1D.derivRep a (π - a) r (U.2 k).2 0 t) |q.2|) := by
    change H1D.derivRep a (π - a) r (-gkerTModeCLM hlo hlt hP hlo_eq hhi_eq (k.1 + 1) r (Nat.succ_pos _) hr1 (U.2 k).2 -
        H1D.mulSmoothCLM hlo hlt r (torusU P) (torusU_contDiff_and_periodic hP).1 (-(((k.1 + 1 : ℕ) : ℝ)) • (U.2 k).2)) 0 q.2 = _
    rw [hrep_sub _ _ q.2 hqE, hrep_neg _ q.2 hqE, hrep_mulU, H1D.derivRep_smul_pt hlo r _ _ hr1 hqE,
      ((gkerTModeCLM_parity_and_Gev_God hlo hlt hP hlo_eq hhi_eq (Nat.succ_pos k.1) hr1 (U.2 k).2).2 (hU.2 k).2 q.2 hqE).1]
    ring
  have hB : H1D.derivRep a (π - a) r ((flatLTGalCLM hlo hlt hP hlo_eq hhi_eq K r hr1 U).2 k).2 0 q.2 =
      (((k.1 + 1 : ℕ) : ℝ)) * (-torusU P q.2 * H1D.derivRep a (π - a) r (U.2 k).1 0 q.2 +
        (torusShear P).Gev (((k.1 + 1 : ℕ) : ℝ))
          (fun t => P.φ t ^ 2 * H1D.derivRep a (π - a) r (U.2 k).1 0 t) |q.2|) := by
    change H1D.derivRep a (π - a) r (gkerTModeCLM hlo hlt hP hlo_eq hhi_eq (k.1 + 1) r (Nat.succ_pos _) hr1 (U.2 k).1 -
        H1D.mulSmoothCLM hlo hlt r (torusU P) (torusU_contDiff_and_periodic hP).1 ((((k.1 + 1 : ℕ) : ℝ)) • (U.2 k).1)) 0 q.2 = _
    rw [hrep_sub _ _ q.2 hqE, hrep_mulU, H1D.derivRep_smul_pt hlo r _ _ hr1 hqE,
      ((gkerTModeCLM_parity_and_Gev_God hlo hlt hP hlo_eq hhi_eq (Nat.succ_pos k.1) hr1 (U.2 k).1).1 (hU.2 k).1 q.2 hqE).1]
    ring
  rw [hA, hB]

/-- **Mode-1 vanishing on `π`-periodic functions:** if `h (x + π, y) = h (x, y)` on `ℝ × symE` and `h` is
continuous on `univ ×ˢ symE` with `HmLeRaw 1 a (π - a) r h M`, then `(torusGalProj a K r h).2 ⟨0, hK⟩ = (0, 0)`! -/
theorem torusGalMode1_eq_zero_of_halfPer {a : ℝ} (hlo : 0 < a) (hlt : a < π - a)
    {K r : ℕ} (hK : 0 < K) (hr : 1 ≤ r) {h : ℝ × ℝ → ℝ}
    (hh_half : ∀ x y : ℝ, y ∈ symE a (π - a) → h (x + π, y) = h (x, y))
    (hh_cont : ContinuousOn h ((univ : Set ℝ) ×ˢ symE a (π - a)))
    {M : ℝ} (hM : 0 ≤ M) (hh_hm : HmLeRaw 1 a (π - a) r h M) :
    (torusGalProj a K r h).2 ⟨0, hK⟩ = (0, 0) := by
  have hspec := torusGalProj_spec (K := K) hlo hlt hr (by rw [min_self]) hM hh_cont hh_hm
  have hC0 : ∀ y ∈ symE a (π - a), cylModeC 1 h 1 y = 0 := fun y hy => by
    unfold cylModeC
    simp only [Nat.cast_one, one_mul, mul_one, div_one]
    have hi : IntervalIntegrable (fun x => h (x, y) * Real.cos x) volume 0 (2 * π) :=
      ((hh_cont.comp (continuousOn_id.prodMk continuousOn_const) fun _ _ => ⟨trivial, hy⟩).mul
        Real.continuous_cos.continuousOn).intervalIntegrable
    have hsplit := (intervalIntegral.integral_add_adjacent_intervals
      (hi.mono_set (by rw [uIcc_of_le pi_pos.le, uIcc_of_le Real.two_pi_pos.le]; exact Icc_subset_Icc_right (by linarith [pi_pos])))
      (hi.mono_set (by rw [uIcc_of_le (by linarith [pi_pos] : π ≤ 2 * π), uIcc_of_le Real.two_pi_pos.le]; exact Icc_subset_Icc_left pi_pos.le))).symm
    have hshift : ∫ x in π..(2 * π), h (x, y) * Real.cos x = -(∫ x in (0 : ℝ)..π, h (x, y) * Real.cos x) := by
      have h1 := intervalIntegral.integral_comp_add_right (fun x => h (x, y) * Real.cos x) π (a := 0) (b := π)
      rw [zero_add, show π + π = 2 * π by ring] at h1
      rw [← h1, ← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun x _ => ?_
      rw [hh_half x y hy, Real.cos_add_pi]; ring
    rw [hsplit, hshift, add_neg_cancel, mul_zero]
  have hS0 : ∀ y ∈ symE a (π - a), cylModeS 1 h 1 y = 0 := fun y hy => by
    unfold cylModeS
    simp only [Nat.cast_one, one_mul, mul_one, div_one]
    have hi : IntervalIntegrable (fun x => h (x, y) * Real.sin x) volume 0 (2 * π) :=
      ((hh_cont.comp (continuousOn_id.prodMk continuousOn_const) fun _ _ => ⟨trivial, hy⟩).mul
        Real.continuous_sin.continuousOn).intervalIntegrable
    have hsplit := (intervalIntegral.integral_add_adjacent_intervals
      (hi.mono_set (by rw [uIcc_of_le pi_pos.le, uIcc_of_le Real.two_pi_pos.le]; exact Icc_subset_Icc_right (by linarith [pi_pos])))
      (hi.mono_set (by rw [uIcc_of_le (by linarith [pi_pos] : π ≤ 2 * π), uIcc_of_le Real.two_pi_pos.le]; exact Icc_subset_Icc_left pi_pos.le))).symm
    have hshift : ∫ x in π..(2 * π), h (x, y) * Real.sin x = -(∫ x in (0 : ℝ)..π, h (x, y) * Real.sin x) := by
      have h1 := intervalIntegral.integral_comp_add_right (fun x => h (x, y) * Real.sin x) π (a := 0) (b := π)
      rw [zero_add, show π + π = 2 * π by ring] at h1
      rw [← h1, ← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun x _ => ?_
      rw [hh_half x y hy, Real.sin_add_pi]; ring
    rw [hsplit, hshift, add_neg_cancel, mul_zero]
  refine Prod.ext (H1D.ext_of_derivL2_zero hlo hlt r ?_) (H1D.ext_of_derivL2_zero hlo hlt r ?_)
  · rw [map_zero]; apply Lp.ext
    filter_upwards [H1D.derivL2CLM_coeFn hlo hlt r 0 (Nat.zero_le _) ((torusGalProj a K r h).2 ⟨0, hK⟩).1,
      Lp.coeFn_zero ℝ 2 (volume.restrict (symE a (π - a))),
      ae_restrict_mem (measurableSet_symE hlo)] with y h1 h0 hy
    rw [h1, h0, Pi.zero_apply, (hspec.2.1 ⟨0, hK⟩ y hy).1]; simp [hC0 y hy]
  · rw [map_zero]; apply Lp.ext
    filter_upwards [H1D.derivL2CLM_coeFn hlo hlt r 0 (Nat.zero_le _) ((torusGalProj a K r h).2 ⟨0, hK⟩).2,
      Lp.coeFn_zero ℝ 2 (volume.restrict (symE a (π - a))),
      ae_restrict_mem (measurableSet_symE hlo)] with y h1 h0 hy
    rw [h1, h0, Pi.zero_apply, (hspec.2.1 ⟨0, hK⟩ y hy).2]; simp [hS0 y hy]

/-- **Shared 1-step `x`-IBP bound for `(k+1)^{-1} * mode_k(w * (-c * ∂_x f))` (ZERO derivative loss!):**
for ANY bounded `C^1_x` transport coefficient `c` (`|c| ≤ Mc`, `|cx| ≤ Mc`) and bounded continuous `w(y)`:
`π ∑_{k : Fin K} (k+1)^{-2} * (‖mulL2 w (T_U.2 k).1‖² + ‖mulL2 w (T_U.2 k).2‖²) ≤ 4 * Mc² * ‖torusGalSynthL2 (mulL2 w U)‖²`! -/
theorem torusGalProj_transport_div_k_L2_le {a : ℝ} (hlo : 0 < a) (hlt : a < π - a)
    {K r : ℕ} (hr : 1 ≤ r) {Mc : ℝ} (hMc : 0 ≤ Mc)
    {w : ℝ → ℝ} (hw : ContinuousOn w (symE a (π - a)))
    {c cx : ℝ × ℝ → ℝ} (hc_per : PerX 1 c)
    (hc_cont : ContinuousOn c ((univ : Set ℝ) ×ˢ symE a (π - a)))
    (hcx_cont : ContinuousOn cx ((univ : Set ℝ) ×ˢ symE a (π - a)))
    (hcd : ∀ x y, y ∈ symE a (π - a) → HasDerivAt (fun x' => c (x', y)) (cx (x, y)) x)
    (hc_bd : ∀ q ∈ (univ : Set ℝ) ×ˢ symE a (π - a), |c q| ≤ Mc)
    (hcx_bd : ∀ q ∈ (univ : Set ℝ) ×ˢ symE a (π - a), |cx q| ≤ Mc)
    (U : TorusGal a K r)
    {M_T : ℝ} (hMT : 0 ≤ M_T)
    (hT_hm : HmLeRaw 1 a (π - a) r (fun q => -(c q * deriv (fun x => torusGalSynth a K r U (x, q.2)) q.1)) M_T) :
    let T_U := torusGalProj a K r (fun q => -(c q * deriv (fun x => torusGalSynth a K r U (x, q.2)) q.1))
    π * ∑ k : Fin K, (((k.1 + 1 : ℕ) : ℝ) ^ 2)⁻¹ *
        (‖mulL2CLM hlo w hw (H1D.derivL2CLM hlo hlt r 0 (T_U.2 k).1)‖ ^ 2 +
         ‖mulL2CLM hlo w hw (H1D.derivL2CLM hlo hlt r 0 (T_U.2 k).2)‖ ^ 2) ≤
      4 * Mc ^ 2 * ‖torusGalSynthL2 K (torusGalMulL2 hlo K w hw (torusGalDerivModes hlo hlt K r 0 0 U))‖ ^ 2 := by
  intro T_U
  set h : ℝ × ℝ → ℝ := fun q => -(c q * deriv (fun x => torusGalSynth a K r U (x, q.2)) q.1)
  have hdx_eq : ∀ q, deriv (fun x => torusGalSynth a K r U (x, q.2)) q.1 =
      torusGalSynth a K r (torusGalDxCLM a K r U) q := dx_torusGalSynth hlo K hr U
  have hh_per : PerX 1 h := fun q => by
    dsimp only [h]; rw [hc_per q, hdx_eq (q.1 + 2 * π * 1, q.2), hdx_eq q, torusGalSynth_perX a K r _ q]
  have hh_cont : ContinuousOn h ((univ : Set ℝ) ×ˢ symE a (π - a)) :=
    (hc_cont.mul ((torusGalSynth_continuousOn hlo hlt K hr _).congr fun q _ => hdx_eq q)).neg
  have hspec := torusGalProj_spec (K := K) hlo hlt hr (by rw [min_self]) hMT hh_cont hT_hm
  -- Pointwise 1D `x`-IBP on `[0, 2π]` for each `y ∈ symE` and each `k : Fin K`:
  set f : ℝ × ℝ → ℝ := torusGalSynth a K r U
  have hf_cont : ContinuousOn f ((univ : Set ℝ) ×ˢ symE a (π - a)) := torusGalSynth_continuousOn hlo hlt K hr U
  have hfx_cont : ContinuousOn (torusGalSynth a K r (torusGalDxCLM a K r U)) ((univ : Set ℝ) ×ˢ symE a (π - a)) :=
    torusGalSynth_continuousOn hlo hlt K hr _
  have hibp_k : ∀ (k : Fin K) (y : ℝ), y ∈ symE a (π - a) →
      let n : ℝ := ((k.1 + 1 : ℕ) : ℝ)
      (1 / n) * (-(cylModeC 1 h (k.1 + 1) y)) =
        cylModeS 1 (fun q => c q * f q) (k.1 + 1) y - (1 / n) * cylModeC 1 (fun q => cx q * f q) (k.1 + 1) y ∧
      (1 / n) * cylModeS 1 h (k.1 + 1) y =
        cylModeC 1 (fun q => c q * f q) (k.1 + 1) y + (1 / n) * cylModeS 1 (fun q => cx q * f q) (k.1 + 1) y := by
    intro k y hy n
    have hn_pos : 0 < n := by positivity
    have hf_d : ∀ x : ℝ, HasDerivAt (fun t => f (t, y)) (torusGalSynth a K r (torusGalDxCLM a K r U) (x, y)) x := fun x => by
      have hhd : DifferentiableAt ℝ (fun t => f (t, y)) x := by
        dsimp only [f, torusGalSynth, WaveMode.modeFun]; simp only [hy, ↓reduceIte]
        fun_prop
      rw [← hdx_eq (x, y)]; exact hhd.hasDerivAt
    have htrig_ibp : ∀ (T T' : ℝ → ℝ),
        (∀ x, HasDerivAt T (T' x) x) → Continuous T' → T (2 * π * 1) = T 0 →
        ∫ x in (0 : ℝ)..(2 * π * 1), T x * h (x, y) =
          ∫ x in (0 : ℝ)..(2 * π * 1), (T' x * c (x, y) + T x * cx (x, y)) * f (x, y) := fun T T' hTd hT'c hTper => by
      have hG_d : ∀ x ∈ uIcc (0 : ℝ) (2 * π * 1),
          HasDerivAt (fun t => T t * c (t, y) * f (t, y))
            ((T' x * c (x, y) + T x * cx (x, y)) * f (x, y) - T x * h (x, y)) x := fun x _ =>
        (((hTd x).mul (hcd x y hy)).mul (hf_d x)).congr_deriv (by dsimp only [h, Pi.mul_apply]; rw [hdx_eq (x, y)]; ring)
      have hcont_c : Continuous (fun t => c (t, y)) :=
        continuous_iff_continuousAt.2 fun x => (hcd x y hy).continuousAt
      have hcont_cx : ContinuousOn (fun t => cx (t, y)) (uIcc (0 : ℝ) (2 * π * 1)) :=
        hcx_cont.comp (continuousOn_id.prodMk continuousOn_const) fun _ _ => ⟨trivial, hy⟩
      have hcont_f : Continuous (fun t => f (t, y)) :=
        continuous_iff_continuousAt.2 fun x => (hf_d x).continuousAt
      have hcont_h : ContinuousOn (fun t => h (t, y)) (uIcc (0 : ℝ) (2 * π * 1)) :=
        hh_cont.comp (continuousOn_id.prodMk continuousOn_const) fun _ _ => ⟨trivial, hy⟩
      have hi1 : IntervalIntegrable (fun x => (T' x * c (x, y) + T x * cx (x, y)) * f (x, y)) volume 0 (2 * π * 1) :=
        ((((hT'c.mul hcont_c).continuousOn).add ((continuous_iff_continuousAt.2 fun x => (hTd x).continuousAt).continuousOn.mul hcont_cx)).mul
          hcont_f.continuousOn).intervalIntegrable
      have hi2 : IntervalIntegrable (fun x => T x * h (x, y)) volume 0 (2 * π * 1) :=
        ((continuous_iff_continuousAt.2 fun x => (hTd x).continuousAt).continuousOn.mul hcont_h).intervalIntegrable
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hG_d (hi1.sub hi2)
      have hc_per_y : c (2 * π * 1, y) = c (0, y) := by have := hc_per (0, y); simpa only [zero_add] using this
      have hf_per_y : f (2 * π * 1, y) = f (0, y) := by have := torusGalSynth_perX a K r U (0, y); simpa only [zero_add] using this
      rw [hTper, hc_per_y, hf_per_y, sub_self, intervalIntegral.integral_sub hi1 hi2] at hftc
      linarith
    have hcos_ibp := htrig_ibp (fun x => Real.cos (n * x)) (fun x => -n * Real.sin (n * x))
      (fun x => ((Real.hasDerivAt_cos (n * x)).comp x ((hasDerivAt_id x).const_mul n)).congr_deriv (by ring))
      (continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id)))
      (by rw [show n * (2 * π * 1) = 0 + ((k.1 + 1 : ℕ) : ℝ) * (2 * π) by ring, Real.cos_add_nat_mul_two_pi, mul_zero])
    have hsin_ibp := htrig_ibp (fun x => Real.sin (n * x)) (fun x => n * Real.cos (n * x))
      (fun x => ((Real.hasDerivAt_sin (n * x)).comp x ((hasDerivAt_id x).const_mul n)).congr_deriv (by ring))
      (continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id)))
      (by rw [show n * (2 * π * 1) = 0 + ((k.1 + 1 : ℕ) : ℝ) * (2 * π) by ring, Real.sin_add_nat_mul_two_pi, mul_zero])
    have hi_cf : IntervalIntegrable (fun x => Real.sin (n * x) * (c (x, y) * f (x, y))) volume 0 (2 * π * 1) :=
      ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn.mul
        ((hc_cont.mul hf_cont).comp (continuousOn_id.prodMk continuousOn_const) fun _ _ => ⟨trivial, hy⟩)).intervalIntegrable
    have hi_cf_c : IntervalIntegrable (fun x => Real.cos (n * x) * (c (x, y) * f (x, y))) volume 0 (2 * π * 1) :=
      ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).continuousOn.mul
        ((hc_cont.mul hf_cont).comp (continuousOn_id.prodMk continuousOn_const) fun _ _ => ⟨trivial, hy⟩)).intervalIntegrable
    have hi_cxf_c : IntervalIntegrable (fun x => Real.cos (n * x) * (cx (x, y) * f (x, y))) volume 0 (2 * π * 1) :=
      ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).continuousOn.mul
        ((hcx_cont.mul hf_cont).comp (continuousOn_id.prodMk continuousOn_const) fun _ _ => ⟨trivial, hy⟩)).intervalIntegrable
    have hi_cxf_s : IntervalIntegrable (fun x => Real.sin (n * x) * (cx (x, y) * f (x, y))) volume 0 (2 * π * 1) :=
      ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn.mul
        ((hcx_cont.mul hf_cont).comp (continuousOn_id.prodMk continuousOn_const) fun _ _ => ⟨trivial, hy⟩)).intervalIntegrable
    unfold cylModeC cylModeS
    simp only [Nat.cast_one, mul_one, div_one]
    constructor
    · have hswap : (∫ x in (0 : ℝ)..(2 * π), h (x, y) * Real.cos (n * x)) =
          ∫ x in (0 : ℝ)..(2 * π * 1), Real.cos (n * x) * h (x, y) := by
        rw [mul_one]; exact intervalIntegral.integral_congr fun x _ => mul_comm _ _
      rw [hswap, hcos_ibp]
      have hsplit : (∫ x in (0 : ℝ)..(2 * π * 1), (-n * Real.sin (n * x) * c (x, y) + Real.cos (n * x) * cx (x, y)) * f (x, y)) =
          (-n) * (∫ x in (0 : ℝ)..(2 * π), (c (x, y) * f (x, y)) * Real.sin (n * x)) +
          (∫ x in (0 : ℝ)..(2 * π), (cx (x, y) * f (x, y)) * Real.cos (n * x)) := by
        have h1 : (fun x => (-n * Real.sin (n * x) * c (x, y) + Real.cos (n * x) * cx (x, y)) * f (x, y)) =
            fun x => (-n) * (Real.sin (n * x) * (c (x, y) * f (x, y))) + Real.cos (n * x) * (cx (x, y) * f (x, y)) :=
          funext fun x => by ring
        rw [h1, intervalIntegral.integral_add (hi_cf.const_mul _) hi_cxf_c, intervalIntegral.integral_const_mul, mul_one]
        have hc1 : (∫ x in (0 : ℝ)..(2 * π), Real.sin (n * x) * (c (x, y) * f (x, y))) =
            ∫ x in (0 : ℝ)..(2 * π), c (x, y) * f (x, y) * Real.sin (n * x) :=
          intervalIntegral.integral_congr fun x _ => by ring
        have hc2 : (∫ x in (0 : ℝ)..(2 * π), Real.cos (n * x) * (cx (x, y) * f (x, y))) =
            ∫ x in (0 : ℝ)..(2 * π), cx (x, y) * f (x, y) * Real.cos (n * x) :=
          intervalIntegral.integral_congr fun x _ => by ring
        rw [hc1, hc2]
      rw [hsplit]; field_simp [hn_pos.ne', pi_ne_zero]; ring
    · have hswap : (∫ x in (0 : ℝ)..(2 * π), h (x, y) * Real.sin (n * x)) =
          ∫ x in (0 : ℝ)..(2 * π * 1), Real.sin (n * x) * h (x, y) := by
        rw [mul_one]; exact intervalIntegral.integral_congr fun x _ => mul_comm _ _
      rw [hswap, hsin_ibp]
      have hsplit : (∫ x in (0 : ℝ)..(2 * π * 1), (n * Real.cos (n * x) * c (x, y) + Real.sin (n * x) * cx (x, y)) * f (x, y)) =
          n * (∫ x in (0 : ℝ)..(2 * π), (c (x, y) * f (x, y)) * Real.cos (n * x)) +
          (∫ x in (0 : ℝ)..(2 * π), (cx (x, y) * f (x, y)) * Real.sin (n * x)) := by
        have h1 : (fun x => (n * Real.cos (n * x) * c (x, y) + Real.sin (n * x) * cx (x, y)) * f (x, y)) =
            fun x => n * (Real.cos (n * x) * (c (x, y) * f (x, y))) + Real.sin (n * x) * (cx (x, y) * f (x, y)) :=
          funext fun x => by ring
        rw [h1, intervalIntegral.integral_add (hi_cf_c.const_mul _) hi_cxf_s, intervalIntegral.integral_const_mul, mul_one]
        have hc1 : (∫ x in (0 : ℝ)..(2 * π), Real.cos (n * x) * (c (x, y) * f (x, y))) =
            ∫ x in (0 : ℝ)..(2 * π), c (x, y) * f (x, y) * Real.cos (n * x) :=
          intervalIntegral.integral_congr fun x _ => by ring
        have hc2 : (∫ x in (0 : ℝ)..(2 * π), Real.sin (n * x) * (cx (x, y) * f (x, y))) =
            ∫ x in (0 : ℝ)..(2 * π), cx (x, y) * f (x, y) * Real.sin (n * x) :=
          intervalIntegral.integral_congr fun x _ => by ring
        rw [hc1, hc2]
      rw [hsplit]; field_simp [hn_pos.ne', pi_ne_zero]; ring
  -- Bessel's inequality in `x` for any continuous `g (x, y)` on `[0, 2π] × symE`:
  have hbessel : ∀ (g : ℝ × ℝ → ℝ), ContinuousOn g ((univ : Set ℝ) ×ˢ symE a (π - a)) →
      ∀ y ∈ symE a (π - a),
        π * ∑ k : Fin K, (cylModeC 1 g (k.1 + 1) y ^ 2 + cylModeS 1 g (k.1 + 1) y ^ 2) ≤
          ∫ x in (0 : ℝ)..(2 * π * 1), g (x, y) ^ 2 := fun g hg_cont y hy => by
    have hg_int : IntervalIntegrable (fun x => g (x, y)) volume 0 (2 * π * 1) :=
      (hg_cont.comp (continuousOn_id.prodMk continuousOn_const) fun _ _ => ⟨trivial, hy⟩).intervalIntegrable
    let P_g : ℝ → ℝ := fun x => ∑ k : Fin K,
      (cylModeC 1 g (k.1 + 1) y * Real.cos (((k.1 + 1 : ℕ) : ℝ) * x) +
       cylModeS 1 g (k.1 + 1) y * Real.sin (((k.1 + 1 : ℕ) : ℝ) * x))
    have hP_cont : Continuous P_g := cont_sum_tg Finset.univ fun k _ =>
      (continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).add
      (continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id)))
    have hdiff_nn : 0 ≤ ∫ x in (0 : ℝ)..(2 * π * 1), (g (x, y) - P_g x) ^ 2 :=
      intervalIntegral.integral_nonneg (by positivity) fun _ _ => sq_nonneg _
    have hgP : ∫ x in (0 : ℝ)..(2 * π * 1), g (x, y) * P_g x =
        π * ∑ k : Fin K, (cylModeC 1 g (k.1 + 1) y ^ 2 + cylModeS 1 g (k.1 + 1) y ^ 2) := by
      have hfun : (fun x => g (x, y) * P_g x) = fun x => ∑ k : Fin K,
          (cylModeC 1 g (k.1 + 1) y * (g (x, y) * Real.cos (((k.1 + 1 : ℕ) : ℝ) * x)) +
           cylModeS 1 g (k.1 + 1) y * (g (x, y) * Real.sin (((k.1 + 1 : ℕ) : ℝ) * x))) := funext fun x => by
        dsimp only [P_g]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
      have hi_gcos : ∀ k : Fin K, IntervalIntegrable
          (fun x => cylModeC 1 g (k.1 + 1) y * (g (x, y) * Real.cos (((k.1 + 1 : ℕ) : ℝ) * x))) volume 0 (2 * π * 1) := fun k =>
        (((hg_cont.comp (continuousOn_id.prodMk continuousOn_const) fun _ _ => ⟨trivial, hy⟩).mul
          (Real.continuous_cos.comp (continuous_const.mul continuous_id)).continuousOn).const_mul _).intervalIntegrable
      have hi_gsin : ∀ k : Fin K, IntervalIntegrable
          (fun x => cylModeS 1 g (k.1 + 1) y * (g (x, y) * Real.sin (((k.1 + 1 : ℕ) : ℝ) * x))) volume 0 (2 * π * 1) := fun k =>
        (((hg_cont.comp (continuousOn_id.prodMk continuousOn_const) fun _ _ => ⟨trivial, hy⟩).mul
          (Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn).const_mul _).intervalIntegrable
      rw [hfun, intInt_sum_tg Finset.univ fun k _ => (hi_gcos k).add (hi_gsin k), Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [intervalIntegral.integral_add (hi_gcos k) (hi_gsin k),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      unfold cylModeC cylModeS; simp only [Nat.cast_one, mul_one, div_one]
      field_simp [pi_ne_zero]
    have hPsq : ∫ x in (0 : ℝ)..(2 * π * 1), P_g x ^ 2 =
        π * ∑ k : Fin K, (cylModeC 1 g (k.1 + 1) y ^ 2 + cylModeS 1 g (k.1 + 1) y ^ 2) := by
      -- Orthogonality of `cos(kx), sin(kx)` on `[0, 2π]`:
      have hterm_sq : ∀ k : Fin K, ∫ x in (0 : ℝ)..(2 * π * 1),
          P_g x * (cylModeC 1 g (k.1 + 1) y * Real.cos (((k.1 + 1 : ℕ) : ℝ) * x) +
            cylModeS 1 g (k.1 + 1) y * Real.sin (((k.1 + 1 : ℕ) : ℝ) * x)) =
          π * (cylModeC 1 g (k.1 + 1) y ^ 2 + cylModeS 1 g (k.1 + 1) y ^ 2) := fun k => by
        have hfun : (fun x => P_g x * (cylModeC 1 g (k.1 + 1) y * Real.cos (((k.1 + 1 : ℕ) : ℝ) * x) +
              cylModeS 1 g (k.1 + 1) y * Real.sin (((k.1 + 1 : ℕ) : ℝ) * x))) =
            fun x => ∑ m : Fin K,
              ((cylModeC 1 g (m.1 + 1) y * cylModeC 1 g (k.1 + 1) y) * (Real.cos (((m.1 + 1 : ℕ) : ℝ) * x) * Real.cos (((k.1 + 1 : ℕ) : ℝ) * x)) +
               (cylModeC 1 g (m.1 + 1) y * cylModeS 1 g (k.1 + 1) y) * (Real.cos (((m.1 + 1 : ℕ) : ℝ) * x) * Real.sin (((k.1 + 1 : ℕ) : ℝ) * x)) +
               (cylModeS 1 g (m.1 + 1) y * cylModeC 1 g (k.1 + 1) y) * (Real.sin (((m.1 + 1 : ℕ) : ℝ) * x) * Real.cos (((k.1 + 1 : ℕ) : ℝ) * x)) +
               (cylModeS 1 g (m.1 + 1) y * cylModeS 1 g (k.1 + 1) y) * (Real.sin (((m.1 + 1 : ℕ) : ℝ) * x) * Real.sin (((k.1 + 1 : ℕ) : ℝ) * x))) :=
          funext fun x => by dsimp only [P_g]; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun m _ => by ring
        rw [hfun, intInt_sum_tg Finset.univ fun m _ => by
          have : Continuous (fun x =>
              (cylModeC 1 g (m.1 + 1) y * cylModeC 1 g (k.1 + 1) y) * (Real.cos (((m.1 + 1 : ℕ) : ℝ) * x) * Real.cos (((k.1 + 1 : ℕ) : ℝ) * x)) +
              (cylModeC 1 g (m.1 + 1) y * cylModeS 1 g (k.1 + 1) y) * (Real.cos (((m.1 + 1 : ℕ) : ℝ) * x) * Real.sin (((k.1 + 1 : ℕ) : ℝ) * x)) +
              (cylModeS 1 g (m.1 + 1) y * cylModeC 1 g (k.1 + 1) y) * (Real.sin (((m.1 + 1 : ℕ) : ℝ) * x) * Real.cos (((k.1 + 1 : ℕ) : ℝ) * x)) +
              (cylModeS 1 g (m.1 + 1) y * cylModeS 1 g (k.1 + 1) y) * (Real.sin (((m.1 + 1 : ℕ) : ℝ) * x) * Real.sin (((k.1 + 1 : ℕ) : ℝ) * x))) := by fun_prop
          exact this.intervalIntegrable _ _]
        rw [Finset.sum_eq_single k]
        · rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop) (by apply Continuous.intervalIntegrable; fun_prop),
            intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop) (by apply Continuous.intervalIntegrable; fun_prop),
            intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop) (by apply Continuous.intervalIntegrable; fun_prop),
            intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
            intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
            show (∫ x in (0 : ℝ)..(2 * π * 1), Real.cos (((k.1 + 1 : ℕ) : ℝ) * x) * Real.cos (((k.1 + 1 : ℕ) : ℝ) * x)) = π by
              have h := PassageAux.integral_cos_mul_cos (N := 1) le_rfl (k.1 + 1) (k.1 + 1) (Nat.succ_pos _) (Nat.succ_pos _)
              simpa [Nat.cast_one, mul_one, div_one] using h,
            show (∫ x in (0 : ℝ)..(2 * π * 1), Real.cos (((k.1 + 1 : ℕ) : ℝ) * x) * Real.sin (((k.1 + 1 : ℕ) : ℝ) * x)) = 0 by
              have h := PassageAux.integral_cos_mul_sin (N := 1) le_rfl (k.1 + 1) (k.1 + 1)
              simpa [Nat.cast_one, mul_one, div_one] using h,
            show (∫ x in (0 : ℝ)..(2 * π * 1), Real.sin (((k.1 + 1 : ℕ) : ℝ) * x) * Real.cos (((k.1 + 1 : ℕ) : ℝ) * x)) = 0 by
              have h := PassageAux.integral_cos_mul_sin (N := 1) le_rfl (k.1 + 1) (k.1 + 1)
              simpa [Nat.cast_one, mul_one, div_one, mul_comm] using h,
            show (∫ x in (0 : ℝ)..(2 * π * 1), Real.sin (((k.1 + 1 : ℕ) : ℝ) * x) * Real.sin (((k.1 + 1 : ℕ) : ℝ) * x)) = π by
              have h := PassageAux.integral_sin_mul_sin (N := 1) le_rfl (k.1 + 1) (k.1 + 1) (Nat.succ_pos _) (Nat.succ_pos _)
              simpa [Nat.cast_one, mul_one, div_one] using h]
          ring
        · intro m _ hmk
          have hne : m.1 ≠ k.1 := fun h => hmk (Fin.ext h)
          rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop) (by apply Continuous.intervalIntegrable; fun_prop),
            intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop) (by apply Continuous.intervalIntegrable; fun_prop),
            intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop) (by apply Continuous.intervalIntegrable; fun_prop),
            intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
            intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
            show (∫ x in (0 : ℝ)..(2 * π * 1), Real.cos (((m.1 + 1 : ℕ) : ℝ) * x) * Real.cos (((k.1 + 1 : ℕ) : ℝ) * x)) = 0 by
              have h := PassageAux.integral_cos_mul_cos (N := 1) le_rfl (m.1 + 1) (k.1 + 1) (Nat.succ_pos _) (Nat.succ_pos _)
              simpa [Nat.cast_one, mul_one, div_one, hne] using h,
            show (∫ x in (0 : ℝ)..(2 * π * 1), Real.cos (((m.1 + 1 : ℕ) : ℝ) * x) * Real.sin (((k.1 + 1 : ℕ) : ℝ) * x)) = 0 by
              have h := PassageAux.integral_cos_mul_sin (N := 1) le_rfl (m.1 + 1) (k.1 + 1)
              simpa [Nat.cast_one, mul_one, div_one] using h,
            show (∫ x in (0 : ℝ)..(2 * π * 1), Real.sin (((m.1 + 1 : ℕ) : ℝ) * x) * Real.cos (((k.1 + 1 : ℕ) : ℝ) * x)) = 0 by
              have h := PassageAux.integral_cos_mul_sin (N := 1) le_rfl (k.1 + 1) (m.1 + 1)
              simpa [Nat.cast_one, mul_one, div_one, mul_comm] using h,
            show (∫ x in (0 : ℝ)..(2 * π * 1), Real.sin (((m.1 + 1 : ℕ) : ℝ) * x) * Real.sin (((k.1 + 1 : ℕ) : ℝ) * x)) = 0 by
              have h := PassageAux.integral_sin_mul_sin (N := 1) le_rfl (m.1 + 1) (k.1 + 1) (Nat.succ_pos _) (Nat.succ_pos _)
              simpa [Nat.cast_one, mul_one, div_one, hne] using h]
          ring
        · intro hk_abs; exact (hk_abs (Finset.mem_univ k)).elim
      have hfun : (fun x => P_g x ^ 2) = fun x => ∑ k : Fin K,
          P_g x * (cylModeC 1 g (k.1 + 1) y * Real.cos (((k.1 + 1 : ℕ) : ℝ) * x) +
            cylModeS 1 g (k.1 + 1) y * Real.sin (((k.1 + 1 : ℕ) : ℝ) * x)) := funext fun x => by
        rw [sq, ← Finset.mul_sum]
      rw [hfun, intInt_sum_tg Finset.univ fun k _ => by
        exact (hP_cont.mul ((continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).add
          (continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))))).intervalIntegrable _ _,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => hterm_sq k
    have hexp : (∫ x in (0 : ℝ)..(2 * π * 1), (g (x, y) - P_g x) ^ 2) =
        (∫ x in (0 : ℝ)..(2 * π * 1), g (x, y) ^ 2) - 2 * (∫ x in (0 : ℝ)..(2 * π * 1), g (x, y) * P_g x) +
        (∫ x in (0 : ℝ)..(2 * π * 1), P_g x ^ 2) := by
      have h1 : (fun x => (g (x, y) - P_g x) ^ 2) = fun x => g (x, y) ^ 2 - 2 * (g (x, y) * P_g x) + P_g x ^ 2 :=
        funext fun x => by ring
      have hi_gsq : IntervalIntegrable (fun x => g (x, y) ^ 2) volume 0 (2 * π * 1) :=
        ((hg_cont.comp (continuousOn_id.prodMk continuousOn_const) fun _ _ => ⟨trivial, hy⟩).pow 2).intervalIntegrable
      have hi_gP : IntervalIntegrable (fun x => g (x, y) * P_g x) volume 0 (2 * π * 1) :=
        ((hg_cont.comp (continuousOn_id.prodMk continuousOn_const) fun _ _ => ⟨trivial, hy⟩).mul hP_cont.continuousOn).intervalIntegrable
      have hi_Psq : IntervalIntegrable (fun x => P_g x ^ 2) volume 0 (2 * π * 1) :=
        (hP_cont.pow 2).intervalIntegrable _ _
      rw [h1, intervalIntegral.integral_add (hi_gsq.sub (hi_gP.const_mul 2)) hi_Psq,
        intervalIntegral.integral_sub hi_gsq (hi_gP.const_mul 2), intervalIntegral.integral_const_mul]
    linarith
  -- Integrate the pointwise Bessel bound over `y ∈ symE a (π - a)`:
  have hL_eq : π * ∑ k : Fin K, (((k.1 + 1 : ℕ) : ℝ) ^ 2)⁻¹ *
        (‖mulL2CLM hlo w hw (H1D.derivL2CLM hlo hlt r 0 (T_U.2 k).1)‖ ^ 2 +
         ‖mulL2CLM hlo w hw (H1D.derivL2CLM hlo hlt r 0 (T_U.2 k).2)‖ ^ 2) =
      ∫ y in symE a (π - a), π * ∑ k : Fin K, (((k.1 + 1 : ℕ) : ℝ) ^ 2)⁻¹ *
        ((w y * (-(cylModeC 1 h (k.1 + 1) y))) ^ 2 + (w y * cylModeS 1 h (k.1 + 1) y) ^ 2) := by
    have hmode_sq : ∀ k : Fin K,
        ‖mulL2CLM hlo w hw (H1D.derivL2CLM hlo hlt r 0 (T_U.2 k).1)‖ ^ 2 +
        ‖mulL2CLM hlo w hw (H1D.derivL2CLM hlo hlt r 0 (T_U.2 k).2)‖ ^ 2 =
        ∫ y in symE a (π - a), ((w y * (-(cylModeC 1 h (k.1 + 1) y))) ^ 2 + (w y * cylModeS 1 h (k.1 + 1) y) ^ 2) := fun k => by
      have h1 : ‖mulL2CLM hlo w hw (H1D.derivL2CLM hlo hlt r 0 (T_U.2 k).1)‖ ^ 2 =
          ∫ y in symE a (π - a), (w y * (-(cylModeC 1 h (k.1 + 1) y))) ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [mulL2CLM_coeFn hlo w hw (H1D.derivL2CLM hlo hlt r 0 (T_U.2 k).1),
          H1D.derivL2CLM_coeFn hlo hlt r 0 (Nat.zero_le _) (T_U.2 k).1,
          ae_restrict_mem (measurableSet_symE hlo)] with y hmul hd hy
        change ⟪(mulL2CLM hlo w hw (H1D.derivL2CLM hlo hlt r 0 (T_U.2 k).1) : ℝ → ℝ) y,
          (mulL2CLM hlo w hw (H1D.derivL2CLM hlo hlt r 0 (T_U.2 k).1) : ℝ → ℝ) y⟫ = _
        rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs, hmul, hd, (hspec.2.1 k y hy).1]
      have h2 : ‖mulL2CLM hlo w hw (H1D.derivL2CLM hlo hlt r 0 (T_U.2 k).2)‖ ^ 2 =
          ∫ y in symE a (π - a), (w y * cylModeS 1 h (k.1 + 1) y) ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [mulL2CLM_coeFn hlo w hw (H1D.derivL2CLM hlo hlt r 0 (T_U.2 k).2),
          H1D.derivL2CLM_coeFn hlo hlt r 0 (Nat.zero_le _) (T_U.2 k).2,
          ae_restrict_mem (measurableSet_symE hlo)] with y hmul hd hy
        change ⟪(mulL2CLM hlo w hw (H1D.derivL2CLM hlo hlt r 0 (T_U.2 k).2) : ℝ → ℝ) y,
          (mulL2CLM hlo w hw (H1D.derivL2CLM hlo hlt r 0 (T_U.2 k).2) : ℝ → ℝ) y⟫ = _
        rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs, hmul, hd, (hspec.2.1 k y hy).2]
      have hi1 : IntegrableOn (fun y => (w y * (-(cylModeC 1 h (k.1 + 1) y))) ^ 2) (symE a (π - a)) volume := by
        have hcont : ContinuousOn (fun y => (w y * (-(cylModeC 1 h (k.1 + 1) y))) ^ 2) (symE a (π - a)) :=
          (hw.mul ((H1D.derivRep_continuousOn hlo hlt r (T_U.2 k).1 0 hr).congr fun y hy => ((hspec.2.1 k y hy).1).symm)).pow 2
        exact hcont.integrableOn_compact (isCompact_symE hlo)
      have hi2 : IntegrableOn (fun y => (w y * cylModeS 1 h (k.1 + 1) y) ^ 2) (symE a (π - a)) volume := by
        have hcont : ContinuousOn (fun y => (w y * cylModeS 1 h (k.1 + 1) y) ^ 2) (symE a (π - a)) :=
          (hw.mul ((H1D.derivRep_continuousOn hlo hlt r (T_U.2 k).2 0 hr).congr fun y hy => ((hspec.2.1 k y hy).2).symm)).pow 2
        exact hcont.integrableOn_compact (isCompact_symE hlo)
      rw [h1, h2, ← integral_add hi1 hi2]
    simp_rw [hmode_sq, ← integral_const_mul]
    rw [← integral_sum_tg Finset.univ fun k _ => by
      have hcont : ContinuousOn (fun y => (((k.1 + 1 : ℕ) : ℝ) ^ 2)⁻¹ *
          ((w y * (-(cylModeC 1 h (k.1 + 1) y))) ^ 2 + (w y * cylModeS 1 h (k.1 + 1) y) ^ 2)) (symE a (π - a)) :=
        continuousOn_const.mul
          (((hw.mul ((H1D.derivRep_continuousOn hlo hlt r (T_U.2 k).1 0 hr).congr fun y hy => ((hspec.2.1 k y hy).1).symm)).pow 2).add
           ((hw.mul ((H1D.derivRep_continuousOn hlo hlt r (T_U.2 k).2 0 hr).congr fun y hy => ((hspec.2.1 k y hy).2).symm)).pow 2))
      exact hcont.integrableOn_compact (isCompact_symE hlo), ← integral_const_mul]
  have hR_eq : ‖torusGalSynthL2 K (torusGalMulL2 hlo K w hw (torusGalDerivModes hlo hlt K r 0 0 U))‖ ^ 2 =
      ∫ y in symE a (π - a), ∫ x in (0 : ℝ)..(2 * π * 1), (w y * f (x, y)) ^ 2 := by
    have hmeas_eq : cylMeas 1 a (π - a) = volume.restrict (Ioc (0 : ℝ) (2 * π * 1) ×ˢ symE a (π - a)) := by
      rw [cylMeas, Measure.prod_restrict, Measure.volume_eq_prod]
    have hwf_ae : (torusGalSynthL2 K (torusGalMulL2 hlo K w hw (torusGalDerivModes hlo hlt K r 0 0 U)) : ℝ × ℝ → ℝ) =ᵐ[cylMeas 1 a (π - a)]
        fun q => w q.2 * f q := by
      have h0 := torusGalSynthL2_mulL2_coeFn hlo K w hw (torusGalDerivModes hlo hlt K r 0 0 U)
      have h1 := torusGalSynthL2_coeFn K (torusGalDerivModes hlo hlt K r 0 0 U)
      have hae0 : ∀ᵐ q ∂(cylMeas 1 a (π - a)),
          ((H1D.derivL2CLM hlo hlt r 0 U.1 : L2E a (π - a)) : ℝ → ℝ) q.2 = H1D.derivRep a (π - a) r U.1 0 q.2 :=
        Measure.quasiMeasurePreserving_snd.ae (H1D.derivL2CLM_coeFn hlo hlt r 0 (Nat.zero_le _) U.1)
      have haek1 : ∀ᵐ q ∂(cylMeas 1 a (π - a)), ∀ k : Fin K,
          ((H1D.derivL2CLM hlo hlt r 0 (U.2 k).1 : L2E a (π - a)) : ℝ → ℝ) q.2 = H1D.derivRep a (π - a) r (U.2 k).1 0 q.2 :=
        Filter.eventually_all.2 fun k => Measure.quasiMeasurePreserving_snd.ae (H1D.derivL2CLM_coeFn hlo hlt r 0 (Nat.zero_le _) (U.2 k).1)
      have haek2 : ∀ᵐ q ∂(cylMeas 1 a (π - a)), ∀ k : Fin K,
          ((H1D.derivL2CLM hlo hlt r 0 (U.2 k).2 : L2E a (π - a)) : ℝ → ℝ) q.2 = H1D.derivRep a (π - a) r (U.2 k).2 0 q.2 :=
        Filter.eventually_all.2 fun k => Measure.quasiMeasurePreserving_snd.ae (H1D.derivL2CLM_coeFn hlo hlt r 0 (Nat.zero_le _) (U.2 k).2)
      have hae_E : ∀ᵐ q ∂(cylMeas 1 a (π - a)), q.2 ∈ symE a (π - a) := by
        rw [hmeas_eq]; exact (ae_restrict_mem (measurableSet_Ioc.prod (measurableSet_symE hlo))).mono fun _ h => h.2
      filter_upwards [h0, h1, hae0, haek1, haek2, hae_E] with q hq0 hq1 h0' hk1' hk2' hqE
      rw [hq0, hq1]; dsimp only [f, torusGalSynth]; simp only [hqE, ↓reduceIte]
      have hd0 : (torusGalDerivModes hlo hlt K r 0 0 U).1 = H1D.derivL2CLM hlo hlt r 0 U.1 := rfl
      have hdk1 : ∀ k : Fin K, ((torusGalDerivModes hlo hlt K r 0 0 U).2 k).1 = H1D.derivL2CLM hlo hlt r 0 (U.2 k).1 := fun _ => rfl
      have hdk2 : ∀ k : Fin K, ((torusGalDerivModes hlo hlt K r 0 0 U).2 k).2 = H1D.derivL2CLM hlo hlt r 0 (U.2 k).2 := fun _ => rfl
      rw [hd0, h0']; congr 1; congr 1; refine Finset.sum_congr rfl fun k _ => ?_
      rw [hdk1 k, hdk2 k, hk1' k, hk2' k]; rfl
    have hwf_sq_int : Integrable (fun q : ℝ × ℝ => (w q.2 * f q) ^ 2) (cylMeas 1 a (π - a)) := by
      rw [hmeas_eq]
      exact ((((hw.comp continuousOn_snd fun _ (h : _ ∈ Icc (0 : ℝ) (2 * π * 1) ×ˢ symE a (π - a)) => h.2).mul
        (hf_cont.mono (prod_mono (subset_univ _) subset_rfl))).pow 2).integrableOn_compact
        (isCompact_Icc (a := (0 : ℝ)) (b := 2 * π * 1) |>.prod (isCompact_symE hlo))).mono_set
        (prod_mono Ioc_subset_Icc_self subset_rfl)
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    have hcongr_sq : (∫ q, ⟪(torusGalSynthL2 K (torusGalMulL2 hlo K w hw (torusGalDerivModes hlo hlt K r 0 0 U)) : ℝ × ℝ → ℝ) q,
          (torusGalSynthL2 K (torusGalMulL2 hlo K w hw (torusGalDerivModes hlo hlt K r 0 0 U)) : ℝ × ℝ → ℝ) q⟫ ∂(cylMeas 1 a (π - a))) =
        ∫ q, (w q.2 * f q) ^ 2 ∂(cylMeas 1 a (π - a)) := by
      refine integral_congr_ae ?_
      filter_upwards [hwf_ae] with q hq
      rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs, hq]
    rw [hcongr_sq]
    change ∫ q, (w q.2 * f q) ^ 2 ∂((volume.restrict (Ioc (0 : ℝ) (2 * π * 1))).prod (volume.restrict (symE a (π - a)))) = _
    rw [integral_prod_symm _ hwf_sq_int]
    refine setIntegral_congr_fun (measurableSet_symE hlo) fun y _ => ?_
    rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * π * 1)]
  rw [hL_eq, hR_eq, ← integral_const_mul]
  have hi_L : IntegrableOn (fun y => π * ∑ k : Fin K, (((k.1 + 1 : ℕ) : ℝ) ^ 2)⁻¹ *
      ((w y * (-(cylModeC 1 h (k.1 + 1) y))) ^ 2 + (w y * cylModeS 1 h (k.1 + 1) y) ^ 2)) (symE a (π - a)) volume := by
    have hcont : ContinuousOn (fun y => π * ∑ k : Fin K, (((k.1 + 1 : ℕ) : ℝ) ^ 2)⁻¹ *
        ((w y * (-(cylModeC 1 h (k.1 + 1) y))) ^ 2 + (w y * cylModeS 1 h (k.1 + 1) y) ^ 2)) (symE a (π - a)) :=
      continuousOn_const.mul (contOn_sum_tg Finset.univ fun k _ => continuousOn_const.mul
        (((hw.mul ((H1D.derivRep_continuousOn hlo hlt r (T_U.2 k).1 0 hr).congr fun y hy => ((hspec.2.1 k y hy).1).symm)).pow 2).add
         ((hw.mul ((H1D.derivRep_continuousOn hlo hlt r (T_U.2 k).2 0 hr).congr fun y hy => ((hspec.2.1 k y hy).2).symm)).pow 2)))
    exact hcont.integrableOn_compact (isCompact_symE hlo)
  have hi_R : IntegrableOn (fun y => 4 * Mc ^ 2 * ∫ x in (0 : ℝ)..(2 * π * 1), (w y * f (x, y)) ^ 2) (symE a (π - a)) volume := by
    have hwf_sq_int : Integrable (fun q : ℝ × ℝ => (w q.2 * f q) ^ 2)
        ((volume.restrict (Ioc (0 : ℝ) (2 * π * 1))).prod (volume.restrict (symE a (π - a)))) := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
      exact ((((hw.comp continuousOn_snd fun _ (h : _ ∈ Icc (0 : ℝ) (2 * π * 1) ×ˢ symE a (π - a)) => h.2).mul
        (hf_cont.mono (prod_mono (subset_univ _) subset_rfl))).pow 2).integrableOn_compact
        (isCompact_Icc (a := (0 : ℝ)) (b := 2 * π * 1) |>.prod (isCompact_symE hlo))).mono_set
        (prod_mono Ioc_subset_Icc_self subset_rfl)
    have hi_r : IntegrableOn (fun y => 4 * Mc ^ 2 * ∫ x in Ioc (0 : ℝ) (2 * π * 1), (w y * f (x, y)) ^ 2) (symE a (π - a)) volume :=
      hwf_sq_int.integral_prod_right.const_mul (4 * Mc ^ 2)
    refine hi_r.congr_fun (fun y _ => ?_) (measurableSet_symE hlo)
    dsimp only; rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * π * 1)]
  refine setIntegral_mono_on hi_L hi_R (measurableSet_symE hlo) fun y hy => ?_
  -- Pointwise at each `y ∈ symE`: apply `hibp_k` + `(a + b)² ≤ 2(a² + b²)` + `hbessel`:
  have hstep1 : π * ∑ k : Fin K, (((k.1 + 1 : ℕ) : ℝ) ^ 2)⁻¹ *
        ((w y * (-(cylModeC 1 h (k.1 + 1) y))) ^ 2 + (w y * cylModeS 1 h (k.1 + 1) y) ^ 2) ≤
      2 * (w y ^ 2 * (π * ∑ k : Fin K, (cylModeC 1 (fun q => c q * f q) (k.1 + 1) y ^ 2 +
          cylModeS 1 (fun q => c q * f q) (k.1 + 1) y ^ 2))) +
      2 * (w y ^ 2 * (π * ∑ k : Fin K, (cylModeC 1 (fun q => cx q * f q) (k.1 + 1) y ^ 2 +
          cylModeS 1 (fun q => cx q * f q) (k.1 + 1) y ^ 2))) := by
    have hsum_le : ∑ k : Fin K, (((k.1 + 1 : ℕ) : ℝ) ^ 2)⁻¹ *
          ((w y * (-(cylModeC 1 h (k.1 + 1) y))) ^ 2 + (w y * cylModeS 1 h (k.1 + 1) y) ^ 2) ≤
        ∑ k : Fin K, (2 * w y ^ 2 * (cylModeC 1 (fun q => c q * f q) (k.1 + 1) y ^ 2 +
            cylModeS 1 (fun q => c q * f q) (k.1 + 1) y ^ 2) +
          2 * w y ^ 2 * (cylModeC 1 (fun q => cx q * f q) (k.1 + 1) y ^ 2 +
            cylModeS 1 (fun q => cx q * f q) (k.1 + 1) y ^ 2)) := by
      refine Finset.sum_le_sum fun k _ => ?_
      set n : ℝ := ((k.1 + 1 : ℕ) : ℝ)
      have hn1 : 1 ≤ n := by dsimp only [n]; exact_mod_cast Nat.succ_le_succ (Nat.zero_le k.1)
      have hinv_le : (1 / n) ^ 2 ≤ 1 := by
        rw [div_pow, one_pow, div_le_one (by positivity)]; nlinarith
      have ⟨hC_ibp, hS_ibp⟩ := hibp_k k y hy
      have hsq1 : (n ^ 2)⁻¹ * (-(cylModeC 1 h (k.1 + 1) y)) ^ 2 = ((1 / n) * (-(cylModeC 1 h (k.1 + 1) y))) ^ 2 := by
        field_simp [show n ≠ 0 by linarith]
      have hsq2 : (n ^ 2)⁻¹ * cylModeS 1 h (k.1 + 1) y ^ 2 = ((1 / n) * cylModeS 1 h (k.1 + 1) y) ^ 2 := by
        field_simp [show n ≠ 0 by linarith]
      have hfactor : (n ^ 2)⁻¹ * ((w y * (-(cylModeC 1 h (k.1 + 1) y))) ^ 2 + (w y * cylModeS 1 h (k.1 + 1) y) ^ 2) =
          w y ^ 2 * (((1 / n) * (-(cylModeC 1 h (k.1 + 1) y))) ^ 2 + ((1 / n) * cylModeS 1 h (k.1 + 1) y) ^ 2) := by
        rw [mul_pow, mul_pow, ← mul_add, mul_left_comm, mul_add, ← hsq1, ← hsq2]
      rw [hfactor, hC_ibp, hS_ibp]
      set a1 := cylModeS 1 (fun q => c q * f q) (k.1 + 1) y
      set b1 := cylModeC 1 (fun q => cx q * f q) (k.1 + 1) y
      set a2 := cylModeC 1 (fun q => c q * f q) (k.1 + 1) y
      set b2 := cylModeS 1 (fun q => cx q * f q) (k.1 + 1) y
      have hineq1 : (a1 - 1 / n * b1) ^ 2 ≤ 2 * a1 ^ 2 + 2 * b1 ^ 2 := by
        nlinarith [sq_nonneg (a1 + 1 / n * b1), mul_le_mul_of_nonneg_right hinv_le (sq_nonneg b1)]
      have hineq2 : (a2 + 1 / n * b2) ^ 2 ≤ 2 * a2 ^ 2 + 2 * b2 ^ 2 := by
        nlinarith [sq_nonneg (a2 - 1 / n * b2), mul_le_mul_of_nonneg_right hinv_le (sq_nonneg b2)]
      nlinarith [sq_nonneg (w y)]
    calc π * ∑ k : Fin K, (((k.1 + 1 : ℕ) : ℝ) ^ 2)⁻¹ *
            ((w y * (-(cylModeC 1 h (k.1 + 1) y))) ^ 2 + (w y * cylModeS 1 h (k.1 + 1) y) ^ 2)
        ≤ π * ∑ k : Fin K, (2 * w y ^ 2 * (cylModeC 1 (fun q => c q * f q) (k.1 + 1) y ^ 2 +
              cylModeS 1 (fun q => c q * f q) (k.1 + 1) y ^ 2) +
            2 * w y ^ 2 * (cylModeC 1 (fun q => cx q * f q) (k.1 + 1) y ^ 2 +
              cylModeS 1 (fun q => cx q * f q) (k.1 + 1) y ^ 2)) :=
          mul_le_mul_of_nonneg_left hsum_le pi_pos.le
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring
  have hb1 := hbessel (fun q => c q * f q) (hc_cont.mul hf_cont) y hy
  have hb2 := hbessel (fun q => cx q * f q) (hcx_cont.mul hf_cont) y hy
  have hcf_bd : ∫ x in (0 : ℝ)..(2 * π * 1), (c (x, y) * f (x, y)) ^ 2 ≤
      Mc ^ 2 * ∫ x in (0 : ℝ)..(2 * π * 1), f (x, y) ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on (by positivity)
      (((hc_cont.mul hf_cont).comp (continuousOn_id.prodMk continuousOn_const) fun _ _ => ⟨trivial, hy⟩).pow 2).intervalIntegrable
      ((((hf_cont.comp (continuousOn_id.prodMk continuousOn_const) fun _ _ => ⟨trivial, hy⟩).pow 2).const_mul _).intervalIntegrable)
      fun x _ => ?_
    rw [mul_pow]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have h := hc_bd (x, y) ⟨trivial, hy⟩
    rw [← sq_abs (c (x, y))]; nlinarith [abs_nonneg (c (x, y))]
  have hcxf_bd : ∫ x in (0 : ℝ)..(2 * π * 1), (cx (x, y) * f (x, y)) ^ 2 ≤
      Mc ^ 2 * ∫ x in (0 : ℝ)..(2 * π * 1), f (x, y) ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on (by positivity)
      (((hcx_cont.mul hf_cont).comp (continuousOn_id.prodMk continuousOn_const) fun _ _ => ⟨trivial, hy⟩).pow 2).intervalIntegrable
      ((((hf_cont.comp (continuousOn_id.prodMk continuousOn_const) fun _ _ => ⟨trivial, hy⟩).pow 2).const_mul _).intervalIntegrable)
      fun x _ => ?_
    rw [mul_pow]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have h := hcx_bd (x, y) ⟨trivial, hy⟩
    rw [← sq_abs (cx (x, y))]; nlinarith [abs_nonneg (cx (x, y))]
  have hwf_pull : w y ^ 2 * ∫ x in (0 : ℝ)..(2 * π * 1), f (x, y) ^ 2 =
      ∫ x in (0 : ℝ)..(2 * π * 1), (w y * f (x, y)) ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun x _ => by ring
  calc π * ∑ k : Fin K, (((k.1 + 1 : ℕ) : ℝ) ^ 2)⁻¹ *
          ((w y * (-(cylModeC 1 h (k.1 + 1) y))) ^ 2 + (w y * cylModeS 1 h (k.1 + 1) y) ^ 2)
      ≤ 2 * (w y ^ 2 * (Mc ^ 2 * ∫ x in (0 : ℝ)..(2 * π * 1), f (x, y) ^ 2)) +
        2 * (w y ^ 2 * (Mc ^ 2 * ∫ x in (0 : ℝ)..(2 * π * 1), f (x, y) ^ 2)) := by
        nlinarith [hstep1, hb1, hb2, hcf_bd, hcxf_bd, sq_nonneg (w y)]
    _ = 4 * Mc ^ 2 * (w y ^ 2 * ∫ x in (0 : ℝ)..(2 * π * 1), f (x, y) ^ 2) := by ring
    _ = 4 * Mc ^ 2 * ∫ x in (0 : ℝ)..(2 * π * 1), (w y * f (x, y)) ^ 2 := by rw [hwf_pull]

/-- **Mode-1 `L²` transport bound (ZERO derivative loss!):** immediate corollary of `torusGalProj_transport_div_k_L2_le`! -/
theorem torusGalMode1_transport_L2_bound {a : ℝ} (hlo : 0 < a) (hlt : a < π - a)
    {K r : ℕ} (hK : 0 < K) (hr : 1 ≤ r) {Mc : ℝ} (hMc : 0 ≤ Mc)
    {w : ℝ → ℝ} (hw : ContinuousOn w (symE a (π - a)))
    {c cx : ℝ × ℝ → ℝ} (hc_per : PerX 1 c)
    (hc_cont : ContinuousOn c ((univ : Set ℝ) ×ˢ symE a (π - a)))
    (hcx_cont : ContinuousOn cx ((univ : Set ℝ) ×ˢ symE a (π - a)))
    (hcd : ∀ x y, y ∈ symE a (π - a) → HasDerivAt (fun x' => c (x', y)) (cx (x, y)) x)
    (hc_bd : ∀ q ∈ (univ : Set ℝ) ×ˢ symE a (π - a), |c q| ≤ Mc)
    (hcx_bd : ∀ q ∈ (univ : Set ℝ) ×ˢ symE a (π - a), |cx q| ≤ Mc)
    (U : TorusGal a K r)
    {M_T : ℝ} (hMT : 0 ≤ M_T)
    (hT_hm : HmLeRaw 1 a (π - a) r (fun q => -(c q * deriv (fun x => torusGalSynth a K r U (x, q.2)) q.1)) M_T) :
    let T_U := torusGalProj a K r (fun q => -(c q * deriv (fun x => torusGalSynth a K r U (x, q.2)) q.1))
    π * (‖mulL2CLM hlo w hw (H1D.derivL2CLM hlo hlt r 0 (T_U.2 ⟨0, hK⟩).1)‖ ^ 2 +
         ‖mulL2CLM hlo w hw (H1D.derivL2CLM hlo hlt r 0 (T_U.2 ⟨0, hK⟩).2)‖ ^ 2) ≤
      4 * Mc ^ 2 * ‖torusGalSynthL2 K (torusGalMulL2 hlo K w hw (torusGalDerivModes hlo hlt K r 0 0 U))‖ ^ 2 := by
  intro T_U
  have hdiv := torusGalProj_transport_div_k_L2_le hlo hlt hr hMc hw hc_per hc_cont hcx_cont hcd hc_bd hcx_bd U hMT hT_hm
  have hsingle := Finset.single_le_sum (f := fun k : Fin K => (((k.1 + 1 : ℕ) : ℝ) ^ 2)⁻¹ *
      (‖mulL2CLM hlo w hw (H1D.derivL2CLM hlo hlt r 0 (T_U.2 k).1)‖ ^ 2 +
       ‖mulL2CLM hlo w hw (H1D.derivL2CLM hlo hlt r 0 (T_U.2 k).2)‖ ^ 2))
    (fun _ _ => by positivity) (Finset.mem_univ (⟨0, hK⟩ : Fin K))
  simp only [Nat.zero_add, Nat.cast_one, one_pow, inv_one, one_mul] at hsingle
  exact (mul_le_mul_of_nonneg_left hsingle pi_pos.le).trans hdiv

/-- **Nonlocal `ℬ` transport pairing bound (ZERO derivative loss for all `0 ≤ l ≤ r`!):**
bounds `|π ∑_{k ∈ S} (k+1)^{2l} (⟪(opD_{k+1} - |U|) e_k, t_k^A⟫ + ⟪(opK_{k+1} - |U|) g_k, t_k^B⟫)|`
for BOTH smooth `csm ∈ C^r` (stays weighted by `P.φ` at `j = 0`!) AND `cr ∈ H^r` (`4 ≤ r`)! -/
theorem torusGalTransport_nonlocal_B_pairing {a : ℝ} (ha0 : 0 < a) (ha : a < π / 2)
    {P : Profile} (hP : P.IsTorus)
    {Mφ : ℝ} (hMφ : 0 ≤ Mφ) (hφ_bd : ∀ y ∈ Icc a (π - a), |P.φ y| ≤ Mφ)
    {K r : ℕ} (_hr : 1 ≤ r) (U : TorusGal a K r) (T_U : TorusGal a K r) (S : Finset (Fin K)) (l : ℕ) :
    let hlt : a < π - a := by linarith
    let hφ_cont : ContinuousOn P.φ (symE a (π - a)) := hP.φ_smooth.continuous.continuousOn
    let hU_cont : ContinuousOn (fun y => |torusU P y|) (Icc a (π - a)) :=
      ((torusU_contDiff_and_periodic hP).1.continuous.abs).continuousOn
    let R := restrictEplusCLM ha0 ha
    let e_k : Fin K → SquareTorus.HA a := fun k => R (mulL2CLM ha0 P.φ hφ_cont (H1D.derivL2CLM ha0 hlt r 0 (U.2 k).1))
    let g_k : Fin K → SquareTorus.HA a := fun k => R (mulL2CLM ha0 P.φ hφ_cont (H1D.derivL2CLM ha0 hlt r 0 (U.2 k).2))
    let tA : Fin K → SquareTorus.HA a := fun k => R (mulL2CLM ha0 P.φ hφ_cont (H1D.derivL2CLM ha0 hlt r 0 (T_U.2 k).1))
    let tB : Fin K → SquareTorus.HA a := fun k => R (mulL2CLM ha0 P.φ hφ_cont (H1D.derivL2CLM ha0 hlt r 0 (T_U.2 k).2))
    |π * ∑ k ∈ S, ((k.1 + 1 : ℕ) : ℝ) ^ (2 * l) *
        (⟪(opDCLMTorus ha0 ha hP (k.1 + 1) (Nat.succ_pos _) - multOpHA (fun y => |torusU P y|) hU_cont) (e_k k), tA k⟫ +
         ⟪(opKCLMTorus ha0 ha hP (k.1 + 1) (Nat.succ_pos _) - multOpHA (fun y => |torusU P y|) hU_cont) (g_k k), tB k⟫)| ≤
      2 * Mφ ^ 2 *
        √(π * ∑ k : Fin K, ((k.1 + 1 : ℕ) : ℝ) ^ (2 * l) *
            (‖mulL2CLM ha0 P.φ hφ_cont (H1D.derivL2CLM ha0 hlt r 0 (U.2 k).1)‖ ^ 2 +
             ‖mulL2CLM ha0 P.φ hφ_cont (H1D.derivL2CLM ha0 hlt r 0 (U.2 k).2)‖ ^ 2)) *
        √(π * ∑ k : Fin K,
            (if l = 0 then (((k.1 + 1 : ℕ) : ℝ) ^ 2)⁻¹ else ((k.1 + 1 : ℕ) : ℝ) ^ (2 * (l - 1))) *
            (‖mulL2CLM ha0 P.φ hφ_cont (H1D.derivL2CLM ha0 hlt r 0 (T_U.2 k).1)‖ ^ 2 +
             ‖mulL2CLM ha0 P.φ hφ_cont (H1D.derivL2CLM ha0 hlt r 0 (T_U.2 k).2)‖ ^ 2)) := by
  intro hlt hφ_cont hU_cont R e_k g_k tA tB
  have hR_le : ∀ v : L2E a (π - a), ‖R v‖ ≤ √2 * ‖v‖ := fun v => by
    have h := ContinuousLinearMap.le_opNorm R v
    have hop : ‖R‖ ≤ √2 := by unfold R restrictEplusCLM; exact LinearMap.mkContinuous_norm_le _ (Real.sqrt_nonneg _) _
    exact h.trans (mul_le_mul_of_nonneg_right hop (norm_nonneg _))
  let α : Fin K → ℝ := fun k =>
    ((k.1 + 1 : ℕ) : ℝ) ^ l *
      √(‖mulL2CLM ha0 P.φ hφ_cont (H1D.derivL2CLM ha0 hlt r 0 (U.2 k).1)‖ ^ 2 +
        ‖mulL2CLM ha0 P.φ hφ_cont (H1D.derivL2CLM ha0 hlt r 0 (U.2 k).2)‖ ^ 2)
  let β : Fin K → ℝ := fun k =>
    (if l = 0 then (((k.1 + 1 : ℕ) : ℝ))⁻¹ else ((k.1 + 1 : ℕ) : ℝ) ^ (l - 1)) *
      √(‖mulL2CLM ha0 P.φ hφ_cont (H1D.derivL2CLM ha0 hlt r 0 (T_U.2 k).1)‖ ^ 2 +
        ‖mulL2CLM ha0 P.φ hφ_cont (H1D.derivL2CLM ha0 hlt r 0 (T_U.2 k).2)‖ ^ 2)
  have hterm : ∀ k : Fin K,
      ((k.1 + 1 : ℕ) : ℝ) ^ (2 * l) *
        |⟪(opDCLMTorus ha0 ha hP (k.1 + 1) (Nat.succ_pos _) - multOpHA (fun y => |torusU P y|) hU_cont) (e_k k), tA k⟫ +
         ⟪(opKCLMTorus ha0 ha hP (k.1 + 1) (Nat.succ_pos _) - multOpHA (fun y => |torusU P y|) hU_cont) (g_k k), tB k⟫| ≤
      2 * Mφ ^ 2 * (α k * β k) := fun k => by
    set n : ℝ := ((k.1 + 1 : ℕ) : ℝ)
    have hn_pos : 0 < n := by positivity
    have ⟨hD_op, hK_op⟩ := opD_opK_sub_U_opNorm_le ha0 ha hP hMφ hφ_bd (k.1 + 1) (Nat.succ_pos _)
    have hD_le : ‖opDCLMTorus ha0 ha hP (k.1 + 1) (Nat.succ_pos _) - multOpHA (fun y => |torusU P y|) hU_cont‖ ≤ Mφ ^ 2 / n := by
      rw [le_div_iff₀ hn_pos]; linarith
    have hK_le : ‖opKCLMTorus ha0 ha hP (k.1 + 1) (Nat.succ_pos _) - multOpHA (fun y => |torusU P y|) hU_cont‖ ≤ Mφ ^ 2 / n := by
      rw [le_div_iff₀ hn_pos]; linarith
    have h1 : |⟪(opDCLMTorus ha0 ha hP (k.1 + 1) (Nat.succ_pos _) - multOpHA (fun y => |torusU P y|) hU_cont) (e_k k), tA k⟫| ≤
        (Mφ ^ 2 / n) * (2 * (‖mulL2CLM ha0 P.φ hφ_cont (H1D.derivL2CLM ha0 hlt r 0 (U.2 k).1)‖ *
          ‖mulL2CLM ha0 P.φ hφ_cont (H1D.derivL2CLM ha0 hlt r 0 (T_U.2 k).1)‖)) := by
      calc |⟪(opDCLMTorus ha0 ha hP (k.1 + 1) (Nat.succ_pos _) - multOpHA (fun y => |torusU P y|) hU_cont) (e_k k), tA k⟫|
          ≤ ‖(opDCLMTorus ha0 ha hP (k.1 + 1) (Nat.succ_pos _) - multOpHA (fun y => |torusU P y|) hU_cont) (e_k k)‖ * ‖tA k‖ :=
            abs_real_inner_le_norm _ _
        _ ≤ (‖opDCLMTorus ha0 ha hP (k.1 + 1) (Nat.succ_pos _) - multOpHA (fun y => |torusU P y|) hU_cont‖ * ‖e_k k‖) * ‖tA k‖ :=
            mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
        _ ≤ ((Mφ ^ 2 / n) * (√2 * ‖mulL2CLM ha0 P.φ hφ_cont (H1D.derivL2CLM ha0 hlt r 0 (U.2 k).1)‖)) *
              (√2 * ‖mulL2CLM ha0 P.φ hφ_cont (H1D.derivL2CLM ha0 hlt r 0 (T_U.2 k).1)‖) := by
            refine mul_le_mul (mul_le_mul hD_le (hR_le _) (norm_nonneg _) (by positivity)) (hR_le _) (norm_nonneg _) (by positivity)
        _ = (Mφ ^ 2 / n) * ((√2 * √2) * (‖mulL2CLM ha0 P.φ hφ_cont (H1D.derivL2CLM ha0 hlt r 0 (U.2 k).1)‖ *
              ‖mulL2CLM ha0 P.φ hφ_cont (H1D.derivL2CLM ha0 hlt r 0 (T_U.2 k).1)‖)) := by ring
        _ = _ := by rw [Real.mul_self_sqrt two_pos.le]
    have h2 : |⟪(opKCLMTorus ha0 ha hP (k.1 + 1) (Nat.succ_pos _) - multOpHA (fun y => |torusU P y|) hU_cont) (g_k k), tB k⟫| ≤
        (Mφ ^ 2 / n) * (2 * (‖mulL2CLM ha0 P.φ hφ_cont (H1D.derivL2CLM ha0 hlt r 0 (U.2 k).2)‖ *
          ‖mulL2CLM ha0 P.φ hφ_cont (H1D.derivL2CLM ha0 hlt r 0 (T_U.2 k).2)‖)) := by
      calc |⟪(opKCLMTorus ha0 ha hP (k.1 + 1) (Nat.succ_pos _) - multOpHA (fun y => |torusU P y|) hU_cont) (g_k k), tB k⟫|
          ≤ ‖(opKCLMTorus ha0 ha hP (k.1 + 1) (Nat.succ_pos _) - multOpHA (fun y => |torusU P y|) hU_cont) (g_k k)‖ * ‖tB k‖ :=
            abs_real_inner_le_norm _ _
        _ ≤ (‖opKCLMTorus ha0 ha hP (k.1 + 1) (Nat.succ_pos _) - multOpHA (fun y => |torusU P y|) hU_cont‖ * ‖g_k k‖) * ‖tB k‖ :=
            mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
        _ ≤ ((Mφ ^ 2 / n) * (√2 * ‖mulL2CLM ha0 P.φ hφ_cont (H1D.derivL2CLM ha0 hlt r 0 (U.2 k).2)‖)) *
              (√2 * ‖mulL2CLM ha0 P.φ hφ_cont (H1D.derivL2CLM ha0 hlt r 0 (T_U.2 k).2)‖) := by
            refine mul_le_mul (mul_le_mul hK_le (hR_le _) (norm_nonneg _) (by positivity)) (hR_le _) (norm_nonneg _) (by positivity)
        _ = (Mφ ^ 2 / n) * ((√2 * √2) * (‖mulL2CLM ha0 P.φ hφ_cont (H1D.derivL2CLM ha0 hlt r 0 (U.2 k).2)‖ *
              ‖mulL2CLM ha0 P.φ hφ_cont (H1D.derivL2CLM ha0 hlt r 0 (T_U.2 k).2)‖)) := by ring
        _ = _ := by rw [Real.mul_self_sqrt two_pos.le]
    have hcs2 : ∀ x₁ x₂ y₁ y₂ : ℝ, 0 ≤ x₁ → 0 ≤ x₂ → 0 ≤ y₁ → 0 ≤ y₂ →
        x₁ * y₁ + x₂ * y₂ ≤ √(x₁ ^ 2 + x₂ ^ 2) * √(y₁ ^ 2 + y₂ ^ 2) := fun x₁ x₂ y₁ y₂ hx₁ hx₂ hy₁ hy₂ => by
      rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_sq (add_nonneg (mul_nonneg hx₁ hy₁) (mul_nonneg hx₂ hy₂))]
      exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (x₁ * y₂ - x₂ * y₁)])
    have hpow_eq : n ^ (2 * l) * (1 / n) = n ^ l * (if l = 0 then n⁻¹ else n ^ (l - 1)) := by
      by_cases hl0 : l = 0
      · subst hl0; simp
      · simp only [hl0, ↓reduceIte]
        have hl1 : 2 * l = l + (l - 1) + 1 := by omega
        rw [hl1, pow_succ, pow_add]; field_simp [hn_pos.ne']
    calc n ^ (2 * l) * |⟪(opDCLMTorus ha0 ha hP (k.1 + 1) (Nat.succ_pos _) - multOpHA (fun y => |torusU P y|) hU_cont) (e_k k), tA k⟫ +
            ⟪(opKCLMTorus ha0 ha hP (k.1 + 1) (Nat.succ_pos _) - multOpHA (fun y => |torusU P y|) hU_cont) (g_k k), tB k⟫|
        ≤ n ^ (2 * l) * ((Mφ ^ 2 / n) * (2 * (‖mulL2CLM ha0 P.φ hφ_cont (H1D.derivL2CLM ha0 hlt r 0 (U.2 k).1)‖ *
              ‖mulL2CLM ha0 P.φ hφ_cont (H1D.derivL2CLM ha0 hlt r 0 (T_U.2 k).1)‖ +
            ‖mulL2CLM ha0 P.φ hφ_cont (H1D.derivL2CLM ha0 hlt r 0 (U.2 k).2)‖ *
              ‖mulL2CLM ha0 P.φ hφ_cont (H1D.derivL2CLM ha0 hlt r 0 (T_U.2 k).2)‖))) := by
          refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_) (by positivity)
          linarith [h1, h2]
      _ ≤ n ^ (2 * l) * ((Mφ ^ 2 / n) * (2 * (√(‖mulL2CLM ha0 P.φ hφ_cont (H1D.derivL2CLM ha0 hlt r 0 (U.2 k).1)‖ ^ 2 +
              ‖mulL2CLM ha0 P.φ hφ_cont (H1D.derivL2CLM ha0 hlt r 0 (U.2 k).2)‖ ^ 2) *
            √(‖mulL2CLM ha0 P.φ hφ_cont (H1D.derivL2CLM ha0 hlt r 0 (T_U.2 k).1)‖ ^ 2 +
              ‖mulL2CLM ha0 P.φ hφ_cont (H1D.derivL2CLM ha0 hlt r 0 (T_U.2 k).2)‖ ^ 2)))) := by
          gcongr; exact hcs2 _ _ _ _ (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
      _ = 2 * Mφ ^ 2 * (n ^ (2 * l) * (1 / n)) *
            (√(‖mulL2CLM ha0 P.φ hφ_cont (H1D.derivL2CLM ha0 hlt r 0 (U.2 k).1)‖ ^ 2 +
              ‖mulL2CLM ha0 P.φ hφ_cont (H1D.derivL2CLM ha0 hlt r 0 (U.2 k).2)‖ ^ 2) *
            √(‖mulL2CLM ha0 P.φ hφ_cont (H1D.derivL2CLM ha0 hlt r 0 (T_U.2 k).1)‖ ^ 2 +
              ‖mulL2CLM ha0 P.φ hφ_cont (H1D.derivL2CLM ha0 hlt r 0 (T_U.2 k).2)‖ ^ 2)) := by ring
      _ = 2 * Mφ ^ 2 * (α k * β k) := by rw [hpow_eq]; dsimp only [α, β]; ring
  have hcs_fin : ∑ k : Fin K, α k * β k ≤ √(∑ k : Fin K, α k ^ 2) * √(∑ k : Fin K, β k ^ 2) := by
    rw [← Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _),
      ← Real.sqrt_sq (Finset.sum_nonneg fun k _ => mul_nonneg (by dsimp only [α]; positivity) (by dsimp only [β]; split_ifs <;> positivity))]
    exact Real.sqrt_le_sqrt (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ α β)
  have hα_sq : ∑ k : Fin K, α k ^ 2 = ∑ k : Fin K, ((k.1 + 1 : ℕ) : ℝ) ^ (2 * l) *
      (‖mulL2CLM ha0 P.φ hφ_cont (H1D.derivL2CLM ha0 hlt r 0 (U.2 k).1)‖ ^ 2 +
       ‖mulL2CLM ha0 P.φ hφ_cont (H1D.derivL2CLM ha0 hlt r 0 (U.2 k).2)‖ ^ 2) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp only [α]; rw [mul_pow, Real.sq_sqrt (by positivity), ← pow_mul, mul_comm l 2]
  have hβ_sq : ∑ k : Fin K, β k ^ 2 = ∑ k : Fin K,
      (if l = 0 then (((k.1 + 1 : ℕ) : ℝ) ^ 2)⁻¹ else ((k.1 + 1 : ℕ) : ℝ) ^ (2 * (l - 1))) *
      (‖mulL2CLM ha0 P.φ hφ_cont (H1D.derivL2CLM ha0 hlt r 0 (T_U.2 k).1)‖ ^ 2 +
       ‖mulL2CLM ha0 P.φ hφ_cont (H1D.derivL2CLM ha0 hlt r 0 (T_U.2 k).2)‖ ^ 2) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp only [β]; rw [mul_pow, Real.sq_sqrt (by positivity)]
    congr 1; split_ifs
    · rw [inv_pow]
    · rw [← pow_mul, mul_comm (l - 1) 2]
  rw [abs_mul, abs_of_pos pi_pos]
  calc π * |∑ k ∈ S, ((k.1 + 1 : ℕ) : ℝ) ^ (2 * l) *
          (⟪(opDCLMTorus ha0 ha hP (k.1 + 1) (Nat.succ_pos _) - multOpHA (fun y => |torusU P y|) hU_cont) (e_k k), tA k⟫ +
           ⟪(opKCLMTorus ha0 ha hP (k.1 + 1) (Nat.succ_pos _) - multOpHA (fun y => |torusU P y|) hU_cont) (g_k k), tB k⟫)|
      ≤ π * ∑ k ∈ S, ((k.1 + 1 : ℕ) : ℝ) ^ (2 * l) *
          |⟪(opDCLMTorus ha0 ha hP (k.1 + 1) (Nat.succ_pos _) - multOpHA (fun y => |torusU P y|) hU_cont) (e_k k), tA k⟫ +
           ⟪(opKCLMTorus ha0 ha hP (k.1 + 1) (Nat.succ_pos _) - multOpHA (fun y => |torusU P y|) hU_cont) (g_k k), tB k⟫| := by
        refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)) pi_pos.le
        rw [abs_mul, abs_of_nonneg (by positivity)]
    _ ≤ π * ∑ k : Fin K, ((k.1 + 1 : ℕ) : ℝ) ^ (2 * l) *
          |⟪(opDCLMTorus ha0 ha hP (k.1 + 1) (Nat.succ_pos _) - multOpHA (fun y => |torusU P y|) hU_cont) (e_k k), tA k⟫ +
           ⟪(opKCLMTorus ha0 ha hP (k.1 + 1) (Nat.succ_pos _) - multOpHA (fun y => |torusU P y|) hU_cont) (g_k k), tB k⟫| :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun _ _ _ => by positivity) pi_pos.le
    _ ≤ π * ∑ k : Fin K, (2 * Mφ ^ 2 * (α k * β k)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => hterm k) pi_pos.le
    _ = 2 * Mφ ^ 2 * (π * ∑ k : Fin K, α k * β k) := by rw [← Finset.mul_sum]; ring
    _ ≤ 2 * Mφ ^ 2 * (π * (√(∑ k : Fin K, α k ^ 2) * √(∑ k : Fin K, β k ^ 2))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcs_fin pi_pos.le) (by positivity)
    _ = 2 * Mφ ^ 2 * (√(π * ∑ k : Fin K, α k ^ 2) * √(π * ∑ k : Fin K, β k ^ 2)) := by
        rw [Real.sqrt_mul pi_pos.le, Real.sqrt_mul pi_pos.le]
        have hpi : √π * √π = π := Real.mul_self_sqrt pi_pos.le
        calc 2 * Mφ ^ 2 * (π * (√(∑ k : Fin K, α k ^ 2) * √(∑ k : Fin K, β k ^ 2)))
            = 2 * Mφ ^ 2 * ((√π * √π) * (√(∑ k : Fin K, α k ^ 2) * √(∑ k : Fin K, β k ^ 2))) := by rw [hpi]
          _ = 2 * Mφ ^ 2 * (√π * √(∑ k : Fin K, α k ^ 2) * (√π * √(∑ k : Fin K, β k ^ 2))) := by ring
    _ = _ := by rw [hα_sq, hβ_sq]; ring

end SQG.NonlinClose2
