/-
Polarized multilinear velocity estimates in `H^k` (`k ≥ 7`) on the cylinder `ℝ / (2πN)ℤ × E`,
uniform in the period `N ≥ N₀ > 0` and cutoff `d ≥ d₀ = 4 * (hi + 1)` (including `d → ∞`).

Provides:
1. `dxyAux_fin_prod`: factorial-free product rule for `dxyAux i j (∏ r : Fin N, F r)`.
2. Convex-band `C^2` Taylor difference bounds on `rad z < bandRad lo = min (1 / 2) (lo / 2)`.
3. `odd_tail_L2_bound`: core period-uniform `L²(cyl)` bound for singular integral terms
   `∫ z in S, K z * p(a.2 - z.2) * (∏ r, (g r a - g r (a - z))) * (w a - w (a - z))`,
   using `OddSI.conv_oddKernel_L2_cyl`, `OddSI.schur_L1_cyl`, and Fatou's lemma.
-/
import Sqg.Strip.Graphs.OddSI
import Sqg.Strip.Graphs.SmoothVel
import Sqg.Strip.Graphs.CylAlgebra

open Real Set MeasureTheory Filter
open scoped ContDiff Topology ENNReal BigOperators

noncomputable section

namespace SQG.MultiVel

open SQG.Legendre SQG.OddSI SQG.SmoothVel SQG.CylWeak SQG.CylSobolev SQG.CylAlgebra SQG.TailDxT

/-! ### Section 1: Factorial-Free Product Rule `dxyAux_fin_prod` & Convex-Band `C^2` Taylor Expansion -/

/-- Count of occurrences of `r : Fin N` in `σ : Fin i → Fin N`. -/
def countIdx {i N : ℕ} (σ : Fin i → Fin N) (r : Fin N) : ℕ :=
  (Finset.univ.filter fun l : Fin i => σ l = r).card

lemma sum_countIdx {i N : ℕ} (σ : Fin i → Fin N) :
    ∑ r : Fin N, countIdx σ r = i := by
  dsimp only [countIdx]
  rw [← Finset.card_eq_sum_card_fiberwise (f := σ) (s := Finset.univ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  simp

lemma countIdx_le {i N : ℕ} (σ : Fin i → Fin N) (r : Fin N) : countIdx σ r ≤ i := by
  have h1 := Finset.single_le_sum (f := countIdx σ) (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
  rwa [sum_countIdx] at h1

lemma countIdx_zero {N : ℕ} (σ : Fin 0 → Fin N) (r : Fin N) : countIdx σ r = 0 := by
  simp [countIdx]

lemma countIdx_cons {i N : ℕ} (r₀ : Fin N) (σ : Fin i → Fin N) (r : Fin N) :
    countIdx (Fin.cons (α := fun _ => Fin N) r₀ σ) r = countIdx σ r + (if r = r₀ then 1 else 0) := by
  dsimp only [countIdx]
  have heq : (Finset.univ.filter fun l : Fin (i + 1) => Fin.cons (α := fun _ => Fin N) r₀ σ l = r) =
      (if r = r₀ then {0} else ∅) ∪
      (Finset.univ.filter fun l : Fin i => σ l = r).map ⟨Fin.succ, Fin.succ_injective i⟩ := by
    ext l
    cases l using Fin.cases with
    | zero =>
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.cons_zero, Finset.mem_union,
        Finset.mem_map, Function.Embedding.coeFn_mk, Fin.succ_ne_zero]
      split_ifs with h
      · subst h; simp
      · simp [Ne.symm h]
    | succ l =>
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.cons_succ, Finset.mem_union,
        Finset.mem_map, Function.Embedding.coeFn_mk, Fin.succ_inj, exists_eq_right]
      split_ifs with h
      · simp [Fin.succ_ne_zero]
      · simp
  rw [heq, Finset.card_union_of_disjoint]
  · rw [Finset.card_map, add_comm]
    split_ifs <;> simp
  · rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_map.1 hx2 with ⟨l, _, rfl⟩
    split_ifs at hx1 with h
    · simp only [Finset.mem_singleton] at hx1
      exact Fin.succ_ne_zero l hx1
    · exact absurd hx1 (Finset.notMem_empty _)

lemma contDiff_finset_prod {ι : Type*} (s : Finset ι) {k : WithTop ℕ∞} {F : ι → ℝ × ℝ → ℝ}
    (hF : ∀ r ∈ s, ContDiff ℝ k (F r)) :
    ContDiff ℝ k (fun p => ∏ r ∈ s, F r p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using contDiff_const
  | insert a s ha ih =>
    have heq : (fun p => ∏ r ∈ insert a s, F r p) = fun p => F a p * ∏ r ∈ s, F r p := by
      ext p; exact Finset.prod_insert ha
    rw [heq]
    exact (hF a (Finset.mem_insert_self a s)).mul (ih fun r hr => hF r (Finset.mem_insert_of_mem hr))

private lemma hasDerivAt_finset_prod {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {f : ι → ℝ → ℝ} {f' : ι → ℝ} {x : ℝ} (hf : ∀ r ∈ s, HasDerivAt (f r) (f' r) x) :
    HasDerivAt (fun y => ∏ r ∈ s, f r y) (∑ r ∈ s, (∏ j ∈ s.erase r, f j x) * f' r) x := by
  induction s using Finset.induction_on with
  | empty => simpa using hasDerivAt_const x (1 : ℝ)
  | insert a s ha ih =>
    have heq : (fun y => ∏ r ∈ insert a s, f r y) = fun y => f a y * ∏ r ∈ s, f r y := by
      ext y; exact Finset.prod_insert ha
    rw [heq]
    have hmul := (hf a (Finset.mem_insert_self a s)).fun_mul (ih fun r hr => hf r (Finset.mem_insert_of_mem hr))
    convert hmul using 1
    rw [Finset.sum_insert ha, Finset.erase_insert ha, mul_comm (f' a), Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun r hr => ?_
    have hne : a ≠ r := fun h => ha (h ▸ hr)
    rw [Finset.erase_insert_of_ne hne, Finset.prod_insert (by simp [ha])]; ring

private lemma prod_le_prod_nonneg {ι : Type*} {s : Finset ι} {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hf_a : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hfg_a : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
    have hprod_nn : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
    exact mul_le_mul hfg_a (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      (fun i hi => hfg i (Finset.mem_insert_of_mem hi))) hprod_nn (hf_a.trans hfg_a)

private lemma inv_rad_pow_mul {r : ℝ} (hr : 0 < r) (t : ℕ) :
    r⁻¹ ^ (t + 2) * r ^ (t + 1) = r⁻¹ := by
  have h1 : r ^ (t + 2) = r ^ (t + 1) * r := pow_succ r (t + 1)
  rw [inv_pow, h1, mul_inv_rev, mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hr.ne'), mul_one]

private lemma inv_rad_pow_mul' {r : ℝ} (hr : 0 < r) (t : ℕ) :
    r⁻¹ ^ (t + 2) * r * r ^ t = r⁻¹ := by
  rw [mul_assoc, ← pow_succ']; exact inv_rad_pow_mul hr t

private lemma inv_rad_pow_mul'' {r : ℝ} (hr : 0 < r) (t : ℕ) :
    r⁻¹ ^ (t + 2) * r ^ t * r = r⁻¹ := by
  rw [mul_assoc, ← pow_succ]; exact inv_rad_pow_mul hr t

/-- Factorial-free 2D product rule for `dxyAux i j (∏ r : Fin N, F r)`. -/
lemma dxyAux_fin_prod {i j N : ℕ} {F : Fin N → ℝ × ℝ → ℝ}
    (hF : ∀ r : Fin N, ContDiff ℝ (i + j : ℕ) (F r)) (a : ℝ × ℝ) :
    dxyAux i j (fun p => ∏ r : Fin N, F r p) a =
      ∑ σ : Fin i → Fin N, ∑ τ : Fin j → Fin N,
        ∏ r : Fin N, dxyAux (countIdx σ r) (countIdx τ r) (F r) a := by
  have hdxy_cd : ∀ {r' : Fin N} {a' b' c : ℕ}, ContDiff ℝ (a' + b' + c : ℕ) (F r') →
      ContDiff ℝ (c : ℕ) (dxyAux a' b' (F r')) := by
    intro r' a' b' c h
    let e : Fin (a' + b') → ℝ × ℝ := fun l => if (l : ℕ) < a' then (1, 0) else (0, 1)
    have hfd : ContDiff ℝ (c : ℕ) (iteratedFDeriv ℝ (a' + b') (F r')) :=
      contDiff_iff_contDiffAt.2 fun p =>
        (contDiff_iff_contDiffAt.1 h p).iteratedFDeriv_right (m := (c : ℕ)) (i := a' + b') (by norm_cast; omega)
    exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin (a' + b') => ℝ × ℝ) ℝ e).contDiff.comp hfd
  induction i generalizing j a with
  | zero =>
    induction j generalizing a with
    | zero =>
      simp only [dxyAux_zero_zero, Fintype.sum_unique, countIdx_zero]
    | succ j ihj =>
      have hcd : ContDiff ℝ (0 + (j + 1) : ℕ) (fun p => ∏ r : Fin N, F r p) :=
        contDiff_finset_prod Finset.univ fun r _ => hF r
      rw [dxyAux_succ_y (by simpa using hcd) a]
      have hcongr : (fun y : ℝ => dxyAux 0 j (fun p => ∏ r : Fin N, F r p) (a.1, y)) =
          fun y => ∑ σ : Fin 0 → Fin N, ∑ τ : Fin j → Fin N,
            ∏ r : Fin N, dxyAux (countIdx σ r) (countIdx τ r) (F r) (a.1, y) :=
        funext fun y => ihj (fun r => (hF r).of_le (Nat.cast_le.2 (by omega))) (a.1, y)
      rw [hcongr]
      have hdy : ∀ (r : Fin N) (b' : ℕ), b' ≤ j →
          HasDerivAt (fun y => dxyAux 0 b' (F r) (a.1, y)) (dxyAux 0 (b' + 1) (F r) a) a.2 := by
        intro r b' hb'
        have h1 : ContDiff ℝ (1 : ℕ) (dxyAux 0 b' (F r)) :=
          hdxy_cd ((hF r).of_le (Nat.cast_le.2 (by omega)))
        have h2 : HasDerivAt (fun y => dxyAux 0 b' (F r) (a.1, y)) (fderiv ℝ (dxyAux 0 b' (F r)) a (0, 1)) a.2 := by
          simpa [Function.comp_def] using (h1.differentiable (by simp) a).hasFDerivAt.comp_hasDerivAt a.2
            ((hasDerivAt_const a.2 a.1).prodMk (hasDerivAt_id' a.2))
        have h3 := dxyAux_succ_y (i := 0) (j := b') ((hF r).of_le (Nat.cast_le.2 (by omega))) a
        rw [h2.deriv] at h3; rw [h3]; exact h2
      have hderiv_tot : HasDerivAt
          (fun y => ∑ σ : Fin 0 → Fin N, ∑ τ : Fin j → Fin N,
            ∏ r : Fin N, dxyAux (countIdx σ r) (countIdx τ r) (F r) (a.1, y))
          (∑ σ : Fin 0 → Fin N, ∑ τ : Fin j → Fin N, ∑ r₀ : Fin N,
            ∏ r : Fin N, dxyAux (countIdx σ r) (countIdx (Fin.cons (α := fun _ => Fin N) r₀ τ) r) (F r) a) a.2 := by
        refine HasDerivAt.fun_sum fun σ _ => HasDerivAt.fun_sum fun τ _ => ?_
        have hprod_d := hasDerivAt_finset_prod (Finset.univ : Finset (Fin N))
          (f := fun r y => dxyAux (countIdx σ r) (countIdx τ r) (F r) (a.1, y))
          (f' := fun r => dxyAux (countIdx σ r) (countIdx τ r + 1) (F r) a) (x := a.2)
          fun r _ => by rw [countIdx_zero]; exact hdy r (countIdx τ r) (countIdx_le τ r)
        convert hprod_d using 1
        refine Finset.sum_congr rfl fun r₀ _ => ?_
        have hprod_eq : (∏ r ∈ Finset.univ.erase r₀, dxyAux (countIdx σ r) (countIdx τ r) (F r) a) *
            dxyAux (countIdx σ r₀) (countIdx τ r₀ + 1) (F r₀) a =
            ∏ r : Fin N, dxyAux (countIdx σ r) (countIdx (Fin.cons (α := fun _ => Fin N) r₀ τ) r) (F r) a := by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r₀), mul_comm]
          congr 1
          · rw [countIdx_cons]; simp
          · refine Finset.prod_congr rfl fun r hr => ?_
            have hne : r ≠ r₀ := (Finset.mem_erase.1 hr).1
            rw [countIdx_cons]; simp [hne]
        exact hprod_eq.symm
      rw [hderiv_tot.deriv]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [← Fintype.sum_prod_type']
      let e : (Fin j → Fin N) × Fin N ≃ (Fin (j + 1) → Fin N) :=
        { toFun := fun p => Fin.cons (α := fun _ => Fin N) p.2 p.1
          invFun := fun τ' => (Fin.tail τ', τ' 0)
          left_inv := fun ⟨τ, r₀⟩ => by ext <;> simp [Fin.tail]
          right_inv := fun τ' => by ext l; cases l using Fin.cases <;> simp [Fin.tail] }
      exact Fintype.sum_equiv e _ _ (fun _ => rfl)
  | succ i ihi =>
    have hcd : ContDiff ℝ (i + j + 1 : ℕ) (fun p => ∏ r : Fin N, F r p) :=
      contDiff_finset_prod Finset.univ fun r _ => (hF r).of_le (Nat.cast_le.2 (by omega))
    rw [dxyAux_succ_left hcd a]
    have hcongr : (fun x : ℝ => dxyAux i j (fun p => ∏ r : Fin N, F r p) (x, a.2)) =
        fun x => ∑ σ : Fin i → Fin N, ∑ τ : Fin j → Fin N,
          ∏ r : Fin N, dxyAux (countIdx σ r) (countIdx τ r) (F r) (x, a.2) :=
      funext fun x => ihi (fun r => (hF r).of_le (Nat.cast_le.2 (by omega))) (x, a.2)
    rw [hcongr]
    have hdx : ∀ (r : Fin N) (a' b' : ℕ), a' + b' ≤ i + j →
        HasDerivAt (fun x => dxyAux a' b' (F r) (x, a.2)) (dxyAux (a' + 1) b' (F r) a) a.1 := by
      intro r a' b' hab'
      have h1 : ContDiff ℝ (1 : ℕ) (dxyAux a' b' (F r)) :=
        hdxy_cd ((hF r).of_le (Nat.cast_le.2 (by omega)))
      have h2 : HasDerivAt (fun x => dxyAux a' b' (F r) (x, a.2)) (fderiv ℝ (dxyAux a' b' (F r)) a (1, 0)) a.1 := by
        simpa [Function.comp_def] using (h1.differentiable (by simp) a).hasFDerivAt.comp_hasDerivAt a.1
          ((hasDerivAt_id' a.1).prodMk (hasDerivAt_const a.1 a.2))
      have h3 := dxyAux_succ_left (i := a') (j := b') ((hF r).of_le (Nat.cast_le.2 (by omega))) a
      rw [h2.deriv] at h3; rw [h3]; exact h2
    have hderiv_tot : HasDerivAt
        (fun x => ∑ σ : Fin i → Fin N, ∑ τ : Fin j → Fin N,
          ∏ r : Fin N, dxyAux (countIdx σ r) (countIdx τ r) (F r) (x, a.2))
        (∑ σ : Fin i → Fin N, ∑ τ : Fin j → Fin N, ∑ r₀ : Fin N,
          ∏ r : Fin N, dxyAux (countIdx (Fin.cons (α := fun _ => Fin N) r₀ σ) r) (countIdx τ r) (F r) a) a.1 := by
      refine HasDerivAt.fun_sum fun σ _ => HasDerivAt.fun_sum fun τ _ => ?_
      have hprod_d := hasDerivAt_finset_prod (Finset.univ : Finset (Fin N))
        (f := fun r x => dxyAux (countIdx σ r) (countIdx τ r) (F r) (x, a.2))
        (f' := fun r => dxyAux (countIdx σ r + 1) (countIdx τ r) (F r) a) (x := a.1)
        fun r _ => hdx r (countIdx σ r) (countIdx τ r) (add_le_add (countIdx_le σ r) (countIdx_le τ r))
      convert hprod_d using 1
      refine Finset.sum_congr rfl fun r₀ _ => ?_
      have hprod_eq : (∏ r ∈ Finset.univ.erase r₀, dxyAux (countIdx σ r) (countIdx τ r) (F r) a) *
          dxyAux (countIdx σ r₀ + 1) (countIdx τ r₀) (F r₀) a =
          ∏ r : Fin N, dxyAux (countIdx (Fin.cons (α := fun _ => Fin N) r₀ σ) r) (countIdx τ r) (F r) a := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r₀), mul_comm]
        congr 1
        · rw [countIdx_cons]; simp
        · refine Finset.prod_congr rfl fun r hr => ?_
          have hne : r ≠ r₀ := (Finset.mem_erase.1 hr).1
          rw [countIdx_cons]; simp [hne]
      exact hprod_eq.symm
    rw [hderiv_tot.deriv]
    calc ∑ σ : Fin i → Fin N, ∑ τ : Fin j → Fin N, ∑ r₀ : Fin N,
            ∏ r : Fin N, dxyAux (countIdx (Fin.cons (α := fun _ => Fin N) r₀ σ) r) (countIdx τ r) (F r) a
        = ∑ σ : Fin i → Fin N, ∑ r₀ : Fin N, ∑ τ : Fin j → Fin N,
            ∏ r : Fin N, dxyAux (countIdx (Fin.cons (α := fun _ => Fin N) r₀ σ) r) (countIdx τ r) (F r) a :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ p : (Fin i → Fin N) × Fin N, ∑ τ : Fin j → Fin N,
            ∏ r : Fin N, dxyAux (countIdx (Fin.cons (α := fun _ => Fin N) p.2 p.1) r) (countIdx τ r) (F r) a :=
          (Fintype.sum_prod_type' _).symm
      _ = ∑ σ' : Fin (i + 1) → Fin N, ∑ τ : Fin j → Fin N,
            ∏ r : Fin N, dxyAux (countIdx σ' r) (countIdx τ r) (F r) a := by
          let e : (Fin i → Fin N) × Fin N ≃ (Fin (i + 1) → Fin N) :=
            { toFun := fun p => Fin.cons (α := fun _ => Fin N) p.2 p.1
              invFun := fun σ' => (Fin.tail σ', σ' 0)
              left_inv := fun ⟨σ, r₀⟩ => by ext <;> simp [Fin.tail]
              right_inv := fun σ' => by ext l; cases l using Fin.cases <;> simp [Fin.tail] }
          exact Fintype.sum_equiv e _ _ (fun _ => rfl)

/-- Convex-band radius `r₀ = min (1 / 2) (lo / 2)`: whenever `a.2 ∈ cylE lo hi`, `a.2 - z.2 ∈ cylE lo hi`,
and `rad z < r₀`, the entire segment `t ↦ a - t • z` (`t ∈ [0, 1]`) stays inside `univ ×ˢ cylE lo hi`! -/
def bandRad (lo : ℝ) : ℝ := min (1 / 2) (lo / 2)

lemma bandRad_pos {lo : ℝ} (hlo : 0 < lo) : 0 < bandRad lo :=
  lt_min (by norm_num) (by linarith)

lemma bandRad_lt_one {lo : ℝ} : bandRad lo < 1 :=
  lt_of_le_of_lt (min_le_left _ _) (by norm_num)

lemma same_band_seg_mem {lo hi : ℝ} (hlo : 0 < lo) {a z : ℝ × ℝ}
    (ha : a.2 ∈ cylE lo hi) (haz : a.2 - z.2 ∈ cylE lo hi) (hz : rad z < bandRad lo)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    a - t • z ∈ (univ : Set ℝ) ×ˢ cylE lo hi := by
  refine ⟨trivial, ?_⟩
  have hz2 : |z.2| < lo / 2 := by
    have h1 : |z.2| ≤ rad z := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg z.1])
    exact lt_of_le_of_lt h1 (lt_of_lt_of_le hz (min_le_right _ _))
  have hz2_lt : -lo / 2 < z.2 ∧ z.2 < lo / 2 := by
    have h := abs_lt.1 hz2; exact ⟨by linarith, h.2⟩
  have heq : (a - t • z).2 = (1 - t) * a.2 + t * (a.2 - z.2) := by simp [Prod.smul_def]; ring
  rw [heq]
  rcases ha with ha_neg | ha_pos
  · rcases haz with haz_neg | haz_pos
    · left; exact ⟨by nlinarith [ha_neg.1, haz_neg.1], by nlinarith [ha_neg.2, haz_neg.2]⟩
    · exfalso; linarith [ha_neg.2, haz_pos.1, hz2_lt.1]
  · rcases haz with haz_neg | haz_pos
    · exfalso; linarith [ha_pos.1, haz_neg.2, hz2_lt.2]
    · right; exact ⟨by nlinarith [ha_pos.1, haz_pos.1], by nlinarith [ha_pos.2, haz_pos.2]⟩

/-- First-order and second-order Taylor bounds for `g a - g (a - z)` on a convex band `rad z < bandRad lo`. -/
lemma diff_le_and_taylor2_cylE {lo hi : ℝ} (hlo : 0 < lo) {g : ℝ × ℝ → ℝ} {G : ℝ} (hG : 0 ≤ G)
    (hg_cd : ContDiff ℝ (2 : ℕ) g)
    (hg_bd : ∀ k ≤ 2, ∀ q ∈ (univ : Set ℝ) ×ˢ cylE lo hi, ‖iteratedFDeriv ℝ k g q‖ ≤ G)
    {a z : ℝ × ℝ} (ha : a.2 ∈ cylE lo hi) (haz : a.2 - z.2 ∈ cylE lo hi) (hz : rad z < bandRad lo) :
    |g a - g (a - z)| ≤ 2 * G * rad z ∧
    |g a - g (a - z) - (dxyAux 1 0 g a * z.1 + dxyAux 0 1 g a * z.2)| ≤ 2 * G * rad z ^ 2 := by
  have hz_norm : ‖z‖ ≤ rad z := by
    rw [Prod.norm_def, max_le_iff]
    exact ⟨by rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg z.2]),
           by rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg z.1])⟩
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, a - t • z ∈ (univ : Set ℝ) ×ˢ cylE lo hi := fun t ht =>
    same_band_seg_mem hlo ha haz hz ht.1 ht.2
  let γ : ℝ → ℝ := fun t => g (a - t • z)
  have hγ_cd : ContDiff ℝ (2 : ℕ) γ :=
    hg_cd.comp (contDiff_const.sub (contDiff_id.smul contDiff_const))
  have hdγ : ∀ t : ℝ, HasDerivAt γ (fderiv ℝ g (a - t • z) (-z)) t := fun t => by
    have h1 : HasDerivAt (fun s : ℝ => a - s • z) (-z) t := by
      have ha' := (hasDerivAt_id' t).smul_const z
      simpa using (hasDerivAt_const t a).fun_sub ha'
    simpa [Function.comp_def, γ] using (hg_cd.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t h1
  have hddγ : ∀ t : ℝ, HasDerivAt (deriv γ) (iteratedFDeriv ℝ 2 g (a - t • z) ![(-z), (-z)]) t := fun t => by
    have hdeq : deriv γ = fun s => fderiv ℝ g (a - s • z) (-z) := funext fun s => (hdγ s).deriv
    rw [hdeq]
    have h1 : HasDerivAt (fun s : ℝ => a - s • z) (-z) t := by
      simpa using (hasDerivAt_const t a).fun_sub ((hasDerivAt_id' t).smul_const z)
    have hfd_cd : ContDiff ℝ (1 : ℕ) (fderiv ℝ g) :=
      contDiff_iff_contDiffAt.2 fun p =>
        (contDiff_iff_contDiffAt.1 hg_cd p).fderiv_right (m := (1 : ℕ)) (by norm_cast)
    let ev : ((ℝ × ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (-z)
    have h2 : HasDerivAt (fun s => ev (fderiv ℝ g (a - s • z)))
        (ev (fderiv ℝ (fderiv ℝ g) (a - t • z) (-z))) t := by
      simpa [Function.comp_def] using
        (ev.hasFDerivAt.comp _ (hfd_cd.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt t h1
    have hval : ev (fderiv ℝ (fderiv ℝ g) (a - t • z) (-z)) =
        iteratedFDeriv ℝ 2 g (a - t • z) ![(-z), (-z)] := by
      dsimp only [ev, ContinuousLinearMap.apply_apply]
      rw [iteratedFDeriv_two_apply]; simp
    rwa [hval] at h2
  have h1_bound : |g a - g (a - z)| ≤ 2 * G * rad z := by
    have hftc : γ 1 - γ 0 = ∫ t in (0 : ℝ)..1, deriv γ t :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ => hdγ t |>.congr_deriv (hdγ t).deriv.symm)
        (((contDiff_succ_iff_deriv (n := 1)).1 hγ_cd).2.2.continuous.intervalIntegrable 0 1)).symm
    have heq : g a - g (a - z) = -(γ 1 - γ 0) := by dsimp only [γ]; simp
    rw [heq, abs_neg, hftc, intervalIntegral.integral_of_le zero_le_one]
    have hle : |∫ t in Ioc (0 : ℝ) 1, deriv γ t| ≤ ∫ t in Ioc (0 : ℝ) 1, G * rad z := by
      rw [← Real.norm_eq_abs]
      refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
      refine integral_mono_ae
        ((((contDiff_succ_iff_deriv (n := 1)).1 hγ_cd).2.2.continuous.intervalIntegrable 0 1).1.norm)
        (integrableOn_const (by simp)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      rw [(hdγ t).deriv]
      have hfd1 : ‖fderiv ℝ g (a - t • z) (-z)‖ ≤ ‖fderiv ℝ g (a - t • z)‖ * ‖-z‖ :=
        (fderiv ℝ g (a - t • z)).le_opNorm (-z)
      rw [norm_neg, ← norm_iteratedFDeriv_one (f := g)] at hfd1
      exact hfd1.trans (mul_le_mul (hg_bd 1 (by omega) _ (hseg t ⟨ht.1.le, ht.2⟩)) hz_norm (norm_nonneg _) hG)
    rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioc, sub_zero,
      ENNReal.ofReal_one, ENNReal.toReal_one, one_mul] at hle
    have : 0 ≤ G * rad z := mul_nonneg hG (rad_nonneg z)
    linarith
  have h2_bound : |g a - g (a - z) - (dxyAux 1 0 g a * z.1 + dxyAux 0 1 g a * z.2)| ≤ 2 * G * rad z ^ 2 := by
    have hlin : fderiv ℝ g a z = dxyAux 1 0 g a * z.1 + dxyAux 0 1 g a * z.2 := by
      have hz_eq : z = z.1 • ((1 : ℝ), (0 : ℝ)) + z.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
      have hx : fderiv ℝ g a (1, 0) = dxyAux 1 0 g a := by
        have h1 := dxyAux_succ_left (i := 0) (j := 0) (hg_cd.of_le (by norm_cast)) a
        simp only [dxyAux_zero_zero] at h1
        have h2 : HasDerivAt (fun x => g (x, a.2)) (fderiv ℝ g a (1, 0)) a.1 := by
          simpa [Function.comp_def] using (hg_cd.differentiable (by simp) a).hasFDerivAt.comp_hasDerivAt a.1
            ((hasDerivAt_id' a.1).prodMk (hasDerivAt_const a.1 a.2))
        rw [h1, h2.deriv]
      have hy : fderiv ℝ g a (0, 1) = dxyAux 0 1 g a := by
        have h1 := dxyAux_succ_y (i := 0) (j := 0) (hg_cd.of_le (by norm_cast)) a
        simp only [dxyAux_zero_zero] at h1
        have h2 : HasDerivAt (fun y => g (a.1, y)) (fderiv ℝ g a (0, 1)) a.2 := by
          simpa [Function.comp_def] using (hg_cd.differentiable (by simp) a).hasFDerivAt.comp_hasDerivAt a.2
            ((hasDerivAt_const a.2 a.1).prodMk (hasDerivAt_id' a.2))
        rw [h1, h2.deriv]
      conv_lhs => rw [hz_eq]
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hx, hy]; ring
    have hdγ0 : deriv γ 0 = -(dxyAux 1 0 g a * z.1 + dxyAux 0 1 g a * z.2) := by
      rw [(hdγ 0).deriv, zero_smul, sub_zero, map_neg, hlin]
    let F : ℝ → ℝ := fun t => (1 - t) * deriv γ t + γ t
    have hγ1_cd : ContDiff ℝ (1 : ℕ) (deriv γ) := ((contDiff_succ_iff_deriv (n := 1)).1 hγ_cd).2.2
    have hγ2_cont : Continuous (deriv (deriv γ)) := ((contDiff_succ_iff_deriv (n := 0)).1 hγ1_cd).2.2.continuous
    have hF_d : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt F ((1 - t) * deriv (deriv γ) t) t := fun t _ => by
      have h1 : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := by
        simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id' t)
      have h2 : HasDerivAt (deriv γ) (deriv (deriv γ) t) t := (hγ1_cd.differentiable (by simp) t).hasDerivAt
      have h3 : HasDerivAt γ (deriv γ t) t := (hγ_cd.differentiable (by simp) t).hasDerivAt
      convert (h1.fun_mul h2).fun_add h3 using 1; ring
    have htay : γ 1 - γ 0 - deriv γ 0 = ∫ t in (0 : ℝ)..1, (1 - t) * deriv (deriv γ) t := by
      have hr := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_d
        (((continuous_const.sub continuous_id).mul hγ2_cont).intervalIntegrable 0 1)
      rw [hr]; dsimp only [F]; ring
    have heq : g a - g (a - z) - (dxyAux 1 0 g a * z.1 + dxyAux 0 1 g a * z.2) = -(γ 1 - γ 0 - deriv γ 0) := by
      rw [hdγ0]; dsimp only [γ]; simp; ring
    rw [heq, abs_neg, htay, intervalIntegral.integral_of_le zero_le_one]
    have hle : |∫ t in Ioc (0 : ℝ) 1, (1 - t) * deriv (deriv γ) t| ≤ ∫ t in Ioc (0 : ℝ) 1, G * rad z ^ 2 := by
      rw [← Real.norm_eq_abs]
      refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
      refine integral_mono_ae
        ((((continuous_const.sub continuous_id).mul hγ2_cont).intervalIntegrable 0 1).1.norm)
        (integrableOn_const (by simp)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      rw [(hddγ t).deriv, Real.norm_eq_abs, abs_mul, abs_of_nonneg (sub_nonneg.2 ht.2)]
      have h2 := (iteratedFDeriv ℝ 2 g (a - t • z)).le_opNorm ![(-z), (-z)]
      have hprod : ∏ l : Fin 2, ‖(![(-z), (-z)] : Fin 2 → ℝ × ℝ) l‖ = ‖z‖ ^ 2 := by
        rw [Fin.prod_univ_two]; simp [sq]
      rw [hprod] at h2
      have h2' : |iteratedFDeriv ℝ 2 g (a - t • z) ![(-z), (-z)]| ≤ G * rad z ^ 2 := by
        rw [← Real.norm_eq_abs]
        exact h2.trans (mul_le_mul (hg_bd 2 le_rfl _ (hseg t ⟨ht.1.le, ht.2⟩))
          (pow_le_pow_left₀ (norm_nonneg _) hz_norm 2) (sq_nonneg _) hG)
      calc (1 - t) * |iteratedFDeriv ℝ 2 g (a - t • z) ![(-z), (-z)]|
          ≤ 1 * (G * rad z ^ 2) := mul_le_mul (by linarith [ht.1]) h2' (abs_nonneg _) zero_le_one
        _ = G * rad z ^ 2 := one_mul _
    rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioc, sub_zero,
      ENNReal.ofReal_one, ENNReal.toReal_one, one_mul] at hle
    have : 0 ≤ G * rad z ^ 2 := mul_nonneg hG (sq_nonneg _)
    linarith
  exact ⟨h1_bound, h2_bound⟩

/-- Exact Taylor expansion of `∏ r : Fin t, (g r a - g r (a - z))` into `2^t` monomials plus
an `O(rad z ^ (t + 1))` remainder on `rad z < bandRad lo`. -/
lemma prod_diff_taylor_cylE {lo hi : ℝ} (hlo : 0 < lo) (t : ℕ)
    {g : Fin t → ℝ × ℝ → ℝ} {G : Fin t → ℝ} (hG : ∀ r, 0 ≤ G r)
    (hg_cd : ∀ r, ContDiff ℝ (2 : ℕ) (g r))
    (hg_bd : ∀ r, ∀ k ≤ 2, ∀ q ∈ (univ : Set ℝ) ×ˢ cylE lo hi, ‖iteratedFDeriv ℝ k (g r) q‖ ≤ G r)
    {a z : ℝ × ℝ} (ha : a.2 ∈ cylE lo hi) (haz : a.2 - z.2 ∈ cylE lo hi) (hz : rad z < bandRad lo) :
    |((∏ r : Fin t, (g r a - g r (a - z))) -
        ∑ b : Fin t → Bool, (∏ r : Fin t, if b r then dxyAux 0 1 (g r) a else dxyAux 1 0 (g r) a) *
          (∏ r : Fin t, if b r then z.2 else z.1))| ≤
      (t : ℝ) * (2 : ℝ) ^ t * (∏ r : Fin t, G r) * rad z ^ (t + 1) := by
  let A : Fin t → ℝ := fun r => g r a - g r (a - z)
  let L : Fin t → ℝ := fun r => dxyAux 1 0 (g r) a * z.1 + dxyAux 0 1 (g r) a * z.2
  have hL_prod : ∏ r : Fin t, L r =
      ∑ b : Fin t → Bool, (∏ r : Fin t, if b r then dxyAux 0 1 (g r) a else dxyAux 1 0 (g r) a) *
        (∏ r : Fin t, if b r then z.2 else z.1) := by
    have h1 : ∀ r : Fin t, L r = ∑ c : Bool, (if c then dxyAux 0 1 (g r) a else dxyAux 1 0 (g r) a) *
        (if c then z.2 else z.1) := fun r => by simp [L, add_comm]
    simp_rw [h1, Fintype.prod_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.prod_mul_distrib]
  rw [← hL_prod]
  have hA_le : ∀ r : Fin t, |A r| ≤ 2 * G r * rad z := fun r =>
    (diff_le_and_taylor2_cylE hlo (hG r) (hg_cd r) (hg_bd r) ha haz hz).1
  have hAL_le : ∀ r : Fin t, |A r - L r| ≤ 2 * G r * rad z ^ 2 := fun r =>
    (diff_le_and_taylor2_cylE hlo (hG r) (hg_cd r) (hg_bd r) ha haz hz).2
  have hL_le : ∀ r : Fin t, |L r| ≤ 2 * G r * rad z := fun r => by
    have hdxy_le : ∀ (i j : ℕ), i + j = 1 → |dxyAux i j (g r) a| ≤ G r := fun i j hij => by
      dsimp only [dxyAux]; rw [← Real.norm_eq_abs]
      have h1 := (iteratedFDeriv ℝ (i + j) (g r) a).le_opNorm
        (fun l : Fin (i + j) => if (l : ℕ) < i then (1, 0) else (0, 1))
      have hp1 : ∏ l : Fin (i + j), ‖if (l : ℕ) < i then ((1 : ℝ), (0 : ℝ)) else (0, 1)‖ = 1 :=
        Finset.prod_eq_one fun l _ => by split_ifs <;> simp [Prod.norm_def]
      rw [hp1, mul_one] at h1
      exact h1.trans (hg_bd r (i + j) (by omega) a ⟨trivial, ha⟩)
    have hz1 : |z.1| ≤ rad z := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg z.2])
    have hz2 : |z.2| ≤ rad z := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg z.1])
    calc |L r| ≤ |dxyAux 1 0 (g r) a * z.1| + |dxyAux 0 1 (g r) a * z.2| := abs_add_le _ _
      _ = |dxyAux 1 0 (g r) a| * |z.1| + |dxyAux 0 1 (g r) a| * |z.2| := by rw [abs_mul, abs_mul]
      _ ≤ G r * rad z + G r * rad z := add_le_add
          (mul_le_mul (hdxy_le 1 0 rfl) hz1 (abs_nonneg _) (hG r))
          (mul_le_mul (hdxy_le 0 1 rfl) hz2 (abs_nonneg _) (hG r))
      _ = 2 * G r * rad z := by ring
  have htel : ∀ (n : ℕ) (a' l' b' : Fin n → ℝ), (∀ r, 0 ≤ b' r) →
      (∀ r, |a' r| ≤ b' r) → (∀ r, |l' r| ≤ b' r) →
      (∀ r, |a' r - l' r| ≤ b' r * rad z) →
      |(∏ r : Fin n, a' r) - (∏ r : Fin n, l' r)| ≤ (n : ℝ) * (∏ r : Fin n, b' r) * rad z := by
    intro n
    induction n with
    | zero => intro _ _ _ _ _ _ _; simp
    | succ n ihn =>
      intro a' l' b' hb ha' hl' hal'
      rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
      have hsplit : a' 0 * (∏ i : Fin n, a' i.succ) - l' 0 * (∏ i : Fin n, l' i.succ) =
          (a' 0 - l' 0) * (∏ i : Fin n, a' i.succ) + l' 0 * ((∏ i : Fin n, a' i.succ) - (∏ i : Fin n, l' i.succ)) := by ring
      rw [hsplit]
      have hpa : |∏ i : Fin n, a' i.succ| ≤ ∏ i : Fin n, b' i.succ := by
        rw [Finset.abs_prod]
        exact prod_le_prod_nonneg (fun _ _ => abs_nonneg _) (fun i _ => ha' i.succ)
      have hih := ihn (fun i => a' i.succ) (fun i => l' i.succ) (fun i => b' i.succ)
        (fun i => hb i.succ) (fun i => ha' i.succ) (fun i => hl' i.succ) (fun i => hal' i.succ)
      have h1 : |(a' 0 - l' 0) * (∏ i : Fin n, a' i.succ)| ≤ (b' 0 * rad z) * (∏ i : Fin n, b' i.succ) := by
        rw [abs_mul]; exact mul_le_mul (hal' 0) hpa (abs_nonneg _) (mul_nonneg (hb 0) (rad_nonneg z))
      have h2 : |l' 0 * ((∏ i : Fin n, a' i.succ) - (∏ i : Fin n, l' i.succ))| ≤
          b' 0 * ((n : ℝ) * (∏ i : Fin n, b' i.succ) * rad z) := by
        rw [abs_mul]; exact mul_le_mul (hl' 0) hih (abs_nonneg _) (hb 0)
      calc _ ≤ |(a' 0 - l' 0) * (∏ i : Fin n, a' i.succ)| +
            |l' 0 * ((∏ i : Fin n, a' i.succ) - (∏ i : Fin n, l' i.succ))| := abs_add_le _ _
        _ ≤ (b' 0 * rad z) * (∏ i : Fin n, b' i.succ) +
            b' 0 * ((n : ℝ) * (∏ i : Fin n, b' i.succ) * rad z) := add_le_add h1 h2
        _ = ((n + 1 : ℕ) : ℝ) * (∏ r : Fin (n + 1), b' r) * rad z := by
            rw [Fin.prod_univ_succ]; push_cast; ring
  have hres := htel t A L (fun r => 2 * G r * rad z) (fun r => by positivity [hG r, rad_nonneg z])
    hA_le hL_le (fun r => by have := hAL_le r; nlinarith)
  have hprod_b : ∏ r : Fin t, (2 * G r * rad z) = (2 : ℝ) ^ t * (∏ r : Fin t, G r) * rad z ^ t := by
    simp_rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hprod_b] at hres
  calc _ ≤ (t : ℝ) * ((2 : ℝ) ^ t * (∏ r : Fin t, G r) * rad z ^ t) * rad z := hres
    _ = (t : ℝ) * (2 : ℝ) ^ t * (∏ r : Fin t, G r) * rad z ^ (t + 1) := by rw [pow_succ]; ring

/-! ### Section 2: Core Period-Uniform Singular Integral `L²(cyl)` Bound -/

/-- Helper: integrability of `(rad z)⁻¹` on `{z : ℝ × ℝ | rad z < r₀}` (`0 < r₀ ≤ 1`). -/
private lemma integrable_inv_rad_ball {r₀ : ℝ} (_hr₀ : 0 < r₀) (hr₀1 : r₀ ≤ 1) :
    Integrable (fun z : ℝ × ℝ => if rad z < r₀ then (rad z)⁻¹ else 0) volume ∧
    ∫ z : ℝ × ℝ, (if rad z < r₀ then (rad z)⁻¹ else 0) ≤ 2 * π := by
  have h1 := integrable_inv_rad_unitBall
  have hrad_m : Measurable rad :=
    Real.continuous_sqrt.measurable.comp ((measurable_fst.pow_const 2).add (measurable_snd.pow_const 2))
  have hmeas : Measurable (fun z : ℝ × ℝ => if rad z < r₀ then (rad z)⁻¹ else 0) :=
    Measurable.ite (measurableSet_lt hrad_m measurable_const) hrad_m.inv measurable_const
  have hle : ∀ z : ℝ × ℝ, ‖if rad z < r₀ then (rad z)⁻¹ else 0‖ ≤
      if √(z.1 ^ 2 + z.2 ^ 2) ≤ 1 then 1 / √(z.1 ^ 2 + z.2 ^ 2) else 0 := fun z => by
    dsimp only [rad]; rw [Real.norm_eq_abs]
    by_cases hlt' : √(z.1 ^ 2 + z.2 ^ 2) < r₀
    · have hle1 : √(z.1 ^ 2 + z.2 ^ 2) ≤ 1 := (lt_of_lt_of_le hlt' hr₀1).le
      simp only [hlt', hle1, ↓reduceIte, one_div, abs_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)), le_rfl]
    · simp only [hlt', ↓reduceIte, abs_zero]
      split_ifs <;> positivity [Real.sqrt_nonneg (z.1 ^ 2 + z.2 ^ 2)]
  have hint : Integrable (fun z : ℝ × ℝ => if rad z < r₀ then (rad z)⁻¹ else 0) volume :=
    h1.2.2.1.mono' hmeas.aestronglyMeasurable (Eventually.of_forall hle)
  refine ⟨hint, (integral_mono hint h1.2.2.1 fun z => (le_abs_self _).trans (by
    simpa only [Real.norm_eq_abs] using hle z)).trans h1.2.2.2⟩

/-- Helper: `L¹` integrability of the annulus kernel `1_{r₀ ≤ rad z < 1} * (rad z)⁻²` (`0 < r₀ ≤ 1/2`). -/
private lemma integrable_annulus_inv_sq {r₀ : ℝ} (hr₀ : 0 < r₀) (hr₀_half : r₀ ≤ 1 / 2) :
    Integrable (fun z : ℝ × ℝ => if r₀ ≤ rad z ∧ rad z < 1 then (rad z)⁻¹ ^ 2 else 0) volume ∧
    ∫ z : ℝ × ℝ, (if r₀ ≤ rad z ∧ rad z < 1 then (rad z)⁻¹ ^ 2 else 0) ≤ π / r₀ ^ 2 := by
  have h1 := integrable_inv_rad_unitBall
  have hrad_m : Measurable rad :=
    Real.continuous_sqrt.measurable.comp ((measurable_fst.pow_const 2).add (measurable_snd.pow_const 2))
  let K : ℝ × ℝ → ℝ := fun z => if r₀ ≤ rad z ∧ rad z < 1 then (rad z)⁻¹ ^ 2 else 0
  have hKm : Measurable K :=
    Measurable.ite ((measurableSet_le measurable_const hrad_m).inter (measurableSet_lt hrad_m measurable_const))
      (hrad_m.inv.pow_const 2) measurable_const
  have hdom : ∀ z : ℝ × ℝ, K z ≤ (1 / r₀) * (if √(z.1 ^ 2 + z.2 ^ 2) ≤ 1 then 1 / √(z.1 ^ 2 + z.2 ^ 2) else 0) := by
    intro z; dsimp only [K, rad]
    by_cases h : r₀ ≤ √(z.1 ^ 2 + z.2 ^ 2) ∧ √(z.1 ^ 2 + z.2 ^ 2) < 1
    · have hle1 : √(z.1 ^ 2 + z.2 ^ 2) ≤ 1 := h.2.le
      simp only [h, hle1, and_self, ↓reduceIte, one_div]
      rw [sq]
      exact mul_le_mul_of_nonneg_right (inv_anti₀ hr₀ h.1) (inv_nonneg.2 (Real.sqrt_nonneg _))
    · simp only [h, ↓reduceIte]; split_ifs <;> positivity [Real.sqrt_nonneg (z.1 ^ 2 + z.2 ^ 2)]
  have hint : Integrable K volume :=
    (h1.2.2.1.const_mul (1 / r₀)).mono' hKm.aestronglyMeasurable (Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by dsimp only [K]; split_ifs <;> positivity)]
      exact hdom z)
  refine ⟨hint, ?_⟩
  calc ∫ z : ℝ × ℝ, K z
      ≤ ∫ z : ℝ × ℝ, (1 / r₀) * (if √(z.1 ^ 2 + z.2 ^ 2) ≤ 1 then 1 / √(z.1 ^ 2 + z.2 ^ 2) else 0) :=
        integral_mono hint (h1.2.2.1.const_mul _) hdom
    _ = (1 / r₀) * ∫ z : ℝ × ℝ, (if √(z.1 ^ 2 + z.2 ^ 2) ≤ 1 then 1 / √(z.1 ^ 2 + z.2 ^ 2) else 0) :=
        integral_const_mul _ _
    _ ≤ (1 / r₀) * (2 * π) := mul_le_mul_of_nonneg_left h1.2.2.2 (by positivity)
    _ ≤ π / r₀ ^ 2 := by
        rw [one_div_mul_eq_div, div_le_div_iff₀ hr₀ (pow_pos hr₀ 2)]
        have h1' : 2 * r₀ ≤ 1 := by linarith
        have h2' : 2 * r₀ ^ 2 ≤ r₀ := by nlinarith
        nlinarith [pi_pos]

/-- Helper: any continuous `P`-periodic function `w : ℝ × ℝ → ℝ` is bounded on `univ ×ˢ cylE lo hi`. -/
private lemma exists_bound_periodic_cylE {P lo hi : ℝ} (hP : 0 < P) (hlo : 0 < lo) (hlt : lo < hi)
    {w : ℝ × ℝ → ℝ} (hw : Continuous w) (hper : ∀ x y : ℝ, w (x + P, y) = w (x, y)) :
    ∃ Mw ≥ 0, ∀ q ∈ (univ : Set ℝ) ×ˢ cylE lo hi, |w q| ≤ Mw := by
  obtain ⟨M0, hM0⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (s := Icc 0 P ×ˢ Icc (-hi) hi) hw.continuousOn
  refine ⟨max M0 0, le_max_right _ _, fun q hq => ?_⟩
  have hmod := toIocMod_mem_Ioc hP 0 q.1
  have hper_mod : w (toIocMod hP 0 q.1, q.2) = w q := by
    have h1 : ∀ k : ℤ, w (q.1 + (k : ℝ) * P, q.2) = w q := by
      intro k; induction k using Int.induction_on with
      | zero => simp
      | succ n ih =>
        have : q.1 + (((n : ℤ) + 1 : ℤ) : ℝ) * P = (q.1 + ((n : ℤ) : ℝ) * P) + P := by push_cast; ring
        rw [this, hper, ih]
      | pred n ih =>
        have hstep := hper (q.1 + ((-(n : ℤ) - 1 : ℤ) : ℝ) * P) q.2
        have heq : q.1 + ((-(n : ℤ) - 1 : ℤ) : ℝ) * P + P = q.1 + ((-(n : ℤ) : ℤ) : ℝ) * P := by push_cast; ring
        rw [heq] at hstep; rw [← hstep, ih]
    have hd := toIocMod_add_toIocDiv_zsmul hP 0 q.1
    have hq1 : toIocMod hP 0 q.1 = q.1 + (-(toIocDiv hP 0 q.1) : ℤ) * P := by
      simp only [Int.cast_neg, zsmul_eq_mul] at hd ⊢; linarith
    rw [hq1]; exact h1 _
  rw [← hper_mod]
  have hq' : (toIocMod hP 0 q.1, q.2) ∈ Icc 0 P ×ˢ Icc (-hi) hi := by
    refine ⟨⟨hmod.1.le, by simpa using hmod.2⟩, ?_⟩
    rcases hq.2 with h' | h' <;> exact ⟨by linarith [h'.1, hlo, hlt], by linarith [h'.2, hlo, hlt]⟩
  have hm : |w (toIocMod hP 0 q.1, q.2)| ≤ M0 := by simpa [Real.norm_eq_abs] using hM0 _ hq'
  exact hm.trans (le_max_left _ _)

/-- Helper: odd kernel integral over a symmetric annulus `{ε < rad z ∧ rad z < r₀}` is zero! -/
private lemma setIntegral_odd_annulus_eq_zero {ε r₀ : ℝ} {Ω : ℝ × ℝ → ℝ}
    (hodd : ∀ u : ℝ × ℝ, Ω (-u) = -Ω u) :
    ∫ z in {z : ℝ × ℝ | ε < rad z ∧ rad z < r₀}, (rad z)⁻¹ ^ 2 * Ω z = 0 := by
  let A : Set (ℝ × ℝ) := {z | ε < rad z ∧ rad z < r₀}
  have hrad_m : Measurable rad :=
    Real.continuous_sqrt.measurable.comp ((measurable_fst.pow_const 2).add (measurable_snd.pow_const 2))
  have hA_m : MeasurableSet A :=
    (measurableSet_lt measurable_const hrad_m).inter (measurableSet_lt hrad_m measurable_const)
  let f : ℝ × ℝ → ℝ := Set.indicator A (fun z => (rad z)⁻¹ ^ 2 * Ω z)
  have hmp : MeasurePreserving (MeasurableEquiv.neg (ℝ × ℝ)) volume volume :=
    Measure.measurePreserving_neg (volume : Measure (ℝ × ℝ))
  have h1 : ∫ z : ℝ × ℝ, f (-z) = ∫ z : ℝ × ℝ, f z :=
    hmp.integral_comp' (g := f)
  have h2 : (fun z : ℝ × ℝ => f (-z)) = fun z => -f z := by
    ext z; dsimp only [f]
    by_cases hz : z ∈ A
    · have hnz : -z ∈ A := by simpa [A, rad_neg] using hz
      rw [Set.indicator_of_mem hnz, Set.indicator_of_mem hz, rad_neg, hodd z]; ring
    · have hnz : -z ∉ A := by simpa [A, rad_neg] using hz
      rw [Set.indicator_of_notMem hnz, Set.indicator_of_notMem hz, neg_zero]
  rw [h2, integral_neg] at h1
  have h0 : ∫ z : ℝ × ℝ, f z = 0 := by linarith
  rwa [integral_indicator hA_m] at h0

/-- Helper 1 for `odd_tail_L2_bound`: pointwise `ε → 0⁺` convergence of the truncated integral `Fn a → F a`. -/
private lemma odd_tail_tendsto {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi)
    {t : ℕ} {K Φ : ℝ × ℝ → ℝ} {M_K : ℝ} (hMK : 0 ≤ M_K)
    (hK_m : Measurable K) (hΦ_bd : ∀ u : ℝ × ℝ, |Φ u| ≤ M_K)
    (hK_near : ∀ z : ℝ × ℝ, 0 < rad z → rad z < bandRad lo → K z = (rad z)⁻¹ ^ (t + 2) * Φ z)
    (hK_far_int : IntegrableOn K (((univ : Set ℝ) ×ˢ Icc (-(2 * hi)) (2 * hi)) ∩ {z | bandRad lo ≤ rad z}) volume)
    {p : ℝ → ℝ} {Mp : ℝ} (hMp : 0 ≤ Mp) (hp_cd : ContDiff ℝ (1 : ℕ) p)
    (hp_zero : ∀ y, |y| ∉ Ioo lo hi → p y = 0) (hp_bd : ∀ y, |p y| ≤ Mp)
    {g : Fin t → ℝ × ℝ → ℝ} {G : Fin t → ℝ} (hG : ∀ r, 0 ≤ G r)
    (hg_cd : ∀ r, ContDiff ℝ (2 : ℕ) (g r))
    (hg_bd : ∀ r, ∀ k ≤ 2, ∀ q ∈ (univ : Set ℝ) ×ˢ cylE lo hi, ‖iteratedFDeriv ℝ k (g r) q‖ ≤ G r)
    {P : ℝ} (hP : 0 < P) {w : ℝ × ℝ → ℝ} (hw_cd : ContDiff ℝ (1 : ℕ) w)
    (hw_per : ∀ x y : ℝ, w (x + P, y) = w (x, y))
    {a : ℝ × ℝ} (ha : a ∈ (univ : Set ℝ) ×ˢ cylE lo hi) :
    let r₀ := bandRad lo
    let S := (univ : Set ℝ) ×ˢ Icc (-(2 * hi)) (2 * hi)
    let h_intg : (ℝ × ℝ) → ℝ := fun z =>
      K z * p (a.2 - z.2) * (∏ r : Fin t, (g r a - g r (a - z))) * (w a - w (a - z))
    Tendsto (fun n : ℕ => ∫ z in S ∩ {z | r₀ / ((n : ℝ) + 2) < rad z}, h_intg z) atTop (𝓝 (∫ z in S, h_intg z)) := by
  intro r₀ S h_intg
  have hr₀_pos : 0 < r₀ := bandRad_pos hlo
  have hr₀_lt1 : r₀ < 1 := bandRad_lt_one
  have hrad_m : Measurable rad :=
    Real.continuous_sqrt.measurable.comp ((measurable_fst.pow_const 2).add (measurable_snd.pow_const 2))
  let E : Set ℝ := cylE lo hi
  have hp_zero_E : ∀ y : ℝ, y ∉ E → p y = 0 := fun y hy => hp_zero y fun hIoo => by
    apply hy; rcases le_or_gt 0 y with hy0 | hy0
    · rw [abs_of_nonneg hy0] at hIoo; exact Or.inr ⟨hIoo.1.le, hIoo.2.le⟩
    · rw [abs_of_neg hy0] at hIoo; exact Or.inl ⟨by linarith [hIoo.2], by linarith [hIoo.1]⟩
  have hg0_bd : ∀ (r : Fin t) (q : ℝ × ℝ), q ∈ (univ : Set ℝ) ×ˢ E → |g r q| ≤ G r := fun r q hq => by
    simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hg_bd r 0 (Nat.zero_le _) q hq
  obtain ⟨Mw, hMw_nn, hMw⟩ := exists_bound_periodic_cylE hP hlo hlt hw_cd.continuous hw_per
  -- Local Lipschitz bound on `w` on `closedBall a 1`
  obtain ⟨Lw₀, hLw₀⟩ := (isCompact_closedBall a 1).exists_bound_of_continuousOn
    (hw_cd.continuous_fderiv (by simp)).continuousOn
  let Lw : ℝ := max Lw₀ 0
  have hLw_nn : 0 ≤ Lw := le_max_right _ _
  have hLw : ∀ z : ℝ × ℝ, rad z < r₀ → |w a - w (a - z)| ≤ Lw * rad z := fun z hz => by
    have hz_norm : ‖z‖ ≤ rad z := by
      rw [Prod.norm_def, max_le_iff]
      exact ⟨by rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg z.2]),
             by rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg z.1])⟩
    have haz_B : a - z ∈ Metric.closedBall a 1 := by
      rw [Metric.mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg]
      exact hz_norm.trans (hz.le.trans hr₀_lt1.le)
    have hmv := (convex_closedBall a 1).norm_image_sub_le_of_norm_fderiv_le (f := w) (C := Lw)
      (fun q _ => hw_cd.differentiable (by simp) q)
      (fun q hq => (hLw₀ q hq).trans (le_max_left _ _))
      haz_B (Metric.mem_closedBall_self zero_le_one)
    rw [Real.norm_eq_abs, sub_sub_cancel] at hmv
    exact hmv.trans (mul_le_mul_of_nonneg_left hz_norm hLw_nn)
  let P_G : ℝ := ∏ r : Fin t, G r
  have hPG_nn : 0 ≤ P_G := Finset.prod_nonneg fun r _ => hG r
  let C_near : ℝ := M_K * Mp * ((2 : ℝ) ^ t * P_G) * Lw
  let C_far : ℝ := Mp * ((2 : ℝ) ^ t * P_G) * (2 * Mw)
  let dom : ℝ × ℝ → ℝ := fun z => if rad z < r₀ then C_near * (rad z)⁻¹ else C_far * |K z|
  have hdom_int : IntegrableOn dom S volume := by
    have h1 : IntegrableOn (fun z => if rad z < r₀ then C_near * (rad z)⁻¹ else 0) S volume := by
      have hb := (integrable_inv_rad_ball hr₀_pos hr₀_lt1.le).1.const_mul C_near
      have heq : (fun z => if rad z < r₀ then C_near * (rad z)⁻¹ else 0) =
          fun z => C_near * (if rad z < r₀ then (rad z)⁻¹ else 0) := by ext z; split_ifs <;> ring
      rw [heq]; exact hb.integrableOn
    have h2 : IntegrableOn (fun z => if rad z < r₀ then 0 else C_far * |K z|) S volume := by
      have hsf : MeasurableSet {z : ℝ × ℝ | r₀ ≤ rad z} := measurableSet_le measurable_const hrad_m
      have h3 : IntegrableOn (fun z => C_far * |K z|) (S ∩ {z | r₀ ≤ rad z}) volume :=
        hK_far_int.norm.const_mul C_far
      rw [IntegrableOn, Set.inter_comm, ← Measure.restrict_restrict hsf] at h3
      refine ((integrable_indicator_iff hsf).2 h3).congr (Eventually.of_forall fun z => ?_)
      by_cases hz : rad z < r₀
      · simp only [Set.indicator_of_notMem (show z ∉ {z | r₀ ≤ rad z} from not_le.2 hz), hz, ↓reduceIte]
      · simp only [Set.indicator_of_mem (show z ∈ {z | r₀ ≤ rad z} from not_lt.1 hz), hz, ↓reduceIte]
    exact (h1.add h2).congr (Eventually.of_forall fun z => by
      dsimp only [dom]; by_cases hz : rad z < r₀ <;> simp [hz])
  have hpt_dom : ∀ z : ℝ × ℝ, ‖h_intg z‖ ≤ dom z := fun z => by
    dsimp only [h_intg, dom]
    by_cases haz : a.2 - z.2 ∈ E
    · by_cases hz : rad z < r₀
      · simp only [hz, ↓reduceIte]
        by_cases hz0 : z = 0
        · subst hz0; simp [rad, C_near]
        · have hr_pos : 0 < rad z := rad_pos hz0
          rw [hK_near z hr_pos hz, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul,
            abs_of_nonneg (pow_nonneg (inv_nonneg.2 hr_pos.le) _), Finset.abs_prod]
          have hprod : ∏ r : Fin t, |g r a - g r (a - z)| ≤ (2 : ℝ) ^ t * P_G * rad z ^ t := by
            calc ∏ r : Fin t, |g r a - g r (a - z)|
                ≤ ∏ r : Fin t, (2 * G r * rad z) :=
                  prod_le_prod_nonneg (fun _ _ => abs_nonneg _) fun r _ =>
                    (diff_le_and_taylor2_cylE hlo (hG r) (hg_cd r) (hg_bd r) ha.2 haz hz).1
              _ = (2 : ℝ) ^ t * P_G * rad z ^ t := by
                  simp_rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]; rfl
          have h1 := mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (hΦ_bd z)
            (pow_nonneg (inv_nonneg.2 hr_pos.le) (t + 2))) (hp_bd (a.2 - z.2)) (abs_nonneg (p (a.2 - z.2))) (by positivity))
            hprod (Finset.prod_nonneg fun _ _ => abs_nonneg _) (by positivity)) (hLw z hz) (abs_nonneg _) (by positivity)
          refine h1.trans_eq ?_
          calc _ = M_K * Mp * ((2 : ℝ) ^ t * P_G) * Lw * ((rad z)⁻¹ ^ (t + 2) * rad z ^ t * rad z) := by ring
            _ = C_near * (rad z)⁻¹ := by rw [inv_rad_pow_mul'' hr_pos t]
      · simp only [hz, ↓reduceIte, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, Finset.abs_prod]
        have hprod : ∏ r : Fin t, |g r a - g r (a - z)| ≤ (2 : ℝ) ^ t * P_G := by
          calc ∏ r : Fin t, |g r a - g r (a - z)|
              ≤ ∏ r : Fin t, (2 * G r) :=
                prod_le_prod_nonneg (fun _ _ => abs_nonneg _) fun r _ =>
                  (abs_sub _ _).trans (by linarith [hg0_bd r a ha, hg0_bd r (a - z) ⟨trivial, haz⟩])
            _ = (2 : ℝ) ^ t * P_G := by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        have hw_d : |w a - w (a - z)| ≤ 2 * Mw :=
          (abs_sub _ _).trans (by linarith [hMw a ha, hMw (a - z) ⟨trivial, haz⟩])
        have h1 := mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (hp_bd (a.2 - z.2)) (abs_nonneg (K z)))
          hprod (Finset.prod_nonneg fun _ _ => abs_nonneg _) (by positivity)) hw_d (abs_nonneg _) (by positivity)
        exact h1.trans_eq (by dsimp only [C_far]; ring)
    · rw [hp_zero_E _ haz, mul_zero, zero_mul, zero_mul, norm_zero]
      split_ifs <;> positivity [rad_nonneg z]
  have hmeas_intg : AEStronglyMeasurable h_intg (volume.restrict S) := by
    have hm1 : Measurable (fun z : ℝ × ℝ => p (a.2 - z.2)) :=
      hp_cd.continuous.measurable.comp (measurable_const.sub measurable_snd)
    have hm2 : Measurable (fun z : ℝ × ℝ => ∏ r : Fin t, (g r a - g r (a - z))) :=
      Finset.measurable_prod _ fun r _ => measurable_const.sub ((hg_cd r).continuous.measurable.comp (measurable_const.sub measurable_id))
    have hm3 : Measurable (fun z : ℝ × ℝ => w a - w (a - z)) :=
      measurable_const.sub (hw_cd.continuous.measurable.comp (measurable_const.sub measurable_id))
    exact (((hK_m.mul hm1).mul hm2).mul hm3).aestronglyMeasurable
  have hrew : ∀ n : ℕ, ∫ z in S ∩ {z | r₀ / ((n : ℝ) + 2) < rad z}, h_intg z =
      ∫ z in S, Set.indicator {z | r₀ / ((n : ℝ) + 2) < rad z} h_intg z := fun n =>
    (setIntegral_indicator (measurableSet_lt measurable_const hrad_m)).symm
  simp_rw [hrew]
  refine tendsto_integral_of_dominated_convergence dom
    (fun n => hmeas_intg.indicator (measurableSet_lt measurable_const hrad_m)) hdom_int
    (fun n => Eventually.of_forall fun z => by
      by_cases hz : r₀ / ((n : ℝ) + 2) < rad z
      · rw [Set.indicator_of_mem hz]; exact hpt_dom z
      · rw [Set.indicator_of_notMem hz, norm_zero]; dsimp only [dom]; split_ifs <;> positivity [rad_nonneg z]) ?_
  have hne0 : ∀ᵐ z ∂(volume.restrict S), z ≠ (0 : ℝ × ℝ) := by
    have h0 : volume ({(0 : ℝ × ℝ)} : Set (ℝ × ℝ)) = 0 := measure_singleton _
    exact ae_restrict_of_ae (ae_iff.2 (by simp [h0]))
  filter_upwards [hne0] with z hz
  have hr_pos : 0 < rad z := rad_pos hz
  have h0 : Tendsto (fun n : ℕ => r₀ / ((n : ℝ) + 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hev : ∀ᶠ n : ℕ in atTop, r₀ / ((n : ℝ) + 2) < rad z := h0.eventually (gt_mem_nhds hr_pos)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hev] with n hn
  exact (Set.indicator_of_mem hn _).symm

/-- Helper 2 for `odd_tail_L2_bound`: pointwise domination of the `ε`-truncated integral by the
explicit `L²`-bounded majorant `Maj a`. -/
private lemma odd_tail_pointwise_maj {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi)
    {t : ℕ} {K Φ : ℝ × ℝ → ℝ} {M_K M_far ε : ℝ}
    (hMK : 0 ≤ M_K) (_hMfar : 0 ≤ M_far) (hε_pos : 0 < ε) (hε_lt : ε < bandRad lo)
    (hK_m : Measurable K) (hΦ_m : Measurable Φ)
    (hΦ_bd : ∀ u : ℝ × ℝ, |Φ u| ≤ M_K)
    (hΦ_par : ∀ u : ℝ × ℝ, Φ (-u) = (-1 : ℝ) ^ (t + 1) * Φ u)
    (hΦ_hom : ∀ {s : ℝ}, 0 < s → ∀ u : ℝ × ℝ, Φ (s • u) = Φ u)
    (hK_near : ∀ z : ℝ × ℝ, 0 < rad z → rad z < bandRad lo → K z = (rad z)⁻¹ ^ (t + 2) * Φ z)
    (hK_far_int : IntegrableOn K (((univ : Set ℝ) ×ˢ Icc (-(2 * hi)) (2 * hi)) ∩ {z | bandRad lo ≤ rad z}) volume)
    (hK_far_le : ∫ z in (((univ : Set ℝ) ×ˢ Icc (-(2 * hi)) (2 * hi)) ∩ {z | bandRad lo ≤ rad z}), |K z| ≤ M_far)
    {p : ℝ → ℝ} {Mp : ℝ} (hMp : 0 ≤ Mp) (hp_cd : ContDiff ℝ (1 : ℕ) p)
    (hp_zero : ∀ y, |y| ∉ Ioo lo hi → p y = 0)
    (hp_bd : ∀ y, |p y| ≤ Mp) (hp'_bd : ∀ y, |deriv p y| ≤ Mp)
    {g : Fin t → ℝ × ℝ → ℝ} {G : Fin t → ℝ} (hG : ∀ r, 0 ≤ G r)
    (hg_cd : ∀ r, ContDiff ℝ (2 : ℕ) (g r))
    (hg_bd : ∀ r, ∀ k ≤ 2, ∀ q ∈ (univ : Set ℝ) ×ˢ cylE lo hi, ‖iteratedFDeriv ℝ k (g r) q‖ ≤ G r)
    {P : ℝ} (hP : 0 < P) {w : ℝ × ℝ → ℝ} (hw_cd : ContDiff ℝ (1 : ℕ) w)
    (hw_per : ∀ x y : ℝ, w (x + P, y) = w (x, y))
    {a : ℝ × ℝ} (ha : a ∈ (univ : Set ℝ) ×ˢ cylE lo hi) :
    let r₀ := bandRad lo
    let E := cylE lo hi
    let UE := (univ : Set ℝ) ×ˢ E
    let S := (univ : Set ℝ) ×ˢ Icc (-(2 * hi)) (2 * hi)
    let K_far_fn : ℝ × ℝ → ℝ := Set.indicator (S ∩ {z | r₀ ≤ rad z}) (fun z => |K z|)
    let K_near_fn : ℝ × ℝ → ℝ := fun z => if rad z < r₀ then (rad z)⁻¹ else 0
    let K_ann_fn : ℝ × ℝ → ℝ := fun z => if r₀ ≤ rad z ∧ rad z < 1 then (rad z)⁻¹ ^ 2 else 0
    let Ω_fn : (Fin t → Bool) → ℝ × ℝ → ℝ := fun b u =>
      if u = 0 then 0 else Φ u * (∏ r : Fin t, (if b r then u.2 else u.1) / rad u)
    let S_far := ∫ z : ℝ × ℝ, K_far_fn z * Set.indicator UE (fun b => |w b|) (a - z)
    let S_near := ∫ z : ℝ × ℝ, K_near_fn z * Set.indicator UE (fun b => |w b|) (a - z)
    let S_ann := ∫ z : ℝ × ℝ, K_ann_fn z * Set.indicator UE (fun b => |w b|) (a - z)
    let T_od : (Fin t → Bool) → ℝ := fun b =>
      ∫ z : ℝ × ℝ, oddKernel (Ω_fn b) ε z * Set.indicator UE w (a - z)
    let P_G := ∏ r : Fin t, G r
    |∫ z in S ∩ {z | ε < rad z},
        K z * p (a.2 - z.2) * (∏ r : Fin t, (g r a - g r (a - z))) * (w a - w (a - z))| ≤
      (Mp * (2 : ℝ) ^ t * P_G) * (M_far * |w a| + S_far) +
      (M_K * Mp * ((t : ℝ) + 1) * (2 : ℝ) ^ t * P_G) * (2 * π * |w a| + S_near) +
      (Mp * P_G) * ∑ b : Fin t → Bool, (|T_od b| + M_K * S_ann) := by
  intro r₀ E UE S K_far_fn K_near_fn K_ann_fn Ω_fn S_far S_near S_ann T_od P_G
  have hr₀_pos : 0 < r₀ := bandRad_pos hlo
  have hr₀_lt1 : r₀ < 1 := bandRad_lt_one
  have hr₀_half : r₀ ≤ 1 / 2 := min_le_left _ _
  have hE_meas : MeasurableSet E := cylE_measurableSet lo hi
  have hUE_meas : MeasurableSet UE := MeasurableSet.univ.prod hE_meas
  have hS_meas : MeasurableSet S := MeasurableSet.univ.prod measurableSet_Icc
  have hrad_m : Measurable rad :=
    Real.continuous_sqrt.measurable.comp ((measurable_fst.pow_const 2).add (measurable_snd.pow_const 2))
  have hPG_nn : 0 ≤ P_G := Finset.prod_nonneg fun r _ => hG r
  have hp_zero_E : ∀ y : ℝ, y ∉ E → p y = 0 := fun y hy => hp_zero y fun hIoo => by
    apply hy; rcases le_or_gt 0 y with hy0 | hy0
    · rw [abs_of_nonneg hy0] at hIoo; exact Or.inr ⟨hIoo.1.le, hIoo.2.le⟩
    · rw [abs_of_neg hy0] at hIoo; exact Or.inl ⟨by linarith [hIoo.2], by linarith [hIoo.1]⟩
  have hp_lip : ∀ y₁ y₂ : ℝ, |p y₁ - p y₂| ≤ Mp * |y₁ - y₂| := fun y₁ y₂ => by
    have hlip : LipschitzWith (Real.toNNReal Mp) p :=
      lipschitzWith_of_nnNorm_deriv_le (hp_cd.differentiable (by simp)) fun y => by
        rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal Mp hMp]; exact hp'_bd y
    simpa [Real.dist_eq, Real.coe_toNNReal Mp hMp] using hlip.dist_le_mul y₁ y₂
  have hg_dxy1 : ∀ (r : Fin t) (i j : ℕ), i + j = 1 → ∀ q ∈ UE, |dxyAux i j (g r) q| ≤ G r := fun r i j hij q hq => by
    dsimp only [dxyAux]; rw [← Real.norm_eq_abs]
    have h1 := (iteratedFDeriv ℝ (i + j) (g r) q).le_opNorm
      (fun l : Fin (i + j) => if (l : ℕ) < i then (1, 0) else (0, 1))
    have hp1 : ∏ l : Fin (i + j), ‖if (l : ℕ) < i then ((1 : ℝ), (0 : ℝ)) else (0, 1)‖ = 1 :=
      Finset.prod_eq_one fun l _ => by split_ifs <;> simp [Prod.norm_def]
    rw [hp1, mul_one] at h1
    exact h1.trans (hg_bd r (i + j) (by omega) q hq)
  have hg0_bd : ∀ (r : Fin t) (q : ℝ × ℝ), q ∈ UE → |g r q| ≤ G r := fun r q hq => by
    simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hg_bd r 0 (Nat.zero_le _) q hq
  obtain ⟨Mw, hMw_nn, hMw⟩ := exists_bound_periodic_cylE hP hlo hlt hw_cd.continuous hw_per
  let h_intg : (ℝ × ℝ) → ℝ := fun z =>
    K z * p (a.2 - z.2) * (∏ r : Fin t, (g r a - g r (a - z))) * (w a - w (a - z))
  let Sn_set : Set (ℝ × ℝ) := {z | ε < rad z ∧ rad z < r₀}
  let Sf_set : Set (ℝ × ℝ) := S ∩ {z | r₀ ≤ rad z}
  have hSn_m : MeasurableSet Sn_set :=
    (measurableSet_lt measurable_const hrad_m).inter (measurableSet_lt hrad_m measurable_const)
  have hSf_m : MeasurableSet Sf_set := hS_meas.inter (measurableSet_le measurable_const hrad_m)
  have hSn_sub_S : Sn_set ⊆ S := fun z hz => by
    refine ⟨trivial, abs_le.1 ?_⟩
    have hz2 : |z.2| ≤ rad z := by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg z.1])
    have hr_le : r₀ ≤ lo / 2 := min_le_right _ _
    linarith [hz.2]
  have hunion : S ∩ {z | ε < rad z} = Sn_set ∪ Sf_set := by
    ext z; simp only [Sn_set, Sf_set, Set.mem_inter_iff, Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hS, hε⟩; rcases lt_or_ge (rad z) r₀ with hlt' | hge'
      · exact Or.inl ⟨hε, hlt'⟩
      · exact Or.inr ⟨hS, hge'⟩
    · rintro (⟨hε, hlt'⟩ | ⟨hS, hge'⟩)
      · exact ⟨hSn_sub_S ⟨hε, hlt'⟩, hε⟩
      · exact ⟨hS, hε_lt.trans_le hge'⟩
  have hdisj : Disjoint Sn_set Sf_set := Set.disjoint_left.2 fun z h1 h2 => not_lt_of_ge h2.2 h1.2
  have hmeas_intg : Measurable h_intg := by
    have hm1 : Measurable (fun z : ℝ × ℝ => p (a.2 - z.2)) :=
      hp_cd.continuous.measurable.comp (measurable_const.sub measurable_snd)
    have hm2 : Measurable (fun z : ℝ × ℝ => ∏ r : Fin t, (g r a - g r (a - z))) :=
      Finset.measurable_prod _ fun r _ => measurable_const.sub ((hg_cd r).continuous.measurable.comp (measurable_const.sub measurable_id))
    have hm3 : Measurable (fun z : ℝ × ℝ => w a - w (a - z)) :=
      measurable_const.sub (hw_cd.continuous.measurable.comp (measurable_const.sub measurable_id))
    exact ((hK_m.mul hm1).mul hm2).mul hm3
  have hvol_Sn : volume Sn_set < ⊤ := by
    refine lt_of_le_of_lt (measure_mono (show Sn_set ⊆ Icc (-1) 1 ×ˢ Icc (-1) 1 from fun z hz => ?_)) ?_
    · have hz1 : |z.1| ≤ 1 := by
        have : |z.1| ≤ rad z := by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg z.2])
        exact this.trans (hz.2.trans hr₀_lt1).le
      have hz2 : |z.2| ≤ 1 := by
        have : |z.2| ≤ rad z := by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg z.1])
        exact this.trans (hz.2.trans hr₀_lt1).le
      exact ⟨abs_le.1 hz1, abs_le.1 hz2⟩
    · rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have hprod_far : ∀ z : ℝ × ℝ, a.2 - z.2 ∈ E → ∏ r : Fin t, |g r a - g r (a - z)| ≤ (2 : ℝ) ^ t * P_G := fun z haz => by
    calc ∏ r : Fin t, |g r a - g r (a - z)|
        ≤ ∏ r : Fin t, (2 * G r) :=
          prod_le_prod_nonneg (fun _ _ => abs_nonneg _) fun r _ =>
            (abs_sub _ _).trans (by linarith [hg0_bd r a ha, hg0_bd r (a - z) ⟨trivial, haz⟩])
      _ = (2 : ℝ) ^ t * P_G := by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hint_Sf : IntegrableOn h_intg Sf_set volume := by
    refine (hK_far_int.norm.const_mul (Mp * (2 : ℝ) ^ t * P_G * (2 * Mw))).mono' hmeas_intg.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hSf_m] with z _
    dsimp only [h_intg]
    by_cases haz : a.2 - z.2 ∈ E
    · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, Finset.abs_prod]
      have hw_d : |w a - w (a - z)| ≤ 2 * Mw :=
        (abs_sub _ _).trans (by linarith [hMw a ha, hMw (a - z) ⟨trivial, haz⟩])
      have h1 := mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (hp_bd (a.2 - z.2)) (abs_nonneg (K z)))
        (hprod_far z haz) (Finset.prod_nonneg fun _ _ => abs_nonneg _) (by positivity)) hw_d (abs_nonneg _) (by positivity)
      rw [Real.norm_eq_abs]; exact h1.trans_eq (by ring)
    · rw [hp_zero_E _ haz, mul_zero, zero_mul, zero_mul, norm_zero]; positivity
  have hint_Sn : IntegrableOn h_intg Sn_set volume := by
    refine (integrableOn_const (C := ε⁻¹ ^ (t + 2) * M_K * Mp * ((2 : ℝ) ^ t * P_G) * (2 * Mw)) hvol_Sn.ne).mono'
      hmeas_intg.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hSn_m] with z hz
    dsimp only [h_intg]
    by_cases haz : a.2 - z.2 ∈ E
    · rw [hK_near z (hε_pos.trans hz.1) hz.2, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul,
        abs_of_nonneg (pow_nonneg (inv_nonneg.2 (hε_pos.trans hz.1).le) _), Finset.abs_prod]
      have hinv : (rad z)⁻¹ ^ (t + 2) ≤ ε⁻¹ ^ (t + 2) :=
        pow_le_pow_left₀ (inv_nonneg.2 (hε_pos.trans hz.1).le) (inv_anti₀ hε_pos hz.1.le) (t + 2)
      have hw_d : |w a - w (a - z)| ≤ 2 * Mw :=
        (abs_sub _ _).trans (by linarith [hMw a ha, hMw (a - z) ⟨trivial, haz⟩])
      exact mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul hinv (hΦ_bd z) (abs_nonneg _) (by positivity))
        (hp_bd _) (abs_nonneg _) (by positivity)) (hprod_far z haz) (Finset.prod_nonneg fun _ _ => abs_nonneg _) (by positivity))
        hw_d (abs_nonneg _) (by positivity)
    · rw [hp_zero_E _ haz, mul_zero, zero_mul, zero_mul, norm_zero]; positivity
  -- (1) FAR bound
  have hFar_le : |∫ z in Sf_set, h_intg z| ≤ (Mp * (2 : ℝ) ^ t * P_G) * (M_far * |w a| + S_far) := by
    have hKfar_int : Integrable K_far_fn volume := (integrable_indicator_iff hSf_m).2 hK_far_int.norm
    have hKfar_nn : ∀ z, 0 ≤ K_far_fn z := fun z => Set.indicator_nonneg (fun _ _ => abs_nonneg _) z
    have hSfar_int : Integrable (fun z => K_far_fn z * Set.indicator UE (fun b => |w b|) (a - z)) volume := by
      refine (hKfar_int.const_mul Mw).mono'
        ((hK_m.abs.indicator hSf_m).mul ((hw_cd.continuous.abs.measurable.indicator hUE_meas).comp
          (measurable_const.sub measurable_id))).aestronglyMeasurable (Eventually.of_forall fun z => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hKfar_nn z), mul_comm Mw]
      refine mul_le_mul_of_nonneg_left ?_ (hKfar_nn z)
      by_cases hm : a - z ∈ UE
      · rw [Set.indicator_of_mem hm, abs_abs]; exact hMw _ hm
      · rw [Set.indicator_of_notMem hm, abs_zero]; exact hMw_nn
    have hKabs_int : IntegrableOn (fun z => |K z|) Sf_set volume :=
      hK_far_int.norm.congr (Eventually.of_forall fun z => Real.norm_eq_abs (K z))
    have hdom_far : IntegrableOn (fun z => (Mp * (2 : ℝ) ^ t * P_G) *
        (|K z| * |w a| + K_far_fn z * Set.indicator UE (fun b => |w b|) (a - z))) Sf_set volume :=
      ((hKabs_int.mul_const |w a|).add hSfar_int.integrableOn).const_mul _
    calc |∫ z in Sf_set, h_intg z| = ‖∫ z in Sf_set, h_intg z‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ z in Sf_set, ‖h_intg z‖ := MeasureTheory.norm_integral_le_integral_norm _
      _ ≤ ∫ z in Sf_set, (Mp * (2 : ℝ) ^ t * P_G) *
            (|K z| * |w a| + K_far_fn z * Set.indicator UE (fun b => |w b|) (a - z)) := by
          refine integral_mono_ae hint_Sf.norm hdom_far ?_
          filter_upwards [ae_restrict_mem hSf_m] with z hz
          dsimp only [h_intg]
          by_cases haz : a.2 - z.2 ∈ E
          · have hmem : a - z ∈ UE := ⟨trivial, haz⟩
            rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, Finset.abs_prod,
              Set.indicator_of_mem hmem, show K_far_fn z = |K z| from Set.indicator_of_mem hz _]
            have h1 := mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (hp_bd (a.2 - z.2)) (abs_nonneg (K z)))
              (hprod_far z haz) (Finset.prod_nonneg fun _ _ => abs_nonneg _) (by positivity))
              (abs_sub (w a) (w (a - z))) (abs_nonneg _) (by positivity)
            exact h1.trans_eq (by ring)
          · rw [hp_zero_E _ haz, mul_zero, zero_mul, zero_mul, norm_zero]
            have h1 : 0 ≤ K_far_fn z * Set.indicator UE (fun b => |w b|) (a - z) :=
              mul_nonneg (hKfar_nn z) (Set.indicator_nonneg (fun _ _ => abs_nonneg _) _)
            positivity
      _ = (Mp * (2 : ℝ) ^ t * P_G) * ((∫ z in Sf_set, |K z|) * |w a| +
            ∫ z in Sf_set, K_far_fn z * Set.indicator UE (fun b => |w b|) (a - z)) := by
          rw [integral_const_mul, integral_add (hKabs_int.mul_const _) hSfar_int.integrableOn, integral_mul_const]
      _ ≤ (Mp * (2 : ℝ) ^ t * P_G) * (M_far * |w a| + S_far) := by
          refine mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right hK_far_le (abs_nonneg _)) ?_) (by positivity)
          exact setIntegral_le_integral hSfar_int (Eventually.of_forall fun z =>
            mul_nonneg (hKfar_nn z) (Set.indicator_nonneg (fun _ _ => abs_nonneg _) _))
  -- (2) NEAR decomposition into `Main + Rem`
  have hΩ_props : ∀ b : Fin t → Bool,
      Measurable (Ω_fn b) ∧ (∀ u, Ω_fn b (-u) = -Ω_fn b u) ∧ (∀ u, |Ω_fn b u| ≤ M_K) := by
    intro b
    refine ⟨Measurable.ite (measurableSet_singleton 0) measurable_const
      (hΦ_m.mul (Finset.measurable_fun_prod _ fun r _ =>
        ((show Measurable (fun u : ℝ × ℝ => if b r then u.2 else u.1) by
          cases b r; exact measurable_fst; exact measurable_snd).div hrad_m))),
      fun u => ?_, fun u => ?_⟩
    · by_cases hu : u = 0
      · subst hu; simp [Ω_fn]
      · have hne : -u ≠ 0 := neg_ne_zero.2 hu
        simp only [Ω_fn, hu, hne, ↓reduceIte, rad_neg, hΦ_par u]
        have hprod_neg : ∏ r : Fin t, (if b r then (-u).2 else (-u).1) / rad u =
            (-1 : ℝ) ^ t * ∏ r : Fin t, (if b r then u.2 else u.1) / rad u := by
          have heq : ∀ r : Fin t, (if b r then (-u).2 else (-u).1) / rad u =
              (-1 : ℝ) * ((if b r then u.2 else u.1) / rad u) := fun r => by cases b r <;> simp [neg_div]
          simp_rw [heq, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        rw [hprod_neg]
        have hsign : (-1 : ℝ) ^ (t + 1) * (-1 : ℝ) ^ t = -1 := by
          rw [pow_succ]; calc (-1 : ℝ) ^ t * (-1) * (-1) ^ t = ((-1 : ℝ) ^ t * (-1) ^ t) * (-1) := by ring
            _ = ((-1 : ℝ) * (-1)) ^ t * (-1) := by rw [← mul_pow]
            _ = -1 := by norm_num
        calc (-1 : ℝ) ^ (t + 1) * Φ u * ((-1 : ℝ) ^ t * ∏ r : Fin t, (if b r then u.2 else u.1) / rad u)
            = ((-1 : ℝ) ^ (t + 1) * (-1 : ℝ) ^ t) * (Φ u * ∏ r : Fin t, (if b r then u.2 else u.1) / rad u) := by ring
          _ = _ := by rw [hsign]; ring
    · by_cases hu : u = 0
      · subst hu; simpa [Ω_fn] using hMK
      · simp only [Ω_fn, hu, ↓reduceIte, abs_mul, Finset.abs_prod]
        have hr_pos : 0 < rad u := rad_pos hu
        have hp_le1 : ∏ r : Fin t, |(if b r then u.2 else u.1) / rad u| ≤ 1 :=
          (prod_le_prod_nonneg (fun _ _ => abs_nonneg _) fun r _ => by
            rw [abs_div, abs_of_pos hr_pos, div_le_one hr_pos]
            cases b r
            · simp only [Bool.false_eq_true, ↓reduceIte]; rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg u.2])
            · simp only [↓reduceIte]; rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg u.1])).trans_eq (by simp)
        exact (mul_le_mul (hΦ_bd u) hp_le1 (Finset.prod_nonneg fun _ _ => abs_nonneg _) hMK).trans_eq (mul_one _)
  let coeff : (Fin t → Bool) → ℝ := fun b =>
    p a.2 * ∏ r : Fin t, if b r then dxyAux 0 1 (g r) a else dxyAux 1 0 (g r) a
  let P_lin : (ℝ × ℝ) → ℝ := fun z =>
    ∑ b : Fin t → Bool, (∏ r : Fin t, if b r then dxyAux 0 1 (g r) a else dxyAux 1 0 (g r) a) *
      (∏ r : Fin t, if b r then z.2 else z.1)
  let Main : (ℝ × ℝ) → ℝ := fun z => K z * p a.2 * P_lin z * (w a - Set.indicator UE w (a - z))
  let Rem : (ℝ × ℝ) → ℝ := fun z => h_intg z - Main z
  have hcoeff_bd : ∀ b : Fin t → Bool, |coeff b| ≤ Mp * P_G := fun b => by
    dsimp only [coeff]; rw [abs_mul, Finset.abs_prod]
    refine mul_le_mul (hp_bd _) (prod_le_prod_nonneg (fun _ _ => abs_nonneg _) fun r _ => by
        cases b r
        · exact hg_dxy1 r 1 0 rfl a ha
        · exact hg_dxy1 r 0 1 rfl a ha) (Finset.prod_nonneg fun _ _ => abs_nonneg _) hMp
  have hMain_eq : ∀ z ∈ Sn_set, Main z =
      ∑ b : Fin t → Bool, coeff b * ((rad z)⁻¹ ^ 2 * Ω_fn b z) * (w a - Set.indicator UE w (a - z)) := by
    intro z hz
    have hr_pos : 0 < rad z := hε_pos.trans hz.1
    have hz_ne : z ≠ 0 := fun h0 => by subst h0; simp [rad] at hr_pos
    dsimp only [Main, P_lin, coeff]
    rw [hK_near z hr_pos hz.2, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hΩ_val : (rad z)⁻¹ ^ 2 * Ω_fn b z = (rad z)⁻¹ ^ (t + 2) * Φ z * ∏ r : Fin t, (if b r then z.2 else z.1) := by
      dsimp only [Ω_fn]; rw [ite_eq_right_iff.2 (fun h => absurd h hz_ne)]
      have hdiv : ∏ r : Fin t, (if b r then z.2 else z.1) / rad z =
          (rad z)⁻¹ ^ t * ∏ r : Fin t, (if b r then z.2 else z.1) := by
        simp_rw [div_eq_mul_inv, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]; ring
      rw [hdiv, pow_add]; ring
    rw [hΩ_val]; ring
  have hterm_Main_int : ∀ b : Fin t → Bool,
      IntegrableOn (fun z => (rad z)⁻¹ ^ 2 * Ω_fn b z) Sn_set volume ∧
      IntegrableOn (fun z => (rad z)⁻¹ ^ 2 * Ω_fn b z * Set.indicator UE w (a - z)) Sn_set volume := fun b => by
    have hpb := hΩ_props b
    have hm1 : Measurable (fun z : ℝ × ℝ => (rad z)⁻¹ ^ 2 * Ω_fn b z) := (hrad_m.inv.pow_const 2).mul hpb.1
    have hm2 : Measurable (fun z : ℝ × ℝ => Set.indicator UE w (a - z)) :=
      (hw_cd.continuous.measurable.indicator hUE_meas).comp (measurable_const.sub measurable_id)
    have h1 : IntegrableOn (fun z => (rad z)⁻¹ ^ 2 * Ω_fn b z) Sn_set volume := by
      refine (integrableOn_const (C := ε⁻¹ ^ 2 * M_K) hvol_Sn.ne).mono' hm1.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem hSn_m] with z hz
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
      exact mul_le_mul (pow_le_pow_left₀ (inv_nonneg.2 (hε_pos.trans hz.1).le) (inv_anti₀ hε_pos hz.1.le) 2)
        (hpb.2.2 z) (abs_nonneg _) (by positivity)
    have h2 : IntegrableOn (fun z => (rad z)⁻¹ ^ 2 * Ω_fn b z * Set.indicator UE w (a - z)) Sn_set volume := by
      refine (h1.norm.mul_const Mw).mono' (hm1.mul hm2).aestronglyMeasurable (Eventually.of_forall fun z => ?_)
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      by_cases hm : a - z ∈ UE
      · rw [Set.indicator_of_mem hm]; exact hMw _ hm
      · rw [Set.indicator_of_notMem hm, abs_zero]; exact hMw_nn
    exact ⟨h1, h2⟩
  have hMain_int : IntegrableOn Main Sn_set volume := by
    have hsum_int : IntegrableOn (fun z => ∑ b : Fin t → Bool,
        coeff b * ((rad z)⁻¹ ^ 2 * Ω_fn b z) * (w a - Set.indicator UE w (a - z))) Sn_set volume :=
      MeasureTheory.integrable_finsetSum _ fun b _ => by
        have heq : (fun z => coeff b * ((rad z)⁻¹ ^ 2 * Ω_fn b z) * (w a - Set.indicator UE w (a - z))) =
            fun z => (coeff b * w a) * ((rad z)⁻¹ ^ 2 * Ω_fn b z) -
              coeff b * ((rad z)⁻¹ ^ 2 * Ω_fn b z * Set.indicator UE w (a - z)) := by ext z; ring
        rw [heq]; exact ((hterm_Main_int b).1.const_mul _).sub ((hterm_Main_int b).2.const_mul _)
    exact hsum_int.congr_fun (fun z hz => (hMain_eq z hz).symm) hSn_m
  have hRem_int : IntegrableOn Rem Sn_set volume := hint_Sn.sub hMain_int
  -- Bound `|∫ z in Sn_set, Main z| ≤ (Mp * P_G) * ∑ b, (|T_od b| + M_K * S_ann)`
  have hMain_le : |∫ z in Sn_set, Main z| ≤ (Mp * P_G) * ∑ b : Fin t → Bool, (|T_od b| + M_K * S_ann) := by
    have hrew : ∫ z in Sn_set, Main z = ∑ b : Fin t → Bool,
        (-coeff b) * ∫ z in Sn_set, (rad z)⁻¹ ^ 2 * Ω_fn b z * Set.indicator UE w (a - z) := by
      rw [setIntegral_congr_fun hSn_m hMain_eq, MeasureTheory.integral_finsetSum _ fun b _ => by
        have heq : (fun z => coeff b * ((rad z)⁻¹ ^ 2 * Ω_fn b z) * (w a - Set.indicator UE w (a - z))) =
            fun z => (coeff b * w a) * ((rad z)⁻¹ ^ 2 * Ω_fn b z) -
              coeff b * ((rad z)⁻¹ ^ 2 * Ω_fn b z * Set.indicator UE w (a - z)) := by ext z; ring
        rw [heq]; exact ((hterm_Main_int b).1.const_mul _).sub ((hterm_Main_int b).2.const_mul _)]
      refine Finset.sum_congr rfl fun b _ => ?_
      have heq : (fun z => coeff b * ((rad z)⁻¹ ^ 2 * Ω_fn b z) * (w a - Set.indicator UE w (a - z))) =
          fun z => (coeff b * w a) * ((rad z)⁻¹ ^ 2 * Ω_fn b z) -
            coeff b * ((rad z)⁻¹ ^ 2 * Ω_fn b z * Set.indicator UE w (a - z)) := by ext z; ring
      rw [heq, integral_sub ((hterm_Main_int b).1.const_mul _) ((hterm_Main_int b).2.const_mul _),
        integral_const_mul, integral_const_mul, setIntegral_odd_annulus_eq_zero (hΩ_props b).2.1,
        mul_zero, zero_sub, neg_mul]
    rw [hrew]
    have hKann_all := integrable_annulus_inv_sq hr₀_pos hr₀_half
    have hKann_m : Measurable K_ann_fn :=
      Measurable.ite ((measurableSet_le measurable_const hrad_m).inter (measurableSet_lt hrad_m measurable_const))
        (hrad_m.inv.pow_const 2) measurable_const
    have hSann_int : Integrable (fun z => K_ann_fn z * Set.indicator UE (fun b => |w b|) (a - z)) volume := by
      refine (hKann_all.1.const_mul Mw).mono'
        (hKann_m.mul ((hw_cd.continuous.abs.measurable.indicator hUE_meas).comp (measurable_const.sub measurable_id))).aestronglyMeasurable
        (Eventually.of_forall fun z => ?_)
      have hnn : 0 ≤ K_ann_fn z := by dsimp only [K_ann_fn]; split_ifs <;> positivity
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn, mul_comm Mw]
      refine mul_le_mul_of_nonneg_left ?_ hnn
      by_cases hm : a - z ∈ UE
      · rw [Set.indicator_of_mem hm, abs_abs]; exact hMw _ hm
      · rw [Set.indicator_of_notMem hm, abs_zero]; exact hMw_nn
    have hterm_b : ∀ b : Fin t → Bool,
        |∫ z in Sn_set, (rad z)⁻¹ ^ 2 * Ω_fn b z * Set.indicator UE w (a - z)| ≤ |T_od b| + M_K * S_ann := by
      intro b
      let Ann : Set (ℝ × ℝ) := {z | r₀ ≤ rad z ∧ rad z < 1}
      have hAnn_m : MeasurableSet Ann :=
        (measurableSet_le measurable_const hrad_m).inter (measurableSet_lt hrad_m measurable_const)
      have hΩ_hom_b : ∀ z : ℝ × ℝ, 0 < rad z → Ω_fn b ((rad z)⁻¹ • z) = Ω_fn b z := fun z hr => by
        have hz_ne : z ≠ 0 := fun h0 => by subst h0; simp [rad] at hr
        have hsz_ne : (rad z)⁻¹ • z ≠ 0 := smul_ne_zero (inv_ne_zero hr.ne') hz_ne
        dsimp only [Ω_fn]
        rw [ite_eq_right_iff.2 (fun h => absurd h hsz_ne), ite_eq_right_iff.2 (fun h => absurd h hz_ne),
          hΦ_hom (inv_pos.2 hr) z, rad_smul (inv_nonneg.2 hr.le), inv_mul_cancel₀ hr.ne']
        congr 1; refine Finset.prod_congr rfl fun r _ => ?_
        cases b r <;> simp [Prod.smul_def, div_eq_mul_inv, mul_comm]
      have h_od_eq : ∀ z : ℝ × ℝ,
          oddKernel (Ω_fn b) ε z * Set.indicator UE w (a - z) =
            Set.indicator Sn_set (fun z => (rad z)⁻¹ ^ 2 * Ω_fn b z * Set.indicator UE w (a - z)) z +
            Set.indicator Ann (fun z => oddKernel (Ω_fn b) ε z * Set.indicator UE w (a - z)) z := by
        intro z
        by_cases h1 : ε < rad z ∧ rad z < 1
        · have h1' : ε < √(z.1 ^ 2 + z.2 ^ 2) ∧ √(z.1 ^ 2 + z.2 ^ 2) < 1 := h1
          rcases lt_or_ge (rad z) r₀ with hlt' | hge'
          · have hm1 : z ∈ Sn_set := ⟨h1.1, hlt'⟩
            have hm2 : z ∉ Ann := fun h => not_lt_of_ge h.1 hlt'
            rw [Set.indicator_of_mem hm1, Set.indicator_of_notMem hm2, add_zero]
            have hod : oddKernel (Ω_fn b) ε z = (rad z)⁻¹ ^ 2 * Ω_fn b ((rad z)⁻¹ • z) := by
              have harg : (z.1 / √(z.1 ^ 2 + z.2 ^ 2), z.2 / √(z.1 ^ 2 + z.2 ^ 2)) =
                  (√(z.1 ^ 2 + z.2 ^ 2))⁻¹ • z := by
                ext <;> simp [Prod.smul_def, div_eq_mul_inv, mul_comm]
              have hsq' : (z.1 ^ 2 + z.2 ^ 2)⁻¹ = (√(z.1 ^ 2 + z.2 ^ 2))⁻¹ ^ 2 := by
                rw [inv_pow, Real.sq_sqrt (by positivity)]
              dsimp only [oddKernel, rad]; rw [ite_eq_left_iff.2 fun h => absurd h1' h, harg, hsq']
            rw [hod, hΩ_hom_b z (hε_pos.trans h1.1)]
          · have hm1 : z ∉ Sn_set := fun h => not_lt_of_ge hge' h.2
            have hm2 : z ∈ Ann := ⟨hge', h1.2⟩
            rw [Set.indicator_of_notMem hm1, Set.indicator_of_mem hm2, zero_add]
        · have h1' : ¬(ε < √(z.1 ^ 2 + z.2 ^ 2) ∧ √(z.1 ^ 2 + z.2 ^ 2) < 1) := h1
          have hm1 : z ∉ Sn_set := fun h => h1 ⟨h.1, h.2.trans hr₀_lt1⟩
          have hm2 : z ∉ Ann := fun h => h1 ⟨hε_lt.trans_le h.1, h.2⟩
          rw [Set.indicator_of_notMem hm1, Set.indicator_of_notMem hm2, add_zero]
          have hod : oddKernel (Ω_fn b) ε z = 0 := by
            dsimp only [oddKernel]; simp only [h1', ↓reduceIte]
          rw [hod, zero_mul]
      have hAnn_pt : ∀ z : ℝ × ℝ,
          ‖Set.indicator Ann (fun z => oddKernel (Ω_fn b) ε z * Set.indicator UE w (a - z)) z‖ ≤
            M_K * (K_ann_fn z * Set.indicator UE (fun b => |w b|) (a - z)) := fun z => by
        by_cases hm : z ∈ Ann
        · rw [Set.indicator_of_mem hm, Real.norm_eq_abs, abs_mul]
          have h1' : ε < √(z.1 ^ 2 + z.2 ^ 2) ∧ √(z.1 ^ 2 + z.2 ^ 2) < 1 := ⟨hε_lt.trans_le hm.1, hm.2⟩
          have hod : oddKernel (Ω_fn b) ε z = (rad z)⁻¹ ^ 2 * Ω_fn b ((rad z)⁻¹ • z) := by
            have harg : (z.1 / √(z.1 ^ 2 + z.2 ^ 2), z.2 / √(z.1 ^ 2 + z.2 ^ 2)) =
                (√(z.1 ^ 2 + z.2 ^ 2))⁻¹ • z := by
              ext <;> simp [Prod.smul_def, div_eq_mul_inv, mul_comm]
            have hsq' : (z.1 ^ 2 + z.2 ^ 2)⁻¹ = (√(z.1 ^ 2 + z.2 ^ 2))⁻¹ ^ 2 := by
              rw [inv_pow, Real.sq_sqrt (by positivity)]
            dsimp only [oddKernel, rad]; rw [ite_eq_left_iff.2 fun h => absurd h1' h, harg, hsq']
          rw [hod, abs_mul, abs_of_nonneg (pow_nonneg (inv_nonneg.2 (rad_nonneg z)) 2)]
          have hKeq : K_ann_fn z = (rad z)⁻¹ ^ 2 := by
            dsimp only [K_ann_fn]; exact ite_eq_left_iff.2 fun h => absurd hm h
          rw [hKeq]
          have hwi : |Set.indicator UE w (a - z)| = Set.indicator UE (fun b => |w b|) (a - z) := by
            by_cases hmem : a - z ∈ UE <;> simp [hmem]
          rw [hwi]
          calc (rad z)⁻¹ ^ 2 * |Ω_fn b ((rad z)⁻¹ • z)| * Set.indicator UE (fun b => |w b|) (a - z)
              ≤ (rad z)⁻¹ ^ 2 * M_K * Set.indicator UE (fun b => |w b|) (a - z) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ((hΩ_props b).2.2 _) (sq_nonneg _))
                  (Set.indicator_nonneg (fun _ _ => abs_nonneg _) _)
            _ = M_K * ((rad z)⁻¹ ^ 2 * Set.indicator UE (fun b => |w b|) (a - z)) := by ring
        · rw [Set.indicator_of_notMem hm, norm_zero]
          have hnn : 0 ≤ K_ann_fn z := by dsimp only [K_ann_fn]; split_ifs <;> positivity
          exact mul_nonneg hMK (mul_nonneg hnn (Set.indicator_nonneg (fun _ _ => abs_nonneg _) _))
      have hint_ann : Integrable (Set.indicator Ann (fun z => oddKernel (Ω_fn b) ε z * Set.indicator UE w (a - z))) volume := by
        have hm_od : Measurable (fun z => oddKernel (Ω_fn b) ε z * Set.indicator UE w (a - z)) := by
          have h1 : Measurable (oddKernel (Ω_fn b) ε) :=
            Measurable.ite ((measurableSet_lt measurable_const hrad_m).inter (measurableSet_lt hrad_m measurable_const))
              (((measurable_fst.pow_const 2).add (measurable_snd.pow_const 2)).inv.mul
                ((hΩ_props b).1.comp ((measurable_fst.div hrad_m).prodMk (measurable_snd.div hrad_m))))
              measurable_const
          exact h1.mul ((hw_cd.continuous.measurable.indicator hUE_meas).comp (measurable_const.sub measurable_id))
        exact (hSann_int.const_mul M_K).mono' (hm_od.indicator hAnn_m).aestronglyMeasurable (Eventually.of_forall hAnn_pt)
      have hT_split : T_od b = (∫ z in Sn_set, (rad z)⁻¹ ^ 2 * Ω_fn b z * Set.indicator UE w (a - z)) +
          ∫ z, Set.indicator Ann (fun z => oddKernel (Ω_fn b) ε z * Set.indicator UE w (a - z)) z := by
        calc T_od b = ∫ z, (Set.indicator Sn_set (fun z => (rad z)⁻¹ ^ 2 * Ω_fn b z * Set.indicator UE w (a - z)) z +
                Set.indicator Ann (fun z => oddKernel (Ω_fn b) ε z * Set.indicator UE w (a - z)) z) :=
              congrArg (fun f => ∫ z, f z) (funext h_od_eq)
          _ = (∫ z, Set.indicator Sn_set (fun z => (rad z)⁻¹ ^ 2 * Ω_fn b z * Set.indicator UE w (a - z)) z) +
                ∫ z, Set.indicator Ann (fun z => oddKernel (Ω_fn b) ε z * Set.indicator UE w (a - z)) z :=
              integral_add ((integrable_indicator_iff hSn_m).2 (hterm_Main_int b).2) hint_ann
          _ = _ := by rw [integral_indicator hSn_m]
      have hAnn_le : |∫ z, Set.indicator Ann (fun z => oddKernel (Ω_fn b) ε z * Set.indicator UE w (a - z)) z| ≤ M_K * S_ann := by
        rw [← integral_const_mul, ← Real.norm_eq_abs]
        exact (MeasureTheory.norm_integral_le_integral_norm _).trans
          (integral_mono hint_ann.norm (hSann_int.const_mul M_K) hAnn_pt)
      have hsub_eq : (∫ z in Sn_set, (rad z)⁻¹ ^ 2 * Ω_fn b z * Set.indicator UE w (a - z)) =
          T_od b - ∫ z, Set.indicator Ann (fun z => oddKernel (Ω_fn b) ε z * Set.indicator UE w (a - z)) z := by linarith
      rw [hsub_eq]; exact (abs_sub _ _).trans (add_le_add le_rfl hAnn_le)
    calc |∑ b : Fin t → Bool, (-coeff b) * ∫ z in Sn_set, (rad z)⁻¹ ^ 2 * Ω_fn b z * Set.indicator UE w (a - z)|
        ≤ ∑ b : Fin t → Bool, |(-coeff b) * ∫ z in Sn_set, (rad z)⁻¹ ^ 2 * Ω_fn b z * Set.indicator UE w (a - z)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ b : Fin t → Bool, (Mp * P_G) * (|T_od b| + M_K * S_ann) :=
          Finset.sum_le_sum fun b _ => by
            rw [abs_mul, abs_neg]; exact mul_le_mul (hcoeff_bd b) (hterm_b b) (abs_nonneg _) (by positivity)
      _ = (Mp * P_G) * ∑ b : Fin t → Bool, (|T_od b| + M_K * S_ann) := (Finset.mul_sum ..).symm
  -- (3) Bound NEAR remainder `|∫ z in Sn_set, Rem z|`
  have hRem_le : |∫ z in Sn_set, Rem z| ≤ (M_K * Mp * ((t : ℝ) + 1) * (2 : ℝ) ^ t * P_G) * (2 * π * |w a| + S_near) := by
    have hKnear_all := integrable_inv_rad_ball hr₀_pos hr₀_lt1.le
    have hKnear_m : Measurable K_near_fn :=
      Measurable.ite (measurableSet_lt hrad_m measurable_const) hrad_m.inv measurable_const
    have hSnear_int : Integrable (fun z => K_near_fn z * Set.indicator UE (fun b => |w b|) (a - z)) volume := by
      refine (hKnear_all.1.const_mul Mw).mono'
        (hKnear_m.mul ((hw_cd.continuous.abs.measurable.indicator hUE_meas).comp (measurable_const.sub measurable_id))).aestronglyMeasurable
        (Eventually.of_forall fun z => ?_)
      have hnn : 0 ≤ K_near_fn z := by dsimp only [K_near_fn]; split_ifs <;> positivity [rad_nonneg z]
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn, mul_comm Mw]
      refine mul_le_mul_of_nonneg_left ?_ hnn
      by_cases hm : a - z ∈ UE
      · rw [Set.indicator_of_mem hm, abs_abs]; exact hMw _ hm
      · rw [Set.indicator_of_notMem hm, abs_zero]; exact hMw_nn
    have hdom_rem : IntegrableOn (fun z => (M_K * Mp * ((t : ℝ) + 1) * (2 : ℝ) ^ t * P_G) *
        (K_near_fn z * |w a| + K_near_fn z * Set.indicator UE (fun b => |w b|) (a - z))) Sn_set volume :=
      ((hKnear_all.1.mul_const |w a|).add hSnear_int).integrableOn.const_mul _
    have hpt_rem : ∀ z ∈ Sn_set, ‖Rem z‖ ≤ (M_K * Mp * ((t : ℝ) + 1) * (2 : ℝ) ^ t * P_G) *
        (K_near_fn z * |w a| + K_near_fn z * Set.indicator UE (fun b => |w b|) (a - z)) := fun z hz => by
      have hr_pos : 0 < rad z := hε_pos.trans hz.1
      have hK_bd : |K z| ≤ M_K * (rad z)⁻¹ ^ (t + 2) := by
        rw [hK_near z hr_pos hz.2, abs_mul, abs_of_nonneg (pow_nonneg (inv_nonneg.2 hr_pos.le) _), mul_comm]
        exact mul_le_mul_of_nonneg_right (hΦ_bd z) (pow_nonneg (inv_nonneg.2 hr_pos.le) _)
      have hKn_eq : K_near_fn z = (rad z)⁻¹ := by dsimp only [K_near_fn]; simp only [hz.2, ↓reduceIte]
      have hz2_le : |z.2| ≤ rad z := by
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg z.1])
      by_cases haz : a.2 - z.2 ∈ E
      · have hmem : a - z ∈ UE := ⟨trivial, haz⟩
        have hrem_split : Rem z =
            K z * (p (a.2 - z.2) - p a.2) * (∏ r : Fin t, (g r a - g r (a - z))) * (w a - Set.indicator UE w (a - z)) +
            K z * p a.2 * ((∏ r : Fin t, (g r a - g r (a - z))) - P_lin z) * (w a - Set.indicator UE w (a - z)) := by
          dsimp only [Rem, h_intg, Main]; rw [Set.indicator_of_mem hmem]; ring
        have hprod_le : |∏ r : Fin t, (g r a - g r (a - z))| ≤ (2 : ℝ) ^ t * P_G * rad z ^ t := by
          rw [Finset.abs_prod]
          calc ∏ r : Fin t, |g r a - g r (a - z)|
              ≤ ∏ r : Fin t, (2 * G r * rad z) :=
                prod_le_prod_nonneg (fun _ _ => abs_nonneg _) fun r _ =>
                  (diff_le_and_taylor2_cylE hlo (hG r) (hg_cd r) (hg_bd r) ha.2 haz hz.2).1
            _ = (2 : ℝ) ^ t * P_G * rad z ^ t := by
                simp_rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]; rfl
        have htay_le : |(∏ r : Fin t, (g r a - g r (a - z))) - P_lin z| ≤
            (t : ℝ) * (2 : ℝ) ^ t * P_G * rad z ^ (t + 1) :=
          prod_diff_taylor_cylE hlo t hG hg_cd hg_bd ha.2 haz hz.2
        have hplip : |p (a.2 - z.2) - p a.2| ≤ Mp * rad z := by
          have h1 := hp_lip (a.2 - z.2) a.2
          rw [show a.2 - z.2 - a.2 = -z.2 by ring, abs_neg] at h1
          exact h1.trans (mul_le_mul_of_nonneg_left hz2_le hMp)
        have hw_le : |w a - Set.indicator UE w (a - z)| ≤ |w a| + Set.indicator UE (fun b => |w b|) (a - z) := by
          rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem]; exact abs_sub _ _
        rw [hrem_split, Real.norm_eq_abs]
        have ht1 : |K z * (p (a.2 - z.2) - p a.2) * (∏ r : Fin t, (g r a - g r (a - z))) * (w a - Set.indicator UE w (a - z))| ≤
            M_K * Mp * (2 : ℝ) ^ t * P_G * (rad z)⁻¹ * (|w a| + Set.indicator UE (fun b => |w b|) (a - z)) := by
          rw [abs_mul, abs_mul, abs_mul]
          have h1 := mul_le_mul (mul_le_mul (mul_le_mul hK_bd hplip (abs_nonneg _) (by positivity))
            hprod_le (abs_nonneg _) (by positivity)) hw_le (abs_nonneg _) (by positivity)
          refine h1.trans_eq ?_
          calc M_K * (rad z)⁻¹ ^ (t + 2) * (Mp * rad z) * ((2 : ℝ) ^ t * P_G * rad z ^ t) *
                  (|w a| + Set.indicator UE (fun b => |w b|) (a - z))
              = M_K * Mp * (2 : ℝ) ^ t * P_G * ((rad z)⁻¹ ^ (t + 2) * rad z * rad z ^ t) *
                  (|w a| + Set.indicator UE (fun b => |w b|) (a - z)) := by ring
            _ = _ := by rw [inv_rad_pow_mul' hr_pos t]
        have ht2 : |K z * p a.2 * ((∏ r : Fin t, (g r a - g r (a - z))) - P_lin z) * (w a - Set.indicator UE w (a - z))| ≤
            M_K * Mp * (t : ℝ) * (2 : ℝ) ^ t * P_G * (rad z)⁻¹ * (|w a| + Set.indicator UE (fun b => |w b|) (a - z)) := by
          rw [abs_mul, abs_mul, abs_mul]
          have h1 := mul_le_mul (mul_le_mul (mul_le_mul hK_bd (hp_bd a.2) (abs_nonneg _) (by positivity))
            htay_le (abs_nonneg _) (by positivity)) hw_le (abs_nonneg _) (by positivity)
          refine h1.trans_eq ?_
          calc M_K * (rad z)⁻¹ ^ (t + 2) * Mp * ((t : ℝ) * (2 : ℝ) ^ t * P_G * rad z ^ (t + 1)) *
                  (|w a| + Set.indicator UE (fun b => |w b|) (a - z))
              = M_K * Mp * (t : ℝ) * (2 : ℝ) ^ t * P_G * ((rad z)⁻¹ ^ (t + 2) * rad z ^ (t + 1)) *
                  (|w a| + Set.indicator UE (fun b => |w b|) (a - z)) := by ring
            _ = _ := by rw [inv_rad_pow_mul hr_pos t]
        exact (abs_add_le _ _).trans ((add_le_add ht1 ht2).trans_eq (by rw [hKn_eq]; ring))
      · have hnotmem : a - z ∉ UE := fun h => haz h.2
        have hrem_eq : Rem z = -(K z * p a.2 * P_lin z * w a) := by
          dsimp only [Rem, h_intg, Main]; rw [hp_zero_E _ haz, Set.indicator_of_notMem hnotmem]; ring
        have hpa_le : |p a.2| ≤ Mp * rad z := by
          have h1 := hp_lip a.2 (a.2 - z.2)
          rw [hp_zero_E _ haz, sub_zero, show a.2 - (a.2 - z.2) = z.2 by ring] at h1
          exact h1.trans (mul_le_mul_of_nonneg_left hz2_le hMp)
        have hPlin_le : |P_lin z| ≤ (2 : ℝ) ^ t * P_G * rad z ^ t := by
          dsimp only [P_lin]
          calc |∑ b : Fin t → Bool, _|
              ≤ ∑ b : Fin t → Bool, |(∏ r : Fin t, if b r then dxyAux 0 1 (g r) a else dxyAux 1 0 (g r) a) *
                  (∏ r : Fin t, if b r then z.2 else z.1)| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _b : Fin t → Bool, (P_G * rad z ^ t) := Finset.sum_le_sum fun b _ => by
                rw [abs_mul, Finset.abs_prod, Finset.abs_prod]
                refine mul_le_mul (prod_le_prod_nonneg (fun _ _ => abs_nonneg _) fun r _ => by
                    cases b r
                    · exact hg_dxy1 r 1 0 rfl a ha
                    · exact hg_dxy1 r 0 1 rfl a ha) ?_ (Finset.prod_nonneg fun _ _ => abs_nonneg _) hPG_nn
                calc ∏ r : Fin t, |if b r then z.2 else z.1|
                    ≤ ∏ _r : Fin t, rad z :=
                      prod_le_prod_nonneg (fun _ _ => abs_nonneg _) fun r _ => by
                        cases b r
                        · simp only [Bool.false_eq_true, ↓reduceIte]; rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg z.2])
                        · exact hz2_le
                  _ = rad z ^ t := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
            _ = (2 : ℝ) ^ t * P_G * rad z ^ t := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
                  nsmul_eq_mul]; push_cast; ring
        rw [hrem_eq, Real.norm_eq_abs, abs_neg, abs_mul, abs_mul, abs_mul]
        have h1 := mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul hK_bd hpa_le (abs_nonneg _) (by positivity))
          hPlin_le (abs_nonneg _) (by positivity)) (abs_nonneg (w a))
        have h2 : M_K * (rad z)⁻¹ ^ (t + 2) * (Mp * rad z) * ((2 : ℝ) ^ t * P_G * rad z ^ t) * |w a| =
            M_K * Mp * (2 : ℝ) ^ t * P_G * (K_near_fn z * |w a|) := by
          rw [hKn_eq]; calc _ = M_K * Mp * (2 : ℝ) ^ t * P_G * ((rad z)⁻¹ ^ (t + 2) * rad z * rad z ^ t) * |w a| := by ring
            _ = _ := by rw [inv_rad_pow_mul' hr_pos t]; ring
        rw [h2] at h1
        have hnn1 : 0 ≤ K_near_fn z * |w a| := mul_nonneg (by rw [hKn_eq]; positivity) (abs_nonneg _)
        have hnn2 : 0 ≤ K_near_fn z * Set.indicator UE (fun b => |w b|) (a - z) :=
          mul_nonneg (by rw [hKn_eq]; positivity) (Set.indicator_nonneg (fun _ _ => abs_nonneg _) _)
        have h1_le : (1 : ℝ) ≤ (t : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) t]
        calc |K z| * |p a.2| * |P_lin z| * |w a|
            ≤ (M_K * Mp * (1 : ℝ) * (2 : ℝ) ^ t * P_G) * (K_near_fn z * |w a|) := by linarith
          _ ≤ (M_K * Mp * ((t : ℝ) + 1) * (2 : ℝ) ^ t * P_G) *
                (K_near_fn z * |w a| + K_near_fn z * Set.indicator UE (fun b => |w b|) (a - z)) :=
              mul_le_mul (by nlinarith [show 0 ≤ M_K * Mp * (2 : ℝ) ^ t * P_G by positivity]) (by linarith) hnn1 (by positivity)
    calc |∫ z in Sn_set, Rem z| = ‖∫ z in Sn_set, Rem z‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ z in Sn_set, ‖Rem z‖ := MeasureTheory.norm_integral_le_integral_norm _
      _ ≤ ∫ z in Sn_set, (M_K * Mp * ((t : ℝ) + 1) * (2 : ℝ) ^ t * P_G) *
            (K_near_fn z * |w a| + K_near_fn z * Set.indicator UE (fun b => |w b|) (a - z)) :=
          integral_mono_ae hRem_int.norm hdom_rem (by filter_upwards [ae_restrict_mem hSn_m] with z hz; exact hpt_rem z hz)
      _ = (M_K * Mp * ((t : ℝ) + 1) * (2 : ℝ) ^ t * P_G) * ((∫ z in Sn_set, K_near_fn z) * |w a| +
            ∫ z in Sn_set, K_near_fn z * Set.indicator UE (fun b => |w b|) (a - z)) := by
          rw [integral_const_mul, integral_add (hKnear_all.1.mul_const _).integrableOn hSnear_int.integrableOn, integral_mul_const]
      _ ≤ (M_K * Mp * ((t : ℝ) + 1) * (2 : ℝ) ^ t * P_G) * (2 * π * |w a| + S_near) := by
          refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
          · refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
            exact (setIntegral_le_integral hKnear_all.1 (Eventually.of_forall fun z => by
              dsimp only [K_near_fn]; split_ifs <;> positivity [rad_nonneg z])).trans hKnear_all.2
          · exact setIntegral_le_integral hSnear_int (Eventually.of_forall fun z =>
              mul_nonneg (by dsimp only [K_near_fn]; split_ifs <;> positivity [rad_nonneg z])
                (Set.indicator_nonneg (fun _ _ => abs_nonneg _) _))
  -- Combine FAR + NEAR (Rem + Main)
  have hFn_split : (∫ z in S ∩ {z | ε < rad z}, h_intg z) = (∫ z in Sn_set, h_intg z) + (∫ z in Sf_set, h_intg z) := by
    rw [hunion, setIntegral_union hdisj hSf_m hint_Sn hint_Sf]
  have hSn_split : (∫ z in Sn_set, h_intg z) = (∫ z in Sn_set, Rem z) + (∫ z in Sn_set, Main z) := by
    rw [← integral_add hRem_int hMain_int]; congr 1; ext z; dsimp only [Rem]; ring
  rw [hFn_split, hSn_split]
  have h1 := (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hRem_le hMain_le)) hFar_le)
  linarith

private lemma l2_const_mul_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {u : α → ℝ} {c B : ℝ} (_hc : 0 ≤ c) (_hB : 0 ≤ B)
    (hu : MemLp u 2 μ) (hle : ∫ a, u a ^ 2 ∂μ ≤ B ^ 2) :
    MemLp (fun a => c * u a) 2 μ ∧ ∫ a, (c * u a) ^ 2 ∂μ ≤ (c * B) ^ 2 := by
  refine ⟨hu.const_mul c, ?_⟩
  have heq : (fun a => (c * u a) ^ 2) = fun a => c ^ 2 * u a ^ 2 := by ext a; ring
  rw [heq, integral_const_mul, mul_pow]
  exact mul_le_mul_of_nonneg_left hle (sq_nonneg c)

private lemma l2_add_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {u v : α → ℝ} {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hu : MemLp u 2 μ) (hv : MemLp v 2 μ)
    (hu_le : ∫ a, u a ^ 2 ∂μ ≤ A ^ 2) (hv_le : ∫ a, v a ^ 2 ∂μ ≤ B ^ 2) :
    MemLp (fun a => u a + v a) 2 μ ∧ ∫ a, (u a + v a) ^ 2 ∂μ ≤ (A + B) ^ 2 := by
  have huv : MemLp (fun a => u a + v a) 2 μ := hu.add hv
  refine ⟨huv, ?_⟩
  have hnorm_sq : ∀ {f : α → ℝ} (hf : MemLp f 2 μ), ‖hf.toLp f‖ ^ 2 = ∫ a, f a ^ 2 ∂μ := fun hf => by
    rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp] with a ha
    rw [ha, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  have hnu : ‖hu.toLp u‖ ≤ A := by
    have h := Real.sqrt_le_sqrt (show ‖hu.toLp u‖ ^ 2 ≤ A ^ 2 by rw [hnorm_sq]; exact hu_le)
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq hA] at h
  have hnv : ‖hv.toLp v‖ ≤ B := by
    have h := Real.sqrt_le_sqrt (show ‖hv.toLp v‖ ^ 2 ≤ B ^ 2 by rw [hnorm_sq]; exact hv_le)
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq hB] at h
  have hsum_eq : huv.toLp (fun a => u a + v a) = hu.toLp u + hv.toLp v :=
    MeasureTheory.MemLp.toLp_add hu hv
  have hnuv : ‖huv.toLp (fun a => u a + v a)‖ ≤ A + B := by
    rw [hsum_eq]; exact (norm_add_le _ _).trans (add_le_add hnu hnv)
  rw [← hnorm_sq huv]
  exact pow_le_pow_left₀ (norm_nonneg _) hnuv 2

private lemma l2_sum_le {α ι : Type*} [MeasurableSpace α] [DecidableEq ι] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} {B : ι → ℝ} (hB : ∀ i ∈ s, 0 ≤ B i)
    (hf : ∀ i ∈ s, MemLp (f i) 2 μ ∧ ∫ a, f i a ^ 2 ∂μ ≤ B i ^ 2) :
    MemLp (fun a => ∑ i ∈ s, f i a) 2 μ ∧
    ∫ a, (∑ i ∈ s, f i a) ^ 2 ∂μ ≤ (∑ i ∈ s, B i) ^ 2 := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨MemLp.zero, ?_⟩; simp
  | insert i s hi ih =>
    have hsub := ih (fun j hj => hB j (Finset.mem_insert_of_mem hj)) (fun j hj => hf j (Finset.mem_insert_of_mem hj))
    have hfi := hf i (Finset.mem_insert_self i s)
    have hres := l2_add_le (hB i (Finset.mem_insert_self i s))
      (Finset.sum_nonneg fun j hj => hB j (Finset.mem_insert_of_mem hj)) hfi.1 hsub.1 hfi.2 hsub.2
    have heq : (fun a => ∑ j ∈ insert i s, f j a) = fun a => f i a + ∑ j ∈ s, f j a := by
      ext a; exact Finset.sum_insert hi
    have hsq : (fun a => (∑ j ∈ insert i s, f j a) ^ 2) = fun a => (f i a + ∑ j ∈ s, f j a) ^ 2 := by
      ext a; rw [Finset.sum_insert hi]
    rw [heq, hsq, Finset.sum_insert hi]; exact hres

/-- **Core Period-Uniform Singular Integral `L²(cyl)` Bound (`odd_tail_L2_bound`):**
Bounds `a ↦ ∫ z in univ ×ˢ [-2 hi, 2 hi], K z * p (a.2 - z.2) * (∏ r : Fin t, (g r a - g r (a - z))) * (w a - w (a - z))`
in `L²(cylμ (2πN) lo hi)` with constant independent of `N ≥ N₀ > 0`, `t`, `K`, `p`, `g`, `w`! -/
theorem odd_tail_L2_bound {lo hi N₀ : ℝ} (hlo : 0 < lo) (hlt : lo < hi) (hN₀ : 0 < N₀) :
    ∃ C_si > 0, ∀ (N : ℝ), N₀ ≤ N →
      ∀ (t : ℕ) (K Φ : ℝ × ℝ → ℝ) (M_K M_far : ℝ),
        0 ≤ M_K → 0 ≤ M_far →
        Measurable K → Measurable Φ →
        (∀ u : ℝ × ℝ, |Φ u| ≤ M_K) →
        (∀ u : ℝ × ℝ, Φ (-u) = (-1 : ℝ) ^ (t + 1) * Φ u) →
        (∀ {s : ℝ}, 0 < s → ∀ u : ℝ × ℝ, Φ (s • u) = Φ u) →
        (∀ z : ℝ × ℝ, 0 < rad z → rad z < bandRad lo → K z = (rad z)⁻¹ ^ (t + 2) * Φ z) →
        IntegrableOn K (((univ : Set ℝ) ×ˢ Icc (-(2 * hi)) (2 * hi)) ∩ {z | bandRad lo ≤ rad z}) volume →
        (∫ z in (((univ : Set ℝ) ×ˢ Icc (-(2 * hi)) (2 * hi)) ∩ {z | bandRad lo ≤ rad z}), |K z|) ≤ M_far →
        ∀ (p : ℝ → ℝ) (Mp : ℝ), 0 ≤ Mp →
          ContDiff ℝ (1 : ℕ) p → (∀ y, |y| ∉ Ioo lo hi → p y = 0) →
          (∀ y, |p y| ≤ Mp) → (∀ y, |deriv p y| ≤ Mp) →
          ∀ (g : Fin t → ℝ × ℝ → ℝ) (G : Fin t → ℝ),
            (∀ r, 0 ≤ G r) → (∀ r, ContDiff ℝ (2 : ℕ) (g r)) →
            (∀ r, ∀ k ≤ 2, ∀ q ∈ (univ : Set ℝ) ×ˢ cylE lo hi, ‖iteratedFDeriv ℝ k (g r) q‖ ≤ G r) →
            ∀ (w : ℝ × ℝ → ℝ), ContDiff ℝ (1 : ℕ) w →
              (∀ x y : ℝ, w (x + 2 * π * N, y) = w (x, y)) →
              let μ := cylμ (2 * π * N) lo hi
              let S := (univ : Set ℝ) ×ˢ Icc (-(2 * hi)) (2 * hi)
              let F : ℝ × ℝ → ℝ := fun a =>
                ∫ z in S, K z * p (a.2 - z.2) * (∏ r : Fin t, (g r a - g r (a - z))) * (w a - w (a - z))
              ∫ a, F a ^ 2 ∂μ ≤
                (C_si * (M_K + M_far) * Mp * ((t : ℝ) + 1) * (4 : ℝ) ^ t * (∏ r : Fin t, G r)) ^ 2 *
                  ∫ a, w a ^ 2 ∂μ := by
  let r₀ : ℝ := bandRad lo
  have hr₀_pos : 0 < r₀ := bandRad_pos hlo
  have hr₀_lt1 : r₀ < 1 := bandRad_lt_one
  have hr₀_half : r₀ ≤ 1 / 2 := min_le_left _ _
  let C_od : ℝ := 8 * π * √(2 * (Nat.ceil (1 / (2 * π * N₀)) : ℝ) + 1)
  have hC_od_pos : 0 < C_od := by dsimp only [C_od]; positivity
  let C_ann : ℝ := π / r₀ ^ 2
  have hC_ann_pos : 0 < C_ann := by dsimp only [C_ann]; positivity
  let C_si : ℝ := 8 * (C_od + C_ann + 4 * π + 2)
  have hC_si_pos : 0 < C_si := by dsimp only [C_si]; positivity
  refine ⟨C_si, hC_si_pos, fun N hN_ge t K Φ M_K M_far hMK hMfar hK_m hΦ_m hΦ_bd hΦ_par hΦ_hom hK_near hK_far_int hK_far_le p Mp hMp hp_cd hp_zero hp_bd hp'_bd g G hG hg_cd hg_bd w hw_cd hw_per => ?_⟩
  intro μ S F
  have hN_pos : 0 < N := lt_of_lt_of_le hN₀ hN_ge
  have hP_pos : 0 < 2 * π * N := by positivity
  have : IsFiniteMeasure μ := isFiniteMeasure_cylμ hP_pos hlo hlt
  have hE_meas : MeasurableSet (cylE lo hi) := cylE_measurableSet lo hi
  have hS_meas : MeasurableSet S := MeasurableSet.univ.prod measurableSet_Icc
  have hrad_m : Measurable rad :=
    Real.continuous_sqrt.measurable.comp ((measurable_fst.pow_const 2).add (measurable_snd.pow_const 2))
  let E : Set ℝ := cylE lo hi
  let UE : Set (ℝ × ℝ) := (univ : Set ℝ) ×ˢ E
  let W_L2 : ℝ := √(∫ a, w a ^ 2 ∂μ)
  have hW_nn : 0 ≤ W_L2 := Real.sqrt_nonneg _
  have hw_mem : MemLp w 2 μ := by
    obtain ⟨Mw, hMw_nn, hMw⟩ := exists_bound_periodic_cylE hP_pos hlo hlt hw_cd.continuous hw_per
    refine MemLp.of_bound hw_cd.continuous.aestronglyMeasurable Mw ?_
    dsimp only [μ]; rw [cylμ_eq_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod hE_meas)] with q hq
    rw [Real.norm_eq_abs]; exact hMw q ⟨trivial, hq.2⟩
  have hw_sq_int : Integrable (fun a => w a ^ 2) μ :=
    (memLp_two_iff_integrable_sq hw_mem.aestronglyMeasurable).1 hw_mem
  have hw_per' : ∀ a : ℝ × ℝ, w (a.1 + 2 * π * N, a.2) = w a := fun a => hw_per a.1 a.2
  let P_G : ℝ := ∏ r : Fin t, G r
  have hPG_nn : 0 ≤ P_G := Finset.prod_nonneg fun r _ => hG r
  set B_tot : ℝ := C_si * (M_K + M_far) * Mp * ((t : ℝ) + 1) * (4 : ℝ) ^ t * P_G * W_L2
  have hB_tot_nn : 0 ≤ B_tot := by dsimp only [B_tot]; positivity
  -- Schur bounds independent of `n`
  let K_far_fn : ℝ × ℝ → ℝ := Set.indicator (S ∩ {z | r₀ ≤ rad z}) (fun z => |K z|)
  have hKfar_m : Measurable K_far_fn := hK_m.abs.indicator (hS_meas.inter (measurableSet_le measurable_const hrad_m))
  have hKfar_int : Integrable K_far_fn volume :=
    (integrable_indicator_iff (hS_meas.inter (measurableSet_le measurable_const hrad_m))).2 hK_far_int.norm
  have hKfar_le : ∫ z : ℝ × ℝ, K_far_fn z ≤ M_far := by
    rw [integral_indicator (hS_meas.inter (measurableSet_le measurable_const hrad_m))]; exact hK_far_le
  obtain ⟨_, hS_far_sq, hS_far_le⟩ := schur_L1_cyl hKfar_m (fun z => Set.indicator_nonneg (fun _ _ => abs_nonneg _) z)
    hKfar_int hMfar hKfar_le hN_pos hE_meas hw_per' hw_mem.aestronglyMeasurable hw_sq_int
  let S_far : ℝ × ℝ → ℝ := fun a => ∫ z : ℝ × ℝ, K_far_fn z * Set.indicator UE (fun b => |w b|) (a - z)
  let K_near_fn : ℝ × ℝ → ℝ := fun z => if rad z < r₀ then (rad z)⁻¹ else 0
  have hKnear_m : Measurable K_near_fn := Measurable.ite (measurableSet_lt hrad_m measurable_const) hrad_m.inv measurable_const
  have hKnear_all := integrable_inv_rad_ball hr₀_pos hr₀_lt1.le
  obtain ⟨_, hS_near_sq, hS_near_le⟩ := schur_L1_cyl hKnear_m
    (fun z => by dsimp only [K_near_fn]; split_ifs <;> positivity [rad_nonneg z])
    hKnear_all.1 (by positivity) hKnear_all.2 hN_pos hE_meas hw_per' hw_mem.aestronglyMeasurable hw_sq_int
  let S_near : ℝ × ℝ → ℝ := fun a => ∫ z : ℝ × ℝ, K_near_fn z * Set.indicator UE (fun b => |w b|) (a - z)
  let K_ann_fn : ℝ × ℝ → ℝ := fun z => if r₀ ≤ rad z ∧ rad z < 1 then (rad z)⁻¹ ^ 2 else 0
  have hKann_m : Measurable K_ann_fn :=
    Measurable.ite ((measurableSet_le measurable_const hrad_m).inter (measurableSet_lt hrad_m measurable_const))
      (hrad_m.inv.pow_const 2) measurable_const
  have hKann_all := integrable_annulus_inv_sq hr₀_pos hr₀_half
  obtain ⟨_, hS_ann_sq, hS_ann_le⟩ := schur_L1_cyl hKann_m (fun z => by dsimp only [K_ann_fn]; split_ifs <;> positivity)
    hKann_all.1 hC_ann_pos.le hKann_all.2 hN_pos hE_meas hw_per' hw_mem.aestronglyMeasurable hw_sq_int
  let S_ann : ℝ × ℝ → ℝ := fun a => ∫ z : ℝ × ℝ, K_ann_fn z * Set.indicator UE (fun b => |w b|) (a - z)
  -- `L²` bounds for `|w|`, `S_far`, `S_near`, `S_ann`
  have hw_abs_m : MemLp (fun a => |w a|) 2 μ := hw_mem.abs
  have hw_abs_le : ∫ a, |w a| ^ 2 ∂μ ≤ W_L2 ^ 2 := by
    simp_rw [sq_abs]; exact (Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)).ge
  have hSf_m : MemLp S_far 2 μ := (memLp_two_iff_integrable_sq
    ((Real.continuous_sqrt.comp_aestronglyMeasurable hS_far_sq.aestronglyMeasurable).congr
      (Eventually.of_forall fun a => Real.sqrt_sq (integral_nonneg fun z =>
        mul_nonneg (Set.indicator_nonneg (fun _ _ => abs_nonneg _) z)
          (Set.indicator_nonneg (fun _ _ => abs_nonneg _) _))))).2 hS_far_sq
  have hSf_le : ∫ a, S_far a ^ 2 ∂μ ≤ (M_far * W_L2) ^ 2 :=
    hS_far_le.trans_eq (by dsimp only [W_L2, μ, cylμ]; rw [mul_pow, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)])
  have hSn_m' : MemLp S_near 2 μ := (memLp_two_iff_integrable_sq
    ((Real.continuous_sqrt.comp_aestronglyMeasurable hS_near_sq.aestronglyMeasurable).congr
      (Eventually.of_forall fun a => Real.sqrt_sq (integral_nonneg fun z =>
        mul_nonneg (by dsimp only [K_near_fn]; split_ifs <;> positivity [rad_nonneg z])
          (Set.indicator_nonneg (fun _ _ => abs_nonneg _) _))))).2 hS_near_sq
  have hSn_le : ∫ a, S_near a ^ 2 ∂μ ≤ (2 * π * W_L2) ^ 2 :=
    hS_near_le.trans_eq (by dsimp only [W_L2, μ, cylμ]; rw [mul_pow (2 * π), Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)])
  have hSa_m : MemLp S_ann 2 μ := (memLp_two_iff_integrable_sq
    ((Real.continuous_sqrt.comp_aestronglyMeasurable hS_ann_sq.aestronglyMeasurable).congr
      (Eventually.of_forall fun a => Real.sqrt_sq (integral_nonneg fun z =>
        mul_nonneg (by dsimp only [K_ann_fn]; split_ifs <;> positivity)
          (Set.indicator_nonneg (fun _ _ => abs_nonneg _) _))))).2 hS_ann_sq
  have hSa_le : ∫ a, S_ann a ^ 2 ∂μ ≤ (C_ann * W_L2) ^ 2 :=
    hS_ann_le.trans_eq (by dsimp only [W_L2, μ, cylμ]; rw [mul_pow, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)])
  let Ω_fn : (Fin t → Bool) → ℝ × ℝ → ℝ := fun b u =>
    if u = 0 then 0 else Φ u * (∏ r : Fin t, (if b r then u.2 else u.1) / rad u)
  have hΩ_props : ∀ b : Fin t → Bool,
      Measurable (Ω_fn b) ∧ (∀ u, Ω_fn b (-u) = -Ω_fn b u) ∧ (∀ u, |Ω_fn b u| ≤ M_K) := by
    intro b
    refine ⟨Measurable.ite (measurableSet_singleton 0) measurable_const
      (hΦ_m.mul (Finset.measurable_fun_prod _ fun r _ =>
        ((show Measurable (fun u : ℝ × ℝ => if b r then u.2 else u.1) by
          cases b r; exact measurable_fst; exact measurable_snd).div hrad_m))),
      fun u => ?_, fun u => ?_⟩
    · by_cases hu : u = 0
      · subst hu; simp [Ω_fn]
      · have hne : -u ≠ 0 := neg_ne_zero.2 hu
        simp only [Ω_fn, hu, hne, ↓reduceIte, rad_neg, hΦ_par u]
        have hprod_neg : ∏ r : Fin t, (if b r then (-u).2 else (-u).1) / rad u =
            (-1 : ℝ) ^ t * ∏ r : Fin t, (if b r then u.2 else u.1) / rad u := by
          have heq : ∀ r : Fin t, (if b r then (-u).2 else (-u).1) / rad u =
              (-1 : ℝ) * ((if b r then u.2 else u.1) / rad u) := fun r => by cases b r <;> simp [neg_div]
          simp_rw [heq, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        rw [hprod_neg]
        have hsign : (-1 : ℝ) ^ (t + 1) * (-1 : ℝ) ^ t = -1 := by
          rw [pow_succ]; calc (-1 : ℝ) ^ t * (-1) * (-1) ^ t = ((-1 : ℝ) ^ t * (-1) ^ t) * (-1) := by ring
            _ = ((-1 : ℝ) * (-1)) ^ t * (-1) := by rw [← mul_pow]
            _ = -1 := by norm_num
        calc (-1 : ℝ) ^ (t + 1) * Φ u * ((-1 : ℝ) ^ t * ∏ r : Fin t, (if b r then u.2 else u.1) / rad u)
            = ((-1 : ℝ) ^ (t + 1) * (-1 : ℝ) ^ t) * (Φ u * ∏ r : Fin t, (if b r then u.2 else u.1) / rad u) := by ring
          _ = _ := by rw [hsign]; ring
    · by_cases hu : u = 0
      · subst hu; simpa [Ω_fn] using hMK
      · simp only [Ω_fn, hu, ↓reduceIte, abs_mul, Finset.abs_prod]
        have hr_pos : 0 < rad u := rad_pos hu
        have hp_le1 : ∏ r : Fin t, |(if b r then u.2 else u.1) / rad u| ≤ 1 :=
          (prod_le_prod_nonneg (fun _ _ => abs_nonneg _) fun r _ => by
            rw [abs_div, abs_of_pos hr_pos, div_le_one hr_pos]
            cases b r
            · simp only [Bool.false_eq_true, ↓reduceIte]; rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg u.2])
            · simp only [↓reduceIte]; rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg u.1])).trans_eq (by simp)
        exact (mul_le_mul (hΦ_bd u) hp_le1 (Finset.prod_nonneg fun _ _ => abs_nonneg _) hMK).trans_eq (mul_one _)
  let h_intg : (ℝ × ℝ) → (ℝ × ℝ) → ℝ := fun a z =>
    K z * p (a.2 - z.2) * (∏ r : Fin t, (g r a - g r (a - z))) * (w a - w (a - z))
  -- Uniform `L²` bound on `Fn a` for each `n : ℕ`
  have hFn_L2 : ∀ n : ℕ,
      ∫⁻ a, ENNReal.ofReal ((∫ z in S ∩ {z | r₀ / ((n : ℝ) + 2) < rad z}, h_intg a z) ^ 2) ∂μ ≤
        ENNReal.ofReal (B_tot ^ 2) := by
    intro n
    set ε : ℝ := r₀ / ((n : ℝ) + 2)
    have hε_pos : 0 < ε := by dsimp only [ε]; positivity
    have hε_lt : ε < r₀ := by
      dsimp only [ε]; rw [div_lt_iff₀ (by positivity)]
      have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      nlinarith
    let T_od : (Fin t → Bool) → ℝ × ℝ → ℝ := fun b a =>
      ∫ z : ℝ × ℝ, oddKernel (Ω_fn b) ε z * Set.indicator UE w (a - z)
    have hTod_l2 : ∀ b : Fin t → Bool,
        MemLp (fun a => |T_od b a|) 2 μ ∧ ∫ a, |T_od b a| ^ 2 ∂μ ≤ (C_od * M_K * W_L2) ^ 2 := fun b => by
      have hp := hΩ_props b
      have hres := conv_oddKernel_L2_cyl hp.1 hp.2.1 hMK hp.2.2 hε_pos (hε_lt.trans hr₀_lt1).le hN₀ hN_ge hE_meas hw_per'
        hw_mem.aestronglyMeasurable hw_sq_int
      have hm_abs : MemLp (fun a => |T_od b a|) 2 μ :=
        ((memLp_two_iff_integrable_sq hres.1).2 hres.2.1).abs
      refine ⟨hm_abs, ?_⟩
      simp_rw [sq_abs]
      refine hres.2.2.trans_eq ?_
      dsimp only [C_od, W_L2, μ, cylμ]
      have hsq1 : (8 * π * √(2 * (Nat.ceil (1 / (2 * π * N₀)) : ℝ) + 1) * M_K *
          √(∫ a, w a ^ 2 ∂(volume.restrict (Ioc 0 (2 * π * N))).prod (volume.restrict (cylE lo hi)))) ^ 2 =
          (8 * π * M_K) ^ 2 * (2 * (Nat.ceil (1 / (2 * π * N₀)) : ℝ) + 1) *
            ∫ a, w a ^ 2 ∂(volume.restrict (Ioc 0 (2 * π * N))).prod (volume.restrict (cylE lo hi)) := by
        rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity),
          Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
        ring
      exact hsq1.symm
    let c1 : ℝ := Mp * (2 : ℝ) ^ t * P_G
    let c2 : ℝ := M_K * Mp * ((t : ℝ) + 1) * (2 : ℝ) ^ t * P_G
    let c3 : ℝ := Mp * P_G
    have hc1_nn : 0 ≤ c1 := by dsimp only [c1]; positivity
    have hc2_nn : 0 ≤ c2 := by dsimp only [c2]; positivity
    have hc3_nn : 0 ≤ c3 := by dsimp only [c3]; positivity
    have h2pi_nn : (0 : ℝ) ≤ 2 * π := by positivity
    have hB1 := l2_const_mul_le hc1_nn (by positivity)
      (l2_add_le (by positivity) (by positivity)
        (l2_const_mul_le (c := M_far) hMfar hW_nn hw_abs_m hw_abs_le).1 hSf_m
        (l2_const_mul_le (c := M_far) hMfar hW_nn hw_abs_m hw_abs_le).2 hSf_le).1
      (l2_add_le (by positivity) (by positivity)
        (l2_const_mul_le (c := M_far) hMfar hW_nn hw_abs_m hw_abs_le).1 hSf_m
        (l2_const_mul_le (c := M_far) hMfar hW_nn hw_abs_m hw_abs_le).2 hSf_le).2
    have hB2 := l2_const_mul_le hc2_nn (by positivity)
      (l2_add_le (by positivity) (by positivity)
        (l2_const_mul_le (c := 2 * π) h2pi_nn hW_nn hw_abs_m hw_abs_le).1 hSn_m'
        (l2_const_mul_le (c := 2 * π) h2pi_nn hW_nn hw_abs_m hw_abs_le).2 hSn_le).1
      (l2_add_le (by positivity) (by positivity)
        (l2_const_mul_le (c := 2 * π) h2pi_nn hW_nn hw_abs_m hw_abs_le).1 hSn_m'
        (l2_const_mul_le (c := 2 * π) h2pi_nn hW_nn hw_abs_m hw_abs_le).2 hSn_le).2
    have hB3_sum := l2_sum_le (Finset.univ : Finset (Fin t → Bool))
      (f := fun b a => |T_od b a| + M_K * S_ann a)
      (B := fun _ => C_od * M_K * W_L2 + M_K * (C_ann * W_L2))
      (fun _ _ => by positivity)
      (fun b _ => l2_add_le (by positivity) (by positivity) (hTod_l2 b).1
        (l2_const_mul_le hMK (by positivity) hSa_m hSa_le).1
        (hTod_l2 b).2 (l2_const_mul_le hMK (by positivity) hSa_m hSa_le).2)
    have hB3 := l2_const_mul_le hc3_nn (by positivity) hB3_sum.1 hB3_sum.2
    have hB12 := l2_add_le (by positivity) (by positivity) hB1.1 hB2.1 hB1.2 hB2.2
    have hBMaj := l2_add_le (by positivity) (by positivity) hB12.1 hB3.1 hB12.2 hB3.2
    let Maj : ℝ × ℝ → ℝ := fun a =>
      c1 * (M_far * |w a| + S_far a) + c2 * (2 * π * |w a| + S_near a) +
      c3 * ∑ b : Fin t → Bool, (|T_od b a| + M_K * S_ann a)
    have hB_le : c1 * (M_far * W_L2 + M_far * W_L2) + c2 * (2 * π * W_L2 + 2 * π * W_L2) +
        c3 * ∑ _b : Fin t → Bool, (C_od * M_K * W_L2 + M_K * (C_ann * W_L2)) ≤ B_tot := by
      have hsum_val : ∑ _b : Fin t → Bool, (C_od * M_K * W_L2 + M_K * (C_ann * W_L2)) =
          (2 : ℝ) ^ t * ((C_od + C_ann) * M_K * W_L2) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
          nsmul_eq_mul]; push_cast; ring
      rw [hsum_val]
      have h2_le_4 : (2 : ℝ) ^ t ≤ (4 : ℝ) ^ t := pow_le_pow_left₀ (by norm_num) (by norm_num) t
      have ht1_ge : (1 : ℝ) ≤ (t : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) t]
      set Q : ℝ := Mp * (2 : ℝ) ^ t * P_G * W_L2
      have hQ_nn : 0 ≤ Q := by dsimp only [Q]; positivity
      have hb1 : c1 * (M_far * W_L2 + M_far * W_L2) ≤ 2 * (M_K + M_far) * ((t : ℝ) + 1) * Q := by
        have heq : c1 * (M_far * W_L2 + M_far * W_L2) = 2 * M_far * 1 * Q := by dsimp only [c1, Q]; ring
        rw [heq]
        exact mul_le_mul_of_nonneg_right (mul_le_mul (by linarith) ht1_ge zero_le_one (by linarith)) hQ_nn
      have hb2 : c2 * (2 * π * W_L2 + 2 * π * W_L2) ≤ (4 * π) * (M_K + M_far) * ((t : ℝ) + 1) * Q := by
        have heq : c2 * (2 * π * W_L2 + 2 * π * W_L2) = (4 * π) * M_K * ((t : ℝ) + 1) * Q := by dsimp only [c2, Q]; ring
        rw [heq]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) (by positivity)) hQ_nn
      have hb3 : c3 * ((2 : ℝ) ^ t * ((C_od + C_ann) * M_K * W_L2)) ≤
          (C_od + C_ann) * (M_K + M_far) * ((t : ℝ) + 1) * Q := by
        have heq : c3 * ((2 : ℝ) ^ t * ((C_od + C_ann) * M_K * W_L2)) =
            (C_od + C_ann) * M_K * 1 * Q := by dsimp only [c3, Q]; ring
        rw [heq]
        exact mul_le_mul_of_nonneg_right (mul_le_mul
          (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) ht1_ge zero_le_one (by positivity)) hQ_nn
      have hstep : (C_od + C_ann + 4 * π + 2) * (M_K + M_far) * ((t : ℝ) + 1) * Q ≤ B_tot := by
        have hL : (C_od + C_ann + 4 * π + 2) * (M_K + M_far) * ((t : ℝ) + 1) * Q =
            (C_od + C_ann + 4 * π + 2) * (M_K + M_far) * Mp * ((t : ℝ) + 1) * (2 : ℝ) ^ t * P_G * W_L2 := by
          dsimp only [Q]; ring
        have hR : B_tot = 8 * (C_od + C_ann + 4 * π + 2) * (M_K + M_far) * Mp * ((t : ℝ) + 1) * (4 : ℝ) ^ t * P_G * W_L2 := by
          dsimp only [B_tot, C_si]
        rw [hL, hR]
        have hfac_nn : 0 ≤ (C_od + C_ann + 4 * π + 2) * (M_K + M_far) * Mp * ((t : ℝ) + 1) := by positivity
        have htail_nn : 0 ≤ P_G * W_L2 := mul_nonneg hPG_nn hW_nn
        have h1 : (C_od + C_ann + 4 * π + 2) * (M_K + M_far) * Mp * ((t : ℝ) + 1) * (2 : ℝ) ^ t ≤
            8 * (C_od + C_ann + 4 * π + 2) * (M_K + M_far) * Mp * ((t : ℝ) + 1) * (4 : ℝ) ^ t := by
          have : (2 : ℝ) ^ t ≤ 8 * (4 : ℝ) ^ t := by linarith [h2_le_4, pow_nonneg (by norm_num : (0 : ℝ) ≤ 4) t]
          calc _ = ((C_od + C_ann + 4 * π + 2) * (M_K + M_far) * Mp * ((t : ℝ) + 1)) * (2 : ℝ) ^ t := by ring
            _ ≤ ((C_od + C_ann + 4 * π + 2) * (M_K + M_far) * Mp * ((t : ℝ) + 1)) * (8 * (4 : ℝ) ^ t) :=
                mul_le_mul_of_nonneg_left this hfac_nn
            _ = _ := by ring
        calc _ = ((C_od + C_ann + 4 * π + 2) * (M_K + M_far) * Mp * ((t : ℝ) + 1) * (2 : ℝ) ^ t) * (P_G * W_L2) := by ring
          _ ≤ (8 * (C_od + C_ann + 4 * π + 2) * (M_K + M_far) * Mp * ((t : ℝ) + 1) * (4 : ℝ) ^ t) * (P_G * W_L2) :=
              mul_le_mul_of_nonneg_right h1 htail_nn
          _ = _ := by ring
      linarith [hb1, hb2, hb3, hstep]
    have hMaj_int : Integrable (fun a => Maj a ^ 2) μ :=
      (memLp_two_iff_integrable_sq hBMaj.1.aestronglyMeasurable).1 hBMaj.1
    have hMaj_lint : ∫⁻ a, ENNReal.ofReal (Maj a ^ 2) ∂μ ≤ ENNReal.ofReal (B_tot ^ 2) := by
      rw [← ofReal_integral_eq_lintegral_ofReal hMaj_int (Eventually.of_forall fun _ => sq_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (hBMaj.2.trans (pow_le_pow_left₀ (by positivity) hB_le 2))
    refine (lintegral_mono_ae ?_).trans hMaj_lint
    dsimp only [μ]; rw [cylμ_eq_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod hE_meas)] with a ha
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← sq_abs (∫ z in S ∩ {z | ε < rad z}, h_intg a z)]
    exact pow_le_pow_left₀ (abs_nonneg _)
      (odd_tail_pointwise_maj hlo hlt hMK hMfar hε_pos hε_lt hK_m hΦ_m hΦ_bd hΦ_par hΦ_hom hK_near
        hK_far_int hK_far_le hMp hp_cd hp_zero hp_bd hp'_bd hG hg_cd hg_bd hP_pos hw_cd hw_per ⟨trivial, ha.2⟩) 2
  -- Joint measurability + Fatou's lemma as `n → ∞`
  have hjoint : Measurable (fun az : (ℝ × ℝ) × (ℝ × ℝ) => h_intg az.1 az.2) := by
    dsimp only [h_intg]
    have hm1 : Measurable (fun az : (ℝ × ℝ) × (ℝ × ℝ) => K az.2) := hK_m.comp measurable_snd
    have hm2 : Measurable (fun az : (ℝ × ℝ) × (ℝ × ℝ) => p (az.1.2 - az.2.2)) :=
      hp_cd.continuous.measurable.comp ((measurable_snd.comp measurable_fst).sub (measurable_snd.comp measurable_snd))
    have hm3 : Measurable (fun az : (ℝ × ℝ) × (ℝ × ℝ) => ∏ r : Fin t, (g r az.1 - g r (az.1 - az.2))) :=
      Finset.measurable_prod _ fun r _ =>
        ((hg_cd r).continuous.measurable.comp measurable_fst).sub
          ((hg_cd r).continuous.measurable.comp (measurable_fst.sub measurable_snd))
    have hm4 : Measurable (fun az : (ℝ × ℝ) × (ℝ × ℝ) => w az.1 - w (az.1 - az.2)) :=
      (hw_cd.continuous.measurable.comp measurable_fst).sub
        (hw_cd.continuous.measurable.comp (measurable_fst.sub measurable_snd))
    exact ((hm1.mul hm2).mul hm3).mul hm4
  have hFn_am : ∀ n : ℕ, AEMeasurable (fun a => ENNReal.ofReal ((∫ z in S ∩ {z | r₀ / ((n : ℝ) + 2) < rad z}, h_intg a z) ^ 2)) μ := fun n =>
    ((hjoint.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (S ∩ {z | r₀ / ((n : ℝ) + 2) < rad z}))).measurable.pow_const 2).aemeasurable.ennreal_ofReal
  have hF_lint : ∫⁻ a, ENNReal.ofReal (F a ^ 2) ∂μ ≤ ENNReal.ofReal (B_tot ^ 2) := by
    have hae_lim : ∀ᵐ a ∂μ, ENNReal.ofReal (F a ^ 2) =
        liminf (fun n : ℕ => ENNReal.ofReal ((∫ z in S ∩ {z | r₀ / ((n : ℝ) + 2) < rad z}, h_intg a z) ^ 2)) atTop := by
      dsimp only [μ]; rw [cylμ_eq_restrict]
      filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod hE_meas)] with a ha
      have ht := (ENNReal.continuous_ofReal.tendsto _).comp
        ((odd_tail_tendsto hlo hlt hMK hK_m hΦ_bd hK_near hK_far_int hMp hp_cd hp_zero hp_bd hG hg_cd hg_bd
          hP_pos hw_cd hw_per ⟨trivial, ha.2⟩).pow 2)
      exact ht.liminf_eq.symm
    calc ∫⁻ a, ENNReal.ofReal (F a ^ 2) ∂μ
        = ∫⁻ a, liminf (fun n : ℕ => ENNReal.ofReal ((∫ z in S ∩ {z | r₀ / ((n : ℝ) + 2) < rad z}, h_intg a z) ^ 2)) atTop ∂μ :=
          lintegral_congr_ae hae_lim
      _ ≤ liminf (fun n : ℕ => ∫⁻ a, ENNReal.ofReal ((∫ z in S ∩ {z | r₀ / ((n : ℝ) + 2) < rad z}, h_intg a z) ^ 2) ∂μ) atTop :=
          lintegral_liminf_le' hFn_am
      _ ≤ ENNReal.ofReal (B_tot ^ 2) := liminf_le_of_frequently_le' (Eventually.of_forall hFn_L2).frequently
  have hF_am : AEStronglyMeasurable F μ :=
    (hjoint.stronglyMeasurable.integral_prod_right' (ν := volume.restrict S)).aestronglyMeasurable
  have hF_sq_int : Integrable (fun a => F a ^ 2) μ := by
    refine ⟨hF_am.pow 2, ?_⟩
    rw [HasFiniteIntegral]
    have heq : (fun a => ‖F a ^ 2‖ₑ) = fun a => ENNReal.ofReal (F a ^ 2) := by
      ext a; rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg _)]
    rw [heq]; exact lt_of_le_of_lt hF_lint ENNReal.ofReal_lt_top
  rw [← ofReal_integral_eq_lintegral_ofReal hF_sq_int (Eventually.of_forall fun _ => sq_nonneg _),
    ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)] at hF_lint
  refine hF_lint.trans_eq ?_
  dsimp only [B_tot, W_L2]
  rw [mul_pow, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]

/-! ### Section 3: Multilinear `H^k` Singular Integral Operator Bounds (`k ≥ 7`) -/

private lemma nat_le_two_pow (n : ℕ) : (n : ℝ) ≤ (2 : ℝ) ^ n := by
  exact_mod_cast (Nat.lt_two_pow_self (n := n)).le

private lemma contDiff_infty_iterate_deriv {p : ℝ → ℝ} (hp : ContDiff ℝ ∞ p) :
    ∀ n : ℕ, ContDiff ℝ ∞ (deriv^[n] p) := fun n => by
  induction n with
  | zero => simpa using hp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (contDiff_infty_iff_deriv.1 ih).2

private lemma deriv_iterate_zero_outside {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi)
    {p : ℝ → ℝ} (hp : ContDiff ℝ ∞ p) (hp0 : ∀ y, |y| ∉ Ioo lo hi → p y = 0) :
    ∀ n : ℕ, ∀ y : ℝ, |y| ∉ Ioo lo hi → deriv^[n] p y = 0 := by
  intro n
  induction n with
  | zero => intro y hy; simpa using hp0 y hy
  | succ n ih =>
    intro y hy
    rw [Function.iterate_succ_apply']
    have hcd : ContDiff ℝ ∞ (deriv^[n] p) := contDiff_infty_iterate_deriv hp n
    have hopen_out : ∀ x : ℝ, (|x| < lo ∨ hi < |x|) → deriv (deriv^[n] p) x = 0 := by
      intro x hx
      let U : Set ℝ := {t : ℝ | |t| < lo ∨ hi < |t|}
      have hU_open : IsOpen U :=
        (isOpen_lt continuous_abs continuous_const).union (isOpen_lt continuous_const continuous_abs)
      have hloc : deriv^[n] p =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
        filter_upwards [hU_open.mem_nhds hx] with t ht
        refine ih t fun hmem => ?_
        rcases ht with h1 | h2
        · linarith [hmem.1]
        · linarith [hmem.2]
      rw [hloc.deriv_eq, deriv_const]
    have hcont : Continuous (deriv (deriv^[n] p)) := hcd.continuous_deriv (by simp)
    rcases lt_or_ge |y| lo with hlt_lo | hge_lo
    · exact hopen_out y (Or.inl hlt_lo)
    · rcases eq_or_lt_of_le hge_lo with heq_lo | hgt_lo
      · -- `|y| = lo`: approach from `|t| < lo` (towards `0`)
        let seq : ℕ → ℝ := fun k => (1 - 1 / ((k : ℝ) + 2)) * y
        have hseq_tend : Tendsto seq atTop (𝓝 y) := by
          have h0 : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 2)) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
          simpa only [seq, sub_zero, one_mul] using ((tendsto_const_nhds (x := (1 : ℝ))).sub h0).mul_const y
        have hseq_val : ∀ k : ℕ, deriv (deriv^[n] p) (seq k) = 0 := fun k => by
          refine hopen_out (seq k) (Or.inl ?_)
          dsimp only [seq]
          have hpos : 0 < 1 - 1 / ((k : ℝ) + 2) := by
            have : 1 / ((k : ℝ) + 2) < 1 := by rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) k]
            linarith
          have hlt1 : 1 - 1 / ((k : ℝ) + 2) < 1 := by
            have : 0 < 1 / ((k : ℝ) + 2) := by positivity
            linarith
          rw [abs_mul, abs_of_pos hpos, ← heq_lo]
          nlinarith [hlo]
        have ht1 := (hcont.tendsto y).comp hseq_tend
        have ht2 : Tendsto (fun k => deriv (deriv^[n] p) (seq k)) atTop (𝓝 0) := by
          simp_rw [hseq_val]; exact tendsto_const_nhds
        exact tendsto_nhds_unique ht1 ht2
      · have hge_hi : hi ≤ |y| := by
          by_contra hlt_hi; push Not at hlt_hi; exact hy ⟨hgt_lo, hlt_hi⟩
        rcases eq_or_lt_of_le hge_hi with heq_hi | hgt_hi
        · -- `|y| = hi`: approach from `|t| > hi` (away from `0`)
          let seq : ℕ → ℝ := fun k => (1 + 1 / ((k : ℝ) + 2)) * y
          have hseq_tend : Tendsto seq atTop (𝓝 y) := by
            have h0 : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 2)) atTop (𝓝 0) :=
              tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
            simpa only [seq, add_zero, one_mul] using ((tendsto_const_nhds (x := (1 : ℝ))).add h0).mul_const y
          have hseq_val : ∀ k : ℕ, deriv (deriv^[n] p) (seq k) = 0 := fun k => by
            refine hopen_out (seq k) (Or.inr ?_)
            dsimp only [seq]
            have hgt1 : 1 < 1 + 1 / ((k : ℝ) + 2) := by
              have : 0 < 1 / ((k : ℝ) + 2) := by positivity
              linarith
            rw [abs_mul, abs_of_pos (by linarith), ← heq_hi]
            nlinarith [hlo.trans hlt]
          have ht1 := (hcont.tendsto y).comp hseq_tend
          have ht2 : Tendsto (fun k => deriv (deriv^[n] p) (seq k)) atTop (𝓝 0) := by
            simp_rw [hseq_val]; exact tendsto_const_nhds
          exact tendsto_nhds_unique ht1 ht2
        · exact hopen_out y (Or.inr hgt_hi)

private lemma exists_bound_deriv_iterate {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi)
    {p : ℝ → ℝ} (hp : ContDiff ℝ ∞ p) (hp0 : ∀ y, |y| ∉ Ioo lo hi → p y = 0) (k : ℕ) :
    ∃ Mp ≥ 0, ∀ n ≤ k, ∀ y : ℝ, |deriv^[n] p y| ≤ Mp := by
  have hex : ∀ n : ℕ, ∃ M ≥ 0, ∀ y : ℝ, |deriv^[n] p y| ≤ M := fun n => by
    have hcont : Continuous (deriv^[n] p) := (contDiff_infty_iterate_deriv hp n).continuous
    obtain ⟨M0, hM0⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (-hi) hi) hcont.continuousOn
    refine ⟨max M0 0, le_max_right _ _, fun y => ?_⟩
    by_cases hy : |y| ≤ hi
    · have h1 : |deriv^[n] p y| ≤ M0 := by simpa [Real.norm_eq_abs] using hM0 y (abs_le.1 hy)
      exact h1.trans (le_max_left _ _)
    · push Not at hy
      rw [deriv_iterate_zero_outside hlo hlt hp hp0 n y (fun h => not_lt_of_ge hy.le h.2), abs_zero]
      exact le_max_right _ _
  choose M hM_nn hM_bd using hex
  refine ⟨∑ n ∈ Finset.range (k + 1), M n, Finset.sum_nonneg fun n _ => hM_nn n, fun n hn y => ?_⟩
  exact (hM_bd n y).trans (Finset.single_le_sum (fun r _ => hM_nn r) (Finset.mem_range.2 (by omega)))

private lemma dxyAux_comp_sub_snd {p : ℝ → ℝ} (hp : ContDiff ℝ ∞ p) (y₀ : ℝ) :
    ∀ a b : ℕ, ∀ q : ℝ × ℝ,
      dxyAux a b (fun x : ℝ × ℝ => p (x.2 - y₀)) q = if a = 0 then deriv^[b] p (q.2 - y₀) else 0 := by
  intro a
  induction a with
  | zero =>
    intro b
    induction b with
    | zero => intro q; simp [dxyAux]
    | succ b ih =>
      intro q
      have hcd : ContDiff ℝ (b + 1 : ℕ) (fun x : ℝ × ℝ => p (x.2 - y₀)) :=
        (hp.comp (contDiff_snd.sub contDiff_const)).of_le (by simp)
      rw [dxyAux_succ_right (j := b) hcd q]
      have hfun : (fun t : ℝ => dxyAux 0 b (fun x : ℝ × ℝ => p (x.2 - y₀)) (q.1, t)) =
          fun t : ℝ => deriv^[b] p (t - y₀) := by
        ext t; exact ih (q.1, t)
      rw [hfun]
      have hd1 : HasDerivAt (fun t : ℝ => t - y₀) 1 q.2 := by simpa using (hasDerivAt_id q.2).sub_const y₀
      have hd2 : HasDerivAt (deriv^[b] p) (deriv (deriv^[b] p) (q.2 - y₀)) (q.2 - y₀) :=
        ((contDiff_infty_iterate_deriv hp b).differentiable (by simp) _).hasDerivAt
      have hcomp := hd2.comp q.2 hd1
      simp only [mul_one, Function.comp_def] at hcomp
      simp only [↓reduceIte, Function.iterate_succ_apply']
      exact hcomp.deriv
  | succ a ih =>
    intro b q
    have hcd : ContDiff ℝ (a + b + 1 : ℕ) (fun x : ℝ × ℝ => p (x.2 - y₀)) :=
      (hp.comp (contDiff_snd.sub contDiff_const)).of_le (by simp)
    rw [dxyAux_succ_left (i := a) (j := b) hcd q]
    have hfun : (fun s : ℝ => dxyAux a b (fun x : ℝ × ℝ => p (x.2 - y₀)) (s, q.2)) =
        fun _ : ℝ => if a = 0 then deriv^[b] p (q.2 - y₀) else 0 := by
      ext s; exact ih b (s, q.2)
    rw [hfun, deriv_const]; simp

private lemma dxyAux_sub_shift {a b : ℕ} {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ (a + b : ℕ) f)
    (z q : ℝ × ℝ) :
    dxyAux a b (fun x => f x - f (x - z)) q = dxyAux a b f q - dxyAux a b f (q - z) := by
  have hsh : ContDiff ℝ (a + b : ℕ) (fun x : ℝ × ℝ => f (x - z)) :=
    hf.comp (contDiff_id.sub contDiff_const)
  have heq : (fun x : ℝ × ℝ => f (x - z)) = fun x => f (x + (-z)) := by ext x; rw [sub_eq_add_neg]
  dsimp only [dxyAux]
  change (iteratedFDeriv ℝ (a + b) (f - fun x => f (x - z)) q) _ = _
  rw [congrFun (iteratedFDeriv_sub hf hsh) q, Pi.sub_apply, sub_apply,
    heq, iteratedFDeriv_comp_add_right (𝕜 := ℝ) (a + b) (f := f) (-z) q, ← sub_eq_add_neg]

private lemma dxyAux_contDiff_and_norm_le {a b r : ℕ} {f : ℝ × ℝ → ℝ}
    (hf : ContDiff ℝ (a + b + r : ℕ) f) :
    ContDiff ℝ (r : ℕ) (dxyAux a b f) ∧
    (∀ l ≤ r, ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ l (dxyAux a b f) q‖ ≤ ‖iteratedFDeriv ℝ (a + b + l) f q‖) := by
  have hdir : ∀ {k : ℕ} {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ (k + 1 : ℕ) g) (v : ℝ × ℝ) (_hv : ‖v‖ ≤ 1),
      ContDiff ℝ (k : ℕ) (fun q => fderiv ℝ g q v) ∧
      (∀ l ≤ k, ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ l (fun x => fderiv ℝ g x v) q‖ ≤ ‖iteratedFDeriv ℝ (l + 1) g q‖) := by
    intro k g hg v hv
    let ev : ((ℝ × ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v
    have hfd_cd : ContDiff ℝ (k : ℕ) (fderiv ℝ g) :=
      contDiff_iff_contDiffAt.2 fun q =>
        (contDiff_iff_contDiffAt.1 hg q).fderiv_right (m := (k : ℕ)) (by norm_cast)
    have hev_le : ‖ev‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun L => by
      simpa [ev, one_mul] using (L.le_opNorm v).trans (mul_le_mul_of_nonneg_left hv (norm_nonneg L))
    refine ⟨ev.contDiff.comp hfd_cd, fun l hl q => ?_⟩
    have hcomp : iteratedFDeriv ℝ l (⇑ev ∘ fderiv ℝ g) q =
        ev.compContinuousMultilinearMap (iteratedFDeriv ℝ l (fderiv ℝ g) q) :=
      ev.iteratedFDeriv_comp_left ((hfd_cd.of_le (Nat.cast_le.2 hl)).contDiffAt) le_rfl
    change ‖iteratedFDeriv ℝ l (⇑ev ∘ fderiv ℝ g) q‖ ≤ _
    rw [hcomp]
    calc ‖ev.compContinuousMultilinearMap (iteratedFDeriv ℝ l (fderiv ℝ g) q)‖
        ≤ ‖ev‖ * ‖iteratedFDeriv ℝ l (fderiv ℝ g) q‖ := ev.norm_compContinuousMultilinearMap_le _
      _ ≤ 1 * ‖iteratedFDeriv ℝ (l + 1) g q‖ := by
          rw [norm_iteratedFDeriv_fderiv]; exact mul_le_mul_of_nonneg_right hev_le (norm_nonneg _)
      _ = ‖iteratedFDeriv ℝ (l + 1) g q‖ := one_mul _
  induction a generalizing r with
  | zero =>
    induction b generalizing r with
    | zero =>
      have h0 : dxyAux 0 0 f = f := funext fun q => dxyAux_zero_zero f q
      rw [h0]
      exact ⟨by simpa using hf, fun l _ q => by rw [zero_add, zero_add]⟩
    | succ b ih =>
      have hprev := ih (r := r + 1) (hf.of_le (Nat.cast_le.2 (by omega)))
      have heq : dxyAux 0 (b + 1) f = fun q => fderiv ℝ (dxyAux 0 b f) q (0, 1) := by
        ext q
        rw [dxyAux_succ_right (j := b) (hf.of_le (Nat.cast_le.2 (by omega))) q]
        have hd1 : HasDerivAt (fun t : ℝ => (q.1, t)) (0, 1) q.2 :=
          (hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2)
        have hd2 : HasFDerivAt (dxyAux 0 b f) (fderiv ℝ (dxyAux 0 b f) q) q :=
          (hprev.1.differentiable (by simp) q).hasFDerivAt
        exact (hd2.comp_hasDerivAt q.2 hd1).deriv
      have h01 : ‖((0 : ℝ), (1 : ℝ))‖ ≤ 1 := by simp [Prod.norm_def]
      have hstep := hdir hprev.1 (0, 1) h01
      rw [heq]
      refine ⟨hstep.1, fun l hl q => (hstep.2 l hl q).trans ?_⟩
      rw [show 0 + (b + 1) + l = 0 + b + (l + 1) by omega]
      exact hprev.2 (l + 1) (Nat.succ_le_succ hl) q
  | succ a ih =>
    have hprev := ih (r := r + 1) (hf.of_le (Nat.cast_le.2 (by omega)))
    have heq : dxyAux (a + 1) b f = fun q => fderiv ℝ (dxyAux a b f) q (1, 0) := by
      ext q
      rw [dxyAux_succ_left (i := a) (j := b) (hf.of_le (Nat.cast_le.2 (by omega))) q]
      have hd1 : HasDerivAt (fun s : ℝ => (s, q.2)) (1, 0) q.1 :=
        (hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2)
      have hd2 : HasFDerivAt (dxyAux a b f) (fderiv ℝ (dxyAux a b f) q) q :=
        (hprev.1.differentiable (by simp) q).hasFDerivAt
      exact (hd2.comp_hasDerivAt q.1 hd1).deriv
    have h10 : ‖((1 : ℝ), (0 : ℝ))‖ ≤ 1 := by simp [Prod.norm_def]
    have hstep := hdir hprev.1 (1, 0) h10
    rw [heq]
    refine ⟨hstep.1, fun l hl q => (hstep.2 l hl q).trans ?_⟩
    rw [show a + 1 + b + l = a + b + (l + 1) by omega]
    exact hprev.2 (l + 1) (Nat.succ_le_succ hl) q

private lemma dxyAux_periodic {a b : ℕ} {P : ℝ} {f : ℝ × ℝ → ℝ}
    (_hf : ContDiff ℝ (a + b : ℕ) f) (hper : ∀ x y : ℝ, f (x + P, y) = f (x, y)) (x y : ℝ) :
    dxyAux a b f (x + P, y) = dxyAux a b f (x, y) := by
  have heq : (fun q : ℝ × ℝ => f (q + (P, 0))) = f := by
    ext ⟨u, v⟩; simpa only [Prod.mk_add_mk, add_zero] using hper u v
  dsimp only [dxyAux]
  have h1 := iteratedFDeriv_comp_add_right (𝕜 := ℝ) (a + b) (f := f) (P, 0) (x, y)
  rw [heq] at h1
  simpa using congrArg (fun L => L (fun l : Fin (a + b) => if (l : ℕ) < a then (1, 0) else (0, 1))) h1.symm

/-- Differentiating a dominated Bochner integral on `ℝ × ℝ` commutes with `iteratedFDeriv`. -/
private lemma iteratedFDeriv_integral_of_dominated {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {μ : Measure (ℝ × ℝ)} {B : ℝ × ℝ → ℝ} (hB : Integrable B μ)
    (_hB_nn : ∀ z, 0 ≤ B z) :
    ∀ (k : ℕ) (F : (ℝ × ℝ) → (ℝ × ℝ) → E),
      (∀ z, ContDiff ℝ k (fun a => F a z)) →
      (∀ i ≤ k, ∀ a : ℝ × ℝ, AEStronglyMeasurable (fun z => iteratedFDeriv ℝ i (fun x => F x z) a) μ) →
      (∀ i ≤ k, ∀ᵐ z ∂μ, ∀ a : ℝ × ℝ, ‖iteratedFDeriv ℝ i (fun x => F x z) a‖ ≤ B z) →
      ∀ a : ℝ × ℝ,
        iteratedFDeriv ℝ k (fun x => ∫ z, F x z ∂μ) a =
          ∫ z, iteratedFDeriv ℝ k (fun x => F x z) a ∂μ := by
  intro k
  induction k generalizing E with
  | zero =>
    intro F _ hF_meas hF_bd a
    have hmeas0 : AEStronglyMeasurable (fun z => F a z) μ := by
      have hm := hF_meas 0 le_rfl a
      have heq : (fun z => F a z) = fun z => iteratedFDeriv ℝ 0 (fun x => F x z) a Fin.elim0 := by
        ext z; simp [iteratedFDeriv_zero_apply]
      rw [heq]
      exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => ℝ × ℝ) E Fin.elim0).continuous.comp_aestronglyMeasurable hm
    have hint0 : Integrable (fun z => F a z) μ :=
      hB.mono' hmeas0 (by filter_upwards [hF_bd 0 le_rfl] with z hz; simpa [norm_iteratedFDeriv_zero] using hz a)
    let iso := (continuousMultilinearCurryFin0 ℝ (ℝ × ℝ) E).symm.toContinuousLinearEquiv.toContinuousLinearMap
    have hrew : (fun z => iteratedFDeriv ℝ 0 (fun x => F x z) a) = fun z => iso (F a z) := by
      ext z v; simp [iso, iteratedFDeriv_zero_apply]
    rw [hrew, iso.integral_comp_comm hint0]
    ext v; simp [iso, iteratedFDeriv_zero_apply]
  | succ k ih =>
    intro F hF_cd hF_meas hF_bd a
    let G : (ℝ × ℝ) → (ℝ × ℝ) → (ℝ × ℝ →L[ℝ] E) := fun x z => fderiv ℝ (fun y => F y z) x
    have hF_cd' : ∀ z, ContDiff ℝ ((k : WithTop ℕ∞) + 1) (fun x => F x z) := fun z => by
      simpa [Nat.cast_succ] using hF_cd z
    have hG_cd : ∀ z, ContDiff ℝ k (fun x => G x z) := fun z =>
      (contDiff_succ_iff_fderiv.1 (hF_cd' z)).2.2
    have hG_meas : ∀ j ≤ k, ∀ x : ℝ × ℝ,
        AEStronglyMeasurable (fun z => iteratedFDeriv ℝ j (fun y => G y z) x) μ := by
      intro j hj x
      have hm := hF_meas (j + 1) (Nat.succ_le_succ hj) x
      have heq' : (fun z => iteratedFDeriv ℝ j (fun y => G y z) x) =
          fun z => (continuousMultilinearCurryRightEquiv' ℝ j (ℝ × ℝ) E)
            (iteratedFDeriv ℝ (j + 1) (fun y => F y z) x) := by
        funext z
        change iteratedFDeriv ℝ j (fderiv ℝ (fun y => F y z)) x = _
        rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply, LinearIsometryEquiv.apply_symm_apply]
      rw [heq']
      exact (continuousMultilinearCurryRightEquiv' ℝ j (ℝ × ℝ) E).continuous.comp_aestronglyMeasurable hm
    have hG_bd : ∀ j ≤ k, ∀ᵐ z ∂μ, ∀ x : ℝ × ℝ, ‖iteratedFDeriv ℝ j (fun y => G y z) x‖ ≤ B z := by
      intro j hj
      filter_upwards [hF_bd (j + 1) (Nat.succ_le_succ hj)] with z hz x
      dsimp only [G]; rw [norm_iteratedFDeriv_fderiv]; exact hz x
    have hmeas0 : ∀ x, AEStronglyMeasurable (fun z => F x z) μ := fun x => by
      have hm := hF_meas 0 (Nat.zero_le _) x
      have heq : (fun z => F x z) = fun z => iteratedFDeriv ℝ 0 (fun y => F y z) x Fin.elim0 := by
        ext z; simp [iteratedFDeriv_zero_apply]
      rw [heq]
      exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => ℝ × ℝ) E Fin.elim0).continuous.comp_aestronglyMeasurable hm
    have hbd0 : ∀ᵐ z ∂μ, ∀ x, ‖F x z‖ ≤ B z := by
      filter_upwards [hF_bd 0 (Nat.zero_le _)] with z hz x
      simpa [norm_iteratedFDeriv_zero] using hz x
    have hG_meas0 : ∀ x, AEStronglyMeasurable (fun z => G x z) μ := fun x => by
      have hm := hG_meas 0 (Nat.zero_le _) x
      have heq : (fun z => G x z) = fun z => iteratedFDeriv ℝ 0 (fun y => G y z) x Fin.elim0 := by
        funext z; simp [iteratedFDeriv_zero_apply]
      rw [heq]
      exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => ℝ × ℝ) (ℝ × ℝ →L[ℝ] E) Fin.elim0).continuous.comp_aestronglyMeasurable hm
    have hG_bd0 : ∀ᵐ z ∂μ, ∀ x, ‖G x z‖ ≤ B z := by
      filter_upwards [hG_bd 0 (Nat.zero_le _)] with z hz x
      simpa [norm_iteratedFDeriv_zero] using hz x
    have hfderiv_eq : fderiv ℝ (fun x => ∫ z, F x z ∂μ) = fun x => ∫ z, G x z ∂μ := by
      funext x
      exact (hasFDerivAt_integral_of_dominated_of_fderiv_le (F := F) (F' := G) (bound := B)
        (x₀ := x) (s := Metric.ball x 1) (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one))
        (Eventually.of_forall hmeas0)
        (hB.mono' (hmeas0 x) (hbd0.mono fun z hz => hz x))
        (hG_meas0 x)
        (hG_bd0.mono fun z hz y _ => hz y)
        hB
        (Eventually.of_forall fun z y _ => ((hF_cd z).differentiable (by simp) y).hasFDerivAt)).fderiv
    have hih := ih G hG_cd hG_meas hG_bd a
    let iso := (continuousMultilinearCurryRightEquiv' ℝ k (ℝ × ℝ) E).symm.toContinuousLinearEquiv.toContinuousLinearMap
    have hint_G : Integrable (fun z => iteratedFDeriv ℝ k (fun x => G x z) a) μ :=
      hB.mono' (hG_meas k le_rfl a) (by filter_upwards [hG_bd k le_rfl] with z hz; exact hz a)
    have hrew_k : ∀ z, iteratedFDeriv ℝ (k + 1) (fun x => F x z) a =
        iso (iteratedFDeriv ℝ k (fun x => G x z) a) := fun z => by
      have h1 := iteratedFDeriv_succ_eq_comp_right (𝕜 := ℝ) (n := k) (f := fun x => F x z) (x := a)
      simpa only [Function.comp_apply, iso, ContinuousLinearEquiv.coe_coe,
        LinearIsometryEquiv.coe_toContinuousLinearEquiv] using h1
    calc iteratedFDeriv ℝ (k + 1) (fun x => ∫ z, F x z ∂μ) a
        = iso (iteratedFDeriv ℝ k (fderiv ℝ (fun x => ∫ z, F x z ∂μ)) a) := by
          have h1 := iteratedFDeriv_succ_eq_comp_right (𝕜 := ℝ) (n := k) (f := fun x => ∫ z, F x z ∂μ) (x := a)
          simpa only [Function.comp_apply, iso, ContinuousLinearEquiv.coe_coe,
            LinearIsometryEquiv.coe_toContinuousLinearEquiv] using h1
      _ = iso (iteratedFDeriv ℝ k (fun x => ∫ z, G x z ∂μ) a) := by rw [hfderiv_eq]
      _ = iso (∫ z, iteratedFDeriv ℝ k (fun x => G x z) a ∂μ) := by rw [hih]
      _ = ∫ z, iso (iteratedFDeriv ℝ k (fun x => G x z) a) ∂μ := (iso.integral_comp_comm hint_G).symm
      _ = ∫ z, iteratedFDeriv ℝ (k + 1) (fun x => F x z) a ∂μ := by simp_rw [← hrew_k]

private lemma dxyAux_integral_of_dominated {μ : Measure (ℝ × ℝ)} {B : ℝ × ℝ → ℝ}
    (hB : Integrable B μ) (hB_nn : ∀ z, 0 ≤ B z)
    {k : ℕ} {F : (ℝ × ℝ) → (ℝ × ℝ) → ℝ}
    (hF_cd : ∀ z, ContDiff ℝ k (fun a => F a z))
    (hF_meas : ∀ i ≤ k, ∀ a : ℝ × ℝ, AEStronglyMeasurable (fun z => iteratedFDeriv ℝ i (fun x => F x z) a) μ)
    (hF_bd : ∀ i ≤ k, ∀ᵐ z ∂μ, ∀ a : ℝ × ℝ, ‖iteratedFDeriv ℝ i (fun x => F x z) a‖ ≤ B z)
    {i j : ℕ} (hij : i + j ≤ k) (a : ℝ × ℝ) :
    dxyAux i j (fun x => ∫ z, F x z ∂μ) a = ∫ z, dxyAux i j (fun x => F x z) a ∂μ := by
  have hiter := iteratedFDeriv_integral_of_dominated hB hB_nn (i + j) F
    (fun z => (hF_cd z).of_le (Nat.cast_le.2 hij))
    (fun l hl x => hF_meas l (hl.trans hij) x)
    (fun l hl => hF_bd l (hl.trans hij)) a
  let e : Fin (i + j) → ℝ × ℝ := fun l => if (l : ℕ) < i then (1, 0) else (0, 1)
  let ev : ContinuousMultilinearMap ℝ (fun _ : Fin (i + j) => ℝ × ℝ) ℝ →L[ℝ] ℝ :=
    ContinuousMultilinearMap.apply ℝ (fun _ : Fin (i + j) => ℝ × ℝ) ℝ e
  have hint : Integrable (fun z => iteratedFDeriv ℝ (i + j) (fun x => F x z) a) μ :=
    hB.mono' (hF_meas (i + j) hij a) (by filter_upwards [hF_bd (i + j) hij] with z hz; exact hz a)
  dsimp only [dxyAux]
  rw [hiter]
  exact (ev.integral_comp_comm hint).symm

/-- `L¹` bound for `(rad z)⁻¹ ^ 2` on the far strip `(univ ×ˢ [-2 hi, 2 hi]) ∩ {r₀ ≤ rad z}`. -/
lemma integrable_inv_rad_sq_far {r₀ hi : ℝ} (hr₀ : 0 < r₀) (hhi : 0 < hi) :
    IntegrableOn (fun z : ℝ × ℝ => (rad z)⁻¹ ^ 2)
      (((univ : Set ℝ) ×ˢ Icc (-(2 * hi)) (2 * hi)) ∩ {z | r₀ ≤ rad z}) volume ∧
    ∫ z in (((univ : Set ℝ) ×ˢ Icc (-(2 * hi)) (2 * hi)) ∩ {z | r₀ ≤ rad z}), (rad z)⁻¹ ^ 2 ≤
      8 * hi / r₀ ^ 2 + 8 * hi := by
  let S : Set (ℝ × ℝ) := (univ : Set ℝ) ×ˢ Icc (-(2 * hi)) (2 * hi)
  let Sf : Set (ℝ × ℝ) := S ∩ {z | r₀ ≤ rad z}
  let g : ℝ → ℝ := fun u => if |u| ≤ 1 then r₀⁻¹ ^ 2 else (|u| ^ 2)⁻¹
  have hg_1d : Integrable g volume ∧ ∫ u : ℝ, g u = 2 * r₀⁻¹ ^ 2 + 2 := by
    have htail := FlatCut.tail_inv_sq_integrable_and_eq zero_lt_one
    have hmid : Integrable ((Icc (-1 : ℝ) 1).indicator (fun _ : ℝ => r₀⁻¹ ^ 2)) volume :=
      (integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const (hs := measure_Icc_lt_top.ne))
    have heq : g = fun u => (Icc (-1 : ℝ) 1).indicator (fun _ => r₀⁻¹ ^ 2) u +
        (if |u| ≤ 1 then 0 else (|u| ^ 2)⁻¹) := by
      ext u; dsimp only [g]
      by_cases h : |u| ≤ 1
      · simp [h, Set.indicator_of_mem (show u ∈ Icc (-1 : ℝ) 1 from abs_le.1 h)]
      · simp [h, Set.indicator_of_notMem (show u ∉ Icc (-1 : ℝ) 1 from fun hm => h (abs_le.2 hm))]
    rw [heq]
    refine ⟨hmid.add htail.1, ?_⟩
    rw [integral_add hmid htail.1, integral_indicator measurableSet_Icc, setIntegral_const,
      Measure.real_def, Real.volume_Icc, ENNReal.toReal_ofReal (by norm_num), smul_eq_mul, htail.2]
    ring
  have hg_2d : IntegrableOn (fun z : ℝ × ℝ => g z.1) S volume ∧
      ∫ z in S, g z.1 = 8 * hi / r₀ ^ 2 + 8 * hi := by
    have hconst : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Icc (-(2 * hi)) (2 * hi)) volume :=
      integrableOn_const (hs := measure_Icc_lt_top.ne)
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
    have hprod : Integrable (fun z : ℝ × ℝ => g z.1 * (1 : ℝ))
        (volume.prod (volume.restrict (Icc (-(2 * hi)) (2 * hi)))) := hg_1d.1.mul_prod hconst
    refine ⟨by simpa using hprod, ?_⟩
    have hrew : (fun z : ℝ × ℝ => g z.1) = fun z => g z.1 * (1 : ℝ) := by ext z; ring
    rw [hrew, integral_prod_mul (f := g) (g := fun _ : ℝ => (1 : ℝ)), hg_1d.2, integral_const,
      Measure.real_def, Measure.restrict_apply_univ, Real.volume_Icc,
      ENNReal.toReal_ofReal (by linarith), smul_eq_mul, inv_pow, div_eq_mul_inv]
    ring
  have hrad_m : Measurable rad :=
    Real.continuous_sqrt.measurable.comp ((measurable_fst.pow_const 2).add (measurable_snd.pow_const 2))
  have hSf_m : MeasurableSet Sf :=
    (MeasurableSet.univ.prod measurableSet_Icc).inter (measurableSet_le measurable_const hrad_m)
  have hdom : ∀ z ∈ Sf, (rad z)⁻¹ ^ 2 ≤ g z.1 := fun z hz => by
    dsimp only [g]
    by_cases hu : |z.1| ≤ 1
    · simp only [hu, ↓reduceIte]
      exact pow_le_pow_left₀ (inv_nonneg.2 (rad_nonneg z)) (inv_anti₀ hr₀ hz.2) 2
    · simp only [hu, ↓reduceIte]
      push Not at hu
      have hpos : 0 < |z.1| := lt_trans zero_lt_one hu
      have hle : |z.1| ≤ rad z := by
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg z.2])
      rw [inv_pow]
      exact inv_anti₀ (pow_pos hpos 2) (pow_le_pow_left₀ hpos.le hle 2)
  have hSf_sub : Sf ⊆ S := Set.inter_subset_left
  have hg_Sf : IntegrableOn (fun z : ℝ × ℝ => g z.1) Sf volume := hg_2d.1.mono_set hSf_sub
  have hint : IntegrableOn (fun z : ℝ × ℝ => (rad z)⁻¹ ^ 2) Sf volume := by
    refine hg_Sf.mono' (hrad_m.inv.pow_const 2).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hSf_m] with z hz
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hdom z hz
  refine ⟨hint, ?_⟩
  have hg_nn : ∀ z : ℝ × ℝ, 0 ≤ g z.1 := fun z => by dsimp only [g]; split_ifs <;> positivity
  calc ∫ z in Sf, (rad z)⁻¹ ^ 2
      ≤ ∫ z in Sf, g z.1 := integral_mono_ae hint hg_Sf (by filter_upwards [ae_restrict_mem hSf_m] with z hz; exact hdom z hz)
    _ ≤ ∫ z in S, g z.1 := setIntegral_mono_set hg_2d.1 (Eventually.of_forall hg_nn) (Eventually.of_forall hSf_sub)
    _ = 8 * hi / r₀ ^ 2 + 8 * hi := hg_2d.2

/-- Kernel properties for `velKern1`: `K z = ϱ(z.1 / d) * K1 (t + 1) z` (`d ≥ 4 * (hi + 1)`). -/
lemma velKern1_props (ϱ : GevreyBump) {lo hi d : ℝ} (hlo : 0 < lo) (hlt : lo < hi)
    (hd : 4 * (hi + 1) ≤ d) (t : ℕ) :
    let r₀ := bandRad lo
    let K : ℝ × ℝ → ℝ := fun z => ϱ.toFun (z.1 / d) * K1 (t + 1) z
    let Φ : ℝ × ℝ → ℝ := Lpoly (t + 1)
    let M_far : ℝ := r₀⁻¹ ^ t * (8 * hi / r₀ ^ 2 + 8 * hi)
    0 ≤ M_far ∧
    Measurable K ∧ Measurable Φ ∧
    (∀ u : ℝ × ℝ, |Φ u| ≤ 1) ∧
    (∀ u : ℝ × ℝ, Φ (-u) = (-1 : ℝ) ^ (t + 1) * Φ u) ∧
    (∀ {s : ℝ}, 0 < s → ∀ u : ℝ × ℝ, Φ (s • u) = Φ u) ∧
    (∀ z : ℝ × ℝ, 0 < rad z → rad z < r₀ → K z = (rad z)⁻¹ ^ (t + 2) * Φ z) ∧
    IntegrableOn K (((univ : Set ℝ) ×ˢ Icc (-(2 * hi)) (2 * hi)) ∩ {z | r₀ ≤ rad z}) volume ∧
    (∫ z in (((univ : Set ℝ) ×ˢ Icc (-(2 * hi)) (2 * hi)) ∩ {z | r₀ ≤ rad z}), |K z|) ≤ M_far := by
  intro r₀ K Φ M_far
  have hr₀_pos : 0 < r₀ := bandRad_pos hlo
  have hhi_pos : 0 < hi := hlo.trans hlt
  have hd_pos : 0 < d := by linarith
  have hrad_m : Measurable rad :=
    Real.continuous_sqrt.measurable.comp ((measurable_fst.pow_const 2).add (measurable_snd.pow_const 2))
  have hunit_m : Measurable unitDir := by
    unfold unitDir
    exact ((Complex.continuous_ofReal.comp continuous_snd.neg).add
      (continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst))).measurable.div
      (Complex.continuous_ofReal.measurable.comp hrad_m)
  have hΦ_m : Measurable Φ := by
    dsimp only [Φ, Lpoly]
    refine Finset.measurable_sum _ fun j _ => measurable_const.mul ?_
    exact Complex.continuous_re.measurable.comp
      ((hunit_m.pow_const j).mul ((Complex.continuous_conj.measurable.comp hunit_m).pow_const (t + 1 - j)))
  have hK1_m : Measurable (K1 (t + 1)) := (hrad_m.inv.pow_const (t + 2)).mul hΦ_m
  have hK_m : Measurable K :=
    (ϱ.smooth.continuous.measurable.comp (measurable_fst.div_const d)).mul hK1_m
  have hΦ_bd : ∀ u : ℝ × ℝ, |Φ u| ≤ 1 := fun u => by
    by_cases hu : u = 0
    · subst hu
      have hunit0 : unitDir (0 : ℝ × ℝ) = 0 := by simp [unitDir, rad]
      dsimp only [Φ, Lpoly]; simp_rw [hunit0]
      calc |∑ j ∈ Finset.range (t + 2), cCoeff j * cCoeff (t + 1 - j) * ((0 : ℂ) ^ j * (starRingEnd ℂ 0) ^ (t + 1 - j)).re|
          ≤ ∑ j ∈ Finset.range (t + 2), |cCoeff j * cCoeff (t + 1 - j) * ((0 : ℂ) ^ j * (starRingEnd ℂ 0) ^ (t + 1 - j)).re| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j ∈ Finset.range (t + 2), cCoeff j * cCoeff (t + 1 - j) := Finset.sum_le_sum fun j _ => by
            rw [abs_mul, abs_of_nonneg (mul_nonneg (cCoeff_nonneg _) (cCoeff_nonneg _))]
            refine mul_le_of_le_one_right (mul_nonneg (cCoeff_nonneg _) (cCoeff_nonneg _)) ?_
            have h0 : ‖((0 : ℂ) ^ j * (starRingEnd ℂ 0) ^ (t + 1 - j))‖ ≤ 1 := by
              rw [norm_mul, norm_pow, norm_pow, map_zero, norm_zero]
              have hle1 : ∀ k : ℕ, (0 : ℝ) ^ k ≤ 1 := fun k => by cases k <;> norm_num
              exact (mul_le_mul (hle1 j) (hle1 _) (by positivity) zero_le_one).trans_eq (mul_one _)
            exact (Complex.abs_re_le_norm _).trans h0
        _ = 1 := sum_cCoeff_mul_cCoeff (t + 1)
    · exact abs_Lpoly_le_one (t + 1) hu
  have hfar := integrable_inv_rad_sq_far hr₀_pos hhi_pos
  have hSf_m : MeasurableSet (((univ : Set ℝ) ×ˢ Icc (-(2 * hi)) (2 * hi)) ∩ {z | r₀ ≤ rad z}) :=
    (MeasurableSet.univ.prod measurableSet_Icc).inter (measurableSet_le measurable_const hrad_m)
  have hK_dom : ∀ z ∈ ((univ : Set ℝ) ×ˢ Icc (-(2 * hi)) (2 * hi)) ∩ {z | r₀ ≤ rad z},
      |K z| ≤ r₀⁻¹ ^ t * (rad z)⁻¹ ^ 2 := fun z hz => by
    have hz_ne : z ≠ 0 := by
      intro h0; subst h0; simp [rad] at hz; linarith [hz.2]
    have hϱ_le : |ϱ.toFun (z.1 / d)| ≤ 1 := by
      rw [abs_of_nonneg (ϱ.range _).1]; exact (ϱ.range _).2
    have hK1_le : |K1 (t + 1) z| ≤ (rad z)⁻¹ ^ (t + 2) := abs_K1_le (t + 1) hz_ne
    have hpow : (rad z)⁻¹ ^ (t + 2) ≤ r₀⁻¹ ^ t * (rad z)⁻¹ ^ 2 := by
      rw [pow_add]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (inv_nonneg.2 (rad_nonneg z)) (inv_anti₀ hr₀_pos hz.2) t) (sq_nonneg _)
    dsimp only [K]; rw [abs_mul]
    exact ((mul_le_mul hϱ_le hK1_le (abs_nonneg _) zero_le_one).trans_eq (one_mul _)).trans hpow
  have hK_far_int : IntegrableOn K (((univ : Set ℝ) ×ˢ Icc (-(2 * hi)) (2 * hi)) ∩ {z | r₀ ≤ rad z}) volume := by
    refine (hfar.1.const_mul (r₀⁻¹ ^ t)).mono' hK_m.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hSf_m] with z hz
    rw [Real.norm_eq_abs]; exact hK_dom z hz
  refine ⟨by dsimp only [M_far]; positivity, hK_m, hΦ_m, hΦ_bd, fun u => Lpoly_neg (t + 1) u,
    fun hs u => Lpoly_smul (t + 1) hs u, fun z _ hz_lt => ?_, hK_far_int, ?_⟩
  · have h1 : |z.1 / d| ≤ 1 / 2 := by
      rw [abs_div, abs_of_pos hd_pos, div_le_iff₀ hd_pos]
      have hz1 : |z.1| ≤ rad z := by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg z.2])
      have hr₀_half : r₀ ≤ 1 / 2 := min_le_left _ _
      linarith
    dsimp only [K, Φ, K1]; rw [ϱ.one _ h1, one_mul]
  · calc ∫ z in (((univ : Set ℝ) ×ˢ Icc (-(2 * hi)) (2 * hi)) ∩ {z | r₀ ≤ rad z}), |K z|
        ≤ ∫ z in (((univ : Set ℝ) ×ˢ Icc (-(2 * hi)) (2 * hi)) ∩ {z | r₀ ≤ rad z}), r₀⁻¹ ^ t * (rad z)⁻¹ ^ 2 :=
          integral_mono_ae hK_far_int.norm (hfar.1.const_mul _)
            (by filter_upwards [ae_restrict_mem hSf_m] with z hz; exact hK_dom z hz)
      _ = r₀⁻¹ ^ t * ∫ z in (((univ : Set ℝ) ×ˢ Icc (-(2 * hi)) (2 * hi)) ∩ {z | r₀ ≤ rad z}), (rad z)⁻¹ ^ 2 :=
          integral_const_mul _ _
      _ ≤ M_far := mul_le_mul_of_nonneg_left hfar.2 (by positivity)

/-- Kernel properties for `velKern2`: `K z = d⁻¹ * ϱ'(z.1 / d) * K1 t z + ϱ(z.1 / d) * K2 t z` (`d ≥ 4 * (hi + 1)`). -/
lemma velKern2_props (ϱ : GevreyBump) {lo hi d : ℝ} (hlo : 0 < lo) (hlt : lo < hi)
    (hd : 4 * (hi + 1) ≤ d) (t : ℕ) :
    let r₀ := bandRad lo
    let K : ℝ × ℝ → ℝ := fun z =>
      (d⁻¹ * deriv ϱ.toFun (z.1 / d)) * K1 t z + ϱ.toFun (z.1 / d) * K2 t z
    let Φ : ℝ × ℝ → ℝ := fun z => if z = 0 then 0 else rad z ^ (t + 2) * K2 t z
    ∃ M_ϱ' ≥ 0,
      let M_K : ℝ := 3 * (t : ℝ) + 1
      let M_far : ℝ := 16 * M_ϱ' * hi + (3 * (t : ℝ) + 1) * r₀⁻¹ ^ t * (8 * hi / r₀ ^ 2 + 8 * hi)
      0 ≤ M_K ∧ 0 ≤ M_far ∧
      Measurable K ∧ Measurable Φ ∧
      (∀ u : ℝ × ℝ, |Φ u| ≤ M_K) ∧
      (∀ u : ℝ × ℝ, Φ (-u) = (-1 : ℝ) ^ (t + 1) * Φ u) ∧
      (∀ {s : ℝ}, 0 < s → ∀ u : ℝ × ℝ, Φ (s • u) = Φ u) ∧
      (∀ z : ℝ × ℝ, 0 < rad z → rad z < r₀ → K z = (rad z)⁻¹ ^ (t + 2) * Φ z) ∧
      IntegrableOn K (((univ : Set ℝ) ×ˢ Icc (-(2 * hi)) (2 * hi)) ∩ {z | r₀ ≤ rad z}) volume ∧
      (∫ z in (((univ : Set ℝ) ×ˢ Icc (-(2 * hi)) (2 * hi)) ∩ {z | r₀ ≤ rad z}), |K z|) ≤ M_far := by
  intro r₀ K Φ
  obtain ⟨hϱ'_lt, hϱ'_ge, M_ϱ', hMϱ'_nn, hMϱ'⟩ := gevreyBump_deriv_props ϱ
  refine ⟨M_ϱ', hMϱ'_nn, ?_⟩
  intro M_K M_far
  have hr₀_pos : 0 < r₀ := bandRad_pos hlo
  have hhi_pos : 0 < hi := hlo.trans hlt
  have hd_pos : 0 < d := by linarith
  have hrad_m : Measurable rad :=
    Real.continuous_sqrt.measurable.comp ((measurable_fst.pow_const 2).add (measurable_snd.pow_const 2))
  have hunit_m : Measurable unitDir := by
    unfold unitDir
    exact ((Complex.continuous_ofReal.comp continuous_snd.neg).add
      (continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst))).measurable.div
      (Complex.continuous_ofReal.measurable.comp hrad_m)
  have hL_m : Measurable (Lpoly t) := by
    unfold Lpoly
    refine Finset.measurable_sum _ fun j _ => measurable_const.mul ?_
    exact Complex.continuous_re.measurable.comp
      ((hunit_m.pow_const j).mul ((Complex.continuous_conj.measurable.comp hunit_m).pow_const (t - j)))
  have hK1_m : Measurable (K1 t) := (hrad_m.inv.pow_const (t + 1)).mul hL_m
  have hK2_m : Measurable (K2 t) := by
    unfold K2
    have hconj : Measurable (fun z => starRingEnd ℂ (unitDir z)) :=
      Complex.continuous_conj.measurable.comp hunit_m
    refine Finset.measurable_sum _ fun j _ => measurable_const.mul ?_
    have ht1 : Measurable (fun z => -(2 * (t : ℝ) + 1) * z.1 * (rad z)⁻¹ ^ (t + 3) *
        (unitDir z ^ j * (starRingEnd ℂ (unitDir z)) ^ (t - j)).re) :=
      (((measurable_const.mul measurable_fst).mul (hrad_m.inv.pow_const (t + 3))).mul
        (Complex.continuous_re.measurable.comp ((hunit_m.pow_const j).mul (hconj.pow_const (t - j)))))
    have ht2 : Measurable (fun z => if j = 0 then (0 : ℝ) else (j : ℝ) * (rad z)⁻¹ ^ (t + 2) *
        (Complex.I * unitDir z ^ (j - 1) * (starRingEnd ℂ (unitDir z)) ^ (t - j)).re) := by
      by_cases hj0 : j = 0
      · simp only [hj0, ↓reduceIte]; exact measurable_const
      · simp only [hj0, ↓reduceIte]
        exact (measurable_const.mul (hrad_m.inv.pow_const (t + 2))).mul
          (Complex.continuous_re.measurable.comp
            ((measurable_const.mul (hunit_m.pow_const (j - 1))).mul (hconj.pow_const (t - j))))
    have ht3 : Measurable (fun z => if t - j = 0 then (0 : ℝ) else -((t - j : ℕ) : ℝ) * (rad z)⁻¹ ^ (t + 2) *
        (Complex.I * unitDir z ^ j * (starRingEnd ℂ (unitDir z)) ^ (t - j - 1)).re) := by
      by_cases htj0 : t - j = 0
      · simp only [htj0, ↓reduceIte]; exact measurable_const
      · simp only [htj0, ↓reduceIte]
        exact (measurable_const.mul (hrad_m.inv.pow_const (t + 2))).mul
          (Complex.continuous_re.measurable.comp
            ((measurable_const.mul (hunit_m.pow_const j)).mul (hconj.pow_const (t - j - 1))))
    exact (ht1.add ht2).add ht3
  have hΦ_m : Measurable Φ :=
    Measurable.ite (measurableSet_singleton 0) measurable_const ((hrad_m.pow_const (t + 2)).mul hK2_m)
  have hK_m : Measurable K :=
    ((measurable_const.mul ((ϱ.smooth.continuous_deriv (by simp)).measurable.comp (measurable_fst.div_const d))).mul hK1_m).add
      ((ϱ.smooth.continuous.measurable.comp (measurable_fst.div_const d)).mul hK2_m)
  have hΦ_bd : ∀ u : ℝ × ℝ, |Φ u| ≤ M_K := fun u => by
    dsimp only [Φ, M_K]
    by_cases hu : u = 0
    · subst hu; simp; positivity
    · simp only [hu, ↓reduceIte, abs_mul, abs_of_nonneg (pow_nonneg (rad_nonneg u) _)]
      have hr : 0 < rad u := rad_pos hu
      have h1 := mul_le_mul_of_nonneg_left (abs_K2_le t hu) (pow_nonneg hr.le (t + 2))
      refine h1.trans_eq ?_
      rw [inv_pow, ← mul_assoc, mul_comm (rad u ^ (t + 2)), mul_assoc,
        mul_inv_cancel₀ (pow_ne_zero _ hr.ne'), mul_one]
  have hΦ_par : ∀ u : ℝ × ℝ, Φ (-u) = (-1 : ℝ) ^ (t + 1) * Φ u := fun u => by
    dsimp only [Φ]
    by_cases hu : u = 0
    · subst hu; simp
    · have hne : -u ≠ 0 := neg_ne_zero.2 hu
      simp only [hu, hne, ↓reduceIte, rad_neg, K2_neg t hu]; ring
  have hΦ_hom : ∀ {s : ℝ}, 0 < s → ∀ u : ℝ × ℝ, Φ (s • u) = Φ u := fun {s} hs u => by
    dsimp only [Φ]
    by_cases hu : u = 0
    · subst hu; simp
    · have hne : s • u ≠ 0 := smul_ne_zero hs.ne' hu
      simp only [hu, hne, ↓reduceIte, rad_smul hs.le, K2_smul t hs hu, mul_pow, inv_pow]
      rw [show s ^ (t + 2) * rad u ^ (t + 2) * ((s ^ (t + 2))⁻¹ * K2 t u) =
          (s ^ (t + 2) * (s ^ (t + 2))⁻¹) * (rad u ^ (t + 2) * K2 t u) by ring,
        mul_inv_cancel₀ (pow_ne_zero _ hs.ne'), one_mul]
  have hK_near : ∀ z : ℝ × ℝ, 0 < rad z → rad z < r₀ → K z = (rad z)⁻¹ ^ (t + 2) * Φ z := by
    intro z hr_pos hz_lt
    have hz_ne : z ≠ 0 := fun h0 => by subst h0; simp [rad] at hr_pos
    have hz1_lt : |z.1 / d| < 1 / 2 := by
      rw [abs_div, abs_of_pos hd_pos, div_lt_iff₀ hd_pos]
      have hz1 : |z.1| ≤ rad z := by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg z.2])
      have hr₀_half : r₀ ≤ 1 / 2 := min_le_left _ _
      linarith
    dsimp only [K, Φ]
    rw [hϱ'_lt _ hz1_lt, mul_zero, zero_mul, zero_add, ϱ.one _ hz1_lt.le, one_mul,
      ite_eq_right_iff.2 fun h => absurd h hz_ne, ← mul_assoc, ← mul_pow,
      inv_mul_cancel₀ hr_pos.ne', one_pow, one_mul]
  let S : Set (ℝ × ℝ) := (univ : Set ℝ) ×ˢ Icc (-(2 * hi)) (2 * hi)
  let Sf : Set (ℝ × ℝ) := S ∩ {z | r₀ ≤ rad z}
  have hSf_m : MeasurableSet Sf :=
    (MeasurableSet.univ.prod measurableSet_Icc).inter (measurableSet_le measurable_const hrad_m)
  -- Bound the two parts of `K` on `Sf`
  have hfar := integrable_inv_rad_sq_far hr₀_pos hhi_pos
  -- Part 1: `(d⁻¹ * ϱ'(z.1 / d)) * K1 t z` supported on `d / 2 ≤ |z.1| ≤ d`
  let K1_part : ℝ × ℝ → ℝ := fun z => (d⁻¹ * deriv ϱ.toFun (z.1 / d)) * K1 t z
  let box_d : Set (ℝ × ℝ) := Icc (-d) d ×ˢ Icc (-(2 * hi)) (2 * hi)
  have hbox_m : MeasurableSet box_d := measurableSet_Icc.prod measurableSet_Icc
  have hbox_int : IntegrableOn (fun _ : ℝ × ℝ => (2 * M_ϱ' / d ^ 2 : ℝ)) box_d volume :=
    integrableOn_const (hs := by
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
  have hK1_dom : ∀ z ∈ Sf, |K1_part z| ≤ Set.indicator box_d (fun _ => 2 * M_ϱ' / d ^ 2) z := by
    intro z hz
    dsimp only [K1_part]
    by_cases hmid : d / 2 ≤ |z.1| ∧ |z.1| ≤ d
    · have hmem : z ∈ box_d := ⟨abs_le.1 hmid.2, hz.1.2⟩
      rw [Set.indicator_of_mem hmem, abs_mul, abs_mul, abs_of_pos (inv_pos.2 hd_pos)]
      have hz_ne : z ≠ 0 := by intro h0; subst h0; simp at hmid; linarith
      have hr_ge : d / 2 ≤ rad z := by
        have h1 : |z.1| ≤ rad z := by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg z.2])
        linarith [hmid.1]
      have hK1_le : |K1 t z| ≤ (rad z)⁻¹ ^ (t + 1) := abs_K1_le t hz_ne
      have hinv_le : (rad z)⁻¹ ≤ 2 / d := by
        calc (rad z)⁻¹ ≤ (d / 2)⁻¹ := inv_anti₀ (by positivity) hr_ge
          _ = 2 / d := by rw [inv_div]
      have hpow_le : (rad z)⁻¹ ^ (t + 1) ≤ 2 / d := by
        rw [pow_succ]
        have hle1 : (rad z)⁻¹ ^ t ≤ 1 := pow_le_one₀ (inv_nonneg.2 (rad_nonneg z)) (by
          calc (rad z)⁻¹ ≤ 2 / d := hinv_le
            _ ≤ 1 := by rw [div_le_one hd_pos]; linarith)
        exact (mul_le_mul hle1 hinv_le (inv_nonneg.2 (rad_nonneg z)) zero_le_one).trans_eq (one_mul _)
      calc d⁻¹ * |deriv ϱ.toFun (z.1 / d)| * |K1 t z|
          ≤ d⁻¹ * M_ϱ' * (2 / d) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (hMϱ' _) (by positivity)) (hK1_le.trans hpow_le) (abs_nonneg _) (by positivity)
        _ = 2 * M_ϱ' / d ^ 2 := by field_simp
    · have hzero : deriv ϱ.toFun (z.1 / d) = 0 := by
        rcases lt_or_ge |z.1| (d / 2) with h1 | h1
        · exact hϱ'_lt _ (by rw [abs_div, abs_of_pos hd_pos, div_lt_iff₀ hd_pos]; linarith)
        · have h2 : d < |z.1| := by by_contra hle; push Not at hle; exact hmid ⟨h1, hle⟩
          exact hϱ'_ge _ (by rw [abs_div, abs_of_pos hd_pos, le_div_iff₀ hd_pos]; linarith)
      rw [hzero, mul_zero, zero_mul, abs_zero]
      exact Set.indicator_nonneg (fun _ _ => by positivity) z
  have hK1_int : IntegrableOn K1_part Sf volume := by
    refine ((integrable_indicator_iff hbox_m).2 hbox_int).integrableOn.mono'
      ((measurable_const.mul ((ϱ.smooth.continuous_deriv (by simp)).measurable.comp (measurable_fst.div_const d))).mul hK1_m).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hSf_m] with z hz
    rw [Real.norm_eq_abs]; exact hK1_dom z hz
  have hK1_le : ∫ z in Sf, |K1_part z| ≤ 16 * M_ϱ' * hi := by
    have hind_int := (integrable_indicator_iff hbox_m).2 hbox_int
    calc ∫ z in Sf, |K1_part z|
        ≤ ∫ z in Sf, Set.indicator box_d (fun _ => 2 * M_ϱ' / d ^ 2) z :=
          integral_mono_ae hK1_int.norm hind_int.integrableOn
            (by filter_upwards [ae_restrict_mem hSf_m] with z hz; exact hK1_dom z hz)
      _ ≤ ∫ z : ℝ × ℝ, Set.indicator box_d (fun _ => 2 * M_ϱ' / d ^ 2) z :=
          setIntegral_le_integral hind_int (Eventually.of_forall fun z => Set.indicator_nonneg (fun _ _ => by positivity) z)
      _ = (2 * d) * (4 * hi) * (2 * M_ϱ' / d ^ 2) := by
          rw [integral_indicator hbox_m, setIntegral_const, Measure.real_def, Measure.volume_eq_prod,
            Measure.prod_prod, Real.volume_Icc, Real.volume_Icc, ← ENNReal.ofReal_mul (by linarith),
            ENNReal.toReal_ofReal (mul_nonneg (by linarith) (by linarith)), smul_eq_mul]
          ring
      _ = 16 * M_ϱ' * hi / d := by field_simp; ring
      _ ≤ 16 * M_ϱ' * hi := by
          have hd1 : (1 : ℝ) ≤ d := by linarith
          exact div_le_self (by positivity) hd1
  -- Part 2: `ϱ(z.1 / d) * K2 t z`
  let K2_part : ℝ × ℝ → ℝ := fun z => ϱ.toFun (z.1 / d) * K2 t z
  have hK2_dom : ∀ z ∈ Sf, |K2_part z| ≤ (3 * (t : ℝ) + 1) * r₀⁻¹ ^ t * (rad z)⁻¹ ^ 2 := fun z hz => by
    have hz_ne : z ≠ 0 := by
      intro h0; subst h0
      have h0r : rad (0 : ℝ × ℝ) = 0 := by simp [rad]
      have hz2 : r₀ ≤ rad (0 : ℝ × ℝ) := hz.2
      rw [h0r] at hz2; linarith
    have hϱ_le : |ϱ.toFun (z.1 / d)| ≤ 1 := by rw [abs_of_nonneg (ϱ.range _).1]; exact (ϱ.range _).2
    have hpow : (rad z)⁻¹ ^ (t + 2) ≤ r₀⁻¹ ^ t * (rad z)⁻¹ ^ 2 := by
      rw [pow_add]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (inv_nonneg.2 (rad_nonneg z)) (inv_anti₀ hr₀_pos hz.2) t) (sq_nonneg _)
    dsimp only [K2_part]; rw [abs_mul]
    calc |ϱ.toFun (z.1 / d)| * |K2 t z|
        ≤ 1 * ((3 * (t : ℝ) + 1) * (rad z)⁻¹ ^ (t + 2)) :=
          mul_le_mul hϱ_le (abs_K2_le t hz_ne) (abs_nonneg _) zero_le_one
      _ ≤ (3 * (t : ℝ) + 1) * (r₀⁻¹ ^ t * (rad z)⁻¹ ^ 2) := by
          rw [one_mul]; exact mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = _ := by ring
  have hK2_int : IntegrableOn K2_part Sf volume := by
    refine (hfar.1.const_mul ((3 * (t : ℝ) + 1) * r₀⁻¹ ^ t)).mono'
      ((ϱ.smooth.continuous.measurable.comp (measurable_fst.div_const d)).mul hK2_m).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hSf_m] with z hz
    rw [Real.norm_eq_abs]; exact hK2_dom z hz
  have hK2_le : ∫ z in Sf, |K2_part z| ≤ (3 * (t : ℝ) + 1) * r₀⁻¹ ^ t * (8 * hi / r₀ ^ 2 + 8 * hi) := by
    calc ∫ z in Sf, |K2_part z|
        ≤ ∫ z in Sf, ((3 * (t : ℝ) + 1) * r₀⁻¹ ^ t) * (rad z)⁻¹ ^ 2 :=
          integral_mono_ae hK2_int.norm (hfar.1.const_mul _)
            (by filter_upwards [ae_restrict_mem hSf_m] with z hz; exact hK2_dom z hz)
      _ = ((3 * (t : ℝ) + 1) * r₀⁻¹ ^ t) * ∫ z in Sf, (rad z)⁻¹ ^ 2 := integral_const_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hfar.2 (by positivity)
  refine ⟨by dsimp only [M_K]; positivity, by dsimp only [M_far]; positivity,
    hK_m, hΦ_m, hΦ_bd, hΦ_par, hΦ_hom, hK_near, hK1_int.add hK2_int, ?_⟩
  calc ∫ z in Sf, |K z|
      ≤ ∫ z in Sf, (|K1_part z| + |K2_part z|) :=
        integral_mono_ae (hK1_int.add hK2_int).norm (hK1_int.norm.add hK2_int.norm)
          (Eventually.of_forall fun z => abs_add_le _ _)
    _ = (∫ z in Sf, |K1_part z|) + ∫ z in Sf, |K2_part z| := integral_add hK1_int.norm hK2_int.norm
    _ ≤ M_far := add_le_add hK1_le hK2_le

/-- General multilinear singular integral operator on the strip `S = univ ×ˢ [-2 hi, 2 hi]`:
`multiKernOp hi K p h t Z a = ∫ z in S, K z * p (a.2 - z.2) * (∏ r : Fin s, (h r a - h r (a - z))) * (Z a - Z (a - z)) ^ t`. -/
def multiKernOp (hi : ℝ) (K : ℝ × ℝ → ℝ) (p : ℝ → ℝ) {s : ℕ}
    (h : Fin s → ℝ × ℝ → ℝ) (t : ℕ) (Z : ℝ × ℝ → ℝ) (a : ℝ × ℝ) : ℝ :=
  ∫ z in (univ : Set ℝ) ×ˢ Icc (-(2 * hi)) (2 * hi),
    K z * p (a.2 - z.2) * (∏ r : Fin s, (h r a - h r (a - z))) * (Z a - Z (a - z)) ^ t

/-- Helper: `Fin (1 + s + t)` indexing of the factors `p(·.2 - z.2)`, `h r (·) - h r (· - z)`, and `Z (·) - Z (· - z)`
for `multiKernOp_smooth_Hm_bound`. -/
private def mkFactor (p : ℝ → ℝ) {s : ℕ} (h : Fin s → ℝ × ℝ → ℝ) (t : ℕ) (Z : ℝ × ℝ → ℝ)
    (z : ℝ × ℝ) (idx : Fin (1 + s + t)) (a : ℝ × ℝ) : ℝ :=
  if idx.1 = 0 then p (a.2 - z.2)
  else if hs : idx.1 - 1 < s then
    let r : Fin s := ⟨idx.1 - 1, hs⟩
    h r a - h r (a - z)
  else Z a - Z (a - z)

private lemma prod_mkFactor (p : ℝ → ℝ) {s : ℕ} (h : Fin s → ℝ × ℝ → ℝ) (t : ℕ) (Z : ℝ × ℝ → ℝ)
    (z a : ℝ × ℝ) :
    (∏ idx : Fin (1 + s + t), mkFactor p h t Z z idx a) =
      p (a.2 - z.2) * (∏ r : Fin s, (h r a - h r (a - z))) * (Z a - Z (a - z)) ^ t := by
  have h1 : ∏ idx : Fin (1 + s + t), mkFactor p h t Z z idx a =
      (∏ idx : Fin (1 + s), mkFactor p h t Z z (Fin.castAdd t idx) a) *
      (∏ idx : Fin t, mkFactor p h t Z z (Fin.natAdd (1 + s) idx) a) :=
    Fin.prod_univ_add (fun idx => mkFactor p h t Z z idx a)
  rw [h1]
  have h2 : ∏ idx : Fin (1 + s), mkFactor p h t Z z (Fin.castAdd t idx) a =
      p (a.2 - z.2) * ∏ r : Fin s, (h r a - h r (a - z)) := by
    have heq_cast : ∏ idx : Fin (1 + s), mkFactor p h t Z z (Fin.castAdd t idx) a =
        ∏ idx : Fin (s + 1), mkFactor p h t Z z (Fin.castAdd t (Fin.cast (by omega) idx)) a :=
      Fintype.prod_equiv (finCongr (by omega : 1 + s = s + 1)) _ _ fun idx => by
        have h' : Fin.cast (by omega : s + 1 = 1 + s) ((finCongr (by omega : 1 + s = s + 1)) idx) = idx := by ext; simp
        rw [h']
    rw [heq_cast, Fin.prod_univ_succ]
    refine congrArg₂ (· * ·) ?_ ?_
    · dsimp only [mkFactor]; simp
    · refine Finset.prod_congr rfl fun r _ => ?_
      dsimp only [mkFactor]
      have hne : (Fin.castAdd t (Fin.cast (by omega) r.succ) : Fin (1 + s + t)).1 ≠ 0 := by simp
      have hlt : (Fin.castAdd t (Fin.cast (by omega) r.succ) : Fin (1 + s + t)).1 - 1 < s := by simp [r.2]
      simp only [hne, ↓reduceIte, hlt, ↓reduceDIte]
      have hreq : (⟨(Fin.castAdd t (Fin.cast (by omega) r.succ) : Fin (1 + s + t)).1 - 1, hlt⟩ : Fin s) = r := by
        ext; simp
      rw [hreq]
  have h3 : ∏ idx : Fin t, mkFactor p h t Z z (Fin.natAdd (1 + s) idx) a = (Z a - Z (a - z)) ^ t := by
    have heq : ∀ idx : Fin t, mkFactor p h t Z z (Fin.natAdd (1 + s) idx) a = Z a - Z (a - z) := fun idx => by
      dsimp only [mkFactor]
      have hne : (Fin.natAdd (1 + s) idx : Fin (1 + s + t)).1 ≠ 0 := by simp
      have hnot : ¬((Fin.natAdd (1 + s) idx : Fin (1 + s + t)).1 - 1 < s) := by simp; omega
      simp only [hne, ↓reduceIte, hnot, ↓reduceDIte]
    simp_rw [heq, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [h2, h3]

/-- Helper: Leibniz `iteratedFDeriv` norm bound for a finite product of `C^k` functions at a point `a`. -/
private lemma norm_iteratedFDeriv_finset_prod_le {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {k : ℕ} {G : ι → ℝ × ℝ → ℝ} {M : ι → ℝ} (hM : ∀ r ∈ s, 0 ≤ M r)
    (hG_cd : ∀ r ∈ s, ContDiff ℝ (k : ℕ) (G r)) (a : ℝ × ℝ)
    (hG_bd : ∀ r ∈ s, ∀ l ≤ k, ‖iteratedFDeriv ℝ l (G r) a‖ ≤ M r) :
    ∀ l ≤ k, ‖iteratedFDeriv ℝ l (fun x => ∏ r ∈ s, G r x) a‖ ≤
      ((s.card : ℝ) + 1) ^ l * ∏ r ∈ s, M r := by
  induction s using Finset.induction_on with
  | empty =>
    intro l _
    have hfun' : (fun x : ℝ × ℝ => ∏ r ∈ (∅ : Finset ι), G r x) = fun _ => (1 : ℝ) := by ext; simp
    rw [hfun']
    simp only [Finset.prod_empty, Finset.card_empty, Nat.cast_zero, zero_add, one_pow, mul_one]
    rcases Nat.eq_zero_or_pos l with rfl | hl_pos
    · simp [norm_iteratedFDeriv_zero]
    · rw [congrFun (iteratedFDeriv_const_of_ne hl_pos.ne' (1 : ℝ)) a, Pi.zero_apply, norm_zero]
      exact zero_le_one
  | insert r s hr ih =>
    intro l hl
    have hfun : (fun x => ∏ u ∈ insert r s, G u x) = fun x => G r x * ∏ u ∈ s, G u x := by
      ext x; exact Finset.prod_insert hr
    rw [hfun, Finset.card_insert_of_notMem hr, Finset.prod_insert hr]
    have hcd1 : ContDiff ℝ (l : ℕ) (G r) :=
      (hG_cd r (Finset.mem_insert_self r s)).of_le (Nat.cast_le.2 hl)
    have hcd2 : ContDiff ℝ (l : ℕ) (fun x => ∏ u ∈ s, G u x) :=
      (contDiff_finset_prod s fun u hu => hG_cd u (Finset.mem_insert_of_mem hu)).of_le (Nat.cast_le.2 hl)
    have hleib := norm_iteratedFDeriv_mul_le (n := l) hcd1 hcd2 a le_rfl
    have hMr : 0 ≤ M r := hM r (Finset.mem_insert_self r s)
    have hMs : 0 ≤ ∏ u ∈ s, M u := Finset.prod_nonneg fun u hu => hM u (Finset.mem_insert_of_mem hu)
    calc ‖iteratedFDeriv ℝ l (fun x => G r x * ∏ u ∈ s, G u x) a‖
        ≤ ∑ j ∈ Finset.range (l + 1), (l.choose j : ℝ) * ‖iteratedFDeriv ℝ j (G r) a‖ *
            ‖iteratedFDeriv ℝ (l - j) (fun x => ∏ u ∈ s, G u x) a‖ := hleib
      _ ≤ ∑ j ∈ Finset.range (l + 1), (l.choose j : ℝ) * M r *
            (((s.card : ℝ) + 1) ^ (l - j) * ∏ u ∈ s, M u) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hjl : j ≤ l := Nat.le_of_lt_succ (Finset.mem_range.1 hj)
          have h1 := hG_bd r (Finset.mem_insert_self r s) j (hjl.trans hl)
          have h2 := ih (fun u hu => hM u (Finset.mem_insert_of_mem hu))
            (fun u hu => hG_cd u (Finset.mem_insert_of_mem hu))
            (fun u hu m hm => hG_bd u (Finset.mem_insert_of_mem hu) m hm) (l - j) ((Nat.sub_le l j).trans hl)
          exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)) h2 (norm_nonneg _) (by positivity)
      _ = (∑ j ∈ Finset.range (l + 1), (l.choose j : ℝ) * (1 : ℝ) ^ j * ((s.card : ℝ) + 1) ^ (l - j)) *
            (M r * ∏ u ∈ s, M u) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => ?_; rw [one_pow]; ring
      _ = (((s.card : ℝ) + 1) + 1) ^ l * (M r * ∏ u ∈ s, M u) := by
          rw [add_comm ((s.card : ℝ) + 1) 1, add_pow]; congr 1
          refine Finset.sum_congr rfl fun j _ => by ring
      _ = (((s.card + 1 : ℕ) : ℝ) + 1) ^ l * (M r * ∏ u ∈ s, M u) := by push_cast; ring

/-- Helper: `dxyAux` of a product `K * f` where `K` is constant. -/
private lemma dxyAux_const_mul {a b : ℕ} (c : ℝ) {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ (a + b : ℕ) f) (q : ℝ × ℝ) :
    dxyAux a b (fun x => c * f x) q = c * dxyAux a b f q := by
  dsimp only [dxyAux]
  change (iteratedFDeriv ℝ (a + b) (c • f) q) _ = _
  rw [iteratedFDeriv_const_smul_apply hf.contDiffAt, smul_apply, smul_eq_mul]

/-- Helper: single-term `L²` bound for `multiKernOp_smooth_Hm_bound` (one `(σ, τ)` pair with `countIdx σ 0 = 0`). -/
private lemma multiKernOp_term_L2 {lo hi N₀ : ℝ} (hlo : 0 < lo) (hlt : lo < hi) (hN₀ : 0 < N₀)
    {p : ℝ → ℝ} (hp_cd : ContDiff ℝ ∞ p) (hp_zero : ∀ y, |y| ∉ Ioo lo hi → p y = 0)
    {k : ℕ} (hk : 7 ≤ k) {C_si C_sob Mp : ℝ}
    (hC_si_pos : 0 < C_si) (hC_sob_pos : 0 < C_sob) (hMp_nn : 0 ≤ Mp)
    (hSI : ∀ (N : ℝ), N₀ ≤ N →
      ∀ (t : ℕ) (K Φ : ℝ × ℝ → ℝ) (M_K M_far : ℝ),
        0 ≤ M_K → 0 ≤ M_far → Measurable K → Measurable Φ →
        (∀ u : ℝ × ℝ, |Φ u| ≤ M_K) →
        (∀ u : ℝ × ℝ, Φ (-u) = (-1 : ℝ) ^ (t + 1) * Φ u) →
        (∀ {s : ℝ}, 0 < s → ∀ u : ℝ × ℝ, Φ (s • u) = Φ u) →
        (∀ z : ℝ × ℝ, 0 < rad z → rad z < bandRad lo → K z = (rad z)⁻¹ ^ (t + 2) * Φ z) →
        IntegrableOn K (((univ : Set ℝ) ×ˢ Icc (-(2 * hi)) (2 * hi)) ∩ {z | bandRad lo ≤ rad z}) volume →
        (∫ z in (((univ : Set ℝ) ×ˢ Icc (-(2 * hi)) (2 * hi)) ∩ {z | bandRad lo ≤ rad z}), |K z|) ≤ M_far →
        ∀ (p' : ℝ → ℝ) (Mp' : ℝ), 0 ≤ Mp' →
          ContDiff ℝ (1 : ℕ) p' → (∀ y, |y| ∉ Ioo lo hi → p' y = 0) →
          (∀ y, |p' y| ≤ Mp') → (∀ y, |deriv p' y| ≤ Mp') →
          ∀ (g : Fin t → ℝ × ℝ → ℝ) (G : Fin t → ℝ),
            (∀ r, 0 ≤ G r) → (∀ r, ContDiff ℝ (2 : ℕ) (g r)) →
            (∀ r, ∀ l ≤ 2, ∀ q ∈ (univ : Set ℝ) ×ˢ cylE lo hi, ‖iteratedFDeriv ℝ l (g r) q‖ ≤ G r) →
            ∀ (w : ℝ × ℝ → ℝ), ContDiff ℝ (1 : ℕ) w →
              (∀ x y : ℝ, w (x + 2 * π * N, y) = w (x, y)) →
              ∫ a, (∫ z in (univ : Set ℝ) ×ˢ Icc (-(2 * hi)) (2 * hi),
                K z * p' (a.2 - z.2) * (∏ r : Fin t, (g r a - g r (a - z))) * (w a - w (a - z))) ^ 2 ∂(cylμ (2 * π * N) lo hi) ≤
                (C_si * (M_K + M_far) * Mp' * ((t : ℝ) + 1) * (4 : ℝ) ^ t * (∏ r : Fin t, G r)) ^ 2 *
                  ∫ a, w a ^ 2 ∂(cylμ (2 * π * N) lo hi))
    (hSob : ∀ (P : ℝ), 2 * π * N₀ ≤ P → ∀ (u : ℝ × ℝ → ℝ),
      ContDiff ℝ ∞ u → (∀ x y : ℝ, u (x + P, y) = u (x, y)) →
      ∀ l ≤ k - 2, ∀ q ∈ (univ : Set ℝ) ×ˢ cylE lo hi,
        ‖iteratedFDeriv ℝ l u q‖ ≤
          C_sob * √(∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (k - i + 1),
            ∫ q', dxyAux i j u q' ^ 2 ∂(cylμ P lo hi)))
    (hMp : ∀ n ≤ k + 1, ∀ y : ℝ, |deriv^[n] p y| ≤ Mp)
    {N : ℝ} (hN_ge : N₀ ≤ N) {s t : ℕ} (hs_pos : 1 ≤ s)
    {K Φ : ℝ × ℝ → ℝ} {M_K M_far : ℝ}
    (hMK : 0 ≤ M_K) (hMfar : 0 ≤ M_far) (hK_m : Measurable K) (hΦ_m : Measurable Φ)
    (hΦ_bd : ∀ u, |Φ u| ≤ M_K) (hΦ_par : ∀ u, Φ (-u) = (-1 : ℝ) ^ (s + t) * Φ u)
    (hΦ_hom : ∀ {c : ℝ}, 0 < c → ∀ u, Φ (c • u) = Φ u)
    (hK_near : ∀ z, 0 < rad z → rad z < bandRad lo → K z = (rad z)⁻¹ ^ (s + t + 1) * Φ z)
    (hK_far_int : IntegrableOn K (((univ : Set ℝ) ×ˢ Icc (-(2 * hi)) (2 * hi)) ∩ {z | bandRad lo ≤ rad z}) volume)
    (hK_far_le : ∫ z in (((univ : Set ℝ) ×ˢ Icc (-(2 * hi)) (2 * hi)) ∩ {z | bandRad lo ≤ rad z}), |K z| ≤ M_far)
    {h : Fin s → ℝ × ℝ → ℝ} {B : Fin s → ℝ}
    (hB_nn : ∀ r, 0 ≤ B r) (hh_cd : ∀ r, ContDiff ℝ ∞ (h r))
    (hh_per : ∀ r x y, h r (x + 2 * π * N, y) = h r (x, y))
    (hh_Hm : ∀ r, ∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (k - i + 1),
      ∫ q, dxyAux i j (h r) q ^ 2 ∂(cylμ (2 * π * N) lo hi) ≤ B r ^ 2)
    {Z : ℝ × ℝ → ℝ} {δ : ℝ} (hδ : 0 ≤ δ) (hZ_cd : ContDiff ℝ (k + 2 : ℕ) Z)
    (hZ_bd : ∀ l ≤ k + 2, ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ l Z q‖ ≤ δ)
    {i j : ℕ} (hij : i + j ≤ k)
    (σ : Fin i → Fin (1 + s + t)) (τ : Fin j → Fin (1 + s + t)) :
    let μ := cylμ (2 * π * N) lo hi
    let S := (univ : Set ℝ) ×ˢ Icc (-(2 * hi)) (2 * hi)
    let T : ℝ × ℝ → ℝ := fun a =>
      ∫ z in S, K z * ∏ idx : Fin (1 + s + t),
        dxyAux (countIdx σ idx) (countIdx τ idx) (mkFactor p h t Z z idx) a
    let C_sob1 := max C_sob 1
    let B_term := C_si * (M_K + M_far) * Mp * ((s + t : ℕ) : ℝ) * (4 : ℝ) ^ (s + t) *
      C_sob1 ^ (s + t) * (∏ r : Fin s, B r) * δ ^ t
    MemLp T 2 μ ∧ ∫ a, T a ^ 2 ∂μ ≤ B_term ^ 2 := by
  intro μ S T C_sob1 B_term
  have hN_pos : 0 < N := lt_of_lt_of_le hN₀ hN_ge
  have hP_pos : 0 < 2 * π * N := by positivity
  have hP_ge : 2 * π * N₀ ≤ 2 * π * N := by nlinarith [pi_pos]
  have hC_sob1_ge : 1 ≤ C_sob1 := le_max_right _ _
  have hC_sob1_pos : 0 < C_sob1 := lt_of_lt_of_le zero_lt_one hC_sob1_ge
  have hBterm_nn : 0 ≤ B_term := by
    dsimp only [B_term]; exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
      hC_si_pos.le (add_nonneg hMK hMfar)) hMp_nn) (Nat.cast_nonneg _)) (by positivity)) (by positivity))
      (Finset.prod_nonneg fun r _ => hB_nn r)) (pow_nonneg hδ t)
  -- Case 1: `countIdx σ ⟨0, ...⟩ ≠ 0` → `T` is identically `0`!
  let idx0 : Fin (1 + s + t) := ⟨0, by omega⟩
  by_cases hσ0 : countIdx σ idx0 ≠ 0
  · have hT0 : T = fun _ => 0 := by
      ext a; dsimp only [T]
      have hzero : ∀ z : ℝ × ℝ,
          K z * ∏ idx : Fin (1 + s + t), dxyAux (countIdx σ idx) (countIdx τ idx) (mkFactor p h t Z z idx) a = 0 := by
        intro z
        have hfac0 : dxyAux (countIdx σ idx0) (countIdx τ idx0) (mkFactor p h t Z z idx0) a = 0 := by
          have hmk0 : mkFactor p h t Z z idx0 = fun x => p (x.2 - z.2) := by
            ext x; simp [mkFactor, idx0]
          rw [hmk0, dxyAux_comp_sub_snd hp_cd z.2, ite_eq_right_iff.2 fun h => absurd h hσ0]
        rw [Finset.prod_eq_zero (Finset.mem_univ idx0) hfac0, mul_zero]
      simp_rw [hzero, integral_zero]
    rw [hT0]
    exact ⟨MemLp.zero, by simp [sq_nonneg]⟩
  · push Not at hσ0
    -- Case 2: `countIdx σ idx0 = 0`!
    let idxH : Fin s → Fin (1 + s + t) := fun r => ⟨r.1 + 1, by omega⟩
    let idxZ : Fin t → Fin (1 + s + t) := fun q => ⟨1 + s + q.1, by omega⟩
    let dH : Fin s → ℕ := fun r => countIdx σ (idxH r) + countIdx τ (idxH r)
    have hne_s : (Finset.univ : Finset (Fin s)).Nonempty := ⟨⟨0, hs_pos⟩, Finset.mem_univ _⟩
    obtain ⟨rStar, _, hrStar_max⟩ := Finset.exists_max_image Finset.univ dH hne_s
    -- Skip `rStar` via `Fin.succAbove` on `Fin ((s - 1) + 1) ≃ Fin s`!
    let e_s : Fin ((s - 1) + 1) ≃ Fin s := finCongr (by omega)
    let rStar' : Fin ((s - 1) + 1) := e_s.symm rStar
    let skip : Fin (s - 1) → Fin s := fun u => e_s (rStar'.succAbove u)
    have hskip_ne : ∀ u : Fin (s - 1), skip u ≠ rStar := fun u h => by
      have h1 : rStar'.succAbove u = rStar' := e_s.injective (h.trans (e_s.apply_symm_apply rStar).symm)
      exact Fin.succAbove_ne rStar' u h1
    have hprod_split : ∀ (f : Fin s → ℝ), (∏ r : Fin s, f r) = f rStar * ∏ u : Fin (s - 1), f (skip u) := fun f => by
      have h1 : (∏ r : Fin s, f r) = ∏ r' : Fin ((s - 1) + 1), f (e_s r') :=
        (Fintype.prod_equiv e_s (fun r' => f (e_s r')) f (fun _ => rfl)).symm
      rw [h1, Fin.prod_univ_succAbove _ rStar']
      simp [rStar', skip]
    -- Derivative order sum bound: `∑ r : Fin s, dH r ≤ i + j ≤ k`
    have hdH_sum : ∑ r : Fin s, dH r ≤ i + j := by
      have h1 : ∑ r : Fin s, countIdx σ (idxH r) ≤ i := by
        have hinj : Function.Injective idxH := fun r₁ r₂ h => Fin.ext (by have := congrArg Fin.val h; dsimp only [idxH] at this; omega)
        calc ∑ r : Fin s, countIdx σ (idxH r)
            = ∑ idx ∈ Finset.univ.image idxH, countIdx σ idx := (Finset.sum_image fun _ _ _ _ h => hinj h).symm
          _ ≤ ∑ idx : Fin (1 + s + t), countIdx σ idx :=
              Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
          _ = i := sum_countIdx σ
      have h2 : ∑ r : Fin s, countIdx τ (idxH r) ≤ j := by
        have hinj : Function.Injective idxH := fun r₁ r₂ h => Fin.ext (by have := congrArg Fin.val h; dsimp only [idxH] at this; omega)
        calc ∑ r : Fin s, countIdx τ (idxH r)
            = ∑ idx ∈ Finset.univ.image idxH, countIdx τ idx := (Finset.sum_image fun _ _ _ _ h => hinj h).symm
          _ ≤ ∑ idx : Fin (1 + s + t), countIdx τ idx :=
              Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
          _ = j := sum_countIdx τ
      rw [Finset.sum_add_distrib]; omega
    -- For every `u : Fin (s - 1)`, `dH (skip u) + 2 ≤ k - 2`!
    have hd_skip : ∀ u : Fin (s - 1), dH (skip u) + 2 ≤ k - 2 := fun u => by
      have hpair : dH (skip u) + dH rStar ≤ ∑ r : Fin s, dH r := by
        have hsub : ({skip u, rStar} : Finset (Fin s)) ⊆ Finset.univ := Finset.subset_univ _
        have hle := Finset.sum_le_sum_of_subset hsub (f := dH)
        rw [Finset.sum_pair (hskip_ne u)] at hle; exact hle
      have hle_max : dH (skip u) ≤ dH rStar := hrStar_max (skip u) (Finset.mem_univ _)
      omega
    -- Define `p'`, `w`, `g : Fin (s - 1 + t) → ...`, `G : Fin (s - 1 + t) → ℝ`
    let p' : ℝ → ℝ := deriv^[countIdx τ idx0] p
    have hp'_cd : ContDiff ℝ (1 : ℕ) p' := (contDiff_infty_iterate_deriv hp_cd (countIdx τ idx0)).of_le (by simp)
    have hp'_zero : ∀ y, |y| ∉ Ioo lo hi → p' y = 0 :=
      deriv_iterate_zero_outside hlo hlt hp_cd hp_zero (countIdx τ idx0)
    have hτ0_le : countIdx τ idx0 ≤ k := (countIdx_le τ idx0).trans (by omega)
    have hp'_bd : ∀ y, |p' y| ≤ Mp := hMp (countIdx τ idx0) (by omega)
    have hp''_bd : ∀ y, |deriv p' y| ≤ Mp := fun y => by
      have heq : deriv p' y = deriv^[countIdx τ idx0 + 1] p y := (Function.iterate_succ_apply' deriv _ p).symm ▸ rfl
      rw [heq]; exact hMp (countIdx τ idx0 + 1) (by omega) y
    let w : ℝ × ℝ → ℝ := dxyAux (countIdx σ (idxH rStar)) (countIdx τ (idxH rStar)) (h rStar)
    have hw_cd : ContDiff ℝ (1 : ℕ) w :=
      (dxyAux_contDiff_and_norm_le ((hh_cd rStar).of_le (by simp))).1
    have hw_per : ∀ x y : ℝ, w (x + 2 * π * N, y) = w (x, y) :=
      dxyAux_periodic ((hh_cd rStar).of_le (by simp)) (hh_per rStar)
    have hw_L2 : ∫ a, w a ^ 2 ∂μ ≤ B rStar ^ 2 := by
      have ha_le : countIdx σ (idxH rStar) ≤ k := (countIdx_le σ _).trans (by omega)
      have hab_le : countIdx σ (idxH rStar) + countIdx τ (idxH rStar) ≤ k := by
        have h1 : dH rStar ≤ ∑ r : Fin s, dH r := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ rStar)
        have h2 : dH rStar = countIdx σ (idxH rStar) + countIdx τ (idxH rStar) := rfl
        omega
      have hmem1 : countIdx σ (idxH rStar) ∈ Finset.range (k + 1) := Finset.mem_range.2 (by omega)
      have hmem2 : countIdx τ (idxH rStar) ∈ Finset.range (k - countIdx σ (idxH rStar) + 1) :=
        Finset.mem_range.2 (by omega)
      have hle_sum : ∫ a, dxyAux (countIdx σ (idxH rStar)) (countIdx τ (idxH rStar)) (h rStar) a ^ 2 ∂μ ≤
          ∑ i' ∈ Finset.range (k + 1), ∑ j' ∈ Finset.range (k - i' + 1),
            ∫ q, dxyAux i' j' (h rStar) q ^ 2 ∂μ :=
        (Finset.single_le_sum (f := fun j' => ∫ q, dxyAux (countIdx σ (idxH rStar)) j' (h rStar) q ^ 2 ∂μ)
          (fun _ _ => integral_nonneg fun _ => sq_nonneg _) hmem2).trans
          (Finset.single_le_sum (f := fun i' => ∑ j' ∈ Finset.range (k - i' + 1),
              ∫ q, dxyAux i' j' (h rStar) q ^ 2 ∂μ)
            (fun _ _ => Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _) hmem1)
      exact hle_sum.trans (hh_Hm rStar)
    let g : Fin (s - 1 + t) → ℝ × ℝ → ℝ := fun m =>
      if hm : m.1 < s - 1 then
        let u : Fin (s - 1) := ⟨m.1, hm⟩
        dxyAux (countIdx σ (idxH (skip u))) (countIdx τ (idxH (skip u))) (h (skip u))
      else
        let q : Fin t := ⟨m.1 - (s - 1), by omega⟩
        dxyAux (countIdx σ (idxZ q)) (countIdx τ (idxZ q)) Z
    let G : Fin (s - 1 + t) → ℝ := fun m =>
      if hm : m.1 < s - 1 then C_sob1 * B (skip ⟨m.1, hm⟩) else δ
    have hG_nn : ∀ m, 0 ≤ G m := fun m => by
      dsimp only [G]; split_ifs with hm
      · exact mul_nonneg hC_sob1_pos.le (hB_nn _)
      · exact hδ
    have hg_cd : ∀ m, ContDiff ℝ (2 : ℕ) (g m) := fun m => by
      dsimp only [g]; split_ifs with hm
      · exact (dxyAux_contDiff_and_norm_le ((hh_cd _).of_le (by simp))).1
      · have hdq : countIdx σ (idxZ ⟨m.1 - (s - 1), by omega⟩) + countIdx τ (idxZ ⟨m.1 - (s - 1), by omega⟩) ≤ k :=
          (Nat.add_le_add (countIdx_le σ _) (countIdx_le τ _)).trans hij
        exact (dxyAux_contDiff_and_norm_le (hZ_cd.of_le (Nat.cast_le.2 (by omega)))).1
    have hg_bd : ∀ m, ∀ l ≤ 2, ∀ q ∈ (univ : Set ℝ) ×ˢ cylE lo hi, ‖iteratedFDeriv ℝ l (g m) q‖ ≤ G m := by
      intro m l hl q hq
      dsimp only [g, G]; split_ifs with hm
      · let u : Fin (s - 1) := ⟨m.1, hm⟩
        have hstep1 := (dxyAux_contDiff_and_norm_le (a := countIdx σ (idxH (skip u)))
          (b := countIdx τ (idxH (skip u))) (r := 2) ((hh_cd (skip u)).of_le (by simp))).2 l hl q
        have hord : countIdx σ (idxH (skip u)) + countIdx τ (idxH (skip u)) + l ≤ k - 2 := by
          have := hd_skip u; dsimp only [dH] at this; omega
        have hstep2 := hSob (2 * π * N) hP_ge (h (skip u)) (hh_cd (skip u)) (hh_per (skip u)) _ hord q hq
        have hsr : √(∑ i' ∈ Finset.range (k + 1), ∑ j' ∈ Finset.range (k - i' + 1),
            ∫ q', dxyAux i' j' (h (skip u)) q' ^ 2 ∂μ) ≤ B (skip u) := by
          have := Real.sqrt_le_sqrt (hh_Hm (skip u))
          rwa [Real.sqrt_sq (hB_nn (skip u))] at this
        calc ‖iteratedFDeriv ℝ l _ q‖
            ≤ ‖iteratedFDeriv ℝ _ (h (skip u)) q‖ := hstep1
          _ ≤ C_sob * √(∑ i' ∈ Finset.range (k + 1), ∑ j' ∈ Finset.range (k - i' + 1),
                ∫ q', dxyAux i' j' (h (skip u)) q' ^ 2 ∂μ) := hstep2
          _ ≤ C_sob * B (skip u) := mul_le_mul_of_nonneg_left hsr hC_sob_pos.le
          _ ≤ C_sob1 * B (skip u) := mul_le_mul_of_nonneg_right (le_max_left _ _) (hB_nn _)
      · let rZ : Fin t := ⟨m.1 - (s - 1), by omega⟩
        have hdq : countIdx σ (idxZ rZ) + countIdx τ (idxZ rZ) ≤ k :=
          (Nat.add_le_add (countIdx_le σ _) (countIdx_le τ _)).trans hij
        have hstep1 := (dxyAux_contDiff_and_norm_le (a := countIdx σ (idxZ rZ))
          (b := countIdx τ (idxZ rZ)) (r := 2) (hZ_cd.of_le (Nat.cast_le.2 (by omega)))).2 l hl q
        exact hstep1.trans (hZ_bd _ (by omega) q)
    -- Identify `T a` with the `odd_tail_L2_bound` integrand!
    have hT_eq : ∀ a : ℝ × ℝ, T a = ∫ z in S, K z * p' (a.2 - z.2) *
        (∏ m : Fin (s - 1 + t), (g m a - g m (a - z))) * (w a - w (a - z)) := by
      intro a; dsimp only [T]; congr 1; ext z
      have hprod_idx : ∏ idx : Fin (1 + s + t),
            dxyAux (countIdx σ idx) (countIdx τ idx) (mkFactor p h t Z z idx) a =
          p' (a.2 - z.2) * (∏ m : Fin (s - 1 + t), (g m a - g m (a - z))) * (w a - w (a - z)) := by
        rw [Fin.prod_univ_add]
        have hpart1 : ∏ idx : Fin (1 + s),
              dxyAux (countIdx σ (Fin.castAdd t idx)) (countIdx τ (Fin.castAdd t idx))
                (mkFactor p h t Z z (Fin.castAdd t idx)) a =
            p' (a.2 - z.2) * ((w a - w (a - z)) *
              ∏ u : Fin (s - 1), (g (Fin.castAdd t u) a - g (Fin.castAdd t u) (a - z))) := by
          have heq_c : ∏ idx : Fin (1 + s),
                dxyAux (countIdx σ (Fin.castAdd t idx)) (countIdx τ (Fin.castAdd t idx))
                  (mkFactor p h t Z z (Fin.castAdd t idx)) a =
              ∏ idx : Fin (s + 1),
                dxyAux (countIdx σ (Fin.castAdd t (Fin.cast (by omega) idx)))
                  (countIdx τ (Fin.castAdd t (Fin.cast (by omega) idx)))
                  (mkFactor p h t Z z (Fin.castAdd t (Fin.cast (by omega) idx))) a :=
            Fintype.prod_equiv (finCongr (by omega : 1 + s = s + 1)) _ _ fun idx => by
              have : Fin.cast (by omega : s + 1 = 1 + s) ((finCongr (by omega : 1 + s = s + 1)) idx) = idx := by ext; simp
              rw [this]
          rw [heq_c, Fin.prod_univ_succ]
          congr 1
          · have hidx_eq : Fin.castAdd t (Fin.cast (by omega) (0 : Fin (s + 1))) = idx0 := by ext; simp [idx0]
            have hmk0 : mkFactor p h t Z z idx0 = fun x => p (x.2 - z.2) := by ext x; simp [mkFactor, idx0]
            rw [hidx_eq, hmk0, dxyAux_comp_sub_snd hp_cd z.2, hσ0]; simp [p']
          · have hfac_h : ∀ r : Fin s,
                dxyAux (countIdx σ (Fin.castAdd t (Fin.cast (by omega) r.succ)))
                  (countIdx τ (Fin.castAdd t (Fin.cast (by omega) r.succ)))
                  (mkFactor p h t Z z (Fin.castAdd t (Fin.cast (by omega) r.succ))) a =
                dxyAux (countIdx σ (idxH r)) (countIdx τ (idxH r)) (h r) a -
                  dxyAux (countIdx σ (idxH r)) (countIdx τ (idxH r)) (h r) (a - z) := fun r => by
              have hidx_eq : Fin.castAdd t (Fin.cast (by omega) r.succ) = idxH r := by ext; simp [idxH]
              have hmk_h : mkFactor p h t Z z (idxH r) = fun x => h r x - h r (x - z) := by
                ext x; dsimp only [mkFactor, idxH]
                have hne : r.1 + 1 ≠ 0 := Nat.succ_ne_zero _
                have hlt' : r.1 + 1 - 1 < s := by omega
                simp only [hne, ↓reduceIte, hlt', ↓reduceDIte]
                have hreq : (⟨r.1 + 1 - 1, hlt'⟩ : Fin s) = r := by ext; simp
                rw [hreq]
              rw [hidx_eq, hmk_h, dxyAux_sub_shift ((hh_cd r).of_le (by simp)) z a]
            simp_rw [hfac_h]
            rw [hprod_split]
            congr 1
            refine Finset.prod_congr rfl fun u _ => ?_
            dsimp only [g]; simp [u.2]
        have hpart2 : ∏ q : Fin t,
              dxyAux (countIdx σ (Fin.natAdd (1 + s) q)) (countIdx τ (Fin.natAdd (1 + s) q))
                (mkFactor p h t Z z (Fin.natAdd (1 + s) q)) a =
            ∏ q : Fin t, (g (Fin.natAdd (s - 1) q) a - g (Fin.natAdd (s - 1) q) (a - z)) := by
          refine Finset.prod_congr rfl fun q _ => ?_
          have hidx_eq : Fin.natAdd (1 + s) q = idxZ q := by ext; simp [idxZ]
          have hmk_z : mkFactor p h t Z z (idxZ q) = fun x => Z x - Z (x - z) := by
            ext x; dsimp only [mkFactor, idxZ]
            have hne : 1 + s + q.1 ≠ 0 := by omega
            have hnot : ¬(1 + s + q.1 - 1 < s) := by omega
            simp only [hne, ↓reduceIte, hnot, ↓reduceDIte]
          have hdq : countIdx σ (idxZ q) + countIdx τ (idxZ q) ≤ k :=
            (Nat.add_le_add (countIdx_le σ _) (countIdx_le τ _)).trans hij
          rw [hidx_eq, hmk_z, dxyAux_sub_shift (hZ_cd.of_le (Nat.cast_le.2 (by omega))) z a]
          dsimp only [g]
          have hnot : ¬((Fin.natAdd (s - 1) q : Fin (s - 1 + t)).1 < s - 1) := by simp
          simp only [hnot, ↓reduceDIte]
          have hqeq : (⟨(Fin.natAdd (s - 1) q : Fin (s - 1 + t)).1 - (s - 1), by omega⟩ : Fin t) = q := by
            ext; simp
          rw [hqeq]
        rw [hpart1, hpart2, Fin.prod_univ_add]
        ring
      rw [hprod_idx]; ring
    -- Apply `odd_tail_L2_bound` (`hSI`) at degree `t' = s - 1 + t`!
    have ht'_add1 : s - 1 + t + 1 = s + t := by omega
    have ht'_add2 : s - 1 + t + 2 = s + t + 1 := by omega
    have hL2_raw := hSI N hN_ge (s - 1 + t) K Φ M_K M_far hMK hMfar hK_m hΦ_m hΦ_bd
      (by simpa only [ht'_add1] using hΦ_par) hΦ_hom (by simpa only [ht'_add2] using hK_near)
      hK_far_int hK_far_le p' Mp hMp_nn hp'_cd hp'_zero hp'_bd hp''_bd g G hG_nn hg_cd hg_bd w hw_cd hw_per
    -- Compute `∏ m, G m`
    have hprod_G : (∏ m : Fin (s - 1 + t), G m) * B rStar = C_sob1 ^ (s - 1) * (∏ r : Fin s, B r) * δ ^ t := by
      rw [Fin.prod_univ_add]
      have h1 : ∏ u : Fin (s - 1), G (Fin.castAdd t u) = C_sob1 ^ (s - 1) * ∏ u : Fin (s - 1), B (skip u) := by
        have heq : ∀ u : Fin (s - 1), G (Fin.castAdd t u) = C_sob1 * B (skip u) := fun u => by
          dsimp only [G]; simp [u.2]
        simp_rw [heq, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have h2 : ∏ q : Fin t, G (Fin.natAdd (s - 1) q) = δ ^ t := by
        have heq : ∀ q : Fin t, G (Fin.natAdd (s - 1) q) = δ := fun q => by
          dsimp only [G]; simp
        simp_rw [heq, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [h1, h2, hprod_split B]; ring
    have hB_cmp : C_si * (M_K + M_far) * Mp * ((s - 1 + t : ℝ) + 1) * (4 : ℝ) ^ (s - 1 + t) *
        (∏ m : Fin (s - 1 + t), G m) * B rStar ≤ B_term := by
      have heq_t : ((s - 1 + t : ℕ) : ℝ) + 1 = ((s + t : ℕ) : ℝ) := by exact_mod_cast ht'_add1
      have h4_le : (4 : ℝ) ^ (s - 1 + t) ≤ (4 : ℝ) ^ (s + t) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have hC_le : C_sob1 ^ (s - 1) ≤ C_sob1 ^ (s + t) :=
        pow_le_pow_right₀ hC_sob1_ge (by omega)
      have hL : C_si * (M_K + M_far) * Mp * (((s - 1 + t : ℕ) : ℝ) + 1) * (4 : ℝ) ^ (s - 1 + t) *
          (∏ m : Fin (s - 1 + t), G m) * B rStar =
          (C_si * (M_K + M_far) * Mp * ((s + t : ℕ) : ℝ) * ((∏ r : Fin s, B r) * δ ^ t)) *
            ((4 : ℝ) ^ (s - 1 + t) * C_sob1 ^ (s - 1)) := by
        rw [heq_t, mul_assoc _ (∏ m, G m), hprod_G]; ring
      have hR : B_term = (C_si * (M_K + M_far) * Mp * ((s + t : ℕ) : ℝ) * ((∏ r : Fin s, B r) * δ ^ t)) *
          ((4 : ℝ) ^ (s + t) * C_sob1 ^ (s + t)) := by
        dsimp only [B_term]; ring
      rw [show (s - 1 + t : ℝ) + 1 = ((s - 1 + t : ℕ) : ℝ) + 1 by push_cast [Nat.cast_sub hs_pos]; ring, hL, hR]
      refine mul_le_mul_of_nonneg_left (mul_le_mul h4_le hC_le (by positivity) (by positivity)) ?_
      exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hC_si_pos.le (add_nonneg hMK hMfar)) hMp_nn)
        (Nat.cast_nonneg _)) (mul_nonneg (Finset.prod_nonneg fun r _ => hB_nn r) (pow_nonneg hδ t))
    have hT_sq_le : ∫ a, T a ^ 2 ∂μ ≤ B_term ^ 2 := by
      simp_rw [hT_eq]
      calc ∫ a, (∫ z in S, K z * p' (a.2 - z.2) * (∏ m : Fin (s - 1 + t), (g m a - g m (a - z))) * (w a - w (a - z))) ^ 2 ∂μ
          ≤ (C_si * (M_K + M_far) * Mp * (((s - 1 + t : ℕ) : ℝ) + 1) * (4 : ℝ) ^ (s - 1 + t) * (∏ m : Fin (s - 1 + t), G m)) ^ 2 *
              ∫ a, w a ^ 2 ∂μ := hL2_raw
        _ ≤ (C_si * (M_K + M_far) * Mp * (((s - 1 + t : ℕ) : ℝ) + 1) * (4 : ℝ) ^ (s - 1 + t) * (∏ m : Fin (s - 1 + t), G m)) ^ 2 *
              B rStar ^ 2 := mul_le_mul_of_nonneg_left hw_L2 (sq_nonneg _)
        _ = (C_si * (M_K + M_far) * Mp * (((s - 1 + t : ℕ) : ℝ) + 1) * (4 : ℝ) ^ (s - 1 + t) * (∏ m : Fin (s - 1 + t), G m) * B rStar) ^ 2 := by ring
        _ ≤ B_term ^ 2 := pow_le_pow_left₀ (by
            have hPG : 0 ≤ ∏ m : Fin (s - 1 + t), G m := Finset.prod_nonneg fun m _ => hG_nn m
            exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
              hC_si_pos.le (add_nonneg hMK hMfar)) hMp_nn) (by positivity)) (by positivity)) hPG) (hB_nn rStar))
            (by simpa only [Nat.cast_add, Nat.cast_sub hs_pos, Nat.cast_one] using hB_cmp) 2
    -- Measurability of `T` for `MemLp T 2 μ`
    have hT_am : AEStronglyMeasurable T μ := by
      have hjoint : Measurable (fun az : (ℝ × ℝ) × (ℝ × ℝ) =>
          K az.2 * p' (az.1.2 - az.2.2) * (∏ m : Fin (s - 1 + t), (g m az.1 - g m (az.1 - az.2))) *
            (w az.1 - w (az.1 - az.2))) := by
        have hm1 : Measurable (fun az : (ℝ × ℝ) × (ℝ × ℝ) => K az.2) := hK_m.comp measurable_snd
        have hm2 : Measurable (fun az : (ℝ × ℝ) × (ℝ × ℝ) => p' (az.1.2 - az.2.2)) :=
          hp'_cd.continuous.measurable.comp ((measurable_snd.comp measurable_fst).sub (measurable_snd.comp measurable_snd))
        have hm3 : Measurable (fun az : (ℝ × ℝ) × (ℝ × ℝ) => ∏ m : Fin (s - 1 + t), (g m az.1 - g m (az.1 - az.2))) :=
          Finset.measurable_prod _ fun m _ =>
            ((hg_cd m).continuous.measurable.comp measurable_fst).sub
              ((hg_cd m).continuous.measurable.comp (measurable_fst.sub measurable_snd))
        have hm4 : Measurable (fun az : (ℝ × ℝ) × (ℝ × ℝ) => w az.1 - w (az.1 - az.2)) :=
          (hw_cd.continuous.measurable.comp measurable_fst).sub
            (hw_cd.continuous.measurable.comp (measurable_fst.sub measurable_snd))
        exact ((hm1.mul hm2).mul hm3).mul hm4
      rw [show T = fun a => ∫ z in S, K z * p' (a.2 - z.2) * (∏ m : Fin (s - 1 + t), (g m a - g m (a - z))) *
          (w a - w (a - z)) from funext hT_eq]
      exact (hjoint.stronglyMeasurable.integral_prod_right' (ν := volume.restrict S)).aestronglyMeasurable
    -- Check `Integrable (fun a => T a ^ 2) μ` from `hT_sq_le`? Wait: `∫ a, T a ^ 2` could be `0` if NOT integrable!
    -- Instead, prove `T` is bounded on `univ ×ˢ cylE lo hi` (hence `MemLp T 2 μ` directly on finite measure `μ`!)
    have hT_mem : MemLp T 2 μ := by
      have : IsFiniteMeasure μ := isFiniteMeasure_cylμ hP_pos hlo hlt
      obtain ⟨Mw, hMw_nn, hMw⟩ := exists_bound_periodic_cylE hP_pos hlo hlt hw_cd.continuous hw_per
      -- Also bound `‖fderiv ℝ w q‖` on `univ ×ˢ Icc (-2 hi) (2 hi)` (since `w` is smooth `2πN`-periodic!)
      have hex_Lw : ∃ Lw ≥ 0, ∀ q : ℝ × ℝ, |q.2| ≤ 2 * hi → ‖fderiv ℝ w q‖ ≤ Lw := by
        have hcont : Continuous (fun q : ℝ × ℝ => ‖fderiv ℝ w q‖) := (hw_cd.continuous_fderiv (by simp)).norm
        obtain ⟨L0, hL0⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
          (s := Icc 0 (2 * π * N) ×ˢ Icc (-(2 * hi)) (2 * hi)) hcont.continuousOn
        refine ⟨max L0 0, le_max_right _ _, fun q hq => ?_⟩
        have hmod := toIocMod_mem_Ioc hP_pos 0 q.1
        have hper_fd : ∀ n : ℤ, fderiv ℝ w (q.1 + (n : ℝ) * (2 * π * N), q.2) = fderiv ℝ w q := fun n => by
          have hshift : (fun x : ℝ × ℝ => w (x + ((n : ℝ) * (2 * π * N), 0))) = w := by
            ext ⟨u, v⟩
            change w (u + (n : ℝ) * (2 * π * N), v + 0) = w (u, v)
            rw [add_zero]
            induction n using Int.induction_on with
            | zero => simp
            | succ m ih =>
              have : u + (((m : ℤ) + 1 : ℤ) : ℝ) * (2 * π * N) = (u + ((m : ℤ) : ℝ) * (2 * π * N)) + 2 * π * N := by push_cast; ring
              rw [this, hw_per _ v, ih]
            | pred m ih =>
              have heq : u + ((-(m : ℤ) - 1 : ℤ) : ℝ) * (2 * π * N) + 2 * π * N =
                  u + ((-(m : ℤ) : ℤ) : ℝ) * (2 * π * N) := by push_cast; ring
              have hstep := hw_per (u + ((-(m : ℤ) - 1 : ℤ) : ℝ) * (2 * π * N)) v
              rw [heq] at hstep
              rw [← hstep, ih]
          have hq_eq : (q.1 + (n : ℝ) * (2 * π * N), q.2) = q + ((n : ℝ) * (2 * π * N), 0) := by ext <;> simp
          rw [hq_eq]
          have h1 := fderiv_comp_add_right (𝕜 := ℝ) (f := w) (x := q) ((n : ℝ) * (2 * π * N), 0)
          rw [hshift] at h1
          exact h1.symm
        have hd := toIocMod_add_toIocDiv_zsmul hP_pos 0 q.1
        have hq1 : toIocMod hP_pos 0 q.1 = q.1 + (-(toIocDiv hP_pos 0 q.1) : ℤ) * (2 * π * N) := by
          simp only [Int.cast_neg, zsmul_eq_mul] at hd ⊢; linarith
        have hmem : (toIocMod hP_pos 0 q.1, q.2) ∈ Icc 0 (2 * π * N) ×ˢ Icc (-(2 * hi)) (2 * hi) :=
          ⟨⟨hmod.1.le, by simpa using hmod.2⟩, abs_le.1 hq⟩
        have hbd := hL0 (toIocMod hP_pos 0 q.1, q.2) hmem
        rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), hq1, hper_fd] at hbd
        exact hbd.trans (le_max_left _ _)
      obtain ⟨Lw, hLw_nn, hLw⟩ := hex_Lw
      let r₀ : ℝ := bandRad lo
      have hr₀_pos : 0 < r₀ := bandRad_pos hlo
      have hr₀_lt1 : r₀ < 1 := bandRad_lt_one
      let P_G : ℝ := ∏ m : Fin (s - 1 + t), G m
      have hPG_nn : 0 ≤ P_G := Finset.prod_nonneg fun m _ => hG_nn m
      let M_T : ℝ := M_K * Mp * ((2 : ℝ) ^ (s - 1 + t) * P_G) * Lw * (2 * π) +
        Mp * ((2 : ℝ) ^ (s - 1 + t) * P_G) * (2 * Mw) * M_far
      refine MemLp.of_bound hT_am M_T ?_
      dsimp only [μ]; rw [cylμ_eq_restrict]
      filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (cylE_measurableSet lo hi))] with a ha
      rw [hT_eq a]
      -- Bound `‖∫ z in S, ...‖ ≤ M_T` via `integrable_inv_rad_ball` + `hK_far_le`!
      let C_n : ℝ := M_K * Mp * ((2 : ℝ) ^ (s - 1 + t) * P_G) * Lw
      let C_f : ℝ := Mp * ((2 : ℝ) ^ (s - 1 + t) * P_G) * (2 * Mw)
      let dom : ℝ × ℝ → ℝ := fun z => if rad z < r₀ then C_n * (rad z)⁻¹ else C_f * |K z|
      have hrad_m : Measurable rad :=
        Real.continuous_sqrt.measurable.comp ((measurable_fst.pow_const 2).add (measurable_snd.pow_const 2))
      have h1_int : IntegrableOn (fun z => if rad z < r₀ then C_n * (rad z)⁻¹ else 0) S volume := by
        have hb := (integrable_inv_rad_ball hr₀_pos hr₀_lt1.le).1.const_mul C_n
        have heq : (fun z => if rad z < r₀ then C_n * (rad z)⁻¹ else 0) =
            fun z => C_n * (if rad z < r₀ then (rad z)⁻¹ else 0) := by ext z; split_ifs <;> ring
        rw [heq]; exact hb.integrableOn
      have h2_int : IntegrableOn (fun z => if rad z < r₀ then 0 else C_f * |K z|) S volume := by
        have hsf : MeasurableSet {z : ℝ × ℝ | r₀ ≤ rad z} := measurableSet_le measurable_const hrad_m
        have h3 : IntegrableOn (fun z => C_f * |K z|) (S ∩ {z | r₀ ≤ rad z}) volume :=
          hK_far_int.norm.const_mul C_f
        rw [IntegrableOn, Set.inter_comm, ← Measure.restrict_restrict hsf] at h3
        refine ((integrable_indicator_iff hsf).2 h3).congr (Eventually.of_forall fun z => ?_)
        by_cases hz : rad z < r₀
        · simp only [Set.indicator_of_notMem (show z ∉ {z | r₀ ≤ rad z} from not_le.2 hz), hz, ↓reduceIte]
        · simp only [Set.indicator_of_mem (show z ∈ {z | r₀ ≤ rad z} from not_lt.1 hz), hz, ↓reduceIte]
      have hdom_int : IntegrableOn dom S volume :=
        (h1_int.add h2_int).congr (Eventually.of_forall fun z => by dsimp only [dom]; by_cases hz : rad z < r₀ <;> simp [hz])
      have hpt : ∀ z : ℝ × ℝ,
          ‖K z * p' (a.2 - z.2) * (∏ m : Fin (s - 1 + t), (g m a - g m (a - z))) * (w a - w (a - z))‖ ≤ dom z := fun z => by
        dsimp only [dom]
        by_cases haz : a.2 - z.2 ∈ cylE lo hi
        · by_cases hz : rad z < r₀
          · simp only [hz, ↓reduceIte]
            by_cases hz0 : z = 0
            · subst hz0; simp [rad]
            · have hr_pos : 0 < rad z := rad_pos hz0
              have hw_diff : |w a - w (a - z)| ≤ Lw * rad z := by
                have hseg : ∀ u ∈ segment ℝ (a - z) a, ‖fderiv ℝ w u‖ ≤ Lw := fun u hu => by
                  obtain ⟨α, β, hα, hβ, hab, rfl⟩ := hu
                  refine hLw _ ?_
                  have ha2 : |a.2| ≤ hi := by rcases ha.2 with h | h <;> exact abs_le.2 ⟨by linarith [h.1, hlo, hlt], by linarith [h.2, hlo, hlt]⟩
                  have haz2 : |a.2 - z.2| ≤ hi := by rcases haz with h | h <;> exact abs_le.2 ⟨by linarith [h.1, hlo, hlt], by linarith [h.2, hlo, hlt]⟩
                  have heq : (α • (a - z) + β • a).2 = α * (a.2 - z.2) + β * a.2 := by simp
                  rw [heq]
                  calc |α * (a.2 - z.2) + β * a.2|
                      ≤ |α * (a.2 - z.2)| + |β * a.2| := abs_add_le _ _
                    _ = α * |a.2 - z.2| + β * |a.2| := by rw [abs_mul, abs_mul, abs_of_nonneg hα, abs_of_nonneg hβ]
                    _ ≤ α * hi + β * hi := add_le_add (mul_le_mul_of_nonneg_left haz2 hα) (mul_le_mul_of_nonneg_left ha2 hβ)
                    _ = hi := by nlinarith
                    _ ≤ 2 * hi := by linarith [hlo.trans hlt]
                have hmv := (convex_segment (a - z) a).norm_image_sub_le_of_norm_fderiv_le
                  (fun u _ => hw_cd.differentiable (by simp) u) hseg (left_mem_segment ℝ (a - z) a) (right_mem_segment ℝ (a - z) a)
                have hnorm_z : ‖a - (a - z)‖ ≤ rad z := by
                  rw [sub_sub_cancel, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
                  exact max_le (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg z.2]))
                    (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg z.1]))
                have hmv' : |w a - w (a - z)| ≤ Lw * ‖a - (a - z)‖ := by simpa [Real.norm_eq_abs] using hmv
                exact hmv'.trans (mul_le_mul_of_nonneg_left hnorm_z hLw_nn)
              rw [hK_near z hr_pos hz, ← ht'_add2, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul,
                abs_of_nonneg (pow_nonneg (inv_nonneg.2 hr_pos.le) _), Finset.abs_prod]
              have hprod : ∏ m : Fin (s - 1 + t), |g m a - g m (a - z)| ≤ (2 : ℝ) ^ (s - 1 + t) * P_G * rad z ^ (s - 1 + t) := by
                calc ∏ m : Fin (s - 1 + t), |g m a - g m (a - z)|
                    ≤ ∏ m : Fin (s - 1 + t), (2 * G m * rad z) :=
                      prod_le_prod_nonneg (fun _ _ => abs_nonneg _) fun m _ =>
                        (diff_le_and_taylor2_cylE hlo (hG_nn m) (hg_cd m) (hg_bd m) ha.2 haz hz).1
                  _ = (2 : ℝ) ^ (s - 1 + t) * P_G * rad z ^ (s - 1 + t) := by
                      simp_rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]; rfl
              have h1 := mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (hΦ_bd z)
                (pow_nonneg (inv_nonneg.2 hr_pos.le) (s - 1 + t + 2))) (hp'_bd (a.2 - z.2)) (abs_nonneg (p' (a.2 - z.2))) (by positivity))
                hprod (Finset.prod_nonneg fun _ _ => abs_nonneg _) (by positivity)) hw_diff (abs_nonneg _) (by positivity)
              refine h1.trans_eq ?_
              calc _ = M_K * Mp * ((2 : ℝ) ^ (s - 1 + t) * P_G) * Lw * ((rad z)⁻¹ ^ (s - 1 + t + 2) * rad z ^ (s - 1 + t) * rad z) := by ring
                _ = C_n * (rad z)⁻¹ := by rw [inv_rad_pow_mul'' hr_pos (s - 1 + t)]
          · simp only [hz, ↓reduceIte, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, Finset.abs_prod]
            have hprod : ∏ m : Fin (s - 1 + t), |g m a - g m (a - z)| ≤ (2 : ℝ) ^ (s - 1 + t) * P_G := by
              calc ∏ m : Fin (s - 1 + t), |g m a - g m (a - z)|
                  ≤ ∏ m : Fin (s - 1 + t), (2 * G m) :=
                    prod_le_prod_nonneg (fun _ _ => abs_nonneg _) fun m _ => by
                      have hg0 : ∀ q ∈ (univ : Set ℝ) ×ˢ cylE lo hi, |g m q| ≤ G m := fun q hq => by
                        simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hg_bd m 0 (Nat.zero_le 2) q hq
                      exact (abs_sub _ _).trans (by linarith [hg0 a ⟨trivial, ha.2⟩, hg0 (a - z) ⟨trivial, haz⟩])
                _ = (2 : ℝ) ^ (s - 1 + t) * P_G := by
                    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
            have hw_d : |w a - w (a - z)| ≤ 2 * Mw :=
              (abs_sub _ _).trans (by linarith [hMw a ⟨trivial, ha.2⟩, hMw (a - z) ⟨trivial, haz⟩])
            have h1 := mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (hp'_bd (a.2 - z.2)) (abs_nonneg (K z)))
              hprod (Finset.prod_nonneg fun _ _ => abs_nonneg _) (by positivity)) hw_d (abs_nonneg _) (by positivity)
            exact h1.trans_eq (by dsimp only [C_f]; ring)
        · have hp0' : p' (a.2 - z.2) = 0 := hp'_zero _ fun hmem => haz (by
            rcases le_or_gt 0 (a.2 - z.2) with hnn | hneg
            · rw [abs_of_nonneg hnn] at hmem; exact Or.inr ⟨hmem.1.le, hmem.2.le⟩
            · rw [abs_of_neg hneg] at hmem; exact Or.inl ⟨by linarith [hmem.2], by linarith [hmem.1]⟩)
          rw [hp0', mul_zero, zero_mul, zero_mul, norm_zero]
          split_ifs <;> positivity [rad_nonneg z]
      have hint_a : IntegrableOn (fun z => K z * p' (a.2 - z.2) *
          (∏ m : Fin (s - 1 + t), (g m a - g m (a - z))) * (w a - w (a - z))) S volume := by
        have hm1 : Measurable (fun z : ℝ × ℝ => p' (a.2 - z.2)) :=
          hp'_cd.continuous.measurable.comp (measurable_const.sub measurable_snd)
        have hm2 : Measurable (fun z : ℝ × ℝ => ∏ m : Fin (s - 1 + t), (g m a - g m (a - z))) :=
          Finset.measurable_prod _ fun m _ =>
            measurable_const.sub ((hg_cd m).continuous.measurable.comp (measurable_const.sub measurable_id))
        have hm3 : Measurable (fun z : ℝ × ℝ => w a - w (a - z)) :=
          measurable_const.sub (hw_cd.continuous.measurable.comp (measurable_const.sub measurable_id))
        exact hdom_int.mono' (((hK_m.mul hm1).mul hm2).mul hm3).aestronglyMeasurable (Eventually.of_forall hpt)
      calc ‖∫ z in S, K z * p' (a.2 - z.2) * (∏ m : Fin (s - 1 + t), (g m a - g m (a - z))) * (w a - w (a - z))‖
          ≤ ∫ z in S, ‖K z * p' (a.2 - z.2) * (∏ m : Fin (s - 1 + t), (g m a - g m (a - z))) * (w a - w (a - z))‖ :=
            MeasureTheory.norm_integral_le_integral_norm _
        _ ≤ ∫ z in S, dom z := integral_mono hint_a.norm hdom_int hpt
        _ = (∫ z in S, if rad z < r₀ then C_n * (rad z)⁻¹ else 0) +
              ∫ z in S, if rad z < r₀ then 0 else C_f * |K z| := by
            rw [← integral_add h1_int h2_int]; congr 1; ext z; dsimp only [dom]; by_cases hz : rad z < r₀ <;> simp [hz]
        _ ≤ C_n * (2 * π) + C_f * M_far := add_le_add
            (by
              have hb := integrable_inv_rad_ball hr₀_pos hr₀_lt1.le
              have heq : (fun z => if rad z < r₀ then C_n * (rad z)⁻¹ else 0) =
                  fun z => C_n * (if rad z < r₀ then (rad z)⁻¹ else 0) := by ext z; split_ifs <;> ring
              rw [heq, integral_const_mul]
              exact mul_le_mul_of_nonneg_left ((setIntegral_le_integral hb.1 (Eventually.of_forall fun z => by
                dsimp only; split_ifs <;> positivity [rad_nonneg z])).trans hb.2) (by dsimp only [C_n]; positivity))
            (by
              have hsf : MeasurableSet {z : ℝ × ℝ | r₀ ≤ rad z} := measurableSet_le measurable_const hrad_m
              have heq : (fun z => if rad z < r₀ then 0 else C_f * |K z|) =
                  Set.indicator {z : ℝ × ℝ | r₀ ≤ rad z} (fun z => C_f * |K z|) := by
                ext z; by_cases hz : rad z < r₀
                · simp only [hz, ↓reduceIte, Set.indicator_of_notMem (show z ∉ {z | r₀ ≤ rad z} from not_le.2 hz)]
                · simp only [hz, ↓reduceIte, Set.indicator_of_mem (show z ∈ {z | r₀ ≤ rad z} from not_lt.1 hz)]
              rw [heq, setIntegral_indicator hsf, integral_const_mul]
              exact mul_le_mul_of_nonneg_left hK_far_le (by dsimp only [C_f]; positivity))
        _ = M_T := rfl
    exact ⟨hT_mem, hT_sq_le⟩

private theorem multiKernOp_smooth_dxyAux {lo hi N : ℝ} (hlo : 0 < lo) (hlt : lo < hi) (hN_pos : 0 < N)
    {p : ℝ → ℝ} (hp_cd : ContDiff ℝ ∞ p) (hp_zero : ∀ y, |y| ∉ Ioo lo hi → p y = 0)
    {k : ℕ} {Mp : ℝ} (hMp_nn : 0 ≤ Mp) (hMp : ∀ n ≤ k + 1, ∀ y : ℝ, |deriv^[n] p y| ≤ Mp)
    {s t : ℕ} (hs_pos : 1 ≤ s)
    {K Φ : ℝ × ℝ → ℝ} {M_K : ℝ} (hMK : 0 ≤ M_K)
    (hK_m : Measurable K)
    (hΦ_bd : ∀ u : ℝ × ℝ, |Φ u| ≤ M_K)
    (hK_near : ∀ z : ℝ × ℝ, 0 < rad z → rad z < bandRad lo → K z = (rad z)⁻¹ ^ (s + t + 1) * Φ z)
    (hK_far_int : IntegrableOn K (((univ : Set ℝ) ×ˢ Icc (-(2 * hi)) (2 * hi)) ∩ {z | bandRad lo ≤ rad z}) volume)
    {h : Fin s → ℝ × ℝ → ℝ} (hh_cd : ∀ r, ContDiff ℝ ∞ (h r))
    (hh_per : ∀ r x y, h r (x + 2 * π * N, y) = h r (x, y))
    {Z : ℝ × ℝ → ℝ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hZ_cd : ContDiff ℝ (k + 2 : ℕ) Z)
    (hZ_bd : ∀ l ≤ k + 2, ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ l Z q‖ ≤ δ) :
    ContDiff ℝ (k : ℕ) (multiKernOp hi K p h t Z) ∧
      ∀ i j, i + j ≤ k → ∀ a : ℝ × ℝ,
        dxyAux i j (multiKernOp hi K p h t Z) a =
          ∑ p_st : (Fin i → Fin (1 + s + t)) × (Fin j → Fin (1 + s + t)),
            ∫ z in ((univ : Set ℝ) ×ˢ Icc (-(2 * hi)) (2 * hi)),
              K z * ∏ idx : Fin (1 + s + t),
                dxyAux (countIdx p_st.1 idx) (countIdx p_st.2 idx) (mkFactor p h t Z z idx) a := by
  have hP_pos : 0 < 2 * π * N := by positivity
  have hhi_pos : 0 < hi := hlo.trans hlt
  let S : Set (ℝ × ℝ) := (univ : Set ℝ) ×ˢ Icc (-(2 * hi)) (2 * hi)
  have hS_meas : MeasurableSet S := MeasurableSet.univ.prod measurableSet_Icc
  let r₀ : ℝ := bandRad lo
  have hr₀_pos : 0 < r₀ := bandRad_pos hlo
  have hr₀_lt1 : r₀ < 1 := bandRad_lt_one
  have hrad_m : Measurable rad :=
    Real.continuous_sqrt.measurable.comp ((measurable_fst.pow_const 2).add (measurable_snd.pow_const 2))
  let F : (ℝ × ℝ) → (ℝ × ℝ) → ℝ := fun a z =>
    K z * p (a.2 - z.2) * (∏ r : Fin s, (h r a - h r (a - z))) * (Z a - Z (a - z)) ^ t
  have hF_eq_mk : ∀ a z : ℝ × ℝ, F a z = K z * ∏ idx : Fin (1 + s + t), mkFactor p h t Z z idx a := fun a z => by
    dsimp only [F]; rw [prod_mkFactor]; ring
  have hmk_cd : ∀ z : ℝ × ℝ, ∀ idx : Fin (1 + s + t), ContDiff ℝ (k : ℕ) (mkFactor p h t Z z idx) := fun z idx => by
    unfold mkFactor
    split_ifs with h0 hs
    · exact (hp_cd.comp (contDiff_snd.sub contDiff_const)).of_le (by simp)
    · exact ((hh_cd _).of_le (by simp)).sub (((hh_cd _).of_le (by simp)).comp (contDiff_id.sub contDiff_const))
    · exact (hZ_cd.of_le (Nat.cast_le.2 (by omega))).sub
        ((hZ_cd.of_le (Nat.cast_le.2 (by omega))).comp (contDiff_id.sub contDiff_const))
  have hF_cd : ∀ z : ℝ × ℝ, ContDiff ℝ (k : ℕ) (fun a => F a z) := fun z => by
    rw [show (fun a => F a z) = fun a => K z * ∏ idx : Fin (1 + s + t), mkFactor p h t Z z idx a from
      funext fun a => hF_eq_mk a z]
    exact contDiff_const.mul (contDiff_finset_prod _ fun idx _ => hmk_cd z idx)
  -- Uniform derivative bound `Mh` on `h r` on `univ ×ˢ [-5 hi, 5 hi]`
  have hex_Mh : ∃ Mh ≥ 0, ∀ r : Fin s, ∀ l ≤ k + 1, ∀ q : ℝ × ℝ, |q.2| ≤ 5 * hi →
      ‖iteratedFDeriv ℝ l (h r) q‖ ≤ Mh := by
    have hex_rl : ∀ (r : Fin s) (l : ℕ), ∃ M ≥ 0, ∀ q : ℝ × ℝ, |q.2| ≤ 5 * hi →
        ‖iteratedFDeriv ℝ l (h r) q‖ ≤ M := fun r l => by
      have hcont : Continuous (fun q : ℝ × ℝ => ‖iteratedFDeriv ℝ l (h r) q‖) :=
        ((hh_cd r).continuous_iteratedFDeriv (by simp)).norm
      obtain ⟨M0, hM0⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
        (s := Icc 0 (2 * π * N) ×ˢ Icc (-(5 * hi)) (5 * hi)) hcont.continuousOn
      refine ⟨max M0 0, le_max_right _ _, fun q hq => ?_⟩
      have hmod := toIocMod_mem_Ioc hP_pos 0 q.1
      have hper_ifd : ∀ n : ℤ, iteratedFDeriv ℝ l (h r) (q.1 + (n : ℝ) * (2 * π * N), q.2) =
          iteratedFDeriv ℝ l (h r) q := fun n => by
        have hshift : (fun x : ℝ × ℝ => h r (x + ((n : ℝ) * (2 * π * N), 0))) = h r := by
          ext ⟨u, v⟩
          change h r (u + (n : ℝ) * (2 * π * N), v + 0) = h r (u, v)
          rw [add_zero]
          induction n using Int.induction_on with
          | zero => simp
          | succ m ih =>
            have : u + (((m : ℤ) + 1 : ℤ) : ℝ) * (2 * π * N) = (u + ((m : ℤ) : ℝ) * (2 * π * N)) + 2 * π * N := by push_cast; ring
            rw [this, hh_per r _ v, ih]
          | pred m ih =>
            have heq : u + ((-(m : ℤ) - 1 : ℤ) : ℝ) * (2 * π * N) + 2 * π * N =
                u + ((-(m : ℤ) : ℤ) : ℝ) * (2 * π * N) := by push_cast; ring
            have hstep := hh_per r (u + ((-(m : ℤ) - 1 : ℤ) : ℝ) * (2 * π * N)) v
            rw [heq] at hstep
            rw [← hstep, ih]
        have hq_eq : (q.1 + (n : ℝ) * (2 * π * N), q.2) = q + ((n : ℝ) * (2 * π * N), 0) := by ext <;> simp
        rw [hq_eq]
        have h1 := iteratedFDeriv_comp_add_right (𝕜 := ℝ) l (f := h r) ((n : ℝ) * (2 * π * N), 0) q
        rw [hshift] at h1
        exact h1.symm
      have hd := toIocMod_add_toIocDiv_zsmul hP_pos 0 q.1
      have hq1 : toIocMod hP_pos 0 q.1 = q.1 + (-(toIocDiv hP_pos 0 q.1) : ℤ) * (2 * π * N) := by
        simp only [Int.cast_neg, zsmul_eq_mul] at hd ⊢; linarith
      have hmem : (toIocMod hP_pos 0 q.1, q.2) ∈ Icc 0 (2 * π * N) ×ˢ Icc (-(5 * hi)) (5 * hi) :=
        ⟨⟨hmod.1.le, by simpa using hmod.2⟩, abs_le.1 hq⟩
      have hbd := hM0 (toIocMod hP_pos 0 q.1, q.2) hmem
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), hq1, hper_ifd] at hbd
      exact hbd.trans (le_max_left _ _)
    choose M hM_nn hM_bd using hex_rl
    refine ⟨∑ r : Fin s, ∑ l ∈ Finset.range (k + 2), M r l,
      Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun l _ => hM_nn r l, fun r l hl q hq => ?_⟩
    exact (hM_bd r l q hq).trans ((Finset.single_le_sum (fun l' _ => hM_nn r l') (Finset.mem_range.2 (by omega))).trans
      (Finset.single_le_sum (fun r' _ => Finset.sum_nonneg fun l' _ => hM_nn r' l') (Finset.mem_univ r)))
  obtain ⟨Mh, hMh_nn, hMh⟩ := hex_Mh
  let M_fac : ℝ := max (max (2 * Mh) (2 * δ)) (Mp + 1)
  have hMfac_pos : 0 < M_fac := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  let C_dom : ℝ := (((1 + s + t : ℕ) : ℝ) + 1) ^ k * M_fac ^ (1 + s + t)
  have hCdom_nn : 0 ≤ C_dom := by dsimp only [C_dom]; positivity
  let B_dom : ℝ × ℝ → ℝ := fun z =>
    if rad z < r₀ then C_dom * M_K * (rad z)⁻¹ else C_dom * |K z|
  have hBdom_nn : ∀ z, 0 ≤ B_dom z := fun z => by dsimp only [B_dom]; split_ifs <;> positivity [rad_nonneg z]
  have hBdom_int : IntegrableOn B_dom S volume := by
    have h1 : IntegrableOn (fun z => if rad z < r₀ then C_dom * M_K * (rad z)⁻¹ else 0) S volume := by
      have hb := (integrable_inv_rad_ball hr₀_pos hr₀_lt1.le).1.const_mul (C_dom * M_K)
      have heq : (fun z => if rad z < r₀ then C_dom * M_K * (rad z)⁻¹ else 0) =
          fun z => (C_dom * M_K) * (if rad z < r₀ then (rad z)⁻¹ else 0) := by ext z; split_ifs <;> ring
      rw [heq]; exact hb.integrableOn
    have h2 : IntegrableOn (fun z => if rad z < r₀ then 0 else C_dom * |K z|) S volume := by
      have hsf : MeasurableSet {z : ℝ × ℝ | r₀ ≤ rad z} := measurableSet_le measurable_const hrad_m
      have h3 : IntegrableOn (fun z => C_dom * |K z|) (S ∩ {z | r₀ ≤ rad z}) volume :=
        hK_far_int.norm.const_mul C_dom
      rw [IntegrableOn, Set.inter_comm, ← Measure.restrict_restrict hsf] at h3
      refine ((integrable_indicator_iff hsf).2 h3).congr (Eventually.of_forall fun z => ?_)
      by_cases hz : rad z < r₀
      · simp only [Set.indicator_of_notMem (show z ∉ {z | r₀ ≤ rad z} from not_le.2 hz), hz, ↓reduceIte]
      · simp only [Set.indicator_of_mem (show z ∈ {z | r₀ ≤ rad z} from not_lt.1 hz), hz, ↓reduceIte]
    exact (h1.add h2).congr (Eventually.of_forall fun z => by
      dsimp only [B_dom]; by_cases hz : rad z < r₀ <;> simp [hz])
  -- Bound `‖iteratedFDeriv ℝ l (fun x => p (x.2 - z.2)) a‖ ≤ Mp`
  have hp_ifd_bd : ∀ (z a : ℝ × ℝ), ∀ l ≤ k,
      ‖iteratedFDeriv ℝ l (fun x : ℝ × ℝ => p (x.2 - z.2)) a‖ ≤ Mp := by
    intro z a l hl
    have heq : (fun x : ℝ × ℝ => p (x.2 - z.2)) = (fun y => p (y - z.2)) ∘ ContinuousLinearMap.snd ℝ ℝ ℝ := rfl
    have hp_sh_cd : ContDiff ℝ (l : ℕ) (fun y : ℝ => p (y - z.2)) :=
      (hp_cd.comp (contDiff_id.sub contDiff_const)).of_le (by simp)
    rw [heq, (ContinuousLinearMap.snd ℝ ℝ ℝ).iteratedFDeriv_comp_right hp_sh_cd a le_rfl]
    have h1 := ContinuousMultilinearMap.norm_compContinuousLinearMap_le
      (iteratedFDeriv ℝ l (fun y : ℝ => p (y - z.2)) a.2) (fun _ : Fin l => ContinuousLinearMap.snd ℝ ℝ ℝ)
    have hsnd : ‖ContinuousLinearMap.snd ℝ ℝ ℝ‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun q => by
        rw [one_mul]; exact le_max_right ‖q.1‖ ‖q.2‖
    have h2 : ‖iteratedFDeriv ℝ l (fun y : ℝ => p (y - z.2)) a.2‖ = |deriv^[l] p (a.2 - z.2)| := by
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate, Real.norm_eq_abs]
      have hsh : ∀ n : ℕ, ∀ y : ℝ, deriv^[n] (fun t => p (t - z.2)) y = deriv^[n] p (y - z.2) := fun n => by
        induction n with
        | zero => intro y; rfl
        | succ n ih =>
          intro y
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply', show deriv^[n] (fun t => p (t - z.2)) =
            fun t => deriv^[n] p (t - z.2) from funext ih]
          have hd1 : HasDerivAt (fun t : ℝ => t - z.2) 1 y := by simpa using (hasDerivAt_id y).sub_const z.2
          have hd2 : HasDerivAt (deriv^[n] p) (deriv (deriv^[n] p) (y - z.2)) (y - z.2) :=
            ((contDiff_infty_iterate_deriv hp_cd n).differentiable (by simp) _).hasDerivAt
          have hc := hd2.comp y hd1; simp only [mul_one, Function.comp_def] at hc; exact hc.deriv
      rw [hsh l a.2]
    calc ‖_‖ ≤ ‖iteratedFDeriv ℝ l (fun y : ℝ => p (y - z.2)) a.2‖ * ∏ _ : Fin l, ‖ContinuousLinearMap.snd ℝ ℝ ℝ‖ := h1
      _ ≤ Mp * 1 := mul_le_mul (by rw [h2]; exact hMp l (by omega) _)
          ((prod_le_prod_nonneg (fun _ _ => norm_nonneg _) fun _ _ => hsnd).trans_eq (by simp))
          (Finset.prod_nonneg fun _ _ => norm_nonneg _) hMp_nn
      _ = Mp := mul_one _
  -- Pointwise domination `‖iteratedFDeriv ℝ l (F · z) a‖ ≤ B_dom z` for `z ∈ S`, `l ≤ k`, `a ∈ ℝ²`
  have hF_dom : ∀ l ≤ k, ∀ᵐ z ∂(volume.restrict S), ∀ a : ℝ × ℝ,
      ‖iteratedFDeriv ℝ l (fun x => F x z) a‖ ≤ B_dom z := by
    intro l hl
    filter_upwards [ae_restrict_mem hS_meas] with z hz a
    have hz2 : |z.2| ≤ 2 * hi := abs_le.2 hz.2
    -- If `|a.2| > 3 * hi`, then `p (x.2 - z.2) = 0` in a neighborhood of `a`, so `iteratedFDeriv = 0`!
    by_cases ha3 : 3 * hi < |a.2|
    · let U : Set (ℝ × ℝ) := {x : ℝ × ℝ | 3 * hi < |x.2|}
      have hU_open : IsOpen U := isOpen_lt continuous_const (continuous_abs.comp continuous_snd)
      have hloc : (fun x => F x z) =ᶠ[𝓝 a] fun _ => (0 : ℝ) := by
        filter_upwards [hU_open.mem_nhds ha3] with x hx
        have hx3 : 3 * hi < |x.2| := hx
        have hgt : hi < |x.2 - z.2| := by
          have := abs_sub_abs_le_abs_sub x.2 z.2; linarith
        have hp0 : p (x.2 - z.2) = 0 := hp_zero _ fun hm => not_lt_of_ge hgt.le hm.2
        dsimp only [F]; rw [hp0, mul_zero, zero_mul, zero_mul]
      rw [(hloc.iteratedFDeriv ℝ l).eq_of_nhds]
      rcases Nat.eq_zero_or_pos l with rfl | hl_pos
      · simp [hBdom_nn z]
      · rw [congrFun (iteratedFDeriv_const_of_ne hl_pos.ne' (0 : ℝ)) a, Pi.zero_apply, norm_zero]
        exact hBdom_nn z
    · push Not at ha3
      -- Now `|a.2| ≤ 3 * hi` and `|z.2| ≤ 2 * hi`, so `|a.2 - z.2| ≤ 5 * hi`, and for all `u ∈ segment (a - z) a`, `|u.2| ≤ 5 * hi`!
      have hseg_y : ∀ u ∈ segment ℝ (a - z) a, |u.2| ≤ 5 * hi := fun u hu => by
        obtain ⟨α, β, hα, hβ, hab, rfl⟩ := hu
        have haz2 : |a.2 - z.2| ≤ 5 * hi := (abs_sub _ _).trans (by linarith)
        have heq : (α • (a - z) + β • a).2 = α * (a.2 - z.2) + β * a.2 := by simp
        rw [heq]
        calc |α * (a.2 - z.2) + β * a.2|
            ≤ α * |a.2 - z.2| + β * |a.2| := by
              simpa [abs_mul, abs_of_nonneg hα, abs_of_nonneg hβ] using abs_add_le (α * (a.2 - z.2)) (β * a.2)
          _ ≤ α * (5 * hi) + β * (5 * hi) := add_le_add (mul_le_mul_of_nonneg_left haz2 hα)
              (mul_le_mul_of_nonneg_left (by linarith) hβ)
          _ = 5 * hi := by nlinarith
      -- Bound `‖iteratedFDeriv ℝ m (mkFactor ... idx) a‖` for every `idx` and `m ≤ k`!
      have hmk_bd : ∀ idx : Fin (1 + s + t), ∀ m ≤ k,
          ‖iteratedFDeriv ℝ m (mkFactor p h t Z z idx) a‖ ≤
            if idx.1 = 0 then M_fac else M_fac * min 1 (rad z) := fun idx m hm => by
        unfold mkFactor
        split_ifs with h0 hs
        · exact (hp_ifd_bd z a m hm).trans (le_trans (by linarith) (le_max_right _ _))
        · let r : Fin s := ⟨idx.1 - 1, hs⟩
          have hsub : iteratedFDeriv ℝ m (fun x => h r x - h r (x - z)) a =
              iteratedFDeriv ℝ m (h r) a - iteratedFDeriv ℝ m (h r) (a - z) := by
            have h1 := congrFun (iteratedFDeriv_sub (i := m) (f := h r) (g := fun x => h r (x - z))
              ((hh_cd r).of_le (by simp)) (((hh_cd r).of_le (by simp)).comp (contDiff_id.sub contDiff_const))) a
            have h2 : iteratedFDeriv ℝ m (fun x => h r (x - z)) a = iteratedFDeriv ℝ m (h r) (a - z) := by
              have heq : (fun x : ℝ × ℝ => h r (x - z)) = fun x => h r (x + (-z)) := by ext x; rw [sub_eq_add_neg]
              rw [heq, iteratedFDeriv_comp_add_right (𝕜 := ℝ) m (f := h r) (-z) a, ← sub_eq_add_neg]
            exact h1.trans (by rw [Pi.sub_apply, h2])
          rw [hsub, mul_min_of_nonneg _ _ hMfac_pos.le]
          have h2Mh : 2 * Mh ≤ M_fac := (le_max_left _ _).trans (le_max_left _ _)
          refine le_min ?_ ?_
          · calc ‖iteratedFDeriv ℝ m (h r) a - iteratedFDeriv ℝ m (h r) (a - z)‖
                ≤ ‖iteratedFDeriv ℝ m (h r) a‖ + ‖iteratedFDeriv ℝ m (h r) (a - z)‖ := norm_sub_le _ _
              _ ≤ Mh + Mh := add_le_add (hMh r m (by omega) a (by linarith))
                  (hMh r m (by omega) (a - z) ((abs_sub _ _).trans (by linarith)))
              _ ≤ M_fac * 1 := by linarith
          · have hmv := (convex_segment (a - z) a).norm_image_sub_le_of_norm_fderiv_le
              (fun u _ => (hh_cd r).differentiable_iteratedFDeriv (m := m) (by exact_mod_cast ENat.natCast_lt_top m) u)
              (fun u hu => by rw [norm_fderiv_iteratedFDeriv]; exact hMh r (m + 1) (by omega) u (hseg_y u hu))
              (left_mem_segment ℝ (a - z) a) (right_mem_segment ℝ (a - z) a)
            have hnorm_z : ‖a - (a - z)‖ ≤ rad z := by
              rw [sub_sub_cancel, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
              exact max_le (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg z.2]))
                (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg z.1]))
            calc ‖iteratedFDeriv ℝ m (h r) a - iteratedFDeriv ℝ m (h r) (a - z)‖
                ≤ Mh * ‖a - (a - z)‖ := hmv
              _ ≤ Mh * rad z := mul_le_mul_of_nonneg_left hnorm_z hMh_nn
              _ ≤ M_fac * rad z := mul_le_mul_of_nonneg_right (by linarith) (rad_nonneg z)
        · have h2δ : 2 * δ ≤ M_fac := (le_max_right _ _).trans (le_max_left _ _)
          exact (norm_iteratedFDeriv_diff_le hδ hZ_cd hZ_bd z (by omega) a).trans
            (mul_le_mul_of_nonneg_right h2δ (le_min zero_le_one (rad_nonneg z)))
      have hleib := norm_iteratedFDeriv_finset_prod_le Finset.univ
        (M := fun idx : Fin (1 + s + t) => if idx.1 = 0 then M_fac else M_fac * min 1 (rad z))
        (fun idx _ => by split_ifs <;> positivity [le_min zero_le_one (rad_nonneg z)])
        (fun idx _ => hmk_cd z idx) a (fun idx _ m hm => hmk_bd idx m hm) l hl
      have hprod_M : (∏ idx : Fin (1 + s + t), if idx.1 = 0 then M_fac else M_fac * min 1 (rad z)) =
          M_fac ^ (1 + s + t) * (min 1 (rad z)) ^ (s + t) := by
        have heq_c : (∏ idx : Fin (1 + s + t), if idx.1 = 0 then M_fac else M_fac * min 1 (rad z)) =
            ∏ idx : Fin ((s + t) + 1), if idx.1 = 0 then M_fac else M_fac * min 1 (rad z) :=
          Fintype.prod_equiv (finCongr (by omega : 1 + s + t = (s + t) + 1)) _ _ fun idx => by
            simp only [finCongr_apply, Fin.val_cast]
        rw [heq_c, Fin.prod_univ_succ]
        simp only [Fin.val_zero, ↓reduceIte, Fin.val_succ, Nat.succ_ne_zero]
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        rw [show 1 + s + t = (s + t) + 1 by omega, pow_succ']
        ring
      have hcard_le : (((Finset.univ : Finset (Fin (1 + s + t))).card : ℝ) + 1) ^ l ≤
          (((1 + s + t : ℕ) : ℝ) + 1) ^ k := by
        rw [Finset.card_univ, Fintype.card_fin]
        exact pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) (1 + s + t)]) hl
      have hF_norm : ‖iteratedFDeriv ℝ l (fun x => F x z) a‖ ≤
          |K z| * C_dom * (min 1 (rad z)) ^ (s + t) := by
        have hf_eq' : (fun x => F x z) = K z • fun x => ∏ idx : Fin (1 + s + t), mkFactor p h t Z z idx x :=
          funext fun x => hF_eq_mk x z
        rw [hf_eq', iteratedFDeriv_const_smul_apply
            ((contDiff_finset_prod _ fun idx _ => hmk_cd z idx).of_le (Nat.cast_le.2 hl)).contDiffAt,
          norm_smul, Real.norm_eq_abs]
        have hstep : ‖iteratedFDeriv ℝ l (fun x => ∏ idx : Fin (1 + s + t), mkFactor p h t Z z idx x) a‖ ≤
            (((1 + s + t : ℕ) : ℝ) + 1) ^ k * M_fac ^ (1 + s + t) * (min 1 (rad z)) ^ (s + t) :=
          hleib.trans (by
            rw [hprod_M]
            exact (mul_le_mul_of_nonneg_right hcard_le
              (mul_nonneg (pow_nonneg hMfac_pos.le _) (pow_nonneg (le_min zero_le_one (rad_nonneg z)) _))).trans_eq (by ring))
        exact (mul_le_mul_of_nonneg_left hstep (abs_nonneg _)).trans_eq (by dsimp only [C_dom]; ring)
      dsimp only [B_dom]
      by_cases hz_lt : rad z < r₀
      · simp only [hz_lt, ↓reduceIte]
        by_cases hz0 : z = 0
        · subst hz0
          have hmin0 : min 1 (rad (0 : ℝ × ℝ)) = 0 := by simp [rad]
          have hst_ne : s + t ≠ 0 := by omega
          rw [hmin0, zero_pow hst_ne, mul_zero] at hF_norm
          exact hF_norm.trans (by positivity [rad_nonneg (0 : ℝ × ℝ)])
        · have hr_pos : 0 < rad z := rad_pos hz0
          have hmin_eq : min 1 (rad z) = rad z := min_eq_right (hz_lt.trans hr₀_lt1).le
          rw [hmin_eq, hK_near z hr_pos hz_lt, abs_mul, abs_of_nonneg (pow_nonneg (inv_nonneg.2 hr_pos.le) _)] at hF_norm
          have h1 : (rad z)⁻¹ ^ (s + t + 1) * |Φ z| * C_dom * rad z ^ (s + t) ≤
              C_dom * M_K * ((rad z)⁻¹ ^ (s + t + 1) * rad z ^ (s + t)) := by
            have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hΦ_bd z) (pow_nonneg (inv_nonneg.2 hr_pos.le) (s + t + 1))) hCdom_nn)
              (pow_nonneg hr_pos.le (s + t))
            exact h2.trans_eq (by ring)
          have hpow_inv : (rad z)⁻¹ ^ (s + t + 1) * rad z ^ (s + t) = (rad z)⁻¹ := by
            have h1' : s + t + 1 = (s - 1 + t) + 2 := by omega
            have h2' : s + t = (s - 1 + t) + 1 := by omega
            rw [h1', h2']; exact inv_rad_pow_mul hr_pos (s - 1 + t)
          rw [hpow_inv] at h1
          exact hF_norm.trans h1
      · simp only [hz_lt, ↓reduceIte]
        have hmin_le : (min 1 (rad z)) ^ (s + t) ≤ 1 :=
          pow_le_one₀ (le_min zero_le_one (rad_nonneg z)) (min_le_left _ _)
        calc ‖iteratedFDeriv ℝ l (fun x => F x z) a‖
            ≤ |K z| * C_dom * (min 1 (rad z)) ^ (s + t) := hF_norm
          _ ≤ |K z| * C_dom * 1 := mul_le_mul_of_nonneg_left hmin_le (mul_nonneg (abs_nonneg _) hCdom_nn)
          _ = C_dom * |K z| := by ring
  -- Measurability of `z ↦ iteratedFDeriv ℝ l (F · z) a` on `S`
  have hF_meas : ∀ l ≤ k, ∀ a : ℝ × ℝ,
      AEStronglyMeasurable (fun z => iteratedFDeriv ℝ l (fun x => F x z) a) (volume.restrict S) := by
    intro l hl a
    have hprod_cont : Continuous (fun z : ℝ × ℝ =>
        iteratedFDeriv ℝ l (fun x => ∏ idx : Fin (1 + s + t), mkFactor p h t Z z idx x) a) := by
      -- Express `z ↦ iteratedFDeriv ℝ l (∏ idx, mkFactor z idx) a` as continuous via `F_prod : (ℝ × ℝ) × (ℝ × ℝ) → ℝ` being `C^k`!
      let G : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun az =>
        p (az.1.2 - az.2.2) * (∏ r : Fin s, (h r az.1 - h r (az.1 - az.2))) * (Z az.1 - Z (az.1 - az.2)) ^ t
      have hG_cd : ContDiff ℝ (k : ℕ) G := by
        have h1 : ContDiff ℝ (k : ℕ) (fun az : (ℝ × ℝ) × (ℝ × ℝ) => p (az.1.2 - az.2.2)) :=
          (hp_cd.comp ((contDiff_snd.comp contDiff_fst).sub (contDiff_snd.comp contDiff_snd))).of_le (by simp)
        have h2 : ContDiff ℝ (k : ℕ) (fun az : (ℝ × ℝ) × (ℝ × ℝ) => ∏ r : Fin s, (h r az.1 - h r (az.1 - az.2))) := by
          clear h1
          have hstep : ∀ (S' : Finset (Fin s)), ContDiff ℝ (k : ℕ)
              (fun az : (ℝ × ℝ) × (ℝ × ℝ) => ∏ r ∈ S', (h r az.1 - h r (az.1 - az.2))) := fun S' => by
            induction S' using Finset.induction_on with
            | empty => simpa using contDiff_const
            | insert r S' hr ih =>
              simp_rw [Finset.prod_insert hr]
              exact ((((hh_cd r).of_le (by simp)).comp contDiff_fst).sub
                (((hh_cd r).of_le (by simp)).comp (contDiff_fst.sub contDiff_snd))).mul ih
          exact hstep Finset.univ
        have h3 : ContDiff ℝ (k : ℕ) (fun az : (ℝ × ℝ) × (ℝ × ℝ) => (Z az.1 - Z (az.1 - az.2)) ^ t) :=
          (((hZ_cd.of_le (Nat.cast_le.2 (by omega))).comp contDiff_fst).sub
            ((hZ_cd.of_le (Nat.cast_le.2 (by omega))).comp (contDiff_fst.sub contDiff_snd))).pow t
        exact (h1.mul h2).mul h3
      have hG_eq : ∀ z : ℝ × ℝ, (fun x => ∏ idx : Fin (1 + s + t), mkFactor p h t Z z idx x) =
          fun x => G (x, z) := fun z => funext fun x => prod_mkFactor p h t Z z x
      simp_rw [hG_eq]
      -- `iteratedFDeriv ℝ l (fun x => G (x, z)) a` is the composition of `iteratedFDeriv ℝ l G (a, z)` with `inl`!
      let inl : (ℝ × ℝ) →L[ℝ] ((ℝ × ℝ) × (ℝ × ℝ)) := ContinuousLinearMap.inl ℝ (ℝ × ℝ) (ℝ × ℝ)
      have hcomp_inl : ∀ z : ℝ × ℝ, iteratedFDeriv ℝ l (fun x => G (x, z)) a =
          (iteratedFDeriv ℝ l G (a, z)).compContinuousLinearMap (fun _ => inl) := fun z => by
        have heq' : (fun x : ℝ × ℝ => G (x, z)) = (fun p => G (p + (0, z))) ∘ inl := by ext x; simp [inl]
        have hG_sh : ContDiff ℝ (l : ℕ) (fun p => G (p + (0, z))) :=
          (hG_cd.comp (contDiff_id.add contDiff_const)).of_le (Nat.cast_le.2 hl)
        rw [heq', inl.iteratedFDeriv_comp_right hG_sh a le_rfl,
          iteratedFDeriv_comp_add_right (𝕜 := ℝ) l (f := G) (0, z) (inl a)]
        simp [inl]
      simp_rw [hcomp_inl]
      have hcont_ifd : Continuous (fun z : ℝ × ℝ => iteratedFDeriv ℝ l G (a, z)) :=
        (hG_cd.continuous_iteratedFDeriv (Nat.cast_le.2 hl)).comp (continuous_const.prodMk continuous_id)
      let compCLM : ContinuousMultilinearMap ℝ (fun _ : Fin l => (ℝ × ℝ) × (ℝ × ℝ)) ℝ →L[ℝ]
          ContinuousMultilinearMap ℝ (fun _ : Fin l => ℝ × ℝ) ℝ :=
        ContinuousMultilinearMap.compContinuousLinearMapL (fun _ => inl)
      exact compCLM.continuous.comp hcont_ifd
    have hrew : (fun z => iteratedFDeriv ℝ l (fun x => F x z) a) =
        fun z => K z • iteratedFDeriv ℝ l (fun x => ∏ idx : Fin (1 + s + t), mkFactor p h t Z z idx x) a := by
      ext z v
      have hf_eq' : (fun x => F x z) = K z • fun x => ∏ idx : Fin (1 + s + t), mkFactor p h t Z z idx x :=
        funext fun x => hF_eq_mk x z
      rw [hf_eq', iteratedFDeriv_const_smul_apply
        ((contDiff_finset_prod _ fun idx _ => hmk_cd z idx).of_le (Nat.cast_le.2 hl)).contDiffAt]
    rw [hrew]
    exact (hK_m.aestronglyMeasurable.smul hprod_cont.aestronglyMeasurable)
  -- Apply `contDiff_integral_of_dominated` and `dxyAux_integral_of_dominated`!
  refine ⟨(SmoothVel.contDiff_integral_of_dominated hBdom_int hBdom_nn k F hF_cd hF_meas hF_dom).1,
    fun i j hij a => ?_⟩
  change dxyAux i j (fun x => ∫ z in S, F x z) a = _
  rw [dxyAux_integral_of_dominated hBdom_int hBdom_nn hF_cd hF_meas hF_dom hij a]
  have hrew_in : ∀ z : ℝ × ℝ, dxyAux i j (fun x => F x z) a =
      ∑ p_st : (Fin i → Fin (1 + s + t)) × (Fin j → Fin (1 + s + t)),
        K z * ∏ idx : Fin (1 + s + t),
          dxyAux (countIdx p_st.1 idx) (countIdx p_st.2 idx) (mkFactor p h t Z z idx) a := fun z => by
    rw [show (fun x => F x z) = fun x => K z * ∏ idx : Fin (1 + s + t), mkFactor p h t Z z idx x from
        funext fun x => hF_eq_mk x z,
      dxyAux_const_mul (K z) (contDiff_finset_prod _ fun idx _ => (hmk_cd z idx).of_le (Nat.cast_le.2 hij)) a,
      dxyAux_fin_prod (fun idx => (hmk_cd z idx).of_le (Nat.cast_le.2 hij)) a,
      Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => Finset.mul_sum ..
  simp_rw [hrew_in]
  refine MeasureTheory.integral_finsetSum _ fun p_st _ => ?_
  -- Each summand is dominated by `B_dom z` on `S` (since `|dxyAux a b g| ≤ ‖iteratedFDeriv ℝ (a+b) g‖`)!
  have hterm_meas : Measurable (fun z : ℝ × ℝ =>
      K z * ∏ idx : Fin (1 + s + t),
        dxyAux (countIdx p_st.1 idx) (countIdx p_st.2 idx) (mkFactor p h t Z z idx) a) := by
    refine hK_m.mul (Finset.measurable_prod _ fun idx _ => ?_)
    unfold mkFactor
    split_ifs with h0 hs
    · have heq : (fun z : ℝ × ℝ => dxyAux (countIdx p_st.1 idx) (countIdx p_st.2 idx) (fun x => p (x.2 - z.2)) a) =
          fun z => if countIdx p_st.1 idx = 0 then deriv^[countIdx p_st.2 idx] p (a.2 - z.2) else 0 := by
        ext z; exact dxyAux_comp_sub_snd hp_cd z.2 _ _ a
      rw [heq]
      by_cases hcz : countIdx p_st.1 idx = 0
      · simp only [hcz, ↓reduceIte]
        exact (contDiff_infty_iterate_deriv hp_cd _).continuous.measurable.comp (measurable_const.sub measurable_snd)
      · simp only [hcz, ↓reduceIte]; exact measurable_const
    · let r : Fin s := ⟨idx.1 - 1, hs⟩
      have heq : (fun z : ℝ × ℝ => dxyAux (countIdx p_st.1 idx) (countIdx p_st.2 idx) (fun x => h r x - h r (x - z)) a) =
          fun z => dxyAux (countIdx p_st.1 idx) (countIdx p_st.2 idx) (h r) a -
            dxyAux (countIdx p_st.1 idx) (countIdx p_st.2 idx) (h r) (a - z) := by
        ext z; exact dxyAux_sub_shift ((hh_cd r).of_le (by simp)) z a
      rw [heq]
      exact measurable_const.sub (((dxyAux_contDiff_and_norm_le (r := 0) ((hh_cd r).of_le (by simp))).1.continuous.measurable).comp
        (measurable_const.sub measurable_id))
    · have hord : countIdx p_st.1 idx + countIdx p_st.2 idx ≤ k :=
        (Nat.add_le_add (countIdx_le p_st.1 idx) (countIdx_le p_st.2 idx)).trans hij
      have heq : (fun z : ℝ × ℝ => dxyAux (countIdx p_st.1 idx) (countIdx p_st.2 idx) (fun x => Z x - Z (x - z)) a) =
          fun z => dxyAux (countIdx p_st.1 idx) (countIdx p_st.2 idx) Z a -
            dxyAux (countIdx p_st.1 idx) (countIdx p_st.2 idx) Z (a - z) := by
        ext z; exact dxyAux_sub_shift (hZ_cd.of_le (Nat.cast_le.2 (by omega))) z a
      rw [heq]
      exact measurable_const.sub
        (((dxyAux_contDiff_and_norm_le (r := 0) (hZ_cd.of_le (Nat.cast_le.2 (by omega)))).1.continuous.measurable).comp
          (measurable_const.sub measurable_id))
  -- Bound each factor pointwise by `if idx.1 = 0 then M_fac else M_fac * min 1 (rad z)` (same as `hF_dom`!)
  refine hBdom_int.mono' hterm_meas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem hS_meas] with z hz
  have hz2 : |z.2| ≤ 2 * hi := abs_le.2 hz.2
  by_cases ha3 : 3 * hi < |a.2|
  · have hgt : hi < |a.2 - z.2| := by have := abs_sub_abs_le_abs_sub a.2 z.2; linarith
    let idx0 : Fin (1 + s + t) := ⟨0, by omega⟩
    have hfac0 : dxyAux (countIdx p_st.1 idx0) (countIdx p_st.2 idx0) (mkFactor p h t Z z idx0) a = 0 := by
      have hmk0 : mkFactor p h t Z z idx0 = fun x => p (x.2 - z.2) := by ext x; simp [mkFactor, idx0]
      rw [hmk0, dxyAux_comp_sub_snd hp_cd z.2]
      split_ifs
      · exact deriv_iterate_zero_outside hlo hlt hp_cd hp_zero _ _ fun hm => not_lt_of_ge hgt.le hm.2
      · rfl
    rw [Finset.prod_eq_zero (Finset.mem_univ idx0) hfac0, mul_zero, norm_zero]
    exact hBdom_nn z
  · push Not at ha3
    have hseg_y : ∀ u ∈ segment ℝ (a - z) a, |u.2| ≤ 5 * hi := fun u hu => by
      obtain ⟨α, β, hα, hβ, hab, rfl⟩ := hu
      have haz2 : |a.2 - z.2| ≤ 5 * hi := (abs_sub _ _).trans (by linarith)
      have heq : (α • (a - z) + β • a).2 = α * (a.2 - z.2) + β * a.2 := by simp
      rw [heq]
      calc |α * (a.2 - z.2) + β * a.2|
          ≤ α * |a.2 - z.2| + β * |a.2| := by
            simpa [abs_mul, abs_of_nonneg hα, abs_of_nonneg hβ] using abs_add_le (α * (a.2 - z.2)) (β * a.2)
        _ ≤ α * (5 * hi) + β * (5 * hi) := add_le_add (mul_le_mul_of_nonneg_left haz2 hα)
            (mul_le_mul_of_nonneg_left (by linarith) hβ)
        _ = 5 * hi := by nlinarith
    have hfac_bd : ∀ idx : Fin (1 + s + t),
        |dxyAux (countIdx p_st.1 idx) (countIdx p_st.2 idx) (mkFactor p h t Z z idx) a| ≤
          if idx.1 = 0 then M_fac else M_fac * min 1 (rad z) := fun idx => by
      have hord : countIdx p_st.1 idx + countIdx p_st.2 idx ≤ k :=
        (Nat.add_le_add (countIdx_le p_st.1 idx) (countIdx_le p_st.2 idx)).trans hij
      have hle_ifd : |dxyAux (countIdx p_st.1 idx) (countIdx p_st.2 idx) (mkFactor p h t Z z idx) a| ≤
          ‖iteratedFDeriv ℝ (countIdx p_st.1 idx + countIdx p_st.2 idx) (mkFactor p h t Z z idx) a‖ := by
        have h1 := (dxyAux_contDiff_and_norm_le (a := countIdx p_st.1 idx) (b := countIdx p_st.2 idx) (r := 0)
          ((hmk_cd z idx).of_le (Nat.cast_le.2 (by omega)))).2 0 le_rfl a
        simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using h1
      refine hle_ifd.trans ?_
      unfold mkFactor
      split_ifs with h0 hs
      · exact (hp_ifd_bd z a _ hord).trans (le_trans (by linarith) (le_max_right _ _))
      · let r : Fin s := ⟨idx.1 - 1, hs⟩
        let m := countIdx p_st.1 idx + countIdx p_st.2 idx
        have hsub : iteratedFDeriv ℝ m (fun x => h r x - h r (x - z)) a =
            iteratedFDeriv ℝ m (h r) a - iteratedFDeriv ℝ m (h r) (a - z) := by
          have h1 : iteratedFDeriv ℝ m (fun x => h r x - h r (x - z)) a =
              iteratedFDeriv ℝ m (h r) a - iteratedFDeriv ℝ m (fun x => h r (x - z)) a :=
            iteratedFDeriv_sub_apply (((hh_cd r).of_le (by simp)).contDiffAt)
              ((((hh_cd r).of_le (by simp)).comp (contDiff_id.sub contDiff_const)).contDiffAt)
          have h2 : iteratedFDeriv ℝ m (fun x => h r (x - z)) a = iteratedFDeriv ℝ m (h r) (a - z) := by
            have heq : (fun x : ℝ × ℝ => h r (x - z)) = fun x => h r (x + (-z)) := by ext x; rw [sub_eq_add_neg]
            rw [heq, iteratedFDeriv_comp_add_right (𝕜 := ℝ) m (f := h r) (-z) a, sub_eq_add_neg]
          exact h1.trans (by rw [h2])
        rw [hsub, mul_min_of_nonneg _ _ hMfac_pos.le]
        have h2Mh : 2 * Mh ≤ M_fac := (le_max_left _ _).trans (le_max_left _ _)
        refine le_min ?_ ?_
        · calc ‖iteratedFDeriv ℝ m (h r) a - iteratedFDeriv ℝ m (h r) (a - z)‖
              ≤ ‖iteratedFDeriv ℝ m (h r) a‖ + ‖iteratedFDeriv ℝ m (h r) (a - z)‖ := norm_sub_le _ _
            _ ≤ Mh + Mh := add_le_add (hMh r m (by omega) a (by linarith))
                (hMh r m (by omega) (a - z) ((abs_sub _ _).trans (by linarith)))
            _ ≤ M_fac * 1 := by linarith
        · have hmv := (convex_segment (a - z) a).norm_image_sub_le_of_norm_fderiv_le
            (fun u _ => (hh_cd r).differentiable_iteratedFDeriv (m := m) (by exact_mod_cast ENat.natCast_lt_top m) u)
            (fun u hu => by rw [norm_fderiv_iteratedFDeriv]; exact hMh r (m + 1) (by omega) u (hseg_y u hu))
            (left_mem_segment ℝ (a - z) a) (right_mem_segment ℝ (a - z) a)
          have hnorm_z : ‖a - (a - z)‖ ≤ rad z := by
            rw [sub_sub_cancel, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
            exact max_le (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg z.2]))
              (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg z.1]))
          calc ‖iteratedFDeriv ℝ m (h r) a - iteratedFDeriv ℝ m (h r) (a - z)‖
              ≤ Mh * ‖a - (a - z)‖ := hmv
            _ ≤ Mh * rad z := mul_le_mul_of_nonneg_left hnorm_z hMh_nn
            _ ≤ M_fac * rad z := mul_le_mul_of_nonneg_right (by linarith) (rad_nonneg z)
      · have h2δ : 2 * δ ≤ M_fac := (le_max_right _ _).trans (le_max_left _ _)
        exact (norm_iteratedFDeriv_diff_le hδ hZ_cd hZ_bd z (by omega) a).trans
          (mul_le_mul_of_nonneg_right h2δ (le_min zero_le_one (rad_nonneg z)))
    have hprod_le : |∏ idx : Fin (1 + s + t), dxyAux (countIdx p_st.1 idx) (countIdx p_st.2 idx) (mkFactor p h t Z z idx) a| ≤
        M_fac ^ (1 + s + t) * (min 1 (rad z)) ^ (s + t) := by
      rw [Finset.abs_prod]
      refine (prod_le_prod_nonneg (fun _ _ => abs_nonneg _) fun idx _ => hfac_bd idx).trans_eq ?_
      have heq_c : (∏ idx : Fin (1 + s + t), if idx.1 = 0 then M_fac else M_fac * min 1 (rad z)) =
          ∏ idx : Fin ((s + t) + 1), if idx.1 = 0 then M_fac else M_fac * min 1 (rad z) :=
        Fintype.prod_equiv (finCongr (by omega : 1 + s + t = (s + t) + 1)) _ _ fun idx => by
          simp only [finCongr_apply, Fin.val_cast]
      rw [heq_c, Fin.prod_univ_succ]
      simp only [Fin.val_zero, ↓reduceIte, Fin.val_succ, Nat.succ_ne_zero]
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        show 1 + s + t = (s + t) + 1 by omega, pow_succ']
      ring
    have h1_le_pow : (1 : ℝ) ≤ (((1 + s + t : ℕ) : ℝ) + 1) ^ k :=
      one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) (1 + s + t)])
    have hM_le_C : M_fac ^ (1 + s + t) ≤ C_dom := by
      dsimp only [C_dom]; exact le_mul_of_one_le_left (by positivity) h1_le_pow
    have hpt_le : ‖K z * ∏ idx : Fin (1 + s + t), dxyAux (countIdx p_st.1 idx) (countIdx p_st.2 idx) (mkFactor p h t Z z idx) a‖ ≤
        |K z| * C_dom * (min 1 (rad z)) ^ (s + t) := by
      rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul_of_nonneg_left (hprod_le.trans (mul_le_mul_of_nonneg_right hM_le_C
        (pow_nonneg (le_min zero_le_one (rad_nonneg z)) _))) (abs_nonneg _)).trans_eq (by ring)
    dsimp only [B_dom]
    by_cases hz_lt : rad z < r₀
    · simp only [hz_lt, ↓reduceIte]
      by_cases hz0 : z = 0
      · subst hz0; have hmin0 : min 1 (rad (0 : ℝ × ℝ)) = 0 := by simp [rad]
        rw [hmin0, zero_pow (by omega : s + t ≠ 0), mul_zero] at hpt_le
        exact hpt_le.trans (by positivity [rad_nonneg (0 : ℝ × ℝ)])
      · have hr_pos : 0 < rad z := rad_pos hz0
        rw [min_eq_right (hz_lt.trans hr₀_lt1).le, hK_near z hr_pos hz_lt, abs_mul,
          abs_of_nonneg (pow_nonneg (inv_nonneg.2 hr_pos.le) _)] at hpt_le
        have hpow_inv : (rad z)⁻¹ ^ (s + t + 1) * rad z ^ (s + t) = (rad z)⁻¹ := by
          rw [show s + t + 1 = (s - 1 + t) + 2 by omega, show s + t = (s - 1 + t) + 1 by omega]
          exact inv_rad_pow_mul hr_pos (s - 1 + t)
        rw [hK_near z hr_pos hz_lt]
        refine hpt_le.trans ?_
        have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hΦ_bd z) (pow_nonneg (inv_nonneg.2 hr_pos.le) (s + t + 1))) hCdom_nn)
          (pow_nonneg hr_pos.le (s + t))
        exact h2.trans_eq (by calc _ = C_dom * M_K * ((rad z)⁻¹ ^ (s + t + 1) * rad z ^ (s + t)) := by ring
          _ = _ := by rw [hpow_inv])
    · simp only [hz_lt, ↓reduceIte]
      calc _ ≤ |K z| * C_dom * (min 1 (rad z)) ^ (s + t) := hpt_le
        _ ≤ |K z| * C_dom * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ (le_min zero_le_one (rad_nonneg z)) (min_le_left _ _))
            (mul_nonneg (abs_nonneg _) hCdom_nn)
        _ = C_dom * |K z| := by ring

/-- **Smooth Multilinear `H^k` Operator Bound (`multiKernOp_smooth_Hm_bound`, `k ≥ 7`, `s ≥ 1`):**
Period-uniform (`N ≥ N₀ > 0`) `H^k(cyl)` estimate for `multiKernOp hi K p h t Z` with smooth
`2πN`-periodic `h : Fin s → ℝ × ℝ → ℝ` and `Z ∈ C^{k+2}(ℝ²)`. -/
theorem multiKernOp_smooth_Hm_bound {lo hi N₀ : ℝ} (hlo : 0 < lo) (hlt : lo < hi) (hN₀ : 0 < N₀)
    {p : ℝ → ℝ} (hp_cd : ContDiff ℝ ∞ p) (hp_zero : ∀ y, |y| ∉ Ioo lo hi → p y = 0)
    (k : ℕ) (hk : 7 ≤ k) :
    ∃ C_op R_op : ℝ, 0 < C_op ∧ 1 ≤ R_op ∧
      ∀ (N : ℝ), N₀ ≤ N →
      ∀ (s t : ℕ), 1 ≤ s →
      ∀ (K Φ : ℝ × ℝ → ℝ) (M_K M_far : ℝ),
        0 ≤ M_K → 0 ≤ M_far →
        Measurable K → Measurable Φ →
        (∀ u : ℝ × ℝ, |Φ u| ≤ M_K) →
        (∀ u : ℝ × ℝ, Φ (-u) = (-1 : ℝ) ^ (s + t) * Φ u) →
        (∀ {c : ℝ}, 0 < c → ∀ u : ℝ × ℝ, Φ (c • u) = Φ u) →
        (∀ z : ℝ × ℝ, 0 < rad z → rad z < bandRad lo → K z = (rad z)⁻¹ ^ (s + t + 1) * Φ z) →
        IntegrableOn K (((univ : Set ℝ) ×ˢ Icc (-(2 * hi)) (2 * hi)) ∩ {z | bandRad lo ≤ rad z}) volume →
        (∫ z in (((univ : Set ℝ) ×ˢ Icc (-(2 * hi)) (2 * hi)) ∩ {z | bandRad lo ≤ rad z}), |K z|) ≤ M_far →
        ∀ (h : Fin s → ℝ × ℝ → ℝ) (B : Fin s → ℝ),
          (∀ r, 0 ≤ B r) → (∀ r, ContDiff ℝ ∞ (h r)) →
          (∀ r x y, h r (x + 2 * π * N, y) = h r (x, y)) →
          (∀ r, ∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (k - i + 1),
            ∫ q, dxyAux i j (h r) q ^ 2 ∂(cylμ (2 * π * N) lo hi) ≤ B r ^ 2) →
          ∀ (Z : ℝ × ℝ → ℝ) (δ : ℝ), 0 ≤ δ →
            ContDiff ℝ (k + 2 : ℕ) Z →
            (∀ x y : ℝ, Z (x + 2 * π * N, y) = Z (x, y)) →
            (∀ l ≤ k + 2, ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ l Z q‖ ≤ δ) →
            HmCylJ (2 * π * N) lo hi k k (multiKernOp hi K p h t Z)
              (C_op * (M_K + M_far) * R_op ^ (s + t) * (∏ r : Fin s, B r) * δ ^ t) := by
  obtain ⟨C_si, hC_si_pos, hSI⟩ := odd_tail_L2_bound hlo hlt hN₀
  have hP₀ : 0 < 2 * π * N₀ := by positivity
  obtain ⟨C_sob, hC_sob_pos, hSob⟩ := norm_iteratedFDeriv_le_Hm_smooth hP₀ hlo hlt k (by omega)
  obtain ⟨Mp, hMp_nn, hMp⟩ := exists_bound_deriv_iterate hlo hlt hp_cd hp_zero (k + 1)
  let C_sob1 : ℝ := max C_sob 1
  have hC_sob1_pos : 0 < C_sob1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let R_op : ℝ := 4 * C_sob1 * (2 : ℝ) ^ (k + 1)
  have hR_op_ge : 1 ≤ R_op := by
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := one_le_pow₀ (by norm_num)
    have h2 : (1 : ℝ) ≤ C_sob1 := le_max_right _ _
    dsimp only [R_op]; nlinarith
  let C_op : ℝ := ((k : ℝ) + 1) ^ 2 * C_si * (Mp + 1) * (2 : ℝ) ^ (k + 1)
  have hC_op_pos : 0 < C_op := by dsimp only [C_op]; positivity
  refine ⟨C_op, R_op, hC_op_pos, hR_op_ge, ?_⟩
  intro N hN_ge s t hs_pos K Φ M_K M_far hMK hMfar hK_m hΦ_m hΦ_bd hΦ_par hΦ_hom hK_near
    hK_far_int hK_far_le h B hB_nn hh_cd hh_per hh_Hm Z δ hδ hZ_cd hZ_per hZ_bd
  have hN_pos : 0 < N := lt_of_lt_of_le hN₀ hN_ge
  have hP_pos : 0 < 2 * π * N := by positivity
  let μ := cylμ (2 * π * N) lo hi
  have : IsFiniteMeasure μ := isFiniteMeasure_cylμ hP_pos hlo hlt
  let S : Set (ℝ × ℝ) := (univ : Set ℝ) ×ˢ Icc (-(2 * hi)) (2 * hi)
  obtain ⟨hOp_cd, hdxy_main⟩ := multiKernOp_smooth_dxyAux hlo hlt hN_pos hp_cd hp_zero hMp_nn hMp hs_pos
    hMK hK_m hΦ_bd hK_near hK_far_int hh_cd hh_per hδ hZ_cd hZ_bd
  let B_tot : ℝ := C_op * (M_K + M_far) * R_op ^ (s + t) * (∏ r : Fin s, B r) * δ ^ t
  have hBtot_nn : 0 ≤ B_tot := by
    dsimp only [B_tot]
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hC_op_pos.le (add_nonneg hMK hMfar)) (by positivity))
      (Finset.prod_nonneg fun r _ => hB_nn r)) (pow_nonneg hδ t)
  let B_ij : ℝ := C_si * (Mp + 1) * (2 : ℝ) ^ (k + 1) * (M_K + M_far) * R_op ^ (s + t) * (∏ r : Fin s, B r) * δ ^ t
  have hBij_nn : 0 ≤ B_ij := by
    dsimp only [B_ij]
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hC_si_pos.le (by positivity))
      (by positivity)) (add_nonneg hMK hMfar)) (by positivity))
      (Finset.prod_nonneg fun r _ => hB_nn r)) (pow_nonneg hδ t)
  have h_dxy_L2 : ∀ i ≤ k, ∀ j ≤ k - i,
      ∫ a, dxyAux i j (multiKernOp hi K p h t Z) a ^ 2 ∂μ ≤ B_ij ^ 2 := by
    intro i hi_k j hj
    have hij : i + j ≤ k := by omega
    let T : (Fin i → Fin (1 + s + t)) → (Fin j → Fin (1 + s + t)) → ℝ × ℝ → ℝ := fun σ τ a =>
      ∫ z in S, K z * ∏ idx : Fin (1 + s + t),
        dxyAux (countIdx σ idx) (countIdx τ idx) (mkFactor p h t Z z idx) a
    have hdxy_eq : ∀ a : ℝ × ℝ,
        dxyAux i j (multiKernOp hi K p h t Z) a =
          ∑ p_st : (Fin i → Fin (1 + s + t)) × (Fin j → Fin (1 + s + t)), T p_st.1 p_st.2 a :=
      hdxy_main i j hij
    -- Apply `l2_sum_le` over `(σ, τ)` using `multiKernOp_term_L2`!
    let B_term : ℝ := C_si * (M_K + M_far) * Mp * ((s + t : ℕ) : ℝ) * (4 : ℝ) ^ (s + t) *
      C_sob1 ^ (s + t) * (∏ r : Fin s, B r) * δ ^ t
    have hBterm_nn : 0 ≤ B_term := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
      hC_si_pos.le (add_nonneg hMK hMfar)) hMp_nn) (Nat.cast_nonneg _)) (by positivity)) (by positivity))
      (Finset.prod_nonneg fun r _ => hB_nn r)) (pow_nonneg hδ t)
    have hsum_l2 := l2_sum_le (Finset.univ : Finset ((Fin i → Fin (1 + s + t)) × (Fin j → Fin (1 + s + t))))
      (f := fun p_st => T p_st.1 p_st.2) (B := fun _ => B_term) (fun _ _ => hBterm_nn)
      (fun p_st _ => multiKernOp_term_L2 hlo hlt hN₀ hp_cd hp_zero hk hC_si_pos hC_sob_pos hMp_nn
        hSI hSob hMp hN_ge hs_pos hMK hMfar hK_m hΦ_m hΦ_bd hΦ_par hΦ_hom hK_near hK_far_int hK_far_le
        hB_nn hh_cd hh_per hh_Hm hδ hZ_cd hZ_bd hij p_st.1 p_st.2)
    have hsum_bd : ∑ _p : (Fin i → Fin (1 + s + t)) × (Fin j → Fin (1 + s + t)), B_term ≤ B_ij := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun,
        Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      rw [← pow_add]
      have hpow_le : ((1 + s + t : ℕ) : ℝ) ^ (i + j) * ((s + t : ℕ) : ℝ) ≤
          (2 : ℝ) ^ (k + 1) * ((2 : ℝ) ^ (k + 1)) ^ (s + t) := by
        have h1 : ((1 + s + t : ℕ) : ℝ) ^ (i + j) ≤ ((1 + s + t : ℕ) : ℝ) ^ k :=
          pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ 1 + s + t)) hij
        have h2 : ((s + t : ℕ) : ℝ) ≤ ((1 + s + t : ℕ) : ℝ) := by exact_mod_cast (by omega : s + t ≤ 1 + s + t)
        have h3 : ((1 + s + t : ℕ) : ℝ) ^ (k + 1) ≤ ((2 : ℝ) ^ (1 + s + t)) ^ (k + 1) :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) (nat_le_two_pow (1 + s + t)) (k + 1)
        calc ((1 + s + t : ℕ) : ℝ) ^ (i + j) * ((s + t : ℕ) : ℝ)
            ≤ ((1 + s + t : ℕ) : ℝ) ^ k * ((1 + s + t : ℕ) : ℝ) := mul_le_mul h1 h2 (Nat.cast_nonneg _) (by positivity)
          _ = ((1 + s + t : ℕ) : ℝ) ^ (k + 1) := (pow_succ _ _).symm
          _ ≤ ((2 : ℝ) ^ (1 + s + t)) ^ (k + 1) := h3
          _ = (2 : ℝ) ^ (k + 1) * ((2 : ℝ) ^ (k + 1)) ^ (s + t) := by
              rw [show 1 + s + t = 1 + (s + t) by omega, pow_add (2 : ℝ) 1 (s + t), pow_one, mul_pow,
                ← pow_mul, mul_comm (s + t), pow_mul]
      have hMp_le : Mp ≤ Mp + 1 := by linarith
      have hcommon_nn : 0 ≤ C_si * (M_K + M_far) * (4 : ℝ) ^ (s + t) * C_sob1 ^ (s + t) *
          (∏ r : Fin s, B r) * δ ^ t :=
        mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hC_si_pos.le (add_nonneg hMK hMfar))
          (by positivity)) (by positivity)) (Finset.prod_nonneg fun r _ => hB_nn r)) (pow_nonneg hδ t)
      have hL : (1 + (s : ℝ) + (t : ℝ)) ^ (i + j) * B_term =
          (C_si * (M_K + M_far) * (4 : ℝ) ^ (s + t) * C_sob1 ^ (s + t) * (∏ r : Fin s, B r) * δ ^ t) *
            (Mp * (((1 + s + t : ℕ) : ℝ) ^ (i + j) * ((s + t : ℕ) : ℝ))) := by
        dsimp only [B_term]; push_cast; ring
      have hR : B_ij = (C_si * (M_K + M_far) * (4 : ℝ) ^ (s + t) * C_sob1 ^ (s + t) * (∏ r : Fin s, B r) * δ ^ t) *
          ((Mp + 1) * ((2 : ℝ) ^ (k + 1) * ((2 : ℝ) ^ (k + 1)) ^ (s + t))) := by
        dsimp only [B_ij, R_op]; rw [mul_pow, mul_pow]; ring
      rw [hL, hR]
      exact mul_le_mul_of_nonneg_left (mul_le_mul hMp_le hpow_le (by positivity) (by positivity)) hcommon_nn
    simp_rw [hdxy_eq]
    exact hsum_l2.2.trans (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => hBterm_nn) hsum_bd 2)
  -- Step 3: Conclude `HmCylJ` via `HmCylJ_of_contDiff`!
  have hOp_per : ∀ q : ℝ × ℝ, multiKernOp hi K p h t Z (q.1 + 2 * π * N, q.2) = multiKernOp hi K p h t Z q := by
    intro q; dsimp only [multiKernOp]; congr 1; ext z
    have hZ_sh : Z ((q.1 + 2 * π * N, q.2) - z) = Z (q - z) := by
      change Z (q.1 + 2 * π * N - z.1, q.2 - z.2) = Z (q.1 - z.1, q.2 - z.2)
      rw [show q.1 + 2 * π * N - z.1 = (q.1 - z.1) + 2 * π * N by ring]; exact hZ_per (q.1 - z.1) (q.2 - z.2)
    have hh_sh : ∀ r : Fin s, h r ((q.1 + 2 * π * N, q.2) - z) = h r (q - z) := fun r => by
      change h r (q.1 + 2 * π * N - z.1, q.2 - z.2) = h r (q.1 - z.1, q.2 - z.2)
      rw [show q.1 + 2 * π * N - z.1 = (q.1 - z.1) + 2 * π * N by ring]; exact hh_per r (q.1 - z.1) (q.2 - z.2)
    simp only [hh_per, hZ_per, hh_sh, hZ_sh]
  refine HmCylJ_of_contDiff hP_pos hlo hlt k k hOp_cd hOp_per hBtot_nn ?_
  have hmin_eq : ∀ i, min k (k - i) = k - i := fun i => min_eq_right (Nat.sub_le k i)
  simp_rw [hmin_eq]
  calc ∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (k - i + 1), ∫ a, dxyAux i j (multiKernOp hi K p h t Z) a ^ 2 ∂μ
      ≤ ∑ i ∈ Finset.range (k + 1), ∑ _j ∈ Finset.range (k - i + 1), B_ij ^ 2 :=
        Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj =>
          h_dxy_L2 i (Nat.le_of_lt_succ (Finset.mem_range.1 hi)) j (Nat.le_of_lt_succ (Finset.mem_range.1 hj))
    _ ≤ ∑ _i ∈ Finset.range (k + 1), ∑ _j ∈ Finset.range (k + 1), B_ij ^ 2 :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_mono (by omega)) (fun _ _ _ => sq_nonneg _)
    _ = ((k : ℝ) + 1) ^ 2 * B_ij ^ 2 := by
        simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    _ ≤ (((k : ℝ) + 1) ^ 2) ^ 2 * B_ij ^ 2 := by
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        have h1 : (1 : ℝ) ≤ ((k : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) k]
        nlinarith
    _ = B_tot ^ 2 := by dsimp only [B_tot, B_ij, C_op]; ring

/-- Helper: extract smooth `P`-periodic approximants converging uniformly in `C⁰(univ ×ˢ cylE lo hi)`
with `H^k` norm `≤ B + (1/2)^n`. -/
lemma exists_smooth_Hm_approx_C0 {P₀ P lo hi : ℝ} (hP₀ : 0 < P₀) (hP_ge : P₀ ≤ P)
    (hlo : 0 < lo) (hlt : lo < hi) (k : ℕ) (hk : 2 ≤ k)
    {u : ℝ × ℝ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hu_per : ∀ x y : ℝ, u (x + P, y) = u (x, y))
    (hu_cont : ContinuousOn u ((univ : Set ℝ) ×ˢ cylE lo hi))
    (hu_Hm : HmCylJ P lo hi k k u B) :
    ∃ (C_emb : ℝ), 0 < C_emb ∧ ∃ (un : ℕ → ℝ × ℝ → ℝ),
      (∀ n, ContDiff ℝ ∞ (un n)) ∧
      (∀ n x y, un n (x + P, y) = un n (x, y)) ∧
      (∀ n, ∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (k - i + 1),
        ∫ q, dxyAux i j (un n) q ^ 2 ∂(cylμ P lo hi) ≤ (B + (1 / 2 : ℝ) ^ n) ^ 2) ∧
      (∀ n, ∀ q ∈ (univ : Set ℝ) ×ˢ cylE lo hi, |un n q - u q| ≤ C_emb * (1 / 2 : ℝ) ^ n) := by
  have hP : 0 < P := lt_of_lt_of_le hP₀ hP_ge
  let μ := cylμ P lo hi
  have : IsFiniteMeasure μ := isFiniteMeasure_cylμ hP hlo hlt
  obtain ⟨C_emb, hC_emb_pos, hEmb⟩ := contDiffOn_and_CmLe_of_Hm hP₀ hlo hlt k hk
  rw [HmCylJ_iff_exists_weakDeriv hP hlo hlt k k hB] at hu_Hm
  obtain ⟨hu_int, g, hg_mem, hg_weak, hg_sum⟩ := hu_Hm
  have hex_un : ∀ n : ℕ, ∃ un : ℝ × ℝ → ℝ,
      ContDiff ℝ ∞ un ∧ (∀ x y : ℝ, un (x + P, y) = un (x, y)) ∧
      ∀ i ≤ k, ∀ j ≤ min k (k - i),
        ∫ q, (dxyAux i j un q - g i j q) ^ 2 ∂μ ≤ ((1 / 2 : ℝ) ^ n / ((k : ℝ) + 2)) ^ 2 := fun n =>
    exists_smooth_HmJ_approx hP hlo hlt k k hu_int hg_mem hg_weak (by positivity)
  choose un hun_cd hun_per hun_err using hex_un
  have hmin_eq : ∀ i, min k (k - i) = k - i := fun i => min_eq_right (Nat.sub_le k i)
  have hun_mem_all : ∀ n i, i ≤ k → ∀ j ≤ min k (k - i), MemLp (dxyAux i j (un n)) 2 μ := fun n i _ j _ => by
    let e : Fin (i + j) → ℝ × ℝ := fun l => if (l : ℕ) < i then (1, 0) else (0, 1)
    have hcont : Continuous (dxyAux i j (un n)) :=
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin (i + j) => ℝ × ℝ) ℝ e).continuous.comp
        ((hun_cd n).continuous_iteratedFDeriv (by simp))
    obtain ⟨M0, hM0⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
      (s := Icc 0 P ×ˢ Icc (-hi) hi) hcont.continuousOn
    refine MemLp.of_bound hcont.aestronglyMeasurable (max M0 0) ?_
    dsimp only [μ]; rw [cylμ_eq_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (cylE_measurableSet lo hi))] with q hq
    have hq' : q ∈ Icc 0 P ×ˢ Icc (-hi) hi := by
      refine ⟨⟨hq.1.1.le, hq.1.2⟩, ?_⟩
      rcases hq.2 with h' | h' <;> exact ⟨by linarith [h'.1, hlo, hlt], by linarith [h'.2, hlo, hlt]⟩
    exact (hM0 q hq').trans (le_max_left _ _)
  have hdiff_weak : ∀ n i, i ≤ k → ∀ j ≤ k - i, ∀ ψ : ℝ × ℝ → ℝ, IsTestCyl P lo hi ψ →
      ∫ q, (un n q - u q) * dxyAux i j ψ q ∂μ =
        (-1 : ℝ) ^ (i + j) * ∫ q, (dxyAux i j (un n) q - g i j q) * ψ q ∂μ := fun n i hi_k j hj ψ hψ => by
    have hj' : j ≤ min k (k - i) := by rw [hmin_eq]; exact hj
    have hψ_mem : MemLp ψ 2 μ := hψ.memLp_two hP hlo hlt
    let e : Fin (i + j) → ℝ × ℝ := fun l => if (l : ℕ) < i then (1, 0) else (0, 1)
    have hcont : Continuous (dxyAux i j ψ) :=
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin (i + j) => ℝ × ℝ) ℝ e).continuous.comp
        (hψ.1.continuous_iteratedFDeriv (by simp))
    obtain ⟨M0, hM0⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
      (s := Icc 0 P ×ˢ Icc (-hi) hi) hcont.continuousOn
    have hint_m : ∀ f : ℝ × ℝ → ℝ, Integrable f μ → Integrable (fun q => f q * dxyAux i j ψ q) μ := fun f hf => by
      refine (hf.abs.const_mul (max M0 0)).mono' (hf.aestronglyMeasurable.mul hcont.aestronglyMeasurable) ?_
      dsimp only [μ]; rw [cylμ_eq_restrict]
      filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (cylE_measurableSet lo hi))] with q hq
      have hq' : q ∈ Icc 0 P ×ˢ Icc (-hi) hi := by
        refine ⟨⟨hq.1.1.le, hq.1.2⟩, ?_⟩
        rcases hq.2 with h' | h' <;> exact ⟨by linarith [h'.1, hlo, hlt], by linarith [h'.2, hlo, hlt]⟩
      rw [Real.norm_eq_abs, abs_mul, mul_comm (max M0 0)]
      have hle_m : |dxyAux i j ψ q| ≤ M0 := by simpa [Real.norm_eq_abs] using hM0 q hq'
      exact mul_le_mul_of_nonneg_left (hle_m.trans (le_max_left _ _)) (abs_nonneg _)
    have h1 : ∫ q, (un n q - u q) * dxyAux i j ψ q ∂μ =
        (∫ q, un n q * dxyAux i j ψ q ∂μ) - ∫ q, u q * dxyAux i j ψ q ∂μ := by
      have hi_a : Integrable (fun q => un n q * dxyAux i j ψ q) μ := by
        have h0 := hint_m _ ((hun_mem_all n 0 (Nat.zero_le _) 0 (Nat.zero_le _)).integrable one_le_two)
        simpa only [dxyAux_zero_zero] using h0
      have hi_b := hint_m _ hu_int
      rw [← integral_sub hi_a hi_b]; congr 1; ext q; ring
    have h2 : ∫ q, (dxyAux i j (un n) q - g i j q) * ψ q ∂μ =
        (∫ q, dxyAux i j (un n) q * ψ q ∂μ) - ∫ q, g i j q * ψ q ∂μ := by
      have hi_a : Integrable (fun q => dxyAux i j (un n) q * ψ q) μ :=
        (hun_mem_all n i hi_k j hj').integrable_mul hψ_mem
      have hi_b : Integrable (fun q => g i j q * ψ q) μ :=
        (hg_mem i hi_k j hj').integrable_mul hψ_mem
      rw [← integral_sub hi_a hi_b]; congr 1; ext q; ring
    rw [h1, h2, ibp_dxyAux_cyl hP hlo hlt ((hun_cd n).of_le (by simp)) (fun q => hun_per n q.1 q.2) hψ,
      hg_weak i hi_k j hj' ψ hψ]; ring
  have hdiff_sum : ∀ n : ℕ, ∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (k - i + 1),
      ∫ q, (dxyAux i j (un n) q - g i j q) ^ 2 ∂μ ≤ ((1 / 2 : ℝ) ^ n) ^ 2 := fun n => by
    calc ∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (k - i + 1), ∫ q, (dxyAux i j (un n) q - g i j q) ^ 2 ∂μ
        ≤ ∑ i ∈ Finset.range (k + 1), ∑ _j ∈ Finset.range (k - i + 1), ((1 / 2 : ℝ) ^ n / ((k : ℝ) + 2)) ^ 2 :=
          Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj =>
            hun_err n i (Nat.le_of_lt_succ (Finset.mem_range.1 hi)) j (by rw [hmin_eq]; exact Nat.le_of_lt_succ (Finset.mem_range.1 hj))
      _ ≤ ∑ _i ∈ Finset.range (k + 1), ∑ _j ∈ Finset.range (k + 1), ((1 / 2 : ℝ) ^ n / ((k : ℝ) + 2)) ^ 2 :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) (fun _ _ _ => sq_nonneg _)
      _ = ((k : ℝ) + 1) ^ 2 * ((1 / 2 : ℝ) ^ n / ((k : ℝ) + 2)) ^ 2 := by
          simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
      _ ≤ ((k : ℝ) + 2) ^ 2 * ((1 / 2 : ℝ) ^ n / ((k : ℝ) + 2)) ^ 2 :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith) 2) (sq_nonneg _)
      _ = ((1 / 2 : ℝ) ^ n) ^ 2 := by field_simp
  refine ⟨C_emb, hC_emb_pos, un, hun_cd, hun_per, fun n => ?_, fun n q hq => ?_⟩
  · -- `un n = u + (un n - u)` in `H^k`!
    have hdiff_hm : HmCylJ P lo hi k k (fun q => un n q - u q) ((1 / 2 : ℝ) ^ n) := by
      rw [HmCylJ_iff_exists_weakDeriv hP hlo hlt k k (by positivity)]
      refine ⟨((hun_mem_all n 0 (Nat.zero_le _) 0 (Nat.zero_le _)).integrable one_le_two).sub hu_int,
        fun i j q => dxyAux i j (un n) q - g i j q,
        fun i hi j hj => (hun_mem_all n i hi j hj).sub (hg_mem i hi j hj),
        fun i hi j hj ψ hψ => hdiff_weak n i hi j (by rw [hmin_eq] at hj; exact hj) ψ hψ, ?_⟩
      simpa only [hmin_eq] using hdiff_sum n
    have hu_hm' : HmCylJ P lo hi k k u B := by
      rw [HmCylJ_iff_exists_weakDeriv hP hlo hlt k k hB]
      exact ⟨hu_int, g, hg_mem, hg_weak, hg_sum⟩
    have hun_hm : HmCylJ P lo hi k k (un n) (B + (1 / 2 : ℝ) ^ n) := by
      have heq : un n = fun q => u q + (un n q - u q) := by ext q; ring
      rw [heq]; exact HmCylJ_add hP hlo hlt k k hB (by positivity) hu_hm' hdiff_hm
    have hsum_le := (HmCylJ_iff_exists_weakDeriv hP hlo hlt k k (by positivity)).1 hun_hm
    obtain ⟨_, g', hg'_mem, hg'_weak, hg'_sum⟩ := hsum_le
    have hge_eq : ∀ i ≤ k, ∀ j ≤ k - i, g' i j =ᵐ[μ] dxyAux i j (un n) := fun i hi_k j hj =>
      weakDeriv_unique hP hlo hlt (hg'_mem i hi_k j (by rw [hmin_eq]; exact hj))
        (hun_mem_all n i hi_k j (by rw [hmin_eq]; exact hj)) fun ψ hψ => by
          have h1 := hg'_weak i hi_k j (by rw [hmin_eq]; exact hj) ψ hψ
          have h2 := ibp_dxyAux_cyl hP hlo hlt ((hun_cd n).of_le (by simp)) (fun q => hun_per n q.1 q.2) hψ (i := i) (j := j)
          have h3 : (-1 : ℝ) ^ (i + j) * ∫ q, g' i j q * ψ q ∂μ = (-1 : ℝ) ^ (i + j) * ∫ q, dxyAux i j (un n) q * ψ q ∂μ :=
            h1.symm.trans h2
          exact mul_left_cancel₀ (pow_ne_zero _ (by norm_num)) h3
    calc ∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (k - i + 1), ∫ q, dxyAux i j (un n) q ^ 2 ∂μ
        = ∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (k - i + 1), ∫ q, g' i j q ^ 2 ∂μ :=
          Finset.sum_congr rfl fun i hi_k => Finset.sum_congr rfl fun j hj =>
            integral_congr_ae (by
              filter_upwards [hge_eq i (Nat.le_of_lt_succ (Finset.mem_range.1 hi_k)) j
                (Nat.le_of_lt_succ (Finset.mem_range.1 hj))] with q hq; rw [hq])
      _ ≤ (B + (1 / 2 : ℝ) ^ n) ^ 2 := by simpa only [hmin_eq] using hg'_sum
  · -- Uniform `C⁰` bound `|un n q - u q| ≤ C_emb * (1 / 2) ^ n` via `contDiffOn_and_CmLe_of_Hm`!
    have hun_int : Integrable (un n) μ := by
      have h0 := (hun_mem_all n 0 (Nat.zero_le _) 0 (Nat.zero_le _)).integrable one_le_two
      have heq : dxyAux 0 0 (un n) = un n := funext fun q => dxyAux_zero_zero (un n) q
      rwa [heq] at h0
    have hres := hEmb P hP_ge (fun q => un n q - u q) ((1 / 2 : ℝ) ^ n) (by positivity)
      (fun x y => by rw [hun_per n x y, hu_per x y])
      ((hun_cd n).continuous.continuousOn.sub hu_cont)
      (hun_int.sub hu_int)
      (fun i j q => dxyAux i j (un n) q - g i j q)
      (fun i hi j hj => (hun_mem_all n i hi j (by rw [hmin_eq]; exact hj)).sub (hg_mem i hi j (by rw [hmin_eq]; exact hj)))
      (fun i hi j hj ψ hψ => hdiff_weak n i hi j hj ψ hψ)
      (hdiff_sum n)
    simpa [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs] using hres.2.1 0 (Nat.zero_le _) q hq

private lemma tendsto_finset_prod' {ι α : Type*} [DecidableEq ι] {l : Filter α}
    (s : Finset ι) {f : ι → α → ℝ} {L : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (L i))) :
    Tendsto (fun x => ∏ i ∈ s, f i x) l (𝓝 (∏ i ∈ s, L i)) := by
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert i s hi ih =>
    simp_rw [Finset.prod_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).mul (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

/-- **General Multilinear `H^k` Operator Bound (`multiKernOp_Hm_bound`, `k ≥ 7`, `s ≥ 1`):**
Lifts `multiKernOp_smooth_Hm_bound` from smooth `h` to any `ContinuousOn`, `2πN`-periodic
`h : Fin s → ℝ × ℝ → ℝ` with `HmCylJ (2πN) lo hi k k (h r) (B r)`. -/
theorem multiKernOp_Hm_bound {lo hi N₀ : ℝ} (hlo : 0 < lo) (hlt : lo < hi) (hN₀ : 0 < N₀)
    {p : ℝ → ℝ} (hp_cd : ContDiff ℝ ∞ p) (hp_zero : ∀ y, |y| ∉ Ioo lo hi → p y = 0)
    (k : ℕ) (hk : 7 ≤ k) :
    ∃ C_op R_op : ℝ, 0 < C_op ∧ 1 ≤ R_op ∧
      ∀ (N : ℝ), N₀ ≤ N →
      ∀ (s t : ℕ), 1 ≤ s →
      ∀ (K Φ : ℝ × ℝ → ℝ) (M_K M_far : ℝ),
        0 ≤ M_K → 0 ≤ M_far →
        Measurable K → Measurable Φ →
        (∀ u : ℝ × ℝ, |Φ u| ≤ M_K) →
        (∀ u : ℝ × ℝ, Φ (-u) = (-1 : ℝ) ^ (s + t) * Φ u) →
        (∀ {c : ℝ}, 0 < c → ∀ u : ℝ × ℝ, Φ (c • u) = Φ u) →
        (∀ z : ℝ × ℝ, 0 < rad z → rad z < bandRad lo → K z = (rad z)⁻¹ ^ (s + t + 1) * Φ z) →
        IntegrableOn K (((univ : Set ℝ) ×ˢ Icc (-(2 * hi)) (2 * hi)) ∩ {z | bandRad lo ≤ rad z}) volume →
        (∫ z in (((univ : Set ℝ) ×ˢ Icc (-(2 * hi)) (2 * hi)) ∩ {z | bandRad lo ≤ rad z}), |K z|) ≤ M_far →
        ∀ (h : Fin s → ℝ × ℝ → ℝ) (B : Fin s → ℝ),
          (∀ r, 0 ≤ B r) →
          (∀ r, ContinuousOn (h r) ((univ : Set ℝ) ×ˢ cylE lo hi)) →
          (∀ r x y, h r (x + 2 * π * N, y) = h r (x, y)) →
          (∀ r, HmCylJ (2 * π * N) lo hi k k (h r) (B r)) →
          ∀ (Z : ℝ × ℝ → ℝ) (δ : ℝ), 0 ≤ δ →
            ContDiff ℝ (k + 2 : ℕ) Z →
            (∀ x y : ℝ, Z (x + 2 * π * N, y) = Z (x, y)) →
            (∀ l ≤ k + 2, ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ l Z q‖ ≤ δ) →
            HmCylJ (2 * π * N) lo hi k k (multiKernOp hi K p h t Z)
              (C_op * (M_K + M_far) * R_op ^ (s + t) * (∏ r : Fin s, B r) * δ ^ t) := by
  obtain ⟨C_op, R_op, hC_op_pos, hR_op_ge, hSmooth⟩ :=
    multiKernOp_smooth_Hm_bound hlo hlt hN₀ hp_cd hp_zero k hk
  have hP₀ : 0 < 2 * π * N₀ := by positivity
  obtain ⟨C_sob, hC_sob_pos, hSob⟩ := norm_iteratedFDeriv_le_Hm_smooth hP₀ hlo hlt k (by omega)
  obtain ⟨Mp, hMp_nn, hMp⟩ := exists_bound_deriv_iterate hlo hlt hp_cd hp_zero 0
  refine ⟨C_op, R_op, hC_op_pos, hR_op_ge, ?_⟩
  intro N hN_ge s t hs_pos K Φ M_K M_far hMK hMfar hK_m hΦ_m hΦ_bd hΦ_par hΦ_hom hK_near
    hK_far_int hK_far_le h B hB_nn hh_cont hh_per hh_Hm Z δ hδ hZ_cd hZ_per hZ_bd
  have hN_pos : 0 < N := lt_of_lt_of_le hN₀ hN_ge
  have hP_pos : 0 < 2 * π * N := by positivity
  have hP_ge : 2 * π * N₀ ≤ 2 * π * N := by nlinarith [pi_pos]
  let μ := cylμ (2 * π * N) lo hi
  have : IsFiniteMeasure μ := isFiniteMeasure_cylμ hP_pos hlo hlt
  let S : Set (ℝ × ℝ) := (univ : Set ℝ) ×ˢ Icc (-(2 * hi)) (2 * hi)
  have hS_meas : MeasurableSet S := MeasurableSet.univ.prod measurableSet_Icc
  let r₀ : ℝ := bandRad lo
  have hr₀_pos : 0 < r₀ := bandRad_pos hlo
  have hr₀_lt1 : r₀ < 1 := bandRad_lt_one
  have hrad_m : Measurable rad :=
    Real.continuous_sqrt.measurable.comp ((measurable_fst.pow_const 2).add (measurable_snd.pow_const 2))
  -- Pick smooth `2πN`-periodic approximants `u r n` for each `r : Fin s`!
  have hex_u : ∀ r : Fin s, ∃ (C_r : ℝ) (un : ℕ → ℝ × ℝ → ℝ),
      0 < C_r ∧
      (∀ n, ContDiff ℝ ∞ (un n)) ∧
      (∀ n x y, un n (x + 2 * π * N, y) = un n (x, y)) ∧
      (∀ n, ∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (k - i + 1),
        ∫ q, dxyAux i j (un n) q ^ 2 ∂μ ≤ (B r + (1 / 2 : ℝ) ^ n) ^ 2) ∧
      (∀ n, ∀ q ∈ (univ : Set ℝ) ×ˢ cylE lo hi, |un n q - h r q| ≤ C_r * (1 / 2 : ℝ) ^ n) := fun r => by
    obtain ⟨C_r, hCr, un, h1, h2, h3, h4⟩ :=
      exists_smooth_Hm_approx_C0 hP₀ hP_ge hlo hlt k (by omega) (hB_nn r) (hh_per r) (hh_cont r) (hh_Hm r)
    exact ⟨C_r, un, hCr, h1, h2, h3, h4⟩
  choose C_r un hCr_pos hun_cd hun_per hun_Hm hun_c0 using hex_u
  -- Uniform `C^1` bound on `un r n` on `univ ×ˢ cylE lo hi` (from `hSob`)!
  have hun_c1 : ∀ r : Fin s, ∀ n : ℕ, ∀ l ≤ 1, ∀ q ∈ (univ : Set ℝ) ×ˢ cylE lo hi,
      ‖iteratedFDeriv ℝ l (un r n) q‖ ≤ C_sob * (B r + 1) := fun r n l hl q hq => by
    have h1 := hSob (2 * π * N) hP_ge (un r n) (hun_cd r n) (hun_per r n) l (by omega) q hq
    have hsr : √(∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (k - i + 1),
        ∫ q', dxyAux i j (un r n) q' ^ 2 ∂μ) ≤ B r + 1 := by
      have hpow : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have hsq : ∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (k - i + 1),
          ∫ q', dxyAux i j (un r n) q' ^ 2 ∂μ ≤ (B r + 1) ^ 2 :=
        (hun_Hm r n).trans (pow_le_pow_left₀ (by linarith [hB_nn r, pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) n])
          (by linarith) 2)
      have := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (by linarith [hB_nn r])] at this
    exact h1.trans (mul_le_mul_of_nonneg_left hsr hC_sob_pos.le)
  -- Uniform `C^1` difference bound on `un r n` on `rad z < r₀` (and hence also on `h r` by passing `n → ∞`!)
  have hun_diff_near : ∀ r : Fin s, ∀ n : ℕ, ∀ a z : ℝ × ℝ,
      a.2 ∈ cylE lo hi → a.2 - z.2 ∈ cylE lo hi → rad z < r₀ →
      |un r n a - un r n (a - z)| ≤ 2 * (C_sob * (B r + 1)) * rad z := by
    intro r n a z ha haz hz_lt
    have hseg : ∀ u ∈ segment ℝ (a - z) a, ‖fderiv ℝ (un r n) u‖ ≤ C_sob * (B r + 1) := fun u hu => by
      obtain ⟨α, β, hα, hβ, hab, rfl⟩ := hu
      have hu_eq : α • (a - z) + β • a = a - α • z := by
        ext
        · simp only [Prod.fst_sub, smul_eq_mul, Prod.fst_add, Prod.smul_fst]; linear_combination a.1 * hab
        · simp only [Prod.snd_sub, smul_eq_mul, Prod.snd_add, Prod.smul_snd]; linear_combination a.2 * hab
      have hu_mem : α • (a - z) + β • a ∈ (univ : Set ℝ) ×ˢ cylE lo hi := by
        rw [hu_eq]
        exact same_band_seg_mem hlo ha haz hz_lt hα (by linarith)
      simpa [norm_iteratedFDeriv_one] using hun_c1 r n 1 le_rfl (α • (a - z) + β • a) hu_mem
    have hmv := (convex_segment (a - z) a).norm_image_sub_le_of_norm_fderiv_le
      (fun u _ => (hun_cd r n).differentiable (by simp) u) hseg
      (left_mem_segment ℝ (a - z) a) (right_mem_segment ℝ (a - z) a)
    have hnorm_z : ‖a - (a - z)‖ ≤ rad z := by
      rw [sub_sub_cancel, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
      exact max_le (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg z.2]))
        (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg z.1]))
    have hmv' : |un r n a - un r n (a - z)| ≤ C_sob * (B r + 1) * ‖a - (a - z)‖ := by
      simpa [Real.norm_eq_abs] using hmv
    have h1 := hmv'.trans (mul_le_mul_of_nonneg_left hnorm_z (mul_nonneg hC_sob_pos.le (by linarith [hB_nn r])))
    have h2 : 0 ≤ C_sob * (B r + 1) * rad z := mul_nonneg (mul_nonneg hC_sob_pos.le (by linarith [hB_nn r])) (rad_nonneg z)
    linarith
  have hun_abs_le : ∀ r : Fin s, ∀ n : ℕ, ∀ q ∈ (univ : Set ℝ) ×ˢ cylE lo hi,
      |un r n q| ≤ C_sob * (B r + 1) := fun r n q hq => by
    simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hun_c1 r n 0 (Nat.zero_le 1) q hq
  -- Uniform dominating function on `S` (independent of `a ∈ univ ×ˢ cylE lo hi` and `n : ℕ`!)
  let P_U : ℝ := ∏ r : Fin s, (2 * C_sob * (B r + 1))
  have hPU_nn : 0 ≤ P_U := Finset.prod_nonneg fun r _ => mul_nonneg (mul_nonneg zero_le_two hC_sob_pos.le) (by linarith [hB_nn r])
  let C_n : ℝ := M_K * Mp * P_U * (2 * δ) ^ t
  let C_f : ℝ := Mp * P_U * (2 * δ) ^ t
  let dom : ℝ × ℝ → ℝ := fun z => if rad z < r₀ then C_n * (rad z)⁻¹ else C_f * |K z|
  have hdom_nn : ∀ z, 0 ≤ dom z := fun z => by dsimp only [dom]; split_ifs <;> positivity [rad_nonneg z]
  have hdom_int : IntegrableOn dom S volume := by
    have h1 : IntegrableOn (fun z => if rad z < r₀ then C_n * (rad z)⁻¹ else 0) S volume := by
      have hb := (integrable_inv_rad_ball hr₀_pos hr₀_lt1.le).1.const_mul C_n
      have heq : (fun z => if rad z < r₀ then C_n * (rad z)⁻¹ else 0) =
          fun z => C_n * (if rad z < r₀ then (rad z)⁻¹ else 0) := by ext z; split_ifs <;> ring
      rw [heq]; exact hb.integrableOn
    have h2 : IntegrableOn (fun z => if rad z < r₀ then 0 else C_f * |K z|) S volume := by
      have hsf : MeasurableSet {z : ℝ × ℝ | r₀ ≤ rad z} := measurableSet_le measurable_const hrad_m
      have h3 : IntegrableOn (fun z => C_f * |K z|) (S ∩ {z | r₀ ≤ rad z}) volume :=
        hK_far_int.norm.const_mul C_f
      rw [IntegrableOn, Set.inter_comm, ← Measure.restrict_restrict hsf] at h3
      refine ((integrable_indicator_iff hsf).2 h3).congr (Eventually.of_forall fun z => ?_)
      by_cases hz : rad z < r₀
      · simp only [Set.indicator_of_notMem (show z ∉ {z | r₀ ≤ rad z} from not_le.2 hz), hz, ↓reduceIte]
      · simp only [Set.indicator_of_mem (show z ∈ {z | r₀ ≤ rad z} from not_lt.1 hz), hz, ↓reduceIte]
    exact (h1.add h2).congr (Eventually.of_forall fun z => by dsimp only [dom]; by_cases hz : rad z < r₀ <;> simp [hz])
  -- Pointwise domination of the `n`-th integrand for every `a ∈ univ ×ˢ cylE lo hi` and `z : ℝ × ℝ`!
  have hpt_dom : ∀ n : ℕ, ∀ a : ℝ × ℝ, a.2 ∈ cylE lo hi → ∀ z : ℝ × ℝ,
      ‖K z * p (a.2 - z.2) * (∏ r : Fin s, (un r n a - un r n (a - z))) * (Z a - Z (a - z)) ^ t‖ ≤ dom z := by
    intro n a ha z
    dsimp only [dom]
    by_cases haz : a.2 - z.2 ∈ cylE lo hi
    · have hZ_d : |Z a - Z (a - z)| ≤ 2 * δ * min 1 (rad z) := by
        simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using norm_iteratedFDeriv_diff_le hδ hZ_cd hZ_bd z (Nat.zero_le _) a
      by_cases hz : rad z < r₀
      · simp only [hz, ↓reduceIte]
        by_cases hz0 : z = 0
        · subst hz0
          have h0_prod : ∏ r : Fin s, (un r n a - un r n (a - 0)) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ (⟨0, hs_pos⟩ : Fin s)) (by simp)
          rw [h0_prod, mul_zero, zero_mul, norm_zero]
          simp [rad]
        · have hr_pos : 0 < rad z := rad_pos hz0
          have hZ_lt : |Z a - Z (a - z)| ^ t ≤ (2 * δ) ^ t * rad z ^ t := by
            rw [← mul_pow]
            exact pow_le_pow_left₀ (abs_nonneg _) (hZ_d.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity))) t
          have hprod : ∏ r : Fin s, |un r n a - un r n (a - z)| ≤ P_U * rad z ^ s := by
            calc ∏ r : Fin s, |un r n a - un r n (a - z)|
                ≤ ∏ r : Fin s, (2 * C_sob * (B r + 1) * rad z) :=
                  prod_le_prod_nonneg (fun _ _ => abs_nonneg _) fun r _ => by
                    have h1 := hun_diff_near r n a z ha haz hz
                    linarith [show 2 * (C_sob * (B r + 1)) * rad z = 2 * C_sob * (B r + 1) * rad z by ring]
              _ = P_U * rad z ^ s := by
                  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          rw [hK_near z hr_pos hz, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul,
            abs_of_nonneg (pow_nonneg (inv_nonneg.2 hr_pos.le) _), Finset.abs_prod, abs_pow]
          have h1 := mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (hΦ_bd z)
            (pow_nonneg (inv_nonneg.2 hr_pos.le) (s + t + 1))) (hMp 0 le_rfl (a.2 - z.2)) (abs_nonneg (p (a.2 - z.2))) (by positivity))
            hprod (Finset.prod_nonneg fun _ _ => abs_nonneg _) (by positivity)) hZ_lt (pow_nonneg (abs_nonneg _) _) (by positivity)
          refine h1.trans_eq ?_
          have hpow_inv : (rad z)⁻¹ ^ (s + t + 1) * rad z ^ s * rad z ^ t = (rad z)⁻¹ := by
            rw [mul_assoc, ← pow_add, show s + t + 1 = (s - 1 + t) + 2 by omega, show s + t = (s - 1 + t) + 1 by omega]
            exact inv_rad_pow_mul hr_pos (s - 1 + t)
          calc _ = M_K * Mp * P_U * (2 * δ) ^ t * ((rad z)⁻¹ ^ (s + t + 1) * rad z ^ s * rad z ^ t) := by ring
            _ = C_n * (rad z)⁻¹ := by rw [hpow_inv]
      · simp only [hz, ↓reduceIte, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, Finset.abs_prod, abs_pow]
        have hZ_lt : |Z a - Z (a - z)| ^ t ≤ (2 * δ) ^ t :=
          pow_le_pow_left₀ (abs_nonneg _) (hZ_d.trans ((mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)).trans_eq (mul_one _))) t
        have hprod : ∏ r : Fin s, |un r n a - un r n (a - z)| ≤ P_U :=
          prod_le_prod_nonneg (fun _ _ => abs_nonneg _) fun r _ =>
            (abs_sub _ _).trans (by linarith [hun_abs_le r n a ⟨trivial, ha⟩, hun_abs_le r n (a - z) ⟨trivial, haz⟩])
        have h1 := mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (hMp 0 le_rfl (a.2 - z.2)) (abs_nonneg (K z)))
          hprod (Finset.prod_nonneg fun _ _ => abs_nonneg _) (by positivity)) hZ_lt (pow_nonneg (abs_nonneg _) _) (by positivity)
        exact h1.trans_eq (by dsimp only [C_f]; ring)
    · have hp0' : p (a.2 - z.2) = 0 := hp_zero _ fun hmem => haz (by
        rcases le_or_gt 0 (a.2 - z.2) with hnn | hneg
        · rw [abs_of_nonneg hnn] at hmem; exact Or.inr ⟨hmem.1.le, hmem.2.le⟩
        · rw [abs_of_neg hneg] at hmem; exact Or.inl ⟨by linarith [hmem.2], by linarith [hmem.1]⟩)
      rw [hp0', mul_zero, zero_mul, zero_mul, norm_zero]; exact hdom_nn z
  -- Pointwise convergence `multiKernOp hi K p (fun r => un r n) t Z a → multiKernOp hi K p h t Z a` for `a.2 ∈ cylE lo hi`!
  have htend_pt : ∀ a : ℝ × ℝ, a.2 ∈ cylE lo hi →
      Tendsto (fun n => multiKernOp hi K p (fun r => un r n) t Z a) atTop (𝓝 (multiKernOp hi K p h t Z a)) := by
    intro a ha
    refine tendsto_integral_of_dominated_convergence dom (fun n => ?_) hdom_int
      (fun n => Eventually.of_forall fun z => hpt_dom n a ha z) (Eventually.of_forall fun z => ?_)
    · have hm1 : Measurable (fun z : ℝ × ℝ => p (a.2 - z.2)) :=
        hp_cd.continuous.measurable.comp (measurable_const.sub measurable_snd)
      have hm2 : Measurable (fun z : ℝ × ℝ => ∏ r : Fin s, (un r n a - un r n (a - z))) :=
        Finset.measurable_prod _ fun r _ =>
          measurable_const.sub ((hun_cd r n).continuous.measurable.comp (measurable_const.sub measurable_id))
      have hm3 : Measurable (fun z : ℝ × ℝ => (Z a - Z (a - z)) ^ t) :=
        (measurable_const.sub (hZ_cd.continuous.measurable.comp (measurable_const.sub measurable_id))).pow_const t
      exact (((hK_m.mul hm1).mul hm2).mul hm3).aestronglyMeasurable
    · by_cases haz : a.2 - z.2 ∈ cylE lo hi
      · refine ((tendsto_const_nhds.mul ?_).mul tendsto_const_nhds)
        refine tendsto_finset_prod' _ fun r _ => ?_
        have ht_r : ∀ q ∈ (univ : Set ℝ) ×ˢ cylE lo hi, Tendsto (fun n => un r n q) atTop (𝓝 (h r q)) := fun q hq => by
          rw [Metric.tendsto_atTop]
          intro ε hε
          have h0 : Tendsto (fun n : ℕ => C_r r * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
            simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).const_mul (C_r r)
          obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.1 ((tendsto_order.1 h0).2 ε hε)
          exact ⟨N0, fun n hn => by rw [Real.dist_eq]; exact (hun_c0 r n q hq).trans_lt (hN0 n hn)⟩
        exact (ht_r a ⟨trivial, ha⟩).sub (ht_r (a - z) ⟨trivial, haz⟩)
      · have hp0' : p (a.2 - z.2) = 0 := hp_zero _ fun hmem => haz (by
          rcases le_or_gt 0 (a.2 - z.2) with hnn | hneg
          · rw [abs_of_nonneg hnn] at hmem; exact Or.inr ⟨hmem.1.le, hmem.2.le⟩
          · rw [abs_of_neg hneg] at hmem; exact Or.inl ⟨by linarith [hmem.2], by linarith [hmem.1]⟩)
        simp only [hp0', mul_zero, zero_mul]; exact tendsto_const_nhds
  -- Uniform bound `|multiKernOp ... (un · n) t Z a| ≤ ∫ z in S, dom z` → `L¹(μ)` convergence!
  let M_unif : ℝ := ∫ z in S, dom z
  have hOp_n_bd : ∀ n : ℕ, ∀ a : ℝ × ℝ, a.2 ∈ cylE lo hi →
      ‖multiKernOp hi K p (fun r => un r n) t Z a‖ ≤ M_unif := fun n a ha => by
    have hm1 : Measurable (fun z : ℝ × ℝ => p (a.2 - z.2)) :=
      hp_cd.continuous.measurable.comp (measurable_const.sub measurable_snd)
    have hm2 : Measurable (fun z : ℝ × ℝ => ∏ r : Fin s, (un r n a - un r n (a - z))) :=
      Finset.measurable_prod _ fun r _ =>
        measurable_const.sub ((hun_cd r n).continuous.measurable.comp (measurable_const.sub measurable_id))
    have hm3 : Measurable (fun z : ℝ × ℝ => (Z a - Z (a - z)) ^ t) :=
      (measurable_const.sub (hZ_cd.continuous.measurable.comp (measurable_const.sub measurable_id))).pow_const t
    have hint_a := hdom_int.mono' (((hK_m.mul hm1).mul hm2).mul hm3).aestronglyMeasurable (Eventually.of_forall (hpt_dom n a ha))
    exact (MeasureTheory.norm_integral_le_integral_norm _).trans (integral_mono hint_a.norm hdom_int (hpt_dom n a ha))
  have hOp_n_hm : ∀ n : ℕ, HmCylJ (2 * π * N) lo hi k k (multiKernOp hi K p (fun r => un r n) t Z)
      (C_op * (M_K + M_far) * R_op ^ (s + t) * (∏ r : Fin s, (B r + (1 / 2 : ℝ) ^ n)) * δ ^ t) := fun n =>
    hSmooth N hN_ge s t hs_pos K Φ M_K M_far hMK hMfar hK_m hΦ_m hΦ_bd hΦ_par hΦ_hom hK_near
      hK_far_int hK_far_le (fun r => un r n) (fun r => B r + (1 / 2 : ℝ) ^ n)
      (fun r => add_nonneg (hB_nn r) (by positivity)) (fun r => hun_cd r n) (fun r => hun_per r n) (fun r => hun_Hm r n)
      Z δ hδ hZ_cd hZ_per hZ_bd
  have hOp_n_am : ∀ n : ℕ, AEStronglyMeasurable (multiKernOp hi K p (fun r => un r n) t Z) μ := fun n =>
    ((hOp_n_hm n).memLp_two hP_pos hlo hlt (by
      exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hC_op_pos.le (add_nonneg hMK hMfar)) (by positivity))
        (Finset.prod_nonneg fun r _ => add_nonneg (hB_nn r) (by positivity))) (pow_nonneg hδ t))).1.aestronglyMeasurable
  have hOp_am : AEStronglyMeasurable (multiKernOp hi K p h t Z) μ :=
    aestronglyMeasurable_of_tendsto_ae atTop hOp_n_am (by
      dsimp only [μ]; rw [cylμ_eq_restrict]
      filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (cylE_measurableSet lo hi))] with a ha
      exact htend_pt a ha.2)
  have hOp_bd : ∀ a : ℝ × ℝ, a.2 ∈ cylE lo hi → ‖multiKernOp hi K p h t Z a‖ ≤ M_unif := fun a ha =>
    le_of_tendsto (htend_pt a ha).norm (Eventually.of_forall fun n => hOp_n_bd n a ha)
  have htend_L1 : Tendsto (fun n => ∫ a, |multiKernOp hi K p (fun r => un r n) t Z a - multiKernOp hi K p h t Z a| ∂μ)
      atTop (𝓝 0) := by
    have h0_int : ∫ _ : ℝ × ℝ, (0 : ℝ) ∂μ = 0 := integral_zero _ _
    rw [← h0_int]
    refine tendsto_integral_of_dominated_convergence (fun _ => 2 * M_unif)
      (fun n => ((hOp_n_am n).sub hOp_am).norm) (integrable_const _) (fun n => ?_) ?_
    · dsimp only [μ]; rw [cylμ_eq_restrict]
      filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (cylE_measurableSet lo hi))] with a ha
      rw [Real.norm_eq_abs, abs_abs]
      calc |multiKernOp hi K p (fun r => un r n) t Z a - multiKernOp hi K p h t Z a|
          = ‖multiKernOp hi K p (fun r => un r n) t Z a - multiKernOp hi K p h t Z a‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖multiKernOp hi K p (fun r => un r n) t Z a‖ + ‖multiKernOp hi K p h t Z a‖ := norm_sub_le _ _
        _ ≤ M_unif + M_unif := add_le_add (hOp_n_bd n a ha.2) (hOp_bd a ha.2)
        _ = 2 * M_unif := by ring
    · dsimp only [μ]; rw [cylμ_eq_restrict]
      filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (cylE_measurableSet lo hi))] with a ha
      have ht := ((htend_pt a ha.2).sub (tendsto_const_nhds (x := multiKernOp hi K p h t Z a))).abs
      simpa [sub_self] using ht
  -- Conclude via `HmCylJ_of_forall_add_pos` + `HmCylJ_of_tendsto_L1`!
  let A_target : ℝ := C_op * (M_K + M_far) * R_op ^ (s + t) * (∏ r : Fin s, B r) * δ ^ t
  have hAt_nn : 0 ≤ A_target := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hC_op_pos.le (add_nonneg hMK hMfar))
    (by positivity)) (Finset.prod_nonneg fun r _ => hB_nn r)) (pow_nonneg hδ t)
  refine HmCylJ_of_forall_add_pos hAt_nn fun ε hε => ?_
  have hprod_tend : Tendsto (fun n : ℕ =>
      C_op * (M_K + M_far) * R_op ^ (s + t) * (∏ r : Fin s, (B r + (1 / 2 : ℝ) ^ n)) * δ ^ t) atTop (𝓝 A_target) := by
    have h1 : Tendsto (fun n : ℕ => ∏ r : Fin s, (B r + (1 / 2 : ℝ) ^ n)) atTop (𝓝 (∏ r : Fin s, B r)) := by
      refine tendsto_finset_prod' Finset.univ fun r _ => ?_
      simpa [add_zero] using tendsto_const_nhds.add
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1))
    exact (h1.const_mul _).mul_const _
  obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.1 ((tendsto_order.1 hprod_tend).2 (A_target + ε) (by linarith))
  refine HmCylJ_of_tendsto_L1 hP_pos hlo hlt k k (A := A_target + ε)
    (fn := fun n => multiKernOp hi K p (fun r => un r (n + N0)) t Z)
    (integrable_const M_unif |>.mono' hOp_am (by
      rw [cylμ_eq_restrict]
      filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (cylE_measurableSet lo hi))] with a ha
      exact hOp_bd a ha.2))
    (htend_L1.comp (tendsto_add_atTop_nat N0))
    (fun n => HmCylJ_mono_A (by
      exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hC_op_pos.le (add_nonneg hMK hMfar)) (by positivity))
        (Finset.prod_nonneg fun r _ => add_nonneg (hB_nn r) (by positivity))) (pow_nonneg hδ t))
      (hN0 (n + N0) (Nat.le_add_left N0 n)).le (hOp_n_hm (n + N0)))

/-! ### 4. Polarized Velocity Series, `O(ε²)` Taylor Identification, and `H^k` Estimates (`k ≥ 7`) -/

/-- Full horizontal cut-off velocity series `∑' n, velTerm1 (ϱ(·/d)) p Z n a`. -/
def vel1Cut (ϱ : GevreyBump) (d hi : ℝ) (p : ℝ → ℝ) (Z : ℝ × ℝ → ℝ) (a : ℝ × ℝ) : ℝ :=
  ∑' n : ℕ, SmoothVel.velTerm1 hi (fun u => ϱ.toFun (u / d)) p Z n a

/-- Full vertical cut-off velocity series `∑' n, velTerm2 (ϱ(·/d)) (d⁻¹ ϱ'(·/d)) p Z n a`. -/
def vel2Cut (ϱ : GevreyBump) (d hi : ℝ) (p : ℝ → ℝ) (Z : ℝ × ℝ → ℝ) (a : ℝ × ℝ) : ℝ :=
  ∑' n : ℕ, SmoothVel.velTerm2 hi (fun u => ϱ.toFun (u / d))
    (fun u => d⁻¹ * deriv ϱ.toFun (u / d)) p Z n a

/-- Formal linearization of `vel1Cut` at `Z` in direction `f`. -/
def vel1LinCut (ϱ : GevreyBump) (d hi : ℝ) (p : ℝ → ℝ) (Z f : ℝ × ℝ → ℝ) (a : ℝ × ℝ) : ℝ :=
  ∑' n : ℕ, ((n + 1 : ℝ) * (2 * π)⁻¹) *
    multiKernOp hi (fun z => ϱ.toFun (z.1 / d) * K1 (n + 1) z) p (fun _ : Fin 1 => f) n Z a

/-- Formal linearization of `vel2Cut` at `Z` in direction `f`. -/
def vel2LinCut (ϱ : GevreyBump) (d hi : ℝ) (p : ℝ → ℝ) (Z f : ℝ × ℝ → ℝ) (a : ℝ × ℝ) : ℝ :=
  ∑' n : ℕ, (-(2 * π)⁻¹) *
    multiKernOp hi (fun z => (d⁻¹ * deriv ϱ.toFun (z.1 / d)) * K1 n z + ϱ.toFun (z.1 / d) * K2 n z)
      p (fun _ : Fin 1 => f) n Z a

private lemma pow_sub_pow_eq_mul_sum (u v : ℝ) :
    ∀ k : ℕ, u ^ k - v ^ k = (u - v) * ∑ j ∈ Finset.range k, u ^ j * v ^ (k - 1 - j)
  | 0 => by simp
  | k + 1 => by
    rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one, mul_add]
    have hprev : (u - v) * ∑ j ∈ Finset.range k, u ^ j * v ^ (k - j) =
        v * ((u - v) * ∑ j ∈ Finset.range k, u ^ j * v ^ (k - 1 - j)) := by
      symm
      rw [mul_left_comm, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun j hj => ?_
      have hj' : j < k := Finset.mem_range.1 hj
      rw [show k - j = (k - 1 - j) + 1 by omega, pow_succ]; ring
    rw [hprev, ← pow_sub_pow_eq_mul_sum u v k]; ring

private lemma abs_pow_sub_pow_le (u h : ℝ) (k : ℕ) :
    |(u + h) ^ k - u ^ k| ≤ (k : ℝ) * |h| * (|u| + |h|) ^ (k - 1) := by
  cases k with
  | zero => simp
  | succ k =>
    rw [pow_sub_pow_eq_mul_sum (u + h) u (k + 1), add_sub_cancel_left, abs_mul, Nat.add_sub_cancel]
    have hsum : |∑ j ∈ Finset.range (k + 1), (u + h) ^ j * u ^ (k - j)| ≤
        ((k + 1 : ℕ) : ℝ) * (|u| + |h|) ^ k := by
      calc |∑ j ∈ Finset.range (k + 1), (u + h) ^ j * u ^ (k - j)|
          ≤ ∑ j ∈ Finset.range (k + 1), |(u + h) ^ j * u ^ (k - j)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j ∈ Finset.range (k + 1), (|u| + |h|) ^ k := Finset.sum_le_sum fun j hj => by
            have hj' : j ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
            rw [abs_mul, abs_pow, abs_pow]
            calc |u + h| ^ j * |u| ^ (k - j)
                ≤ (|u| + |h|) ^ j * (|u| + |h|) ^ (k - j) :=
                  mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (abs_add_le u h) j)
                    (pow_le_pow_left₀ (abs_nonneg _) (le_add_of_nonneg_right (abs_nonneg h)) _)
                    (by positivity) (by positivity)
              _ = (|u| + |h|) ^ k := by rw [← pow_add, Nat.add_sub_of_le hj']
        _ = ((k + 1 : ℕ) : ℝ) * (|u| + |h|) ^ k := by simp
    calc |h| * |∑ j ∈ Finset.range (k + 1), (u + h) ^ j * u ^ (k - j)|
        ≤ |h| * (((k + 1 : ℕ) : ℝ) * (|u| + |h|) ^ k) := mul_le_mul_of_nonneg_left hsum (abs_nonneg h)
      _ = ((k + 1 : ℕ) : ℝ) * |h| * (|u| + |h|) ^ k := by ring

private lemma pow_sub_pow_sub_lin_bound (u h : ℝ) (n : ℕ) :
    |(u + h) ^ (n + 1) - u ^ (n + 1) - ((n : ℝ) + 1) * h * u ^ n| ≤
      ((n : ℝ) + 1) * (n : ℝ) * h ^ 2 * (|u| + |h|) ^ (n - 1) := by
  cases n with
  | zero => simp
  | succ m =>
    have hdiff : (u + h) ^ (m + 2) - u ^ (m + 2) - ((m + 1 : ℕ) + 1 : ℝ) * h * u ^ (m + 1) =
        h * ∑ j ∈ Finset.range (m + 2), ((u + h) ^ j - u ^ j) * u ^ (m + 1 - j) := by
      rw [pow_sub_pow_eq_mul_sum (u + h) u (m + 2), add_sub_cancel_left, show m + 2 - 1 = m + 1 by omega]
      have hlin : ((m + 1 : ℕ) + 1 : ℝ) * h * u ^ (m + 1) =
          h * ∑ j ∈ Finset.range (m + 2), u ^ j * u ^ (m + 1 - j) := by
        have hterm : ∀ j ∈ Finset.range (m + 2), u ^ j * u ^ (m + 1 - j) = u ^ (m + 1) := fun j hj => by
          rw [← pow_add, Nat.add_sub_of_le (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
      rw [hlin, ← mul_sub, ← Finset.sum_sub_distrib]
      congr 1; refine Finset.sum_congr rfl fun j _ => by ring
    rw [hdiff, abs_mul, Nat.add_sub_cancel]
    have hsum : |∑ j ∈ Finset.range (m + 2), ((u + h) ^ j - u ^ j) * u ^ (m + 1 - j)| ≤
        (((m + 1 : ℕ) : ℝ) + 1) * ((m + 1 : ℕ) : ℝ) * |h| * (|u| + |h|) ^ m := by
      calc |∑ j ∈ Finset.range (m + 2), ((u + h) ^ j - u ^ j) * u ^ (m + 1 - j)|
          ≤ ∑ j ∈ Finset.range (m + 2), |((u + h) ^ j - u ^ j) * u ^ (m + 1 - j)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j ∈ Finset.range (m + 2), ((m + 1 : ℕ) : ℝ) * |h| * (|u| + |h|) ^ m := by
            refine Finset.sum_le_sum fun j hj => ?_
            have hj_le : j ≤ m + 1 := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
            rcases Nat.eq_zero_or_pos j with rfl | hj_pos
            · simp; positivity
            · rw [abs_mul, abs_pow]
              have h1 := abs_pow_sub_pow_le u h j
              have h2 : |u| ^ (m + 1 - j) ≤ (|u| + |h|) ^ (m + 1 - j) :=
                pow_le_pow_left₀ (abs_nonneg _) (le_add_of_nonneg_right (abs_nonneg h)) _
              calc |(u + h) ^ j - u ^ j| * |u| ^ (m + 1 - j)
                  ≤ ((j : ℝ) * |h| * (|u| + |h|) ^ (j - 1)) * (|u| + |h|) ^ (m + 1 - j) :=
                    mul_le_mul h1 h2 (by positivity) (by positivity)
                _ = (j : ℝ) * |h| * (|u| + |h|) ^ m := by
                    rw [mul_assoc, ← pow_add, show (j - 1) + (m + 1 - j) = m by omega]
                _ ≤ ((m + 1 : ℕ) : ℝ) * |h| * (|u| + |h|) ^ m := by
                    have hjm : (j : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast hj_le
                    gcongr
        _ = (((m + 1 : ℕ) : ℝ) + 1) * ((m + 1 : ℕ) : ℝ) * |h| * (|u| + |h|) ^ m := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
    calc |h| * |∑ j ∈ Finset.range (m + 2), ((u + h) ^ j - u ^ j) * u ^ (m + 1 - j)|
        ≤ |h| * ((((m + 1 : ℕ) : ℝ) + 1) * ((m + 1 : ℕ) : ℝ) * |h| * (|u| + |h|) ^ m) :=
          mul_le_mul_of_nonneg_left hsum (abs_nonneg h)
      _ = (((m + 1 : ℕ) : ℝ) + 1) * ((m + 1 : ℕ) : ℝ) * h ^ 2 * (|u| + |h|) ^ m := by
          rw [show |h| * ((((m + 1 : ℕ) : ℝ) + 1) * ((m + 1 : ℕ) : ℝ) * |h| * (|u| + |h|) ^ m) =
            (((m + 1 : ℕ) : ℝ) + 1) * ((m + 1 : ℕ) : ℝ) * (|h| * |h|) * (|u| + |h|) ^ m by ring,
            ← sq, sq_abs]

private lemma pow_sub_pow_expand (z x y : ℝ) (n : ℕ) :
    (z + x) ^ (n + 1) - (z + y) ^ (n + 1) =
      ∑ a ∈ Finset.range (n + 1), ∑ p ∈ Finset.range (a + 1), ∑ q ∈ Finset.range (n - a + 1),
        ((a.choose p * (n - a).choose q : ℕ) : ℝ) * ((x - y) * x ^ p * y ^ q * z ^ (n - p - q)) := by
  rw [pow_sub_pow_eq_mul_sum (z + x) (z + y) (n + 1), show (z + x) - (z + y) = x - y by ring,
    Nat.add_sub_cancel, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have ha_le : a ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 ha)
  rw [add_comm z x, add_pow, add_comm z y, add_pow, Finset.sum_mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hp_le : p ≤ a := Nat.lt_succ_iff.1 (Finset.mem_range.1 hp)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun q hq => ?_
  have hq_le : q ≤ n - a := Nat.lt_succ_iff.1 (Finset.mem_range.1 hq)
  have hexp : (a - p) + (n - a - q) = n - p - q := by omega
  push_cast
  calc (x - y) * (x ^ p * z ^ (a - p) * (a.choose p : ℝ) * (y ^ q * z ^ (n - a - q) * ((n - a).choose q : ℝ)))
      = ((a.choose p : ℝ) * ((n - a).choose q : ℝ)) * ((x - y) * x ^ p * y ^ q * (z ^ (a - p) * z ^ (n - a - q))) := by ring
    _ = ((a.choose p : ℝ) * ((n - a).choose q : ℝ)) * ((x - y) * x ^ p * y ^ q * z ^ (n - p - q)) := by
        rw [← pow_add, hexp]

private lemma pow_sub_pow_quad_expand (z x y : ℝ) (n : ℕ) :
    ((z + x) ^ (n + 1) - z ^ (n + 1) - ((n : ℝ) + 1) * x * z ^ n) -
      ((z + y) ^ (n + 1) - z ^ (n + 1) - ((n : ℝ) + 1) * y * z ^ n) =
      ∑ a ∈ Finset.range (n + 1), ∑ p ∈ Finset.range (a + 1), ∑ q ∈ Finset.range (n - a + 1),
        if p + q = 0 then 0 else
          ((a.choose p * (n - a).choose q : ℕ) : ℝ) * ((x - y) * x ^ p * y ^ q * z ^ (n - p - q)) := by
  have hlin : ((z + x) ^ (n + 1) - z ^ (n + 1) - ((n : ℝ) + 1) * x * z ^ n) -
      ((z + y) ^ (n + 1) - z ^ (n + 1) - ((n : ℝ) + 1) * y * z ^ n) =
      ((z + x) ^ (n + 1) - (z + y) ^ (n + 1)) - ((n : ℝ) + 1) * ((x - y) * z ^ n) := by ring
  rw [hlin, pow_sub_pow_expand]
  have hsub : ((n : ℝ) + 1) * ((x - y) * z ^ n) =
      ∑ a ∈ Finset.range (n + 1), ∑ p ∈ Finset.range (a + 1), ∑ q ∈ Finset.range (n - a + 1),
        if p + q = 0 then
          ((a.choose p * (n - a).choose q : ℕ) : ℝ) * ((x - y) * x ^ p * y ^ q * z ^ (n - p - q))
        else 0 := by
    have hinner : ∀ a ∈ Finset.range (n + 1),
        ∑ p ∈ Finset.range (a + 1), ∑ q ∈ Finset.range (n - a + 1),
          (if p + q = 0 then
            ((a.choose p * (n - a).choose q : ℕ) : ℝ) * ((x - y) * x ^ p * y ^ q * z ^ (n - p - q))
          else 0) = (x - y) * z ^ n := fun a _ => by
      rw [Finset.sum_eq_single 0]
      · rw [Finset.sum_eq_single 0]
        · simp
        · intro q _ hq0; simp [hq0]
        · intro h0; exact absurd (Finset.mem_range.2 (Nat.succ_pos _)) h0
      · intro p _ hp0
        refine Finset.sum_eq_zero fun q _ => ?_
        exact ite_eq_right_iff.2 fun h => absurd (by omega : p = 0) hp0
      · intro h0; exact absurd (Finset.mem_range.2 (Nat.succ_pos _)) h0
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
  rw [hsub, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  split_ifs <;> ring

private lemma sum_choose_choose_eq (η δ : ℝ) (n : ℕ) :
    ∑ a ∈ Finset.range (n + 1), ∑ p ∈ Finset.range (a + 1), ∑ q ∈ Finset.range (n - a + 1),
      ((a.choose p * (n - a).choose q : ℕ) : ℝ) * η ^ (p + q) * δ ^ (n - p - q) =
      ((n : ℝ) + 1) * (η + δ) ^ n := by
  have hinner : ∀ a ∈ Finset.range (n + 1),
      ∑ p ∈ Finset.range (a + 1), ∑ q ∈ Finset.range (n - a + 1),
        ((a.choose p * (n - a).choose q : ℕ) : ℝ) * η ^ (p + q) * δ ^ (n - p - q) =
        (η + δ) ^ n := fun a ha => by
    have ha_le : a ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 ha)
    have hprod : (η + δ) ^ a * (η + δ) ^ (n - a) = (η + δ) ^ n := by
      rw [← pow_add, Nat.add_sub_of_le ha_le]
    rw [← hprod, add_pow, add_pow, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun q hq => ?_
    have hp_le : p ≤ a := Nat.lt_succ_iff.1 (Finset.mem_range.1 hp)
    have hq_le : q ≤ n - a := Nat.lt_succ_iff.1 (Finset.mem_range.1 hq)
    have hexp : (a - p) + (n - a - q) = n - p - q := by omega
    push_cast
    rw [pow_add, ← hexp, pow_add]; ring
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring

private lemma sum_choose_choose_quad_le {η δ : ℝ} (hη : 0 ≤ η) (hδ : 0 ≤ δ) (n : ℕ) :
    ∑ a ∈ Finset.range (n + 1), ∑ p ∈ Finset.range (a + 1), ∑ q ∈ Finset.range (n - a + 1),
      (if p + q = 0 then (0 : ℝ) else
        ((a.choose p * (n - a).choose q : ℕ) : ℝ) * η ^ (p + q) * δ ^ (n - p - q)) ≤
      ((n : ℝ) + 1) * (n : ℝ) * η * (η + δ) ^ (n - 1) := by
  have hsub : ∑ a ∈ Finset.range (n + 1), ∑ p ∈ Finset.range (a + 1), ∑ q ∈ Finset.range (n - a + 1),
      (if p + q = 0 then (0 : ℝ) else
        ((a.choose p * (n - a).choose q : ℕ) : ℝ) * η ^ (p + q) * δ ^ (n - p - q)) =
      ((n : ℝ) + 1) * ((η + δ) ^ n - δ ^ n) := by
    have h0 : ((n : ℝ) + 1) * δ ^ n =
        ∑ a ∈ Finset.range (n + 1), ∑ p ∈ Finset.range (a + 1), ∑ q ∈ Finset.range (n - a + 1),
          (if p + q = 0 then
            ((a.choose p * (n - a).choose q : ℕ) : ℝ) * η ^ (p + q) * δ ^ (n - p - q)
          else 0) := by
      have hin : ∀ a ∈ Finset.range (n + 1),
          ∑ p ∈ Finset.range (a + 1), ∑ q ∈ Finset.range (n - a + 1),
            (if p + q = 0 then
              ((a.choose p * (n - a).choose q : ℕ) : ℝ) * η ^ (p + q) * δ ^ (n - p - q)
            else 0) = δ ^ n := fun a _ => by
        rw [Finset.sum_eq_single 0]
        · rw [Finset.sum_eq_single 0]
          · simp
          · intro q _ hq0; simp [hq0]
          · intro h0'; exact absurd (Finset.mem_range.2 (Nat.succ_pos _)) h0'
        · intro p _ hp0
          refine Finset.sum_eq_zero fun q _ => ?_
          exact ite_eq_right_iff.2 fun h => absurd (by omega : p = 0) hp0
        · intro h0'; exact absurd (Finset.mem_range.2 (Nat.succ_pos _)) h0'
      rw [Finset.sum_congr rfl hin, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
    have heq := congrArg (fun t => t - ((n : ℝ) + 1) * δ ^ n) (sum_choose_choose_eq η δ n)
    rw [h0, ← Finset.sum_sub_distrib] at heq
    rw [show ((n : ℝ) + 1) * ((η + δ) ^ n - δ ^ n) = ((n : ℝ) + 1) * (η + δ) ^ n - ((n : ℝ) + 1) * δ ^ n by ring, h0, ← heq]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    split_ifs <;> ring
  rw [hsub]
  have hdiff : (η + δ) ^ n - δ ^ n ≤ (n : ℝ) * η * (η + δ) ^ (n - 1) := by
    have h1 := abs_pow_sub_pow_le δ η n
    rw [add_comm δ η, abs_of_nonneg hη, abs_of_nonneg hδ, add_comm δ η] at h1
    exact (le_abs_self _).trans h1
  calc ((n : ℝ) + 1) * ((η + δ) ^ n - δ ^ n)
      ≤ ((n : ℝ) + 1) * ((n : ℝ) * η * (η + δ) ^ (n - 1)) := mul_le_mul_of_nonneg_left hdiff (by positivity)
    _ = ((n : ℝ) + 1) * (n : ℝ) * η * (η + δ) ^ (n - 1) := by ring

private lemma hasDerivAt_of_taylor_sq {g : ℝ → ℝ} {L C : ℝ} (_hC : 0 ≤ C)
    (h : ∀ ε : ℝ, |ε| ≤ 1 → |g ε - g 0 - ε * L| ≤ C * ε ^ 2) :
    HasDerivAt g L 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero, ← tendsto_sub_nhds_zero_iff]
  have ht0 : Tendsto (fun ε : ℝ => C * |ε|) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    have h1 : Tendsto (fun ε : ℝ => |ε|) (𝓝[≠] (0 : ℝ)) (𝓝 |0|) :=
      (continuous_abs.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    simpa [abs_zero, mul_zero] using (tendsto_const_nhds (x := C)).mul h1
  refine squeeze_zero_norm' (a := fun ε => C * |ε|) ?_ ht0
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one), self_mem_nhdsWithin] with ε hε hε0
  have hε1 : |ε| ≤ 1 := (mem_ball_zero_iff.1 hε).le
  have hε_ne : ε ≠ 0 := hε0
  rw [Real.norm_eq_abs, smul_eq_mul, zero_add]
  have heq : ε⁻¹ * (g ε - g 0) - L = ε⁻¹ * (g ε - g 0 - ε * L) := by field_simp
  rw [heq, abs_mul, abs_inv]
  calc |ε|⁻¹ * |g ε - g 0 - ε * L|
      ≤ |ε|⁻¹ * (C * ε ^ 2) := mul_le_mul_of_nonneg_left (h ε hε1) (inv_nonneg.2 (abs_nonneg _))
    _ = C * |ε| := by
        have hpos : |ε| ≠ 0 := abs_ne_zero.2 hε_ne
        rw [← sq_abs, sq]; field_simp

private lemma nat_cubed_mul_inv16_le (n : ℕ) :
    ((n : ℝ) + 1) ^ 3 * (1 / 16 : ℝ) ^ n ≤ 8 * (1 / 2 : ℝ) ^ n := by
  have h1 : (n : ℝ) + 1 ≤ 2 * (2 : ℝ) ^ n := by
    have := nat_le_two_pow n
    have hge : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
    linarith
  have hcube : ((n : ℝ) + 1) ^ 3 ≤ 8 * (8 : ℝ) ^ n := by
    calc ((n : ℝ) + 1) ^ 3 ≤ (2 * (2 : ℝ) ^ n) ^ 3 := pow_le_pow_left₀ (by positivity) h1 3
      _ = 8 * ((2 : ℝ) ^ 3) ^ n := by rw [mul_pow, ← pow_mul, mul_comm n 3, pow_mul]; norm_num
      _ = 8 * (8 : ℝ) ^ n := by norm_num
  calc ((n : ℝ) + 1) ^ 3 * (1 / 16 : ℝ) ^ n
      ≤ (8 * (8 : ℝ) ^ n) * (1 / 16 : ℝ) ^ n := mul_le_mul_of_nonneg_right hcube (by positivity)
    _ = 8 * (8 * (1 / 16 : ℝ)) ^ n := by rw [mul_assoc, ← mul_pow]
    _ = 8 * (1 / 2 : ℝ) ^ n := by norm_num

private lemma summable_nat_cubed_inv16 :
    Summable (fun n : ℕ => ((n : ℝ) + 1) ^ 3 * (1 / 16 : ℝ) ^ n) :=
  Summable.of_nonneg_of_le (fun _ => by positivity) nat_cubed_mul_inv16_le
    (summable_geometric_two.mul_left 8)

private lemma nat_succ_mul_inv4_le (n : ℕ) :
    ((n : ℝ) + 1) * (1 / 4 : ℝ) ^ n ≤ 2 * (1 / 2 : ℝ) ^ n := by
  have h1 : (n : ℝ) + 1 ≤ 2 * (2 : ℝ) ^ n := by
    have := nat_le_two_pow n; have : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num); linarith
  calc ((n : ℝ) + 1) * (1 / 4 : ℝ) ^ n
      ≤ (2 * (2 : ℝ) ^ n) * (1 / 4 : ℝ) ^ n := mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = 2 * (2 * (1 / 4 : ℝ)) ^ n := by rw [mul_assoc, ← mul_pow]
    _ = 2 * (1 / 2 : ℝ) ^ n := by norm_num

private lemma rad_pow_min_le_env {n : ℕ} {z : ℝ × ℝ} (hne : z ≠ 0) :
    (rad z)⁻¹ ^ (n + 2) * (min 1 (rad z)) ^ (n + 1) ≤
      (if rad z ≤ 1 then (rad z)⁻¹ else if |z.1| ≤ 1 then 1 else (|z.1| ^ 2)⁻¹) := by
  have hr_pos : 0 < rad z := rad_pos hne
  by_cases hr1 : rad z ≤ 1
  · simp only [hr1, ↓reduceIte, min_eq_right hr1]
    rw [pow_succ', mul_assoc, ← mul_pow, inv_mul_cancel₀ hr_pos.ne', one_pow, mul_one]
  · push Not at hr1
    simp only [not_le.2 hr1, ↓reduceIte, min_eq_left hr1.le, one_pow, mul_one]
    by_cases hz1 : |z.1| ≤ 1
    · simp only [hz1, ↓reduceIte]
      exact pow_le_one₀ (inv_nonneg.2 hr_pos.le) (inv_le_one_of_one_le₀ hr1.le)
    · push Not at hz1
      simp only [not_le.2 hz1, ↓reduceIte]
      have hge_z1 : |z.1| ≤ rad z := by
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg z.2])
      calc (rad z)⁻¹ ^ (n + 2)
          ≤ (rad z)⁻¹ ^ 2 := by
            rw [inv_pow, inv_pow]
            exact inv_anti₀ (pow_pos hr_pos 2) (pow_le_pow_right₀ hr1.le (by omega))
        _ ≤ (|z.1| ^ 2)⁻¹ := by
            rw [inv_pow]
            exact inv_anti₀ (pow_pos (by linarith) 2) (pow_le_pow_left₀ (by linarith) hge_z1 2)

private lemma vel1LinCut_cauchy_inv (ϱ : GevreyBump) {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi)
    {p : ℝ → ℝ} (hp_cd : ContDiff ℝ ∞ p) (hp_zero : ∀ y, |y| ∉ Ioo lo hi → p y = 0) :
    ∃ C : ℝ, 0 < C ∧
      ∀ d₁ d₂ : ℝ, 4 * (hi + 1) ≤ d₁ → d₁ ≤ d₂ →
      ∀ (Z f : ℝ × ℝ → ℝ) (δ η : ℝ), 0 ≤ δ → 0 ≤ η → δ + η ≤ 1 / 8 →
        ContDiff ℝ (2 : ℕ) Z → (∀ j ≤ 2, ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ j Z q‖ ≤ δ) →
        ContDiff ℝ (2 : ℕ) f → (∀ j ≤ 2, ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ j f q‖ ≤ η) →
        ∀ a : ℝ × ℝ, |a.2| ≤ hi →
          |vel1LinCut ϱ d₁ hi p Z f a - vel1LinCut ϱ d₂ hi p Z f a| ≤ C * η / d₁ := by
  have hhi_pos : 0 < hi := hlo.trans hlt
  obtain ⟨Mp, hMp_nn, hMp⟩ := exists_bound_deriv_iterate hlo hlt hp_cd hp_zero 0
  have hp_bd : ∀ y : ℝ, |p y| ≤ Mp := fun y => by simpa using hMp 0 le_rfl y
  let R : ℝ := max 1 (2 * hi)
  have hR_ge1 : 1 ≤ R := le_max_left _ _
  let S : Set (ℝ × ℝ) := (univ : Set ℝ) ×ˢ Icc (-(2 * hi)) (2 * hi)
  let C_out : ℝ := (2 * π)⁻¹ * (Mp + 1) * (24 * hi) * 16
  have hCout_pos : 0 < C_out := by dsimp only [C_out]; positivity
  refine ⟨C_out, hCout_pos, ?_⟩
  intro d₁ d₂ hd₁ hd12 Z f δ η hδ0 hη0 hδη hZ_cd hZ_bd hf_cd hf_bd a _ha
  have hd₁_pos : 0 < d₁ := by linarith
  have hd₂ : 4 * (hi + 1) ≤ d₂ := hd₁.trans hd12
  have hd₂_pos : 0 < d₂ := by linarith
  have hae0 : ∀ᵐ z : ℝ × ℝ ∂(volume.restrict S), z ≠ (0, 0) :=
    ae_restrict_of_ae (by
      have h0 : volume ({(0, 0)} : Set (ℝ × ℝ)) = 0 := measure_singleton _
      exact mem_ae_iff.2 (by simp [Set.compl_ofPred, h0]))
  have hZ_diff : ∀ z : ℝ × ℝ, |Z a - Z (a - z)| ≤ 2 * δ * min 1 (rad z) := fun z => by
    simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using
      norm_iteratedFDeriv_diff_le (m := 0) hδ0 hZ_cd hZ_bd z (j := 0) (Nat.zero_le _) a
  have hf_diff : ∀ z : ℝ × ℝ, |f a - f (a - z)| ≤ 2 * η * min 1 (rad z) := fun z => by
    simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using
      norm_iteratedFDeriv_diff_le (m := 0) hη0 hf_cd hf_bd z (j := 0) (Nat.zero_le _) a
  have h2δ_le : 2 * δ ≤ 1 / 4 := by linarith
  let env : ℝ × ℝ → ℝ := fun z => if rad z ≤ 1 then (rad z)⁻¹ else if |z.1| ≤ 1 then 1 else (|z.1| ^ 2)⁻¹
  have henv_all := SmoothVel.integrable_strip_env (R := R) hR_ge1
  have hS_sub : S ⊆ (univ : Set ℝ) ×ˢ Icc (-R) R :=
    Set.prod_mono Subset.rfl (Icc_subset_Icc (by linarith [le_max_right 1 (2 * hi)]) (le_max_right _ _))
  have henv_intS : IntegrableOn env S volume := henv_all.1.mono_set hS_sub
  have henv_nn : ∀ z, 0 ≤ env z := fun z => by
    dsimp only [env]; split_ifs
    · exact inv_nonneg.2 (rad_nonneg z)
    · exact zero_le_one
    · positivity
  have h_pt_int1 : ∀ (d' : ℝ), 4 * (hi + 1) ≤ d' → ∀ n : ℕ,
      IntegrableOn (fun z : ℝ × ℝ => (ϱ.toFun (z.1 / d') * K1 (n + 1) z) * p (a.2 - z.2) *
        (∏ _r : Fin 1, (f a - f (a - z))) * (Z a - Z (a - z)) ^ n) S volume ∧
      |multiKernOp hi (fun z => ϱ.toFun (z.1 / d') * K1 (n + 1) z) p (fun _ : Fin 1 => f) n Z a| ≤
        (Mp * (2 * η) * (1 / 4 : ℝ) ^ n) * ∫ z in S, env z := by
    intro d' hd' n
    have hK := velKern1_props ϱ hlo hlt hd' n
    have hmeas : Measurable (fun z : ℝ × ℝ => (ϱ.toFun (z.1 / d') * K1 (n + 1) z) * p (a.2 - z.2) *
        (∏ _r : Fin 1, (f a - f (a - z))) * (Z a - Z (a - z)) ^ n) :=
      (((hK.2.1.mul (hp_cd.continuous.comp (continuous_const.sub continuous_snd)).measurable).mul
        (Finset.measurable_prod _ fun _ _ => (continuous_const.sub (hf_cd.continuous.comp (continuous_const.sub continuous_id))).measurable)).mul
        ((continuous_const.sub (hZ_cd.continuous.comp (continuous_const.sub continuous_id))).pow n).measurable)
    have hdom : ∀ z : ℝ × ℝ, z ≠ 0 →
        ‖(ϱ.toFun (z.1 / d') * K1 (n + 1) z) * p (a.2 - z.2) * (∏ _r : Fin 1, (f a - f (a - z))) * (Z a - Z (a - z)) ^ n‖ ≤
        (Mp * (2 * η) * (1 / 4 : ℝ) ^ n) * env z := fun z hne => by
      rw [Real.norm_eq_abs, Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_one,
        abs_mul, abs_mul, abs_mul, abs_mul, abs_pow, abs_of_nonneg (ϱ.range _).1]
      have hΔf := hf_diff z
      have hΔZ : |Z a - Z (a - z)| ^ n ≤ (1 / 4 : ℝ) ^ n * (min 1 (rad z)) ^ n := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (abs_nonneg _)
          ((hZ_diff z).trans (mul_le_mul_of_nonneg_right h2δ_le (le_min zero_le_one (rad_nonneg z)))) n
      calc ϱ.toFun (z.1 / d') * |K1 (n + 1) z| * |p (a.2 - z.2)| * |f a - f (a - z)| * |Z a - Z (a - z)| ^ n
          ≤ 1 * (rad z)⁻¹ ^ (n + 2) * Mp * (2 * η * min 1 (rad z)) * ((1 / 4 : ℝ) ^ n * (min 1 (rad z)) ^ n) := by
            have h1 := (ϱ.range (z.1 / d')).2; have h1' := (ϱ.range (z.1 / d')).1
            have h2 := abs_K1_le (n + 1) hne; have h3 := hp_bd (a.2 - z.2); have hr := rad_nonneg z; gcongr
        _ = (Mp * (2 * η) * (1 / 4 : ℝ) ^ n) * ((rad z)⁻¹ ^ (n + 2) * (min 1 (rad z)) ^ (n + 1)) := by
            rw [pow_succ']; ring
        _ ≤ (Mp * (2 * η) * (1 / 4 : ℝ) ^ n) * env z :=
            mul_le_mul_of_nonneg_left (rad_pow_min_le_env hne) (by positivity)
    have hint := (henv_intS.const_mul _).mono' hmeas.aestronglyMeasurable (hae0.mono fun z hne => hdom z hne)
    refine ⟨hint, ?_⟩
    dsimp only [multiKernOp]
    rw [← Real.norm_eq_abs]
    refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
    rw [← integral_const_mul]
    exact integral_mono_ae hint.norm (henv_intS.const_mul _) (hae0.mono fun z hne => hdom z hne)
  have hsum_lin1 : ∀ d' : ℝ, 4 * (hi + 1) ≤ d' →
      Summable (fun n : ℕ => ((n + 1 : ℝ) * (2 * π)⁻¹) *
        multiKernOp hi (fun z => ϱ.toFun (z.1 / d') * K1 (n + 1) z) p (fun _ : Fin 1 => f) n Z a) := fun d' hd' => by
    have hmaj : Summable (fun n : ℕ => ((2 * π)⁻¹ * Mp * (2 * η) * ∫ z in S, env z) *
        (2 * (1 / 2 : ℝ) ^ n)) := (summable_geometric_two.mul_left 2).mul_left _
    refine Summable.of_norm_bounded hmaj fun n => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (n + 1 : ℝ) * (2 * π)⁻¹)]
    have hint_nn : 0 ≤ ∫ z in S, env z := integral_nonneg henv_nn
    calc ((n : ℝ) + 1) * (2 * π)⁻¹ * |multiKernOp hi (fun z => ϱ.toFun (z.1 / d') * K1 (n + 1) z) p (fun _ : Fin 1 => f) n Z a|
        ≤ ((n : ℝ) + 1) * (2 * π)⁻¹ * ((Mp * (2 * η) * (1 / 4 : ℝ) ^ n) * ∫ z in S, env z) :=
          mul_le_mul_of_nonneg_left (h_pt_int1 d' hd' n).2 (by positivity)
      _ = ((2 * π)⁻¹ * Mp * (2 * η) * ∫ z in S, env z) * (((n : ℝ) + 1) * (1 / 4 : ℝ) ^ n) := by ring
      _ ≤ ((2 * π)⁻¹ * Mp * (2 * η) * ∫ z in S, env z) * (2 * (1 / 2 : ℝ) ^ n) :=
          mul_le_mul_of_nonneg_left (nat_succ_mul_inv4_le n) (by positivity)
  let tail : ℝ × ℝ → ℝ := fun z => if |z.1| ≤ d₁ / 3 then 0 else (|z.1| ^ 2)⁻¹
  have htail_all := SmoothVel.integrable_strip_tail (R := 2 * hi) (a := d₁ / 3) (by positivity) (by positivity)
  have htail_eq : ∫ z in S, tail z = 24 * hi / d₁ := by rw [htail_all.2]; field_simp; ring
  have htail_nn : ∀ z, 0 ≤ tail z := fun z => by dsimp only [tail]; split_ifs <;> positivity
  let w : ℝ → ℝ := fun u => ϱ.toFun (u / d₁) - ϱ.toFun (u / d₂)
  have hw_zero_half : ∀ u : ℝ, |u| < d₁ / 2 → w u = 0 := fun u hu => by
    have h1 : |u / d₁| < 1 / 2 := by rw [abs_div, abs_of_pos hd₁_pos, div_lt_iff₀ hd₁_pos]; linarith
    have h2 : |u / d₂| < 1 / 2 := by rw [abs_div, abs_of_pos hd₂_pos, div_lt_iff₀ hd₂_pos]; linarith
    dsimp only [w]; rw [ϱ.one _ h1.le, ϱ.one _ h2.le, sub_self]
  have hw_abs : ∀ u : ℝ, |w u| ≤ 2 := fun u => by
    calc |ϱ.toFun (u / d₁) - ϱ.toFun (u / d₂)|
        ≤ |ϱ.toFun (u / d₁)| + |ϱ.toFun (u / d₂)| := abs_sub _ _
      _ ≤ 1 + 1 := add_le_add (by rw [abs_of_nonneg (ϱ.range _).1]; exact (ϱ.range _).2)
            (by rw [abs_of_nonneg (ϱ.range _).1]; exact (ϱ.range _).2)
      _ = 2 := by norm_num
  dsimp only [vel1LinCut]
  rw [← (hsum_lin1 d₁ hd₁).tsum_sub (hsum_lin1 d₂ hd₂)]
  have hterm_bd : ∀ n : ℕ, |((n + 1 : ℝ) * (2 * π)⁻¹) *
        multiKernOp hi (fun z => ϱ.toFun (z.1 / d₁) * K1 (n + 1) z) p (fun _ : Fin 1 => f) n Z a -
      ((n + 1 : ℝ) * (2 * π)⁻¹) *
        multiKernOp hi (fun z => ϱ.toFun (z.1 / d₂) * K1 (n + 1) z) p (fun _ : Fin 1 => f) n Z a| ≤
      ((2 * π)⁻¹ * Mp * (2 * η) * 2 * (24 * hi / d₁)) * (2 * (1 / 2 : ℝ) ^ n) := by
    intro n
    rw [← mul_sub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (n + 1 : ℝ) * (2 * π)⁻¹)]
    dsimp only [multiKernOp]
    rw [← integral_sub (h_pt_int1 d₁ hd₁ n).1 (h_pt_int1 d₂ hd₂ n).1]
    have hpt : ∀ z : ℝ × ℝ, z ≠ 0 →
        ‖(ϱ.toFun (z.1 / d₁) * K1 (n + 1) z) * p (a.2 - z.2) * (∏ _r : Fin 1, (f a - f (a - z))) * (Z a - Z (a - z)) ^ n -
          (ϱ.toFun (z.1 / d₂) * K1 (n + 1) z) * p (a.2 - z.2) * (∏ _r : Fin 1, (f a - f (a - z))) * (Z a - Z (a - z)) ^ n‖ ≤
        (Mp * (2 * η) * 2 * (1 / 4 : ℝ) ^ n) * tail z := fun z hne => by
      rw [Real.norm_eq_abs, Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_one]
      have hfact : (ϱ.toFun (z.1 / d₁) * K1 (n + 1) z) * p (a.2 - z.2) * (f a - f (a - z)) * (Z a - Z (a - z)) ^ n -
          (ϱ.toFun (z.1 / d₂) * K1 (n + 1) z) * p (a.2 - z.2) * (f a - f (a - z)) * (Z a - Z (a - z)) ^ n =
          w z.1 * K1 (n + 1) z * p (a.2 - z.2) * (f a - f (a - z)) * (Z a - Z (a - z)) ^ n := by dsimp only [w]; ring
      rw [hfact]
      by_cases hz1 : |z.1| < d₁ / 2
      · rw [hw_zero_half z.1 hz1, zero_mul, zero_mul, zero_mul, zero_mul, abs_zero]
        exact mul_nonneg (by positivity) (htail_nn z)
      · push Not at hz1
        have htail_eq_z : tail z = (|z.1| ^ 2)⁻¹ := by
          dsimp only [tail]; exact ite_eq_right_iff.2 fun h => absurd h (not_le.2 (by linarith))
        have hr_ge : |z.1| ≤ rad z := by
          rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg z.2])
        have hr_gt1 : 1 ≤ rad z := by linarith
        have hinv_le : (rad z)⁻¹ ^ (n + 2) ≤ (|z.1| ^ 2)⁻¹ := by
          have hr_pos : 0 < rad z := by linarith
          calc (rad z)⁻¹ ^ (n + 2)
              ≤ (rad z)⁻¹ ^ 2 := by
                rw [inv_pow, inv_pow]; exact inv_anti₀ (pow_pos hr_pos 2) (pow_le_pow_right₀ hr_gt1 (by omega))
            _ ≤ (|z.1| ^ 2)⁻¹ := by
                rw [inv_pow]; exact inv_anti₀ (pow_pos (by linarith) 2) (pow_le_pow_left₀ (by linarith) hr_ge 2)
        rw [htail_eq_z, abs_mul, abs_mul, abs_mul, abs_mul, abs_pow]
        have hΔf : |f a - f (a - z)| ≤ 2 * η := (hf_diff z).trans (by rw [min_eq_left hr_gt1, mul_one])
        have hΔZ : |Z a - Z (a - z)| ^ n ≤ (1 / 4 : ℝ) ^ n :=
          pow_le_pow_left₀ (abs_nonneg _) ((hZ_diff z).trans (by rw [min_eq_left hr_gt1, mul_one]; exact h2δ_le)) n
        calc |w z.1| * |K1 (n + 1) z| * |p (a.2 - z.2)| * |f a - f (a - z)| * |Z a - Z (a - z)| ^ n
            ≤ 2 * (|z.1| ^ 2)⁻¹ * Mp * (2 * η) * (1 / 4 : ℝ) ^ n := by
              have h1 := hw_abs z.1; have h2 := (abs_K1_le (n + 1) hne).trans hinv_le; have h3 := hp_bd (a.2 - z.2); gcongr
          _ = (Mp * (2 * η) * 2 * (1 / 4 : ℝ) ^ n) * (|z.1| ^ 2)⁻¹ := by ring
    have hint_bd : |∫ z in S, ((ϱ.toFun (z.1 / d₁) * K1 (n + 1) z) * p (a.2 - z.2) * (∏ _r : Fin 1, (f a - f (a - z))) * (Z a - Z (a - z)) ^ n -
              (ϱ.toFun (z.1 / d₂) * K1 (n + 1) z) * p (a.2 - z.2) * (∏ _r : Fin 1, (f a - f (a - z))) * (Z a - Z (a - z)) ^ n)| ≤
        (Mp * (2 * η) * 2 * (1 / 4 : ℝ) ^ n) * (24 * hi / d₁) := by
      rw [← Real.norm_eq_abs]
      refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
      calc ∫ z in S, ‖_‖
          ≤ ∫ z in S, (Mp * (2 * η) * 2 * (1 / 4 : ℝ) ^ n) * tail z :=
            integral_mono_ae ((h_pt_int1 d₁ hd₁ n).1.sub (h_pt_int1 d₂ hd₂ n).1).norm
              (htail_all.1.const_mul _) (hae0.mono fun z hne => hpt z hne)
        _ = (Mp * (2 * η) * 2 * (1 / 4 : ℝ) ^ n) * (24 * hi / d₁) := by rw [integral_const_mul, htail_eq]
    calc ((n : ℝ) + 1) * (2 * π)⁻¹ * |∫ z in S, _ - _|
        ≤ ((n : ℝ) + 1) * (2 * π)⁻¹ * ((Mp * (2 * η) * 2 * (1 / 4 : ℝ) ^ n) * (24 * hi / d₁)) :=
          mul_le_mul_of_nonneg_left hint_bd (by positivity)
      _ = ((2 * π)⁻¹ * Mp * (2 * η) * 2 * (24 * hi / d₁)) * (((n : ℝ) + 1) * (1 / 4 : ℝ) ^ n) := by ring
      _ ≤ ((2 * π)⁻¹ * Mp * (2 * η) * 2 * (24 * hi / d₁)) * (2 * (1 / 2 : ℝ) ^ n) :=
          mul_le_mul_of_nonneg_left (nat_succ_mul_inv4_le n) (by positivity)
  have hsum_maj : Summable (fun n : ℕ => ((2 * π)⁻¹ * Mp * (2 * η) * 2 * (24 * hi / d₁)) * (2 * (1 / 2 : ℝ) ^ n)) :=
    (summable_geometric_two.mul_left 2).mul_left _
  have hle := (norm_tsum_le_tsum_norm ((hsum_lin1 d₁ hd₁).sub (hsum_lin1 d₂ hd₂)).norm).trans
    (Summable.tsum_le_tsum (fun n => by simpa [Real.norm_eq_abs] using hterm_bd n)
      ((hsum_lin1 d₁ hd₁).sub (hsum_lin1 d₂ hd₂)).norm hsum_maj)
  rw [Real.norm_eq_abs] at hle
  refine hle.trans ?_
  rw [tsum_mul_left, tsum_mul_left, tsum_geometric_two]
  dsimp only [C_out]
  have heq1 : (2 * π)⁻¹ * Mp * (2 * η) * 2 * (24 * hi / d₁) * (2 * 2) =
      ((2 * π)⁻¹ * (24 * hi) * η / d₁) * (16 * Mp) := by ring
  have heq2 : (2 * π)⁻¹ * (Mp + 1) * (24 * hi) * 16 * η / d₁ =
      ((2 * π)⁻¹ * (24 * hi) * η / d₁) * (16 * (Mp + 1)) := by ring
  rw [heq1, heq2]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

private lemma vel2LinCut_cauchy_inv (ϱ : GevreyBump) {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi)
    {p : ℝ → ℝ} (hp_cd : ContDiff ℝ ∞ p) (hp_zero : ∀ y, |y| ∉ Ioo lo hi → p y = 0) :
    ∃ C : ℝ, 0 < C ∧
      ∀ d₁ d₂ : ℝ, 4 * (hi + 1) ≤ d₁ → d₁ ≤ d₂ →
      ∀ (Z f : ℝ × ℝ → ℝ) (δ η : ℝ), 0 ≤ δ → 0 ≤ η → δ + η ≤ 1 / 8 →
        ContDiff ℝ (2 : ℕ) Z → (∀ j ≤ 2, ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ j Z q‖ ≤ δ) →
        ContDiff ℝ (2 : ℕ) f → (∀ j ≤ 2, ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ j f q‖ ≤ η) →
        ∀ a : ℝ × ℝ, |a.2| ≤ hi →
          |vel2LinCut ϱ d₁ hi p Z f a - vel2LinCut ϱ d₂ hi p Z f a| ≤ C * η / d₁ := by
  have hhi_pos : 0 < hi := hlo.trans hlt
  obtain ⟨hϱ'_lt, hϱ'_ge, Mϱ', hMϱ'_nn, hMϱ'⟩ := gevreyBump_deriv_props ϱ
  obtain ⟨Mp, hMp_nn, hMp⟩ := exists_bound_deriv_iterate hlo hlt hp_cd hp_zero 0
  have hp_bd : ∀ y : ℝ, |p y| ≤ Mp := fun y => by simpa using hMp 0 le_rfl y
  let R : ℝ := max 1 (2 * hi)
  have hR_ge1 : 1 ≤ R := le_max_left _ _
  let S : Set (ℝ × ℝ) := (univ : Set ℝ) ×ˢ Icc (-(2 * hi)) (2 * hi)
  let C_out : ℝ := (2 * π)⁻¹ * (Mp + 1) * (2 * Mϱ' + 6) * (24 * hi) * 32
  have hCout_pos : 0 < C_out := by dsimp only [C_out]; positivity
  refine ⟨C_out, hCout_pos, ?_⟩
  intro d₁ d₂ hd₁ hd12 Z f δ η hδ0 hη0 hδη hZ_cd hZ_bd hf_cd hf_bd a _ha
  have hd₁_pos : 0 < d₁ := by linarith
  have hd₂ : 4 * (hi + 1) ≤ d₂ := hd₁.trans hd12
  have hd₂_pos : 0 < d₂ := by linarith
  have hae0 : ∀ᵐ z : ℝ × ℝ ∂(volume.restrict S), z ≠ (0, 0) :=
    ae_restrict_of_ae (by
      have h0 : volume ({(0, 0)} : Set (ℝ × ℝ)) = 0 := measure_singleton _
      exact mem_ae_iff.2 (by simp [Set.compl_ofPred, h0]))
  have hZ_diff : ∀ z : ℝ × ℝ, |Z a - Z (a - z)| ≤ 2 * δ * min 1 (rad z) := fun z => by
    simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using
      norm_iteratedFDeriv_diff_le (m := 0) hδ0 hZ_cd hZ_bd z (j := 0) (Nat.zero_le _) a
  have hf_diff : ∀ z : ℝ × ℝ, |f a - f (a - z)| ≤ 2 * η * min 1 (rad z) := fun z => by
    simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using
      norm_iteratedFDeriv_diff_le (m := 0) hη0 hf_cd hf_bd z (j := 0) (Nat.zero_le _) a
  have h2δ_le : 2 * δ ≤ 1 / 4 := by linarith
  let env : ℝ × ℝ → ℝ := fun z => if rad z ≤ 1 then (rad z)⁻¹ else if |z.1| ≤ 1 then 1 else (|z.1| ^ 2)⁻¹
  have henv_all := SmoothVel.integrable_strip_env (R := R) hR_ge1
  have hS_sub : S ⊆ (univ : Set ℝ) ×ˢ Icc (-R) R :=
    Set.prod_mono Subset.rfl (Icc_subset_Icc (by linarith [le_max_right 1 (2 * hi)]) (le_max_right _ _))
  have henv_intS : IntegrableOn env S volume := henv_all.1.mono_set hS_sub
  have henv_nn : ∀ z, 0 ≤ env z := fun z => by
    dsimp only [env]; split_ifs
    · exact inv_nonneg.2 (rad_nonneg z)
    · exact zero_le_one
    · positivity
  have h_pt_int2 : ∀ (d' : ℝ), 4 * (hi + 1) ≤ d' → ∀ n : ℕ,
      IntegrableOn (fun z : ℝ × ℝ => ((d'⁻¹ * deriv ϱ.toFun (z.1 / d')) * K1 n z + ϱ.toFun (z.1 / d') * K2 n z) *
        p (a.2 - z.2) * (∏ _r : Fin 1, (f a - f (a - z))) * (Z a - Z (a - z)) ^ n) S volume ∧
      |multiKernOp hi (fun z => (d'⁻¹ * deriv ϱ.toFun (z.1 / d')) * K1 n z + ϱ.toFun (z.1 / d') * K2 n z)
          p (fun _ : Fin 1 => f) n Z a| ≤
        (((n : ℝ) + 1) * (Mϱ' + 3) * Mp * (2 * η) * (1 / 4 : ℝ) ^ n) * ∫ z in S, env z := by
    intro d' hd' n
    have hd'_pos : 0 < d' := by linarith
    obtain ⟨_, _, _, _, hK2_m, _, _, _, _, _, _, _⟩ := velKern2_props ϱ hlo hlt hd' n
    have hmeas : Measurable (fun z : ℝ × ℝ => ((d'⁻¹ * deriv ϱ.toFun (z.1 / d')) * K1 n z + ϱ.toFun (z.1 / d') * K2 n z) *
        p (a.2 - z.2) * (∏ _r : Fin 1, (f a - f (a - z))) * (Z a - Z (a - z)) ^ n) :=
      (((hK2_m.mul (hp_cd.continuous.comp (continuous_const.sub continuous_snd)).measurable).mul
        (Finset.measurable_prod _ fun _ _ => (continuous_const.sub (hf_cd.continuous.comp (continuous_const.sub continuous_id))).measurable)).mul
        ((continuous_const.sub (hZ_cd.continuous.comp (continuous_const.sub continuous_id))).pow n).measurable)
    have hdom : ∀ z : ℝ × ℝ, z ≠ 0 →
        ‖((d'⁻¹ * deriv ϱ.toFun (z.1 / d')) * K1 n z + ϱ.toFun (z.1 / d') * K2 n z) * p (a.2 - z.2) *
          (∏ _r : Fin 1, (f a - f (a - z))) * (Z a - Z (a - z)) ^ n‖ ≤
        (((n : ℝ) + 1) * (Mϱ' + 3) * Mp * (2 * η) * (1 / 4 : ℝ) ^ n) * env z := fun z hne => by
      rw [Real.norm_eq_abs, Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_one,
        abs_mul, abs_mul, abs_mul, abs_pow]
      have hK_bd : |(d'⁻¹ * deriv ϱ.toFun (z.1 / d')) * K1 n z + ϱ.toFun (z.1 / d') * K2 n z| ≤
          |d'⁻¹ * deriv ϱ.toFun (z.1 / d')| * (rad z)⁻¹ ^ (n + 1) + (3 * (n : ℝ) + 1) * (rad z)⁻¹ ^ (n + 2) := by
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_K1_le n hne) (abs_nonneg _)
        · rw [abs_mul, abs_of_nonneg (ϱ.range _).1]
          exact ((mul_le_mul (ϱ.range _).2 (abs_K2_le n hne) (abs_nonneg _) zero_le_one).trans_eq (one_mul _))
      have h1_part : |d'⁻¹ * deriv ϱ.toFun (z.1 / d')| * (rad z)⁻¹ ^ (n + 1) * (min 1 (rad z)) ^ (n + 1) ≤ Mϱ' * env z := by
        by_cases hz1 : |z.1| < d' / 2
        · rw [hϱ'_lt _ (by rw [abs_div, abs_of_pos hd'_pos, div_lt_iff₀ hd'_pos]; linarith), mul_zero, abs_zero, zero_mul, zero_mul]
          exact mul_nonneg hMϱ'_nn (henv_nn z)
        · push Not at hz1
          by_cases hzd : |z.1| ≤ d'
          · have hr_ge : |z.1| ≤ rad z := by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg z.2])
            have hr_gt1 : 1 < rad z := by linarith
            have henv_eq : env z = (|z.1| ^ 2)⁻¹ := by
              dsimp only [env]; rw [ite_eq_right_iff.2 fun h => absurd h (not_le.2 hr_gt1),
                ite_eq_right_iff.2 fun h => absurd h (not_le.2 (by linarith : 1 < |z.1|))]
            have hinv_le : (rad z)⁻¹ ^ (n + 1) ≤ |z.1|⁻¹ := by
              have hr_pos : 0 < rad z := by linarith
              rw [pow_succ]
              exact (mul_le_mul (pow_le_one₀ (inv_nonneg.2 hr_pos.le) (inv_le_one_of_one_le₀ hr_gt1.le))
                (inv_anti₀ (by linarith) hr_ge) (inv_nonneg.2 hr_pos.le) zero_le_one).trans_eq (one_mul _)
            rw [min_eq_left hr_gt1.le, one_pow, mul_one, abs_mul, abs_of_pos (inv_pos.2 hd'_pos), henv_eq]
            calc d'⁻¹ * |deriv ϱ.toFun (z.1 / d')| * (rad z)⁻¹ ^ (n + 1)
                ≤ |z.1|⁻¹ * Mϱ' * |z.1|⁻¹ :=
                  mul_le_mul (mul_le_mul (inv_anti₀ (by linarith) hzd) (hMϱ' _) (abs_nonneg _) (by positivity))
                    hinv_le (by positivity) (by positivity)
              _ = Mϱ' * (|z.1| ^ 2)⁻¹ := by rw [sq, mul_inv]; ring
          · push Not at hzd
            rw [hϱ'_ge _ (by rw [abs_div, abs_of_pos hd'_pos, le_div_iff₀ hd'_pos]; linarith), mul_zero, abs_zero, zero_mul, zero_mul]
            exact mul_nonneg hMϱ'_nn (henv_nn z)
      have h2_part : (3 * (n : ℝ) + 1) * (rad z)⁻¹ ^ (n + 2) * (min 1 (rad z)) ^ (n + 1) ≤ 3 * ((n : ℝ) + 1) * env z := by
        calc (3 * (n : ℝ) + 1) * (rad z)⁻¹ ^ (n + 2) * (min 1 (rad z)) ^ (n + 1)
            = (3 * (n : ℝ) + 1) * ((rad z)⁻¹ ^ (n + 2) * (min 1 (rad z)) ^ (n + 1)) := by ring
          _ ≤ (3 * ((n : ℝ) + 1)) * env z :=
              mul_le_mul (by linarith) (rad_pow_min_le_env hne)
                (mul_nonneg (pow_nonneg (inv_nonneg.2 (rad_nonneg z)) _) (pow_nonneg (le_min zero_le_one (rad_nonneg z)) _))
                (by positivity)
          _ = 3 * ((n : ℝ) + 1) * env z := by ring
      have hcomb : (|d'⁻¹ * deriv ϱ.toFun (z.1 / d')| * (rad z)⁻¹ ^ (n + 1) +
            (3 * (n : ℝ) + 1) * (rad z)⁻¹ ^ (n + 2)) * (min 1 (rad z)) ^ (n + 1) ≤
          ((n : ℝ) + 1) * (Mϱ' + 3) * env z := by
        rw [add_mul]
        have h1le : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        have hM_nn : 0 ≤ Mϱ' * env z := mul_nonneg hMϱ'_nn (henv_nn z)
        nlinarith
      have hΔf := hf_diff z
      have hΔZ : |Z a - Z (a - z)| ^ n ≤ (1 / 4 : ℝ) ^ n * (min 1 (rad z)) ^ n := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (abs_nonneg _)
          ((hZ_diff z).trans (mul_le_mul_of_nonneg_right h2δ_le (le_min zero_le_one (rad_nonneg z)))) n
      calc |(d'⁻¹ * deriv ϱ.toFun (z.1 / d')) * K1 n z + ϱ.toFun (z.1 / d') * K2 n z| *
            |p (a.2 - z.2)| * |f a - f (a - z)| * |Z a - Z (a - z)| ^ n
          ≤ (|d'⁻¹ * deriv ϱ.toFun (z.1 / d')| * (rad z)⁻¹ ^ (n + 1) + (3 * (n : ℝ) + 1) * (rad z)⁻¹ ^ (n + 2)) *
              Mp * (2 * η * min 1 (rad z)) * ((1 / 4 : ℝ) ^ n * (min 1 (rad z)) ^ n) := by
            have h3 := hp_bd (a.2 - z.2); have hr := rad_nonneg z; gcongr
        _ = (Mp * (2 * η) * (1 / 4 : ℝ) ^ n) *
              ((|d'⁻¹ * deriv ϱ.toFun (z.1 / d')| * (rad z)⁻¹ ^ (n + 1) +
                (3 * (n : ℝ) + 1) * (rad z)⁻¹ ^ (n + 2)) * (min 1 (rad z)) ^ (n + 1)) := by
            rw [pow_succ']; ring
        _ ≤ (Mp * (2 * η) * (1 / 4 : ℝ) ^ n) * (((n : ℝ) + 1) * (Mϱ' + 3) * env z) :=
            mul_le_mul_of_nonneg_left hcomb (by positivity)
        _ = (((n : ℝ) + 1) * (Mϱ' + 3) * Mp * (2 * η) * (1 / 4 : ℝ) ^ n) * env z := by ring
    have hint := (henv_intS.const_mul _).mono' hmeas.aestronglyMeasurable (hae0.mono fun z hne => hdom z hne)
    refine ⟨hint, ?_⟩
    dsimp only [multiKernOp]
    rw [← Real.norm_eq_abs]
    refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
    rw [← integral_const_mul]
    exact integral_mono_ae hint.norm (henv_intS.const_mul _) (hae0.mono fun z hne => hdom z hne)
  have hsum_lin2 : ∀ d' : ℝ, 4 * (hi + 1) ≤ d' →
      Summable (fun n : ℕ => (-(2 * π)⁻¹) *
        multiKernOp hi (fun z => (d'⁻¹ * deriv ϱ.toFun (z.1 / d')) * K1 n z + ϱ.toFun (z.1 / d') * K2 n z)
          p (fun _ : Fin 1 => f) n Z a) := fun d' hd' => by
    have hmaj : Summable (fun n : ℕ => ((2 * π)⁻¹ * (Mϱ' + 3) * Mp * (2 * η) * ∫ z in S, env z) *
        (2 * (1 / 2 : ℝ) ^ n)) := (summable_geometric_two.mul_left 2).mul_left _
    refine Summable.of_norm_bounded hmaj fun n => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < (2 * π)⁻¹)]
    have hint_nn : 0 ≤ ∫ z in S, env z := integral_nonneg henv_nn
    calc (2 * π)⁻¹ * |multiKernOp hi _ p (fun _ : Fin 1 => f) n Z a|
        ≤ (2 * π)⁻¹ * ((((n : ℝ) + 1) * (Mϱ' + 3) * Mp * (2 * η) * (1 / 4 : ℝ) ^ n) * ∫ z in S, env z) :=
          mul_le_mul_of_nonneg_left (h_pt_int2 d' hd' n).2 (by positivity)
      _ = ((2 * π)⁻¹ * (Mϱ' + 3) * Mp * (2 * η) * ∫ z in S, env z) * (((n : ℝ) + 1) * (1 / 4 : ℝ) ^ n) := by ring
      _ ≤ ((2 * π)⁻¹ * (Mϱ' + 3) * Mp * (2 * η) * ∫ z in S, env z) * (2 * (1 / 2 : ℝ) ^ n) :=
          mul_le_mul_of_nonneg_left (nat_succ_mul_inv4_le n) (by positivity)
  let tail : ℝ × ℝ → ℝ := fun z => if |z.1| ≤ d₁ / 3 then 0 else (|z.1| ^ 2)⁻¹
  have htail_all := SmoothVel.integrable_strip_tail (R := 2 * hi) (a := d₁ / 3) (by positivity) (by positivity)
  have htail_eq : ∫ z in S, tail z = 24 * hi / d₁ := by rw [htail_all.2]; field_simp; ring
  have htail_nn : ∀ z, 0 ≤ tail z := fun z => by dsimp only [tail]; split_ifs <;> positivity
  let w : ℝ → ℝ := fun u => ϱ.toFun (u / d₁) - ϱ.toFun (u / d₂)
  let w' : ℝ → ℝ := fun u => d₁⁻¹ * deriv ϱ.toFun (u / d₁) - d₂⁻¹ * deriv ϱ.toFun (u / d₂)
  have hw_zero_half : ∀ u : ℝ, |u| < d₁ / 2 → w u = 0 ∧ w' u = 0 := fun u hu => by
    have h1 : |u / d₁| < 1 / 2 := by rw [abs_div, abs_of_pos hd₁_pos, div_lt_iff₀ hd₁_pos]; linarith
    have h2 : |u / d₂| < 1 / 2 := by rw [abs_div, abs_of_pos hd₂_pos, div_lt_iff₀ hd₂_pos]; linarith
    exact ⟨by dsimp only [w]; rw [ϱ.one _ h1.le, ϱ.one _ h2.le, sub_self],
           by dsimp only [w']; rw [hϱ'_lt _ h1, hϱ'_lt _ h2]; ring⟩
  have hw_abs : ∀ u : ℝ, |w u| ≤ 2 := fun u => by
    calc |ϱ.toFun (u / d₁) - ϱ.toFun (u / d₂)|
        ≤ |ϱ.toFun (u / d₁)| + |ϱ.toFun (u / d₂)| := abs_sub _ _
      _ ≤ 1 + 1 := add_le_add (by rw [abs_of_nonneg (ϱ.range _).1]; exact (ϱ.range _).2)
            (by rw [abs_of_nonneg (ϱ.range _).1]; exact (ϱ.range _).2)
      _ = 2 := by norm_num
  have hw'_abs : ∀ u : ℝ, |u| ≥ d₁ / 2 → |w' u| ≤ 2 * Mϱ' * |u|⁻¹ := fun u hu => by
    have hu_pos : 0 < |u| := by linarith
    have hterm : ∀ d' : ℝ, 4 * (hi + 1) ≤ d' → |d'⁻¹ * deriv ϱ.toFun (u / d')| ≤ Mϱ' * |u|⁻¹ := fun d' hd' => by
      have hd'_pos : 0 < d' := by linarith
      by_cases hud : |u| ≤ d'
      · rw [abs_mul, abs_of_pos (inv_pos.2 hd'_pos)]
        calc d'⁻¹ * |deriv ϱ.toFun (u / d')|
            ≤ |u|⁻¹ * Mϱ' := mul_le_mul (inv_anti₀ hu_pos hud) (hMϱ' _) (abs_nonneg _) (inv_nonneg.2 hu_pos.le)
          _ = Mϱ' * |u|⁻¹ := by ring
      · push Not at hud
        rw [hϱ'_ge _ (by rw [abs_div, abs_of_pos hd'_pos, le_div_iff₀ hd'_pos]; linarith), mul_zero, abs_zero]
        positivity
    calc |w' u| ≤ |d₁⁻¹ * deriv ϱ.toFun (u / d₁)| + |d₂⁻¹ * deriv ϱ.toFun (u / d₂)| := abs_sub _ _
      _ ≤ Mϱ' * |u|⁻¹ + Mϱ' * |u|⁻¹ := add_le_add (hterm d₁ hd₁) (hterm d₂ hd₂)
      _ = 2 * Mϱ' * |u|⁻¹ := by ring
  dsimp only [vel2LinCut]
  rw [← (hsum_lin2 d₁ hd₁).tsum_sub (hsum_lin2 d₂ hd₂)]
  have hterm_bd : ∀ n : ℕ, |(-(2 * π)⁻¹) *
        multiKernOp hi (fun z => (d₁⁻¹ * deriv ϱ.toFun (z.1 / d₁)) * K1 n z + ϱ.toFun (z.1 / d₁) * K2 n z)
          p (fun _ : Fin 1 => f) n Z a -
      (-(2 * π)⁻¹) *
        multiKernOp hi (fun z => (d₂⁻¹ * deriv ϱ.toFun (z.1 / d₂)) * K1 n z + ϱ.toFun (z.1 / d₂) * K2 n z)
          p (fun _ : Fin 1 => f) n Z a| ≤
      ((2 * π)⁻¹ * Mp * (2 * η) * (2 * Mϱ' + 6) * (24 * hi / d₁)) * (2 * (1 / 2 : ℝ) ^ n) := by
    intro n
    rw [← mul_sub, abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < (2 * π)⁻¹)]
    dsimp only [multiKernOp]
    rw [← integral_sub (h_pt_int2 d₁ hd₁ n).1 (h_pt_int2 d₂ hd₂ n).1]
    have hpt : ∀ z : ℝ × ℝ, z ≠ 0 →
        ‖((d₁⁻¹ * deriv ϱ.toFun (z.1 / d₁)) * K1 n z + ϱ.toFun (z.1 / d₁) * K2 n z) *
            p (a.2 - z.2) * (∏ _r : Fin 1, (f a - f (a - z))) * (Z a - Z (a - z)) ^ n -
          ((d₂⁻¹ * deriv ϱ.toFun (z.1 / d₂)) * K1 n z + ϱ.toFun (z.1 / d₂) * K2 n z) *
            p (a.2 - z.2) * (∏ _r : Fin 1, (f a - f (a - z))) * (Z a - Z (a - z)) ^ n‖ ≤
        (((n : ℝ) + 1) * (2 * Mϱ' + 6) * Mp * (2 * η) * (1 / 4 : ℝ) ^ n) * tail z := fun z hne => by
      rw [Real.norm_eq_abs, Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_one]
      have hfact : ((d₁⁻¹ * deriv ϱ.toFun (z.1 / d₁)) * K1 n z + ϱ.toFun (z.1 / d₁) * K2 n z) *
            p (a.2 - z.2) * (f a - f (a - z)) * (Z a - Z (a - z)) ^ n -
          ((d₂⁻¹ * deriv ϱ.toFun (z.1 / d₂)) * K1 n z + ϱ.toFun (z.1 / d₂) * K2 n z) *
            p (a.2 - z.2) * (f a - f (a - z)) * (Z a - Z (a - z)) ^ n =
          (w' z.1 * K1 n z + w z.1 * K2 n z) * p (a.2 - z.2) * (f a - f (a - z)) * (Z a - Z (a - z)) ^ n := by
        dsimp only [w, w']; ring
      rw [hfact]
      by_cases hz1 : |z.1| < d₁ / 2
      · rw [(hw_zero_half z.1 hz1).1, (hw_zero_half z.1 hz1).2, zero_mul, zero_mul, add_zero, zero_mul, zero_mul, zero_mul, abs_zero]
        exact mul_nonneg (by positivity) (htail_nn z)
      · push Not at hz1
        have htail_eq_z : tail z = (|z.1| ^ 2)⁻¹ := by
          dsimp only [tail]; exact ite_eq_right_iff.2 fun h => absurd h (not_le.2 (by linarith))
        have hr_ge : |z.1| ≤ rad z := by
          rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg z.2])
        have hr_gt1 : 1 ≤ rad z := by linarith
        have hr_pos : 0 < rad z := by linarith
        have hinv1 : (rad z)⁻¹ ^ (n + 1) ≤ |z.1|⁻¹ := by
          have hle1 : (rad z)⁻¹ ^ n ≤ 1 := pow_le_one₀ (inv_nonneg.2 hr_pos.le) (inv_le_one_of_one_le₀ hr_gt1)
          rw [pow_succ]
          exact (mul_le_mul hle1 (inv_anti₀ (by linarith) hr_ge) (inv_nonneg.2 hr_pos.le) zero_le_one).trans_eq (one_mul _)
        have hinv2 : (rad z)⁻¹ ^ (n + 2) ≤ (|z.1| ^ 2)⁻¹ := by
          calc (rad z)⁻¹ ^ (n + 2)
              ≤ (rad z)⁻¹ ^ 2 := by
                rw [inv_pow, inv_pow]; exact inv_anti₀ (pow_pos hr_pos 2) (pow_le_pow_right₀ hr_gt1 (by omega))
            _ ≤ (|z.1| ^ 2)⁻¹ := by
                rw [inv_pow]; exact inv_anti₀ (pow_pos (by linarith) 2) (pow_le_pow_left₀ (by linarith) hr_ge 2)
        have hK_bd : |w' z.1 * K1 n z + w z.1 * K2 n z| ≤ ((n : ℝ) + 1) * (2 * Mϱ' + 6) * (|z.1| ^ 2)⁻¹ := by
          have h1 : |w' z.1 * K1 n z| ≤ 2 * Mϱ' * (|z.1| ^ 2)⁻¹ := by
            rw [abs_mul]
            calc |w' z.1| * |K1 n z|
                ≤ (2 * Mϱ' * |z.1|⁻¹) * |z.1|⁻¹ :=
                  mul_le_mul (hw'_abs z.1 hz1) ((abs_K1_le n hne).trans hinv1) (abs_nonneg _) (by positivity)
              _ = 2 * Mϱ' * (|z.1| ^ 2)⁻¹ := by rw [sq, mul_inv]; ring
          have h2 : |w z.1 * K2 n z| ≤ 6 * ((n : ℝ) + 1) * (|z.1| ^ 2)⁻¹ := by
            rw [abs_mul]
            calc |w z.1| * |K2 n z|
                ≤ 2 * ((3 * (n : ℝ) + 1) * (|z.1| ^ 2)⁻¹) :=
                  mul_le_mul (hw_abs z.1) ((abs_K2_le n hne).trans (mul_le_mul_of_nonneg_left hinv2 (by positivity)))
                    (abs_nonneg _) zero_le_two
              _ ≤ 6 * ((n : ℝ) + 1) * (|z.1| ^ 2)⁻¹ := by
                  have h3 : 2 * (3 * (n : ℝ) + 1) ≤ 6 * ((n : ℝ) + 1) := by linarith
                  calc 2 * ((3 * (n : ℝ) + 1) * (|z.1| ^ 2)⁻¹) = (2 * (3 * (n : ℝ) + 1)) * (|z.1| ^ 2)⁻¹ := by ring
                    _ ≤ (6 * ((n : ℝ) + 1)) * (|z.1| ^ 2)⁻¹ := mul_le_mul_of_nonneg_right h3 (by positivity)
          have h1le : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
          have hinv_nn : 0 ≤ 2 * Mϱ' * (|z.1| ^ 2)⁻¹ := by positivity
          calc |w' z.1 * K1 n z + w z.1 * K2 n z|
              ≤ |w' z.1 * K1 n z| + |w z.1 * K2 n z| := abs_add_le _ _
            _ ≤ 2 * Mϱ' * (|z.1| ^ 2)⁻¹ + 6 * ((n : ℝ) + 1) * (|z.1| ^ 2)⁻¹ := add_le_add h1 h2
            _ ≤ ((n : ℝ) + 1) * (2 * Mϱ' + 6) * (|z.1| ^ 2)⁻¹ := by nlinarith
        rw [htail_eq_z, abs_mul, abs_mul, abs_mul, abs_pow]
        have hΔf : |f a - f (a - z)| ≤ 2 * η := (hf_diff z).trans (by rw [min_eq_left hr_gt1, mul_one])
        have hΔZ : |Z a - Z (a - z)| ^ n ≤ (1 / 4 : ℝ) ^ n :=
          pow_le_pow_left₀ (abs_nonneg _) ((hZ_diff z).trans (by rw [min_eq_left hr_gt1, mul_one]; exact h2δ_le)) n
        calc |w' z.1 * K1 n z + w z.1 * K2 n z| * |p (a.2 - z.2)| * |f a - f (a - z)| * |Z a - Z (a - z)| ^ n
            ≤ (((n : ℝ) + 1) * (2 * Mϱ' + 6) * (|z.1| ^ 2)⁻¹) * Mp * (2 * η) * (1 / 4 : ℝ) ^ n := by
              have h3 := hp_bd (a.2 - z.2); gcongr
          _ = (((n : ℝ) + 1) * (2 * Mϱ' + 6) * Mp * (2 * η) * (1 / 4 : ℝ) ^ n) * (|z.1| ^ 2)⁻¹ := by ring
    have hint_bd : |∫ z in S, (((d₁⁻¹ * deriv ϱ.toFun (z.1 / d₁)) * K1 n z + ϱ.toFun (z.1 / d₁) * K2 n z) *
              p (a.2 - z.2) * (∏ _r : Fin 1, (f a - f (a - z))) * (Z a - Z (a - z)) ^ n -
              ((d₂⁻¹ * deriv ϱ.toFun (z.1 / d₂)) * K1 n z + ϱ.toFun (z.1 / d₂) * K2 n z) *
              p (a.2 - z.2) * (∏ _r : Fin 1, (f a - f (a - z))) * (Z a - Z (a - z)) ^ n)| ≤
        (((n : ℝ) + 1) * (2 * Mϱ' + 6) * Mp * (2 * η) * (1 / 4 : ℝ) ^ n) * (24 * hi / d₁) := by
      rw [← Real.norm_eq_abs]
      refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
      calc ∫ z in S, ‖_‖
          ≤ ∫ z in S, (((n : ℝ) + 1) * (2 * Mϱ' + 6) * Mp * (2 * η) * (1 / 4 : ℝ) ^ n) * tail z :=
            integral_mono_ae ((h_pt_int2 d₁ hd₁ n).1.sub (h_pt_int2 d₂ hd₂ n).1).norm
              (htail_all.1.const_mul _) (hae0.mono fun z hne => hpt z hne)
        _ = (((n : ℝ) + 1) * (2 * Mϱ' + 6) * Mp * (2 * η) * (1 / 4 : ℝ) ^ n) * (24 * hi / d₁) := by
            rw [integral_const_mul, htail_eq]
    calc (2 * π)⁻¹ * |∫ z in S, _ - _|
        ≤ (2 * π)⁻¹ * ((((n : ℝ) + 1) * (2 * Mϱ' + 6) * Mp * (2 * η) * (1 / 4 : ℝ) ^ n) * (24 * hi / d₁)) :=
          mul_le_mul_of_nonneg_left hint_bd (by positivity)
      _ = ((2 * π)⁻¹ * Mp * (2 * η) * (2 * Mϱ' + 6) * (24 * hi / d₁)) * (((n : ℝ) + 1) * (1 / 4 : ℝ) ^ n) := by ring
      _ ≤ ((2 * π)⁻¹ * Mp * (2 * η) * (2 * Mϱ' + 6) * (24 * hi / d₁)) * (2 * (1 / 2 : ℝ) ^ n) :=
          mul_le_mul_of_nonneg_left (nat_succ_mul_inv4_le n) (by positivity)
  have hsum_maj : Summable (fun n : ℕ => ((2 * π)⁻¹ * Mp * (2 * η) * (2 * Mϱ' + 6) * (24 * hi / d₁)) * (2 * (1 / 2 : ℝ) ^ n)) :=
    (summable_geometric_two.mul_left 2).mul_left _
  have hle := (norm_tsum_le_tsum_norm ((hsum_lin2 d₁ hd₁).sub (hsum_lin2 d₂ hd₂)).norm).trans
    (Summable.tsum_le_tsum (fun n => by simpa [Real.norm_eq_abs] using hterm_bd n)
      ((hsum_lin2 d₁ hd₁).sub (hsum_lin2 d₂ hd₂)).norm hsum_maj)
  rw [Real.norm_eq_abs] at hle
  refine hle.trans ?_
  rw [tsum_mul_left, tsum_mul_left, tsum_geometric_two]
  dsimp only [C_out]
  have heq1 : (2 * π)⁻¹ * Mp * (2 * η) * (2 * Mϱ' + 6) * (24 * hi / d₁) * (2 * 2) =
      ((2 * π)⁻¹ * (2 * Mϱ' + 6) * (24 * hi) * η / d₁) * (8 * Mp) := by ring
  have heq2 : (2 * π)⁻¹ * (Mp + 1) * (2 * Mϱ' + 6) * (24 * hi) * 32 * η / d₁ =
      ((2 * π)⁻¹ * (2 * Mϱ' + 6) * (24 * hi) * η / d₁) * (32 * (Mp + 1)) := by ring
  rw [heq1, heq2]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- Uniform `O(1/d₁)` Cauchy bound for `vel1LinCut` and `vel2LinCut` (`4 * (hi + 1) ≤ d₁ ≤ d₂`),
with `C^2` inputs `Z, f` satisfying `‖D^j Z‖ ≤ δ`, `‖D^j f‖ ≤ η` (`j ≤ 2`, `δ + η ≤ 1 / 8`). -/
theorem velLinCut_cauchy_inv (ϱ : GevreyBump) {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi)
    {p : ℝ → ℝ} (hp_cd : ContDiff ℝ ∞ p) (hp_zero : ∀ y, |y| ∉ Ioo lo hi → p y = 0) :
    ∃ C : ℝ, 0 < C ∧
      ∀ d₁ d₂ : ℝ, 4 * (hi + 1) ≤ d₁ → d₁ ≤ d₂ →
      ∀ (Z f : ℝ × ℝ → ℝ) (δ η : ℝ), 0 ≤ δ → 0 ≤ η → δ + η ≤ 1 / 8 →
        ContDiff ℝ (2 : ℕ) Z → (∀ j ≤ 2, ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ j Z q‖ ≤ δ) →
        ContDiff ℝ (2 : ℕ) f → (∀ j ≤ 2, ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ j f q‖ ≤ η) →
        ∀ a : ℝ × ℝ, |a.2| ≤ hi →
          |vel1LinCut ϱ d₁ hi p Z f a - vel1LinCut ϱ d₂ hi p Z f a| ≤ C * η / d₁ ∧
          |vel2LinCut ϱ d₁ hi p Z f a - vel2LinCut ϱ d₂ hi p Z f a| ≤ C * η / d₁ := by
  obtain ⟨C1, hC1, h1⟩ := vel1LinCut_cauchy_inv ϱ hlo hlt hp_cd hp_zero
  obtain ⟨C2, hC2, h2⟩ := vel2LinCut_cauchy_inv ϱ hlo hlt hp_cd hp_zero
  refine ⟨max C1 C2, lt_of_lt_of_le hC1 (le_max_left _ _), fun d₁ d₂ hd₁ hd12 Z f δ η hδ0 hη0 hδη hZ_cd hZ_bd hf_cd hf_bd a ha => ?_⟩
  have hd₁_pos : 0 < d₁ := by linarith [hlo.trans hlt]
  exact ⟨(h1 d₁ d₂ hd₁ hd12 Z f δ η hδ0 hη0 hδη hZ_cd hZ_bd hf_cd hf_bd a ha).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hη0) hd₁_pos.le),
    (h2 d₁ d₂ hd₁ hd12 Z f δ η hδ0 hη0 hδη hZ_cd hZ_bd hf_cd hf_bd a ha).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hη0) hd₁_pos.le)⟩

/-- Uniform-in-`d` `O(ε²)` Taylor expansion of `vel1Cut` and `vel2Cut` around `Z` in direction `f`
(`|ε| ≤ 1`, `4 * (hi + 1) ≤ d`, `‖D^j Z‖ ≤ δ`, `‖D^j f‖ ≤ η`, `δ + η ≤ 1 / 8`). -/
theorem velCut_taylor_sq_bound (ϱ : GevreyBump) {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi)
    {p : ℝ → ℝ} (hp_cd : ContDiff ℝ ∞ p) (hp_zero : ∀ y, |y| ∉ Ioo lo hi → p y = 0) :
    ∃ C : ℝ, 0 < C ∧
      ∀ d : ℝ, 4 * (hi + 1) ≤ d →
      ∀ (Z f : ℝ × ℝ → ℝ) (δ η : ℝ), 0 ≤ δ → 0 ≤ η → δ + η ≤ 1 / 8 →
        ContDiff ℝ (2 : ℕ) Z → (∀ j ≤ 2, ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ j Z q‖ ≤ δ) →
        ContDiff ℝ (2 : ℕ) f → (∀ j ≤ 2, ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ j f q‖ ≤ η) →
        ∀ a : ℝ × ℝ, |a.2| ≤ hi →
        ∀ ε : ℝ, |ε| ≤ 1 →
          |vel1Cut ϱ d hi p (fun q => Z q + ε * f q) a - vel1Cut ϱ d hi p Z a - ε * vel1LinCut ϱ d hi p Z f a| ≤
            C * ε ^ 2 ∧
          |vel2Cut ϱ d hi p (fun q => Z q + ε * f q) a - vel2Cut ϱ d hi p Z a - ε * vel2LinCut ϱ d hi p Z f a| ≤
            C * ε ^ 2 := by
  have hhi_pos : 0 < hi := hlo.trans hlt
  obtain ⟨hϱ'_lt, hϱ'_ge, Mϱ', hMϱ'_nn, hMϱ'⟩ := gevreyBump_deriv_props ϱ
  obtain ⟨Mp, hMp_nn, hMp⟩ := exists_bound_deriv_iterate hlo hlt hp_cd hp_zero 0
  have hp_bd : ∀ y : ℝ, |p y| ≤ Mp := fun y => by simpa using hMp 0 le_rfl y
  let R : ℝ := max 1 (2 * hi)
  have hR_ge1 : 1 ≤ R := le_max_left _ _
  let S : Set (ℝ × ℝ) := (univ : Set ℝ) ×ˢ Icc (-(2 * hi)) (2 * hi)
  have hS_meas : MeasurableSet S := MeasurableSet.univ.prod measurableSet_Icc
  let env : ℝ × ℝ → ℝ := fun z => if rad z ≤ 1 then (rad z)⁻¹ else if |z.1| ≤ 1 then 1 else (|z.1| ^ 2)⁻¹
  have henv_all := SmoothVel.integrable_strip_env (R := R) hR_ge1
  have hS_sub : S ⊆ (univ : Set ℝ) ×ˢ Icc (-R) R :=
    Set.prod_mono Subset.rfl (Icc_subset_Icc (by linarith [le_max_right 1 (2 * hi)]) (le_max_right _ _))
  have henv_intS : IntegrableOn env S volume := henv_all.1.mono_set hS_sub
  have henv_nn : ∀ z, 0 ≤ env z := fun z => by
    dsimp only [env]; split_ifs
    · exact inv_nonneg.2 (rad_nonneg z)
    · exact zero_le_one
    · positivity
  have henv_int_nn : 0 ≤ ∫ z in S, env z := integral_nonneg henv_nn
  let C_out : ℝ := (2 * π)⁻¹ * (Mϱ' + 3) * (Mp + 1) * ((∫ z in S, env z) + 1) * 64
  have hCout_pos : 0 < C_out := by dsimp only [C_out]; positivity
  refine ⟨C_out, hCout_pos, ?_⟩
  intro d hd Z f δ η hδ0 hη0 hδη hZ_cd hZ_bd hf_cd hf_bd a _ha ε hε1
  have hd_pos : 0 < d := by linarith
  have hae0 : ∀ᵐ z : ℝ × ℝ ∂(volume.restrict S), z ≠ (0, 0) :=
    ae_restrict_of_ae (by
      have h0 : volume ({(0, 0)} : Set (ℝ × ℝ)) = 0 := measure_singleton _
      exact mem_ae_iff.2 (by simp [Set.compl_ofPred, h0]))
  let W : ℝ × ℝ → ℝ := fun q => Z q + ε * f q
  have hW_cd : ContDiff ℝ (2 : ℕ) W := hZ_cd.add (contDiff_const.mul hf_cd)
  have hW_bd : ∀ j ≤ 2, ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ j W q‖ ≤ δ + η := fun j hj q => by
    have h1 : iteratedFDeriv ℝ j (fun x => Z x + ε * f x) q =
        iteratedFDeriv ℝ j Z q + iteratedFDeriv ℝ j (fun x => ε * f x) q :=
      iteratedFDeriv_add_apply ((hZ_cd.of_le (Nat.cast_le.2 hj)).contDiffAt)
        (((contDiff_const.mul hf_cd).of_le (Nat.cast_le.2 hj)).contDiffAt)
    have h2 : iteratedFDeriv ℝ j (fun x => ε * f x) q = ε • iteratedFDeriv ℝ j f q := by
      change iteratedFDeriv ℝ j (ε • f) q = ε • iteratedFDeriv ℝ j f q
      exact iteratedFDeriv_const_smul_apply ((hf_cd.of_le (Nat.cast_le.2 hj)).contDiffAt)
    change ‖iteratedFDeriv ℝ j (fun x => Z x + ε * f x) q‖ ≤ δ + η
    rw [h1, h2]
    calc ‖iteratedFDeriv ℝ j Z q + ε • iteratedFDeriv ℝ j f q‖
        ≤ ‖iteratedFDeriv ℝ j Z q‖ + ‖ε • iteratedFDeriv ℝ j f q‖ := norm_add_le _ _
      _ = ‖iteratedFDeriv ℝ j Z q‖ + |ε| * ‖iteratedFDeriv ℝ j f q‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ δ + 1 * η := add_le_add (hZ_bd j hj q) (mul_le_mul hε1 (hf_bd j hj q) (norm_nonneg _) zero_le_one)
      _ = δ + η := by ring
  have hZ_diff : ∀ z : ℝ × ℝ, |Z a - Z (a - z)| ≤ 2 * δ * min 1 (rad z) := fun z => by
    simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using
      norm_iteratedFDeriv_diff_le (m := 0) hδ0 hZ_cd hZ_bd z (j := 0) (Nat.zero_le _) a
  have hf_diff : ∀ z : ℝ × ℝ, |f a - f (a - z)| ≤ 2 * η * min 1 (rad z) := fun z => by
    simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using
      norm_iteratedFDeriv_diff_le (m := 0) hη0 hf_cd hf_bd z (j := 0) (Nat.zero_le _) a
  have hW_diff : ∀ z : ℝ × ℝ, |W a - W (a - z)| ≤ 2 * (δ + η) * min 1 (rad z) := fun z => by
    simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using
      norm_iteratedFDeriv_diff_le (m := 0) (add_nonneg hδ0 hη0) hW_cd hW_bd z (j := 0) (Nat.zero_le _) a
  have h2δη : 2 * (δ + η) ≤ 1 / 4 := by linarith
  have h2δ : 2 * δ ≤ 1 / 4 := by linarith
  have h2η : 2 * η ≤ 1 / 4 := by linarith
  -- Helper: integrability & summability of `velTerm1`, `velTerm2`, `velLin`
  have hK2_pt : ∀ (n : ℕ) (z : ℝ × ℝ), z ≠ 0 →
      |(d⁻¹ * deriv ϱ.toFun (z.1 / d)) * K1 n z + ϱ.toFun (z.1 / d) * K2 n z| * (min 1 (rad z)) ^ (n + 1) ≤
        ((n : ℝ) + 1) * (Mϱ' + 3) * env z := fun n z hne => by
    have hK_bd : |(d⁻¹ * deriv ϱ.toFun (z.1 / d)) * K1 n z + ϱ.toFun (z.1 / d) * K2 n z| ≤
        |d⁻¹ * deriv ϱ.toFun (z.1 / d)| * (rad z)⁻¹ ^ (n + 1) + (3 * (n : ℝ) + 1) * (rad z)⁻¹ ^ (n + 2) := by
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_K1_le n hne) (abs_nonneg _)
      · rw [abs_mul, abs_of_nonneg (ϱ.range _).1]
        exact (mul_le_mul (ϱ.range _).2 (abs_K2_le n hne) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    have h1_part : |d⁻¹ * deriv ϱ.toFun (z.1 / d)| * (rad z)⁻¹ ^ (n + 1) * (min 1 (rad z)) ^ (n + 1) ≤ Mϱ' * env z := by
      by_cases hz1 : |z.1| < d / 2
      · rw [hϱ'_lt _ (by rw [abs_div, abs_of_pos hd_pos, div_lt_iff₀ hd_pos]; linarith), mul_zero, abs_zero, zero_mul, zero_mul]
        exact mul_nonneg hMϱ'_nn (henv_nn z)
      · push Not at hz1
        by_cases hzd : |z.1| ≤ d
        · have hr_ge : |z.1| ≤ rad z := by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg z.2])
          have hr_gt1 : 1 < rad z := by linarith
          have henv_eq : env z = (|z.1| ^ 2)⁻¹ := by
            dsimp only [env]
            rw [ite_eq_right_iff.2 fun h => absurd h (not_le.2 hr_gt1),
              ite_eq_right_iff.2 fun h => absurd h (not_le.2 (by linarith : 1 < |z.1|))]
          have hinv_le : (rad z)⁻¹ ^ (n + 1) ≤ |z.1|⁻¹ := by
            have hr_pos : 0 < rad z := by linarith
            rw [pow_succ]
            exact (mul_le_mul (pow_le_one₀ (inv_nonneg.2 hr_pos.le) (inv_le_one_of_one_le₀ hr_gt1.le))
              (inv_anti₀ (by linarith) hr_ge) (inv_nonneg.2 hr_pos.le) zero_le_one).trans_eq (one_mul _)
          rw [min_eq_left hr_gt1.le, one_pow, mul_one, abs_mul, abs_of_pos (inv_pos.2 hd_pos), henv_eq]
          calc d⁻¹ * |deriv ϱ.toFun (z.1 / d)| * (rad z)⁻¹ ^ (n + 1)
              ≤ |z.1|⁻¹ * Mϱ' * |z.1|⁻¹ :=
                mul_le_mul (mul_le_mul (inv_anti₀ (by linarith) hzd) (hMϱ' _) (abs_nonneg _) (by positivity))
                  hinv_le (by positivity) (by positivity)
            _ = Mϱ' * (|z.1| ^ 2)⁻¹ := by rw [sq, mul_inv]; ring
        · push Not at hzd
          rw [hϱ'_ge _ (by rw [abs_div, abs_of_pos hd_pos, le_div_iff₀ hd_pos]; linarith), mul_zero, abs_zero, zero_mul, zero_mul]
          exact mul_nonneg hMϱ'_nn (henv_nn z)
    have h2_part : (3 * (n : ℝ) + 1) * (rad z)⁻¹ ^ (n + 2) * (min 1 (rad z)) ^ (n + 1) ≤ 3 * ((n : ℝ) + 1) * env z := by
      calc (3 * (n : ℝ) + 1) * (rad z)⁻¹ ^ (n + 2) * (min 1 (rad z)) ^ (n + 1)
          = (3 * (n : ℝ) + 1) * ((rad z)⁻¹ ^ (n + 2) * (min 1 (rad z)) ^ (n + 1)) := by ring
        _ ≤ (3 * ((n : ℝ) + 1)) * env z :=
            mul_le_mul (by linarith) (rad_pow_min_le_env hne)
              (mul_nonneg (pow_nonneg (inv_nonneg.2 (rad_nonneg z)) _) (pow_nonneg (le_min zero_le_one (rad_nonneg z)) _))
              (by positivity)
        _ = 3 * ((n : ℝ) + 1) * env z := by ring
    refine (mul_le_mul_of_nonneg_right hK_bd (pow_nonneg (le_min zero_le_one (rad_nonneg z)) _)).trans ?_
    rw [add_mul]
    have h1le : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hM_nn : 0 ≤ Mϱ' * env z := mul_nonneg hMϱ'_nn (henv_nn z)
    nlinarith
  -- Helper for integrability & summability of `velTerm1` / `velTerm2` for any `Y` with `|ΔY| ≤ (1/4) min 1 (rad z)`
  have hT1_all : ∀ (Y : ℝ × ℝ → ℝ), ContDiff ℝ (2 : ℕ) Y → (∀ z, |Y a - Y (a - z)| ≤ (1 / 4 : ℝ) * min 1 (rad z)) →
      (∀ n : ℕ, IntegrableOn (fun z : ℝ × ℝ => ϱ.toFun (z.1 / d) * K1 (n + 1) z * p (a.2 - z.2) * (Y a - Y (a - z)) ^ (n + 1)) S volume) ∧
      Summable (fun n : ℕ => SmoothVel.velTerm1 hi (fun u => ϱ.toFun (u / d)) p Y n a) := by
    intro Y hY_cd hY_diff
    have hint : ∀ n : ℕ, IntegrableOn (fun z : ℝ × ℝ => ϱ.toFun (z.1 / d) * K1 (n + 1) z * p (a.2 - z.2) * (Y a - Y (a - z)) ^ (n + 1)) S volume ∧
        |SmoothVel.velTerm1 hi (fun u => ϱ.toFun (u / d)) p Y n a| ≤ ((2 * π)⁻¹ * Mp * ∫ z in S, env z) * (1 / 4 : ℝ) ^ (n + 1) := by
      intro n
      have hK := velKern1_props ϱ hlo hlt hd n
      have hm : Measurable (fun z : ℝ × ℝ => ϱ.toFun (z.1 / d) * K1 (n + 1) z * p (a.2 - z.2) * (Y a - Y (a - z)) ^ (n + 1)) :=
        ((hK.2.1.mul (hp_cd.continuous.comp (continuous_const.sub continuous_snd)).measurable).mul
          ((continuous_const.sub (hY_cd.continuous.comp (continuous_const.sub continuous_id))).pow (n + 1)).measurable)
      have hdom : ∀ z : ℝ × ℝ, z ≠ 0 →
          ‖ϱ.toFun (z.1 / d) * K1 (n + 1) z * p (a.2 - z.2) * (Y a - Y (a - z)) ^ (n + 1)‖ ≤
          (Mp * (1 / 4 : ℝ) ^ (n + 1)) * env z := fun z hne => by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg (ϱ.range _).1, abs_pow]
        have hpow : |Y a - Y (a - z)| ^ (n + 1) ≤ (1 / 4 : ℝ) ^ (n + 1) * (min 1 (rad z)) ^ (n + 1) := by
          rw [← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hY_diff z) _
        calc ϱ.toFun (z.1 / d) * |K1 (n + 1) z| * |p (a.2 - z.2)| * |Y a - Y (a - z)| ^ (n + 1)
            ≤ 1 * (rad z)⁻¹ ^ (n + 2) * Mp * ((1 / 4 : ℝ) ^ (n + 1) * (min 1 (rad z)) ^ (n + 1)) := by
              have h1 := (ϱ.range (z.1 / d)).2; have h1' := (ϱ.range (z.1 / d)).1
              have h2 := abs_K1_le (n + 1) hne; have h3 := hp_bd (a.2 - z.2); have hr := rad_nonneg z; gcongr
          _ = (Mp * (1 / 4 : ℝ) ^ (n + 1)) * ((rad z)⁻¹ ^ (n + 2) * (min 1 (rad z)) ^ (n + 1)) := by ring
          _ ≤ (Mp * (1 / 4 : ℝ) ^ (n + 1)) * env z := mul_le_mul_of_nonneg_left (rad_pow_min_le_env hne) (by positivity)
      have hi_n := (henv_intS.const_mul _).mono' hm.aestronglyMeasurable (hae0.mono fun z hne => hdom z hne)
      refine ⟨hi_n, ?_⟩
      dsimp only [SmoothVel.velTerm1]
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 * π)⁻¹)]
      have hni := norm_integral_le_integral_norm
        (f := fun z => ϱ.toFun (z.1 / d) * K1 (n + 1) z * p (a.2 - z.2) * (Y a - Y (a - z)) ^ (n + 1)) (μ := volume.restrict S)
      rw [Real.norm_eq_abs] at hni
      calc (2 * π)⁻¹ * |∫ z in S, ϱ.toFun (z.1 / d) * K1 (n + 1) z * p (a.2 - z.2) * (Y a - Y (a - z)) ^ (n + 1)|
          ≤ (2 * π)⁻¹ * ∫ z in S, ‖ϱ.toFun (z.1 / d) * K1 (n + 1) z * p (a.2 - z.2) * (Y a - Y (a - z)) ^ (n + 1)‖ :=
            mul_le_mul_of_nonneg_left hni (by positivity)
        _ ≤ (2 * π)⁻¹ * ((Mp * (1 / 4 : ℝ) ^ (n + 1)) * ∫ z in S, env z) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [← integral_const_mul]
            exact integral_mono_ae hi_n.norm (henv_intS.const_mul _) (hae0.mono fun z hne => hdom z hne)
        _ = ((2 * π)⁻¹ * Mp * ∫ z in S, env z) * (1 / 4 : ℝ) ^ (n + 1) := by ring
    refine ⟨fun n => (hint n).1, Summable.of_norm_bounded
      (g := fun n : ℕ => ((2 * π)⁻¹ * Mp * ∫ z in S, env z) * (1 / 4 : ℝ) ^ (n + 1)) ?_ (fun n => by simpa [Real.norm_eq_abs] using (hint n).2)⟩
    have hgeom := summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num)
    exact (hgeom.comp_injective (fun _ _ h => Nat.succ.inj h)).mul_left _
  have hT2_all : ∀ (Y : ℝ × ℝ → ℝ), ContDiff ℝ (2 : ℕ) Y → (∀ z, |Y a - Y (a - z)| ≤ (1 / 4 : ℝ) * min 1 (rad z)) →
      (∀ n : ℕ, IntegrableOn (fun z : ℝ × ℝ => (d⁻¹ * deriv ϱ.toFun (z.1 / d) * K1 n z + ϱ.toFun (z.1 / d) * K2 n z) *
        p (a.2 - z.2) * (Y a - Y (a - z)) ^ (n + 1)) S volume) ∧
      Summable (fun n : ℕ => SmoothVel.velTerm2 hi (fun u => ϱ.toFun (u / d)) (fun u => d⁻¹ * deriv ϱ.toFun (u / d)) p Y n a) := by
    intro Y hY_cd hY_diff
    have hint : ∀ n : ℕ, IntegrableOn (fun z : ℝ × ℝ => (d⁻¹ * deriv ϱ.toFun (z.1 / d) * K1 n z + ϱ.toFun (z.1 / d) * K2 n z) *
        p (a.2 - z.2) * (Y a - Y (a - z)) ^ (n + 1)) S volume ∧
        |SmoothVel.velTerm2 hi (fun u => ϱ.toFun (u / d)) (fun u => d⁻¹ * deriv ϱ.toFun (u / d)) p Y n a| ≤
        ((2 * π)⁻¹ * (Mϱ' + 3) * Mp * ∫ z in S, env z) * (1 / 4 : ℝ) ^ (n + 1) := by
      intro n
      obtain ⟨_, _, _, _, hK2_m, _, _, _, _, _, _, _⟩ := velKern2_props ϱ hlo hlt hd n
      have hm : Measurable (fun z : ℝ × ℝ => (d⁻¹ * deriv ϱ.toFun (z.1 / d) * K1 n z + ϱ.toFun (z.1 / d) * K2 n z) *
          p (a.2 - z.2) * (Y a - Y (a - z)) ^ (n + 1)) :=
        ((hK2_m.mul (hp_cd.continuous.comp (continuous_const.sub continuous_snd)).measurable).mul
          ((continuous_const.sub (hY_cd.continuous.comp (continuous_const.sub continuous_id))).pow (n + 1)).measurable)
      have hdom : ∀ z : ℝ × ℝ, z ≠ 0 →
          ‖(d⁻¹ * deriv ϱ.toFun (z.1 / d) * K1 n z + ϱ.toFun (z.1 / d) * K2 n z) * p (a.2 - z.2) * (Y a - Y (a - z)) ^ (n + 1)‖ ≤
          (((n : ℝ) + 1) * (Mϱ' + 3) * Mp * (1 / 4 : ℝ) ^ (n + 1)) * env z := fun z hne => by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow]
        have hpow : |Y a - Y (a - z)| ^ (n + 1) ≤ (1 / 4 : ℝ) ^ (n + 1) * (min 1 (rad z)) ^ (n + 1) := by
          rw [← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hY_diff z) _
        calc |(d⁻¹ * deriv ϱ.toFun (z.1 / d)) * K1 n z + ϱ.toFun (z.1 / d) * K2 n z| * |p (a.2 - z.2)| * |Y a - Y (a - z)| ^ (n + 1)
            ≤ |(d⁻¹ * deriv ϱ.toFun (z.1 / d)) * K1 n z + ϱ.toFun (z.1 / d) * K2 n z| * Mp * ((1 / 4 : ℝ) ^ (n + 1) * (min 1 (rad z)) ^ (n + 1)) := by
              have h3 := hp_bd (a.2 - z.2); gcongr
          _ = (Mp * (1 / 4 : ℝ) ^ (n + 1)) * (|(d⁻¹ * deriv ϱ.toFun (z.1 / d)) * K1 n z + ϱ.toFun (z.1 / d) * K2 n z| * (min 1 (rad z)) ^ (n + 1)) := by ring
          _ ≤ (Mp * (1 / 4 : ℝ) ^ (n + 1)) * (((n : ℝ) + 1) * (Mϱ' + 3) * env z) :=
              mul_le_mul_of_nonneg_left (hK2_pt n z hne) (by positivity)
          _ = (((n : ℝ) + 1) * (Mϱ' + 3) * Mp * (1 / 4 : ℝ) ^ (n + 1)) * env z := by ring
      have hi_n := (henv_intS.const_mul _).mono' hm.aestronglyMeasurable (hae0.mono fun z hne => hdom z hne)
      refine ⟨hi_n, ?_⟩
      dsimp only [SmoothVel.velTerm2]
      rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < (2 * π)⁻¹),
        abs_of_pos (by positivity : (0 : ℝ) < ((n + 1 : ℝ)⁻¹))]
      have hcancel : ((n + 1 : ℝ)⁻¹) * ((n : ℝ) + 1) = 1 := inv_mul_cancel₀ (by positivity)
      calc (2 * π)⁻¹ * ((n + 1 : ℝ)⁻¹) * |∫ z in S, _|
          ≤ (2 * π)⁻¹ * ((n + 1 : ℝ)⁻¹) * ((((n : ℝ) + 1) * (Mϱ' + 3) * Mp * (1 / 4 : ℝ) ^ (n + 1)) * ∫ z in S, env z) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [← Real.norm_eq_abs]
            refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
            rw [← integral_const_mul]
            exact integral_mono_ae hi_n.norm (henv_intS.const_mul _) (hae0.mono fun z hne => hdom z hne)
        _ = (2 * π)⁻¹ * (((n + 1 : ℝ)⁻¹) * ((n : ℝ) + 1)) * (Mϱ' + 3) * Mp * (∫ z in S, env z) * (1 / 4 : ℝ) ^ (n + 1) := by ring
        _ = ((2 * π)⁻¹ * (Mϱ' + 3) * Mp * ∫ z in S, env z) * (1 / 4 : ℝ) ^ (n + 1) := by rw [hcancel, mul_one]
    refine ⟨fun n => (hint n).1, Summable.of_norm_bounded
      (g := fun n : ℕ => ((2 * π)⁻¹ * (Mϱ' + 3) * Mp * ∫ z in S, env z) * (1 / 4 : ℝ) ^ (n + 1)) ?_ (fun n => by simpa [Real.norm_eq_abs] using (hint n).2)⟩
    have hgeom := summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num)
    exact (hgeom.comp_injective (fun _ _ h => Nat.succ.inj h)).mul_left _
  have hW_diff4 : ∀ z, |W a - W (a - z)| ≤ (1 / 4 : ℝ) * min 1 (rad z) := fun z =>
    (hW_diff z).trans (mul_le_mul_of_nonneg_right h2δη (le_min zero_le_one (rad_nonneg z)))
  have hZ_diff4 : ∀ z, |Z a - Z (a - z)| ≤ (1 / 4 : ℝ) * min 1 (rad z) := fun z =>
    (hZ_diff z).trans (mul_le_mul_of_nonneg_right h2δ (le_min zero_le_one (rad_nonneg z)))
  have hL1_all : (∀ n : ℕ, IntegrableOn (fun z : ℝ × ℝ => (ϱ.toFun (z.1 / d) * K1 (n + 1) z) * p (a.2 - z.2) *
        (∏ _r : Fin 1, (f a - f (a - z))) * (Z a - Z (a - z)) ^ n) S volume) ∧
      Summable (fun n : ℕ => ((n + 1 : ℝ) * (2 * π)⁻¹) *
        multiKernOp hi (fun z => ϱ.toFun (z.1 / d) * K1 (n + 1) z) p (fun _ : Fin 1 => f) n Z a) := by
    have hint : ∀ n : ℕ, IntegrableOn (fun z : ℝ × ℝ => (ϱ.toFun (z.1 / d) * K1 (n + 1) z) * p (a.2 - z.2) *
          (∏ _r : Fin 1, (f a - f (a - z))) * (Z a - Z (a - z)) ^ n) S volume ∧
        |((n + 1 : ℝ) * (2 * π)⁻¹) * multiKernOp hi (fun z => ϱ.toFun (z.1 / d) * K1 (n + 1) z) p (fun _ : Fin 1 => f) n Z a| ≤
        ((2 * π)⁻¹ * Mp * ∫ z in S, env z) * (((n : ℝ) + 1) * (1 / 4 : ℝ) ^ (n + 1)) := by
      intro n
      have hK := velKern1_props ϱ hlo hlt hd n
      have hm : Measurable (fun z : ℝ × ℝ => (ϱ.toFun (z.1 / d) * K1 (n + 1) z) * p (a.2 - z.2) *
          (∏ _r : Fin 1, (f a - f (a - z))) * (Z a - Z (a - z)) ^ n) :=
        (((hK.2.1.mul (hp_cd.continuous.comp (continuous_const.sub continuous_snd)).measurable).mul
          (Finset.measurable_prod _ fun _ _ => (continuous_const.sub (hf_cd.continuous.comp (continuous_const.sub continuous_id))).measurable)).mul
          ((continuous_const.sub (hZ_cd.continuous.comp (continuous_const.sub continuous_id))).pow n).measurable)
      have hdom : ∀ z : ℝ × ℝ, z ≠ 0 →
          ‖(ϱ.toFun (z.1 / d) * K1 (n + 1) z) * p (a.2 - z.2) * (∏ _r : Fin 1, (f a - f (a - z))) * (Z a - Z (a - z)) ^ n‖ ≤
          (Mp * (1 / 4 : ℝ) ^ (n + 1)) * env z := fun z hne => by
        rw [Real.norm_eq_abs, Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_one,
          abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg (ϱ.range _).1, abs_pow]
        have hf4 : |f a - f (a - z)| ≤ (1 / 4 : ℝ) * min 1 (rad z) :=
          (hf_diff z).trans (mul_le_mul_of_nonneg_right h2η (le_min zero_le_one (rad_nonneg z)))
        have hZ4 : |Z a - Z (a - z)| ^ n ≤ (1 / 4 : ℝ) ^ n * (min 1 (rad z)) ^ n := by
          rw [← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hZ_diff4 z) n
        calc ϱ.toFun (z.1 / d) * |K1 (n + 1) z| * |p (a.2 - z.2)| * |f a - f (a - z)| * |Z a - Z (a - z)| ^ n
            ≤ 1 * (rad z)⁻¹ ^ (n + 2) * Mp * ((1 / 4 : ℝ) * min 1 (rad z)) * ((1 / 4 : ℝ) ^ n * (min 1 (rad z)) ^ n) := by
              have h1 := (ϱ.range (z.1 / d)).2; have h1' := (ϱ.range (z.1 / d)).1
              have h2 := abs_K1_le (n + 1) hne; have h3 := hp_bd (a.2 - z.2); have hr := rad_nonneg z; gcongr
          _ = (Mp * (1 / 4 : ℝ) ^ (n + 1)) * ((rad z)⁻¹ ^ (n + 2) * (min 1 (rad z)) ^ (n + 1)) := by
              rw [pow_succ', pow_succ']; ring
          _ ≤ (Mp * (1 / 4 : ℝ) ^ (n + 1)) * env z := mul_le_mul_of_nonneg_left (rad_pow_min_le_env hne) (by positivity)
      have hi_n := (henv_intS.const_mul _).mono' hm.aestronglyMeasurable (hae0.mono fun z hne => hdom z hne)
      refine ⟨hi_n, ?_⟩
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (n + 1 : ℝ) * (2 * π)⁻¹)]
      dsimp only [multiKernOp]
      calc ((n : ℝ) + 1) * (2 * π)⁻¹ * |∫ z in S, _|
          ≤ ((n : ℝ) + 1) * (2 * π)⁻¹ * ((Mp * (1 / 4 : ℝ) ^ (n + 1)) * ∫ z in S, env z) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [← Real.norm_eq_abs]
            refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
            rw [← integral_const_mul]
            exact integral_mono_ae hi_n.norm (henv_intS.const_mul _) (hae0.mono fun z hne => hdom z hne)
        _ = ((2 * π)⁻¹ * Mp * ∫ z in S, env z) * (((n : ℝ) + 1) * (1 / 4 : ℝ) ^ (n + 1)) := by ring
    refine ⟨fun n => (hint n).1, Summable.of_norm_bounded
      (g := fun n : ℕ => ((2 * π)⁻¹ * Mp * ∫ z in S, env z) * (2 * (1 / 2 : ℝ) ^ n))
      ((summable_geometric_two.mul_left 2).mul_left _) fun n => ?_⟩
    rw [Real.norm_eq_abs]
    refine (hint n).2.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have h1 : (n : ℝ) + 1 ≤ 2 * (2 : ℝ) ^ n := by
      have := nat_le_two_pow n; have : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num); linarith
    calc ((n : ℝ) + 1) * (1 / 4 : ℝ) ^ (n + 1)
        ≤ ((n : ℝ) + 1) * (1 / 4 : ℝ) ^ n := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.le_succ n)) (by positivity)
      _ ≤ (2 * (2 : ℝ) ^ n) * (1 / 4 : ℝ) ^ n := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = 2 * (1 / 2 : ℝ) ^ n := by rw [mul_assoc, ← mul_pow]; norm_num
  have hL2_all : (∀ n : ℕ, IntegrableOn (fun z : ℝ × ℝ => ((d⁻¹ * deriv ϱ.toFun (z.1 / d)) * K1 n z + ϱ.toFun (z.1 / d) * K2 n z) *
        p (a.2 - z.2) * (∏ _r : Fin 1, (f a - f (a - z))) * (Z a - Z (a - z)) ^ n) S volume) ∧
      Summable (fun n : ℕ => (-(2 * π)⁻¹) *
        multiKernOp hi (fun z => (d⁻¹ * deriv ϱ.toFun (z.1 / d)) * K1 n z + ϱ.toFun (z.1 / d) * K2 n z)
          p (fun _ : Fin 1 => f) n Z a) := by
    have hint : ∀ n : ℕ, IntegrableOn (fun z : ℝ × ℝ => ((d⁻¹ * deriv ϱ.toFun (z.1 / d)) * K1 n z + ϱ.toFun (z.1 / d) * K2 n z) *
          p (a.2 - z.2) * (∏ _r : Fin 1, (f a - f (a - z))) * (Z a - Z (a - z)) ^ n) S volume ∧
        |(-(2 * π)⁻¹) * multiKernOp hi (fun z => (d⁻¹ * deriv ϱ.toFun (z.1 / d)) * K1 n z + ϱ.toFun (z.1 / d) * K2 n z)
          p (fun _ : Fin 1 => f) n Z a| ≤
        ((2 * π)⁻¹ * (Mϱ' + 3) * Mp * ∫ z in S, env z) * (((n : ℝ) + 1) * (1 / 4 : ℝ) ^ (n + 1)) := by
      intro n
      obtain ⟨_, _, _, _, hK2_m, _, _, _, _, _, _, _⟩ := velKern2_props ϱ hlo hlt hd n
      have hm : Measurable (fun z : ℝ × ℝ => ((d⁻¹ * deriv ϱ.toFun (z.1 / d)) * K1 n z + ϱ.toFun (z.1 / d) * K2 n z) *
          p (a.2 - z.2) * (∏ _r : Fin 1, (f a - f (a - z))) * (Z a - Z (a - z)) ^ n) :=
        (((hK2_m.mul (hp_cd.continuous.comp (continuous_const.sub continuous_snd)).measurable).mul
          (Finset.measurable_prod _ fun _ _ => (continuous_const.sub (hf_cd.continuous.comp (continuous_const.sub continuous_id))).measurable)).mul
          ((continuous_const.sub (hZ_cd.continuous.comp (continuous_const.sub continuous_id))).pow n).measurable)
      have hdom : ∀ z : ℝ × ℝ, z ≠ 0 →
          ‖((d⁻¹ * deriv ϱ.toFun (z.1 / d)) * K1 n z + ϱ.toFun (z.1 / d) * K2 n z) * p (a.2 - z.2) *
            (∏ _r : Fin 1, (f a - f (a - z))) * (Z a - Z (a - z)) ^ n‖ ≤
          (((n : ℝ) + 1) * (Mϱ' + 3) * Mp * (1 / 4 : ℝ) ^ (n + 1)) * env z := fun z hne => by
        rw [Real.norm_eq_abs, Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_one,
          abs_mul, abs_mul, abs_mul, abs_pow]
        have hf4 : |f a - f (a - z)| ≤ (1 / 4 : ℝ) * min 1 (rad z) :=
          (hf_diff z).trans (mul_le_mul_of_nonneg_right h2η (le_min zero_le_one (rad_nonneg z)))
        have hZ4 : |Z a - Z (a - z)| ^ n ≤ (1 / 4 : ℝ) ^ n * (min 1 (rad z)) ^ n := by
          rw [← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hZ_diff4 z) n
        calc |(d⁻¹ * deriv ϱ.toFun (z.1 / d)) * K1 n z + ϱ.toFun (z.1 / d) * K2 n z| *
              |p (a.2 - z.2)| * |f a - f (a - z)| * |Z a - Z (a - z)| ^ n
            ≤ |(d⁻¹ * deriv ϱ.toFun (z.1 / d)) * K1 n z + ϱ.toFun (z.1 / d) * K2 n z| *
                Mp * ((1 / 4 : ℝ) * min 1 (rad z)) * ((1 / 4 : ℝ) ^ n * (min 1 (rad z)) ^ n) := by
              have h3 := hp_bd (a.2 - z.2); have hr := rad_nonneg z; gcongr
          _ = (Mp * (1 / 4 : ℝ) ^ (n + 1)) *
                (|(d⁻¹ * deriv ϱ.toFun (z.1 / d)) * K1 n z + ϱ.toFun (z.1 / d) * K2 n z| * (min 1 (rad z)) ^ (n + 1)) := by
              rw [pow_succ', pow_succ']; ring
          _ ≤ (Mp * (1 / 4 : ℝ) ^ (n + 1)) * (((n : ℝ) + 1) * (Mϱ' + 3) * env z) :=
              mul_le_mul_of_nonneg_left (hK2_pt n z hne) (by positivity)
          _ = (((n : ℝ) + 1) * (Mϱ' + 3) * Mp * (1 / 4 : ℝ) ^ (n + 1)) * env z := by ring
      have hi_n := (henv_intS.const_mul _).mono' hm.aestronglyMeasurable (hae0.mono fun z hne => hdom z hne)
      refine ⟨hi_n, ?_⟩
      rw [abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < (2 * π)⁻¹)]
      dsimp only [multiKernOp]
      calc (2 * π)⁻¹ * |∫ z in S, _|
          ≤ (2 * π)⁻¹ * ((((n : ℝ) + 1) * (Mϱ' + 3) * Mp * (1 / 4 : ℝ) ^ (n + 1)) * ∫ z in S, env z) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [← Real.norm_eq_abs]
            refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
            rw [← integral_const_mul]
            exact integral_mono_ae hi_n.norm (henv_intS.const_mul _) (hae0.mono fun z hne => hdom z hne)
        _ = ((2 * π)⁻¹ * (Mϱ' + 3) * Mp * ∫ z in S, env z) * (((n : ℝ) + 1) * (1 / 4 : ℝ) ^ (n + 1)) := by ring
    refine ⟨fun n => (hint n).1, Summable.of_norm_bounded
      (g := fun n : ℕ => ((2 * π)⁻¹ * (Mϱ' + 3) * Mp * ∫ z in S, env z) * (2 * (1 / 2 : ℝ) ^ n))
      ((summable_geometric_two.mul_left 2).mul_left _) fun n => ?_⟩
    rw [Real.norm_eq_abs]
    refine (hint n).2.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have h1 : (n : ℝ) + 1 ≤ 2 * (2 : ℝ) ^ n := by
      have := nat_le_two_pow n; have : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num); linarith
    calc ((n : ℝ) + 1) * (1 / 4 : ℝ) ^ (n + 1)
        ≤ ((n : ℝ) + 1) * (1 / 4 : ℝ) ^ n := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.le_succ n)) (by positivity)
      _ ≤ (2 * (2 : ℝ) ^ n) * (1 / 4 : ℝ) ^ n := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = 2 * (1 / 2 : ℝ) ^ n := by rw [mul_assoc, ← mul_pow]; norm_num
  -- Pointwise Taylor bound on `(ΔZ + ε Δf)^(n+1) - ΔZ^(n+1) - ε (n+1) Δf ΔZ^n`
  have htay_pt : ∀ (n : ℕ) (z : ℝ × ℝ),
      |(W a - W (a - z)) ^ (n + 1) - (Z a - Z (a - z)) ^ (n + 1) -
          ε * ((n : ℝ) + 1) * (f a - f (a - z)) * (Z a - Z (a - z)) ^ n| ≤
        ((n : ℝ) + 1) * (n : ℝ) * ε ^ 2 * (1 / 4 : ℝ) ^ (n + 1) * (min 1 (rad z)) ^ (n + 1) := fun n z => by
    have hW_eq : W a - W (a - z) = (Z a - Z (a - z)) + ε * (f a - f (a - z)) := by dsimp only [W]; ring
    rw [hW_eq]
    have hrew : ε * ((n : ℝ) + 1) * (f a - f (a - z)) * (Z a - Z (a - z)) ^ n =
        ((n : ℝ) + 1) * (ε * (f a - f (a - z))) * (Z a - Z (a - z)) ^ n := by ring
    rw [hrew]
    refine (pow_sub_pow_sub_lin_bound (Z a - Z (a - z)) (ε * (f a - f (a - z))) n).trans ?_
    cases n with
    | zero => simp
    | succ m =>
      rw [Nat.add_sub_cancel]
      have hsq : (ε * (f a - f (a - z))) ^ 2 ≤ ε ^ 2 * ((1 / 4 : ℝ) * min 1 (rad z)) ^ 2 := by
        rw [mul_pow, ← sq_abs (f a - f (a - z))]
        have hf4 : |f a - f (a - z)| ≤ (1 / 4 : ℝ) * min 1 (rad z) :=
          (hf_diff z).trans (mul_le_mul_of_nonneg_right h2η (le_min zero_le_one (rad_nonneg z)))
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hf4 2) (sq_nonneg ε)
      have hsum_le : |Z a - Z (a - z)| + |ε * (f a - f (a - z))| ≤ (1 / 4 : ℝ) * min 1 (rad z) := by
        rw [abs_mul]
        calc |Z a - Z (a - z)| + |ε| * |f a - f (a - z)|
            ≤ 2 * δ * min 1 (rad z) + 1 * (2 * η * min 1 (rad z)) :=
              add_le_add (hZ_diff z) (mul_le_mul hε1 (hf_diff z) (abs_nonneg _) zero_le_one)
          _ = 2 * (δ + η) * min 1 (rad z) := by ring
          _ ≤ (1 / 4 : ℝ) * min 1 (rad z) := mul_le_mul_of_nonneg_right h2δη (le_min zero_le_one (rad_nonneg z))
      have hpow : (|Z a - Z (a - z)| + |ε * (f a - f (a - z))|) ^ m ≤ ((1 / 4 : ℝ) * min 1 (rad z)) ^ m :=
        pow_le_pow_left₀ (by positivity) hsum_le m
      calc (((m + 1 : ℕ) : ℝ) + 1) * ((m + 1 : ℕ) : ℝ) * (ε * (f a - f (a - z))) ^ 2 *
            (|Z a - Z (a - z)| + |ε * (f a - f (a - z))|) ^ m
          ≤ (((m + 1 : ℕ) : ℝ) + 1) * ((m + 1 : ℕ) : ℝ) * (ε ^ 2 * ((1 / 4 : ℝ) * min 1 (rad z)) ^ 2) *
              ((1 / 4 : ℝ) * min 1 (rad z)) ^ m := by gcongr
        _ = (((m + 1 : ℕ) : ℝ) + 1) * ((m + 1 : ℕ) : ℝ) * ε ^ 2 *
              (((1 / 4 : ℝ) * min 1 (rad z)) ^ 2 * ((1 / 4 : ℝ) * min 1 (rad z)) ^ m) := by ring
        _ = (((m + 1 : ℕ) : ℝ) + 1) * ((m + 1 : ℕ) : ℝ) * ε ^ 2 * (1 / 4 : ℝ) ^ (m + 2) * (min 1 (rad z)) ^ (m + 2) := by
            rw [← pow_add, show 2 + m = m + 2 by omega, mul_pow]; ring
  have hpoly_le : ∀ n : ℕ, ((n : ℝ) + 1) * (n : ℝ) * (1 / 4 : ℝ) ^ (n + 1) ≤ 16 * (1 / 2 : ℝ) ^ n := fun n => by
    have h1 : (n : ℝ) + 1 ≤ 2 * (2 : ℝ) ^ n := by
      have := nat_le_two_pow n; have : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num); linarith
    have h2 : (n : ℝ) ≤ (2 : ℝ) ^ n := nat_le_two_pow n
    have h3 : ((n : ℝ) + 1) * (n : ℝ) ≤ 2 * (4 : ℝ) ^ n := by
      calc ((n : ℝ) + 1) * (n : ℝ) ≤ (2 * (2 : ℝ) ^ n) * (2 : ℝ) ^ n :=
            mul_le_mul h1 h2 (Nat.cast_nonneg _) (by positivity)
        _ = 2 * ((2 : ℝ) * 2) ^ n := by rw [mul_assoc, ← mul_pow]
        _ = 2 * (4 : ℝ) ^ n := by norm_num
    -- Even better: `(1 / 4)^(n+1)` only cancels `4^n` to `1`, not `(1/2)^n`! Use `((n+1)*n) ≤ 2 * 4^n`? Wait: we need `(2^(n/2))`!
    -- Elementary bound: `k^2 ≤ 16 * (3/2)^k` or simpler `((n+1)*n) ≤ 16 * 2^n` for ALL `n : ℕ`!
    have hsq2 : ∀ m : ℕ, ((m : ℝ) + 1) * (m : ℝ) ≤ 16 * (2 : ℝ) ^ m := by
      intro m
      induction m with
      | zero => norm_num
      | succ m ih =>
        by_cases hm : m ≤ 4
        · interval_cases m <;> norm_num
        · push_cast
          have hm5 : (5 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 5 ≤ m by omega)
          have hstep : ((m : ℝ) + 1 + 1) * ((m : ℝ) + 1) ≤ 2 * (((m : ℝ) + 1) * (m : ℝ)) := by nlinarith
          rw [pow_succ]; linarith
    calc ((n : ℝ) + 1) * (n : ℝ) * (1 / 4 : ℝ) ^ (n + 1)
        ≤ (16 * (2 : ℝ) ^ n) * (1 / 4 : ℝ) ^ n :=
          mul_le_mul (hsq2 n) (pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.le_succ n)) (by positivity) (by positivity)
      _ = 16 * (2 * (1 / 4 : ℝ)) ^ n := by rw [mul_assoc, ← mul_pow]
      _ = 16 * (1 / 2 : ℝ) ^ n := by norm_num
  have hT1W := hT1_all W hW_cd hW_diff4
  have hT1Z := hT1_all Z hZ_cd hZ_diff4
  have hT2W := hT2_all W hW_cd hW_diff4
  have hT2Z := hT2_all Z hZ_cd hZ_diff4
  constructor
  · dsimp only [vel1Cut, vel1LinCut]
    rw [← tsum_mul_left, ← hT1W.2.tsum_sub hT1Z.2, ← (hT1W.2.sub hT1Z.2).tsum_sub (hL1_all.2.mul_left ε)]
    have hsum_all : Summable (fun n : ℕ =>
        SmoothVel.velTerm1 hi (fun u => ϱ.toFun (u / d)) p W n a -
        SmoothVel.velTerm1 hi (fun u => ϱ.toFun (u / d)) p Z n a -
        ε * (((n + 1 : ℝ) * (2 * π)⁻¹) *
          multiKernOp hi (fun z => ϱ.toFun (z.1 / d) * K1 (n + 1) z) p (fun _ : Fin 1 => f) n Z a)) :=
      (hT1W.2.sub hT1Z.2).sub (hL1_all.2.mul_left ε)
    have hterm_bd : ∀ n : ℕ, |SmoothVel.velTerm1 hi (fun u => ϱ.toFun (u / d)) p W n a -
        SmoothVel.velTerm1 hi (fun u => ϱ.toFun (u / d)) p Z n a -
        ε * (((n + 1 : ℝ) * (2 * π)⁻¹) *
          multiKernOp hi (fun z => ϱ.toFun (z.1 / d) * K1 (n + 1) z) p (fun _ : Fin 1 => f) n Z a)| ≤
        ((2 * π)⁻¹ * Mp * (∫ z in S, env z) * ε ^ 2) * (16 * (1 / 2 : ℝ) ^ n) := by
      intro n
      dsimp only [SmoothVel.velTerm1, multiKernOp]
      have hcomb : (2 * π)⁻¹ * (∫ z in S, ϱ.toFun (z.1 / d) * K1 (n + 1) z * p (a.2 - z.2) * (W a - W (a - z)) ^ (n + 1)) -
          (2 * π)⁻¹ * (∫ z in S, ϱ.toFun (z.1 / d) * K1 (n + 1) z * p (a.2 - z.2) * (Z a - Z (a - z)) ^ (n + 1)) -
          ε * (((n + 1 : ℝ) * (2 * π)⁻¹) * (∫ z in S, ϱ.toFun (z.1 / d) * K1 (n + 1) z * p (a.2 - z.2) *
            (∏ _r : Fin 1, (f a - f (a - z))) * (Z a - Z (a - z)) ^ n)) =
          (2 * π)⁻¹ * ∫ z in S, ϱ.toFun (z.1 / d) * K1 (n + 1) z * p (a.2 - z.2) *
            ((W a - W (a - z)) ^ (n + 1) - (Z a - Z (a - z)) ^ (n + 1) -
              ε * ((n : ℝ) + 1) * (f a - f (a - z)) * (Z a - Z (a - z)) ^ n) := by
        rw [← mul_sub, ← integral_sub (hT1W.1 n) (hT1Z.1 n)]
        have hsub1 : IntegrableOn (fun z => ϱ.toFun (z.1 / d) * K1 (n + 1) z * p (a.2 - z.2) * (W a - W (a - z)) ^ (n + 1) -
            ϱ.toFun (z.1 / d) * K1 (n + 1) z * p (a.2 - z.2) * (Z a - Z (a - z)) ^ (n + 1)) S volume :=
          (hT1W.1 n).sub (hT1Z.1 n)
        rw [show ε * (((n + 1 : ℝ) * (2 * π)⁻¹) * ∫ z in S, _) =
            (2 * π)⁻¹ * ∫ z in S, (ε * ((n : ℝ) + 1)) * (ϱ.toFun (z.1 / d) * K1 (n + 1) z * p (a.2 - z.2) *
              (∏ _r : Fin 1, (f a - f (a - z))) * (Z a - Z (a - z)) ^ n) by rw [integral_const_mul]; ring,
          ← mul_sub, ← integral_sub hsub1 ((hL1_all.1 n).const_mul (ε * ((n : ℝ) + 1)))]
        congr 1; refine setIntegral_congr_ae hS_meas (Eventually.of_forall fun z _ => ?_)
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_one]; ring
      rw [hcomb, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 * π)⁻¹)]
      have hdom : ∀ z : ℝ × ℝ, z ≠ 0 →
          ‖ϱ.toFun (z.1 / d) * K1 (n + 1) z * p (a.2 - z.2) *
            ((W a - W (a - z)) ^ (n + 1) - (Z a - Z (a - z)) ^ (n + 1) -
              ε * ((n : ℝ) + 1) * (f a - f (a - z)) * (Z a - Z (a - z)) ^ n)‖ ≤
          (Mp * ((n : ℝ) + 1) * (n : ℝ) * ε ^ 2 * (1 / 4 : ℝ) ^ (n + 1)) * env z := fun z hne => by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg (ϱ.range _).1]
        calc ϱ.toFun (z.1 / d) * |K1 (n + 1) z| * |p (a.2 - z.2)| * |_|
            ≤ 1 * (rad z)⁻¹ ^ (n + 2) * Mp * (((n : ℝ) + 1) * (n : ℝ) * ε ^ 2 * (1 / 4 : ℝ) ^ (n + 1) * (min 1 (rad z)) ^ (n + 1)) := by
              have h1 := (ϱ.range (z.1 / d)).2; have h1' := (ϱ.range (z.1 / d)).1
              have h2 := abs_K1_le (n + 1) hne; have h3 := hp_bd (a.2 - z.2)
              have h4 := htay_pt n z; have hr := rad_nonneg z; gcongr
          _ = (Mp * ((n : ℝ) + 1) * (n : ℝ) * ε ^ 2 * (1 / 4 : ℝ) ^ (n + 1)) * ((rad z)⁻¹ ^ (n + 2) * (min 1 (rad z)) ^ (n + 1)) := by ring
          _ ≤ (Mp * ((n : ℝ) + 1) * (n : ℝ) * ε ^ 2 * (1 / 4 : ℝ) ^ (n + 1)) * env z :=
              mul_le_mul_of_nonneg_left (rad_pow_min_le_env hne) (by positivity)
      have hint_in : IntegrableOn (fun z : ℝ × ℝ => ϱ.toFun (z.1 / d) * K1 (n + 1) z * p (a.2 - z.2) *
            ((W a - W (a - z)) ^ (n + 1) - (Z a - Z (a - z)) ^ (n + 1) -
              ε * ((n : ℝ) + 1) * (f a - f (a - z)) * (Z a - Z (a - z)) ^ n)) S volume := by
        refine (((hT1W.1 n).sub (hT1Z.1 n)).sub ((hL1_all.1 n).const_mul (ε * ((n : ℝ) + 1)))).congr_fun (fun z _ => ?_) hS_meas
        simp only [Pi.sub_apply, Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_one]; ring
      calc (2 * π)⁻¹ * |∫ z in S, _|
          ≤ (2 * π)⁻¹ * ((Mp * ((n : ℝ) + 1) * (n : ℝ) * ε ^ 2 * (1 / 4 : ℝ) ^ (n + 1)) * ∫ z in S, env z) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [← Real.norm_eq_abs]
            refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
            rw [← integral_const_mul]
            exact integral_mono_ae hint_in.norm (henv_intS.const_mul _) (hae0.mono fun z hne => hdom z hne)
        _ = ((2 * π)⁻¹ * Mp * (∫ z in S, env z) * ε ^ 2) * (((n : ℝ) + 1) * (n : ℝ) * (1 / 4 : ℝ) ^ (n + 1)) := by ring
        _ ≤ ((2 * π)⁻¹ * Mp * (∫ z in S, env z) * ε ^ 2) * (16 * (1 / 2 : ℝ) ^ n) :=
            mul_le_mul_of_nonneg_left (hpoly_le n) (by positivity)
    have hsum_maj : Summable (fun n : ℕ => ((2 * π)⁻¹ * Mp * (∫ z in S, env z) * ε ^ 2) * (16 * (1 / 2 : ℝ) ^ n)) :=
      (summable_geometric_two.mul_left 16).mul_left _
    have hle := (norm_tsum_le_tsum_norm hsum_all.norm).trans
      (Summable.tsum_le_tsum (fun n => by simpa [Real.norm_eq_abs] using hterm_bd n) hsum_all.norm hsum_maj)
    rw [Real.norm_eq_abs] at hle
    refine hle.trans ?_
    rw [tsum_mul_left, tsum_mul_left, tsum_geometric_two]
    dsimp only [C_out]
    have h1 : (1 : ℝ) ≤ Mϱ' + 3 := by linarith
    have h2 : Mp ≤ Mp + 1 := by linarith
    have h3 : ∫ z in S, env z ≤ (∫ z in S, env z) + 1 := by linarith
    calc (2 * π)⁻¹ * Mp * (∫ z in S, env z) * ε ^ 2 * (16 * 2)
        = (2 * π)⁻¹ * 1 * Mp * (∫ z in S, env z) * 32 * ε ^ 2 := by ring
      _ ≤ (2 * π)⁻¹ * (Mϱ' + 3) * (Mp + 1) * ((∫ z in S, env z) + 1) * 64 * ε ^ 2 := by gcongr; norm_num
  · dsimp only [vel2Cut, vel2LinCut]
    rw [← tsum_mul_left, ← hT2W.2.tsum_sub hT2Z.2, ← (hT2W.2.sub hT2Z.2).tsum_sub (hL2_all.2.mul_left ε)]
    have hsum_all : Summable (fun n : ℕ =>
        SmoothVel.velTerm2 hi (fun u => ϱ.toFun (u / d)) (fun u => d⁻¹ * deriv ϱ.toFun (u / d)) p W n a -
        SmoothVel.velTerm2 hi (fun u => ϱ.toFun (u / d)) (fun u => d⁻¹ * deriv ϱ.toFun (u / d)) p Z n a -
        ε * ((-(2 * π)⁻¹) *
          multiKernOp hi (fun z => (d⁻¹ * deriv ϱ.toFun (z.1 / d)) * K1 n z + ϱ.toFun (z.1 / d) * K2 n z)
            p (fun _ : Fin 1 => f) n Z a)) :=
      (hT2W.2.sub hT2Z.2).sub (hL2_all.2.mul_left ε)
    have hterm_bd : ∀ n : ℕ, |SmoothVel.velTerm2 hi (fun u => ϱ.toFun (u / d)) (fun u => d⁻¹ * deriv ϱ.toFun (u / d)) p W n a -
        SmoothVel.velTerm2 hi (fun u => ϱ.toFun (u / d)) (fun u => d⁻¹ * deriv ϱ.toFun (u / d)) p Z n a -
        ε * ((-(2 * π)⁻¹) *
          multiKernOp hi (fun z => (d⁻¹ * deriv ϱ.toFun (z.1 / d)) * K1 n z + ϱ.toFun (z.1 / d) * K2 n z)
            p (fun _ : Fin 1 => f) n Z a)| ≤
        ((2 * π)⁻¹ * (Mϱ' + 3) * Mp * (∫ z in S, env z) * ε ^ 2) * (16 * (1 / 2 : ℝ) ^ n) := by
      intro n
      dsimp only [SmoothVel.velTerm2, multiKernOp]
      have hcancel : ((n + 1 : ℝ)⁻¹) * ((n : ℝ) + 1) = 1 := inv_mul_cancel₀ (by positivity)
      have hcomb : -(2 * π)⁻¹ * ((n + 1 : ℝ)⁻¹) * (∫ z in S,
              ((d⁻¹ * deriv ϱ.toFun (z.1 / d)) * K1 n z + ϱ.toFun (z.1 / d) * K2 n z) * p (a.2 - z.2) * (W a - W (a - z)) ^ (n + 1)) -
          (-(2 * π)⁻¹ * ((n + 1 : ℝ)⁻¹) * (∫ z in S,
              ((d⁻¹ * deriv ϱ.toFun (z.1 / d)) * K1 n z + ϱ.toFun (z.1 / d) * K2 n z) * p (a.2 - z.2) * (Z a - Z (a - z)) ^ (n + 1))) -
          ε * (-(2 * π)⁻¹ * (∫ z in S,
              ((d⁻¹ * deriv ϱ.toFun (z.1 / d)) * K1 n z + ϱ.toFun (z.1 / d) * K2 n z) * p (a.2 - z.2) *
                (∏ _r : Fin 1, (f a - f (a - z))) * (Z a - Z (a - z)) ^ n)) =
          -(2 * π)⁻¹ * ((n + 1 : ℝ)⁻¹) * ∫ z in S,
            ((d⁻¹ * deriv ϱ.toFun (z.1 / d)) * K1 n z + ϱ.toFun (z.1 / d) * K2 n z) * p (a.2 - z.2) *
              ((W a - W (a - z)) ^ (n + 1) - (Z a - Z (a - z)) ^ (n + 1) -
                ε * ((n : ℝ) + 1) * (f a - f (a - z)) * (Z a - Z (a - z)) ^ n) := by
        rw [← mul_sub, ← integral_sub (hT2W.1 n) (hT2Z.1 n)]
        have hlin_rew : ε * (-(2 * π)⁻¹ * ∫ z in S,
              ((d⁻¹ * deriv ϱ.toFun (z.1 / d)) * K1 n z + ϱ.toFun (z.1 / d) * K2 n z) * p (a.2 - z.2) *
                (∏ _r : Fin 1, (f a - f (a - z))) * (Z a - Z (a - z)) ^ n) =
            -(2 * π)⁻¹ * ((n + 1 : ℝ)⁻¹) * ∫ z in S, (ε * ((n : ℝ) + 1)) *
              (((d⁻¹ * deriv ϱ.toFun (z.1 / d)) * K1 n z + ϱ.toFun (z.1 / d) * K2 n z) * p (a.2 - z.2) *
                (∏ _r : Fin 1, (f a - f (a - z))) * (Z a - Z (a - z)) ^ n) := by
          rw [integral_const_mul]
          calc ε * (-(2 * π)⁻¹ * ∫ z in S, _) = -(2 * π)⁻¹ * 1 * (ε * ∫ z in S, _) := by ring
            _ = -(2 * π)⁻¹ * (((n + 1 : ℝ)⁻¹) * ((n : ℝ) + 1)) * (ε * ∫ z in S, _) := by rw [hcancel]
            _ = -(2 * π)⁻¹ * ((n + 1 : ℝ)⁻¹) * (ε * ((n : ℝ) + 1) * ∫ z in S, _) := by ring
        have hsub2 : IntegrableOn (fun z =>
            ((d⁻¹ * deriv ϱ.toFun (z.1 / d)) * K1 n z + ϱ.toFun (z.1 / d) * K2 n z) * p (a.2 - z.2) * (W a - W (a - z)) ^ (n + 1) -
            ((d⁻¹ * deriv ϱ.toFun (z.1 / d)) * K1 n z + ϱ.toFun (z.1 / d) * K2 n z) * p (a.2 - z.2) * (Z a - Z (a - z)) ^ (n + 1)) S volume :=
          (hT2W.1 n).sub (hT2Z.1 n)
        rw [hlin_rew, ← mul_sub, ← integral_sub hsub2 ((hL2_all.1 n).const_mul (ε * ((n : ℝ) + 1)))]
        congr 1; refine setIntegral_congr_ae hS_meas (Eventually.of_forall fun z _ => ?_)
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_one]; ring
      rw [hcomb, abs_mul, abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < (2 * π)⁻¹),
        abs_of_pos (by positivity : (0 : ℝ) < ((n + 1 : ℝ)⁻¹))]
      have hdom : ∀ z : ℝ × ℝ, z ≠ 0 →
          ‖((d⁻¹ * deriv ϱ.toFun (z.1 / d)) * K1 n z + ϱ.toFun (z.1 / d) * K2 n z) * p (a.2 - z.2) *
            ((W a - W (a - z)) ^ (n + 1) - (Z a - Z (a - z)) ^ (n + 1) -
              ε * ((n : ℝ) + 1) * (f a - f (a - z)) * (Z a - Z (a - z)) ^ n)‖ ≤
          (((n : ℝ) + 1) * (((n : ℝ) + 1) * (n : ℝ) * (Mϱ' + 3) * Mp * ε ^ 2 * (1 / 4 : ℝ) ^ (n + 1))) * env z := fun z hne => by
        rw [Real.norm_eq_abs, abs_mul, abs_mul]
        calc |(d⁻¹ * deriv ϱ.toFun (z.1 / d)) * K1 n z + ϱ.toFun (z.1 / d) * K2 n z| * |p (a.2 - z.2)| * |_|
            ≤ |(d⁻¹ * deriv ϱ.toFun (z.1 / d)) * K1 n z + ϱ.toFun (z.1 / d) * K2 n z| * Mp *
                (((n : ℝ) + 1) * (n : ℝ) * ε ^ 2 * (1 / 4 : ℝ) ^ (n + 1) * (min 1 (rad z)) ^ (n + 1)) := by
              have h3 := hp_bd (a.2 - z.2); have h4 := htay_pt n z; gcongr
          _ = (Mp * ((n : ℝ) + 1) * (n : ℝ) * ε ^ 2 * (1 / 4 : ℝ) ^ (n + 1)) *
                (|(d⁻¹ * deriv ϱ.toFun (z.1 / d)) * K1 n z + ϱ.toFun (z.1 / d) * K2 n z| * (min 1 (rad z)) ^ (n + 1)) := by ring
          _ ≤ (Mp * ((n : ℝ) + 1) * (n : ℝ) * ε ^ 2 * (1 / 4 : ℝ) ^ (n + 1)) * (((n : ℝ) + 1) * (Mϱ' + 3) * env z) :=
              mul_le_mul_of_nonneg_left (hK2_pt n z hne) (by positivity)
          _ = (((n : ℝ) + 1) * (((n : ℝ) + 1) * (n : ℝ) * (Mϱ' + 3) * Mp * ε ^ 2 * (1 / 4 : ℝ) ^ (n + 1))) * env z := by ring
      have hint_in : IntegrableOn (fun z : ℝ × ℝ =>
            ((d⁻¹ * deriv ϱ.toFun (z.1 / d)) * K1 n z + ϱ.toFun (z.1 / d) * K2 n z) * p (a.2 - z.2) *
              ((W a - W (a - z)) ^ (n + 1) - (Z a - Z (a - z)) ^ (n + 1) -
                ε * ((n : ℝ) + 1) * (f a - f (a - z)) * (Z a - Z (a - z)) ^ n)) S volume := by
        refine (((hT2W.1 n).sub (hT2Z.1 n)).sub ((hL2_all.1 n).const_mul (ε * ((n : ℝ) + 1)))).congr_fun (fun z _ => ?_) hS_meas
        simp only [Pi.sub_apply, Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_one]; ring
      calc (2 * π)⁻¹ * ((n + 1 : ℝ)⁻¹) * |∫ z in S, _|
          ≤ (2 * π)⁻¹ * ((n + 1 : ℝ)⁻¹) *
              ((((n : ℝ) + 1) * (((n : ℝ) + 1) * (n : ℝ) * (Mϱ' + 3) * Mp * ε ^ 2 * (1 / 4 : ℝ) ^ (n + 1))) * ∫ z in S, env z) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [← Real.norm_eq_abs]
            refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
            rw [← integral_const_mul]
            exact integral_mono_ae hint_in.norm (henv_intS.const_mul _) (hae0.mono fun z hne => hdom z hne)
        _ = (2 * π)⁻¹ * (((n + 1 : ℝ)⁻¹) * ((n : ℝ) + 1)) * (Mϱ' + 3) * Mp * (∫ z in S, env z) * ε ^ 2 *
              (((n : ℝ) + 1) * (n : ℝ) * (1 / 4 : ℝ) ^ (n + 1)) := by ring
        _ = ((2 * π)⁻¹ * (Mϱ' + 3) * Mp * (∫ z in S, env z) * ε ^ 2) * (((n : ℝ) + 1) * (n : ℝ) * (1 / 4 : ℝ) ^ (n + 1)) := by
            rw [hcancel, mul_one]
        _ ≤ ((2 * π)⁻¹ * (Mϱ' + 3) * Mp * (∫ z in S, env z) * ε ^ 2) * (16 * (1 / 2 : ℝ) ^ n) :=
            mul_le_mul_of_nonneg_left (hpoly_le n) (by positivity)
    have hsum_maj : Summable (fun n : ℕ => ((2 * π)⁻¹ * (Mϱ' + 3) * Mp * (∫ z in S, env z) * ε ^ 2) * (16 * (1 / 2 : ℝ) ^ n)) :=
      (summable_geometric_two.mul_left 16).mul_left _
    have hle := (norm_tsum_le_tsum_norm hsum_all.norm).trans
      (Summable.tsum_le_tsum (fun n => by simpa [Real.norm_eq_abs] using hterm_bd n) hsum_all.norm hsum_maj)
    rw [Real.norm_eq_abs] at hle
    refine hle.trans ?_
    rw [tsum_mul_left, tsum_mul_left, tsum_geometric_two]
    dsimp only [C_out]
    have h2 : Mp ≤ Mp + 1 := by linarith
    have h3 : ∫ z in S, env z ≤ (∫ z in S, env z) + 1 := by linarith
    calc (2 * π)⁻¹ * (Mϱ' + 3) * Mp * (∫ z in S, env z) * ε ^ 2 * (16 * 2)
        = (2 * π)⁻¹ * (Mϱ' + 3) * Mp * (∫ z in S, env z) * 32 * ε ^ 2 := by ring
      _ ≤ (2 * π)⁻¹ * (Mϱ' + 3) * (Mp + 1) * ((∫ z in S, env z) + 1) * 64 * ε ^ 2 := by gcongr; norm_num

/-- `HasDerivAt` at `ε = 0` for both cut-off (`d ≥ 4 * (hi + 1)`) AND full (`d → ∞`) velocity series! -/
theorem hasDerivAt_velCut_and_velFull_eps (ϱ : GevreyBump) {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi)
    {p : ℝ → ℝ} (hp_cd : ContDiff ℝ ∞ p) (hp_zero : ∀ y, |y| ∉ Ioo lo hi → p y = 0) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 8 ∧
      ∀ (Z f : ℝ × ℝ → ℝ) (δ η : ℝ), 0 ≤ δ → 0 ≤ η → δ + η ≤ ε₀ →
        ContDiff ℝ (2 : ℕ) Z → (∀ j ≤ 2, ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ j Z q‖ ≤ δ) →
        ContDiff ℝ (2 : ℕ) f → (∀ j ≤ 2, ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ j f q‖ ≤ η) →
        ∀ a : ℝ × ℝ, |a.2| ≤ hi →
          (∀ d ≥ 4 * (hi + 1),
            HasDerivAt (fun ε : ℝ => vel1Cut ϱ d hi p (fun q => Z q + ε * f q) a) (vel1LinCut ϱ d hi p Z f a) 0 ∧
            HasDerivAt (fun ε : ℝ => vel2Cut ϱ d hi p (fun q => Z q + ε * f q) a) (vel2LinCut ϱ d hi p Z f a) 0) ∧
          (∀ ε : ℝ, |ε| ≤ 1 →
            Tendsto (fun d : ℝ => vel1Cut ϱ d hi p (fun q => Z q + ε * f q) a) atTop
              (𝓝 (limUnder atTop (fun d : ℝ => vel1Cut ϱ d hi p (fun q => Z q + ε * f q) a))) ∧
            Tendsto (fun d : ℝ => vel2Cut ϱ d hi p (fun q => Z q + ε * f q) a) atTop
              (𝓝 (limUnder atTop (fun d : ℝ => vel2Cut ϱ d hi p (fun q => Z q + ε * f q) a)))) ∧
          (Tendsto (fun d : ℝ => vel1LinCut ϱ d hi p Z f a) atTop
            (𝓝 (limUnder atTop (fun d : ℝ => vel1LinCut ϱ d hi p Z f a))) ∧
           Tendsto (fun d : ℝ => vel2LinCut ϱ d hi p Z f a) atTop
            (𝓝 (limUnder atTop (fun d : ℝ => vel2LinCut ϱ d hi p Z f a)))) ∧
          HasDerivAt (fun ε : ℝ => limUnder atTop (fun d : ℝ => vel1Cut ϱ d hi p (fun q => Z q + ε * f q) a))
            (limUnder atTop (fun d : ℝ => vel1LinCut ϱ d hi p Z f a)) 0 ∧
          HasDerivAt (fun ε : ℝ => limUnder atTop (fun d : ℝ => vel2Cut ϱ d hi p (fun q => Z q + ε * f q) a))
            (limUnder atTop (fun d : ℝ => vel2LinCut ϱ d hi p Z f a)) 0 := by
  obtain ⟨C_tay, hCtay_pos, hTay⟩ := velCut_taylor_sq_bound ϱ hlo hlt hp_cd hp_zero
  obtain ⟨C_lc, hClc_pos, hLC⟩ := velLinCut_cauchy_inv ϱ hlo hlt hp_cd hp_zero
  obtain ⟨C_tail, ε_tail, hCtail_pos, hεtail_pos, _, hTail⟩ :=
    SmoothVel.velCut_tail_bound ϱ hlo hlt hp_cd hp_zero 0
  let ε₀ : ℝ := min (1 / 8) ε_tail
  have hε₀_pos : 0 < ε₀ := lt_min (by norm_num) hεtail_pos
  refine ⟨ε₀, hε₀_pos, min_le_left _ _, ?_⟩
  intro Z f δ η hδ0 hη0 hδη hZ_cd hZ_bd hf_cd hf_bd a ha
  have hδη8 : δ + η ≤ 1 / 8 := hδη.trans (min_le_left _ _)
  have hδηt : δ + η ≤ ε_tail := hδη.trans (min_le_right _ _)
  have hd₀_pos : 0 < 4 * (hi + 1) := by linarith [hlo.trans hlt]
  -- 1. Cut-off `HasDerivAt`
  have hcut_deriv : ∀ d ≥ 4 * (hi + 1),
      HasDerivAt (fun ε : ℝ => vel1Cut ϱ d hi p (fun q => Z q + ε * f q) a) (vel1LinCut ϱ d hi p Z f a) 0 ∧
      HasDerivAt (fun ε : ℝ => vel2Cut ϱ d hi p (fun q => Z q + ε * f q) a) (vel2LinCut ϱ d hi p Z f a) 0 := fun d hd => by
    have h0 : (fun q : ℝ × ℝ => Z q + (0 : ℝ) * f q) = Z := by ext q; simp
    refine ⟨hasDerivAt_of_taylor_sq hCtay_pos.le fun ε hε => by
        simpa [h0] using (hTay d hd Z f δ η hδ0 hη0 hδη8 hZ_cd hZ_bd hf_cd hf_bd a ha ε hε).1,
      hasDerivAt_of_taylor_sq hCtay_pos.le fun ε hε => by
        simpa [h0] using (hTay d hd Z f δ η hδ0 hη0 hδη8 hZ_cd hZ_bd hf_cd hf_bd a ha ε hε).2⟩
  -- Helper: Cauchy in `d ≥ 4*(hi+1)` with `O(M / d₁)` implies `Tendsto` to `limUnder atTop`
  have htend_of_cauchy : ∀ (g : ℝ → ℝ) (M : ℝ), 0 ≤ M →
      (∀ d₁ d₂, 4 * (hi + 1) ≤ d₁ → d₁ ≤ d₂ → |g d₁ - g d₂| ≤ M / d₁) →
      Tendsto g atTop (𝓝 (limUnder atTop g)) := fun g M hM hc => by
    have hC : Cauchy (Filter.map g atTop) := by
      rw [Metric.cauchy_iff]
      refine ⟨atTop_neBot.map _, fun r hr => ?_⟩
      let D : ℝ := max (4 * (hi + 1)) (M / r + 1)
      refine ⟨g '' Ici D, Filter.image_mem_map (Filter.mem_atTop D), ?_⟩
      rintro _ ⟨d₁, hd₁, rfl⟩ _ ⟨d₂, hd₂, rfl⟩
      have hdist : ∀ u v, D ≤ u → u ≤ v → dist (g u) (g v) < r := fun u v hu huv => by
        have hu0 : 4 * (hi + 1) ≤ u := (le_max_left _ _).trans hu
        have hu_pos : 0 < u := lt_of_lt_of_le hd₀_pos hu0
        rw [Real.dist_eq]
        have hMu : M / u < r := by
          rw [div_lt_iff₀ hu_pos]
          have : M / r + 1 ≤ u := (le_max_right _ _).trans hu
          have := (div_lt_iff₀ hr).1 (by linarith : M / r < u); linarith
        exact (hc u v hu0 huv).trans_lt hMu
      rcases le_total d₁ d₂ with h12 | h21
      · exact hdist d₁ d₂ hd₁ h12
      · rw [dist_comm]; exact hdist d₂ d₁ hd₂ h21
    obtain ⟨L, hL⟩ := CompleteSpace.complete hC
    have hL' : Tendsto g atTop (𝓝 L) := hL
    rwa [hL'.limUnder_eq]
  -- 2. Convergence of `vel1Cut` and `vel2Cut` as `d → ∞` for every `|ε| ≤ 1`
  have htend_vel : ∀ ε : ℝ, |ε| ≤ 1 →
      Tendsto (fun d : ℝ => vel1Cut ϱ d hi p (fun q => Z q + ε * f q) a) atTop
        (𝓝 (limUnder atTop (fun d : ℝ => vel1Cut ϱ d hi p (fun q => Z q + ε * f q) a))) ∧
      Tendsto (fun d : ℝ => vel2Cut ϱ d hi p (fun q => Z q + ε * f q) a) atTop
        (𝓝 (limUnder atTop (fun d : ℝ => vel2Cut ϱ d hi p (fun q => Z q + ε * f q) a))) := fun ε hε => by
    let W : ℝ × ℝ → ℝ := fun q => Z q + ε * f q
    have hW_cd : ContDiff ℝ (2 : ℕ) W := hZ_cd.add (contDiff_const.mul hf_cd)
    have hW_bd : ∀ j ≤ 2, ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ j W q‖ ≤ δ + η := fun j hj q => by
      have h1 : iteratedFDeriv ℝ j (fun x => Z x + ε * f x) q =
          iteratedFDeriv ℝ j Z q + iteratedFDeriv ℝ j (fun x => ε * f x) q :=
        iteratedFDeriv_add_apply ((hZ_cd.of_le (Nat.cast_le.2 hj)).contDiffAt)
          (((contDiff_const.mul hf_cd).of_le (Nat.cast_le.2 hj)).contDiffAt)
      have h2 : iteratedFDeriv ℝ j (fun x => ε * f x) q = ε • iteratedFDeriv ℝ j f q := by
        change iteratedFDeriv ℝ j (ε • f) q = ε • iteratedFDeriv ℝ j f q
        exact iteratedFDeriv_const_smul_apply ((hf_cd.of_le (Nat.cast_le.2 hj)).contDiffAt)
      change ‖iteratedFDeriv ℝ j (fun x => Z x + ε * f x) q‖ ≤ δ + η
      rw [h1, h2]
      calc ‖iteratedFDeriv ℝ j Z q + ε • iteratedFDeriv ℝ j f q‖
          ≤ ‖iteratedFDeriv ℝ j Z q‖ + ‖ε • iteratedFDeriv ℝ j f q‖ := norm_add_le _ _
        _ = ‖iteratedFDeriv ℝ j Z q‖ + |ε| * ‖iteratedFDeriv ℝ j f q‖ := by rw [norm_smul, Real.norm_eq_abs]
        _ ≤ δ + 1 * η := add_le_add (hZ_bd j hj q) (mul_le_mul hε (hf_bd j hj q) (norm_nonneg _) zero_le_one)
        _ = δ + η := by ring
    refine ⟨htend_of_cauchy _ (C_tail * (δ + η)) (mul_nonneg hCtail_pos.le (add_nonneg hδ0 hη0)) fun d₁ d₂ hd₁ hd12 => ?_,
      htend_of_cauchy _ (C_tail * (δ + η)) (mul_nonneg hCtail_pos.le (add_nonneg hδ0 hη0)) fun d₁ d₂ hd₁ hd12 => ?_⟩
    · have h := (hTail d₁ d₂ hd₁ hd12 W (δ + η) (add_nonneg hδ0 hη0) hδηt hW_cd hW_bd).1.2 0 (Nat.zero_le _) a
      simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs, vel1Cut] using h
    · have h := (hTail d₁ d₂ hd₁ hd12 W (δ + η) (add_nonneg hδ0 hη0) hδηt hW_cd hW_bd).2.2 0 (Nat.zero_le _) a
      simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs, vel2Cut] using h
  -- 3. Convergence of `vel1LinCut` and `vel2LinCut` as `d → ∞`
  have htend_lin : Tendsto (fun d : ℝ => vel1LinCut ϱ d hi p Z f a) atTop
      (𝓝 (limUnder atTop (fun d : ℝ => vel1LinCut ϱ d hi p Z f a))) ∧
      Tendsto (fun d : ℝ => vel2LinCut ϱ d hi p Z f a) atTop
      (𝓝 (limUnder atTop (fun d : ℝ => vel2LinCut ϱ d hi p Z f a))) :=
    ⟨htend_of_cauchy _ (C_lc * η) (mul_nonneg hClc_pos.le hη0) fun d₁ d₂ hd₁ hd12 =>
        (hLC d₁ d₂ hd₁ hd12 Z f δ η hδ0 hη0 hδη8 hZ_cd hZ_bd hf_cd hf_bd a ha).1,
     htend_of_cauchy _ (C_lc * η) (mul_nonneg hClc_pos.le hη0) fun d₁ d₂ hd₁ hd12 =>
        (hLC d₁ d₂ hd₁ hd12 Z f δ η hδ0 hη0 hδη8 hZ_cd hZ_bd hf_cd hf_bd a ha).2⟩
  -- 4. Pass the `O(ε²)` bound to `d → ∞` to get `HasDerivAt` for `limUnder atTop`!
  have h0_eq : (fun q : ℝ × ℝ => Z q + (0 : ℝ) * f q) = Z := by ext q; simp
  have hfull_deriv1 : HasDerivAt (fun ε : ℝ => limUnder atTop (fun d : ℝ => vel1Cut ϱ d hi p (fun q => Z q + ε * f q) a))
      (limUnder atTop (fun d : ℝ => vel1LinCut ϱ d hi p Z f a)) 0 := by
    refine hasDerivAt_of_taylor_sq hCtay_pos.le fun ε hε => ?_
    have ht_all : Tendsto (fun d : ℝ => |vel1Cut ϱ d hi p (fun q => Z q + ε * f q) a - vel1Cut ϱ d hi p Z a -
        ε * vel1LinCut ϱ d hi p Z f a|) atTop
        (𝓝 |limUnder atTop (fun d : ℝ => vel1Cut ϱ d hi p (fun q => Z q + ε * f q) a) -
            limUnder atTop (fun d : ℝ => vel1Cut ϱ d hi p Z a) -
            ε * limUnder atTop (fun d : ℝ => vel1LinCut ϱ d hi p Z f a)|) :=
      (((htend_vel ε hε).1.sub (by simpa [h0_eq] using (htend_vel 0 (by norm_num)).1)).sub
        (htend_lin.1.const_mul ε)).abs
    have hle := le_of_tendsto ht_all (by
      filter_upwards [Filter.eventually_ge_atTop (4 * (hi + 1))] with d hd
      exact (hTay d hd Z f δ η hδ0 hη0 hδη8 hZ_cd hZ_bd hf_cd hf_bd a ha ε hε).1)
    simpa [h0_eq] using hle
  have hfull_deriv2 : HasDerivAt (fun ε : ℝ => limUnder atTop (fun d : ℝ => vel2Cut ϱ d hi p (fun q => Z q + ε * f q) a))
      (limUnder atTop (fun d : ℝ => vel2LinCut ϱ d hi p Z f a)) 0 := by
    refine hasDerivAt_of_taylor_sq hCtay_pos.le fun ε hε => ?_
    have ht_all : Tendsto (fun d : ℝ => |vel2Cut ϱ d hi p (fun q => Z q + ε * f q) a - vel2Cut ϱ d hi p Z a -
        ε * vel2LinCut ϱ d hi p Z f a|) atTop
        (𝓝 |limUnder atTop (fun d : ℝ => vel2Cut ϱ d hi p (fun q => Z q + ε * f q) a) -
            limUnder atTop (fun d : ℝ => vel2Cut ϱ d hi p Z a) -
            ε * limUnder atTop (fun d : ℝ => vel2LinCut ϱ d hi p Z f a)|) :=
      (((htend_vel ε hε).2.sub (by simpa [h0_eq] using (htend_vel 0 (by norm_num)).2)).sub
        (htend_lin.2.const_mul ε)).abs
    have hle := le_of_tendsto ht_all (by
      filter_upwards [Filter.eventually_ge_atTop (4 * (hi + 1))] with d hd
      exact (hTay d hd Z f δ η hδ0 hη0 hδη8 hZ_cd hZ_bd hf_cd hf_bd a ha ε hε).2)
    simpa [h0_eq] using hle
  exact ⟨hcut_deriv, htend_vel, htend_lin, hfull_deriv1, hfull_deriv2⟩

/-- Tuple of `1 + p_idx + q_idx` functions `[f - g, f, ..., f, g, ..., g]` for polarized expansions. -/
private def fgTuple (f g : ℝ × ℝ → ℝ) (p_idx q_idx : ℕ) (r : Fin (1 + p_idx + q_idx)) : ℝ × ℝ → ℝ :=
  if r.1 = 0 then fun x => f x - g x
  else if r.1 < 1 + p_idx then f
  else g

private def fgBound (ζ η : ℝ) (p_idx q_idx : ℕ) (r : Fin (1 + p_idx + q_idx)) : ℝ :=
  if r.1 = 0 then ζ else η

private lemma prod_fgTuple (f g : ℝ × ℝ → ℝ) (p_idx q_idx : ℕ) (a z : ℝ × ℝ) :
    (∏ r : Fin (1 + p_idx + q_idx), (fgTuple f g p_idx q_idx r a - fgTuple f g p_idx q_idx r (a - z))) =
      ((f a - f (a - z)) - (g a - g (a - z))) * (f a - f (a - z)) ^ p_idx * (g a - g (a - z)) ^ q_idx := by
  rw [Fin.prod_univ_add]
  have h1 : (∏ r : Fin (1 + p_idx),
      (fgTuple f g p_idx q_idx (Fin.castAdd q_idx r) a - fgTuple f g p_idx q_idx (Fin.castAdd q_idx r) (a - z))) =
      ((f a - f (a - z)) - (g a - g (a - z))) * (f a - f (a - z)) ^ p_idx := by
    have heq : (∏ r : Fin (1 + p_idx),
        (fgTuple f g p_idx q_idx (Fin.castAdd q_idx r) a - fgTuple f g p_idx q_idx (Fin.castAdd q_idx r) (a - z))) =
        ∏ r : Fin (p_idx + 1),
          (fgTuple f g p_idx q_idx (Fin.castAdd q_idx (Fin.cast (by omega) r)) a -
           fgTuple f g p_idx q_idx (Fin.castAdd q_idx (Fin.cast (by omega) r)) (a - z)) :=
      Fintype.prod_equiv (finCongr (by omega : 1 + p_idx = p_idx + 1)) _ _ fun r => by
        have : Fin.cast (by omega : p_idx + 1 = 1 + p_idx) ((finCongr (by omega : 1 + p_idx = p_idx + 1)) r) = r := by ext; simp
        rw [this]
    rw [heq, Fin.prod_univ_succ]
    have h0 : fgTuple f g p_idx q_idx (Fin.castAdd q_idx (Fin.cast (by omega) (0 : Fin (p_idx + 1)))) a -
        fgTuple f g p_idx q_idx (Fin.castAdd q_idx (Fin.cast (by omega) (0 : Fin (p_idx + 1)))) (a - z) =
        (f a - f (a - z)) - (g a - g (a - z)) := by
      dsimp only [fgTuple]; simp; ring
    have hs : ∀ r : Fin p_idx,
        fgTuple f g p_idx q_idx (Fin.castAdd q_idx (Fin.cast (by omega) r.succ)) a -
        fgTuple f g p_idx q_idx (Fin.castAdd q_idx (Fin.cast (by omega) r.succ)) (a - z) =
        f a - f (a - z) := fun r => by
      dsimp only [fgTuple]
      have hne : (Fin.castAdd q_idx (Fin.cast (by omega : p_idx + 1 = 1 + p_idx) r.succ)).1 ≠ 0 := by simp
      have hlt : (Fin.castAdd q_idx (Fin.cast (by omega : p_idx + 1 = 1 + p_idx) r.succ)).1 < 1 + p_idx := by
        simp; omega
      simp only [hne, ↓reduceIte, hlt]
    rw [h0, Finset.prod_congr rfl fun r _ => hs r, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have h2 : (∏ r : Fin q_idx,
      (fgTuple f g p_idx q_idx (Fin.natAdd (1 + p_idx) r) a - fgTuple f g p_idx q_idx (Fin.natAdd (1 + p_idx) r) (a - z))) =
      (g a - g (a - z)) ^ q_idx := by
    have hs : ∀ r : Fin q_idx,
        fgTuple f g p_idx q_idx (Fin.natAdd (1 + p_idx) r) a -
        fgTuple f g p_idx q_idx (Fin.natAdd (1 + p_idx) r) (a - z) =
        g a - g (a - z) := fun r => by
      dsimp only [fgTuple]
      have hne : (Fin.natAdd (1 + p_idx) r).1 ≠ 0 := by simp
      have hnot : ¬((Fin.natAdd (1 + p_idx) r).1 < 1 + p_idx) := by simp
      simp only [hne, ↓reduceIte, hnot]
    rw [Finset.prod_congr rfl fun r _ => hs r, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [h1, h2]

private lemma prod_fgBound (ζ η : ℝ) (p_idx q_idx : ℕ) :
    (∏ r : Fin (1 + p_idx + q_idx), fgBound ζ η p_idx q_idx r) = ζ * η ^ (p_idx + q_idx) := by
  have heq : (∏ r : Fin (1 + p_idx + q_idx), fgBound ζ η p_idx q_idx r) =
      ∏ r : Fin ((p_idx + q_idx) + 1), if r.1 = 0 then ζ else η :=
    Fintype.prod_equiv (finCongr (by omega : 1 + p_idx + q_idx = (p_idx + q_idx) + 1)) _ _ fun r => by
      simp [fgBound]
  rw [heq, Fin.prod_univ_succ]
  simp only [Fin.val_zero, ↓reduceIte, Fin.val_succ, Nat.succ_ne_zero, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Helper: uniform far-region `L¹` bound for `K2_d` using a fixed derivative bound `Mϱ'` on `deriv ϱ.toFun`. -/
private lemma velKern2_far_bound_with (ϱ : GevreyBump) {lo hi d Mϱ' : ℝ}
    (hlo : 0 < lo) (hlt : lo < hi) (hd : 4 * (hi + 1) ≤ d)
    (hϱ'_lt : ∀ s : ℝ, |s| < 1 / 2 → deriv ϱ.toFun s = 0)
    (hϱ'_ge : ∀ s : ℝ, 1 ≤ |s| → deriv ϱ.toFun s = 0)
    (hMϱ'_nn : 0 ≤ Mϱ') (hMϱ' : ∀ s : ℝ, |deriv ϱ.toFun s| ≤ Mϱ') (n : ℕ) :
    let r₀ := bandRad lo
    let S : Set (ℝ × ℝ) := (univ : Set ℝ) ×ˢ Icc (-(2 * hi)) (2 * hi)
    let K2_d : ℝ × ℝ → ℝ := fun z => (d⁻¹ * deriv ϱ.toFun (z.1 / d)) * K1 n z + ϱ.toFun (z.1 / d) * K2 n z
    ∫ z in (S ∩ {z | r₀ ≤ rad z}), |K2_d z| ≤
      16 * Mϱ' * hi + (3 * (n : ℝ) + 1) * r₀⁻¹ ^ n * (8 * hi / r₀ ^ 2 + 8 * hi) := by
  intro r₀ S K2_d
  have hr₀_pos : 0 < r₀ := bandRad_pos hlo
  have hhi_pos : 0 < hi := hlo.trans hlt
  have hd_pos : 0 < d := by linarith
  have hS_meas : MeasurableSet S := MeasurableSet.univ.prod measurableSet_Icc
  obtain ⟨_, _, hK2_p⟩ := velKern2_props ϱ hlo hlt hd n
  let Sf : Set (ℝ × ℝ) := S ∩ {z | r₀ ≤ rad z}
  have hSf_m : MeasurableSet Sf := hS_meas.inter (measurableSet_le measurable_const
    (Real.continuous_sqrt.measurable.comp ((measurable_fst.pow_const 2).add (measurable_snd.pow_const 2))))
  let K1p : ℝ × ℝ → ℝ := fun z => (d⁻¹ * deriv ϱ.toFun (z.1 / d)) * K1 n z
  let K2p : ℝ × ℝ → ℝ := fun z => ϱ.toFun (z.1 / d) * K2 n z
  let box_d : Set (ℝ × ℝ) := Icc (-d) d ×ˢ Icc (-(2 * hi)) (2 * hi)
  have hbox_m : MeasurableSet box_d := measurableSet_Icc.prod measurableSet_Icc
  have hbox_int : IntegrableOn (fun _ : ℝ × ℝ => (2 * Mϱ' / d ^ 2 : ℝ)) box_d volume :=
    integrableOn_const (hs := by
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
  have hK1p_dom : ∀ z ∈ Sf, |K1p z| ≤ Set.indicator box_d (fun _ => 2 * Mϱ' / d ^ 2) z := fun z hz => by
    dsimp only [K1p]
    by_cases hmid : d / 2 ≤ |z.1| ∧ |z.1| ≤ d
    · rw [Set.indicator_of_mem (show z ∈ box_d from ⟨abs_le.1 hmid.2, hz.1.2⟩), abs_mul, abs_mul, abs_of_pos (inv_pos.2 hd_pos)]
      have hne : z ≠ 0 := by intro h0; subst h0; simp at hmid; linarith
      have hr_ge : d / 2 ≤ rad z := by
        have h1 : |z.1| ≤ rad z := by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg z.2])
        linarith [hmid.1]
      have hinv : (rad z)⁻¹ ≤ 2 / d := (inv_anti₀ (by positivity) hr_ge).trans_eq (inv_div d 2)
      have hpow : (rad z)⁻¹ ^ (n + 1) ≤ 2 / d := by
        rw [pow_succ]
        exact (mul_le_mul (pow_le_one₀ (inv_nonneg.2 (rad_nonneg z)) (hinv.trans (by rw [div_le_one hd_pos]; linarith)))
          hinv (inv_nonneg.2 (rad_nonneg z)) zero_le_one).trans_eq (one_mul _)
      calc d⁻¹ * |deriv ϱ.toFun (z.1 / d)| * |K1 n z|
          ≤ d⁻¹ * Mϱ' * (2 / d) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (hMϱ' _) (by positivity)) ((abs_K1_le n hne).trans hpow) (abs_nonneg _) (by positivity)
        _ = 2 * Mϱ' / d ^ 2 := by field_simp
    · have h0 : deriv ϱ.toFun (z.1 / d) = 0 := by
        rcases lt_or_ge |z.1| (d / 2) with h1 | h1
        · exact hϱ'_lt _ (by rw [abs_div, abs_of_pos hd_pos, div_lt_iff₀ hd_pos]; linarith)
        · exact hϱ'_ge _ (by rw [abs_div, abs_of_pos hd_pos, le_div_iff₀ hd_pos]; by_contra hlt'; push Not at hlt'; exact hmid ⟨h1, by linarith⟩)
      rw [h0, mul_zero, zero_mul, abs_zero]; exact Set.indicator_nonneg (fun _ _ => by positivity) z
  have hfar := integrable_inv_rad_sq_far hr₀_pos hhi_pos
  have hK2p_dom : ∀ z ∈ Sf, |K2p z| ≤ (3 * (n : ℝ) + 1) * r₀⁻¹ ^ n * (rad z)⁻¹ ^ 2 := fun z hz => by
    have hne : z ≠ 0 := by intro h0; subst h0; have : r₀ ≤ rad (0 : ℝ × ℝ) := hz.2; simp [rad] at this; linarith
    dsimp only [K2p]; rw [abs_mul, abs_of_nonneg (ϱ.range _).1]
    have hpow : (rad z)⁻¹ ^ (n + 2) ≤ r₀⁻¹ ^ n * (rad z)⁻¹ ^ 2 := by
      rw [pow_add]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (inv_nonneg.2 (rad_nonneg z)) (inv_anti₀ hr₀_pos hz.2) n) (sq_nonneg _)
    calc ϱ.toFun (z.1 / d) * |K2 n z|
        ≤ 1 * ((3 * (n : ℝ) + 1) * (rad z)⁻¹ ^ (n + 2)) :=
          mul_le_mul (ϱ.range _).2 (abs_K2_le n hne) (abs_nonneg _) zero_le_one
      _ ≤ (3 * (n : ℝ) + 1) * (r₀⁻¹ ^ n * (rad z)⁻¹ ^ 2) := by rw [one_mul]; exact mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = _ := by ring
  have hK2p_m : Measurable K2p := by
    have hK1_m : Measurable (K1 n) := by
      have hrad_m : Measurable rad := Real.continuous_sqrt.measurable.comp ((measurable_fst.pow_const 2).add (measurable_snd.pow_const 2))
      have hunit_m : Measurable unitDir := by
        unfold unitDir
        exact ((Complex.continuous_ofReal.comp continuous_snd.neg).add
          (continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst))).measurable.div
          (Complex.continuous_ofReal.measurable.comp hrad_m)
      unfold K1 Lpoly
      exact (hrad_m.inv.pow_const (n + 1)).mul (Finset.measurable_sum _ fun j _ => measurable_const.mul
        (Complex.continuous_re.measurable.comp ((hunit_m.pow_const j).mul ((Complex.continuous_conj.measurable.comp hunit_m).pow_const (n - j)))))
    have hK1p_m : Measurable K1p :=
      (measurable_const.mul ((ϱ.smooth.continuous_deriv (by simp)).measurable.comp (measurable_fst.div_const d))).mul hK1_m
    have heq : K2p = fun z => K2_d z - K1p z := by ext z; dsimp only [K2_d, K1p, K2p]; ring
    rw [heq]; exact hK2_p.2.2.1.sub hK1p_m
  have hK1p_m : Measurable K1p := by
    have heq : K1p = fun z => K2_d z - K2p z := by ext z; dsimp only [K2_d, K1p, K2p]; ring
    rw [heq]; exact hK2_p.2.2.1.sub hK2p_m
  have hind_int := (integrable_indicator_iff hbox_m).2 hbox_int
  have hK1p_int : IntegrableOn K1p Sf volume :=
    hind_int.integrableOn.mono' hK1p_m.aestronglyMeasurable
      (by filter_upwards [ae_restrict_mem hSf_m] with z hz; rw [Real.norm_eq_abs]; exact hK1p_dom z hz)
  have hK2p_int : IntegrableOn K2p Sf volume :=
    (hfar.1.const_mul _).mono' hK2p_m.aestronglyMeasurable
      (by filter_upwards [ae_restrict_mem hSf_m] with z hz; rw [Real.norm_eq_abs]; exact hK2p_dom z hz)
  have h1 : ∫ z in Sf, |K1p z| ≤ 16 * Mϱ' * hi := by
    calc ∫ z in Sf, |K1p z|
        ≤ ∫ z in Sf, Set.indicator box_d (fun _ => 2 * Mϱ' / d ^ 2) z :=
          integral_mono_ae hK1p_int.norm hind_int.integrableOn (by filter_upwards [ae_restrict_mem hSf_m] with z hz; exact hK1p_dom z hz)
      _ ≤ ∫ z : ℝ × ℝ, Set.indicator box_d (fun _ => 2 * Mϱ' / d ^ 2) z :=
          setIntegral_le_integral hind_int (Eventually.of_forall fun z => Set.indicator_nonneg (fun _ _ => by positivity) z)
      _ = (2 * d) * (4 * hi) * (2 * Mϱ' / d ^ 2) := by
          rw [integral_indicator hbox_m, setIntegral_const, Measure.real_def, Measure.volume_eq_prod,
            Measure.prod_prod, Real.volume_Icc, Real.volume_Icc, ← ENNReal.ofReal_mul (by linarith),
            ENNReal.toReal_ofReal (mul_nonneg (by linarith) (by linarith)), smul_eq_mul]; ring
      _ = 16 * Mϱ' * hi / d := by field_simp; ring
      _ ≤ 16 * Mϱ' * hi := div_le_self (by positivity) (by linarith)
  have h2 : ∫ z in Sf, |K2p z| ≤ (3 * (n : ℝ) + 1) * r₀⁻¹ ^ n * (8 * hi / r₀ ^ 2 + 8 * hi) := by
    calc ∫ z in Sf, |K2p z|
        ≤ ∫ z in Sf, ((3 * (n : ℝ) + 1) * r₀⁻¹ ^ n) * (rad z)⁻¹ ^ 2 :=
          integral_mono_ae hK2p_int.norm (hfar.1.const_mul _) (by filter_upwards [ae_restrict_mem hSf_m] with z hz; exact hK2p_dom z hz)
      _ = ((3 * (n : ℝ) + 1) * r₀⁻¹ ^ n) * ∫ z in Sf, (rad z)⁻¹ ^ 2 := integral_const_mul _ _
      _ ≤ ((3 * (n : ℝ) + 1) * r₀⁻¹ ^ n) * (8 * hi / r₀ ^ 2 + 8 * hi) := mul_le_mul_of_nonneg_left hfar.2 (by positivity)
  calc ∫ z in Sf, |K2_d z|
      ≤ ∫ z in Sf, (|K1p z| + |K2p z|) :=
        integral_mono_ae hK2_p.2.2.2.2.2.2.2.2.1.norm (hK1p_int.norm.add hK2p_int.norm)
          (Eventually.of_forall fun z => abs_add_le _ _)
    _ = (∫ z in Sf, |K1p z|) + ∫ z in Sf, |K2p z| := integral_add hK1p_int.norm hK2p_int.norm
    _ ≤ 16 * Mϱ' * hi + (3 * (n : ℝ) + 1) * r₀⁻¹ ^ n * (8 * hi / r₀ ^ 2 + 8 * hi) := add_le_add h1 h2

private lemma velKern2_pt_env (ϱ : GevreyBump) {lo hi d Mϱ' : ℝ}
    (hlo : 0 < lo) (hlt : lo < hi) (hd : 4 * (hi + 1) ≤ d)
    (hϱ'_lt : ∀ s : ℝ, |s| < 1 / 2 → deriv ϱ.toFun s = 0)
    (hϱ'_ge : ∀ s : ℝ, 1 ≤ |s| → deriv ϱ.toFun s = 0)
    (hMϱ'_nn : 0 ≤ Mϱ') (hMϱ' : ∀ s : ℝ, |deriv ϱ.toFun s| ≤ Mϱ') (n : ℕ) {z : ℝ × ℝ} (hne : z ≠ 0) :
    |(d⁻¹ * deriv ϱ.toFun (z.1 / d)) * K1 n z + ϱ.toFun (z.1 / d) * K2 n z| * (min 1 (rad z)) ^ (n + 1) ≤
      ((n : ℝ) + 1) * (Mϱ' + 3) * (if rad z ≤ 1 then (rad z)⁻¹ else if |z.1| ≤ 1 then 1 else (|z.1| ^ 2)⁻¹) := by
  have hhi_pos : 0 < hi := hlo.trans hlt
  have hd_pos : 0 < d := by linarith
  let env : ℝ × ℝ → ℝ := fun z => if rad z ≤ 1 then (rad z)⁻¹ else if |z.1| ≤ 1 then 1 else (|z.1| ^ 2)⁻¹
  have henv_nn : 0 ≤ env z := by dsimp only [env]; split_ifs; exact inv_nonneg.2 (rad_nonneg z); exact zero_le_one; positivity
  have hK_bd : |(d⁻¹ * deriv ϱ.toFun (z.1 / d)) * K1 n z + ϱ.toFun (z.1 / d) * K2 n z| ≤
      |d⁻¹ * deriv ϱ.toFun (z.1 / d)| * (rad z)⁻¹ ^ (n + 1) + (3 * (n : ℝ) + 1) * (rad z)⁻¹ ^ (n + 2) := by
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_K1_le n hne) (abs_nonneg _)
    · rw [abs_mul, abs_of_nonneg (ϱ.range _).1]; exact (mul_le_mul (ϱ.range _).2 (abs_K2_le n hne) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have h1_part : |d⁻¹ * deriv ϱ.toFun (z.1 / d)| * (rad z)⁻¹ ^ (n + 1) * (min 1 (rad z)) ^ (n + 1) ≤ Mϱ' * env z := by
    by_cases hz1 : |z.1| < d / 2
    · rw [hϱ'_lt _ (by rw [abs_div, abs_of_pos hd_pos, div_lt_iff₀ hd_pos]; linarith), mul_zero, abs_zero, zero_mul, zero_mul]
      exact mul_nonneg hMϱ'_nn henv_nn
    · push Not at hz1
      by_cases hzd : |z.1| ≤ d
      · have hr_ge : |z.1| ≤ rad z := by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg z.2])
        have hr_gt1 : 1 < rad z := by linarith
        have henv_eq : env z = (|z.1| ^ 2)⁻¹ := by
          dsimp only [env]; rw [ite_eq_right_iff.2 fun h => absurd h (not_le.2 hr_gt1),
            ite_eq_right_iff.2 fun h => absurd h (not_le.2 (by linarith : 1 < |z.1|))]
        have hinv_le : (rad z)⁻¹ ^ (n + 1) ≤ |z.1|⁻¹ := by
          have hr_pos : 0 < rad z := by linarith
          rw [pow_succ]; exact (mul_le_mul (pow_le_one₀ (inv_nonneg.2 hr_pos.le) (inv_le_one_of_one_le₀ hr_gt1.le))
            (inv_anti₀ (by linarith) hr_ge) (inv_nonneg.2 hr_pos.le) zero_le_one).trans_eq (one_mul _)
        rw [min_eq_left hr_gt1.le, one_pow, mul_one, abs_mul, abs_of_pos (inv_pos.2 hd_pos), henv_eq]
        calc d⁻¹ * |deriv ϱ.toFun (z.1 / d)| * (rad z)⁻¹ ^ (n + 1)
            ≤ |z.1|⁻¹ * Mϱ' * |z.1|⁻¹ := mul_le_mul (mul_le_mul (inv_anti₀ (by linarith) hzd) (hMϱ' _) (abs_nonneg _) (by positivity)) hinv_le (by positivity) (by positivity)
          _ = Mϱ' * (|z.1| ^ 2)⁻¹ := by rw [sq, mul_inv]; ring
      · push Not at hzd
        rw [hϱ'_ge _ (by rw [abs_div, abs_of_pos hd_pos, le_div_iff₀ hd_pos]; linarith), mul_zero, abs_zero, zero_mul, zero_mul]
        exact mul_nonneg hMϱ'_nn henv_nn
  have h2_part : (3 * (n : ℝ) + 1) * (rad z)⁻¹ ^ (n + 2) * (min 1 (rad z)) ^ (n + 1) ≤ 3 * ((n : ℝ) + 1) * env z := by
    calc (3 * (n : ℝ) + 1) * (rad z)⁻¹ ^ (n + 2) * (min 1 (rad z)) ^ (n + 1)
        = (3 * (n : ℝ) + 1) * ((rad z)⁻¹ ^ (n + 2) * (min 1 (rad z)) ^ (n + 1)) := by ring
      _ ≤ (3 * ((n : ℝ) + 1)) * env z := mul_le_mul (by linarith) (rad_pow_min_le_env hne)
            (mul_nonneg (pow_nonneg (inv_nonneg.2 (rad_nonneg z)) _) (pow_nonneg (le_min zero_le_one (rad_nonneg z)) _)) (by positivity)
      _ = 3 * ((n : ℝ) + 1) * env z := by ring
  refine (mul_le_mul_of_nonneg_right hK_bd (pow_nonneg (le_min zero_le_one (rad_nonneg z)) _)).trans ?_
  rw [add_mul]; have h1le : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hM_nn : 0 ≤ Mϱ' * env z := mul_nonneg hMϱ'_nn henv_nn; nlinarith

private lemma triple_sum_HmCylJ_diff {P lo hi : ℝ} (hP : 0 < P) (hlo : 0 < lo) (hlt : lo < hi)
    (k n : ℕ) {K_op : ℝ × ℝ → ℝ} {p : ℝ → ℝ} {Z f g : ℝ × ℝ → ℝ} {M_K_n η δ ζ : ℝ}
    (hMKn : 0 ≤ M_K_n) (hη0 : 0 ≤ η) (hδ0 : 0 ≤ δ) (hζ0 : 0 ≤ ζ)
    (hEach : ∀ p_idx q_idx, p_idx + q_idx ≤ n →
      HmCylJ P lo hi k k (multiKernOp hi K_op p (fgTuple f g p_idx q_idx) (n - p_idx - q_idx) Z)
        (M_K_n * (ζ * η ^ (p_idx + q_idx)) * δ ^ (n - p_idx - q_idx))) :
    HmCylJ P lo hi k k
      (fun a => ∑ idx ∈ Finset.range (n + 1), ∑ p_idx ∈ Finset.range (idx + 1), ∑ q_idx ∈ Finset.range (n - idx + 1),
        ((idx.choose p_idx * (n - idx).choose q_idx : ℕ) : ℝ) *
          multiKernOp hi K_op p (fgTuple f g p_idx q_idx) (n - p_idx - q_idx) Z a)
      (M_K_n * ζ * (((n : ℝ) + 1) * (η + δ) ^ n)) := by
  have hsum1 := HmCylJ_finset_sum hP hlo hlt k k (Finset.range (n + 1))
    (f := fun idx a => ∑ p_idx ∈ Finset.range (idx + 1), ∑ q_idx ∈ Finset.range (n - idx + 1),
      ((idx.choose p_idx * (n - idx).choose q_idx : ℕ) : ℝ) *
        multiKernOp hi K_op p (fgTuple f g p_idx q_idx) (n - p_idx - q_idx) Z a)
    (A := fun idx => ∑ p_idx ∈ Finset.range (idx + 1), ∑ q_idx ∈ Finset.range (n - idx + 1),
      ((idx.choose p_idx * (n - idx).choose q_idx : ℕ) : ℝ) *
        (M_K_n * (ζ * η ^ (p_idx + q_idx)) * δ ^ (n - p_idx - q_idx)))
    (fun idx _ => Finset.sum_nonneg fun p_idx _ => Finset.sum_nonneg fun q_idx _ => by positivity)
    (fun idx hidx => by
      have hidx_le : idx ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hidx)
      exact HmCylJ_finset_sum hP hlo hlt k k (Finset.range (idx + 1))
        (f := fun p_idx a => ∑ q_idx ∈ Finset.range (n - idx + 1),
          ((idx.choose p_idx * (n - idx).choose q_idx : ℕ) : ℝ) *
            multiKernOp hi K_op p (fgTuple f g p_idx q_idx) (n - p_idx - q_idx) Z a)
        (A := fun p_idx => ∑ q_idx ∈ Finset.range (n - idx + 1),
          ((idx.choose p_idx * (n - idx).choose q_idx : ℕ) : ℝ) *
            (M_K_n * (ζ * η ^ (p_idx + q_idx)) * δ ^ (n - p_idx - q_idx)))
        (fun p_idx _ => Finset.sum_nonneg fun q_idx _ => by positivity)
        (fun p_idx hp_idx => by
          have hp_le : p_idx ≤ idx := Nat.lt_succ_iff.1 (Finset.mem_range.1 hp_idx)
          exact HmCylJ_finset_sum hP hlo hlt k k (Finset.range (n - idx + 1))
            (f := fun q_idx a => ((idx.choose p_idx * (n - idx).choose q_idx : ℕ) : ℝ) *
              multiKernOp hi K_op p (fgTuple f g p_idx q_idx) (n - p_idx - q_idx) Z a)
            (A := fun q_idx => ((idx.choose p_idx * (n - idx).choose q_idx : ℕ) : ℝ) *
              (M_K_n * (ζ * η ^ (p_idx + q_idx)) * δ ^ (n - p_idx - q_idx)))
            (fun q_idx _ => by positivity)
            (fun q_idx hq_idx => by
              have hq_le : q_idx ≤ n - idx := Nat.lt_succ_iff.1 (Finset.mem_range.1 hq_idx)
              have hcm := HmCylJ_const_mul hP hlo hlt k k ((idx.choose p_idx * (n - idx).choose q_idx : ℕ) : ℝ)
                (by positivity) (hEach p_idx q_idx (by omega))
              rwa [abs_of_nonneg (Nat.cast_nonneg _)] at hcm)))
  have hsum_eq : (∑ idx ∈ Finset.range (n + 1), ∑ p_idx ∈ Finset.range (idx + 1), ∑ q_idx ∈ Finset.range (n - idx + 1),
        ((idx.choose p_idx * (n - idx).choose q_idx : ℕ) : ℝ) *
          (M_K_n * (ζ * η ^ (p_idx + q_idx)) * δ ^ (n - p_idx - q_idx))) =
      M_K_n * ζ * (((n : ℝ) + 1) * (η + δ) ^ n) := by
    rw [← sum_choose_choose_eq η δ n, Finset.mul_sum]
    refine Finset.sum_congr rfl fun idx _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p_idx _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q_idx _ => by ring
  rwa [hsum_eq] at hsum1

private lemma triple_sum_HmCylJ_qdiff {P lo hi : ℝ} (hP : 0 < P) (hlo : 0 < lo) (hlt : lo < hi)
    (k n : ℕ) {K_op : ℝ × ℝ → ℝ} {p : ℝ → ℝ} {Z f g : ℝ × ℝ → ℝ} {M_K_n η δ ζ : ℝ}
    (hMKn : 0 ≤ M_K_n) (hη0 : 0 ≤ η) (hδ0 : 0 ≤ δ) (hζ0 : 0 ≤ ζ)
    (hEach : ∀ p_idx q_idx, p_idx + q_idx ≤ n →
      HmCylJ P lo hi k k (multiKernOp hi K_op p (fgTuple f g p_idx q_idx) (n - p_idx - q_idx) Z)
        (M_K_n * (ζ * η ^ (p_idx + q_idx)) * δ ^ (n - p_idx - q_idx))) :
    HmCylJ P lo hi k k
      (fun a => ∑ idx ∈ Finset.range (n + 1), ∑ p_idx ∈ Finset.range (idx + 1), ∑ q_idx ∈ Finset.range (n - idx + 1),
        if p_idx + q_idx = 0 then (0 : ℝ) else
          ((idx.choose p_idx * (n - idx).choose q_idx : ℕ) : ℝ) *
            multiKernOp hi K_op p (fgTuple f g p_idx q_idx) (n - p_idx - q_idx) Z a)
      (M_K_n * ζ * (((n : ℝ) + 1) * (n : ℝ) * η * (η + δ) ^ (n - 1))) := by
  have hsum1 := HmCylJ_finset_sum hP hlo hlt k k (Finset.range (n + 1))
    (f := fun idx a => ∑ p_idx ∈ Finset.range (idx + 1), ∑ q_idx ∈ Finset.range (n - idx + 1),
      if p_idx + q_idx = 0 then (0 : ℝ) else
        ((idx.choose p_idx * (n - idx).choose q_idx : ℕ) : ℝ) *
          multiKernOp hi K_op p (fgTuple f g p_idx q_idx) (n - p_idx - q_idx) Z a)
    (A := fun idx => ∑ p_idx ∈ Finset.range (idx + 1), ∑ q_idx ∈ Finset.range (n - idx + 1),
      if p_idx + q_idx = 0 then (0 : ℝ) else
        ((idx.choose p_idx * (n - idx).choose q_idx : ℕ) : ℝ) *
          (M_K_n * (ζ * η ^ (p_idx + q_idx)) * δ ^ (n - p_idx - q_idx)))
    (fun idx _ => Finset.sum_nonneg fun p_idx _ => Finset.sum_nonneg fun q_idx _ => by split_ifs <;> positivity)
    (fun idx hidx => by
      have hidx_le : idx ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hidx)
      exact HmCylJ_finset_sum hP hlo hlt k k (Finset.range (idx + 1))
        (f := fun p_idx a => ∑ q_idx ∈ Finset.range (n - idx + 1),
          if p_idx + q_idx = 0 then (0 : ℝ) else
            ((idx.choose p_idx * (n - idx).choose q_idx : ℕ) : ℝ) *
              multiKernOp hi K_op p (fgTuple f g p_idx q_idx) (n - p_idx - q_idx) Z a)
        (A := fun p_idx => ∑ q_idx ∈ Finset.range (n - idx + 1),
          if p_idx + q_idx = 0 then (0 : ℝ) else
            ((idx.choose p_idx * (n - idx).choose q_idx : ℕ) : ℝ) *
              (M_K_n * (ζ * η ^ (p_idx + q_idx)) * δ ^ (n - p_idx - q_idx)))
        (fun p_idx _ => Finset.sum_nonneg fun q_idx _ => by split_ifs <;> positivity)
        (fun p_idx hp_idx => by
          have hp_le : p_idx ≤ idx := Nat.lt_succ_iff.1 (Finset.mem_range.1 hp_idx)
          exact HmCylJ_finset_sum hP hlo hlt k k (Finset.range (n - idx + 1))
            (f := fun q_idx a => if p_idx + q_idx = 0 then (0 : ℝ) else
              ((idx.choose p_idx * (n - idx).choose q_idx : ℕ) : ℝ) *
                multiKernOp hi K_op p (fgTuple f g p_idx q_idx) (n - p_idx - q_idx) Z a)
            (A := fun q_idx => if p_idx + q_idx = 0 then (0 : ℝ) else
              ((idx.choose p_idx * (n - idx).choose q_idx : ℕ) : ℝ) *
                (M_K_n * (ζ * η ^ (p_idx + q_idx)) * δ ^ (n - p_idx - q_idx)))
            (fun q_idx _ => by split_ifs <;> positivity)
            (fun q_idx hq_idx => by
              have hq_le : q_idx ≤ n - idx := Nat.lt_succ_iff.1 (Finset.mem_range.1 hq_idx)
              by_cases h0 : p_idx + q_idx = 0
              · simp only [h0, ↓reduceIte]; exact HmCylJ_zero k k
              · simp only [h0, ↓reduceIte]
                have hcm := HmCylJ_const_mul hP hlo hlt k k ((idx.choose p_idx * (n - idx).choose q_idx : ℕ) : ℝ)
                  (by positivity) (hEach p_idx q_idx (by omega))
                rwa [abs_of_nonneg (Nat.cast_nonneg _)] at hcm)))
  have hsum_le : (∑ idx ∈ Finset.range (n + 1), ∑ p_idx ∈ Finset.range (idx + 1), ∑ q_idx ∈ Finset.range (n - idx + 1),
        if p_idx + q_idx = 0 then (0 : ℝ) else
          ((idx.choose p_idx * (n - idx).choose q_idx : ℕ) : ℝ) *
            (M_K_n * (ζ * η ^ (p_idx + q_idx)) * δ ^ (n - p_idx - q_idx))) ≤
      M_K_n * ζ * (((n : ℝ) + 1) * (n : ℝ) * η * (η + δ) ^ (n - 1)) := by
    have hfac : (∑ idx ∈ Finset.range (n + 1), ∑ p_idx ∈ Finset.range (idx + 1), ∑ q_idx ∈ Finset.range (n - idx + 1),
          if p_idx + q_idx = 0 then (0 : ℝ) else
            ((idx.choose p_idx * (n - idx).choose q_idx : ℕ) : ℝ) *
              (M_K_n * (ζ * η ^ (p_idx + q_idx)) * δ ^ (n - p_idx - q_idx))) =
        M_K_n * ζ * ∑ idx ∈ Finset.range (n + 1), ∑ p_idx ∈ Finset.range (idx + 1), ∑ q_idx ∈ Finset.range (n - idx + 1),
          if p_idx + q_idx = 0 then (0 : ℝ) else
            ((idx.choose p_idx * (n - idx).choose q_idx : ℕ) : ℝ) * η ^ (p_idx + q_idx) * δ ^ (n - p_idx - q_idx) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun idx _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p_idx _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q_idx _ => by split_ifs <;> ring
    rw [hfac]
    exact mul_le_mul_of_nonneg_left (sum_choose_choose_quad_le hη0 hδ0 n) (mul_nonneg hMKn hζ0)
  exact HmCylJ_mono_A (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity)
    hsum_le hsum1

private lemma integrableOn_finset_sum {ι α : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : Set α} (t : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ t, IntegrableOn (f i) s μ) :
    IntegrableOn (fun a => ∑ i ∈ t, f i a) s μ := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    have h1 : (fun x => ∑ i ∈ insert a t, f i x) = fun x => f a x + ∑ i ∈ t, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [h1]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma integral_expand_diff {hi : ℝ} {K_op : ℝ × ℝ → ℝ} {p : ℝ → ℝ} {Z f g : ℝ × ℝ → ℝ} (n : ℕ)
    (a : ℝ × ℝ)
    (hIf : IntegrableOn (fun z => K_op z * p (a.2 - z.2) * ((Z a + f a) - (Z (a - z) + f (a - z))) ^ (n + 1))
      ((univ : Set ℝ) ×ˢ Icc (-(2 * hi)) (2 * hi)) volume)
    (hIg : IntegrableOn (fun z => K_op z * p (a.2 - z.2) * ((Z a + g a) - (Z (a - z) + g (a - z))) ^ (n + 1))
      ((univ : Set ℝ) ×ˢ Icc (-(2 * hi)) (2 * hi)) volume)
    (hIfg : ∀ p_idx q_idx, p_idx + q_idx ≤ n →
      IntegrableOn (fun z => K_op z * p (a.2 - z.2) *
        (∏ r : Fin (1 + p_idx + q_idx), (fgTuple f g p_idx q_idx r a - fgTuple f g p_idx q_idx r (a - z))) *
        (Z a - Z (a - z)) ^ (n - p_idx - q_idx))
      ((univ : Set ℝ) ×ˢ Icc (-(2 * hi)) (2 * hi)) volume) :
    (∫ z in (univ : Set ℝ) ×ˢ Icc (-(2 * hi)) (2 * hi), K_op z * p (a.2 - z.2) * ((Z a + f a) - (Z (a - z) + f (a - z))) ^ (n + 1)) -
    (∫ z in (univ : Set ℝ) ×ˢ Icc (-(2 * hi)) (2 * hi), K_op z * p (a.2 - z.2) * ((Z a + g a) - (Z (a - z) + g (a - z))) ^ (n + 1)) =
    ∑ idx ∈ Finset.range (n + 1), ∑ p_idx ∈ Finset.range (idx + 1), ∑ q_idx ∈ Finset.range (n - idx + 1),
      ((idx.choose p_idx * (n - idx).choose q_idx : ℕ) : ℝ) *
        multiKernOp hi K_op p (fgTuple f g p_idx q_idx) (n - p_idx - q_idx) Z a := by
  rw [← integral_sub hIf hIg]
  have hpt : ∀ z : ℝ × ℝ,
      K_op z * p (a.2 - z.2) * ((Z a + f a) - (Z (a - z) + f (a - z))) ^ (n + 1) -
      K_op z * p (a.2 - z.2) * ((Z a + g a) - (Z (a - z) + g (a - z))) ^ (n + 1) =
      ∑ idx ∈ Finset.range (n + 1), ∑ p_idx ∈ Finset.range (idx + 1), ∑ q_idx ∈ Finset.range (n - idx + 1),
        ((idx.choose p_idx * (n - idx).choose q_idx : ℕ) : ℝ) *
          (K_op z * p (a.2 - z.2) *
            (∏ r : Fin (1 + p_idx + q_idx), (fgTuple f g p_idx q_idx r a - fgTuple f g p_idx q_idx r (a - z))) *
            (Z a - Z (a - z)) ^ (n - p_idx - q_idx)) := fun z => by
    rw [← mul_sub,
      show (Z a + f a) - (Z (a - z) + f (a - z)) = (Z a - Z (a - z)) + (f a - f (a - z)) by ring,
      show (Z a + g a) - (Z (a - z) + g (a - z)) = (Z a - Z (a - z)) + (g a - g (a - z)) by ring,
      pow_sub_pow_expand, Finset.mul_sum]
    refine Finset.sum_congr rfl fun idx _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p_idx _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q_idx _ => ?_
    rw [prod_fgTuple]; ring
  simp_rw [hpt]
  rw [MeasureTheory.integral_finsetSum _ fun idx hidx =>
    integrableOn_finset_sum _ fun p_idx hp_idx => integrableOn_finset_sum _ fun q_idx hq_idx =>
      (hIfg p_idx q_idx (by
        have := Nat.lt_succ_iff.1 (Finset.mem_range.1 hidx)
        have := Nat.lt_succ_iff.1 (Finset.mem_range.1 hp_idx)
        have := Nat.lt_succ_iff.1 (Finset.mem_range.1 hq_idx); omega)).const_mul _]
  refine Finset.sum_congr rfl fun idx hidx => ?_
  rw [MeasureTheory.integral_finsetSum _ fun p_idx hp_idx => integrableOn_finset_sum _ fun q_idx hq_idx =>
    (hIfg p_idx q_idx (by
      have := Nat.lt_succ_iff.1 (Finset.mem_range.1 hidx)
      have := Nat.lt_succ_iff.1 (Finset.mem_range.1 hp_idx)
      have := Nat.lt_succ_iff.1 (Finset.mem_range.1 hq_idx); omega)).const_mul _]
  refine Finset.sum_congr rfl fun p_idx hp_idx => ?_
  rw [MeasureTheory.integral_finsetSum _ fun q_idx hq_idx =>
    (hIfg p_idx q_idx (by
      have := Nat.lt_succ_iff.1 (Finset.mem_range.1 hidx)
      have := Nat.lt_succ_iff.1 (Finset.mem_range.1 hp_idx)
      have := Nat.lt_succ_iff.1 (Finset.mem_range.1 hq_idx); omega)).const_mul _]
  refine Finset.sum_congr rfl fun q_idx _ => by
    dsimp only [multiKernOp]; rw [integral_const_mul]

private lemma integral_expand_qdiff {hi : ℝ} {K_op : ℝ × ℝ → ℝ} {p : ℝ → ℝ} {Z f g : ℝ × ℝ → ℝ} (n : ℕ)
    (a : ℝ × ℝ)
    (hIf : IntegrableOn (fun z => K_op z * p (a.2 - z.2) * ((Z a + f a) - (Z (a - z) + f (a - z))) ^ (n + 1))
      ((univ : Set ℝ) ×ˢ Icc (-(2 * hi)) (2 * hi)) volume)
    (hIg : IntegrableOn (fun z => K_op z * p (a.2 - z.2) * ((Z a + g a) - (Z (a - z) + g (a - z))) ^ (n + 1))
      ((univ : Set ℝ) ×ˢ Icc (-(2 * hi)) (2 * hi)) volume)
    (hLf : IntegrableOn (fun z => K_op z * p (a.2 - z.2) * (∏ _r : Fin 1, (f a - f (a - z))) * (Z a - Z (a - z)) ^ n)
      ((univ : Set ℝ) ×ˢ Icc (-(2 * hi)) (2 * hi)) volume)
    (hLg : IntegrableOn (fun z => K_op z * p (a.2 - z.2) * (∏ _r : Fin 1, (g a - g (a - z))) * (Z a - Z (a - z)) ^ n)
      ((univ : Set ℝ) ×ˢ Icc (-(2 * hi)) (2 * hi)) volume)
    (hIfg : ∀ p_idx q_idx, p_idx + q_idx ≤ n →
      IntegrableOn (fun z => K_op z * p (a.2 - z.2) *
        (∏ r : Fin (1 + p_idx + q_idx), (fgTuple f g p_idx q_idx r a - fgTuple f g p_idx q_idx r (a - z))) *
        (Z a - Z (a - z)) ^ (n - p_idx - q_idx))
      ((univ : Set ℝ) ×ˢ Icc (-(2 * hi)) (2 * hi)) volume) :
    ((∫ z in (univ : Set ℝ) ×ˢ Icc (-(2 * hi)) (2 * hi), K_op z * p (a.2 - z.2) * ((Z a + f a) - (Z (a - z) + f (a - z))) ^ (n + 1)) -
     (∫ z in (univ : Set ℝ) ×ˢ Icc (-(2 * hi)) (2 * hi), K_op z * p (a.2 - z.2) * ((Z a + g a) - (Z (a - z) + g (a - z))) ^ (n + 1))) -
    ((n : ℝ) + 1) * (multiKernOp hi K_op p (fun _ : Fin 1 => f) n Z a - multiKernOp hi K_op p (fun _ : Fin 1 => g) n Z a) =
    ∑ idx ∈ Finset.range (n + 1), ∑ p_idx ∈ Finset.range (idx + 1), ∑ q_idx ∈ Finset.range (n - idx + 1),
      if p_idx + q_idx = 0 then (0 : ℝ) else
        ((idx.choose p_idx * (n - idx).choose q_idx : ℕ) : ℝ) *
          multiKernOp hi K_op p (fgTuple f g p_idx q_idx) (n - p_idx - q_idx) Z a := by
  have hS_meas : MeasurableSet ((univ : Set ℝ) ×ˢ Icc (-(2 * hi)) (2 * hi)) := MeasurableSet.univ.prod measurableSet_Icc
  rw [integral_expand_diff n a hIf hIg hIfg]
  have hlin_sub : ((n : ℝ) + 1) * (multiKernOp hi K_op p (fun _ : Fin 1 => f) n Z a - multiKernOp hi K_op p (fun _ : Fin 1 => g) n Z a) =
      ∑ idx ∈ Finset.range (n + 1), ∑ p_idx ∈ Finset.range (idx + 1), ∑ q_idx ∈ Finset.range (n - idx + 1),
        if p_idx + q_idx = 0 then
          ((idx.choose p_idx * (n - idx).choose q_idx : ℕ) : ℝ) *
            multiKernOp hi K_op p (fgTuple f g p_idx q_idx) (n - p_idx - q_idx) Z a
        else 0 := by
    have h00 : multiKernOp hi K_op p (fun _ : Fin 1 => f) n Z a - multiKernOp hi K_op p (fun _ : Fin 1 => g) n Z a =
        multiKernOp hi K_op p (fgTuple f g 0 0) n Z a := by
      dsimp only [multiKernOp]
      rw [← integral_sub hLf hLg]
      refine setIntegral_congr_ae hS_meas (Eventually.of_forall fun z _ => ?_)
      rw [prod_fgTuple, Finset.prod_const, Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_one, pow_one,
        pow_zero, pow_zero, mul_one, mul_one]; ring
    have hin : ∀ idx ∈ Finset.range (n + 1),
        ∑ p_idx ∈ Finset.range (idx + 1), ∑ q_idx ∈ Finset.range (n - idx + 1),
          (if p_idx + q_idx = 0 then
            ((idx.choose p_idx * (n - idx).choose q_idx : ℕ) : ℝ) *
              multiKernOp hi K_op p (fgTuple f g p_idx q_idx) (n - p_idx - q_idx) Z a
          else 0) = multiKernOp hi K_op p (fgTuple f g 0 0) n Z a := fun idx _ => by
      rw [Finset.sum_eq_single 0]
      · rw [Finset.sum_eq_single 0]
        · simp
        · intro q _ hq0; simp [hq0]
        · intro h0; exact absurd (Finset.mem_range.2 (Nat.succ_pos _)) h0
      · intro p _ hp0
        refine Finset.sum_eq_zero fun q _ => ite_eq_right_iff.2 fun h => absurd (by omega : p = 0) hp0
      · intro h0; exact absurd (Finset.mem_range.2 (Nat.succ_pos _)) h0
    rw [Finset.sum_congr rfl hin, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← h00]; push_cast; ring
  rw [hlin_sub, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun idx _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p_idx _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun q_idx _ => by split_ifs <;> ring

/-- Single-degree `n` polarized `H^k` estimates for `velTerm1` differences and quadratic differences. -/
private lemma velCut_term1_Hm (ϱ : GevreyBump) {lo hi N₀ : ℝ}
    (hlo : 0 < lo) (hlt : lo < hi) (hN₀ : 0 < N₀)
    {p : ℝ → ℝ} (hp_cd : ContDiff ℝ ∞ p) (hp_zero : ∀ y, |y| ∉ Ioo lo hi → p y = 0)
    (k : ℕ) (hk : 7 ≤ k) :
    ∃ C_t ε₀ : ℝ, 0 < C_t ∧ 0 < ε₀ ∧ ε₀ ≤ 1 / 16 ∧
      ∀ (N d : ℝ), N₀ ≤ N → 4 * (hi + 1) ≤ d →
      ∀ (Z f g : ℝ × ℝ → ℝ) (δ δ_fg η ζ : ℝ),
        0 ≤ δ → δ ≤ ε₀ → 0 ≤ δ_fg → δ_fg ≤ ε₀ → 0 ≤ η → η ≤ ε₀ → 0 ≤ ζ →
        ContDiff ℝ (k + 2 : ℕ) Z → (∀ x y : ℝ, Z (x + 2 * π * N, y) = Z (x, y)) →
        (∀ l ≤ k + 2, ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ l Z q‖ ≤ δ) →
        ContDiff ℝ (2 : ℕ) f → (∀ x y : ℝ, f (x + 2 * π * N, y) = f (x, y)) →
        (∀ l ≤ 2, ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ l f q‖ ≤ δ_fg) →
        HmCylJ (2 * π * N) lo hi k k f η →
        ContDiff ℝ (2 : ℕ) g → (∀ x y : ℝ, g (x + 2 * π * N, y) = g (x, y)) →
        (∀ l ≤ 2, ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ l g q‖ ≤ δ_fg) →
        HmCylJ (2 * π * N) lo hi k k g η →
        HmCylJ (2 * π * N) lo hi k k (fun q => f q - g q) ζ →
        ∀ n : ℕ,
          HmCylJ (2 * π * N) lo hi k k
            (fun a => SmoothVel.velTerm1 hi (fun u => ϱ.toFun (u / d)) p (fun q => Z q + f q) n a -
                      SmoothVel.velTerm1 hi (fun u => ϱ.toFun (u / d)) p (fun q => Z q + g q) n a)
            (C_t * ζ * (((n : ℝ) + 1) ^ 3 * (1 / 16 : ℝ) ^ n)) ∧
          HmCylJ (2 * π * N) lo hi k k
            (fun a => (SmoothVel.velTerm1 hi (fun u => ϱ.toFun (u / d)) p (fun q => Z q + f q) n a -
                       SmoothVel.velTerm1 hi (fun u => ϱ.toFun (u / d)) p Z n a -
                       ((n + 1 : ℝ) * (2 * π)⁻¹) * multiKernOp hi (fun z => ϱ.toFun (z.1 / d) * K1 (n + 1) z) p (fun _ : Fin 1 => f) n Z a) -
                      (SmoothVel.velTerm1 hi (fun u => ϱ.toFun (u / d)) p (fun q => Z q + g q) n a -
                       SmoothVel.velTerm1 hi (fun u => ϱ.toFun (u / d)) p Z n a -
                       ((n + 1 : ℝ) * (2 * π)⁻¹) * multiKernOp hi (fun z => ϱ.toFun (z.1 / d) * K1 (n + 1) z) p (fun _ : Fin 1 => g) n Z a))
            (C_t * η * ζ * (((n : ℝ) + 1) ^ 3 * (1 / 16 : ℝ) ^ n)) := by
  have hhi_pos : 0 < hi := hlo.trans hlt
  obtain ⟨C_op, R_op, hCop_pos, hRop_ge, hOp⟩ := multiKernOp_Hm_bound hlo hlt hN₀ hp_cd hp_zero k hk
  obtain ⟨Mp, hMp_nn, hMp⟩ := exists_bound_deriv_iterate hlo hlt hp_cd hp_zero 0
  have hp_bd : ∀ y : ℝ, |p y| ≤ Mp := fun y => by simpa using hMp 0 le_rfl y
  let r₀ : ℝ := bandRad lo
  have hr₀_pos : 0 < r₀ := bandRad_pos hlo
  have hr₀_lt1 : r₀ < 1 := bandRad_lt_one
  have hr₀_inv_gt1 : 1 ≤ r₀⁻¹ := (one_le_inv₀ hr₀_pos).2 hr₀_lt1.le
  let M_far_base : ℝ := 8 * hi / r₀ ^ 2 + 8 * hi
  have hMfb_pos : 0 < M_far_base := by dsimp only [M_far_base]; positivity
  let C_K : ℝ := 1 + M_far_base
  have hCK_pos : 0 < C_K := by dsimp only [C_K]; positivity
  let ε₀ : ℝ := min (1 / 16) (1 / (32 * R_op * r₀⁻¹))
  have hε₀_pos : 0 < ε₀ := lt_min (by norm_num) (by positivity)
  let C_t : ℝ := 16 * (2 * π)⁻¹ * C_op * C_K * R_op ^ 2 * r₀⁻¹
  have hCt_pos : 0 < C_t := by dsimp only [C_t]; positivity
  refine ⟨C_t, ε₀, hCt_pos, hε₀_pos, min_le_left _ _, ?_⟩
  intro N d hN_ge hd Z f g δ δ_fg η ζ hδ0 hδ_le hδfg0 hδfg_le hη0 hη_le hζ0
    hZ_cd hZ_per hZ_bd hf_cd hf_per hf_bd hf_hm hg_cd hg_per hg_bd hg_hm hfg_hm n
  have hN_pos : 0 < N := lt_of_lt_of_le hN₀ hN_ge
  have hP_pos : 0 < 2 * π * N := by positivity
  let S : Set (ℝ × ℝ) := (univ : Set ℝ) ×ˢ Icc (-(2 * hi)) (2 * hi)
  have hae0 : ∀ᵐ z : ℝ × ℝ ∂(volume.restrict S), z ≠ (0, 0) :=
    ae_restrict_of_ae (by
      have h0 : volume ({(0, 0)} : Set (ℝ × ℝ)) = 0 := measure_singleton _
      exact mem_ae_iff.2 (by simp [Set.compl_ofPred, h0]))
  let R_env : ℝ := max 1 (2 * hi)
  let env : ℝ × ℝ → ℝ := fun z => if rad z ≤ 1 then (rad z)⁻¹ else if |z.1| ≤ 1 then 1 else (|z.1| ^ 2)⁻¹
  have henv_intS : IntegrableOn env S volume :=
    (SmoothVel.integrable_strip_env (R := R_env) (le_max_left _ _)).1.mono_set
      (Set.prod_mono Subset.rfl (Icc_subset_Icc (by linarith [le_max_right 1 (2 * hi)]) (le_max_right _ _)))
  have hZ_cd2 : ContDiff ℝ (2 : ℕ) Z := hZ_cd.of_le (Nat.cast_le.2 (by omega))
  have hZ_bd2 : ∀ j ≤ 2, ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ j Z q‖ ≤ δ := fun j hj q => hZ_bd j (by omega) q
  have hZ_diff : ∀ a z : ℝ × ℝ, |Z a - Z (a - z)| ≤ 2 * δ * min 1 (rad z) := fun a z => by
    simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using
      norm_iteratedFDeriv_diff_le (m := 0) hδ0 hZ_cd2 hZ_bd2 z (j := 0) (Nat.zero_le _) a
  have hf_diff : ∀ a z : ℝ × ℝ, |f a - f (a - z)| ≤ 2 * δ_fg * min 1 (rad z) := fun a z => by
    simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using
      norm_iteratedFDeriv_diff_le (m := 0) hδfg0 hf_cd hf_bd z (j := 0) (Nat.zero_le _) a
  have hg_diff : ∀ a z : ℝ × ℝ, |g a - g (a - z)| ≤ 2 * δ_fg * min 1 (rad z) := fun a z => by
    simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using
      norm_iteratedFDeriv_diff_le (m := 0) hδfg0 hg_cd hg_bd z (j := 0) (Nat.zero_le _) a
  have hηδ_small : R_op * r₀⁻¹ * (η + δ) ≤ 1 / 16 := by
    have h1 : η + δ ≤ 2 * (1 / (32 * R_op * r₀⁻¹)) := by
      linarith [hη_le.trans (min_le_right _ _), hδ_le.trans (min_le_right _ _)]
    have hpos : 0 < R_op * r₀⁻¹ := by positivity
    calc R_op * r₀⁻¹ * (η + δ) ≤ R_op * r₀⁻¹ * (2 * (1 / (32 * R_op * r₀⁻¹))) :=
          mul_le_mul_of_nonneg_left h1 hpos.le
      _ = 1 / 16 := by field_simp; ring
  let K1_d : ℝ × ℝ → ℝ := fun z => ϱ.toFun (z.1 / d) * K1 (n + 1) z
  have hK1_p := velKern1_props ϱ hlo hlt hd n
  have hOp_K1 : ∀ (p_idx q_idx : ℕ), p_idx + q_idx ≤ n →
      HmCylJ (2 * π * N) lo hi k k
        (multiKernOp hi K1_d p (fgTuple f g p_idx q_idx) (n - p_idx - q_idx) Z)
        (C_op * (C_K * r₀⁻¹ ^ n) * R_op ^ (n + 1) * (ζ * η ^ (p_idx + q_idx)) * δ ^ (n - p_idx - q_idx)) := by
    intro p_idx q_idx hpq
    have hst : (1 + p_idx + q_idx) + (n - p_idx - q_idx) = n + 1 := by omega
    have hraw := hOp N hN_ge (1 + p_idx + q_idx) (n - p_idx - q_idx) (by omega)
      K1_d (Lpoly (n + 1)) 1 (r₀⁻¹ ^ n * M_far_base) zero_le_one hK1_p.1
      hK1_p.2.1 hK1_p.2.2.1 hK1_p.2.2.2.1
      (by simpa only [hst] using hK1_p.2.2.2.2.1)
      (fun {c} hc u => hK1_p.2.2.2.2.2.1 hc u)
      (by simpa only [hst] using hK1_p.2.2.2.2.2.2.1)
      hK1_p.2.2.2.2.2.2.2.1 hK1_p.2.2.2.2.2.2.2.2
      (fgTuple f g p_idx q_idx) (fgBound ζ η p_idx q_idx)
      (fun r => by dsimp only [fgBound]; split_ifs <;> assumption)
      (fun r => by dsimp only [fgTuple]; split_ifs; exact (hf_cd.continuous.sub hg_cd.continuous).continuousOn; exact hf_cd.continuous.continuousOn; exact hg_cd.continuous.continuousOn)
      (fun r x y => by dsimp only [fgTuple]; split_ifs; exact congrArg₂ (· - ·) (hf_per x y) (hg_per x y); exact hf_per x y; exact hg_per x y)
      (fun r => by dsimp only [fgTuple, fgBound]; split_ifs <;> assumption)
      Z δ hδ0 hZ_cd hZ_per hZ_bd
    rw [hst, prod_fgBound] at hraw
    have hM_le : 1 + r₀⁻¹ ^ n * M_far_base ≤ C_K * r₀⁻¹ ^ n := by
      have h1pow : (1 : ℝ) ≤ r₀⁻¹ ^ n := one_le_pow₀ hr₀_inv_gt1
      dsimp only [C_K]; nlinarith
    exact HmCylJ_mono_A (by positivity) (by gcongr) hraw
  have hint_fg_K1 : ∀ (a : ℝ × ℝ) (p_idx q_idx : ℕ), p_idx + q_idx ≤ n →
      IntegrableOn (fun z : ℝ × ℝ => K1_d z * p (a.2 - z.2) *
        (∏ r : Fin (1 + p_idx + q_idx), (fgTuple f g p_idx q_idx r a - fgTuple f g p_idx q_idx r (a - z))) *
        (Z a - Z (a - z)) ^ (n - p_idx - q_idx)) S volume := fun a p_idx q_idx hpq => by
    have hm : Measurable (fun z : ℝ × ℝ => K1_d z * p (a.2 - z.2) *
        (∏ r : Fin (1 + p_idx + q_idx), (fgTuple f g p_idx q_idx r a - fgTuple f g p_idx q_idx r (a - z))) *
        (Z a - Z (a - z)) ^ (n - p_idx - q_idx)) :=
      ((hK1_p.2.1.mul (hp_cd.continuous.comp (continuous_const.sub continuous_snd)).measurable).mul
        (Finset.measurable_prod _ fun r _ => by
          dsimp only [fgTuple]; split_ifs
          · exact (continuous_const.sub ((hf_cd.continuous.sub hg_cd.continuous).comp (continuous_const.sub continuous_id))).measurable
          · exact (continuous_const.sub (hf_cd.continuous.comp (continuous_const.sub continuous_id))).measurable
          · exact (continuous_const.sub (hg_cd.continuous.comp (continuous_const.sub continuous_id))).measurable)).mul
        ((continuous_const.sub (hZ_cd2.continuous.comp (continuous_const.sub continuous_id))).pow _).measurable
    let C_int : ℝ := Mp * (4 * δ_fg + 1) ^ (1 + p_idx + q_idx) * (2 * δ + 1) ^ (n - p_idx - q_idx)
    refine (henv_intS.const_mul C_int).mono' hm.aestronglyMeasurable (hae0.mono fun z hne => ?_)
    simp only [Real.norm_eq_abs, prod_fgTuple, abs_mul, abs_pow]
    have hK1_le : |K1_d z| ≤ (rad z)⁻¹ ^ (n + 2) := by
      dsimp only [K1_d]; rw [abs_mul, abs_of_nonneg (ϱ.range _).1]
      exact (mul_le_mul (ϱ.range _).2 (abs_K1_le (n + 1) hne) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    have hfg_d : |(f a - f (a - z)) - (g a - g (a - z))| ≤ (4 * δ_fg + 1) * min 1 (rad z) := by
      have h1 := (abs_sub _ _).trans (add_le_add (hf_diff a z) (hg_diff a z))
      have hmn : 0 ≤ min 1 (rad z) := le_min zero_le_one (rad_nonneg z); nlinarith
    have hf_d : |f a - f (a - z)| ≤ (4 * δ_fg + 1) * min 1 (rad z) :=
      (hf_diff a z).trans (mul_le_mul_of_nonneg_right (by linarith) (le_min zero_le_one (rad_nonneg z)))
    have hg_d : |g a - g (a - z)| ≤ (4 * δ_fg + 1) * min 1 (rad z) :=
      (hg_diff a z).trans (mul_le_mul_of_nonneg_right (by linarith) (le_min zero_le_one (rad_nonneg z)))
    have hZ_d : |Z a - Z (a - z)| ≤ (2 * δ + 1) * min 1 (rad z) :=
      (hZ_diff a z).trans (mul_le_mul_of_nonneg_right (by linarith) (le_min zero_le_one (rad_nonneg z)))
    have hr := rad_nonneg z
    have hpow_m : min 1 (rad z) * min 1 (rad z) ^ p_idx * min 1 (rad z) ^ q_idx * min 1 (rad z) ^ (n - p_idx - q_idx) =
        min 1 (rad z) ^ (n + 1) := by
      rw [← pow_succ', ← pow_add, ← pow_add, show p_idx + 1 + q_idx + (n - p_idx - q_idx) = n + 1 by omega]
    calc |K1_d z| * |p (a.2 - z.2)| * (|(f a - f (a - z)) - (g a - g (a - z))| * |f a - f (a - z)| ^ p_idx * |g a - g (a - z)| ^ q_idx) *
            |Z a - Z (a - z)| ^ (n - p_idx - q_idx)
        ≤ (rad z)⁻¹ ^ (n + 2) * Mp *
            (((4 * δ_fg + 1) * min 1 (rad z)) * ((4 * δ_fg + 1) * min 1 (rad z)) ^ p_idx * ((4 * δ_fg + 1) * min 1 (rad z)) ^ q_idx) *
            ((2 * δ + 1) * min 1 (rad z)) ^ (n - p_idx - q_idx) := by
          have h3 := hp_bd (a.2 - z.2)
          have hp1 := pow_le_pow_left₀ (abs_nonneg _) hf_d p_idx
          have hp2 := pow_le_pow_left₀ (abs_nonneg _) hg_d q_idx
          have hp3 := pow_le_pow_left₀ (abs_nonneg _) hZ_d (n - p_idx - q_idx)
          gcongr
      _ = C_int * ((rad z)⁻¹ ^ (n + 2) * min 1 (rad z) ^ (n + 1)) := by
          simp_rw [mul_pow]; dsimp only [C_int]
          have h4p : (4 * δ_fg + 1) * (4 * δ_fg + 1) ^ p_idx * (4 * δ_fg + 1) ^ q_idx = (4 * δ_fg + 1) ^ (1 + p_idx + q_idx) := by
            rw [← pow_succ', ← pow_add, show p_idx + 1 + q_idx = 1 + p_idx + q_idx by omega]
          calc _ = Mp * ((4 * δ_fg + 1) * (4 * δ_fg + 1) ^ p_idx * (4 * δ_fg + 1) ^ q_idx) * (2 * δ + 1) ^ (n - p_idx - q_idx) *
                ((rad z)⁻¹ ^ (n + 2) * (min 1 (rad z) * min 1 (rad z) ^ p_idx * min 1 (rad z) ^ q_idx * min 1 (rad z) ^ (n - p_idx - q_idx))) := by ring
            _ = _ := by rw [h4p, hpow_m]
      _ ≤ C_int * env z := mul_le_mul_of_nonneg_left (rad_pow_min_le_env hne) (by dsimp only [C_int]; positivity)
  have hint_Y1 : ∀ (a : ℝ × ℝ) (Y : ℝ × ℝ → ℝ), ContDiff ℝ (2 : ℕ) Y →
      (∀ z, |Y a - Y (a - z)| ≤ (2 * (δ + δ_fg) + 1) * min 1 (rad z)) →
      IntegrableOn (fun z : ℝ × ℝ => K1_d z * p (a.2 - z.2) * (Y a - Y (a - z)) ^ (n + 1)) S volume := fun a Y hY hYd => by
    have hm : Measurable (fun z : ℝ × ℝ => K1_d z * p (a.2 - z.2) * (Y a - Y (a - z)) ^ (n + 1)) :=
      (hK1_p.2.1.mul (hp_cd.continuous.comp (continuous_const.sub continuous_snd)).measurable).mul
        ((continuous_const.sub (hY.continuous.comp (continuous_const.sub continuous_id))).pow _).measurable
    refine (henv_intS.const_mul (Mp * (2 * (δ + δ_fg) + 1) ^ (n + 1))).mono' hm.aestronglyMeasurable (hae0.mono fun z hne => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow]
    have hK1_le : |K1_d z| ≤ (rad z)⁻¹ ^ (n + 2) := by
      dsimp only [K1_d]; rw [abs_mul, abs_of_nonneg (ϱ.range _).1]
      exact (mul_le_mul (ϱ.range _).2 (abs_K1_le (n + 1) hne) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    have hp := pow_le_pow_left₀ (abs_nonneg _) (hYd z) (n + 1); rw [mul_pow] at hp
    calc |K1_d z| * |p (a.2 - z.2)| * |Y a - Y (a - z)| ^ (n + 1)
        ≤ (rad z)⁻¹ ^ (n + 2) * Mp * ((2 * (δ + δ_fg) + 1) ^ (n + 1) * min 1 (rad z) ^ (n + 1)) := by
          have h3 := hp_bd (a.2 - z.2); have hr := rad_nonneg z; gcongr
      _ = (Mp * (2 * (δ + δ_fg) + 1) ^ (n + 1)) * ((rad z)⁻¹ ^ (n + 2) * min 1 (rad z) ^ (n + 1)) := by ring
      _ ≤ (Mp * (2 * (δ + δ_fg) + 1) ^ (n + 1)) * env z := mul_le_mul_of_nonneg_left (rad_pow_min_le_env hne) (by positivity)
  have hZf_d : ∀ a z, |(Z a + f a) - (Z (a - z) + f (a - z))| ≤ (2 * (δ + δ_fg) + 1) * min 1 (rad z) := fun a z => by
    rw [show (Z a + f a) - (Z (a - z) + f (a - z)) = (Z a - Z (a - z)) + (f a - f (a - z)) by ring]
    have h1 := (abs_add_le _ _).trans (add_le_add (hZ_diff a z) (hf_diff a z))
    have hmn : 0 ≤ min 1 (rad z) := le_min zero_le_one (rad_nonneg z); nlinarith
  have hZg_d : ∀ a z, |(Z a + g a) - (Z (a - z) + g (a - z))| ≤ (2 * (δ + δ_fg) + 1) * min 1 (rad z) := fun a z => by
    rw [show (Z a + g a) - (Z (a - z) + g (a - z)) = (Z a - Z (a - z)) + (g a - g (a - z)) by ring]
    have h1 := (abs_add_le _ _).trans (add_le_add (hZ_diff a z) (hg_diff a z))
    have hmn : 0 ≤ min 1 (rad z) := le_min zero_le_one (rad_nonneg z); nlinarith
  have hint_lin1 : ∀ (a : ℝ × ℝ) (u : ℝ × ℝ → ℝ), ContDiff ℝ (2 : ℕ) u →
      (∀ z, |u a - u (a - z)| ≤ 2 * δ_fg * min 1 (rad z)) →
      IntegrableOn (fun z : ℝ × ℝ => K1_d z * p (a.2 - z.2) * (∏ _r : Fin 1, (u a - u (a - z))) * (Z a - Z (a - z)) ^ n) S volume := fun a u hu hud => by
    have hm : Measurable (fun z : ℝ × ℝ => K1_d z * p (a.2 - z.2) * (∏ _r : Fin 1, (u a - u (a - z))) * (Z a - Z (a - z)) ^ n) :=
      ((hK1_p.2.1.mul (hp_cd.continuous.comp (continuous_const.sub continuous_snd)).measurable).mul
        (Finset.measurable_prod _ fun _ _ => (continuous_const.sub (hu.continuous.comp (continuous_const.sub continuous_id))).measurable)).mul
        ((continuous_const.sub (hZ_cd2.continuous.comp (continuous_const.sub continuous_id))).pow _).measurable
    refine (henv_intS.const_mul (Mp * (2 * δ_fg) * (2 * δ) ^ n)).mono' hm.aestronglyMeasurable (hae0.mono fun z hne => ?_)
    rw [Real.norm_eq_abs, Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_one, abs_mul, abs_mul, abs_mul, abs_pow]
    have hK1_le : |K1_d z| ≤ (rad z)⁻¹ ^ (n + 2) := by
      dsimp only [K1_d]; rw [abs_mul, abs_of_nonneg (ϱ.range _).1]
      exact (mul_le_mul (ϱ.range _).2 (abs_K1_le (n + 1) hne) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    have hpZ := pow_le_pow_left₀ (abs_nonneg _) (hZ_diff a z) n; rw [mul_pow] at hpZ
    calc |K1_d z| * |p (a.2 - z.2)| * |u a - u (a - z)| * |Z a - Z (a - z)| ^ n
        ≤ (rad z)⁻¹ ^ (n + 2) * Mp * (2 * δ_fg * min 1 (rad z)) * ((2 * δ) ^ n * min 1 (rad z) ^ n) := by
          have h3 := hp_bd (a.2 - z.2); have hu' := hud z; have hr := rad_nonneg z; gcongr
      _ = (Mp * (2 * δ_fg) * (2 * δ) ^ n) * ((rad z)⁻¹ ^ (n + 2) * min 1 (rad z) ^ (n + 1)) := by rw [pow_succ']; ring
      _ ≤ (Mp * (2 * δ_fg) * (2 * δ) ^ n) * env z := mul_le_mul_of_nonneg_left (rad_pow_min_le_env hne) (by positivity)
  have hB_diff_le : (2 * π)⁻¹ * (C_op * (C_K * r₀⁻¹ ^ n) * R_op ^ (n + 1) * ζ * (((n : ℝ) + 1) * (η + δ) ^ n)) ≤
      C_t * ζ * (((n : ℝ) + 1) ^ 3 * (1 / 16 : ℝ) ^ n) := by
    have hpow : (r₀⁻¹ ^ n * R_op ^ n) * (η + δ) ^ n ≤ (1 / 16 : ℝ) ^ n := by
      rw [← mul_pow, ← mul_pow, mul_comm r₀⁻¹ R_op]
      exact pow_le_pow_left₀ (by positivity) hηδ_small n
    have h1le_R : R_op ≤ R_op ^ 2 := by nlinarith
    have h1le_r : (1 : ℝ) ≤ r₀⁻¹ := hr₀_inv_gt1
    have h1le_n : ((n : ℝ) + 1) ≤ ((n : ℝ) + 1) ^ 3 :=
      le_self_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by norm_num)
    dsimp only [C_t]
    calc (2 * π)⁻¹ * (C_op * (C_K * r₀⁻¹ ^ n) * R_op ^ (n + 1) * ζ * (((n : ℝ) + 1) * (η + δ) ^ n))
        = 1 * (2 * π)⁻¹ * C_op * C_K * R_op * 1 * ζ * ((n : ℝ) + 1) * ((r₀⁻¹ ^ n * R_op ^ n) * (η + δ) ^ n) := by
          rw [pow_succ]; ring
      _ ≤ 16 * (2 * π)⁻¹ * C_op * C_K * R_op ^ 2 * r₀⁻¹ * ζ * ((n : ℝ) + 1) ^ 3 * (1 / 16 : ℝ) ^ n := by
          have h1_16 : (1 : ℝ) ≤ 16 := by norm_num
          gcongr
      _ = _ := by ring
  have hB_qdiff_le : (2 * π)⁻¹ * (C_op * (C_K * r₀⁻¹ ^ n) * R_op ^ (n + 1) * ζ *
        (((n : ℝ) + 1) * (n : ℝ) * η * (η + δ) ^ (n - 1))) ≤
      C_t * η * ζ * (((n : ℝ) + 1) ^ 3 * (1 / 16 : ℝ) ^ n) := by
    cases n with
    | zero => simp; positivity
    | succ m =>
      have hpow : (r₀⁻¹ ^ m * R_op ^ m) * (η + δ) ^ m ≤ (1 / 16 : ℝ) ^ m := by
        rw [← mul_pow, ← mul_pow, mul_comm r₀⁻¹ R_op]
        exact pow_le_pow_left₀ (by positivity) hηδ_small m
      have hnm_le : (((m + 1 : ℕ) : ℝ) + 1) * ((m + 1 : ℕ) : ℝ) ≤ (((m + 1 : ℕ) : ℝ) + 1) ^ 3 := by
        have h1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) (m + 1)]
        have h2 : ((m + 1 : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) + 1 := by linarith
        have h3 : (((m + 1 : ℕ) : ℝ) + 1) ^ 2 ≤ (((m + 1 : ℕ) : ℝ) + 1) ^ 3 :=
          pow_le_pow_right₀ h1 (by norm_num)
        exact (mul_le_mul_of_nonneg_left h2 (by linarith)).trans ((sq _).symm.le.trans h3)
      rw [Nat.add_sub_cancel]; dsimp only [C_t]
      calc (2 * π)⁻¹ * (C_op * (C_K * r₀⁻¹ ^ (m + 1)) * R_op ^ (m + 2) * ζ *
              ((((m + 1 : ℕ) : ℝ) + 1) * ((m + 1 : ℕ) : ℝ) * η * (η + δ) ^ m))
          = (2 * π)⁻¹ * C_op * C_K * R_op ^ 2 * r₀⁻¹ * η * ζ *
              ((((m + 1 : ℕ) : ℝ) + 1) * ((m + 1 : ℕ) : ℝ)) * ((r₀⁻¹ ^ m * R_op ^ m) * (η + δ) ^ m) := by
            rw [pow_succ, show m + 2 = m + 1 + 1 by omega, pow_succ, pow_succ]; ring
        _ ≤ (2 * π)⁻¹ * C_op * C_K * R_op ^ 2 * r₀⁻¹ * η * ζ *
              ((((m + 1 : ℕ) : ℝ) + 1) ^ 3) * (1 / 16 : ℝ) ^ m := by gcongr
        _ = 16 * (2 * π)⁻¹ * C_op * C_K * R_op ^ 2 * r₀⁻¹ * η * ζ *
              ((((m + 1 : ℕ) : ℝ) + 1) ^ 3 * (1 / 16 : ℝ) ^ (m + 1)) := by rw [pow_succ]; ring
  refine ⟨?_, ?_⟩
  · have hfun : (fun a => SmoothVel.velTerm1 hi (fun u => ϱ.toFun (u / d)) p (fun q => Z q + f q) n a -
          SmoothVel.velTerm1 hi (fun u => ϱ.toFun (u / d)) p (fun q => Z q + g q) n a) =
        fun a => (2 * π)⁻¹ * ∑ idx ∈ Finset.range (n + 1), ∑ p_idx ∈ Finset.range (idx + 1), ∑ q_idx ∈ Finset.range (n - idx + 1),
          ((idx.choose p_idx * (n - idx).choose q_idx : ℕ) : ℝ) *
            multiKernOp hi K1_d p (fgTuple f g p_idx q_idx) (n - p_idx - q_idx) Z a := by
      ext a; dsimp only [SmoothVel.velTerm1]
      rw [← mul_sub, integral_expand_diff n a
        (hint_Y1 a (fun q => Z q + f q) (hZ_cd2.add hf_cd) (hZf_d a))
        (hint_Y1 a (fun q => Z q + g q) (hZ_cd2.add hg_cd) (hZg_d a)) (hint_fg_K1 a)]
    rw [hfun]
    have h1 := HmCylJ_const_mul hP_pos hlo hlt k k (2 * π)⁻¹ (by positivity)
      (triple_sum_HmCylJ_diff hP_pos hlo hlt k n (by positivity) hη0 hδ0 hζ0 hOp_K1)
    rw [abs_of_pos (by positivity : (0 : ℝ) < (2 * π)⁻¹)] at h1
    exact HmCylJ_mono_A (by positivity) hB_diff_le h1
  · have hfun : (fun a => (SmoothVel.velTerm1 hi (fun u => ϱ.toFun (u / d)) p (fun q => Z q + f q) n a -
            SmoothVel.velTerm1 hi (fun u => ϱ.toFun (u / d)) p Z n a -
            ((n + 1 : ℝ) * (2 * π)⁻¹) * multiKernOp hi K1_d p (fun _ : Fin 1 => f) n Z a) -
           (SmoothVel.velTerm1 hi (fun u => ϱ.toFun (u / d)) p (fun q => Z q + g q) n a -
            SmoothVel.velTerm1 hi (fun u => ϱ.toFun (u / d)) p Z n a -
            ((n + 1 : ℝ) * (2 * π)⁻¹) * multiKernOp hi K1_d p (fun _ : Fin 1 => g) n Z a)) =
        fun a => (2 * π)⁻¹ * ∑ idx ∈ Finset.range (n + 1), ∑ p_idx ∈ Finset.range (idx + 1), ∑ q_idx ∈ Finset.range (n - idx + 1),
          if p_idx + q_idx = 0 then (0 : ℝ) else
            ((idx.choose p_idx * (n - idx).choose q_idx : ℕ) : ℝ) *
              multiKernOp hi K1_d p (fgTuple f g p_idx q_idx) (n - p_idx - q_idx) Z a := by
      ext a; dsimp only [SmoothVel.velTerm1]
      have halg : ((2 * π)⁻¹ * (∫ z in S, K1_d z * p (a.2 - z.2) * ((Z a + f a) - (Z (a - z) + f (a - z))) ^ (n + 1)) -
            (2 * π)⁻¹ * (∫ z in S, K1_d z * p (a.2 - z.2) * (Z a - Z (a - z)) ^ (n + 1)) -
            ((n + 1 : ℝ) * (2 * π)⁻¹) * multiKernOp hi K1_d p (fun _ : Fin 1 => f) n Z a) -
          ((2 * π)⁻¹ * (∫ z in S, K1_d z * p (a.2 - z.2) * ((Z a + g a) - (Z (a - z) + g (a - z))) ^ (n + 1)) -
            (2 * π)⁻¹ * (∫ z in S, K1_d z * p (a.2 - z.2) * (Z a - Z (a - z)) ^ (n + 1)) -
            ((n + 1 : ℝ) * (2 * π)⁻¹) * multiKernOp hi K1_d p (fun _ : Fin 1 => g) n Z a) =
          (2 * π)⁻¹ * (((∫ z in S, K1_d z * p (a.2 - z.2) * ((Z a + f a) - (Z (a - z) + f (a - z))) ^ (n + 1)) -
            (∫ z in S, K1_d z * p (a.2 - z.2) * ((Z a + g a) - (Z (a - z) + g (a - z))) ^ (n + 1))) -
            ((n : ℝ) + 1) * (multiKernOp hi K1_d p (fun _ : Fin 1 => f) n Z a - multiKernOp hi K1_d p (fun _ : Fin 1 => g) n Z a)) := by ring
      rw [halg, integral_expand_qdiff n a
        (hint_Y1 a (fun q => Z q + f q) (hZ_cd2.add hf_cd) (hZf_d a))
        (hint_Y1 a (fun q => Z q + g q) (hZ_cd2.add hg_cd) (hZg_d a))
        (hint_lin1 a f hf_cd (hf_diff a))
        (hint_lin1 a g hg_cd (hg_diff a)) (hint_fg_K1 a)]
    rw [hfun]
    have h1 := HmCylJ_const_mul hP_pos hlo hlt k k (2 * π)⁻¹ (by positivity)
      (triple_sum_HmCylJ_qdiff hP_pos hlo hlt k n (by positivity) hη0 hδ0 hζ0 hOp_K1)
    rw [abs_of_pos (by positivity : (0 : ℝ) < (2 * π)⁻¹)] at h1
    exact HmCylJ_mono_A (by positivity) hB_qdiff_le h1

private lemma velTerm2_integrables (ϱ : GevreyBump) {lo hi d : ℝ}
    (hlo : 0 < lo) (hlt : lo < hi) (hd : 4 * (hi + 1) ≤ d)
    {p : ℝ → ℝ} (hp_cd : ContDiff ℝ ∞ p) (hp_zero : ∀ y, |y| ∉ Ioo lo hi → p y = 0)
    {Z f g : ℝ × ℝ → ℝ} {δ δ_fg : ℝ} (hδ0 : 0 ≤ δ) (hδfg0 : 0 ≤ δ_fg)
    (hZ_cd2 : ContDiff ℝ (2 : ℕ) Z) (hZ_bd2 : ∀ l ≤ 2, ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ l Z q‖ ≤ δ)
    (hf_cd : ContDiff ℝ (2 : ℕ) f) (hf_bd : ∀ l ≤ 2, ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ l f q‖ ≤ δ_fg)
    (hg_cd : ContDiff ℝ (2 : ℕ) g) (hg_bd : ∀ l ≤ 2, ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ l g q‖ ≤ δ_fg)
    (n : ℕ) :
    let K2_d : ℝ × ℝ → ℝ := fun z => (d⁻¹ * deriv ϱ.toFun (z.1 / d)) * K1 n z + ϱ.toFun (z.1 / d) * K2 n z
    let S : Set (ℝ × ℝ) := (univ : Set ℝ) ×ˢ Icc (-(2 * hi)) (2 * hi)
    (∀ (a : ℝ × ℝ) (p_idx q_idx : ℕ), p_idx + q_idx ≤ n →
      IntegrableOn (fun z : ℝ × ℝ => K2_d z * p (a.2 - z.2) *
        (∏ r : Fin (1 + p_idx + q_idx), (fgTuple f g p_idx q_idx r a - fgTuple f g p_idx q_idx r (a - z))) *
        (Z a - Z (a - z)) ^ (n - p_idx - q_idx)) S volume) ∧
    (∀ a : ℝ × ℝ, IntegrableOn (fun z : ℝ × ℝ => K2_d z * p (a.2 - z.2) * ((Z a + f a) - (Z (a - z) + f (a - z))) ^ (n + 1)) S volume) ∧
    (∀ a : ℝ × ℝ, IntegrableOn (fun z : ℝ × ℝ => K2_d z * p (a.2 - z.2) * ((Z a + g a) - (Z (a - z) + g (a - z))) ^ (n + 1)) S volume) ∧
    (∀ a : ℝ × ℝ, IntegrableOn (fun z : ℝ × ℝ => K2_d z * p (a.2 - z.2) * (∏ _r : Fin 1, (f a - f (a - z))) * (Z a - Z (a - z)) ^ n) S volume) ∧
    (∀ a : ℝ × ℝ, IntegrableOn (fun z : ℝ × ℝ => K2_d z * p (a.2 - z.2) * (∏ _r : Fin 1, (g a - g (a - z))) * (Z a - Z (a - z)) ^ n) S volume) := by
  intro K2_d S
  have hhi_pos : 0 < hi := hlo.trans hlt
  obtain ⟨hϱ'_lt, hϱ'_ge, Mϱ', hMϱ'_nn, hMϱ'⟩ := gevreyBump_deriv_props ϱ
  obtain ⟨Mp, hMp_nn, hMp⟩ := exists_bound_deriv_iterate hlo hlt hp_cd hp_zero 0
  have hp_bd : ∀ y : ℝ, |p y| ≤ Mp := fun y => by simpa using hMp 0 le_rfl y
  obtain ⟨_, _, hK2_p⟩ := velKern2_props ϱ hlo hlt hd n
  have hae0 : ∀ᵐ z : ℝ × ℝ ∂(volume.restrict S), z ≠ (0, 0) :=
    ae_restrict_of_ae (by
      have h0 : volume ({(0, 0)} : Set (ℝ × ℝ)) = 0 := measure_singleton _
      exact mem_ae_iff.2 (by simp [Set.compl_ofPred, h0]))
  let R_env : ℝ := max 1 (2 * hi)
  let env : ℝ × ℝ → ℝ := fun z => if rad z ≤ 1 then (rad z)⁻¹ else if |z.1| ≤ 1 then 1 else (|z.1| ^ 2)⁻¹
  have henv_intS : IntegrableOn env S volume :=
    (SmoothVel.integrable_strip_env (R := R_env) (le_max_left _ _)).1.mono_set
      (Set.prod_mono Subset.rfl (Icc_subset_Icc (by linarith [le_max_right 1 (2 * hi)]) (le_max_right _ _)))
  have hZ_diff : ∀ a z : ℝ × ℝ, |Z a - Z (a - z)| ≤ 2 * δ * min 1 (rad z) := fun a z => by
    simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using
      norm_iteratedFDeriv_diff_le (m := 0) hδ0 hZ_cd2 hZ_bd2 z (j := 0) (Nat.zero_le _) a
  have hf_diff : ∀ a z : ℝ × ℝ, |f a - f (a - z)| ≤ 2 * δ_fg * min 1 (rad z) := fun a z => by
    simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using
      norm_iteratedFDeriv_diff_le (m := 0) hδfg0 hf_cd hf_bd z (j := 0) (Nat.zero_le _) a
  have hg_diff : ∀ a z : ℝ × ℝ, |g a - g (a - z)| ≤ 2 * δ_fg * min 1 (rad z) := fun a z => by
    simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using
      norm_iteratedFDeriv_diff_le (m := 0) hδfg0 hg_cd hg_bd z (j := 0) (Nat.zero_le _) a
  have hK2_pt : ∀ z : ℝ × ℝ, z ≠ 0 →
      |K2_d z| * (min 1 (rad z)) ^ (n + 1) ≤ ((n : ℝ) + 1) * (Mϱ' + 3) * env z := fun z hne =>
    velKern2_pt_env ϱ hlo hlt hd hϱ'_lt hϱ'_ge hMϱ'_nn hMϱ' n hne
  have hint_Y2 : ∀ (a : ℝ × ℝ) (Y : ℝ × ℝ → ℝ), ContDiff ℝ (2 : ℕ) Y →
      (∀ z, |Y a - Y (a - z)| ≤ (2 * (δ + δ_fg) + 1) * min 1 (rad z)) →
      IntegrableOn (fun z : ℝ × ℝ => K2_d z * p (a.2 - z.2) * (Y a - Y (a - z)) ^ (n + 1)) S volume := fun a Y hY hYd => by
    have hm : Measurable (fun z : ℝ × ℝ => K2_d z * p (a.2 - z.2) * (Y a - Y (a - z)) ^ (n + 1)) :=
      (hK2_p.2.2.1.mul (hp_cd.continuous.comp (continuous_const.sub continuous_snd)).measurable).mul
        ((continuous_const.sub (hY.continuous.comp (continuous_const.sub continuous_id))).pow _).measurable
    refine (henv_intS.const_mul (((n : ℝ) + 1) * (Mϱ' + 3) * Mp * (2 * (δ + δ_fg) + 1) ^ (n + 1))).mono' hm.aestronglyMeasurable (hae0.mono fun z hne => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow]
    have hp := pow_le_pow_left₀ (abs_nonneg _) (hYd z) (n + 1); rw [mul_pow] at hp
    calc |K2_d z| * |p (a.2 - z.2)| * |Y a - Y (a - z)| ^ (n + 1)
        ≤ |K2_d z| * Mp * ((2 * (δ + δ_fg) + 1) ^ (n + 1) * min 1 (rad z) ^ (n + 1)) := by
          have h3 := hp_bd (a.2 - z.2); have hr := rad_nonneg z; gcongr
      _ = (Mp * (2 * (δ + δ_fg) + 1) ^ (n + 1)) * (|K2_d z| * min 1 (rad z) ^ (n + 1)) := by ring
      _ ≤ (Mp * (2 * (δ + δ_fg) + 1) ^ (n + 1)) * (((n : ℝ) + 1) * (Mϱ' + 3) * env z) :=
          mul_le_mul_of_nonneg_left (hK2_pt z hne) (by positivity)
      _ = (((n : ℝ) + 1) * (Mϱ' + 3) * Mp * (2 * (δ + δ_fg) + 1) ^ (n + 1)) * env z := by ring
  have hint_lin2 : ∀ (a : ℝ × ℝ) (u : ℝ × ℝ → ℝ), ContDiff ℝ (2 : ℕ) u →
      (∀ z, |u a - u (a - z)| ≤ 2 * δ_fg * min 1 (rad z)) →
      IntegrableOn (fun z : ℝ × ℝ => K2_d z * p (a.2 - z.2) * (∏ _r : Fin 1, (u a - u (a - z))) * (Z a - Z (a - z)) ^ n) S volume := fun a u hu hud => by
    have hm : Measurable (fun z : ℝ × ℝ => K2_d z * p (a.2 - z.2) * (∏ _r : Fin 1, (u a - u (a - z))) * (Z a - Z (a - z)) ^ n) :=
      ((hK2_p.2.2.1.mul (hp_cd.continuous.comp (continuous_const.sub continuous_snd)).measurable).mul
        (Finset.measurable_prod _ fun _ _ => (continuous_const.sub (hu.continuous.comp (continuous_const.sub continuous_id))).measurable)).mul
        ((continuous_const.sub (hZ_cd2.continuous.comp (continuous_const.sub continuous_id))).pow _).measurable
    refine (henv_intS.const_mul (((n : ℝ) + 1) * (Mϱ' + 3) * Mp * (2 * δ_fg) * (2 * δ) ^ n)).mono' hm.aestronglyMeasurable (hae0.mono fun z hne => ?_)
    rw [Real.norm_eq_abs, Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_one, abs_mul, abs_mul, abs_mul, abs_pow]
    have hpZ := pow_le_pow_left₀ (abs_nonneg _) (hZ_diff a z) n; rw [mul_pow] at hpZ
    calc |K2_d z| * |p (a.2 - z.2)| * |u a - u (a - z)| * |Z a - Z (a - z)| ^ n
        ≤ |K2_d z| * Mp * (2 * δ_fg * min 1 (rad z)) * ((2 * δ) ^ n * min 1 (rad z) ^ n) := by
          have h3 := hp_bd (a.2 - z.2); have hu' := hud z; have hr := rad_nonneg z; gcongr
      _ = (Mp * (2 * δ_fg) * (2 * δ) ^ n) * (|K2_d z| * min 1 (rad z) ^ (n + 1)) := by rw [pow_succ']; ring
      _ ≤ (Mp * (2 * δ_fg) * (2 * δ) ^ n) * (((n : ℝ) + 1) * (Mϱ' + 3) * env z) := mul_le_mul_of_nonneg_left (hK2_pt z hne) (by positivity)
      _ = (((n : ℝ) + 1) * (Mϱ' + 3) * Mp * (2 * δ_fg) * (2 * δ) ^ n) * env z := by ring
  refine ⟨fun a p_idx q_idx hpq => ?_, fun a => hint_Y2 a (fun q => Z q + f q) (hZ_cd2.add hf_cd) (fun z => by
      rw [show (Z a + f a) - (Z (a - z) + f (a - z)) = (Z a - Z (a - z)) + (f a - f (a - z)) by ring]
      have h1 := (abs_add_le _ _).trans (add_le_add (hZ_diff a z) (hf_diff a z))
      have hmn : 0 ≤ min 1 (rad z) := le_min zero_le_one (rad_nonneg z); nlinarith),
    fun a => hint_Y2 a (fun q => Z q + g q) (hZ_cd2.add hg_cd) (fun z => by
      rw [show (Z a + g a) - (Z (a - z) + g (a - z)) = (Z a - Z (a - z)) + (g a - g (a - z)) by ring]
      have h1 := (abs_add_le _ _).trans (add_le_add (hZ_diff a z) (hg_diff a z))
      have hmn : 0 ≤ min 1 (rad z) := le_min zero_le_one (rad_nonneg z); nlinarith),
    fun a => hint_lin2 a f hf_cd (hf_diff a),
    fun a => hint_lin2 a g hg_cd (hg_diff a)⟩
  have hm : Measurable (fun z : ℝ × ℝ => K2_d z * p (a.2 - z.2) *
      (∏ r : Fin (1 + p_idx + q_idx), (fgTuple f g p_idx q_idx r a - fgTuple f g p_idx q_idx r (a - z))) *
      (Z a - Z (a - z)) ^ (n - p_idx - q_idx)) :=
    ((hK2_p.2.2.1.mul (hp_cd.continuous.comp (continuous_const.sub continuous_snd)).measurable).mul
      (Finset.measurable_prod _ fun r _ => by
        dsimp only [fgTuple]; split_ifs
        · exact (continuous_const.sub ((hf_cd.continuous.sub hg_cd.continuous).comp (continuous_const.sub continuous_id))).measurable
        · exact (continuous_const.sub (hf_cd.continuous.comp (continuous_const.sub continuous_id))).measurable
        · exact (continuous_const.sub (hg_cd.continuous.comp (continuous_const.sub continuous_id))).measurable)).mul
      ((continuous_const.sub (hZ_cd2.continuous.comp (continuous_const.sub continuous_id))).pow _).measurable
  let C_int : ℝ := ((n : ℝ) + 1) * (Mϱ' + 3) * Mp * (4 * δ_fg + 1) ^ (1 + p_idx + q_idx) * (2 * δ + 1) ^ (n - p_idx - q_idx)
  refine (henv_intS.const_mul C_int).mono' hm.aestronglyMeasurable (hae0.mono fun z hne => ?_)
  simp only [Real.norm_eq_abs, prod_fgTuple, abs_mul, abs_pow]
  have hfg_d : |(f a - f (a - z)) - (g a - g (a - z))| ≤ (4 * δ_fg + 1) * min 1 (rad z) := by
    have h1 := (abs_sub _ _).trans (add_le_add (hf_diff a z) (hg_diff a z))
    have hmn : 0 ≤ min 1 (rad z) := le_min zero_le_one (rad_nonneg z); nlinarith
  have hf_d : |f a - f (a - z)| ≤ (4 * δ_fg + 1) * min 1 (rad z) :=
    (hf_diff a z).trans (mul_le_mul_of_nonneg_right (by linarith) (le_min zero_le_one (rad_nonneg z)))
  have hg_d : |g a - g (a - z)| ≤ (4 * δ_fg + 1) * min 1 (rad z) :=
    (hg_diff a z).trans (mul_le_mul_of_nonneg_right (by linarith) (le_min zero_le_one (rad_nonneg z)))
  have hZ_d : |Z a - Z (a - z)| ≤ (2 * δ + 1) * min 1 (rad z) :=
    (hZ_diff a z).trans (mul_le_mul_of_nonneg_right (by linarith) (le_min zero_le_one (rad_nonneg z)))
  have hr := rad_nonneg z
  have hpow_m : min 1 (rad z) * min 1 (rad z) ^ p_idx * min 1 (rad z) ^ q_idx * min 1 (rad z) ^ (n - p_idx - q_idx) =
      min 1 (rad z) ^ (n + 1) := by
    rw [← pow_succ', ← pow_add, ← pow_add, show p_idx + 1 + q_idx + (n - p_idx - q_idx) = n + 1 by omega]
  have h4p : (4 * δ_fg + 1) * (4 * δ_fg + 1) ^ p_idx * (4 * δ_fg + 1) ^ q_idx = (4 * δ_fg + 1) ^ (1 + p_idx + q_idx) := by
    rw [← pow_succ', ← pow_add, show p_idx + 1 + q_idx = 1 + p_idx + q_idx by omega]
  calc |K2_d z| * |p (a.2 - z.2)| * (|(f a - f (a - z)) - (g a - g (a - z))| * |f a - f (a - z)| ^ p_idx * |g a - g (a - z)| ^ q_idx) *
          |Z a - Z (a - z)| ^ (n - p_idx - q_idx)
      ≤ |K2_d z| * Mp *
          (((4 * δ_fg + 1) * min 1 (rad z)) * ((4 * δ_fg + 1) * min 1 (rad z)) ^ p_idx * ((4 * δ_fg + 1) * min 1 (rad z)) ^ q_idx) *
          ((2 * δ + 1) * min 1 (rad z)) ^ (n - p_idx - q_idx) := by
        have h3 := hp_bd (a.2 - z.2)
        have hp1 := pow_le_pow_left₀ (abs_nonneg _) hf_d p_idx
        have hp2 := pow_le_pow_left₀ (abs_nonneg _) hg_d q_idx
        have hp3 := pow_le_pow_left₀ (abs_nonneg _) hZ_d (n - p_idx - q_idx)
        gcongr
    _ = (Mp * (4 * δ_fg + 1) ^ (1 + p_idx + q_idx) * (2 * δ + 1) ^ (n - p_idx - q_idx)) * (|K2_d z| * min 1 (rad z) ^ (n + 1)) := by
        simp_rw [mul_pow]
        calc _ = Mp * ((4 * δ_fg + 1) * (4 * δ_fg + 1) ^ p_idx * (4 * δ_fg + 1) ^ q_idx) * (2 * δ + 1) ^ (n - p_idx - q_idx) *
              (|K2_d z| * (min 1 (rad z) * min 1 (rad z) ^ p_idx * min 1 (rad z) ^ q_idx * min 1 (rad z) ^ (n - p_idx - q_idx))) := by ring
          _ = _ := by rw [h4p, hpow_m]
    _ ≤ (Mp * (4 * δ_fg + 1) ^ (1 + p_idx + q_idx) * (2 * δ + 1) ^ (n - p_idx - q_idx)) * (((n : ℝ) + 1) * (Mϱ' + 3) * env z) :=
        mul_le_mul_of_nonneg_left (hK2_pt z hne) (by positivity)
    _ = C_int * env z := by dsimp only [C_int]; ring

/-- Single-degree `n` polarized `H^k` estimates for `velTerm2` differences and quadratic differences. -/
private lemma velCut_term2_Hm (ϱ : GevreyBump) {lo hi N₀ : ℝ}
    (hlo : 0 < lo) (hlt : lo < hi) (hN₀ : 0 < N₀)
    {p : ℝ → ℝ} (hp_cd : ContDiff ℝ ∞ p) (hp_zero : ∀ y, |y| ∉ Ioo lo hi → p y = 0)
    (k : ℕ) (hk : 7 ≤ k) :
    ∃ C_t ε₀ : ℝ, 0 < C_t ∧ 0 < ε₀ ∧ ε₀ ≤ 1 / 16 ∧
      ∀ (N d : ℝ), N₀ ≤ N → 4 * (hi + 1) ≤ d →
      ∀ (Z f g : ℝ × ℝ → ℝ) (δ δ_fg η ζ : ℝ),
        0 ≤ δ → δ ≤ ε₀ → 0 ≤ δ_fg → δ_fg ≤ ε₀ → 0 ≤ η → η ≤ ε₀ → 0 ≤ ζ →
        ContDiff ℝ (k + 2 : ℕ) Z → (∀ x y : ℝ, Z (x + 2 * π * N, y) = Z (x, y)) →
        (∀ l ≤ k + 2, ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ l Z q‖ ≤ δ) →
        ContDiff ℝ (2 : ℕ) f → (∀ x y : ℝ, f (x + 2 * π * N, y) = f (x, y)) →
        (∀ l ≤ 2, ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ l f q‖ ≤ δ_fg) →
        HmCylJ (2 * π * N) lo hi k k f η →
        ContDiff ℝ (2 : ℕ) g → (∀ x y : ℝ, g (x + 2 * π * N, y) = g (x, y)) →
        (∀ l ≤ 2, ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ l g q‖ ≤ δ_fg) →
        HmCylJ (2 * π * N) lo hi k k g η →
        HmCylJ (2 * π * N) lo hi k k (fun q => f q - g q) ζ →
        ∀ n : ℕ,
          HmCylJ (2 * π * N) lo hi k k
            (fun a => SmoothVel.velTerm2 hi (fun u => ϱ.toFun (u / d)) (fun u => d⁻¹ * deriv ϱ.toFun (u / d)) p (fun q => Z q + f q) n a -
                      SmoothVel.velTerm2 hi (fun u => ϱ.toFun (u / d)) (fun u => d⁻¹ * deriv ϱ.toFun (u / d)) p (fun q => Z q + g q) n a)
            (C_t * ζ * (((n : ℝ) + 1) ^ 3 * (1 / 16 : ℝ) ^ n)) ∧
          HmCylJ (2 * π * N) lo hi k k
            (fun a => (SmoothVel.velTerm2 hi (fun u => ϱ.toFun (u / d)) (fun u => d⁻¹ * deriv ϱ.toFun (u / d)) p (fun q => Z q + f q) n a -
                       SmoothVel.velTerm2 hi (fun u => ϱ.toFun (u / d)) (fun u => d⁻¹ * deriv ϱ.toFun (u / d)) p Z n a -
                       (-(2 * π)⁻¹) * multiKernOp hi (fun z => (d⁻¹ * deriv ϱ.toFun (z.1 / d)) * K1 n z + ϱ.toFun (z.1 / d) * K2 n z) p (fun _ : Fin 1 => f) n Z a) -
                      (SmoothVel.velTerm2 hi (fun u => ϱ.toFun (u / d)) (fun u => d⁻¹ * deriv ϱ.toFun (u / d)) p (fun q => Z q + g q) n a -
                       SmoothVel.velTerm2 hi (fun u => ϱ.toFun (u / d)) (fun u => d⁻¹ * deriv ϱ.toFun (u / d)) p Z n a -
                       (-(2 * π)⁻¹) * multiKernOp hi (fun z => (d⁻¹ * deriv ϱ.toFun (z.1 / d)) * K1 n z + ϱ.toFun (z.1 / d) * K2 n z) p (fun _ : Fin 1 => g) n Z a))
            (C_t * η * ζ * (((n : ℝ) + 1) ^ 3 * (1 / 16 : ℝ) ^ n)) := by
  have hhi_pos : 0 < hi := hlo.trans hlt
  obtain ⟨C_op, R_op, hCop_pos, hRop_ge, hOp⟩ := multiKernOp_Hm_bound hlo hlt hN₀ hp_cd hp_zero k hk
  obtain ⟨hϱ'_lt, hϱ'_ge, Mϱ', hMϱ'_nn, hMϱ'⟩ := gevreyBump_deriv_props ϱ
  let r₀ : ℝ := bandRad lo
  have hr₀_pos : 0 < r₀ := bandRad_pos hlo
  have hr₀_lt1 : r₀ < 1 := bandRad_lt_one
  have hr₀_inv_gt1 : 1 ≤ r₀⁻¹ := (one_le_inv₀ hr₀_pos).2 hr₀_lt1.le
  let M_far_base : ℝ := 8 * hi / r₀ ^ 2 + 8 * hi
  have hMfb_pos : 0 < M_far_base := by dsimp only [M_far_base]; positivity
  let C_K : ℝ := 3 + 16 * Mϱ' * hi + 3 * M_far_base
  have hCK_pos : 0 < C_K := by dsimp only [C_K]; positivity
  let ε₀ : ℝ := min (1 / 16) (1 / (32 * R_op * r₀⁻¹))
  have hε₀_pos : 0 < ε₀ := lt_min (by norm_num) (by positivity)
  let C_t : ℝ := 16 * (2 * π)⁻¹ * C_op * C_K * R_op ^ 2 * r₀⁻¹
  have hCt_pos : 0 < C_t := by dsimp only [C_t]; positivity
  refine ⟨C_t, ε₀, hCt_pos, hε₀_pos, min_le_left _ _, ?_⟩
  intro N d hN_ge hd Z f g δ δ_fg η ζ hδ0 hδ_le hδfg0 hδfg_le hη0 hη_le hζ0
    hZ_cd hZ_per hZ_bd hf_cd hf_per hf_bd hf_hm hg_cd hg_per hg_bd hg_hm hfg_hm n
  have hN_pos : 0 < N := lt_of_lt_of_le hN₀ hN_ge
  have hP_pos : 0 < 2 * π * N := by positivity
  let S : Set (ℝ × ℝ) := (univ : Set ℝ) ×ˢ Icc (-(2 * hi)) (2 * hi)
  have hZ_cd2 : ContDiff ℝ (2 : ℕ) Z := hZ_cd.of_le (Nat.cast_le.2 (by omega))
  have hZ_bd2 : ∀ j ≤ 2, ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ j Z q‖ ≤ δ := fun j hj q => hZ_bd j (by omega) q
  have hηδ_small : R_op * r₀⁻¹ * (η + δ) ≤ 1 / 16 := by
    have h1 : η + δ ≤ 2 * (1 / (32 * R_op * r₀⁻¹)) := by
      linarith [hη_le.trans (min_le_right _ _), hδ_le.trans (min_le_right _ _)]
    have hpos : 0 < R_op * r₀⁻¹ := by positivity
    calc R_op * r₀⁻¹ * (η + δ) ≤ R_op * r₀⁻¹ * (2 * (1 / (32 * R_op * r₀⁻¹))) :=
          mul_le_mul_of_nonneg_left h1 hpos.le
      _ = 1 / 16 := by field_simp; ring
  let K2_d : ℝ × ℝ → ℝ := fun z => (d⁻¹ * deriv ϱ.toFun (z.1 / d)) * K1 n z + ϱ.toFun (z.1 / d) * K2 n z
  obtain ⟨Mϱ'_k, hMϱ'k_nn, hK2_p⟩ := velKern2_props ϱ hlo hlt hd n
  have hK2_far_M : ∫ z in (S ∩ {z | r₀ ≤ rad z}), |K2_d z| ≤
      16 * Mϱ' * hi + (3 * (n : ℝ) + 1) * r₀⁻¹ ^ n * M_far_base :=
    velKern2_far_bound_with ϱ hlo hlt hd hϱ'_lt hϱ'_ge hMϱ'_nn hMϱ' n
  obtain ⟨hint_fg_K2, hint_Zf, hint_Zg, hint_lf, hint_lg⟩ :=
    velTerm2_integrables ϱ hlo hlt hd hp_cd hp_zero hδ0 hδfg0 hZ_cd2 hZ_bd2 hf_cd hf_bd hg_cd hg_bd n
  have hOp_K2 : ∀ (p_idx q_idx : ℕ), p_idx + q_idx ≤ n →
      HmCylJ (2 * π * N) lo hi k k
        (multiKernOp hi K2_d p (fgTuple f g p_idx q_idx) (n - p_idx - q_idx) Z)
        (C_op * (((n : ℝ) + 1) * C_K * r₀⁻¹ ^ n) * R_op ^ (n + 1) * (ζ * η ^ (p_idx + q_idx)) * δ ^ (n - p_idx - q_idx)) := by
    intro p_idx q_idx hpq
    have hst : (1 + p_idx + q_idx) + (n - p_idx - q_idx) = n + 1 := by omega
    have hraw := hOp N hN_ge (1 + p_idx + q_idx) (n - p_idx - q_idx) (by omega)
      K2_d (fun z => if z = 0 then 0 else rad z ^ (n + 2) * K2 n z)
      (3 * (n : ℝ) + 1) (16 * Mϱ' * hi + (3 * (n : ℝ) + 1) * r₀⁻¹ ^ n * M_far_base)
      (by positivity) (by positivity)
      hK2_p.2.2.1 hK2_p.2.2.2.1 hK2_p.2.2.2.2.1
      (by simpa only [hst] using hK2_p.2.2.2.2.2.1)
      (fun {c} hc u => hK2_p.2.2.2.2.2.2.1 hc u)
      (by simpa only [hst] using hK2_p.2.2.2.2.2.2.2.1)
      hK2_p.2.2.2.2.2.2.2.2.1 hK2_far_M
      (fgTuple f g p_idx q_idx) (fgBound ζ η p_idx q_idx)
      (fun r => by dsimp only [fgBound]; split_ifs <;> assumption)
      (fun r => by dsimp only [fgTuple]; split_ifs; exact (hf_cd.continuous.sub hg_cd.continuous).continuousOn; exact hf_cd.continuous.continuousOn; exact hg_cd.continuous.continuousOn)
      (fun r x y => by dsimp only [fgTuple]; split_ifs; exact congrArg₂ (· - ·) (hf_per x y) (hg_per x y); exact hf_per x y; exact hg_per x y)
      (fun r => by dsimp only [fgTuple, fgBound]; split_ifs <;> assumption)
      Z δ hδ0 hZ_cd hZ_per hZ_bd
    rw [hst, prod_fgBound] at hraw
    have hM_le : (3 * (n : ℝ) + 1) + (16 * Mϱ' * hi + (3 * (n : ℝ) + 1) * r₀⁻¹ ^ n * M_far_base) ≤
        ((n : ℝ) + 1) * C_K * r₀⁻¹ ^ n := by
      have h1pow : (1 : ℝ) ≤ r₀⁻¹ ^ n := one_le_pow₀ hr₀_inv_gt1
      have h3le : 3 * (n : ℝ) + 1 ≤ 3 * ((n : ℝ) + 1) := by linarith
      have h1le : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have h16_nn : 0 ≤ 16 * Mϱ' * hi := by positivity
      have hfb_nn : 0 ≤ r₀⁻¹ ^ n * M_far_base := by positivity
      have h1_le_nr : (1 : ℝ) ≤ ((n : ℝ) + 1) * r₀⁻¹ ^ n :=
        le_trans h1pow (le_mul_of_one_le_left (le_trans zero_le_one h1pow) h1le)
      dsimp only [C_K]
      nlinarith [mul_le_mul_of_nonneg_right h3le (le_trans zero_le_one h1pow),
        mul_le_mul_of_nonneg_right h3le hfb_nn,
        mul_le_mul_of_nonneg_left h1_le_nr h16_nn]
    exact HmCylJ_mono_A (by positivity) (by gcongr) hraw
  have hB_diff_le : (2 * π)⁻¹ * (C_op * (C_K * r₀⁻¹ ^ n) * R_op ^ (n + 1) * ζ * (((n : ℝ) + 1) * (η + δ) ^ n)) ≤
      C_t * ζ * (((n : ℝ) + 1) ^ 3 * (1 / 16 : ℝ) ^ n) := by
    have hpow : (r₀⁻¹ ^ n * R_op ^ n) * (η + δ) ^ n ≤ (1 / 16 : ℝ) ^ n := by
      rw [← mul_pow, ← mul_pow, mul_comm r₀⁻¹ R_op]
      exact pow_le_pow_left₀ (by positivity) hηδ_small n
    have h1le_R : R_op ≤ R_op ^ 2 := by nlinarith
    have h1le_r : (1 : ℝ) ≤ r₀⁻¹ := hr₀_inv_gt1
    have h1le_n : ((n : ℝ) + 1) ≤ ((n : ℝ) + 1) ^ 3 :=
      le_self_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by norm_num)
    dsimp only [C_t]
    calc (2 * π)⁻¹ * (C_op * (C_K * r₀⁻¹ ^ n) * R_op ^ (n + 1) * ζ * (((n : ℝ) + 1) * (η + δ) ^ n))
        = 1 * (2 * π)⁻¹ * C_op * C_K * R_op * 1 * ζ * ((n : ℝ) + 1) * ((r₀⁻¹ ^ n * R_op ^ n) * (η + δ) ^ n) := by
          rw [pow_succ]; ring
      _ ≤ 16 * (2 * π)⁻¹ * C_op * C_K * R_op ^ 2 * r₀⁻¹ * ζ * ((n : ℝ) + 1) ^ 3 * (1 / 16 : ℝ) ^ n := by
          have h1_16 : (1 : ℝ) ≤ 16 := by norm_num
          gcongr
      _ = _ := by ring
  have hB_qdiff_le : (2 * π)⁻¹ * (C_op * (C_K * r₀⁻¹ ^ n) * R_op ^ (n + 1) * ζ *
        (((n : ℝ) + 1) * (n : ℝ) * η * (η + δ) ^ (n - 1))) ≤
      C_t * η * ζ * (((n : ℝ) + 1) ^ 3 * (1 / 16 : ℝ) ^ n) := by
    cases n with
    | zero => simp; positivity
    | succ m =>
      have hpow : (r₀⁻¹ ^ m * R_op ^ m) * (η + δ) ^ m ≤ (1 / 16 : ℝ) ^ m := by
        rw [← mul_pow, ← mul_pow, mul_comm r₀⁻¹ R_op]
        exact pow_le_pow_left₀ (by positivity) hηδ_small m
      have hnm_le : (((m + 1 : ℕ) : ℝ) + 1) * ((m + 1 : ℕ) : ℝ) ≤ (((m + 1 : ℕ) : ℝ) + 1) ^ 3 := by
        have h1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) (m + 1)]
        have h2 : ((m + 1 : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) + 1 := by linarith
        have h3 : (((m + 1 : ℕ) : ℝ) + 1) ^ 2 ≤ (((m + 1 : ℕ) : ℝ) + 1) ^ 3 :=
          pow_le_pow_right₀ h1 (by norm_num)
        exact (mul_le_mul_of_nonneg_left h2 (by linarith)).trans ((sq _).symm.le.trans h3)
      rw [Nat.add_sub_cancel]; dsimp only [C_t]
      calc (2 * π)⁻¹ * (C_op * (C_K * r₀⁻¹ ^ (m + 1)) * R_op ^ (m + 2) * ζ *
              ((((m + 1 : ℕ) : ℝ) + 1) * ((m + 1 : ℕ) : ℝ) * η * (η + δ) ^ m))
          = (2 * π)⁻¹ * C_op * C_K * R_op ^ 2 * r₀⁻¹ * η * ζ *
              ((((m + 1 : ℕ) : ℝ) + 1) * ((m + 1 : ℕ) : ℝ)) * ((r₀⁻¹ ^ m * R_op ^ m) * (η + δ) ^ m) := by
            rw [pow_succ, show m + 2 = m + 1 + 1 by omega, pow_succ, pow_succ]; ring
        _ ≤ (2 * π)⁻¹ * C_op * C_K * R_op ^ 2 * r₀⁻¹ * η * ζ *
              ((((m + 1 : ℕ) : ℝ) + 1) ^ 3) * (1 / 16 : ℝ) ^ m := by gcongr
        _ = 16 * (2 * π)⁻¹ * C_op * C_K * R_op ^ 2 * r₀⁻¹ * η * ζ *
              ((((m + 1 : ℕ) : ℝ) + 1) ^ 3 * (1 / 16 : ℝ) ^ (m + 1)) := by rw [pow_succ]; ring
  refine ⟨?_, ?_⟩
  · have hfun : (fun a => SmoothVel.velTerm2 hi (fun u => ϱ.toFun (u / d)) (fun u => d⁻¹ * deriv ϱ.toFun (u / d)) p (fun q => Z q + f q) n a -
          SmoothVel.velTerm2 hi (fun u => ϱ.toFun (u / d)) (fun u => d⁻¹ * deriv ϱ.toFun (u / d)) p (fun q => Z q + g q) n a) =
        fun a => (-(2 * π)⁻¹ * ((n + 1 : ℝ)⁻¹)) * ∑ idx ∈ Finset.range (n + 1), ∑ p_idx ∈ Finset.range (idx + 1), ∑ q_idx ∈ Finset.range (n - idx + 1),
          ((idx.choose p_idx * (n - idx).choose q_idx : ℕ) : ℝ) *
            multiKernOp hi K2_d p (fgTuple f g p_idx q_idx) (n - p_idx - q_idx) Z a := by
      ext a; dsimp only [SmoothVel.velTerm2]
      rw [← mul_sub, integral_expand_diff n a (hint_Zf a) (hint_Zg a) (hint_fg_K2 a)]
    rw [hfun]
    have h1 := HmCylJ_const_mul hP_pos hlo hlt k k (-(2 * π)⁻¹ * ((n + 1 : ℝ)⁻¹)) (by positivity)
      (triple_sum_HmCylJ_diff hP_pos hlo hlt k n (by positivity) hη0 hδ0 hζ0 hOp_K2)
    have habs : |-(2 * π)⁻¹ * ((n + 1 : ℝ)⁻¹)| * (C_op * (((n : ℝ) + 1) * C_K * r₀⁻¹ ^ n) * R_op ^ (n + 1) * ζ * (((n : ℝ) + 1) * (η + δ) ^ n)) =
        (2 * π)⁻¹ * (C_op * (C_K * r₀⁻¹ ^ n) * R_op ^ (n + 1) * ζ * (((n : ℝ) + 1) * (η + δ) ^ n)) := by
      rw [abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < (2 * π)⁻¹),
        abs_of_pos (by positivity : (0 : ℝ) < ((n + 1 : ℝ)⁻¹))]
      have hcancel : ((n + 1 : ℝ)⁻¹) * ((n : ℝ) + 1) = 1 := inv_mul_cancel₀ (by positivity)
      calc (2 * π)⁻¹ * ((n + 1 : ℝ)⁻¹) * (C_op * (((n : ℝ) + 1) * C_K * r₀⁻¹ ^ n) * R_op ^ (n + 1) * ζ * (((n : ℝ) + 1) * (η + δ) ^ n))
          = (2 * π)⁻¹ * (((n + 1 : ℝ)⁻¹) * ((n : ℝ) + 1)) * (C_op * (C_K * r₀⁻¹ ^ n) * R_op ^ (n + 1) * ζ * (((n : ℝ) + 1) * (η + δ) ^ n)) := by ring
        _ = _ := by rw [hcancel, mul_one]
    rw [habs] at h1
    exact HmCylJ_mono_A (by positivity) hB_diff_le h1
  · have hfun : (fun a => (SmoothVel.velTerm2 hi (fun u => ϱ.toFun (u / d)) (fun u => d⁻¹ * deriv ϱ.toFun (u / d)) p (fun q => Z q + f q) n a -
            SmoothVel.velTerm2 hi (fun u => ϱ.toFun (u / d)) (fun u => d⁻¹ * deriv ϱ.toFun (u / d)) p Z n a -
            (-(2 * π)⁻¹) * multiKernOp hi K2_d p (fun _ : Fin 1 => f) n Z a) -
           (SmoothVel.velTerm2 hi (fun u => ϱ.toFun (u / d)) (fun u => d⁻¹ * deriv ϱ.toFun (u / d)) p (fun q => Z q + g q) n a -
            SmoothVel.velTerm2 hi (fun u => ϱ.toFun (u / d)) (fun u => d⁻¹ * deriv ϱ.toFun (u / d)) p Z n a -
            (-(2 * π)⁻¹) * multiKernOp hi K2_d p (fun _ : Fin 1 => g) n Z a)) =
        fun a => (-(2 * π)⁻¹ * ((n + 1 : ℝ)⁻¹)) * ∑ idx ∈ Finset.range (n + 1), ∑ p_idx ∈ Finset.range (idx + 1), ∑ q_idx ∈ Finset.range (n - idx + 1),
          if p_idx + q_idx = 0 then (0 : ℝ) else
            ((idx.choose p_idx * (n - idx).choose q_idx : ℕ) : ℝ) *
              multiKernOp hi K2_d p (fgTuple f g p_idx q_idx) (n - p_idx - q_idx) Z a := by
      ext a; dsimp only [SmoothVel.velTerm2]
      have hcancel : ((n + 1 : ℝ)⁻¹) * ((n : ℝ) + 1) = 1 := inv_mul_cancel₀ (by positivity)
      have halg : (-(2 * π)⁻¹ * ((n + 1 : ℝ)⁻¹) * (∫ z in S, K2_d z * p (a.2 - z.2) * ((Z a + f a) - (Z (a - z) + f (a - z))) ^ (n + 1)) -
            -(2 * π)⁻¹ * ((n + 1 : ℝ)⁻¹) * (∫ z in S, K2_d z * p (a.2 - z.2) * (Z a - Z (a - z)) ^ (n + 1)) -
            (-(2 * π)⁻¹) * multiKernOp hi K2_d p (fun _ : Fin 1 => f) n Z a) -
          (-(2 * π)⁻¹ * ((n + 1 : ℝ)⁻¹) * (∫ z in S, K2_d z * p (a.2 - z.2) * ((Z a + g a) - (Z (a - z) + g (a - z))) ^ (n + 1)) -
            -(2 * π)⁻¹ * ((n + 1 : ℝ)⁻¹) * (∫ z in S, K2_d z * p (a.2 - z.2) * (Z a - Z (a - z)) ^ (n + 1)) -
            (-(2 * π)⁻¹) * multiKernOp hi K2_d p (fun _ : Fin 1 => g) n Z a) =
          (-(2 * π)⁻¹ * ((n + 1 : ℝ)⁻¹)) * (((∫ z in S, K2_d z * p (a.2 - z.2) * ((Z a + f a) - (Z (a - z) + f (a - z))) ^ (n + 1)) -
            (∫ z in S, K2_d z * p (a.2 - z.2) * ((Z a + g a) - (Z (a - z) + g (a - z))) ^ (n + 1))) -
            ((n : ℝ) + 1) * (multiKernOp hi K2_d p (fun _ : Fin 1 => f) n Z a - multiKernOp hi K2_d p (fun _ : Fin 1 => g) n Z a)) := by
        calc _ = -(2 * π)⁻¹ * ((n + 1 : ℝ)⁻¹) * ((∫ z in S, K2_d z * p (a.2 - z.2) * ((Z a + f a) - (Z (a - z) + f (a - z))) ^ (n + 1)) -
                (∫ z in S, K2_d z * p (a.2 - z.2) * ((Z a + g a) - (Z (a - z) + g (a - z))) ^ (n + 1))) -
                (-(2 * π)⁻¹ * 1) * (multiKernOp hi K2_d p (fun _ : Fin 1 => f) n Z a - multiKernOp hi K2_d p (fun _ : Fin 1 => g) n Z a) := by ring
          _ = -(2 * π)⁻¹ * ((n + 1 : ℝ)⁻¹) * ((∫ z in S, K2_d z * p (a.2 - z.2) * ((Z a + f a) - (Z (a - z) + f (a - z))) ^ (n + 1)) -
                (∫ z in S, K2_d z * p (a.2 - z.2) * ((Z a + g a) - (Z (a - z) + g (a - z))) ^ (n + 1))) -
                (-(2 * π)⁻¹ * (((n + 1 : ℝ)⁻¹) * ((n : ℝ) + 1))) *
                (multiKernOp hi K2_d p (fun _ : Fin 1 => f) n Z a - multiKernOp hi K2_d p (fun _ : Fin 1 => g) n Z a) := by rw [hcancel]
          _ = _ := by ring
      rw [halg, integral_expand_qdiff n a (hint_Zf a) (hint_Zg a) (hint_lf a) (hint_lg a) (hint_fg_K2 a)]
    rw [hfun]
    have h1 := HmCylJ_const_mul hP_pos hlo hlt k k (-(2 * π)⁻¹ * ((n + 1 : ℝ)⁻¹)) (by positivity)
      (triple_sum_HmCylJ_qdiff hP_pos hlo hlt k n (by positivity) hη0 hδ0 hζ0 hOp_K2)
    have habs : |-(2 * π)⁻¹ * ((n + 1 : ℝ)⁻¹)| * (C_op * (((n : ℝ) + 1) * C_K * r₀⁻¹ ^ n) * R_op ^ (n + 1) * ζ * (((n : ℝ) + 1) * (n : ℝ) * η * (η + δ) ^ (n - 1))) =
        (2 * π)⁻¹ * (C_op * (C_K * r₀⁻¹ ^ n) * R_op ^ (n + 1) * ζ * (((n : ℝ) + 1) * (n : ℝ) * η * (η + δ) ^ (n - 1))) := by
      rw [abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < (2 * π)⁻¹),
        abs_of_pos (by positivity : (0 : ℝ) < ((n + 1 : ℝ)⁻¹))]
      have hcancel : ((n + 1 : ℝ)⁻¹) * ((n : ℝ) + 1) = 1 := inv_mul_cancel₀ (by positivity)
      calc (2 * π)⁻¹ * ((n + 1 : ℝ)⁻¹) * (C_op * (((n : ℝ) + 1) * C_K * r₀⁻¹ ^ n) * R_op ^ (n + 1) * ζ * (((n : ℝ) + 1) * (n : ℝ) * η * (η + δ) ^ (n - 1)))
          = (2 * π)⁻¹ * (((n + 1 : ℝ)⁻¹) * ((n : ℝ) + 1)) * (C_op * (C_K * r₀⁻¹ ^ n) * R_op ^ (n + 1) * ζ * (((n : ℝ) + 1) * (n : ℝ) * η * (η + δ) ^ (n - 1))) := by ring
        _ = _ := by rw [hcancel, mul_one]
    rw [habs] at h1
    exact HmCylJ_mono_A (by positivity) hB_qdiff_le h1

/-- Single-degree `n` polarized `H^k` estimates for `velTerm1`/`velTerm2` differences and quadratic
differences (`k ≥ 7`, uniform in `N ≥ N₀` and `d ≥ 4 * (hi + 1)`). -/
private lemma velCut_term_diff_and_quad_diff_Hm (ϱ : GevreyBump) {lo hi N₀ : ℝ}
    (hlo : 0 < lo) (hlt : lo < hi) (hN₀ : 0 < N₀)
    {p : ℝ → ℝ} (hp_cd : ContDiff ℝ ∞ p) (hp_zero : ∀ y, |y| ∉ Ioo lo hi → p y = 0)
    (k : ℕ) (hk : 7 ≤ k) :
    ∃ C_t ε₀ : ℝ, 0 < C_t ∧ 0 < ε₀ ∧ ε₀ ≤ 1 / 16 ∧
      ∀ (N d : ℝ), N₀ ≤ N → 4 * (hi + 1) ≤ d →
      ∀ (Z f g : ℝ × ℝ → ℝ) (δ δ_fg η ζ : ℝ),
        0 ≤ δ → δ ≤ ε₀ → 0 ≤ δ_fg → δ_fg ≤ ε₀ → 0 ≤ η → η ≤ ε₀ → 0 ≤ ζ →
        ContDiff ℝ (k + 2 : ℕ) Z → (∀ x y : ℝ, Z (x + 2 * π * N, y) = Z (x, y)) →
        (∀ l ≤ k + 2, ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ l Z q‖ ≤ δ) →
        ContDiff ℝ (2 : ℕ) f → (∀ x y : ℝ, f (x + 2 * π * N, y) = f (x, y)) →
        (∀ l ≤ 2, ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ l f q‖ ≤ δ_fg) →
        HmCylJ (2 * π * N) lo hi k k f η →
        ContDiff ℝ (2 : ℕ) g → (∀ x y : ℝ, g (x + 2 * π * N, y) = g (x, y)) →
        (∀ l ≤ 2, ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ l g q‖ ≤ δ_fg) →
        HmCylJ (2 * π * N) lo hi k k g η →
        HmCylJ (2 * π * N) lo hi k k (fun q => f q - g q) ζ →
        ∀ n : ℕ,
          HmCylJ (2 * π * N) lo hi k k
            (fun a => SmoothVel.velTerm1 hi (fun u => ϱ.toFun (u / d)) p (fun q => Z q + f q) n a -
                      SmoothVel.velTerm1 hi (fun u => ϱ.toFun (u / d)) p (fun q => Z q + g q) n a)
            (C_t * ζ * (((n : ℝ) + 1) ^ 3 * (1 / 16 : ℝ) ^ n)) ∧
          HmCylJ (2 * π * N) lo hi k k
            (fun a => SmoothVel.velTerm2 hi (fun u => ϱ.toFun (u / d)) (fun u => d⁻¹ * deriv ϱ.toFun (u / d)) p (fun q => Z q + f q) n a -
                      SmoothVel.velTerm2 hi (fun u => ϱ.toFun (u / d)) (fun u => d⁻¹ * deriv ϱ.toFun (u / d)) p (fun q => Z q + g q) n a)
            (C_t * ζ * (((n : ℝ) + 1) ^ 3 * (1 / 16 : ℝ) ^ n)) ∧
          HmCylJ (2 * π * N) lo hi k k
            (fun a => (SmoothVel.velTerm1 hi (fun u => ϱ.toFun (u / d)) p (fun q => Z q + f q) n a -
                       SmoothVel.velTerm1 hi (fun u => ϱ.toFun (u / d)) p Z n a -
                       ((n + 1 : ℝ) * (2 * π)⁻¹) * multiKernOp hi (fun z => ϱ.toFun (z.1 / d) * K1 (n + 1) z) p (fun _ : Fin 1 => f) n Z a) -
                      (SmoothVel.velTerm1 hi (fun u => ϱ.toFun (u / d)) p (fun q => Z q + g q) n a -
                       SmoothVel.velTerm1 hi (fun u => ϱ.toFun (u / d)) p Z n a -
                       ((n + 1 : ℝ) * (2 * π)⁻¹) * multiKernOp hi (fun z => ϱ.toFun (z.1 / d) * K1 (n + 1) z) p (fun _ : Fin 1 => g) n Z a))
            (C_t * η * ζ * (((n : ℝ) + 1) ^ 3 * (1 / 16 : ℝ) ^ n)) ∧
          HmCylJ (2 * π * N) lo hi k k
            (fun a => (SmoothVel.velTerm2 hi (fun u => ϱ.toFun (u / d)) (fun u => d⁻¹ * deriv ϱ.toFun (u / d)) p (fun q => Z q + f q) n a -
                       SmoothVel.velTerm2 hi (fun u => ϱ.toFun (u / d)) (fun u => d⁻¹ * deriv ϱ.toFun (u / d)) p Z n a -
                       (-(2 * π)⁻¹) * multiKernOp hi (fun z => (d⁻¹ * deriv ϱ.toFun (z.1 / d)) * K1 n z + ϱ.toFun (z.1 / d) * K2 n z) p (fun _ : Fin 1 => f) n Z a) -
                      (SmoothVel.velTerm2 hi (fun u => ϱ.toFun (u / d)) (fun u => d⁻¹ * deriv ϱ.toFun (u / d)) p (fun q => Z q + g q) n a -
                       SmoothVel.velTerm2 hi (fun u => ϱ.toFun (u / d)) (fun u => d⁻¹ * deriv ϱ.toFun (u / d)) p Z n a -
                       (-(2 * π)⁻¹) * multiKernOp hi (fun z => (d⁻¹ * deriv ϱ.toFun (z.1 / d)) * K1 n z + ϱ.toFun (z.1 / d) * K2 n z) p (fun _ : Fin 1 => g) n Z a))
            (C_t * η * ζ * (((n : ℝ) + 1) ^ 3 * (1 / 16 : ℝ) ^ n)) := by
  obtain ⟨C1, ε1, hC1, hε1, hε1_le, h1⟩ := velCut_term1_Hm ϱ hlo hlt hN₀ hp_cd hp_zero k hk
  obtain ⟨C2, ε2, hC2, hε2, hε2_le, h2⟩ := velCut_term2_Hm ϱ hlo hlt hN₀ hp_cd hp_zero k hk
  refine ⟨max C1 C2, min ε1 ε2, lt_of_lt_of_le hC1 (le_max_left _ _), lt_min hε1 hε2,
    (min_le_left _ _).trans hε1_le, ?_⟩
  intro N d hN hd Z f g δ δ_fg η ζ hδ0 hδ hδfg0 hδfg hη0 hη hζ0 hZ_cd hZ_per hZ_bd
    hf_cd hf_per hf_bd hf_hm hg_cd hg_per hg_bd hg_hm hfg_hm n
  have hT1 := h1 N d hN hd Z f g δ δ_fg η ζ hδ0 (hδ.trans (min_le_left _ _)) hδfg0
    (hδfg.trans (min_le_left _ _)) hη0 (hη.trans (min_le_left _ _)) hζ0
    hZ_cd hZ_per hZ_bd hf_cd hf_per hf_bd hf_hm hg_cd hg_per hg_bd hg_hm hfg_hm n
  have hT2 := h2 N d hN hd Z f g δ δ_fg η ζ hδ0 (hδ.trans (min_le_right _ _)) hδfg0
    (hδfg.trans (min_le_right _ _)) hη0 (hη.trans (min_le_right _ _)) hζ0
    hZ_cd hZ_per hZ_bd hf_cd hf_per hf_bd hf_hm hg_cd hg_per hg_bd hg_hm hfg_hm n
  exact ⟨HmCylJ_mono_A (by positivity) (by gcongr; exact le_max_left _ _) hT1.1,
    HmCylJ_mono_A (by positivity) (by gcongr; exact le_max_right _ _) hT2.1,
    HmCylJ_mono_A (by positivity) (by gcongr; exact le_max_left _ _) hT1.2,
    HmCylJ_mono_A (by positivity) (by gcongr; exact le_max_right _ _) hT2.2⟩

/-- **Cut-off Polarized Velocity `H^k` Estimates (`velCut_diff_and_quad_diff_Hm`, `k ≥ 7`):**
Period-uniform (`N ≥ N₀ > 0`) and cutoff-uniform (`d ≥ 4 * (hi + 1)`) `H^k(cyl)` bounds for
`𝒱_d(Z+f) - 𝒱_d(Z+g)` (`≤ C * ζ`) and `[𝒱_d(Z+f) - 𝒱_d(Z) - 𝒱_d'(Z)f] - [𝒱_d(Z+g) - 𝒱_d(Z) - 𝒱_d'(Z)g]` (`≤ C * η * ζ`). -/
theorem velCut_diff_and_quad_diff_Hm (ϱ : GevreyBump) {lo hi N₀ : ℝ}
    (hlo : 0 < lo) (hlt : lo < hi) (hN₀ : 0 < N₀)
    {p : ℝ → ℝ} (hp_cd : ContDiff ℝ ∞ p) (hp_zero : ∀ y, |y| ∉ Ioo lo hi → p y = 0)
    (k : ℕ) (hk : 7 ≤ k) :
    ∃ C ε₀ : ℝ, 0 < C ∧ 0 < ε₀ ∧ ε₀ ≤ 1 / 16 ∧
      ∀ (N d : ℝ), N₀ ≤ N → 4 * (hi + 1) ≤ d →
      ∀ (Z f g : ℝ × ℝ → ℝ) (δ δ_fg η ζ : ℝ),
        0 ≤ δ → δ ≤ ε₀ → 0 ≤ δ_fg → δ_fg ≤ ε₀ → 0 ≤ η → η ≤ ε₀ → 0 ≤ ζ →
        ContDiff ℝ (k + 2 : ℕ) Z → (∀ x y : ℝ, Z (x + 2 * π * N, y) = Z (x, y)) →
        (∀ l ≤ k + 2, ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ l Z q‖ ≤ δ) →
        ContDiff ℝ (2 : ℕ) f → (∀ x y : ℝ, f (x + 2 * π * N, y) = f (x, y)) →
        (∀ l ≤ 2, ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ l f q‖ ≤ δ_fg) →
        HmCylJ (2 * π * N) lo hi k k f η →
        ContDiff ℝ (2 : ℕ) g → (∀ x y : ℝ, g (x + 2 * π * N, y) = g (x, y)) →
        (∀ l ≤ 2, ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ l g q‖ ≤ δ_fg) →
        HmCylJ (2 * π * N) lo hi k k g η →
        HmCylJ (2 * π * N) lo hi k k (fun q => f q - g q) ζ →
        HmCylJ (2 * π * N) lo hi k k
          (fun a => vel1Cut ϱ d hi p (fun q => Z q + f q) a - vel1Cut ϱ d hi p (fun q => Z q + g q) a)
          (C * ζ) ∧
        HmCylJ (2 * π * N) lo hi k k
          (fun a => vel2Cut ϱ d hi p (fun q => Z q + f q) a - vel2Cut ϱ d hi p (fun q => Z q + g q) a)
          (C * ζ) ∧
        HmCylJ (2 * π * N) lo hi k k
          (fun a => (vel1Cut ϱ d hi p (fun q => Z q + f q) a - vel1Cut ϱ d hi p Z a - vel1LinCut ϱ d hi p Z f a) -
                    (vel1Cut ϱ d hi p (fun q => Z q + g q) a - vel1Cut ϱ d hi p Z a - vel1LinCut ϱ d hi p Z g a))
          (C * η * ζ) ∧
        HmCylJ (2 * π * N) lo hi k k
          (fun a => (vel2Cut ϱ d hi p (fun q => Z q + f q) a - vel2Cut ϱ d hi p Z a - vel2LinCut ϱ d hi p Z f a) -
                    (vel2Cut ϱ d hi p (fun q => Z q + g q) a - vel2Cut ϱ d hi p Z a - vel2LinCut ϱ d hi p Z g a))
          (C * η * ζ) := by
  obtain ⟨C_t, ε₀, hCt_pos, hε₀_pos, hε₀_le, hTerm⟩ :=
    velCut_term_diff_and_quad_diff_Hm ϱ hlo hlt hN₀ hp_cd hp_zero k hk
  obtain ⟨hϱ'_lt, hϱ'_ge, Mϱ', hMϱ'_nn, hMϱ'⟩ := gevreyBump_deriv_props ϱ
  obtain ⟨Mp, hMp_nn, hMp⟩ := exists_bound_deriv_iterate hlo hlt hp_cd hp_zero 0
  have hp_bd : ∀ y : ℝ, |p y| ≤ Mp := fun y => by simpa using hMp 0 le_rfl y
  let C_out : ℝ := 16 * C_t
  have hCout_pos : 0 < C_out := by dsimp only [C_out]; positivity
  refine ⟨C_out, ε₀, hCout_pos, hε₀_pos, hε₀_le, ?_⟩
  intro N d hN_ge hd Z f g δ δ_fg η ζ hδ0 hδ_le hδfg0 hδfg_le hη0 hη_le hζ0
    hZ_cd hZ_per hZ_bd hf_cd hf_per hf_bd hf_hm hg_cd hg_per hg_bd hg_hm hfg_hm
  have hN_pos : 0 < N := lt_of_lt_of_le hN₀ hN_ge
  have hP_pos : 0 < 2 * π * N := by positivity
  have hd_pos : 0 < d := by linarith [hlo.trans hlt]
  have htsum_16 : ∑' n : ℕ, ((n : ℝ) + 1) ^ 3 * (1 / 16 : ℝ) ^ n ≤ 16 := by
    refine (Summable.tsum_le_tsum nat_cubed_mul_inv16_le summable_nat_cubed_inv16
      (summable_geometric_two.mul_left 8)).trans_eq ?_
    rw [tsum_mul_left, tsum_geometric_two]; norm_num
  -- Pointwise summability of `velTerm1`/`velTerm2`/`velLin` so `tsum_sub` matches the termwise series!
  let S : Set (ℝ × ℝ) := (univ : Set ℝ) ×ˢ Icc (-(2 * hi)) (2 * hi)
  let R_env : ℝ := max 1 (2 * hi)
  let env : ℝ × ℝ → ℝ := fun z => if rad z ≤ 1 then (rad z)⁻¹ else if |z.1| ≤ 1 then 1 else (|z.1| ^ 2)⁻¹
  have henv_intS : IntegrableOn env S volume :=
    (SmoothVel.integrable_strip_env (R := R_env) (le_max_left _ _)).1.mono_set
      (Set.prod_mono Subset.rfl (Icc_subset_Icc (by linarith [le_max_right 1 (2 * hi)]) (le_max_right _ _)))
  have henv_nn : ∀ z, 0 ≤ env z := fun z => by
    dsimp only [env]; split_ifs
    · exact inv_nonneg.2 (rad_nonneg z)
    · exact zero_le_one
    · positivity
  have hae0 : ∀ᵐ z : ℝ × ℝ ∂(volume.restrict S), z ≠ (0, 0) :=
    ae_restrict_of_ae (by
      have h0 : volume ({(0, 0)} : Set (ℝ × ℝ)) = 0 := measure_singleton _
      exact mem_ae_iff.2 (by simp [Set.compl_ofPred, h0]))
  have hZ_cd2 : ContDiff ℝ (2 : ℕ) Z := hZ_cd.of_le (Nat.cast_le.2 (by omega))
  have hZ_bd2 : ∀ j ≤ 2, ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ j Z q‖ ≤ δ := fun j hj q => hZ_bd j (by omega) q
  have hZ_diff : ∀ a z : ℝ × ℝ, |Z a - Z (a - z)| ≤ (1 / 4 : ℝ) * min 1 (rad z) := fun a z => by
    have h := norm_iteratedFDeriv_diff_le (m := 0) hδ0 hZ_cd2 hZ_bd2 z (j := 0) (Nat.zero_le _) a
    simp only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h
    exact h.trans (mul_le_mul_of_nonneg_right (by linarith) (le_min zero_le_one (rad_nonneg z)))
  have hf_diff : ∀ a z : ℝ × ℝ, |f a - f (a - z)| ≤ (1 / 8 : ℝ) * min 1 (rad z) := fun a z => by
    have h := norm_iteratedFDeriv_diff_le (m := 0) hδfg0 hf_cd hf_bd z (j := 0) (Nat.zero_le _) a
    simp only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h
    exact h.trans (mul_le_mul_of_nonneg_right (by linarith) (le_min zero_le_one (rad_nonneg z)))
  have hg_diff : ∀ a z : ℝ × ℝ, |g a - g (a - z)| ≤ (1 / 8 : ℝ) * min 1 (rad z) := fun a z => by
    have h := norm_iteratedFDeriv_diff_le (m := 0) hδfg0 hg_cd hg_bd z (j := 0) (Nat.zero_le _) a
    simp only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h
    exact h.trans (mul_le_mul_of_nonneg_right (by linarith) (le_min zero_le_one (rad_nonneg z)))
  have hZf_diff : ∀ a z : ℝ × ℝ, |(Z a + f a) - (Z (a - z) + f (a - z))| ≤ (1 / 4 : ℝ) * min 1 (rad z) := fun a z => by
    have hZ' : |Z a - Z (a - z)| ≤ (1 / 8 : ℝ) * min 1 (rad z) := by
      have h := norm_iteratedFDeriv_diff_le (m := 0) hδ0 hZ_cd2 hZ_bd2 z (j := 0) (Nat.zero_le _) a
      simp only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h
      exact h.trans (mul_le_mul_of_nonneg_right (by linarith) (le_min zero_le_one (rad_nonneg z)))
    rw [show (Z a + f a) - (Z (a - z) + f (a - z)) = (Z a - Z (a - z)) + (f a - f (a - z)) by ring]
    exact (abs_add_le _ _).trans ((add_le_add hZ' (hf_diff a z)).trans_eq (by ring))
  have hZg_diff : ∀ a z : ℝ × ℝ, |(Z a + g a) - (Z (a - z) + g (a - z))| ≤ (1 / 4 : ℝ) * min 1 (rad z) := fun a z => by
    have hZ' : |Z a - Z (a - z)| ≤ (1 / 8 : ℝ) * min 1 (rad z) := by
      have h := norm_iteratedFDeriv_diff_le (m := 0) hδ0 hZ_cd2 hZ_bd2 z (j := 0) (Nat.zero_le _) a
      simp only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h
      exact h.trans (mul_le_mul_of_nonneg_right (by linarith) (le_min zero_le_one (rad_nonneg z)))
    rw [show (Z a + g a) - (Z (a - z) + g (a - z)) = (Z a - Z (a - z)) + (g a - g (a - z)) by ring]
    exact (abs_add_le _ _).trans ((add_le_add hZ' (hg_diff a z)).trans_eq (by ring))
  have hK2_pt : ∀ (n : ℕ) (z : ℝ × ℝ), z ≠ 0 →
      |(d⁻¹ * deriv ϱ.toFun (z.1 / d)) * K1 n z + ϱ.toFun (z.1 / d) * K2 n z| * (min 1 (rad z)) ^ (n + 1) ≤
        ((n : ℝ) + 1) * (Mϱ' + 3) * env z := fun n z hne =>
    velKern2_pt_env ϱ hlo hlt hd hϱ'_lt hϱ'_ge hMϱ'_nn hMϱ' n hne
  have hsum_v1 : ∀ (Y : ℝ × ℝ → ℝ), ContDiff ℝ (2 : ℕ) Y → (∀ a z, |Y a - Y (a - z)| ≤ (1 / 4 : ℝ) * min 1 (rad z)) →
      ∀ a : ℝ × ℝ, Summable (fun n : ℕ => SmoothVel.velTerm1 hi (fun u => ϱ.toFun (u / d)) p Y n a) := fun Y hY hYd a => by
    refine Summable.of_norm_bounded (g := fun n : ℕ => ((2 * π)⁻¹ * Mp * ∫ z in S, env z) * (1 / 4 : ℝ) ^ (n + 1))
      (((summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective (fun _ _ h => Nat.succ.inj h)).mul_left _) fun n => ?_
    dsimp only [SmoothVel.velTerm1]
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 * π)⁻¹)]
    have hK := velKern1_props ϱ hlo hlt hd n
    have hm : Measurable (fun z : ℝ × ℝ => ϱ.toFun (z.1 / d) * K1 (n + 1) z * p (a.2 - z.2) * (Y a - Y (a - z)) ^ (n + 1)) :=
      ((hK.2.1.mul (hp_cd.continuous.comp (continuous_const.sub continuous_snd)).measurable).mul
        ((continuous_const.sub (hY.continuous.comp (continuous_const.sub continuous_id))).pow _).measurable)
    have hdom : ∀ z : ℝ × ℝ, z ≠ 0 →
        ‖ϱ.toFun (z.1 / d) * K1 (n + 1) z * p (a.2 - z.2) * (Y a - Y (a - z)) ^ (n + 1)‖ ≤
        (Mp * (1 / 4 : ℝ) ^ (n + 1)) * env z := fun z hne => by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg (ϱ.range _).1, abs_pow]
      have hp := pow_le_pow_left₀ (abs_nonneg _) (hYd a z) (n + 1); rw [mul_pow] at hp
      calc ϱ.toFun (z.1 / d) * |K1 (n + 1) z| * |p (a.2 - z.2)| * |Y a - Y (a - z)| ^ (n + 1)
          ≤ 1 * (rad z)⁻¹ ^ (n + 2) * Mp * ((1 / 4 : ℝ) ^ (n + 1) * min 1 (rad z) ^ (n + 1)) := by
            have h1 := (ϱ.range (z.1 / d)).2; have h1' := (ϱ.range (z.1 / d)).1
            have h2 := abs_K1_le (n + 1) hne; have h3 := hp_bd (a.2 - z.2); have hr := rad_nonneg z; gcongr
        _ = (Mp * (1 / 4 : ℝ) ^ (n + 1)) * ((rad z)⁻¹ ^ (n + 2) * min 1 (rad z) ^ (n + 1)) := by ring
        _ ≤ (Mp * (1 / 4 : ℝ) ^ (n + 1)) * env z := mul_le_mul_of_nonneg_left (rad_pow_min_le_env hne) (by positivity)
    have hi_n := (henv_intS.const_mul _).mono' hm.aestronglyMeasurable (hae0.mono fun z hne => hdom z hne)
    calc (2 * π)⁻¹ * |∫ z in S, _|
        ≤ (2 * π)⁻¹ * ((Mp * (1 / 4 : ℝ) ^ (n + 1)) * ∫ z in S, env z) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [← Real.norm_eq_abs]; refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
          rw [← integral_const_mul]; exact integral_mono_ae hi_n.norm (henv_intS.const_mul _) (hae0.mono fun z hne => hdom z hne)
      _ = ((2 * π)⁻¹ * Mp * ∫ z in S, env z) * (1 / 4 : ℝ) ^ (n + 1) := by ring
  have hsum_v2 : ∀ (Y : ℝ × ℝ → ℝ), ContDiff ℝ (2 : ℕ) Y → (∀ a z, |Y a - Y (a - z)| ≤ (1 / 4 : ℝ) * min 1 (rad z)) →
      ∀ a : ℝ × ℝ, Summable (fun n : ℕ => SmoothVel.velTerm2 hi (fun u => ϱ.toFun (u / d)) (fun u => d⁻¹ * deriv ϱ.toFun (u / d)) p Y n a) := fun Y hY hYd a => by
    refine Summable.of_norm_bounded (g := fun n : ℕ => ((2 * π)⁻¹ * (Mϱ' + 3) * Mp * ∫ z in S, env z) * (1 / 4 : ℝ) ^ (n + 1))
      (((summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective (fun _ _ h => Nat.succ.inj h)).mul_left _) fun n => ?_
    dsimp only [SmoothVel.velTerm2]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < (2 * π)⁻¹),
      abs_of_pos (by positivity : (0 : ℝ) < ((n + 1 : ℝ)⁻¹))]
    obtain ⟨_, _, _, _, hK2_m, _, _, _, _, _, _, _⟩ := velKern2_props ϱ hlo hlt hd n
    have hm : Measurable (fun z : ℝ × ℝ => (d⁻¹ * deriv ϱ.toFun (z.1 / d) * K1 n z + ϱ.toFun (z.1 / d) * K2 n z) *
        p (a.2 - z.2) * (Y a - Y (a - z)) ^ (n + 1)) :=
      ((hK2_m.mul (hp_cd.continuous.comp (continuous_const.sub continuous_snd)).measurable).mul
        ((continuous_const.sub (hY.continuous.comp (continuous_const.sub continuous_id))).pow _).measurable)
    have hdom : ∀ z : ℝ × ℝ, z ≠ 0 →
        ‖(d⁻¹ * deriv ϱ.toFun (z.1 / d) * K1 n z + ϱ.toFun (z.1 / d) * K2 n z) * p (a.2 - z.2) * (Y a - Y (a - z)) ^ (n + 1)‖ ≤
        (((n : ℝ) + 1) * (Mϱ' + 3) * Mp * (1 / 4 : ℝ) ^ (n + 1)) * env z := fun z hne => by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow]
      have hp := pow_le_pow_left₀ (abs_nonneg _) (hYd a z) (n + 1); rw [mul_pow] at hp
      calc |(d⁻¹ * deriv ϱ.toFun (z.1 / d)) * K1 n z + ϱ.toFun (z.1 / d) * K2 n z| * |p (a.2 - z.2)| * |Y a - Y (a - z)| ^ (n + 1)
          ≤ |(d⁻¹ * deriv ϱ.toFun (z.1 / d)) * K1 n z + ϱ.toFun (z.1 / d) * K2 n z| * Mp * ((1 / 4 : ℝ) ^ (n + 1) * min 1 (rad z) ^ (n + 1)) := by
            have h3 := hp_bd (a.2 - z.2); have hr := rad_nonneg z; gcongr
        _ = (Mp * (1 / 4 : ℝ) ^ (n + 1)) * (|(d⁻¹ * deriv ϱ.toFun (z.1 / d)) * K1 n z + ϱ.toFun (z.1 / d) * K2 n z| * min 1 (rad z) ^ (n + 1)) := by ring
        _ ≤ (Mp * (1 / 4 : ℝ) ^ (n + 1)) * (((n : ℝ) + 1) * (Mϱ' + 3) * env z) := mul_le_mul_of_nonneg_left (hK2_pt n z hne) (by positivity)
        _ = (((n : ℝ) + 1) * (Mϱ' + 3) * Mp * (1 / 4 : ℝ) ^ (n + 1)) * env z := by ring
    have hi_n := (henv_intS.const_mul _).mono' hm.aestronglyMeasurable (hae0.mono fun z hne => hdom z hne)
    have hcancel : ((n + 1 : ℝ)⁻¹) * ((n : ℝ) + 1) = 1 := inv_mul_cancel₀ (by positivity)
    calc (2 * π)⁻¹ * ((n + 1 : ℝ)⁻¹) * |∫ z in S, _|
        ≤ (2 * π)⁻¹ * ((n + 1 : ℝ)⁻¹) * ((((n : ℝ) + 1) * (Mϱ' + 3) * Mp * (1 / 4 : ℝ) ^ (n + 1)) * ∫ z in S, env z) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [← Real.norm_eq_abs]; refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
          rw [← integral_const_mul]; exact integral_mono_ae hi_n.norm (henv_intS.const_mul _) (hae0.mono fun z hne => hdom z hne)
      _ = (2 * π)⁻¹ * (((n + 1 : ℝ)⁻¹) * ((n : ℝ) + 1)) * (Mϱ' + 3) * Mp * (∫ z in S, env z) * (1 / 4 : ℝ) ^ (n + 1) := by ring
      _ = ((2 * π)⁻¹ * (Mϱ' + 3) * Mp * ∫ z in S, env z) * (1 / 4 : ℝ) ^ (n + 1) := by rw [hcancel, mul_one]
  have hsum_l1 : ∀ (u : ℝ × ℝ → ℝ), ContDiff ℝ (2 : ℕ) u → (∀ a z, |u a - u (a - z)| ≤ (1 / 8 : ℝ) * min 1 (rad z)) →
      ∀ a : ℝ × ℝ, Summable (fun n : ℕ => ((n + 1 : ℝ) * (2 * π)⁻¹) *
        multiKernOp hi (fun z => ϱ.toFun (z.1 / d) * K1 (n + 1) z) p (fun _ : Fin 1 => u) n Z a) := fun u hu hud a => by
    refine Summable.of_norm_bounded (g := fun n : ℕ => ((2 * π)⁻¹ * Mp * ∫ z in S, env z) * (2 * (1 / 2 : ℝ) ^ n))
      ((summable_geometric_two.mul_left 2).mul_left _) fun n => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (n + 1 : ℝ) * (2 * π)⁻¹)]
    have hK := velKern1_props ϱ hlo hlt hd n
    have hm : Measurable (fun z : ℝ × ℝ => (ϱ.toFun (z.1 / d) * K1 (n + 1) z) * p (a.2 - z.2) * (∏ _r : Fin 1, (u a - u (a - z))) * (Z a - Z (a - z)) ^ n) :=
      (((hK.2.1.mul (hp_cd.continuous.comp (continuous_const.sub continuous_snd)).measurable).mul
        (Finset.measurable_prod _ fun _ _ => (continuous_const.sub (hu.continuous.comp (continuous_const.sub continuous_id))).measurable)).mul
        ((continuous_const.sub (hZ_cd2.continuous.comp (continuous_const.sub continuous_id))).pow _).measurable)
    have hdom : ∀ z : ℝ × ℝ, z ≠ 0 →
        ‖(ϱ.toFun (z.1 / d) * K1 (n + 1) z) * p (a.2 - z.2) * (∏ _r : Fin 1, (u a - u (a - z))) * (Z a - Z (a - z)) ^ n‖ ≤
        (Mp * (1 / 4 : ℝ) ^ n) * env z := fun z hne => by
      rw [Real.norm_eq_abs, Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_one,
        abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg (ϱ.range _).1, abs_pow]
      have hp := pow_le_pow_left₀ (abs_nonneg _) (hZ_diff a z) n; rw [mul_pow] at hp
      have hu1 : |u a - u (a - z)| ≤ 1 * min 1 (rad z) :=
        (hud a z).trans (mul_le_mul_of_nonneg_right (by norm_num) (le_min zero_le_one (rad_nonneg z)))
      calc ϱ.toFun (z.1 / d) * |K1 (n + 1) z| * |p (a.2 - z.2)| * |u a - u (a - z)| * |Z a - Z (a - z)| ^ n
          ≤ 1 * (rad z)⁻¹ ^ (n + 2) * Mp * (1 * min 1 (rad z)) * ((1 / 4 : ℝ) ^ n * min 1 (rad z) ^ n) := by
            have h1 := (ϱ.range (z.1 / d)).2; have h1' := (ϱ.range (z.1 / d)).1
            have h2 := abs_K1_le (n + 1) hne; have h3 := hp_bd (a.2 - z.2); have hr := rad_nonneg z; gcongr
        _ = (Mp * (1 / 4 : ℝ) ^ n) * ((rad z)⁻¹ ^ (n + 2) * min 1 (rad z) ^ (n + 1)) := by rw [pow_succ']; ring
        _ ≤ (Mp * (1 / 4 : ℝ) ^ n) * env z := mul_le_mul_of_nonneg_left (rad_pow_min_le_env hne) (by positivity)
    have hi_n := (henv_intS.const_mul _).mono' hm.aestronglyMeasurable (hae0.mono fun z hne => hdom z hne)
    have hint_nn : 0 ≤ ∫ z in S, env z := integral_nonneg henv_nn
    dsimp only [multiKernOp]
    calc ((n : ℝ) + 1) * (2 * π)⁻¹ * |∫ z in S, _|
        ≤ ((n : ℝ) + 1) * (2 * π)⁻¹ * ((Mp * (1 / 4 : ℝ) ^ n) * ∫ z in S, env z) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [← Real.norm_eq_abs]; refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
          rw [← integral_const_mul]; exact integral_mono_ae hi_n.norm (henv_intS.const_mul _) (hae0.mono fun z hne => hdom z hne)
      _ = ((2 * π)⁻¹ * Mp * ∫ z in S, env z) * (((n : ℝ) + 1) * (1 / 4 : ℝ) ^ n) := by ring
      _ ≤ ((2 * π)⁻¹ * Mp * ∫ z in S, env z) * (2 * (1 / 2 : ℝ) ^ n) := mul_le_mul_of_nonneg_left (nat_succ_mul_inv4_le n) (by positivity)
  have hsum_l2 : ∀ (u : ℝ × ℝ → ℝ), ContDiff ℝ (2 : ℕ) u → (∀ a z, |u a - u (a - z)| ≤ (1 / 8 : ℝ) * min 1 (rad z)) →
      ∀ a : ℝ × ℝ, Summable (fun n : ℕ => (-(2 * π)⁻¹) *
        multiKernOp hi (fun z => (d⁻¹ * deriv ϱ.toFun (z.1 / d)) * K1 n z + ϱ.toFun (z.1 / d) * K2 n z)
          p (fun _ : Fin 1 => u) n Z a) := fun u hu hud a => by
    refine Summable.of_norm_bounded (g := fun n : ℕ => ((2 * π)⁻¹ * (Mϱ' + 3) * Mp * ∫ z in S, env z) * (2 * (1 / 2 : ℝ) ^ n))
      ((summable_geometric_two.mul_left 2).mul_left _) fun n => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < (2 * π)⁻¹)]
    obtain ⟨_, _, _, _, hK2_m, _, _, _, _, _, _, _⟩ := velKern2_props ϱ hlo hlt hd n
    have hm : Measurable (fun z : ℝ × ℝ => ((d⁻¹ * deriv ϱ.toFun (z.1 / d)) * K1 n z + ϱ.toFun (z.1 / d) * K2 n z) *
        p (a.2 - z.2) * (∏ _r : Fin 1, (u a - u (a - z))) * (Z a - Z (a - z)) ^ n) :=
      (((hK2_m.mul (hp_cd.continuous.comp (continuous_const.sub continuous_snd)).measurable).mul
        (Finset.measurable_prod _ fun _ _ => (continuous_const.sub (hu.continuous.comp (continuous_const.sub continuous_id))).measurable)).mul
        ((continuous_const.sub (hZ_cd2.continuous.comp (continuous_const.sub continuous_id))).pow _).measurable)
    have hdom : ∀ z : ℝ × ℝ, z ≠ 0 →
        ‖((d⁻¹ * deriv ϱ.toFun (z.1 / d)) * K1 n z + ϱ.toFun (z.1 / d) * K2 n z) * p (a.2 - z.2) *
          (∏ _r : Fin 1, (u a - u (a - z))) * (Z a - Z (a - z)) ^ n‖ ≤
        (((n : ℝ) + 1) * (Mϱ' + 3) * Mp * (1 / 4 : ℝ) ^ n) * env z := fun z hne => by
      rw [Real.norm_eq_abs, Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_one,
        abs_mul, abs_mul, abs_mul, abs_pow]
      have hp := pow_le_pow_left₀ (abs_nonneg _) (hZ_diff a z) n; rw [mul_pow] at hp
      have hu1 : |u a - u (a - z)| ≤ 1 * min 1 (rad z) :=
        (hud a z).trans (mul_le_mul_of_nonneg_right (by norm_num) (le_min zero_le_one (rad_nonneg z)))
      calc |(d⁻¹ * deriv ϱ.toFun (z.1 / d)) * K1 n z + ϱ.toFun (z.1 / d) * K2 n z| * |p (a.2 - z.2)| * |u a - u (a - z)| * |Z a - Z (a - z)| ^ n
          ≤ |(d⁻¹ * deriv ϱ.toFun (z.1 / d)) * K1 n z + ϱ.toFun (z.1 / d) * K2 n z| * Mp * (1 * min 1 (rad z)) * ((1 / 4 : ℝ) ^ n * min 1 (rad z) ^ n) := by
            have h3 := hp_bd (a.2 - z.2); have hr := rad_nonneg z; gcongr
        _ = (Mp * (1 / 4 : ℝ) ^ n) * (|(d⁻¹ * deriv ϱ.toFun (z.1 / d)) * K1 n z + ϱ.toFun (z.1 / d) * K2 n z| * min 1 (rad z) ^ (n + 1)) := by rw [pow_succ']; ring
        _ ≤ (Mp * (1 / 4 : ℝ) ^ n) * (((n : ℝ) + 1) * (Mϱ' + 3) * env z) := mul_le_mul_of_nonneg_left (hK2_pt n z hne) (by positivity)
        _ = (((n : ℝ) + 1) * (Mϱ' + 3) * Mp * (1 / 4 : ℝ) ^ n) * env z := by ring
    have hi_n := (henv_intS.const_mul _).mono' hm.aestronglyMeasurable (hae0.mono fun z hne => hdom z hne)
    have hint_nn : 0 ≤ ∫ z in S, env z := integral_nonneg henv_nn
    dsimp only [multiKernOp]
    calc (2 * π)⁻¹ * |∫ z in S, _|
        ≤ (2 * π)⁻¹ * ((((n : ℝ) + 1) * (Mϱ' + 3) * Mp * (1 / 4 : ℝ) ^ n) * ∫ z in S, env z) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [← Real.norm_eq_abs]; refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
          rw [← integral_const_mul]; exact integral_mono_ae hi_n.norm (henv_intS.const_mul _) (hae0.mono fun z hne => hdom z hne)
      _ = ((2 * π)⁻¹ * (Mϱ' + 3) * Mp * ∫ z in S, env z) * (((n : ℝ) + 1) * (1 / 4 : ℝ) ^ n) := by ring
      _ ≤ ((2 * π)⁻¹ * (Mϱ' + 3) * Mp * ∫ z in S, env z) * (2 * (1 / 2 : ℝ) ^ n) := mul_le_mul_of_nonneg_left (nat_succ_mul_inv4_le n) (by positivity)
  -- Helper: apply `HmCylJ_tsum` directly from termwise `HmCylJ` bounds `M * ((n+1)^3 * (1/16)^n)`!
  have htsum_hm : ∀ (fn : ℕ → ℝ × ℝ → ℝ) (M : ℝ), 0 ≤ M →
      (∀ n, HmCylJ (2 * π * N) lo hi k k (fn n) (M * (((n : ℝ) + 1) ^ 3 * (1 / 16 : ℝ) ^ n))) →
      HmCylJ (2 * π * N) lo hi k k (fun a => ∑' n : ℕ, fn n a) (16 * M) := by
    intro fn M hM hfn
    refine HmCylJ_tsum hP_pos hlo hlt k k (Bn := fun n => M * (((n : ℝ) + 1) ^ 3 * (1 / 16 : ℝ) ^ n))
      (fun _ => by positivity) (summable_nat_cubed_inv16.mul_left M)
      (by rw [tsum_mul_left, mul_comm]; exact mul_le_mul_of_nonneg_right htsum_16 hM)
      hfn ?_
    refine Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => abs_nonneg _)
      (fun n => (hfn n).integral_abs_le hP_pos hlo hlt (by positivity))
      ((summable_nat_cubed_inv16.mul_left M).mul_left _)
  have hT := hTerm N d hN_ge hd Z f g δ δ_fg η ζ hδ0 hδ_le hδfg0 hδfg_le hη0 hη_le hζ0
    hZ_cd hZ_per hZ_bd hf_cd hf_per hf_bd hf_hm hg_cd hg_per hg_bd hg_hm hfg_hm
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hrew : (fun a => vel1Cut ϱ d hi p (fun q => Z q + f q) a - vel1Cut ϱ d hi p (fun q => Z q + g q) a) =
        fun a => ∑' n : ℕ, (SmoothVel.velTerm1 hi (fun u => ϱ.toFun (u / d)) p (fun q => Z q + f q) n a -
          SmoothVel.velTerm1 hi (fun u => ϱ.toFun (u / d)) p (fun q => Z q + g q) n a) := funext fun a => by
      dsimp only [vel1Cut]
      exact ((hsum_v1 (fun q => Z q + f q) (hZ_cd2.add hf_cd) hZf_diff a).tsum_sub
        (hsum_v1 (fun q => Z q + g q) (hZ_cd2.add hg_cd) hZg_diff a)).symm
    rw [hrew, show C_out * ζ = 16 * (C_t * ζ) by dsimp only [C_out]; ring]
    exact htsum_hm _ (C_t * ζ) (by positivity) fun n => (hT n).1
  · have hrew : (fun a => vel2Cut ϱ d hi p (fun q => Z q + f q) a - vel2Cut ϱ d hi p (fun q => Z q + g q) a) =
        fun a => ∑' n : ℕ, (SmoothVel.velTerm2 hi (fun u => ϱ.toFun (u / d)) (fun u => d⁻¹ * deriv ϱ.toFun (u / d)) p (fun q => Z q + f q) n a -
          SmoothVel.velTerm2 hi (fun u => ϱ.toFun (u / d)) (fun u => d⁻¹ * deriv ϱ.toFun (u / d)) p (fun q => Z q + g q) n a) := funext fun a => by
      dsimp only [vel2Cut]
      exact ((hsum_v2 (fun q => Z q + f q) (hZ_cd2.add hf_cd) hZf_diff a).tsum_sub
        (hsum_v2 (fun q => Z q + g q) (hZ_cd2.add hg_cd) hZg_diff a)).symm
    rw [hrew, show C_out * ζ = 16 * (C_t * ζ) by dsimp only [C_out]; ring]
    exact htsum_hm _ (C_t * ζ) (by positivity) fun n => (hT n).2.1
  · have hrew : (fun a => (vel1Cut ϱ d hi p (fun q => Z q + f q) a - vel1Cut ϱ d hi p Z a - vel1LinCut ϱ d hi p Z f a) -
          (vel1Cut ϱ d hi p (fun q => Z q + g q) a - vel1Cut ϱ d hi p Z a - vel1LinCut ϱ d hi p Z g a)) =
        fun a => ∑' n : ℕ, ((SmoothVel.velTerm1 hi (fun u => ϱ.toFun (u / d)) p (fun q => Z q + f q) n a -
            SmoothVel.velTerm1 hi (fun u => ϱ.toFun (u / d)) p Z n a -
            ((n + 1 : ℝ) * (2 * π)⁻¹) * multiKernOp hi (fun z => ϱ.toFun (z.1 / d) * K1 (n + 1) z) p (fun _ : Fin 1 => f) n Z a) -
           (SmoothVel.velTerm1 hi (fun u => ϱ.toFun (u / d)) p (fun q => Z q + g q) n a -
            SmoothVel.velTerm1 hi (fun u => ϱ.toFun (u / d)) p Z n a -
            ((n + 1 : ℝ) * (2 * π)⁻¹) * multiKernOp hi (fun z => ϱ.toFun (z.1 / d) * K1 (n + 1) z) p (fun _ : Fin 1 => g) n Z a)) := funext fun a => by
      dsimp only [vel1Cut, vel1LinCut]
      have hsf := hsum_v1 (fun q => Z q + f q) (hZ_cd2.add hf_cd) hZf_diff a
      have hsg := hsum_v1 (fun q => Z q + g q) (hZ_cd2.add hg_cd) hZg_diff a
      have hsZ := hsum_v1 Z hZ_cd2 hZ_diff a
      have hlf := hsum_l1 f hf_cd hf_diff a
      have hlg := hsum_l1 g hg_cd hg_diff a
      rw [← hsf.tsum_sub hsZ, ← (hsf.sub hsZ).tsum_sub hlf, ← hsg.tsum_sub hsZ, ← (hsg.sub hsZ).tsum_sub hlg,
        ← ((hsf.sub hsZ).sub hlf).tsum_sub ((hsg.sub hsZ).sub hlg)]
    rw [hrew, show C_out * η * ζ = 16 * (C_t * η * ζ) by dsimp only [C_out]; ring]
    exact htsum_hm _ (C_t * η * ζ) (by positivity) fun n => (hT n).2.2.1
  · have hrew : (fun a => (vel2Cut ϱ d hi p (fun q => Z q + f q) a - vel2Cut ϱ d hi p Z a - vel2LinCut ϱ d hi p Z f a) -
          (vel2Cut ϱ d hi p (fun q => Z q + g q) a - vel2Cut ϱ d hi p Z a - vel2LinCut ϱ d hi p Z g a)) =
        fun a => ∑' n : ℕ, ((SmoothVel.velTerm2 hi (fun u => ϱ.toFun (u / d)) (fun u => d⁻¹ * deriv ϱ.toFun (u / d)) p (fun q => Z q + f q) n a -
            SmoothVel.velTerm2 hi (fun u => ϱ.toFun (u / d)) (fun u => d⁻¹ * deriv ϱ.toFun (u / d)) p Z n a -
            (-(2 * π)⁻¹) * multiKernOp hi (fun z => (d⁻¹ * deriv ϱ.toFun (z.1 / d)) * K1 n z + ϱ.toFun (z.1 / d) * K2 n z) p (fun _ : Fin 1 => f) n Z a) -
           (SmoothVel.velTerm2 hi (fun u => ϱ.toFun (u / d)) (fun u => d⁻¹ * deriv ϱ.toFun (u / d)) p (fun q => Z q + g q) n a -
            SmoothVel.velTerm2 hi (fun u => ϱ.toFun (u / d)) (fun u => d⁻¹ * deriv ϱ.toFun (u / d)) p Z n a -
            (-(2 * π)⁻¹) * multiKernOp hi (fun z => (d⁻¹ * deriv ϱ.toFun (z.1 / d)) * K1 n z + ϱ.toFun (z.1 / d) * K2 n z) p (fun _ : Fin 1 => g) n Z a)) := funext fun a => by
      dsimp only [vel2Cut, vel2LinCut]
      have hsf := hsum_v2 (fun q => Z q + f q) (hZ_cd2.add hf_cd) hZf_diff a
      have hsg := hsum_v2 (fun q => Z q + g q) (hZ_cd2.add hg_cd) hZg_diff a
      have hsZ := hsum_v2 Z hZ_cd2 hZ_diff a
      have hlf := hsum_l2 f hf_cd hf_diff a
      have hlg := hsum_l2 g hg_cd hg_diff a
      rw [← hsf.tsum_sub hsZ, ← (hsf.sub hsZ).tsum_sub hlf, ← hsg.tsum_sub hsZ, ← (hsg.sub hsZ).tsum_sub hlg,
        ← ((hsf.sub hsZ).sub hlf).tsum_sub ((hsg.sub hsZ).sub hlg)]
    rw [hrew, show C_out * η * ζ = 16 * (C_t * η * ζ) by dsimp only [C_out]; ring]
    exact htsum_hm _ (C_t * η * ζ) (by positivity) fun n => (hT n).2.2.2

/-- **Full-Velocity (`d → ∞`) Polarized `H^k` Estimates (`velFull_diff_and_quad_diff_Hm`, `k ≥ 7`):**
Passes `velCut_diff_and_quad_diff_Hm` to `d → ∞` via `HmCylJ_of_tendsto_L1` using uniform `O(1/d)`
convergence from `SmoothVel.velCut_tail_bound` and `velLinCut_cauchy_inv`. -/
theorem velFull_diff_and_quad_diff_Hm (ϱ : GevreyBump) {lo hi N₀ : ℝ}
    (hlo : 0 < lo) (hlt : lo < hi) (hN₀ : 0 < N₀)
    {p : ℝ → ℝ} (hp_cd : ContDiff ℝ ∞ p) (hp_zero : ∀ y, |y| ∉ Ioo lo hi → p y = 0)
    (k : ℕ) (hk : 7 ≤ k) :
    ∃ C ε₀ : ℝ, 0 < C ∧ 0 < ε₀ ∧ ε₀ ≤ 1 / 16 ∧
      ∀ (N : ℝ), N₀ ≤ N →
      ∀ (Z f g : ℝ × ℝ → ℝ) (δ δ_fg η ζ : ℝ),
        0 ≤ δ → δ ≤ ε₀ → 0 ≤ δ_fg → δ_fg ≤ ε₀ → 0 ≤ η → η ≤ ε₀ → 0 ≤ ζ →
        ContDiff ℝ (k + 2 : ℕ) Z → (∀ x y : ℝ, Z (x + 2 * π * N, y) = Z (x, y)) →
        (∀ l ≤ k + 2, ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ l Z q‖ ≤ δ) →
        ContDiff ℝ (2 : ℕ) f → (∀ x y : ℝ, f (x + 2 * π * N, y) = f (x, y)) →
        (∀ l ≤ 2, ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ l f q‖ ≤ δ_fg) →
        HmCylJ (2 * π * N) lo hi k k f η →
        ContDiff ℝ (2 : ℕ) g → (∀ x y : ℝ, g (x + 2 * π * N, y) = g (x, y)) →
        (∀ l ≤ 2, ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ l g q‖ ≤ δ_fg) →
        HmCylJ (2 * π * N) lo hi k k g η →
        HmCylJ (2 * π * N) lo hi k k (fun q => f q - g q) ζ →
        HmCylJ (2 * π * N) lo hi k k
          (fun a => limUnder atTop (fun d => vel1Cut ϱ d hi p (fun q => Z q + f q) a) -
                    limUnder atTop (fun d => vel1Cut ϱ d hi p (fun q => Z q + g q) a))
          (C * ζ) ∧
        HmCylJ (2 * π * N) lo hi k k
          (fun a => limUnder atTop (fun d => vel2Cut ϱ d hi p (fun q => Z q + f q) a) -
                    limUnder atTop (fun d => vel2Cut ϱ d hi p (fun q => Z q + g q) a))
          (C * ζ) ∧
        HmCylJ (2 * π * N) lo hi k k
          (fun a => (limUnder atTop (fun d => vel1Cut ϱ d hi p (fun q => Z q + f q) a) -
                     limUnder atTop (fun d => vel1Cut ϱ d hi p Z a) -
                     limUnder atTop (fun d => vel1LinCut ϱ d hi p Z f a)) -
                    (limUnder atTop (fun d => vel1Cut ϱ d hi p (fun q => Z q + g q) a) -
                     limUnder atTop (fun d => vel1Cut ϱ d hi p Z a) -
                     limUnder atTop (fun d => vel1LinCut ϱ d hi p Z g a)))
          (C * η * ζ) ∧
        HmCylJ (2 * π * N) lo hi k k
          (fun a => (limUnder atTop (fun d => vel2Cut ϱ d hi p (fun q => Z q + f q) a) -
                     limUnder atTop (fun d => vel2Cut ϱ d hi p Z a) -
                     limUnder atTop (fun d => vel2LinCut ϱ d hi p Z f a)) -
                    (limUnder atTop (fun d => vel2Cut ϱ d hi p (fun q => Z q + g q) a) -
                     limUnder atTop (fun d => vel2Cut ϱ d hi p Z a) -
                     limUnder atTop (fun d => vel2LinCut ϱ d hi p Z g a)))
          (C * η * ζ) := by
  obtain ⟨C, ε_cut, hC_pos, hεcut_pos, hεcut_le, hCut⟩ :=
    velCut_diff_and_quad_diff_Hm ϱ hlo hlt hN₀ hp_cd hp_zero k hk
  obtain ⟨C_tail, ε_tail, hCtail_pos, hεtail_pos, _, hTail⟩ :=
    SmoothVel.velCut_tail_bound ϱ hlo hlt hp_cd hp_zero 0
  obtain ⟨C_lc, hClc_pos, hLC⟩ := velLinCut_cauchy_inv ϱ hlo hlt hp_cd hp_zero
  let ε₀ : ℝ := min ε_cut (ε_tail / 2)
  have hε₀_pos : 0 < ε₀ := lt_min hεcut_pos (by positivity)
  refine ⟨C, ε₀, hC_pos, hε₀_pos, (min_le_left _ _).trans hεcut_le, ?_⟩
  intro N hN_ge Z f g δ δ_fg η ζ hδ0 hδ_le hδfg0 hδfg_le hη0 hη_le hζ0
    hZ_cd hZ_per hZ_bd hf_cd hf_per hf_bd hf_hm hg_cd hg_per hg_bd hg_hm hfg_hm
  have hN_pos : 0 < N := lt_of_lt_of_le hN₀ hN_ge
  have hP_pos : 0 < 2 * π * N := by positivity
  let μ := cylμ (2 * π * N) lo hi
  have : IsFiniteMeasure μ := isFiniteMeasure_cylμ hP_pos hlo hlt
  have hδ_c : δ ≤ ε_cut := hδ_le.trans (min_le_left _ _)
  have hδfg_c : δ_fg ≤ ε_cut := hδfg_le.trans (min_le_left _ _)
  have hη_c : η ≤ ε_cut := hη_le.trans (min_le_left _ _)
  have hδ_add_t : δ + δ_fg ≤ ε_tail := by
    have h1 : δ ≤ ε_tail / 2 := hδ_le.trans (min_le_right _ _)
    have h2 : δ_fg ≤ ε_tail / 2 := hδfg_le.trans (min_le_right _ _)
    linarith
  have hδ_add_8 : δ + δ_fg ≤ 1 / 8 := by linarith [hδ_c.trans hεcut_le, hδfg_c.trans hεcut_le]
  have hZ_cd2 : ContDiff ℝ (2 : ℕ) Z := hZ_cd.of_le (Nat.cast_le.2 (by omega))
  have hZ_bd2 : ∀ j ≤ 2, ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ j Z q‖ ≤ δ := fun j hj q => hZ_bd j (by omega) q
  have hSum_bd : ∀ (u : ℝ × ℝ → ℝ), ContDiff ℝ (2 : ℕ) u → (∀ j ≤ 2, ∀ q, ‖iteratedFDeriv ℝ j u q‖ ≤ δ_fg) →
      ∀ j ≤ 2, ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ j (fun x => Z x + u x) q‖ ≤ δ + δ_fg := fun u hu hud j hj q => by
    have h1 : iteratedFDeriv ℝ j (fun x => Z x + u x) q = iteratedFDeriv ℝ j Z q + iteratedFDeriv ℝ j u q :=
      iteratedFDeriv_add_apply ((hZ_cd2.of_le (Nat.cast_le.2 hj)).contDiffAt) ((hu.of_le (Nat.cast_le.2 hj)).contDiffAt)
    rw [h1]
    exact (norm_add_le _ _).trans (add_le_add (hZ_bd2 j hj q) (hud j hj q))
  -- Generic uniform-Cauchy `O(M / d₁)` → `HmCylJ_of_tendsto_L1` transfer along `d_n = 4 * (hi + 1) + n`!
  let dn : ℕ → ℝ := fun n => 4 * (hi + 1) + (n : ℝ)
  have hdn_ge : ∀ n : ℕ, 4 * (hi + 1) ≤ dn n := fun n => by dsimp only [dn]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hdn_pos : ∀ n : ℕ, 0 < dn n := fun n => by linarith [hdn_ge n, hlo.trans hlt]
  have hdn_atTop : Tendsto dn atTop atTop :=
    tendsto_atTop_add_const_left atTop (4 * (hi + 1)) tendsto_natCast_atTop_atTop
  have hpass : ∀ (F : ℝ → ℝ × ℝ → ℝ) (F_lim : ℝ × ℝ → ℝ) (B M : ℝ),
      0 ≤ B → 0 ≤ M →
      (∀ d ≥ 4 * (hi + 1), HmCylJ (2 * π * N) lo hi k k (F d) B) →
      (∀ a : ℝ × ℝ, a.2 ∈ cylE lo hi → Tendsto (fun d : ℝ => F d a) atTop (𝓝 (F_lim a))) →
      (∀ d₁ d₂, 4 * (hi + 1) ≤ d₁ → d₁ ≤ d₂ → ∀ a : ℝ × ℝ, a.2 ∈ cylE lo hi → |F d₁ a - F d₂ a| ≤ M / d₁) →
      HmCylJ (2 * π * N) lo hi k k F_lim B := by
    intro F F_lim B M hB hM hF_hm hF_tend hF_c
    have hdiff_lim : ∀ n : ℕ, ∀ a : ℝ × ℝ, a.2 ∈ cylE lo hi → |F (dn n) a - F_lim a| ≤ M / dn n := fun n a ha => by
      have ht : Tendsto (fun d : ℝ => |F (dn n) a - F d a|) atTop (𝓝 |F (dn n) a - F_lim a|) :=
        (tendsto_const_nhds.sub (hF_tend a ha)).abs
      exact le_of_tendsto ht (by
        filter_upwards [Filter.eventually_ge_atTop (dn n)] with d hd
        exact hF_c (dn n) d (hdn_ge n) hd a ha)
    have hFlim_am : AEStronglyMeasurable F_lim μ :=
      aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hF_hm (dn n) (hdn_ge n)).1.aestronglyMeasurable) (by
        dsimp only [μ]; rw [cylμ_eq_restrict]
        filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (cylE_measurableSet lo hi))] with a ha
        exact (hF_tend a ha.2).comp hdn_atTop)
    have hFlim_int : Integrable F_lim μ := by
      have h0 := (hF_hm (dn 0) (hdn_ge 0)).1
      refine (h0.norm.add (integrable_const (M / dn 0))).mono' hFlim_am (by
        rw [cylμ_eq_restrict]
        filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (cylE_measurableSet lo hi))] with a ha
        rw [Pi.add_apply, Real.norm_eq_abs, Real.norm_eq_abs]
        have htri : |F_lim a| ≤ |F (dn 0) a| + |F (dn 0) a - F_lim a| := by
          have := abs_sub_le (F_lim a) (F (dn 0) a) 0; rw [sub_zero, sub_zero, abs_sub_comm] at this; linarith
        exact htri.trans (add_le_add le_rfl (hdiff_lim 0 a ha.2)))
    have htend_L1 : Tendsto (fun n : ℕ => ∫ a, |F (dn n) a - F_lim a| ∂μ) atTop (𝓝 0) := by
      have hbd_int : ∀ n : ℕ, ∫ a, |F (dn n) a - F_lim a| ∂μ ≤ (M / dn n) * μ.real Set.univ := fun n => by
        calc ∫ a, |F (dn n) a - F_lim a| ∂μ
            ≤ ∫ _a, (M / dn n) ∂μ :=
              integral_mono_ae ((hF_hm (dn n) (hdn_ge n)).1.sub hFlim_int).norm (integrable_const _) (by
                dsimp only [μ]; rw [cylμ_eq_restrict]
                filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (cylE_measurableSet lo hi))] with a ha
                exact hdiff_lim n a ha.2)
          _ = (M / dn n) * μ.real Set.univ := by rw [integral_const, smul_eq_mul, mul_comm]
      have hzero : Tendsto (fun n : ℕ => (M / dn n) * μ.real Set.univ) atTop (𝓝 0) := by
        have hinv : Tendsto (fun n : ℕ => M / dn n) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop hdn_atTop
        simpa [zero_mul] using hinv.mul_const (μ.real Set.univ)
      exact squeeze_zero (fun _ => integral_nonneg fun _ => abs_nonneg _) hbd_int hzero
    exact HmCylJ_of_tendsto_L1 hP_pos hlo hlt k k (fn := fun n => F (dn n)) hFlim_int htend_L1
      (fun n => hF_hm (dn n) (hdn_ge n))
  -- Cauchy bounds & pointwise `Tendsto` for each component (`vel1Cut`/`vel2Cut` on `Z+f`, `Z+g`, `Z`; `vel1LinCut`/`vel2LinCut` on `f`, `g`)
  have htend_of_c : ∀ (h : ℝ → ℝ) (M : ℝ), 0 ≤ M →
      (∀ d₁ d₂, 4 * (hi + 1) ≤ d₁ → d₁ ≤ d₂ → |h d₁ - h d₂| ≤ M / d₁) →
      Tendsto h atTop (𝓝 (limUnder atTop h)) := fun h M hM hc => by
    have hd₀_pos : 0 < 4 * (hi + 1) := by linarith [hlo.trans hlt]
    have hC : Cauchy (Filter.map h atTop) := by
      rw [Metric.cauchy_iff]
      refine ⟨atTop_neBot.map _, fun r hr => ?_⟩
      let D : ℝ := max (4 * (hi + 1)) (M / r + 1)
      refine ⟨h '' Ici D, Filter.image_mem_map (Filter.mem_atTop D), ?_⟩
      rintro _ ⟨d₁, hd₁, rfl⟩ _ ⟨d₂, hd₂, rfl⟩
      have hdist : ∀ u v, D ≤ u → u ≤ v → dist (h u) (h v) < r := fun u v hu huv => by
        have hu0 : 4 * (hi + 1) ≤ u := (le_max_left _ _).trans hu
        have hu_pos : 0 < u := lt_of_lt_of_le hd₀_pos hu0
        rw [Real.dist_eq]
        have hMu : M / u < r := by
          rw [div_lt_iff₀ hu_pos]
          have : M / r + 1 ≤ u := (le_max_right _ _).trans hu
          have := (div_lt_iff₀ hr).1 (by linarith : M / r < u); linarith
        exact (hc u v hu0 huv).trans_lt hMu
      rcases le_total d₁ d₂ with h12 | h21
      · exact hdist d₁ d₂ hd₁ h12
      · rw [dist_comm]; exact hdist d₂ d₁ hd₂ h21
    obtain ⟨L, hL⟩ := CompleteSpace.complete hC
    have hL' : Tendsto h atTop (𝓝 L) := hL
    rwa [hL'.limUnder_eq]
  have hC_vel : ∀ (Y : ℝ × ℝ → ℝ), ContDiff ℝ (2 : ℕ) Y →
      (∀ j ≤ 2, ∀ q, ‖iteratedFDeriv ℝ j Y q‖ ≤ δ + δ_fg) →
      (∀ d₁ d₂, 4 * (hi + 1) ≤ d₁ → d₁ ≤ d₂ → ∀ a,
        |vel1Cut ϱ d₁ hi p Y a - vel1Cut ϱ d₂ hi p Y a| ≤ C_tail * (δ + δ_fg) / d₁ ∧
        |vel2Cut ϱ d₁ hi p Y a - vel2Cut ϱ d₂ hi p Y a| ≤ C_tail * (δ + δ_fg) / d₁) := fun Y hY hYd d₁ d₂ hd₁ hd12 a => by
    have h := hTail d₁ d₂ hd₁ hd12 Y (δ + δ_fg) (add_nonneg hδ0 hδfg0) hδ_add_t hY hYd
    exact ⟨by simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs, vel1Cut] using h.1.2 0 (Nat.zero_le _) a,
           by simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs, vel2Cut] using h.2.2 0 (Nat.zero_le _) a⟩
  have hZf_c := hC_vel (fun q => Z q + f q) (hZ_cd2.add hf_cd) (hSum_bd f hf_cd hf_bd)
  have hZg_c := hC_vel (fun q => Z q + g q) (hZ_cd2.add hg_cd) (hSum_bd g hg_cd hg_bd)
  have hZ_c := hC_vel Z hZ_cd2 (fun j hj q => (hZ_bd2 j hj q).trans (le_add_of_nonneg_right hδfg0))
  have hLf_c : ∀ d₁ d₂, 4 * (hi + 1) ≤ d₁ → d₁ ≤ d₂ → ∀ a : ℝ × ℝ, a.2 ∈ cylE lo hi →
      |vel1LinCut ϱ d₁ hi p Z f a - vel1LinCut ϱ d₂ hi p Z f a| ≤ C_lc * δ_fg / d₁ ∧
      |vel2LinCut ϱ d₁ hi p Z f a - vel2LinCut ϱ d₂ hi p Z f a| ≤ C_lc * δ_fg / d₁ := fun d₁ d₂ hd₁ hd12 a ha => by
    have ha_abs : |a.2| ≤ hi := by
      rcases ha with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact abs_le.2 ⟨by linarith [hlo.trans hlt], by linarith [hlo.trans hlt]⟩
    exact hLC d₁ d₂ hd₁ hd12 Z f δ δ_fg hδ0 hδfg0 hδ_add_8 hZ_cd2 hZ_bd2 hf_cd hf_bd a ha_abs
  have hLg_c : ∀ d₁ d₂, 4 * (hi + 1) ≤ d₁ → d₁ ≤ d₂ → ∀ a : ℝ × ℝ, a.2 ∈ cylE lo hi →
      |vel1LinCut ϱ d₁ hi p Z g a - vel1LinCut ϱ d₂ hi p Z g a| ≤ C_lc * δ_fg / d₁ ∧
      |vel2LinCut ϱ d₁ hi p Z g a - vel2LinCut ϱ d₂ hi p Z g a| ≤ C_lc * δ_fg / d₁ := fun d₁ d₂ hd₁ hd12 a ha => by
    have ha_abs : |a.2| ≤ hi := by
      rcases ha with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact abs_le.2 ⟨by linarith [hlo.trans hlt], by linarith [hlo.trans hlt]⟩
    exact hLC d₁ d₂ hd₁ hd12 Z g δ δ_fg hδ0 hδfg0 hδ_add_8 hZ_cd2 hZ_bd2 hg_cd hg_bd a ha_abs
  have hcut_all := fun d hd => hCut N d hN_ge hd Z f g δ δ_fg η ζ hδ0 hδ_c hδfg0 hδfg_c hη0 hη_c hζ0
    hZ_cd hZ_per hZ_bd hf_cd hf_per hf_bd hf_hm hg_cd hg_per hg_bd hg_hm hfg_hm
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine hpass _ _ (C * ζ) (2 * C_tail * (δ + δ_fg)) (by positivity) (by positivity)
      (fun d hd => (hcut_all d hd).1)
      (fun a _ => (htend_of_c _ _ (by positivity) fun d₁ d₂ h1 h12 => (hZf_c d₁ d₂ h1 h12 a).1).sub
        (htend_of_c _ _ (by positivity) fun d₁ d₂ h1 h12 => (hZg_c d₁ d₂ h1 h12 a).1))
      (fun d₁ d₂ h1 h12 a _ => ?_)
    have htri : |(vel1Cut ϱ d₁ hi p (fun q => Z q + f q) a - vel1Cut ϱ d₁ hi p (fun q => Z q + g q) a) -
        (vel1Cut ϱ d₂ hi p (fun q => Z q + f q) a - vel1Cut ϱ d₂ hi p (fun q => Z q + g q) a)| ≤
        |vel1Cut ϱ d₁ hi p (fun q => Z q + f q) a - vel1Cut ϱ d₂ hi p (fun q => Z q + f q) a| +
        |vel1Cut ϱ d₁ hi p (fun q => Z q + g q) a - vel1Cut ϱ d₂ hi p (fun q => Z q + g q) a| := by
      rw [show (vel1Cut ϱ d₁ hi p (fun q => Z q + f q) a - vel1Cut ϱ d₁ hi p (fun q => Z q + g q) a) -
        (vel1Cut ϱ d₂ hi p (fun q => Z q + f q) a - vel1Cut ϱ d₂ hi p (fun q => Z q + g q) a) =
        (vel1Cut ϱ d₁ hi p (fun q => Z q + f q) a - vel1Cut ϱ d₂ hi p (fun q => Z q + f q) a) -
        (vel1Cut ϱ d₁ hi p (fun q => Z q + g q) a - vel1Cut ϱ d₂ hi p (fun q => Z q + g q) a) by ring]
      exact abs_sub _ _
    exact htri.trans ((add_le_add (hZf_c d₁ d₂ h1 h12 a).1 (hZg_c d₁ d₂ h1 h12 a).1).trans_eq (by ring))
  · refine hpass _ _ (C * ζ) (2 * C_tail * (δ + δ_fg)) (by positivity) (by positivity)
      (fun d hd => (hcut_all d hd).2.1)
      (fun a _ => (htend_of_c _ _ (by positivity) fun d₁ d₂ h1 h12 => (hZf_c d₁ d₂ h1 h12 a).2).sub
        (htend_of_c _ _ (by positivity) fun d₁ d₂ h1 h12 => (hZg_c d₁ d₂ h1 h12 a).2))
      (fun d₁ d₂ h1 h12 a _ => ?_)
    have htri : |(vel2Cut ϱ d₁ hi p (fun q => Z q + f q) a - vel2Cut ϱ d₁ hi p (fun q => Z q + g q) a) -
        (vel2Cut ϱ d₂ hi p (fun q => Z q + f q) a - vel2Cut ϱ d₂ hi p (fun q => Z q + g q) a)| ≤
        |vel2Cut ϱ d₁ hi p (fun q => Z q + f q) a - vel2Cut ϱ d₂ hi p (fun q => Z q + f q) a| +
        |vel2Cut ϱ d₁ hi p (fun q => Z q + g q) a - vel2Cut ϱ d₂ hi p (fun q => Z q + g q) a| := by
      rw [show (vel2Cut ϱ d₁ hi p (fun q => Z q + f q) a - vel2Cut ϱ d₁ hi p (fun q => Z q + g q) a) -
        (vel2Cut ϱ d₂ hi p (fun q => Z q + f q) a - vel2Cut ϱ d₂ hi p (fun q => Z q + g q) a) =
        (vel2Cut ϱ d₁ hi p (fun q => Z q + f q) a - vel2Cut ϱ d₂ hi p (fun q => Z q + f q) a) -
        (vel2Cut ϱ d₁ hi p (fun q => Z q + g q) a - vel2Cut ϱ d₂ hi p (fun q => Z q + g q) a) by ring]
      exact abs_sub _ _
    exact htri.trans ((add_le_add (hZf_c d₁ d₂ h1 h12 a).2 (hZg_c d₁ d₂ h1 h12 a).2).trans_eq (by ring))
  · refine hpass _ _ (C * η * ζ) (2 * C_tail * (δ + δ_fg) + 2 * C_lc * δ_fg) (by positivity) (by positivity)
      (fun d hd => (hcut_all d hd).2.2.1)
      (fun a ha => (((htend_of_c _ _ (by positivity) fun d₁ d₂ h1 h12 => (hZf_c d₁ d₂ h1 h12 a).1).sub
          (htend_of_c _ _ (by positivity) fun d₁ d₂ h1 h12 => (hZ_c d₁ d₂ h1 h12 a).1)).sub
          (htend_of_c _ _ (by positivity) fun d₁ d₂ h1 h12 => (hLf_c d₁ d₂ h1 h12 a ha).1)).sub
        (((htend_of_c _ _ (by positivity) fun d₁ d₂ h1 h12 => (hZg_c d₁ d₂ h1 h12 a).1).sub
          (htend_of_c _ _ (by positivity) fun d₁ d₂ h1 h12 => (hZ_c d₁ d₂ h1 h12 a).1)).sub
          (htend_of_c _ _ (by positivity) fun d₁ d₂ h1 h12 => (hLg_c d₁ d₂ h1 h12 a ha).1)))
      (fun d₁ d₂ h1 h12 a ha => ?_)
    have heq : ((vel1Cut ϱ d₁ hi p (fun q => Z q + f q) a - vel1Cut ϱ d₁ hi p Z a - vel1LinCut ϱ d₁ hi p Z f a) -
        (vel1Cut ϱ d₁ hi p (fun q => Z q + g q) a - vel1Cut ϱ d₁ hi p Z a - vel1LinCut ϱ d₁ hi p Z g a)) -
       ((vel1Cut ϱ d₂ hi p (fun q => Z q + f q) a - vel1Cut ϱ d₂ hi p Z a - vel1LinCut ϱ d₂ hi p Z f a) -
        (vel1Cut ϱ d₂ hi p (fun q => Z q + g q) a - vel1Cut ϱ d₂ hi p Z a - vel1LinCut ϱ d₂ hi p Z g a)) =
       ((vel1Cut ϱ d₁ hi p (fun q => Z q + f q) a - vel1Cut ϱ d₂ hi p (fun q => Z q + f q) a) -
        (vel1Cut ϱ d₁ hi p (fun q => Z q + g q) a - vel1Cut ϱ d₂ hi p (fun q => Z q + g q) a)) -
       ((vel1LinCut ϱ d₁ hi p Z f a - vel1LinCut ϱ d₂ hi p Z f a) -
        (vel1LinCut ϱ d₁ hi p Z g a - vel1LinCut ϱ d₂ hi p Z g a)) := by ring
    rw [heq]
    calc _ ≤ |vel1Cut ϱ d₁ hi p (fun q => Z q + f q) a - vel1Cut ϱ d₂ hi p (fun q => Z q + f q) a -
                (vel1Cut ϱ d₁ hi p (fun q => Z q + g q) a - vel1Cut ϱ d₂ hi p (fun q => Z q + g q) a)| +
              |vel1LinCut ϱ d₁ hi p Z f a - vel1LinCut ϱ d₂ hi p Z f a -
                (vel1LinCut ϱ d₁ hi p Z g a - vel1LinCut ϱ d₂ hi p Z g a)| := abs_sub _ _
      _ ≤ (|vel1Cut ϱ d₁ hi p (fun q => Z q + f q) a - vel1Cut ϱ d₂ hi p (fun q => Z q + f q) a| +
           |vel1Cut ϱ d₁ hi p (fun q => Z q + g q) a - vel1Cut ϱ d₂ hi p (fun q => Z q + g q) a|) +
          (|vel1LinCut ϱ d₁ hi p Z f a - vel1LinCut ϱ d₂ hi p Z f a| +
           |vel1LinCut ϱ d₁ hi p Z g a - vel1LinCut ϱ d₂ hi p Z g a|) := add_le_add (abs_sub _ _) (abs_sub _ _)
      _ ≤ (C_tail * (δ + δ_fg) / d₁ + C_tail * (δ + δ_fg) / d₁) + (C_lc * δ_fg / d₁ + C_lc * δ_fg / d₁) :=
          add_le_add (add_le_add (hZf_c d₁ d₂ h1 h12 a).1 (hZg_c d₁ d₂ h1 h12 a).1)
            (add_le_add (hLf_c d₁ d₂ h1 h12 a ha).1 (hLg_c d₁ d₂ h1 h12 a ha).1)
      _ = (2 * C_tail * (δ + δ_fg) + 2 * C_lc * δ_fg) / d₁ := by ring
  · refine hpass _ _ (C * η * ζ) (2 * C_tail * (δ + δ_fg) + 2 * C_lc * δ_fg) (by positivity) (by positivity)
      (fun d hd => (hcut_all d hd).2.2.2)
      (fun a ha => (((htend_of_c _ _ (by positivity) fun d₁ d₂ h1 h12 => (hZf_c d₁ d₂ h1 h12 a).2).sub
          (htend_of_c _ _ (by positivity) fun d₁ d₂ h1 h12 => (hZ_c d₁ d₂ h1 h12 a).2)).sub
          (htend_of_c _ _ (by positivity) fun d₁ d₂ h1 h12 => (hLf_c d₁ d₂ h1 h12 a ha).2)).sub
        (((htend_of_c _ _ (by positivity) fun d₁ d₂ h1 h12 => (hZg_c d₁ d₂ h1 h12 a).2).sub
          (htend_of_c _ _ (by positivity) fun d₁ d₂ h1 h12 => (hZ_c d₁ d₂ h1 h12 a).2)).sub
          (htend_of_c _ _ (by positivity) fun d₁ d₂ h1 h12 => (hLg_c d₁ d₂ h1 h12 a ha).2)))
      (fun d₁ d₂ h1 h12 a ha => ?_)
    have heq : ((vel2Cut ϱ d₁ hi p (fun q => Z q + f q) a - vel2Cut ϱ d₁ hi p Z a - vel2LinCut ϱ d₁ hi p Z f a) -
        (vel2Cut ϱ d₁ hi p (fun q => Z q + g q) a - vel2Cut ϱ d₁ hi p Z a - vel2LinCut ϱ d₁ hi p Z g a)) -
       ((vel2Cut ϱ d₂ hi p (fun q => Z q + f q) a - vel2Cut ϱ d₂ hi p Z a - vel2LinCut ϱ d₂ hi p Z f a) -
        (vel2Cut ϱ d₂ hi p (fun q => Z q + g q) a - vel2Cut ϱ d₂ hi p Z a - vel2LinCut ϱ d₂ hi p Z g a)) =
       ((vel2Cut ϱ d₁ hi p (fun q => Z q + f q) a - vel2Cut ϱ d₂ hi p (fun q => Z q + f q) a) -
        (vel2Cut ϱ d₁ hi p (fun q => Z q + g q) a - vel2Cut ϱ d₂ hi p (fun q => Z q + g q) a)) -
       ((vel2LinCut ϱ d₁ hi p Z f a - vel2LinCut ϱ d₂ hi p Z f a) -
        (vel2LinCut ϱ d₁ hi p Z g a - vel2LinCut ϱ d₂ hi p Z g a)) := by ring
    rw [heq]
    calc _ ≤ |vel2Cut ϱ d₁ hi p (fun q => Z q + f q) a - vel2Cut ϱ d₂ hi p (fun q => Z q + f q) a -
                (vel2Cut ϱ d₁ hi p (fun q => Z q + g q) a - vel2Cut ϱ d₂ hi p (fun q => Z q + g q) a)| +
              |vel2LinCut ϱ d₁ hi p Z f a - vel2LinCut ϱ d₂ hi p Z f a -
                (vel2LinCut ϱ d₁ hi p Z g a - vel2LinCut ϱ d₂ hi p Z g a)| := abs_sub _ _
      _ ≤ (|vel2Cut ϱ d₁ hi p (fun q => Z q + f q) a - vel2Cut ϱ d₂ hi p (fun q => Z q + f q) a| +
           |vel2Cut ϱ d₁ hi p (fun q => Z q + g q) a - vel2Cut ϱ d₂ hi p (fun q => Z q + g q) a|) +
          (|vel2LinCut ϱ d₁ hi p Z f a - vel2LinCut ϱ d₂ hi p Z f a| +
           |vel2LinCut ϱ d₁ hi p Z g a - vel2LinCut ϱ d₂ hi p Z g a|) := add_le_add (abs_sub _ _) (abs_sub _ _)
      _ ≤ (C_tail * (δ + δ_fg) / d₁ + C_tail * (δ + δ_fg) / d₁) + (C_lc * δ_fg / d₁ + C_lc * δ_fg / d₁) :=
          add_le_add (add_le_add (hZf_c d₁ d₂ h1 h12 a).2 (hZg_c d₁ d₂ h1 h12 a).2)
            (add_le_add (hLf_c d₁ d₂ h1 h12 a ha).2 (hLg_c d₁ d₂ h1 h12 a ha).2)
      _ = (2 * C_tail * (δ + δ_fg) + 2 * C_lc * δ_fg) / d₁ := by ring

/-- Corollary (`g = 0`, `ζ = η`): `H^k` bounds for `𝒱_d(Z + f) - 𝒱_d(Z)` and
`𝒱_d(Z + f) - 𝒱_d(Z) - 𝒱_d'(Z) f` (`k ≥ 7`, uniform in `N ≥ N₀` and `d ≥ 4 * (hi + 1)`). -/
theorem velCut_sub_and_quad_Hm (ϱ : GevreyBump) {lo hi N₀ : ℝ}
    (hlo : 0 < lo) (hlt : lo < hi) (hN₀ : 0 < N₀)
    {p : ℝ → ℝ} (hp_cd : ContDiff ℝ ∞ p) (hp_zero : ∀ y, |y| ∉ Ioo lo hi → p y = 0)
    (k : ℕ) (hk : 7 ≤ k) :
    ∃ C ε₀ : ℝ, 0 < C ∧ 0 < ε₀ ∧ ε₀ ≤ 1 / 16 ∧
      ∀ (N d : ℝ), N₀ ≤ N → 4 * (hi + 1) ≤ d →
      ∀ (Z f : ℝ × ℝ → ℝ) (δ δ_f η : ℝ),
        0 ≤ δ → δ ≤ ε₀ → 0 ≤ δ_f → δ_f ≤ ε₀ → 0 ≤ η → η ≤ ε₀ →
        ContDiff ℝ (k + 2 : ℕ) Z → (∀ x y : ℝ, Z (x + 2 * π * N, y) = Z (x, y)) →
        (∀ l ≤ k + 2, ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ l Z q‖ ≤ δ) →
        ContDiff ℝ (2 : ℕ) f → (∀ x y : ℝ, f (x + 2 * π * N, y) = f (x, y)) →
        (∀ l ≤ 2, ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ l f q‖ ≤ δ_f) →
        HmCylJ (2 * π * N) lo hi k k f η →
        HmCylJ (2 * π * N) lo hi k k
          (fun a => vel1Cut ϱ d hi p (fun q => Z q + f q) a - vel1Cut ϱ d hi p Z a) (C * η) ∧
        HmCylJ (2 * π * N) lo hi k k
          (fun a => vel2Cut ϱ d hi p (fun q => Z q + f q) a - vel2Cut ϱ d hi p Z a) (C * η) ∧
        HmCylJ (2 * π * N) lo hi k k
          (fun a => vel1Cut ϱ d hi p (fun q => Z q + f q) a - vel1Cut ϱ d hi p Z a - vel1LinCut ϱ d hi p Z f a)
          (C * η ^ 2) ∧
        HmCylJ (2 * π * N) lo hi k k
          (fun a => vel2Cut ϱ d hi p (fun q => Z q + f q) a - vel2Cut ϱ d hi p Z a - vel2LinCut ϱ d hi p Z f a)
          (C * η ^ 2) := by
  obtain ⟨C, ε₀, hC, hε, hε16, hMain⟩ := velCut_diff_and_quad_diff_Hm ϱ hlo hlt hN₀ hp_cd hp_zero k hk
  refine ⟨C, ε₀, hC, hε, hε16, fun N d hN hd Z f δ δ_f η hδ0 hδ hδf0 hδf hη0 hη hZ_cd hZ_per hZ_bd hf_cd hf_per hf_bd hf_hm => ?_⟩
  have h0_bd : ∀ l ≤ 2, ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ l (fun _ : ℝ × ℝ => (0 : ℝ)) q‖ ≤ δ_f := fun l _ q => by
    rcases Nat.eq_zero_or_pos l with rfl | hpos
    · simpa using hδf0
    · rw [congrFun (iteratedFDeriv_const_of_ne hpos.ne' (0 : ℝ)) q, Pi.zero_apply, norm_zero]; exact hδf0
  have hL0_1 : ∀ a, vel1LinCut ϱ d hi p Z (fun _ => 0) a = 0 := fun a => by
    dsimp only [vel1LinCut, multiKernOp]
    simp [Finset.prod_const]
  have hL0_2 : ∀ a, vel2LinCut ϱ d hi p Z (fun _ => 0) a = 0 := fun a => by
    dsimp only [vel2LinCut, multiKernOp]
    simp [Finset.prod_const]
  have h := hMain N d hN hd Z f (fun _ => 0) δ δ_f η η hδ0 hδ hδf0 hδf hη0 hη hη0
    hZ_cd hZ_per hZ_bd hf_cd hf_per hf_bd hf_hm contDiff_const (fun _ _ => rfl) h0_bd (HmCylJ_zero k k)
    (by simpa [sub_zero] using hf_hm)
  simp only [add_zero, sub_self, hL0_1, hL0_2, sub_zero] at h
  exact ⟨h.1, h.2.1, by simpa [sq, mul_assoc] using h.2.2.1, by simpa [sq, mul_assoc] using h.2.2.2⟩

/-- Corollary (`g = 0`, `ζ = η`): full-velocity (`d → ∞`) `H^k` bounds for `𝒱(Z + f) - 𝒱(Z)` and
`𝒱(Z + f) - 𝒱(Z) - 𝒱'(Z) f` (`k ≥ 7`, uniform in `N ≥ N₀`). -/
theorem velFull_sub_and_quad_Hm (ϱ : GevreyBump) {lo hi N₀ : ℝ}
    (hlo : 0 < lo) (hlt : lo < hi) (hN₀ : 0 < N₀)
    {p : ℝ → ℝ} (hp_cd : ContDiff ℝ ∞ p) (hp_zero : ∀ y, |y| ∉ Ioo lo hi → p y = 0)
    (k : ℕ) (hk : 7 ≤ k) :
    ∃ C ε₀ : ℝ, 0 < C ∧ 0 < ε₀ ∧ ε₀ ≤ 1 / 16 ∧
      ∀ (N : ℝ), N₀ ≤ N →
      ∀ (Z f : ℝ × ℝ → ℝ) (δ δ_f η : ℝ),
        0 ≤ δ → δ ≤ ε₀ → 0 ≤ δ_f → δ_f ≤ ε₀ → 0 ≤ η → η ≤ ε₀ →
        ContDiff ℝ (k + 2 : ℕ) Z → (∀ x y : ℝ, Z (x + 2 * π * N, y) = Z (x, y)) →
        (∀ l ≤ k + 2, ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ l Z q‖ ≤ δ) →
        ContDiff ℝ (2 : ℕ) f → (∀ x y : ℝ, f (x + 2 * π * N, y) = f (x, y)) →
        (∀ l ≤ 2, ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ l f q‖ ≤ δ_f) →
        HmCylJ (2 * π * N) lo hi k k f η →
        HmCylJ (2 * π * N) lo hi k k
          (fun a => limUnder atTop (fun d => vel1Cut ϱ d hi p (fun q => Z q + f q) a) -
                    limUnder atTop (fun d => vel1Cut ϱ d hi p Z a)) (C * η) ∧
        HmCylJ (2 * π * N) lo hi k k
          (fun a => limUnder atTop (fun d => vel2Cut ϱ d hi p (fun q => Z q + f q) a) -
                    limUnder atTop (fun d => vel2Cut ϱ d hi p Z a)) (C * η) ∧
        HmCylJ (2 * π * N) lo hi k k
          (fun a => limUnder atTop (fun d => vel1Cut ϱ d hi p (fun q => Z q + f q) a) -
                    limUnder atTop (fun d => vel1Cut ϱ d hi p Z a) -
                    limUnder atTop (fun d => vel1LinCut ϱ d hi p Z f a)) (C * η ^ 2) ∧
        HmCylJ (2 * π * N) lo hi k k
          (fun a => limUnder atTop (fun d => vel2Cut ϱ d hi p (fun q => Z q + f q) a) -
                    limUnder atTop (fun d => vel2Cut ϱ d hi p Z a) -
                    limUnder atTop (fun d => vel2LinCut ϱ d hi p Z f a)) (C * η ^ 2) := by
  obtain ⟨C, ε₀, hC, hε, hε16, hMain⟩ := velFull_diff_and_quad_diff_Hm ϱ hlo hlt hN₀ hp_cd hp_zero k hk
  refine ⟨C, ε₀, hC, hε, hε16, fun N hN Z f δ δ_f η hδ0 hδ hδf0 hδf hη0 hη hZ_cd hZ_per hZ_bd hf_cd hf_per hf_bd hf_hm => ?_⟩
  have h0_bd : ∀ l ≤ 2, ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ l (fun _ : ℝ × ℝ => (0 : ℝ)) q‖ ≤ δ_f := fun l _ q => by
    rcases Nat.eq_zero_or_pos l with rfl | hpos
    · simpa using hδf0
    · rw [congrFun (iteratedFDeriv_const_of_ne hpos.ne' (0 : ℝ)) q, Pi.zero_apply, norm_zero]; exact hδf0
  have hL0_1 : ∀ a, limUnder atTop (fun d => vel1LinCut ϱ d hi p Z (fun _ => 0) a) = 0 := fun a => by
    have heq : (fun d : ℝ => vel1LinCut ϱ d hi p Z (fun _ => 0) a) = fun _ => 0 := funext fun d => by
      dsimp only [vel1LinCut, multiKernOp]; simp [Finset.prod_const]
    rw [heq]; exact tendsto_const_nhds.limUnder_eq
  have hL0_2 : ∀ a, limUnder atTop (fun d => vel2LinCut ϱ d hi p Z (fun _ => 0) a) = 0 := fun a => by
    have heq : (fun d : ℝ => vel2LinCut ϱ d hi p Z (fun _ => 0) a) = fun _ => 0 := funext fun d => by
      dsimp only [vel2LinCut, multiKernOp]; simp [Finset.prod_const]
    rw [heq]; exact tendsto_const_nhds.limUnder_eq
  have h := hMain N hN Z f (fun _ => 0) δ δ_f η η hδ0 hδ hδf0 hδf hη0 hη hη0
    hZ_cd hZ_per hZ_bd hf_cd hf_per hf_bd hf_hm contDiff_const (fun _ _ => rfl) h0_bd (HmCylJ_zero k k)
    (by simpa [sub_zero] using hf_hm)
  simp only [add_zero, sub_self, hL0_1, hL0_2, sub_zero] at h
  exact ⟨h.1, h.2.1, by simpa [sq, mul_assoc] using h.2.2.1, by simpa [sq, mul_assoc] using h.2.2.2⟩

end SQG.MultiVel
