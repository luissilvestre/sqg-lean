/-
Shared infrastructure for `IterJoined.lean` and `PureWave.lean` (`sqg.tex` §§11.2–11.4):

1. `mildSol_hmContOn_of_rhs_bound`: any `MildSol` whose RHS is uniformly bounded in `HmLe N P k`
   (`2 ≤ k`), periodic, spatially continuous, and pointwise measurable in time is automatically
   Lipschitz (hence `HmContOn N P k`) in time via Carathéodory approximation + Fubini.
2. `graphVel_joint_continuousOn` & `graphF_joint_continuousOn`: joint continuity in `(s, p)` on
   `I ×ˢ (univ ×ˢ P.E)` for any `k : Option ℝ` (both cut-off and full) under `CmLe P 3` smallness.
3. Large-`λ` (`lam ∈ [lam₀, Q^{3000}]`, `|Bhat| ≤ Q^{2000}`) uniform `H^{m-1}` continuity on
   `Icc 0 1` (`transportCoeff_and_quadQ_unif_tendsto_large_lam`, `earlyPert_tendsto_large_lam`)
   using fixed-center rational rescaling `μ = K₀ * N / M` (`M ∈ ℕ`, `lam / μ ∈ [1/2, 2]`, `Λ = 2`)
   so all smallness exponents are 100% independent of `L, Q, lv, N`.
4. Continuous-curve Banach space `C(Icc a b, CylHmSub N P m)` helpers (closedness of `H^{m'}`
   balls, closedness of `OddGraph`, seam closedness, norm equivalence, and `Tendsto` bridge).

All proofs stay strictly upstream of `Sqg/Strip/Nonlinear.lean` with ZERO local `sorry`s.
-/
import Sqg.Strip.NonlinClose.NonlinCont
import Sqg.Strip.RefClose.VelCont
import Mathlib.Topology.ContinuousMap.Compact

set_option maxSynthPendingDepth 3

open Real Set MeasureTheory Filter
open scoped ContDiff Topology ENNReal BigOperators Classical

noncomputable section

namespace SQG.NonlinClose

open SQG SQG.Cyl SQG.CylWeak SQG.CylAlgebra SQG.MultiVel SQG.Nonlinear SQG.PassageAux SQG.SmoothVel

/-! ### Section 1: Carathéodory Joint Measurability & `MildSol` → `HmContOn` -/

/-- Carathéodory joint `AEStronglyMeasurable` on `(volume.restrict (Ioc s₁ s₂)).prod (cylMeasure N P)`:
if `G σ` is continuous on `univ ×ˢ P.E` for `σ ∈ Ioc s₁ s₂` and `σ ↦ G σ q` is
`AEStronglyMeasurable` for every `q ∈ univ ×ˢ P.E`, then `(σ, q) ↦ G σ q` is jointly
`AEStronglyMeasurable`. -/
lemma aestronglyMeasurable_prod_of_caratheodory {N : ℝ} (hN : 0 < N) {P : Profile} (hP : P.IsStrip)
    {s₁ s₂ : ℝ} {G : ℝ → ℝ × ℝ → ℝ}
    (hcont : ∀ σ ∈ Ioc s₁ s₂, ContinuousOn (G σ) (univ ×ˢ P.E))
    (hmeas : ∀ q : ℝ × ℝ, q.2 ∈ P.E → AEStronglyMeasurable (fun σ => G σ q) (volume.restrict (Ioc s₁ s₂))) :
    AEStronglyMeasurable (fun x : ℝ × (ℝ × ℝ) => G x.1 x.2)
      ((volume.restrict (Ioc s₁ s₂)).prod (cylMeasure N P)) := by
  have h2πN_pos : 0 < 2 * π * N := by positivity
  have hhi_sub : 0 < P.hi - P.lo := sub_pos.2 hP.lo_lt_hi
  let μs : Measure ℝ := volume.restrict (Ioc s₁ s₂)
  let μq : Measure (ℝ × ℝ) := cylMeasure N P
  -- Partition `(0, 2πN] × P.E` at level `n + 1` into `(n+1) × (n+1) × 2` measurable rectangles:
  -- horizontal `Ioc (k * hx) ((k+1) * hx)` (`k < n+1`), vertical lower `Icc (-hi + j * hy) (-hi + (j+1) * hy)`
  -- (using `Ioc` for `j > 0`, `Icc` for `j = 0`) and upper `Icc (lo + j * hy) (lo + (j+1) * hy)`.
  let xCell : ℕ → ℕ → Set ℝ := fun n k =>
    Ioc ((k : ℝ) * (2 * π * N / ((n : ℝ) + 1))) (((k : ℝ) + 1) * (2 * π * N / ((n : ℝ) + 1)))
  let yCellPos : ℕ → ℕ → Set ℝ := fun n j =>
    if j = 0 then Icc P.lo (P.lo + (P.hi - P.lo) / ((n : ℝ) + 1))
    else Ioc (P.lo + (j : ℝ) * ((P.hi - P.lo) / ((n : ℝ) + 1)))
             (P.lo + ((j : ℝ) + 1) * ((P.hi - P.lo) / ((n : ℝ) + 1)))
  let yCellNeg : ℕ → ℕ → Set ℝ := fun n j =>
    if j = 0 then Icc (-P.hi) (-P.hi + (P.hi - P.lo) / ((n : ℝ) + 1))
    else Ioc (-P.hi + (j : ℝ) * ((P.hi - P.lo) / ((n : ℝ) + 1)))
             (-P.hi + ((j : ℝ) + 1) * ((P.hi - P.lo) / ((n : ℝ) + 1)))
  let xPt : ℕ → ℕ → ℝ := fun n k => ((k : ℝ) + 1) * (2 * π * N / ((n : ℝ) + 1))
  let yPtPos : ℕ → ℕ → ℝ := fun n j => P.lo + (j : ℝ) * ((P.hi - P.lo) / ((n : ℝ) + 1))
  let yPtNeg : ℕ → ℕ → ℝ := fun n j => -P.hi + (j : ℝ) * ((P.hi - P.lo) / ((n : ℝ) + 1))
  let cell : (n : ℕ) → Bool × Fin (n + 1) × Fin (n + 1) → Set (ℝ × ℝ) := fun n idx =>
    xCell n idx.2.1.1 ×ˢ (if idx.1 then yCellPos n idx.2.2.1 else yCellNeg n idx.2.2.1)
  let pt : (n : ℕ) → Bool × Fin (n + 1) × Fin (n + 1) → ℝ × ℝ := fun n idx =>
    (xPt n idx.2.1.1, if idx.1 then yPtPos n idx.2.2.1 else yPtNeg n idx.2.2.1)
  have hcell_meas : ∀ n idx, MeasurableSet (cell n idx) := fun n idx => by
    dsimp only [cell, xCell, yCellPos, yCellNeg]
    refine measurableSet_Ioc.prod ?_
    cases idx.1 <;> split_ifs <;> first | exact measurableSet_Icc | exact measurableSet_Ioc
  have hpt_E : ∀ n idx, (pt n idx).2 ∈ P.E := fun n idx => by
    have hj_le : (idx.2.2.1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.lt_succ_iff.1 idx.2.2.2
    have hfrac_le : (idx.2.2.1 : ℝ) * ((P.hi - P.lo) / ((n : ℝ) + 1)) ≤ P.hi - P.lo := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith
    have hfrac_nn : 0 ≤ (idx.2.2.1 : ℝ) * ((P.hi - P.lo) / ((n : ℝ) + 1)) := by positivity
    dsimp only [pt, yPtPos, yPtNeg, Profile.E]
    cases h : idx.1 <;> simp only [Bool.false_eq_true, ↓reduceIte, mem_ofPred_eq]
    · rw [abs_of_nonpos (by linarith [hP.lo_pos])]
      exact ⟨by linarith, by linarith⟩
    · rw [abs_of_nonneg (by linarith [hP.lo_pos])]
      exact ⟨by linarith, by linarith⟩
  let Gn : ℕ → ℝ × (ℝ × ℝ) → ℝ := fun n x =>
    ∑ idx : Bool × Fin (n + 1) × Fin (n + 1),
      (cell n idx).indicator (fun _ => (1 : ℝ)) x.2 * G x.1 (pt n idx)
  have hGn_meas : ∀ n, AEStronglyMeasurable (Gn n) (μs.prod μq) := fun n => by
    refine Finset.aestronglyMeasurable_fun_sum _ fun idx _ => ?_
    have h1 : AEStronglyMeasurable (fun x : ℝ × (ℝ × ℝ) => (cell n idx).indicator (fun _ => (1 : ℝ)) x.2) (μs.prod μq) :=
      ((aestronglyMeasurable_const.indicator (hcell_meas n idx))).comp_snd
    have h2 : AEStronglyMeasurable (fun x : ℝ × (ℝ × ℝ) => G x.1 (pt n idx)) (μs.prod μq) :=
      (hmeas (pt n idx) (hpt_E n idx)).comp_fst
    exact h1.mul h2
  -- Show `Gn n x → G x.1 x.2` for a.e. `x` wrt `μs.prod μq`!
  have _ : IsFiniteMeasure μq := isFiniteMeasure_cylMeasure N P
  have hae_s : ∀ᵐ σ ∂μs, σ ∈ Ioc s₁ s₂ := ae_restrict_mem measurableSet_Ioc
  have hae_q : ∀ᵐ q ∂μq, q.1 ∈ Ioc (0 : ℝ) (2 * π * N) ∧ q.2 ∈ P.E := ae_mem_cylMeasure N P
  have hae_prod : ∀ᵐ x ∂(μs.prod μq), x.1 ∈ Ioc s₁ s₂ ∧ x.2.1 ∈ Ioc (0 : ℝ) (2 * π * N) ∧ x.2.2 ∈ P.E := by
    have h1 : ∀ᵐ x ∂(μs.prod μq), x.1 ∈ Ioc s₁ s₂ :=
      (Measure.ae_prod_iff_ae_ae (measurableSet_Ioc.preimage measurable_fst)).2
        (hae_s.mono fun σ hσ => Eventually.of_forall fun _ => hσ)
    have h2 : ∀ᵐ x ∂(μs.prod μq), x.2.1 ∈ Ioc (0 : ℝ) (2 * π * N) ∧ x.2.2 ∈ P.E :=
      (Measure.ae_prod_iff_ae_ae ((measurableSet_Ioc.prod (measurableSet_E P)).preimage measurable_snd)).2
        (Eventually.of_forall fun _ => hae_q)
    filter_upwards [h1, h2] with x h1 h2; exact ⟨h1, h2⟩
  refine aestronglyMeasurable_of_tendsto_ae atTop hGn_meas ?_
  filter_upwards [hae_prod] with ⟨σ, q⟩ ⟨hσ, hqx, hqy⟩
  -- For each `n`, there is a UNIQUE `idx₀` with `q ∈ cell n idx₀`, and `dist (pt n idx₀) q → 0`!
  have huniq : ∀ n : ℕ, ∃! idx : Bool × Fin (n + 1) × Fin (n + 1), q ∈ cell n idx := fun n => by
    -- Horizontal index `k`:
    have hx_ex : ∃! k : Fin (n + 1), q.1 ∈ xCell n k.1 := by
      set hx : ℝ := 2 * π * N / ((n : ℝ) + 1)
      have hhx : 0 < hx := by positivity
      let t : ℝ := q.1 / hx
      have ht_pos : 0 < t := div_pos hqx.1 hhx
      have ht_le : t ≤ (n : ℝ) + 1 := by
        dsimp only [t, hx]; rw [div_div_eq_mul_div, div_le_iff₀ h2πN_pos]
        have := hqx.2; nlinarith
      let k0 : ℕ := Nat.ceil t - 1
      have hk0_lt : k0 < n + 1 := by
        have hc_le : Nat.ceil t ≤ n + 1 := Nat.ceil_le.2 (by exact_mod_cast ht_le)
        have hc_pos : 1 ≤ Nat.ceil t := Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 ht_pos).ne'
        omega
      refine ⟨⟨k0, hk0_lt⟩, ?_, fun k hk => ?_⟩
      · have hc_pos : 1 ≤ Nat.ceil t := Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 ht_pos).ne'
        have hk0_cast : (k0 : ℝ) = (Nat.ceil t : ℝ) - 1 := by
          dsimp only [k0]; rw [Nat.cast_sub hc_pos, Nat.cast_one]
        have h1 : (k0 : ℝ) < t := by
          rw [hk0_cast, sub_lt_iff_lt_add]
          by_contra hge; push Not at hge
          have : (Nat.ceil t : ℝ) - 1 < t := by
            have := Nat.lt_ceil.1 (show Nat.ceil t - 1 < Nat.ceil t by omega)
            rwa [Nat.cast_sub hc_pos, Nat.cast_one] at this
          linarith
        have h2 : t ≤ (k0 : ℝ) + 1 := by rw [hk0_cast, sub_add_cancel]; exact Nat.le_ceil t
        exact ⟨by dsimp only [t] at h1; exact (lt_div_iff₀ hhx).1 h1,
               by dsimp only [t] at h2; exact (div_le_iff₀ hhx).1 h2⟩
      · ext
        have h1 : (k.1 : ℝ) < t := (lt_div_iff₀ hhx).2 hk.1
        have h2 : t ≤ (k.1 : ℝ) + 1 := (div_le_iff₀ hhx).2 hk.2
        have hc1 : k.1 < Nat.ceil t := Nat.lt_ceil.2 h1
        have hc2 : Nat.ceil t ≤ k.1 + 1 := Nat.ceil_le.2 (by exact_mod_cast h2)
        dsimp only [k0]; omega
    -- Vertical index `(b, j)`:
    have hy_ex : ∃! bj : Bool × Fin (n + 1),
        q.2 ∈ (if bj.1 then yCellPos n bj.2.1 else yCellNeg n bj.2.1) := by
      set hy : ℝ := (P.hi - P.lo) / ((n : ℝ) + 1)
      have hhy : 0 < hy := by positivity
      have hy_part : ∀ (a : ℝ) (y : ℝ), a ≤ y → y ≤ a + (P.hi - P.lo) →
          ∃! j : Fin (n + 1), y ∈ (if j.1 = 0 then Icc a (a + hy) else Ioc (a + (j.1 : ℝ) * hy) (a + ((j.1 : ℝ) + 1) * hy)) := by
        intro a y hya hyb
        by_cases hy0 : y ≤ a + hy
        · refine ⟨⟨0, Nat.zero_lt_succ n⟩, by simp [hya, hy0], fun j hj => ?_⟩
          ext; dsimp only
          by_contra hne
          simp only [hne, ↓reduceIte] at hj
          have hj1 : (1 : ℝ) ≤ (j.1 : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hne
          have : a + hy < y := lt_of_le_of_lt (by nlinarith) hj.1
          linarith
        · push Not at hy0
          let t : ℝ := (y - a) / hy
          have ht_gt1 : 1 < t := (one_lt_div hhy).2 (by linarith)
          have ht_le : t ≤ (n : ℝ) + 1 := by
            dsimp only [t, hy]; rw [div_div_eq_mul_div, div_le_iff₀ hhi_sub]
            nlinarith
          let j0 : ℕ := Nat.ceil t - 1
          have hj0_pos : 1 ≤ j0 := by
            have : 1 < Nat.ceil t := Nat.lt_ceil.2 (by exact_mod_cast ht_gt1)
            omega
          have hj0_lt : j0 < n + 1 := by
            have hc_le : Nat.ceil t ≤ n + 1 := Nat.ceil_le.2 (by exact_mod_cast ht_le)
            omega
          refine ⟨⟨j0, hj0_lt⟩, ?_, fun j hj => ?_⟩
          · have hj0_ne : j0 ≠ 0 := by omega
            simp only [hj0_ne, ↓reduceIte]
            have hc_pos : 1 ≤ Nat.ceil t := by omega
            have hj0_cast : (j0 : ℝ) = (Nat.ceil t : ℝ) - 1 := by
              dsimp only [j0]; rw [Nat.cast_sub hc_pos, Nat.cast_one]
            have h1 : (j0 : ℝ) < t := by
              have := Nat.lt_ceil.1 (show Nat.ceil t - 1 < Nat.ceil t by omega)
              rwa [Nat.cast_sub hc_pos, Nat.cast_one, ← hj0_cast] at this
            have h2 : t ≤ (j0 : ℝ) + 1 := by rw [hj0_cast, sub_add_cancel]; exact Nat.le_ceil t
            exact ⟨by have := (lt_div_iff₀ hhy).1 h1; linarith,
                   by have := (div_le_iff₀ hhy).1 h2; linarith⟩
          · ext; dsimp only
            by_cases hjz : j.1 = 0
            · simp only [hjz, ↓reduceIte] at hj; linarith [hj.2]
            · simp only [hjz, ↓reduceIte] at hj
              have h1 : (j.1 : ℝ) < t := (lt_div_iff₀ hhy).2 (by linarith [hj.1])
              have h2 : t ≤ (j.1 : ℝ) + 1 := (div_le_iff₀ hhy).2 (by linarith [hj.2])
              have hc1 : j.1 < Nat.ceil t := Nat.lt_ceil.2 h1
              have hc2 : Nat.ceil t ≤ j.1 + 1 := Nat.ceil_le.2 (by exact_mod_cast h2)
              dsimp only [j0]; omega
      have hE : q.2 ∈ Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi := by
        rwa [← symE_eq_union hP.lo_pos]
      rcases hE with hneg | hpos
      · obtain ⟨j, hj, hj_uniq⟩ := hy_part (-P.hi) q.2 hneg.1 (by linarith [hneg.2])
        refine ⟨(false, j), hj, fun ⟨b, j'⟩ hbj' => ?_⟩
        cases b
        · exact Prod.ext rfl (hj_uniq j' hbj')
        · simp only [↓reduceIte] at hbj'; dsimp only [yCellPos] at hbj'
          have hge : P.lo ≤ q.2 := by
            split_ifs at hbj'
            · exact hbj'.1
            · linarith [hbj'.1, show (0 : ℝ) ≤ (j'.1 : ℝ) * hy by positivity]
          linarith [hneg.2, hP.lo_pos]
      · obtain ⟨j, hj, hj_uniq⟩ := hy_part P.lo q.2 hpos.1 (by linarith [hpos.2])
        refine ⟨(true, j), hj, fun ⟨b, j'⟩ hbj' => ?_⟩
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte] at hbj'; dsimp only [yCellNeg] at hbj'
          have hle : q.2 ≤ -P.lo := by
            have hj'_le : (j'.1 : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast j'.2
            have hmul : ((j'.1 : ℝ) + 1) * hy ≤ P.hi - P.lo := by
              dsimp only [hy]; rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
            split_ifs at hbj'
            · have h1 : hy ≤ P.hi - P.lo := div_le_self hhi_sub.le (by linarith [Nat.cast_nonneg (α := ℝ) n])
              linarith [hbj'.2]
            · linarith [hbj'.2]
          linarith [hpos.1, hP.lo_pos]
        · exact Prod.ext rfl (hj_uniq j' hbj')
    obtain ⟨k, hk, hk_u⟩ := hx_ex
    obtain ⟨⟨b, j⟩, hbj, hbj_u⟩ := hy_ex
    refine ⟨(b, k, j), ⟨hk, hbj⟩, fun ⟨b', k', j'⟩ hmem => ?_⟩
    have h1 := hk_u k' hmem.1
    have h2 := hbj_u (b', j') hmem.2
    have h2a : b' = b := congrArg Prod.fst h2
    have h2b : j' = j := congrArg Prod.snd h2
    exact Prod.ext h2a (Prod.ext h1 h2b)
  choose idxOf hidx_mem hidx_uniq using huniq
  have hGn_eq : ∀ n, Gn n (σ, q) = G σ (pt n (idxOf n)) := fun n => by
    dsimp only [Gn]
    rw [Finset.sum_eq_single (idxOf n)]
    · simp only [indicator_of_mem (hidx_mem n), one_mul]
    · intro idx _ hne
      have hnot : q ∉ cell n idx := fun hm => hne (hidx_uniq n idx hm)
      simp only [indicator_of_notMem hnot, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hGn_eq]
  -- Show `pt n (idxOf n) → q`!
  have hpt_tend : Tendsto (fun n => pt n (idxOf n)) atTop (𝓝 q) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨n₀, hn₀⟩ := exists_nat_gt (max (2 * π * N) (P.hi - P.lo) / ε)
    refine ⟨n₀, fun n hn => ?_⟩
    have hn_gt : max (2 * π * N) (P.hi - P.lo) / ε < (n : ℝ) + 1 := by
      have : (n₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have hmem := hidx_mem n
    have hdx : |(pt n (idxOf n)).1 - q.1| ≤ 2 * π * N / ((n : ℝ) + 1) := by
      have h1 := hmem.1
      dsimp only [pt, xPt, xCell] at h1 ⊢
      rw [abs_le]; constructor <;> linarith [h1.1, h1.2]
    have hdy : |(pt n (idxOf n)).2 - q.2| ≤ (P.hi - P.lo) / ((n : ℝ) + 1) := by
      have h2 := hmem.2
      dsimp only [pt, yPtPos, yPtNeg, yCellPos, yCellNeg] at h2 ⊢
      cases hb : (idxOf n).1 <;> simp only [hb, Bool.false_eq_true, ↓reduceIte] at h2 ⊢ <;> split_ifs at h2 with hjz
      · rw [hjz, Nat.cast_zero, zero_mul, add_zero, abs_le]; constructor <;> linarith [h2.1, h2.2]
      · rw [abs_le]; constructor <;> linarith [h2.1, h2.2]
      · rw [hjz, Nat.cast_zero, zero_mul, add_zero, abs_le]; constructor <;> linarith [h2.1, h2.2]
      · rw [abs_le]; constructor <;> linarith [h2.1, h2.2]
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    have hlt : max (2 * π * N) (P.hi - P.lo) / ((n : ℝ) + 1) < ε := by
      rw [div_lt_iff₀ (by positivity)]
      exact (div_lt_iff₀ hε).1 hn_gt |> fun h => by linarith
    refine max_lt ?_ ?_
    · exact hdx.trans_lt ((div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)).trans_lt hlt)
    · exact hdy.trans_lt ((div_le_div_of_nonneg_right (le_max_right _ _) (by positivity)).trans_lt hlt)
  have hwithin : Tendsto (fun n => pt n (idxOf n)) atTop (𝓝[(univ : Set ℝ) ×ˢ P.E] q) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hpt_tend
      (Eventually.of_forall fun n => ⟨trivial, hpt_E n (idxOf n)⟩)
  exact (hcont σ hσ q ⟨trivial, hqy⟩).tendsto.comp hwithin

/-- Any `MildSol` whose RHS is uniformly bounded in `HmLe N P k` (`2 ≤ k`), periodic,
spatially continuous, and pointwise measurable in time is Lipschitz (hence `HmContOn N P k`)
on `Icc a b`! -/
theorem mildSol_hmContOn_of_rhs_bound {N : ℕ} (hN : 1 ≤ N) {P : Profile} (hP : P.IsStrip)
    {k : ℕ} (hk : 2 ≤ k) {a b M : ℝ} (_hab : a ≤ b) (hM : 0 ≤ M)
    {G f : ℝ → ℝ × ℝ → ℝ}
    (hG_per : ∀ s ∈ Icc a b, PerX N (G s))
    (hG_cont : ∀ s ∈ Icc a b, ContinuousOn (G s) (univ ×ˢ P.E))
    (hG_meas : ∀ p : ℝ × ℝ, p.2 ∈ P.E → AEStronglyMeasurable (fun s => G s p) (volume.restrict (Icc a b)))
    (hG_hm : ∀ s ∈ Icc a b, HmLe N P k (G s) M)
    (hf_int : ∀ s ∈ Icc a b, Integrable (f s) (cylMeasure N P))
    (hmild : ∀ s₁ ∈ Icc a b, ∀ s₂ ∈ Icc a b, ∀ p : ℝ × ℝ, p.2 ∈ P.E →
      f s₂ p - f s₁ p = ∫ σ in s₁..s₂, G σ p) :
    (∀ s₁ ∈ Icc a b, ∀ s₂ ∈ Icc a b,
      HmLe N P k (fun p => f s₂ p - f s₁ p) (((k : ℝ) + 1) * M * |s₂ - s₁|)) ∧
    HmContOn N P k (Icc a b) f := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
  obtain ⟨Csob0, hCsob0_pos, hSob0⟩ := sobolevRep_cmLe hP 0
  have hG_bd0 : ∀ s ∈ Icc a b, ∀ q : ℝ × ℝ, q.2 ∈ P.E → |G s q| ≤ Csob0 * M := fun s hs q hq => by
    have h2 := Nonlinear.HmLe_mono_m hk (hG_hm s hs)
    have hcm := hSob0 N (G s) M hN hM h2
    have hrep := sobolevRep_eq_of_continuousOn hN hP hM (hG_per s hs) (hG_cont s hs) h2 ⟨trivial, hq⟩
    have h0 := hcm.2 0 le_rfl q ⟨trivial, hq⟩
    rw [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs, hrep] at h0
    exact h0
  have hlip : ∀ s₁ ∈ Icc a b, ∀ s₂ ∈ Icc a b,
      HmLe N P k (fun p => f s₂ p - f s₁ p) (((k : ℝ) + 1) * M * |s₂ - s₁|) := by
    intro s₁ hs₁ s₂ hs₂
    -- Reduce to `s₁ ≤ s₂` by symmetry:
    wlog hle : s₁ ≤ s₂ generalizing s₁ s₂
    · have hsub := this s₂ hs₂ s₁ hs₁ (le_of_not_ge hle)
      have hneg := Nonlinear.HmLe_smul (-1 : ℝ) hsub
      rw [abs_neg, abs_one, one_mul, abs_sub_comm] at hneg
      exact Nonlinear.HmLe_congr_E (fun p _ => by ring) hneg
    have habs : |s₂ - s₁| = s₂ - s₁ := abs_of_nonneg (sub_nonneg.2 hle)
    refine ⟨(hf_int s₂ hs₂).sub (hf_int s₁ hs₁), ?_⟩
    -- Bound `weakL2 N P i j (f s₂ - f s₁) ≤ ENNReal.ofReal (M * (s₂ - s₁))` for every `i + j ≤ k`!
    have hweak_le : ∀ i j : ℕ, i + j ≤ k →
        weakL2 N P i j (fun p => f s₂ p - f s₁ p) ≤ ENNReal.ofReal (M * (s₂ - s₁)) := by
      intro i j hij
      refine iSup_le fun ⟨ψ, hψ_test, hψ_L2⟩ => ?_
      obtain ⟨Cψ, hCψ_nn, hCψ⟩ := dxy_bdd_on_cyl i j hψ_test
      let μs : Measure ℝ := volume.restrict (Ioc s₁ s₂)
      let μq : Measure (ℝ × ℝ) := cylMeasure N P
      have hIoc_sub : Ioc s₁ s₂ ⊆ Icc a b := fun σ hσ => ⟨hs₁.1.trans hσ.1.le, hσ.2.trans hs₂.2⟩
      have hG_prod_meas : AEStronglyMeasurable (fun x : ℝ × (ℝ × ℝ) => G x.1 x.2) (μs.prod μq) :=
        aestronglyMeasurable_prod_of_caratheodory hN_pos hP (fun σ hσ => hG_cont σ (hIoc_sub hσ))
          (fun q hq => (hG_meas q hq).mono_measure (Measure.restrict_mono hIoc_sub le_rfl))
      have hdxy_meas : AEStronglyMeasurable (fun x : ℝ × (ℝ × ℝ) => dxy i j ψ x.2) (μs.prod μq) :=
        (((isTest_dxy hψ_test i j).1.continuous.aestronglyMeasurable (μ := μq))).comp_snd
      have hprod_meas : AEStronglyMeasurable (fun x : ℝ × (ℝ × ℝ) => G x.1 x.2 * dxy i j ψ x.2) (μs.prod μq) :=
        hG_prod_meas.mul hdxy_meas
      have _ : IsFiniteMeasure μs := ⟨by simp [μs, Real.volume_Ioc]⟩
      have _ : IsFiniteMeasure μq := isFiniteMeasure_cylMeasure N P
      have hprod_int : Integrable (fun x : ℝ × (ℝ × ℝ) => G x.1 x.2 * dxy i j ψ x.2) (μs.prod μq) := by
        refine Integrable.of_bound hprod_meas ((Csob0 * M) * Cψ) ?_
        have hae1 : ∀ᵐ x ∂(μs.prod μq), x.1 ∈ Ioc s₁ s₂ :=
          (Measure.ae_prod_iff_ae_ae (measurableSet_Ioc.preimage measurable_fst)).2
            ((ae_restrict_mem measurableSet_Ioc).mono fun _ h => Eventually.of_forall fun _ => h)
        have hae2 : ∀ᵐ x ∂(μs.prod μq), x.2.1 ∈ Ioc (0 : ℝ) (2 * π * N) ∧ x.2.2 ∈ P.E :=
          (Measure.ae_prod_iff_ae_ae ((measurableSet_Ioc.prod (measurableSet_E P)).preimage measurable_snd)).2
            (Eventually.of_forall fun _ => ae_mem_cylMeasure N P)
        filter_upwards [hae1, hae2] with ⟨σ, q⟩ hσ ⟨hqx, hqy⟩
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hG_bd0 σ (hIoc_sub hσ) q hqy) (hCψ q hqx hqy) (abs_nonneg _) (by positivity)
      -- Swap integrals via Fubini!
      have hswap : ∫ q, (f s₂ q - f s₁ q) * dxy i j ψ q ∂μq =
          ∫ σ in Ioc s₁ s₂, ∫ q, G σ q * dxy i j ψ q ∂μq := by
        have hcongr : (fun q => (f s₂ q - f s₁ q) * dxy i j ψ q) =ᵐ[μq]
            fun q => ∫ σ, G σ q * dxy i j ψ q ∂μs := by
          filter_upwards [ae_mem_cylMeasure N P] with q ⟨_, hq⟩
          rw [hmild s₁ hs₁ s₂ hs₂ q hq, intervalIntegral.integral_of_le hle, ← MeasureTheory.integral_mul_const]
        rw [integral_congr_ae hcongr, ← integral_prod_symm _ hprod_int, integral_prod _ hprod_int]
      -- Pointwise bound `|∫ q, G σ q * dxy i j ψ q ∂μq| ≤ M` for `σ ∈ Ioc s₁ s₂`!
      have hpt_bd : ∀ σ ∈ Ioc s₁ s₂, |∫ q, G σ q * dxy i j ψ q ∂μq| ≤ M := fun σ hσ => by
        have hhm := (hG_hm σ (hIoc_sub hσ)).2
        have hsq_le : weakL2 N P i j (G σ) ^ 2 ≤ ENNReal.ofReal (M ^ 2) := by
          have hi_mem : i ∈ Finset.range (k + 1) := Finset.mem_range.2 (by omega)
          have hj_mem : j ∈ Finset.range (min k (k - i) + 1) := Finset.mem_range.2 (by omega)
          calc weakL2 N P i j (G σ) ^ 2
              ≤ ∑ j' ∈ Finset.range (min k (k - i) + 1), weakL2 N P i j' (G σ) ^ 2 :=
                Finset.single_le_sum (f := fun j' => weakL2 N P i j' (G σ) ^ 2) (fun _ _ => bot_le) hj_mem
            _ ≤ hmSq N P k k (G σ) :=
                Finset.single_le_sum (f := fun i' => ∑ j' ∈ Finset.range (min k (k - i') + 1), weakL2 N P i' j' (G σ) ^ 2)
                  (fun _ _ => bot_le) hi_mem
            _ ≤ ENNReal.ofReal (M ^ 2) := hhm
        have hw_le : weakL2 N P i j (G σ) ≤ ENNReal.ofReal M := by
          have h1 : weakL2 N P i j (G σ) ^ 2 ≤ ENNReal.ofReal M ^ 2 := by
            rwa [← ENNReal.ofReal_pow hM]
          rcases eq_or_lt_of_le hM with rfl | hMpos
          · simp only [ENNReal.ofReal_zero, sq, mul_zero, nonpos_iff_eq_zero, mul_eq_zero, or_self] at h1
            exact le_of_eq h1
          · by_contra hlt; push Not at hlt
            have h2 : ENNReal.ofReal M * ENNReal.ofReal M < weakL2 N P i j (G σ) * weakL2 N P i j (G σ) :=
              lt_of_lt_of_le (ENNReal.mul_lt_mul_left (ENNReal.ofReal_pos.2 hMpos).ne' ENNReal.ofReal_ne_top hlt)
                (mul_le_mul_right hlt.le _)
            rw [← sq, ← sq] at h2
            exact not_le_of_gt h2 h1
        have hval_le : ENNReal.ofReal |∫ q, G σ q * dxy i j ψ q ∂μq| ≤ ENNReal.ofReal M :=
          (le_iSup (fun ψ' : {ψ : ℝ × ℝ → ℝ // IsTest N P ψ ∧ ∫ q, ψ q ^ 2 ∂μq ≤ 1} =>
            ENNReal.ofReal |∫ q, G σ q * dxy i j ψ'.1 q ∂μq|) ⟨ψ, hψ_test, hψ_L2⟩).trans hw_le
        exact (ENNReal.ofReal_le_ofReal_iff hM).1 hval_le
      rw [hswap]
      have habs_int : |∫ σ in Ioc s₁ s₂, ∫ q, G σ q * dxy i j ψ q ∂μq| ≤ M * (s₂ - s₁) := by
        calc |∫ σ in Ioc s₁ s₂, ∫ q, G σ q * dxy i j ψ q ∂μq|
            = ‖∫ σ in Ioc s₁ s₂, ∫ q, G σ q * dxy i j ψ q ∂μq‖ := (Real.norm_eq_abs _).symm
          _ ≤ M * (volume (Ioc s₁ s₂)).toReal :=
              norm_setIntegral_le_of_norm_le_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top)
                (fun σ hσ => by rw [Real.norm_eq_abs]; exact hpt_bd σ hσ)
          _ = M * (s₂ - s₁) := by rw [Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.2 hle)]
      exact ENNReal.ofReal_le_ofReal habs_int
    -- Sum `≤ (k + 1)^2` terms in `hmSq N P k k`!
    rw [habs]
    have hsum_le : hmSq N P k k (fun p => f s₂ p - f s₁ p) ≤
        ∑ _i ∈ Finset.range (k + 1), ∑ _j ∈ Finset.range (k + 1),
          ENNReal.ofReal (M * (s₂ - s₁)) ^ 2 := by
      unfold hmSq
      refine Finset.sum_le_sum fun i hi => ?_
      have hi_le : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
      refine (Finset.sum_le_sum fun j hj => ?_).trans
        (Finset.sum_le_sum_of_subset (Finset.range_mono (by omega : min k (k - i) + 1 ≤ k + 1)))
      have hj_le : j ≤ min k (k - i) := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
      have hij : i + j ≤ k := by omega
      exact pow_le_pow_left (hweak_le i j hij) 2
    refine hsum_le.trans ?_
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [← ENNReal.ofReal_pow (mul_nonneg hM (sub_nonneg.2 hle)),
      ← ENNReal.ofReal_natCast (k + 1), ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    push_cast; nlinarith
  refine ⟨hlip, fun s₁ hs₁ ε hε => ?_⟩
  refine ⟨ε / (((k : ℝ) + 1) * M + 1), by positivity, fun s hs hdist => ?_⟩
  refine Nonlinear.HmLe_mono_C (by positivity) ?_ (hlip s₁ hs₁ s hs)
  have h1 : ((k : ℝ) + 1) * M ≤ ((k : ℝ) + 1) * M + 1 := by linarith
  have h2 : (((k : ℝ) + 1) * M + 1) * |s - s₁| < ε := (lt_div_iff₀' (by positivity)).1 hdist
  nlinarith [abs_nonneg (s - s₁)]

/-! ### Section 2: Joint Continuity of `graphVel` and `graphF` in `(s, p)` -/

/-- `stripU P` is smooth (`ContDiff ℝ ∞`) on `ℝ` and `CmLe P k`-bounded on `univ ×ˢ P.E` for every `k`. -/
lemma stripU_cmLe {P : Profile} (hP : P.IsStrip) (k : ℕ) :
    ∃ M_U : ℝ, 0 < M_U ∧ CmLe P k (fun q : ℝ × ℝ => stripU P q.2) M_U := by
  have hφ_supp : ∀ y, y ∉ PassageAux.symE P.lo P.hi → P.φ y = 0 := fun y hy => by
    rcases le_total 0 y with h0 | h0
    · apply hP.φ_zero y h0
      intro hmem; exact hy ⟨by rw [abs_of_nonneg h0]; exact hmem.1.le, by rw [abs_of_nonneg h0]; exact hmem.2.le⟩
    · rw [← hP.φ_even y]
      apply hP.φ_zero (-y) (by linarith)
      intro hmem; exact hy ⟨by rw [abs_of_nonpos h0]; exact hmem.1.le, by rw [abs_of_nonpos h0]; exact hmem.2.le⟩
  have hU_cd : ContDiff ℝ ∞ (fun q : ℝ × ℝ => stripU P q.2) := by
    have h1 : ContDiff ℝ ∞ (stripU P) := by
      unfold stripU Profile.p
      exact PassageAux.stripU_contDiff_raw hP.lo_pos hP.lo_lt_hi hP.φ_smooth hφ_supp
    exact h1.comp contDiff_snd
  have hbd : ∀ r : ℕ, ∃ Cr ≥ (0 : ℝ), ∀ q : ℝ × ℝ, q.2 ∈ P.E → ‖iteratedFDeriv ℝ r (fun p : ℝ × ℝ => stripU P p.2) q‖ ≤ Cr := fun r => by
    obtain ⟨M0, hM0⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (s := Icc (-P.hi) P.hi) (((hU_cd.continuous_iteratedFDeriv (by simp)).comp (continuous_const.prodMk continuous_id)).norm.continuousOn)
    refine ⟨max M0 0, le_max_right _ _, fun q hq => ?_⟩
    have hsh : iteratedFDeriv ℝ r (fun p : ℝ × ℝ => stripU P p.2) q =
        iteratedFDeriv ℝ r (fun p : ℝ × ℝ => stripU P p.2) (0, q.2) := by
      have hfn : (fun p : ℝ × ℝ => stripU P p.2) = fun p => (fun s : ℝ × ℝ => stripU P s.2) (p + (q.1, (0 : ℝ))) :=
        funext fun _ => by simp
      have h1 := iteratedFDeriv_comp_add_right (𝕜 := ℝ) (n := r) (f := fun s : ℝ × ℝ => stripU P s.2) (q.1, (0 : ℝ)) (0, q.2)
      rw [← hfn] at h1; simpa only [Prod.mk_add_mk, zero_add, add_zero] using h1.symm
    rw [hsh]
    have hq' : q.2 ∈ Icc (-P.hi) P.hi := by
      have hE_eq : P.E = Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi := symE_eq_union hP.lo_pos
      rw [hE_eq] at hq
      rcases hq with h | h <;> exact ⟨by linarith [h.1, hP.lo_pos, hP.lo_lt_hi], by linarith [h.2, hP.lo_pos, hP.lo_lt_hi]⟩
    have hm0 : ‖iteratedFDeriv ℝ r (fun p : ℝ × ℝ => stripU P p.2) (0, q.2)‖ ≤ M0 := by
      simpa only [Function.comp_apply, id_eq, Real.norm_eq_abs, abs_norm] using hM0 q.2 hq'
    exact hm0.trans (le_max_left _ _)
  choose Cr hCr_nn hCr using hbd
  let M_U : ℝ := (Finset.range (k + 1)).sup' ⟨0, Finset.mem_range.2 (Nat.zero_lt_succ k)⟩ (fun r => max (Cr r) 1)
  have hMU_pos : 0 < M_U := lt_of_lt_of_le zero_lt_one
    ((le_max_right (Cr 0) 1).trans (Finset.le_sup' (f := fun r => max (Cr r) 1) (Finset.mem_range.2 (Nat.zero_lt_succ k))))
  have hU_D : UniqueDiffOn ℝ ((univ : Set ℝ) ×ˢ P.E) := by
    have hE_eq : P.E = Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi := symE_eq_union hP.lo_pos
    rw [hE_eq]
    exact uniqueDiffOn_univ.prod fun y hy => hy.elim
      (fun h => (uniqueDiffOn_Icc (show -P.hi < -P.lo by linarith [hP.lo_lt_hi]) y h).mono subset_union_left)
      (fun h => (uniqueDiffOn_Icc hP.lo_lt_hi y h).mono subset_union_right)
  refine ⟨M_U, hMU_pos, hU_cd.contDiffOn.of_le (by simp), fun r hr q hq => ?_⟩
  rw [iteratedFDerivWithin_eq_iteratedFDeriv hU_D (hU_cd.contDiffAt.of_le (by simp)) hq]
  exact (hCr r q hq.2).trans ((le_max_left _ _).trans
    (Finset.le_sup' (f := fun r => max (Cr r) 1) (Finset.mem_range.2 (Nat.lt_succ_of_le hr))))

/-- Uniform spatial `C¹` bound and `k = none` tail bound for `graphVel ϱ k P lam W` using ONLY
`CmLe P 3 W δ` (via `SmoothVel.{velCut_contDiff_and_bound, velCut_tail_bound}` + `flatVel_diff_CmLe2`). -/
lemma graphVel_cut_lip_and_tail (ϱ : GevreyBump) {P : Profile} (hP : P.IsStrip) :
    ∃ C_lip C_tail ε₀ d₀ : ℝ, 0 < C_lip ∧ 0 < C_tail ∧ 0 < ε₀ ∧ 4 * (P.hi + 1) ≤ d₀ ∧
      ∀ {lam_hi lam δ : ℝ} {W : ℝ × ℝ → ℝ},
        1 ≤ lam_hi → 0 < lam → lam ≤ lam_hi → 0 ≤ δ → lam_hi ^ 3 * δ ≤ ε₀ → CmLe P 3 W δ →
        (∀ d : ℝ, d₀ ≤ d →
          CmLe2 P 1 (fun q => graphVel ϱ (some d) P lam W q) (C_lip * max 1 lam⁻¹)) ∧
        (∀ d : ℝ, d₀ ≤ d → ∀ q : ℝ × ℝ, q.2 ∈ P.E →
          ‖graphVel ϱ (some d) P lam W q - graphVel ϱ none P lam W q‖ ≤ C_tail / d) := by
  have hhi_pos : 0 < P.hi := hP.lo_pos.trans hP.lo_lt_hi
  have hp_cd : ContDiff ℝ ∞ P.p := profile_p_smooth hP
  have hp_zero : ∀ y, |y| ∉ Ioo P.lo P.hi → P.p y = 0 := fun y hy => by
    simp only [Profile.p]
    have h1 : P.φ |y| = 0 := hP.φ_zero |y| (abs_nonneg y) hy
    rcases le_total 0 y with h | h
    · rw [abs_of_nonneg h] at h1; simp [h1]
    · rw [abs_of_nonpos h, hP.φ_even] at h1; simp [h1]
  obtain ⟨C_ext, hCext_pos, hExt⟩ := StripExt.stripExtOp_contDiff_and_bound hP.lo_pos hP.lo_lt_hi 3
  obtain ⟨ε_ser, hεser_pos, _, hSer⟩ := RefClose.graphVel_cut_sub_zero_eq_series_pub ϱ hP
  obtain ⟨C_vb, ε_vb, hCvb_pos, hεvb_pos, _, hVB⟩ := SmoothVel.velCut_contDiff_and_bound ϱ hP.lo_pos hP.lo_lt_hi hp_cd hp_zero 1
  obtain ⟨C_vt, ε_vt, hCvt_pos, hεvt_pos, _, hVT⟩ := SmoothVel.velCut_tail_bound ϱ hP.lo_pos hP.lo_lt_hi hp_cd hp_zero 1
  obtain ⟨C_fl, d_fl, hCfl_pos, hdfl_pos, hFlat⟩ := RefClose.flatVel_diff_CmLe2 ϱ hP 7 (by omega)
  obtain ⟨M_U, hMU_pos, hU_cm⟩ := stripU_cmLe hP 1
  let ε₀ : ℝ := min ε_ser (min ε_vb ε_vt) / (2 * C_ext)
  have hε₀_pos : 0 < ε₀ := by dsimp only [ε₀]; positivity
  let d₀ : ℝ := max (4 * (P.hi + 1)) (max d_fl 1)
  have hd₀_hi : 4 * (P.hi + 1) ≤ d₀ := le_max_left _ _
  have hd₀_fl : d_fl ≤ d₀ := (le_max_left _ _).trans (le_max_right _ _)
  have hd₀_1 : 1 ≤ d₀ := (le_max_right _ _).trans (le_max_right _ _)
  let C_lip : ℝ := C_vb * (C_ext * ε₀) + C_fl + M_U + 1
  let C_tail : ℝ := C_vt * (C_ext * ε₀) + C_fl + 1
  refine ⟨C_lip, C_tail, ε₀, d₀, by dsimp only [C_lip]; positivity, by dsimp only [C_tail]; positivity,
    hε₀_pos, hd₀_hi, ?_⟩
  intro lam_hi lam δ W hlam_hi hlam_pos hlam_le hδ0 hδ_le hW_cm
  have hE_eq : P.E = Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi := symE_eq_union hP.lo_pos
  -- Rescale `Wt(x, y) := W(lam * x, y)` and extend to `We : ℝ² → ℝ`!
  let Wt : ℝ × ℝ → ℝ := fun p => W (lam * p.1, p.2)
  have hWt_cm : CmLe P 3 Wt (lam_hi ^ 3 * δ) := by
    have hsc := cmLe_scaleX hP (c := lam) hW_cm
    rw [abs_of_pos hlam_pos] at hsc
    exact cmLe_mono_C (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (max_le hlam_hi hlam_le) 3) hδ0) hsc
  let δe : ℝ := C_ext * (lam_hi ^ 3 * δ)
  have hδe0 : 0 ≤ δe := by dsimp only [δe]; positivity
  have hδe_le : δe ≤ min ε_ser (min ε_vb ε_vt) := by
    dsimp only [δe]
    calc C_ext * (lam_hi ^ 3 * δ)
        ≤ C_ext * ε₀ := mul_le_mul_of_nonneg_left hδ_le hCext_pos.le
      _ = min ε_ser (min ε_vb ε_vt) / 2 := by dsimp only [ε₀]; field_simp [hCext_pos.ne']
      _ ≤ min ε_ser (min ε_vb ε_vt) := half_le_self (by positivity)
  have hδe_le_eps : δe ≤ C_ext * ε₀ := mul_le_mul_of_nonneg_left hδ_le hCext_pos.le
  let We : ℝ × ℝ → ℝ := StripExt.stripExtOp P.lo P.hi hP.lo_pos hP.lo_lt_hi 3 Wt
  have hWe_ext := hExt Wt (lam_hi ^ 3 * δ) (by positivity)
    (by rw [← hE_eq]; exact hWt_cm.1) (by rw [← hE_eq]; exact hWt_cm.2)
  have hWe_eq : ∀ q ∈ (univ : Set ℝ) ×ˢ P.E, We q = Wt q := fun q hq =>
    StripExt.stripExtOp_eq_of_mem hP.lo_pos hP.lo_lt_hi 3 Wt (by rw [← hE_eq]; exact hq.2)
  have hnone0 : ∀ q : ℝ × ℝ, graphVel ϱ none P lam (fun _ => 0) q = (stripU P q.2, 0) := fun q => by
    have hth : physScalar P lam (fun _ => 0) = fun v => P.b v.2 := by
      ext v; exact graphScalar_flat P hP (lam * v.1, v.2)
    dsimp only [graphVel, selfVel, fullVel]
    rw [hth, add_zero, (fullVel_flat ϱ P hP _).limUnder_eq]
  constructor
  · -- Part 1: `CmLe2 P 1 (graphVel ϱ (some d) P lam W) (C_lip * max 1 lam⁻¹)`!
    intro d hd
    have hd_hi : 4 * (P.hi + 1) ≤ d := hd₀_hi.trans hd
    have hd_fl : d_fl ≤ d := hd₀_fl.trans hd
    have hd_1 : 1 ≤ d := hd₀_1.trans hd
    have hvb := hVB d hd_hi We δe hδe0 (hδe_le.trans ((min_le_right _ _).trans (min_le_left _ _)))
      hWe_ext.1 hWe_ext.2
    have hser_pt : ∀ a : ℝ × ℝ, a.2 ∈ P.E →
        graphVel ϱ (some d) P 1 Wt a - graphVel ϱ (some d) P 1 (fun _ => 0) a =
        (∑' n : ℕ, velTerm1 P.hi (fun u => ϱ.toFun (u / d)) P.p We n a,
         ∑' n : ℕ, velTerm2 P.hi (fun u => ϱ.toFun (u / d))
           (fun u => d⁻¹ * deriv ϱ.toFun (u / d)) P.p We n a) := fun a ha =>
      hSer hd_hi hδe0 (hδe_le.trans (min_le_left _ _)) hWe_ext.1 hWe_ext.2 hWe_eq ha
    have hfl := hFlat d lam hd_fl hlam_pos
    have hfl1_cm : CmLe P 1 (fun q => (graphVel ϱ (some d) P lam (fun _ => 0) q - graphVel ϱ none P lam (fun _ => 0) q).1) (C_fl / d) :=
      cmLe_mono_order (by omega : 1 ≤ 7) hfl.1
    have hfl2_cm : CmLe P 1 (fun q => (graphVel ϱ (some d) P lam (fun _ => 0) q - graphVel ϱ none P lam (fun _ => 0) q).2) (C_fl / d) :=
      cmLe_mono_order (by omega : 1 ≤ 7) hfl.2
    have hfl_le : C_fl / d ≤ C_fl := div_le_self hCfl_pos.le hd_1
    have hU_D : UniqueDiffOn ℝ ((univ : Set ℝ) ×ˢ P.E) := by
      rw [hE_eq]
      exact uniqueDiffOn_univ.prod fun y hy => hy.elim
        (fun h => (uniqueDiffOn_Icc (show -P.hi < -P.lo by linarith [hP.lo_lt_hi]) y h).mono subset_union_left)
        (fun h => (uniqueDiffOn_Icc hP.lo_lt_hi y h).mono subset_union_right)
    have hsub1_cm1 : CmLe P 1 (fun a => (graphVel ϱ (some d) P 1 Wt a - graphVel ϱ (some d) P 1 (fun _ => 0) a).1) (C_vb * δe) := by
      refine cmLe_congr hP (fun a ha => (congrArg Prod.fst (hser_pt a ha.2)).symm)
        ⟨hvb.1.1.contDiffOn.of_le (by exact_mod_cast (by omega : 1 ≤ 1 + 1)), fun k hk a ha => ?_⟩
      rw [iteratedFDerivWithin_eq_iteratedFDeriv hU_D (hvb.1.1.contDiffAt.of_le (by exact_mod_cast (by omega : k ≤ 1 + 1))) ha]
      exact hvb.1.2 k (by omega) a
    have hsub2_cm1 : CmLe P 1 (fun a => (graphVel ϱ (some d) P 1 Wt a - graphVel ϱ (some d) P 1 (fun _ => 0) a).2) (C_vb * δe) := by
      refine cmLe_congr hP (fun a ha => (congrArg Prod.snd (hser_pt a ha.2)).symm)
        ⟨hvb.2.1.contDiffOn.of_le (by exact_mod_cast (by omega : 1 ≤ 1 + 1)), fun k hk a ha => ?_⟩
      rw [iteratedFDerivWithin_eq_iteratedFDeriv hU_D (hvb.2.1.contDiffAt.of_le (by exact_mod_cast (by omega : k ≤ 1 + 1))) ha]
      exact hvb.2.2 k (by omega) a
    have hsc1 := cmLe_scaleX hP (c := lam⁻¹) hsub1_cm1
    have hsc2 := cmLe_scaleX hP (c := lam⁻¹) hsub2_cm1
    rw [pow_one, abs_of_pos (inv_pos.2 hlam_pos)] at hsc1 hsc2
    have hdiff_eq : ∀ q : ℝ × ℝ,
        graphVel ϱ (some d) P lam W q - graphVel ϱ (some d) P lam (fun _ => 0) q =
        graphVel ϱ (some d) P 1 Wt (lam⁻¹ * q.1, q.2) - graphVel ϱ (some d) P 1 (fun _ => 0) (lam⁻¹ * q.1, q.2) := fun q => by
      rw [graphVel_scaleX ϱ (some d) P hlam_pos.ne' W q,
        graphVel_scaleX ϱ (some d) P hlam_pos.ne' (fun _ => 0) q, div_eq_inv_mul]
    have hm1 : 1 ≤ max 1 lam⁻¹ := le_max_left _ _
    constructor
    · have h1 := cmLe_congr hP (fun q _ => (congrArg Prod.fst (hdiff_eq q)).symm) hsc1
      have h2 := cmLe_add hP (cmLe_add hP h1 hfl1_cm) hU_cm
      refine cmLe_mono_C ?_ (cmLe_congr hP (fun q _ => by
        simp only [Prod.fst_sub, hnone0 q]; ring) h2)
      have hvb_le : C_vb * δe ≤ C_vb * (C_ext * ε₀) := mul_le_mul_of_nonneg_left hδe_le_eps hCvb_pos.le
      have hstep1 : max 1 lam⁻¹ * (C_vb * δe) ≤ max 1 lam⁻¹ * (C_vb * (C_ext * ε₀)) :=
        mul_le_mul_of_nonneg_left hvb_le (by positivity)
      have hstep2 : C_fl / d + M_U ≤ max 1 lam⁻¹ * (C_fl + M_U) := by
        calc C_fl / d + M_U ≤ C_fl + M_U := add_le_add hfl_le le_rfl
          _ ≤ max 1 lam⁻¹ * (C_fl + M_U) := le_mul_of_one_le_left (by positivity) hm1
      dsimp only [C_lip]; nlinarith
    · have h1 := cmLe_congr hP (fun q _ => (congrArg Prod.snd (hdiff_eq q)).symm) hsc2
      have h2 := cmLe_add hP h1 hfl2_cm
      refine cmLe_mono_C ?_ (cmLe_congr hP (fun q _ => by
        simp only [Prod.snd_sub, hnone0 q]; ring) h2)
      have hvb_le : C_vb * δe ≤ C_vb * (C_ext * ε₀) := mul_le_mul_of_nonneg_left hδe_le_eps hCvb_pos.le
      have hstep1 : max 1 lam⁻¹ * (C_vb * δe) ≤ max 1 lam⁻¹ * (C_vb * (C_ext * ε₀)) :=
        mul_le_mul_of_nonneg_left hvb_le (by positivity)
      have hstep2 : C_fl / d ≤ max 1 lam⁻¹ * C_fl := hfl_le.trans (le_mul_of_one_le_left hCfl_pos.le hm1)
      dsimp only [C_lip]; nlinarith [hMU_pos]
  · -- Part 2: `‖graphVel ϱ (some d) P lam W q - graphVel ϱ none P lam W q‖ ≤ C_tail / d`!
    intro d hd q hq
    have hd_hi : 4 * (P.hi + 1) ≤ d := hd₀_hi.trans hd
    have hd_fl : d_fl ≤ d := hd₀_fl.trans hd
    have hd_pos : 0 < d := lt_of_lt_of_le (by positivity) hd_hi
    -- Show `d₂ ↦ graphVel ϱ (some d₂) P lam W q` is Cauchy and bounded by `C_tail / d` for `d₂ ≥ d`!
    have hdiff_d : ∀ d₁ d₂ : ℝ, d₀ ≤ d₁ → d₁ ≤ d₂ →
        ‖graphVel ϱ (some d₁) P lam W q - graphVel ϱ (some d₂) P lam W q‖ ≤
        (C_vt * (C_ext * ε₀) + C_fl) / d₁ + C_fl / d₂ := fun d₁ d₂ hd₁ hd12 => by
      have hd₁_hi : 4 * (P.hi + 1) ≤ d₁ := hd₀_hi.trans hd₁
      have hd₂_hi : 4 * (P.hi + 1) ≤ d₂ := hd₁_hi.trans hd12
      have hd₁_fl : d_fl ≤ d₁ := hd₀_fl.trans hd₁
      have hd₂_fl : d_fl ≤ d₂ := hd₁_fl.trans hd12
      have hvt := hVT d₁ d₂ hd₁_hi hd12 We δe hδe0 (hδe_le.trans ((min_le_right _ _).trans (min_le_right _ _)))
        hWe_ext.1 hWe_ext.2
      have hser1 := hSer hd₁_hi hδe0 (hδe_le.trans (min_le_left _ _)) hWe_ext.1 hWe_ext.2 hWe_eq hq
      have hser2 := hSer hd₂_hi hδe0 (hδe_le.trans (min_le_left _ _)) hWe_ext.1 hWe_ext.2 hWe_eq hq
      have hfl1 := hFlat d₁ lam hd₁_fl hlam_pos
      have hfl2 := hFlat d₂ lam hd₂_fl hlam_pos
      have hsc_d : ∀ d' : ℝ, graphVel ϱ (some d') P lam W q - graphVel ϱ (some d') P lam (fun _ => 0) q =
          graphVel ϱ (some d') P 1 Wt (q.1 / lam, q.2) - graphVel ϱ (some d') P 1 (fun _ => 0) (q.1 / lam, q.2) := fun d' => by
        rw [graphVel_scaleX ϱ (some d') P hlam_pos.ne' W q,
          graphVel_scaleX ϱ (some d') P hlam_pos.ne' (fun _ => 0) q]
      have hsplit : graphVel ϱ (some d₁) P lam W q - graphVel ϱ (some d₂) P lam W q =
          ((graphVel ϱ (some d₁) P 1 Wt (q.1 / lam, q.2) - graphVel ϱ (some d₁) P 1 (fun _ => 0) (q.1 / lam, q.2)) -
           (graphVel ϱ (some d₂) P 1 Wt (q.1 / lam, q.2) - graphVel ϱ (some d₂) P 1 (fun _ => 0) (q.1 / lam, q.2))) +
          ((graphVel ϱ (some d₁) P lam (fun _ => 0) q - graphVel ϱ none P lam (fun _ => 0) q) -
           (graphVel ϱ (some d₂) P lam (fun _ => 0) q - graphVel ϱ none P lam (fun _ => 0) q)) := by
        rw [← hsc_d d₁, ← hsc_d d₂]; abel
      rw [hsplit]
      have hb_ser : ‖(graphVel ϱ (some d₁) P 1 Wt (q.1 / lam, q.2) - graphVel ϱ (some d₁) P 1 (fun _ => 0) (q.1 / lam, q.2)) -
          (graphVel ϱ (some d₂) P 1 Wt (q.1 / lam, q.2) - graphVel ϱ (some d₂) P 1 (fun _ => 0) (q.1 / lam, q.2))‖ ≤
          C_vt * (C_ext * ε₀) / d₁ := by
        have hser1' := hSer hd₁_hi hδe0 (hδe_le.trans (min_le_left _ _)) hWe_ext.1 hWe_ext.2 hWe_eq (a := (q.1 / lam, q.2)) hq
        have hser2' := hSer hd₂_hi hδe0 (hδe_le.trans (min_le_left _ _)) hWe_ext.1 hWe_ext.2 hWe_eq (a := (q.1 / lam, q.2)) hq
        rw [hser1', hser2', Prod.norm_def]
        have h1 := hvt.1.2 0 (Nat.zero_le _) (q.1 / lam, q.2)
        have h2 := hvt.2.2 0 (Nat.zero_le _) (q.1 / lam, q.2)
        rw [norm_iteratedFDeriv_zero] at h1 h2
        have hle_vt : C_vt * δe / d₁ ≤ C_vt * (C_ext * ε₀) / d₁ :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hδe_le_eps hCvt_pos.le) (by linarith)
        exact max_le (h1.trans hle_vt) (h2.trans hle_vt)
      have hb_fl1 : ‖graphVel ϱ (some d₁) P lam (fun _ => 0) q - graphVel ϱ none P lam (fun _ => 0) q‖ ≤ C_fl / d₁ := by
        rw [Prod.norm_def]
        have h1 := hfl1.1.2 0 (Nat.zero_le _) q ⟨trivial, hq⟩
        have h2 := hfl1.2.2 0 (Nat.zero_le _) q ⟨trivial, hq⟩
        rw [norm_iteratedFDerivWithin_zero] at h1 h2
        exact max_le h1 h2
      have hb_fl2 : ‖graphVel ϱ (some d₂) P lam (fun _ => 0) q - graphVel ϱ none P lam (fun _ => 0) q‖ ≤ C_fl / d₂ := by
        rw [Prod.norm_def]
        have h1 := hfl2.1.2 0 (Nat.zero_le _) q ⟨trivial, hq⟩
        have h2 := hfl2.2.2 0 (Nat.zero_le _) q ⟨trivial, hq⟩
        rw [norm_iteratedFDerivWithin_zero] at h1 h2
        exact max_le h1 h2
      calc ‖_‖ ≤ ‖_‖ + ‖_‖ := norm_add_le _ _
        _ ≤ C_vt * (C_ext * ε₀) / d₁ + (C_fl / d₁ + C_fl / d₂) := add_le_add hb_ser ((norm_sub_le _ _).trans (add_le_add hb_fl1 hb_fl2))
        _ = (C_vt * (C_ext * ε₀) + C_fl) / d₁ + C_fl / d₂ := by ring
    -- Cauchy criterion in `ℝ × ℝ` as `d₂ → ∞` gives convergence to `graphVel ϱ none P lam W q`!
    have hcauchy : Cauchy (Filter.map (fun d' : ℝ => graphVel ϱ (some d') P lam W q) atTop) := by
      rw [Metric.cauchy_iff]
      refine ⟨atTop_neBot.map _, fun ε hε => ?_⟩
      let M : ℝ := C_vt * (C_ext * ε₀) + 2 * C_fl + 1
      have hM_pos : 0 < M := by dsimp only [M]; positivity
      refine ⟨(fun d' : ℝ => graphVel ϱ (some d') P lam W q) '' Ici (max d₀ (2 * M / ε)),
        Filter.image_mem_map (Filter.mem_atTop _), ?_⟩
      rintro _ ⟨d₁, hd₁, rfl⟩ _ ⟨d₂, hd₂, rfl⟩
      wlog h12 : d₁ ≤ d₂ generalizing d₁ d₂
      · rw [dist_comm]; exact this d₂ hd₂ d₁ hd₁ (le_of_not_ge h12)
      have hd₁_0 : d₀ ≤ d₁ := (le_max_left _ _).trans hd₁
      have hd₁_pos : 0 < d₁ := lt_of_lt_of_le (by linarith [hd₀_1]) hd₁_0
      have hd₂_ge : d₁ ≤ d₂ := h12
      rw [dist_eq_norm]
      calc ‖graphVel ϱ (some d₁) P lam W q - graphVel ϱ (some d₂) P lam W q‖
          ≤ (C_vt * (C_ext * ε₀) + C_fl) / d₁ + C_fl / d₂ := hdiff_d d₁ d₂ hd₁_0 h12
        _ ≤ (C_vt * (C_ext * ε₀) + C_fl) / d₁ + C_fl / d₁ :=
            add_le_add le_rfl (div_le_div_of_nonneg_left hCfl_pos.le hd₁_pos hd₂_ge)
        _ ≤ M / d₁ := by dsimp only [M]; rw [← add_div]; exact div_le_div_of_nonneg_right (by linarith) hd₁_pos.le
        _ ≤ ε / 2 := by
            rw [div_le_iff₀ hd₁_pos]
            have hge : 2 * M / ε ≤ d₁ := (le_max_right _ _).trans hd₁
            have h1 := (div_le_iff₀ hε).1 hge
            linarith
        _ < ε := half_lt_self hε
    obtain ⟨L, hL_tend⟩ := CompleteSpace.complete hcauchy
    have hL_tend' : Tendsto (fun d' : ℝ => graphVel ϱ (some d') P lam W q) atTop (𝓝 L) := hL_tend
    have hnone_eq : graphVel ϱ none P lam W q = L := hL_tend'.limUnder_eq
    rw [hnone_eq]
    have hnorm_tend : Tendsto (fun d₂ : ℝ => ‖graphVel ϱ (some d) P lam W q - graphVel ϱ (some d₂) P lam W q‖)
        atTop (𝓝 ‖graphVel ϱ (some d) P lam W q - L‖) :=
      (tendsto_const_nhds.sub hL_tend').norm
    have hbound_tend : Tendsto (fun d₂ : ℝ => (C_vt * (C_ext * ε₀) + C_fl) / d + C_fl / d₂)
        atTop (𝓝 ((C_vt * (C_ext * ε₀) + C_fl) / d + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)
    have hle := le_of_tendsto_of_tendsto hnorm_tend hbound_tend
      (Filter.eventually_atTop.2 ⟨d, fun d₂ hd₂ => hdiff_d d d₂ hd hd₂⟩)
    rw [add_zero] at hle
    exact hle.trans (div_le_div_of_nonneg_right (by dsimp only [C_tail]; linarith) hd_pos.le)

/-- Joint continuity `(s, p) ↦ graphVel ϱ k P (lam s) (W s) p` on `I ×ˢ (univ ×ˢ P.E)` for ANY
`k : Option ℝ` (both cut-off and full) under `CmLe P 3 (W s) δ` with `lam_hi ^ 3 * δ ≤ ε₀`! -/
theorem graphVel_joint_continuousOn (ϱ : GevreyBump) {P : Profile} (hP : P.IsStrip) :
    ∃ ε₀ d₀ : ℝ, 0 < ε₀ ∧ 4 * (P.hi + 1) ≤ d₀ ∧
      ∀ {I : Set ℝ} {k : Option ℝ} {lam_lo lam_hi δ : ℝ}
        {lam : ℝ → ℝ} {W : ℝ → ℝ × ℝ → ℝ},
        KindOK d₀ k → 0 < lam_lo → 1 ≤ lam_hi → 0 ≤ δ → lam_hi ^ 3 * δ ≤ ε₀ →
        ContinuousOn lam I → (∀ s ∈ I, lam_lo ≤ lam s ∧ lam s ≤ lam_hi) →
        ContinuousOn (fun a : ℝ × (ℝ × ℝ) => W a.1 a.2) (I ×ˢ (univ ×ˢ P.E)) →
        (∀ s ∈ I, CmLe P 3 (W s) δ) →
        ContinuousOn (fun a : ℝ × (ℝ × ℝ) => graphVel ϱ k P (lam a.1) (W a.1) a.2)
          (I ×ˢ (univ ×ˢ P.E)) := by
  obtain ⟨ε_ct, hεct_pos, hCT⟩ := RefClose.graphVel_cut_continuousOn_time ϱ hP
  obtain ⟨C_lip, C_tail, ε_lt, d_lt, hClip_pos, hCtail_pos, hεlt_pos, hdlt_hi, hLT⟩ :=
    graphVel_cut_lip_and_tail ϱ hP
  let ε₀ : ℝ := min ε_ct ε_lt
  have hε₀_pos : 0 < ε₀ := lt_min hεct_pos hεlt_pos
  refine ⟨ε₀, d_lt, hε₀_pos, hdlt_hi, ?_⟩
  intro I k lam_lo lam_hi δ lam W hk hlam_lo hlam_hi hδ0 hδ_le hlam_cont hlam_bd hW_cont hW_cm
  -- First prove joint continuity for every fixed `d ≥ d_lt`!
  have hcut_joint : ∀ d : ℝ, d_lt ≤ d →
      ContinuousOn (fun a : ℝ × (ℝ × ℝ) => graphVel ϱ (some d) P (lam a.1) (W a.1) a.2)
        (I ×ˢ (univ ×ˢ P.E)) := fun d hd => by
    have hd_hi : 4 * (P.hi + 1) ≤ d := hdlt_hi.trans hd
    let M : ℝ := C_lip * max 1 lam_lo⁻¹
    have hM_pos : 0 < M := by dsimp only [M]; positivity
    -- Uniform spatial Lipschitz on `univ ×ˢ P.E` (convex on each connected half `y > 0` and `y < 0`!):
    have hlip_sp : ∀ s ∈ I, ∀ q₁ q₂ : ℝ × ℝ, q₁.2 ∈ P.E → q₂.2 ∈ P.E →
        ‖q₁ - q₂‖ < P.lo →
        ‖graphVel ϱ (some d) P (lam s) (W s) q₁ - graphVel ϱ (some d) P (lam s) (W s) q₂‖ ≤
        M * ‖q₁ - q₂‖ := fun s hs q₁ q₂ hq₁ hq₂ hclose => by
      have hcm1 := (hLT hlam_hi (lt_of_lt_of_le hlam_lo (hlam_bd s hs).1) (hlam_bd s hs).2 hδ0
        (hδ_le.trans (min_le_right _ _)) (hW_cm s hs)).1 d hd
      have hM_ge : C_lip * max 1 (lam s)⁻¹ ≤ M :=
        mul_le_mul_of_nonneg_left (max_le_max_left 1 (inv_anti₀ hlam_lo (hlam_bd s hs).1)) hClip_pos.le
      -- Since `‖q₁ - q₂‖ < P.lo`, `q₁` and `q₂` lie in the SAME connected half-strip (`Icc (-hi) (-lo)` or `Icc lo hi`)!
      have hsame : (q₁.2 ∈ Icc (-P.hi) (-P.lo) ∧ q₂.2 ∈ Icc (-P.hi) (-P.lo)) ∨
          (q₁.2 ∈ Icc P.lo P.hi ∧ q₂.2 ∈ Icc P.lo P.hi) := by
        have h1 : q₁.2 ∈ Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi := by rwa [← symE_eq_union hP.lo_pos]
        have h2 : q₂.2 ∈ Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi := by rwa [← symE_eq_union hP.lo_pos]
        have hdy : |q₁.2 - q₂.2| < P.lo := by
          have : ‖q₁.2 - q₂.2‖ ≤ ‖q₁ - q₂‖ := norm_snd_le (q₁ - q₂)
          rw [Real.norm_eq_abs] at this; linarith
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
        · exact Or.inl ⟨h1, h2⟩
        · exfalso; rw [abs_lt] at hdy; linarith [h1.2, h2.1, hP.lo_pos]
        · exfalso; rw [abs_lt] at hdy; linarith [h1.1, h2.2, hP.lo_pos]
        · exact Or.inr ⟨h1, h2⟩
      have hU_D : UniqueDiffOn ℝ ((univ : Set ℝ) ×ˢ P.E) := by
        have hE_eq : P.E = Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi := symE_eq_union hP.lo_pos
        rw [hE_eq]
        exact uniqueDiffOn_univ.prod fun y hy => hy.elim
          (fun h => (uniqueDiffOn_Icc (show -P.hi < -P.lo by linarith [hP.lo_lt_hi]) y h).mono subset_union_left)
          (fun h => (uniqueDiffOn_Icc hP.lo_lt_hi y h).mono subset_union_right)
      have hconv_lip : ∀ (S₀ : Set (ℝ × ℝ)), Convex ℝ S₀ → S₀ ⊆ (univ : Set ℝ) ×ˢ P.E →
          q₁ ∈ S₀ → q₂ ∈ S₀ →
          ‖graphVel ϱ (some d) P (lam s) (W s) q₁ - graphVel ϱ (some d) P (lam s) (W s) q₂‖ ≤
          M * ‖q₁ - q₂‖ := fun S₀ hS₀_conv hS₀_sub hq₁S hq₂S => by
        rw [Prod.norm_def]
        refine max_le ?_ ?_
        · have h1 := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
            (f := fun q => (graphVel ϱ (some d) P (lam s) (W s) q).1)
            (f' := fun q => fderivWithin ℝ (fun q => (graphVel ϱ (some d) P (lam s) (W s) q).1) (univ ×ˢ P.E) q)
            (s := S₀) (C := C_lip * max 1 (lam s)⁻¹)
            (fun q hq => ((hcm1.1.1.differentiableOn (by simp) q (hS₀_sub hq)).hasFDerivWithinAt).mono hS₀_sub)
            (fun q hq => by
              have hb := hcm1.1.2 1 le_rfl q (hS₀_sub hq)
              dsimp only at hb
              rw [norm_iteratedFDerivWithin_one] at hb
              · exact hb
              · exact hU_D q (hS₀_sub hq))
            hS₀_conv hq₂S hq₁S
          exact h1.trans (mul_le_mul_of_nonneg_right hM_ge (norm_nonneg _))
        · have h2 := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
            (f := fun q => (graphVel ϱ (some d) P (lam s) (W s) q).2)
            (f' := fun q => fderivWithin ℝ (fun q => (graphVel ϱ (some d) P (lam s) (W s) q).2) (univ ×ˢ P.E) q)
            (s := S₀) (C := C_lip * max 1 (lam s)⁻¹)
            (fun q hq => ((hcm1.2.1.differentiableOn (by simp) q (hS₀_sub hq)).hasFDerivWithinAt).mono hS₀_sub)
            (fun q hq => by
              have hb := hcm1.2.2 1 le_rfl q (hS₀_sub hq)
              dsimp only at hb
              rw [norm_iteratedFDerivWithin_one] at hb
              · exact hb
              · exact hU_D q (hS₀_sub hq))
            hS₀_conv hq₂S hq₁S
          exact h2.trans (mul_le_mul_of_nonneg_right hM_ge (norm_nonneg _))
      have hE_eq : P.E = Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi := symE_eq_union hP.lo_pos
      rcases hsame with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hconv_lip ((univ : Set ℝ) ×ˢ Icc (-P.hi) (-P.lo)) (convex_univ.prod (convex_Icc _ _))
          (fun q hq => ⟨trivial, by rw [hE_eq]; exact Or.inl hq.2⟩) ⟨trivial, h1⟩ ⟨trivial, h2⟩
      · exact hconv_lip ((univ : Set ℝ) ×ˢ Icc P.lo P.hi) (convex_univ.prod (convex_Icc _ _))
          (fun q hq => ⟨trivial, by rw [hE_eq]; exact Or.inr hq.2⟩) ⟨trivial, h1⟩ ⟨trivial, h2⟩
    -- Combine continuity in `s` at fixed `q₀` (`hCT`) + uniform spatial Lipschitz (`hlip_sp`)!
    rw [Metric.continuousOn_iff]
    rintro ⟨s₀, q₀⟩ ⟨hs₀, _, hq₀E⟩ ε hε
    have ht_cont := hCT I d lam_hi δ lam W hd_hi hlam_hi hδ0 (hδ_le.trans (min_le_left _ _))
      hlam_cont (fun s hs => ⟨lt_of_lt_of_le hlam_lo (hlam_bd s hs).1, (hlam_bd s hs).2⟩)
      hW_cont hW_cm q₀ ⟨trivial, hq₀E⟩
    obtain ⟨δ_t, hδt_pos, hδt⟩ := Metric.continuousOn_iff.1 ht_cont s₀ hs₀ (ε / 2) (by positivity)
    refine ⟨min δ_t (min P.lo (ε / (2 * M))), lt_min hδt_pos (lt_min hP.lo_pos (by positivity)), ?_⟩
    rintro ⟨s, q⟩ ⟨hs, _, hqE⟩ hdist
    rw [Prod.dist_eq] at hdist
    have hds : dist s s₀ < δ_t := (lt_of_le_of_lt (le_max_left _ _) hdist).trans_le (min_le_left _ _)
    have hdq_lo : dist q q₀ < P.lo :=
      (lt_of_le_of_lt (le_max_right _ _) hdist).trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hdq_eps : dist q q₀ < ε / (2 * M) :=
      (lt_of_le_of_lt (le_max_right _ _) hdist).trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have hpart1 : dist (graphVel ϱ (some d) P (lam s) (W s) q) (graphVel ϱ (some d) P (lam s) (W s) q₀) < ε / 2 := by
      rw [dist_eq_norm] at hdq_lo hdq_eps ⊢
      have h1 := hlip_sp s hs q q₀ hqE hq₀E hdq_lo
      have h2 : M * ‖q - q₀‖ < ε / 2 := by
        have := (lt_div_iff₀' (by positivity : 0 < 2 * M)).1 hdq_eps
        linarith
      exact h1.trans_lt h2
    have hpart2 : dist (graphVel ϱ (some d) P (lam s) (W s) q₀) (graphVel ϱ (some d) P (lam s₀) (W s₀) q₀) < ε / 2 :=
      hδt s hs hds
    exact (dist_triangle _ _ _).trans_lt (by linarith)
  cases k with
  | some d => exact hcut_joint d hk
  | none =>
    -- Uniform limit as `d → ∞` of continuous `graphVel ϱ (some d)`!
    rw [Metric.continuousOn_iff]
    rintro ⟨s₀, q₀⟩ ⟨hs₀, _, hq₀E⟩ ε hε
    let d : ℝ := max d_lt (3 * C_tail / ε + 1)
    have hd_ge : d_lt ≤ d := le_max_left _ _
    have hd_pos : 0 < d := lt_of_lt_of_le (by linarith [hP.lo_pos, hP.lo_lt_hi]) (hdlt_hi.trans hd_ge)
    have htail_lt : C_tail / d < ε / 3 := by
      rw [div_lt_iff₀ hd_pos]
      have h1 : 3 * C_tail / ε + 1 ≤ d := le_max_right _ _
      have h2 : 3 * C_tail ≤ ε * (3 * C_tail / ε) := by field_simp [hε.ne']; exact le_rfl
      nlinarith
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousOn_iff.1 (hcut_joint d hd_ge) (s₀, q₀) ⟨hs₀, trivial, hq₀E⟩ (ε / 3) (by positivity)
    refine ⟨δ, hδ_pos, ?_⟩
    rintro ⟨s, q⟩ ⟨hs, _, hqE⟩ hdist
    have h1 : dist (graphVel ϱ none P (lam s) (W s) q) (graphVel ϱ (some d) P (lam s) (W s) q) < ε / 3 := by
      rw [dist_comm, dist_eq_norm]
      exact ((hLT hlam_hi (lt_of_lt_of_le hlam_lo (hlam_bd s hs).1) (hlam_bd s hs).2 hδ0
        (hδ_le.trans (min_le_right _ _)) (hW_cm s hs)).2 d hd_ge q hqE).trans_lt htail_lt
    have h2 : dist (graphVel ϱ (some d) P (lam s) (W s) q) (graphVel ϱ (some d) P (lam s₀) (W s₀) q₀) < ε / 3 :=
      hδ (s, q) ⟨hs, trivial, hqE⟩ hdist
    have h3 : dist (graphVel ϱ (some d) P (lam s₀) (W s₀) q₀) (graphVel ϱ none P (lam s₀) (W s₀) q₀) < ε / 3 := by
      rw [dist_eq_norm]
      exact ((hLT hlam_hi (lt_of_lt_of_le hlam_lo (hlam_bd s₀ hs₀).1) (hlam_bd s₀ hs₀).2 hδ0
        (hδ_le.trans (min_le_right _ _)) (hW_cm s₀ hs₀)).2 d hd_ge q₀ hq₀E).trans_lt htail_lt
    calc dist (graphVel ϱ none P (lam s) (W s) q) (graphVel ϱ none P (lam s₀) (W s₀) q₀)
        ≤ dist _ (graphVel ϱ (some d) P (lam s) (W s) q) +
          (dist (graphVel ϱ (some d) P (lam s) (W s) q) (graphVel ϱ (some d) P (lam s₀) (W s₀) q₀) +
           dist (graphVel ϱ (some d) P (lam s₀) (W s₀) q₀) _) :=
          (dist_triangle _ _ _).trans (add_le_add le_rfl (dist_triangle _ _ _))
      _ < ε / 3 + (ε / 3 + ε / 3) := by linarith
      _ = ε := by ring

/-- Joint continuity `(s, p) ↦ graphF ϱ k P (lam s) (Bhat s) (Φ s) (W s) p` on `I ×ˢ (univ ×ˢ P.E)`. -/
theorem graphF_joint_continuousOn (ϱ : GevreyBump) {P : Profile} (hP : P.IsStrip) :
    ∃ ε₀ d₀ : ℝ, 0 < ε₀ ∧ 4 * (P.hi + 1) ≤ d₀ ∧
      ∀ {I : Set ℝ} {k : Option ℝ} {lam_lo lam_hi δ : ℝ}
        {lam Bhat : ℝ → ℝ} {Φ : ℝ → ℝ × ℝ → ℝ × ℝ} {W : ℝ → ℝ × ℝ → ℝ},
        KindOK d₀ k → 0 < lam_lo → 1 ≤ lam_hi → 0 ≤ δ → lam_hi ^ 3 * δ ≤ ε₀ →
        ContinuousOn lam I → ContinuousOn Bhat I →
        (∀ s ∈ I, lam_lo ≤ lam s ∧ lam s ≤ lam_hi) →
        ContinuousOn (fun a : ℝ × (ℝ × ℝ) => Φ a.1 a.2) (I ×ˢ univ) →
        ContinuousOn (fun a : ℝ × (ℝ × ℝ) => W a.1 a.2) (I ×ˢ (univ ×ˢ P.E)) →
        ContinuousOn (fun a : ℝ × (ℝ × ℝ) => dx (W a.1) a.2) (I ×ˢ (univ ×ˢ P.E)) →
        (∀ s ∈ I, CmLe P 3 (W s) δ) →
        ContinuousOn (fun a : ℝ × (ℝ × ℝ) => graphF ϱ k P (lam a.1) (Bhat a.1) (Φ a.1) (W a.1) a.2)
          (I ×ˢ (univ ×ˢ P.E)) := by
  obtain ⟨ε₀, d₀, hε₀_pos, hd₀_hi, hVel⟩ := graphVel_joint_continuousOn ϱ hP
  refine ⟨ε₀, d₀, hε₀_pos, hd₀_hi, ?_⟩
  intro I k lam_lo lam_hi δ lam Bhat Φ W hk hlam_lo hlam_hi hδ0 hδ_le
    hlam_cont hBhat_cont hlam_bd hΦ_cont hW_cont hdxW_cont hW_cm
  have hVel_c := hVel hk hlam_lo hlam_hi hδ0 hδ_le hlam_cont hlam_bd hW_cont hW_cm
  have hlam_c : ContinuousOn (fun a : ℝ × (ℝ × ℝ) => lam a.1) (I ×ˢ (univ ×ˢ P.E)) :=
    hlam_cont.comp continuousOn_fst fun _ ha => ha.1
  have hBhat_c : ContinuousOn (fun a : ℝ × (ℝ × ℝ) => Bhat a.1) (I ×ˢ (univ ×ˢ P.E)) :=
    hBhat_cont.comp continuousOn_fst fun _ ha => ha.1
  have hx_c : ContinuousOn (fun a : ℝ × (ℝ × ℝ) => a.2.1) (I ×ˢ (univ ×ˢ P.E)) :=
    (continuous_fst.comp continuous_snd).continuousOn
  have hy_c : ContinuousOn (fun a : ℝ × (ℝ × ℝ) => a.2.2) (I ×ˢ (univ ×ˢ P.E)) :=
    (continuous_snd.comp continuous_snd).continuousOn
  have hΦW_c : ContinuousOn (fun a : ℝ × (ℝ × ℝ) => Φ a.1 (a.2.1, a.2.2 + W a.1 a.2)) (I ×ˢ (univ ×ˢ P.E)) :=
    hΦ_cont.comp (continuousOn_fst.prodMk (hx_c.prodMk (hy_c.add hW_cont))) fun _ ha => ⟨ha.1, trivial⟩
  have hyW_c : ContinuousOn (fun a : ℝ × (ℝ × ℝ) => a.2.2 + W a.1 a.2) (I ×ˢ (univ ×ˢ P.E)) :=
    hy_c.add hW_cont
  -- `graphF = (vel.2 + ΦW.2) - lam * (vel.1 + ΦW.1 + Bhat * (y + W)) * dx W`:
  have h1 : ContinuousOn (fun a : ℝ × (ℝ × ℝ) => (graphVel ϱ k P (lam a.1) (W a.1) a.2).2) (I ×ˢ (univ ×ˢ P.E)) :=
    continuous_snd.comp_continuousOn hVel_c
  have h2 : ContinuousOn (fun a : ℝ × (ℝ × ℝ) => (Φ a.1 (a.2.1, a.2.2 + W a.1 a.2)).2) (I ×ˢ (univ ×ˢ P.E)) :=
    continuous_snd.comp_continuousOn hΦW_c
  have h3 : ContinuousOn (fun a : ℝ × (ℝ × ℝ) => (graphVel ϱ k P (lam a.1) (W a.1) a.2).1) (I ×ˢ (univ ×ˢ P.E)) :=
    continuous_fst.comp_continuousOn hVel_c
  have h4 : ContinuousOn (fun a : ℝ × (ℝ × ℝ) => (Φ a.1 (a.2.1, a.2.2 + W a.1 a.2)).1) (I ×ˢ (univ ×ˢ P.E)) :=
    continuous_fst.comp_continuousOn hΦW_c
  exact ((h1.add h2).sub (((hlam_c.mul ((h3.add h4).add (hBhat_c.mul hyW_c))).mul hdxW_cont))).congr
    fun a _ => by
      dsimp only [graphF, graphRHS, graphC, graphA, graphVel, dx]
      simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply]
      ring

/-! ### Section 3: Large-`λ` (`lam ∈ [lam₀, Q^{3000}]`) Uniform Continuity on `Icc 0 1` -/

/-- Rational rescaling helper: given `1 ≤ N` and `0 < lam0`, produces `K₀, M : ℕ` and
`μ = K₀ * N / M` such that `1 ≤ K₀`, `2 ≤ M`, `lam0 ≤ μ ≤ (3 / 2) * lam0`, `2 / 3 ≤ lam0 / μ ≤ 1`,
`(M : ℝ) = K₀ * (N / μ)`, and `(K₀ : ℝ) ≤ 2 * lam0 + 2`. -/
lemma rational_rescale_params {N : ℕ} (hN : 1 ≤ N) {lam0 : ℝ} (hlam0 : 0 < lam0) :
    ∃ (K₀ M : ℕ) (μ : ℝ),
      1 ≤ K₀ ∧ 2 ≤ M ∧ 0 < μ ∧ lam0 ≤ μ ∧ μ ≤ (3 / 2) * lam0 ∧
      2 / 3 ≤ lam0 / μ ∧ lam0 / μ ≤ 1 ∧ (M : ℝ) = (K₀ : ℝ) * ((N : ℝ) / μ) ∧
      (K₀ : ℝ) ≤ 2 * lam0 + 2 := by
  let K₀ : ℕ := max 1 (Nat.ceil (2 * lam0))
  have hK₀_1 : 1 ≤ K₀ := le_max_left _ _
  have hK₀_ge : 2 * lam0 ≤ (K₀ : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 (Nat.ceil (2 * lam0)))
  have hK₀_le : (K₀ : ℝ) ≤ 2 * lam0 + 2 := by
    have hc : (Nat.ceil (2 * lam0) : ℝ) < 2 * lam0 + 1 := Nat.ceil_lt_add_one (by positivity)
    rcases le_total 1 (Nat.ceil (2 * lam0)) with h | h
    · rw [show K₀ = Nat.ceil (2 * lam0) from max_eq_right h]; linarith
    · rw [show K₀ = 1 from max_eq_left h]; push_cast; linarith
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hratio_ge2 : (2 : ℝ) ≤ (K₀ : ℝ) * (N : ℝ) / lam0 := by
    rw [le_div_iff₀ hlam0]; nlinarith
  let M : ℕ := Nat.floor ((K₀ : ℝ) * (N : ℝ) / lam0)
  have hM_2 : 2 ≤ M := Nat.le_floor hratio_ge2
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hM_le : (M : ℝ) ≤ (K₀ : ℝ) * (N : ℝ) / lam0 := Nat.floor_le (by positivity)
  have hM_lt : (K₀ : ℝ) * (N : ℝ) / lam0 < (M : ℝ) + 1 := Nat.lt_floor_add_one _
  let μ : ℝ := (K₀ : ℝ) * (N : ℝ) / (M : ℝ)
  have hμ_pos : 0 < μ := by dsimp only [μ]; positivity
  have hlam_le_μ : lam0 ≤ μ := by
    dsimp only [μ]; rw [le_div_iff₀ hM_pos]
    have := (le_div_iff₀ hlam0).1 hM_le; linarith
  have hμ_le : μ ≤ (3 / 2) * lam0 := by
    dsimp only [μ]; rw [div_le_iff₀ hM_pos]
    have h1 := (div_lt_iff₀ hlam0).1 hM_lt
    have hM2r : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_2
    nlinarith
  have hdiv_ge : 2 / 3 ≤ lam0 / μ := by
    rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 3) hμ_pos]; linarith
  have hdiv_le : lam0 / μ ≤ 1 := (div_le_one hμ_pos).2 hlam_le_μ
  have hMeq : (M : ℝ) = (K₀ : ℝ) * ((N : ℝ) / μ) := by
    dsimp only [μ]; field_simp [hM_pos.ne', (show (0 : ℝ) < (K₀ : ℝ) by positivity).ne',
      (show (0 : ℝ) < (N : ℝ) by positivity).ne']
  exact ⟨K₀, M, μ, hK₀_1, hM_2, hμ_pos, hlam_le_μ, hμ_le, hdiv_ge, hdiv_le, hMeq, hK₀_le⟩

/-- Exact rescaling of `transportCoeff` by an arbitrary `μ > 0` (eliminating `Bhat` inside!). -/
lemma transportCoeff_scaleX_mu (ϱ : GevreyBump) (k : Option ℝ) (P : Profile)
    {lam μ : ℝ} (hlam : lam ≠ 0) (hμ : μ ≠ 0) (Bhat : ℝ)
    (Φ : ℝ × ℝ → ℝ × ℝ) (Z u : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    transportCoeff ϱ k P lam Bhat Φ Z u q =
      μ * transportCoeff ϱ k P (lam / μ) 0 (fun p => Φ (μ * p.1, p.2))
        (fun p => Z (μ * p.1, p.2)) (fun p => u (μ * p.1, p.2)) (q.1 / μ, q.2) +
      (lam * Bhat) * u q := by
  have hlm : lam / μ ≠ 0 := div_ne_zero hlam hμ
  rw [transportCoeff_scaleX_zeroB ϱ k P hlam Bhat Φ Z u q,
    transportCoeff_scaleX_zeroB ϱ k P hlm 0 (fun p => Φ (μ * p.1, p.2))
      (fun p => Z (μ * p.1, p.2)) (fun p => u (μ * p.1, p.2)) (q.1 / μ, q.2)]
  have h1 : (fun p : ℝ × ℝ => Φ (μ * (lam / μ * p.1), p.2)) = fun p => Φ (lam * p.1, p.2) := by
    ext p; exact congrArg (fun z => (Φ z).1) (Prod.ext (by field_simp [hμ]) rfl)
    · exact congrArg (fun z => (Φ z).2) (Prod.ext (by field_simp [hμ]) rfl)
  have h2 : (fun p : ℝ × ℝ => Z (μ * (lam / μ * p.1), p.2)) = fun p => Z (lam * p.1, p.2) := by
    ext p; congr 2; field_simp [hμ]
  have h3 : (fun p : ℝ × ℝ => u (μ * (lam / μ * p.1), p.2)) = fun p => u (lam * p.1, p.2) := by
    ext p; congr 2; field_simp [hμ]
  have h4 : (q.1 / μ) / (lam / μ) = q.1 / lam := by field_simp [hμ, hlam]
  rw [h1, h2, h3, h4]
  simp only [mul_zero, zero_mul, add_zero]
  rw [← mul_assoc, mul_div_cancel₀ _ hμ]

/-- Exact rescaling of `quadQ` by an arbitrary `μ > 0` (eliminating `Bhat`!). -/
lemma quadQ_scaleX_mu (ϱ : GevreyBump) (k : Option ℝ) {P : Profile} (hP : P.IsStrip)
    {N lam μ : ℝ} (hN : 0 < N) (hlam : 0 < lam) (hμ : 0 < μ) (Bhat : ℝ)
    (Φ : ℝ × ℝ → ℝ × ℝ) (Z u : ℝ × ℝ → ℝ)
    (hΦ_d : Differentiable ℝ Φ)
    (hZt_eps : CmLe P 2 (fun p => Z (lam * p.1, p.2)) (stripExtSmallEps hP))
    (hAZ0_d : ∀ a : ℝ × ℝ, a.2 ∈ P.E →
      DifferentiableAt ℝ (fun x => graphAZ ϱ k P 1 0 (fun p => Φ (lam * p.1, p.2))
        (fun p => Z (lam * p.1, p.2)) (x, a.2)) a.1)
    (hZ_cd1 : ContDiffOn ℝ (1 : ℕ) Z (univ ×ˢ P.E))
    (hu_per : PerX N u) (hu_cd1 : ContDiffOn ℝ (1 : ℕ) u (univ ×ˢ P.E))
    {q : ℝ × ℝ} (hqE : q.2 ∈ P.E) :
    quadQ ϱ k P lam Bhat Φ Z u q =
      quadQ ϱ k P (lam / μ) 0 (fun p => Φ (μ * p.1, p.2))
        (fun p => Z (μ * p.1, p.2)) (fun p => u (μ * p.1, p.2)) (q.1 / μ, q.2) := by
  have hlm : 0 < lam / μ := div_pos hlam hμ
  rw [quadQ_scaleX_indep_B ϱ k hP hN hlam Bhat Φ Z u hΦ_d hZt_eps hAZ0_d hZ_cd1 hu_per hu_cd1 hqE]
  have hΦμ_d : Differentiable ℝ (fun p : ℝ × ℝ => Φ (μ * p.1, p.2)) :=
    hΦ_d.comp ((differentiable_fst.const_mul μ).prodMk differentiable_snd)
  have hZμ_cd1 : ContDiffOn ℝ (1 : ℕ) (fun p : ℝ × ℝ => Z (μ * p.1, p.2)) (univ ×ˢ P.E) :=
    hZ_cd1.comp ((contDiff_const.mul contDiff_fst).prodMk contDiff_snd).contDiffOn fun _ h => ⟨trivial, h.2⟩
  have huμ_cd1 : ContDiffOn ℝ (1 : ℕ) (fun p : ℝ × ℝ => u (μ * p.1, p.2)) (univ ×ˢ P.E) :=
    hu_cd1.comp ((contDiff_const.mul contDiff_fst).prodMk contDiff_snd).contDiffOn fun _ h => ⟨trivial, h.2⟩
  have huμ_per : PerX (N / μ) (fun p : ℝ × ℝ => u (μ * p.1, p.2)) := fun p => by
    dsimp only; rw [show μ * (p.1 + 2 * π * (N / μ)) = μ * p.1 + 2 * π * N by field_simp [hμ.ne']]
    exact hu_per (μ * p.1, p.2)
  have h1 : (fun p : ℝ × ℝ => Φ (μ * (lam / μ * p.1), p.2)) = fun p => Φ (lam * p.1, p.2) :=
    funext fun p => congrArg Φ (Prod.ext (by field_simp [hμ.ne']) rfl)
  have h2 : (fun p : ℝ × ℝ => Z (μ * (lam / μ * p.1), p.2)) = fun p => Z (lam * p.1, p.2) :=
    funext fun p => congrArg Z (Prod.ext (by field_simp [hμ.ne']) rfl)
  have h3 : (fun p : ℝ × ℝ => u (μ * (lam / μ * p.1), p.2)) = fun p => u (lam * p.1, p.2) :=
    funext fun p => congrArg u (Prod.ext (by field_simp [hμ.ne']) rfl)
  have h4 : (q.1 / μ) / (lam / μ) = q.1 / lam := by field_simp [hμ.ne', hlam.ne']
  have hstep := quadQ_scaleX_indep_B ϱ k hP (div_pos hN hμ) hlm 0 (fun p => Φ (μ * p.1, p.2))
    (fun p => Z (μ * p.1, p.2)) (fun p => u (μ * p.1, p.2)) hΦμ_d (by rwa [h2])
    (by rw [h1, h2]; exact hAZ0_d) hZμ_cd1 huμ_per huμ_cd1 (q := (q.1 / μ, q.2)) hqE
  rw [hstep, h1, h2, h3, h4]

/-- Exact rescaling of `linF` by an arbitrary `μ > 0` (splitting off `-(lam * Bhat) * ∂_x ((y + Z) * g)`!). -/
lemma linF_scaleX_mu (ϱ : GevreyBump) (k : Option ℝ) {P : Profile} (hP : P.IsStrip)
    {N lam μ : ℝ} (hN : 0 < N) (hlam : 0 < lam) (hμ : 0 < μ) (Bhat : ℝ)
    (Φ : ℝ × ℝ → ℝ × ℝ) (Z g : ℝ × ℝ → ℝ)
    (hΦ_d : Differentiable ℝ Φ)
    (hZt_eps : CmLe P 2 (fun p => Z (lam * p.1, p.2)) (stripExtSmallEps hP))
    (hAZ0_d : ∀ a : ℝ × ℝ, a.2 ∈ P.E →
      DifferentiableAt ℝ (fun x => graphAZ ϱ k P (lam / μ) 0 (fun p => Φ (μ * p.1, p.2))
        (fun p => Z (μ * p.1, p.2)) (x, a.2)) a.1)
    (hZ_cd1 : ContDiffOn ℝ (1 : ℕ) Z (univ ×ˢ P.E))
    (hg_per : PerX N g) (hg_cd1 : ContDiffOn ℝ (1 : ℕ) g (univ ×ˢ P.E))
    {q : ℝ × ℝ} (hqE : q.2 ∈ P.E) :
    linF ϱ k P lam Bhat Φ Z g q =
      linF ϱ k P (lam / μ) 0 (fun p => Φ (μ * p.1, p.2))
        (fun p => Z (μ * p.1, p.2)) (fun p => g (μ * p.1, p.2)) (q.1 / μ, q.2) -
      (lam * Bhat) * deriv (fun x => (q.2 + Z (x, q.2)) * g (x, q.2)) q.1 := by
  let Φμ : ℝ × ℝ → ℝ × ℝ := fun p => Φ (μ * p.1, p.2)
  let Zμ : ℝ × ℝ → ℝ := fun p => Z (μ * p.1, p.2)
  let gμ : ℝ × ℝ → ℝ := fun p => g (μ * p.1, p.2)
  have hlm : 0 < lam / μ := div_pos hlam hμ
  -- 1. `graphAZ` splitting:
  have hAZ_eq : ∀ x : ℝ, graphAZ ϱ k P lam Bhat Φ Z (x, q.2) =
      graphAZ ϱ k P (lam / μ) 0 Φμ Zμ (x / μ, q.2) + Bhat * (q.2 + Z (x, q.2)) := fun x => by
    dsimp only [graphAZ, graphA, Φμ, Zμ]
    have h1 := congrArg Prod.fst (graphVel_scaleX ϱ k P hlam.ne' Z (x, q.2))
    have h2 := congrArg Prod.fst (graphVel_scaleX ϱ k P hlm.ne' (fun p => Z (μ * p.1, p.2)) (x / μ, q.2))
    have hZeq : (fun p : ℝ × ℝ => Z (μ * (lam / μ * p.1), p.2)) = fun p => Z (lam * p.1, p.2) :=
      funext fun p => congrArg Z (Prod.ext (by field_simp [hμ.ne']) rfl)
    have hx_eq : (x / μ) / (lam / μ) = x / lam := by field_simp [hμ.ne', hlam.ne']
    have hμx : μ * (x / μ) = x := mul_div_cancel₀ x hμ.ne'
    have hμl : μ * (lam / μ * (x / lam)) = x := by field_simp [hμ.ne', hlam.ne']
    have hll : lam * (x / lam) = x := mul_div_cancel₀ x hlam.ne'
    dsimp only [graphVel] at h1 h2
    rw [hZeq, hx_eq, hμx, hμl] at h2
    rw [hll] at h1
    rw [hx_eq, h1, ← h2, hμx, zero_mul, add_zero]
    ring
  -- 2. Differentiability for derivative splitting:
  have hZ_dx : DifferentiableAt ℝ (fun x => Z (x, q.2)) q.1 :=
    ((hZ_cd1.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun _ _ => ⟨trivial, hqE⟩).differentiableOn
      one_ne_zero).differentiableAt Filter.univ_mem
  have hg_dx : DifferentiableAt ℝ (fun x => g (x, q.2)) q.1 :=
    ((hg_cd1.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun _ _ => ⟨trivial, hqE⟩).differentiableOn
      one_ne_zero).differentiableAt Filter.univ_mem
  have hA0_dx : DifferentiableAt ℝ (fun x => graphAZ ϱ k P (lam / μ) 0 Φμ Zμ (x / μ, q.2)) q.1 :=
    (hAZ0_d (q.1 / μ, q.2) hqE).comp (f := fun x : ℝ => x / μ) q.1 (differentiableAt_id.div_const μ)
  have hprod_d : deriv (fun x => graphAZ ϱ k P lam Bhat Φ Z (x, q.2) * g (x, q.2)) q.1 =
      μ⁻¹ * deriv (fun X => graphAZ ϱ k P (lam / μ) 0 Φμ Zμ (X, q.2) * gμ (X, q.2)) (q.1 / μ) +
      Bhat * deriv (fun x => (q.2 + Z (x, q.2)) * g (x, q.2)) q.1 := by
    have hfun : (fun x => graphAZ ϱ k P lam Bhat Φ Z (x, q.2) * g (x, q.2)) =
        fun x => graphAZ ϱ k P (lam / μ) 0 Φμ Zμ (x / μ, q.2) * g (x, q.2) +
          Bhat * ((q.2 + Z (x, q.2)) * g (x, q.2)) := funext fun x => by rw [hAZ_eq x]; ring
    rw [hfun, deriv_fun_add (hA0_dx.fun_mul hg_dx) ((((differentiableAt_const _).fun_add hZ_dx).fun_mul hg_dx).const_mul Bhat),
      deriv_const_mul_field Bhat]
    congr 1
    have hsc : (fun x => graphAZ ϱ k P (lam / μ) 0 Φμ Zμ (x / μ, q.2) * g (x, q.2)) =
        fun x => (fun X => graphAZ ϱ k P (lam / μ) 0 Φμ Zμ (X, q.2) * gμ (X, q.2)) (μ⁻¹ * x) :=
      funext fun x => by dsimp only [gμ]; rw [mul_inv_cancel_left₀ hμ.ne', div_eq_inv_mul x μ]
    rw [hsc, deriv_comp_mul_left μ⁻¹ (f := fun X => graphAZ ϱ k P (lam / μ) 0 Φμ Zμ (X, q.2) * gμ (X, q.2)) q.1,
      smul_eq_mul, ← div_eq_inv_mul q.1 μ]
  -- 3. `divΦ` rescaling:
  have hdiv_eq : divΦ lam Φ (q.1, q.2 + Z q) = divΦ (lam / μ) Φμ (q.1 / μ, q.2 + Zμ (q.1 / μ, q.2)) := by
    have hΦμ_d : Differentiable ℝ Φμ := hΦ_d.comp ((differentiable_fst.const_mul μ).prodMk differentiable_snd)
    have h1 := divΦ_scaleX (lam := lam) hΦ_d (q.1 / lam, q.2 + Z q)
    have h2 := divΦ_scaleX (lam := lam / μ) hΦμ_d ((q.1 / μ) / (lam / μ), q.2 + Zμ (q.1 / μ, q.2))
    have hZeq : Zμ (q.1 / μ, q.2) = Z q := by dsimp only [Zμ]; rw [mul_div_cancel₀ _ hμ.ne']
    have hΦeq : (fun p : ℝ × ℝ => Φμ (lam / μ * p.1, p.2)) = fun p => Φ (lam * p.1, p.2) :=
      funext fun p => congrArg Φ (Prod.ext (by field_simp [hμ.ne']) rfl)
    rw [mul_div_cancel₀ _ hlam.ne'] at h1
    rw [hZeq, hΦeq, show (q.1 / μ) / (lam / μ) = q.1 / lam by field_simp [hμ.ne', hlam.ne']] at h2
    have hlm_eq : lam / μ * (q.1 / lam) = q.1 / μ := by field_simp [hμ.ne', hlam.ne']
    rw [hlm_eq] at h2
    rw [← h1, h2]; dsimp only; rw [hZeq]
  -- 4. `dxT` rescaling: `lam * dxT ϱ k lam P Z (P.p * g) q = (lam / μ) * dxT ϱ k (lam / μ) P Zμ (P.p * gμ) (q.1 / μ, q.2)`:
  have hdxT_eq : lam * dxT ϱ k lam P Z (fun p => P.p p.2 * g p) q =
      (lam / μ) * dxT ϱ k (lam / μ) P Zμ (fun p => P.p p.2 * gμ p) (q.1 / μ, q.2) := by
    have hcut_eq : ∀ d : ℝ, lam * deriv (fun x => Tcut ϱ d lam P Z (fun p => P.p p.2 * g p) (x, q.2)) q.1 =
        (lam / μ) * deriv (fun X => Tcut ϱ d (lam / μ) P Zμ (fun p => P.p p.2 * gμ p) (X, q.2)) (q.1 / μ) := fun d => by
      have hT1 : (fun x => Tcut ϱ d lam P Z (fun p => P.p p.2 * g p) (x, q.2)) =
          fun x => Tcut ϱ d 1 P (fun p => Z (lam * p.1, p.2)) (fun p => P.p p.2 * g (lam * p.1, p.2)) (lam⁻¹ * x, q.2) :=
        funext fun x => by rw [Tcut_scaleX ϱ d hlam P Z _ (x, q.2), div_eq_inv_mul]
      have hT2 : (fun X => Tcut ϱ d (lam / μ) P Zμ (fun p => P.p p.2 * gμ p) (X, q.2)) =
          fun X => Tcut ϱ d 1 P (fun p => Z (lam * p.1, p.2)) (fun p => P.p p.2 * g (lam * p.1, p.2)) ((lam / μ)⁻¹ * X, q.2) :=
        funext fun X => by
          rw [Tcut_scaleX ϱ d hlm P Zμ _ (X, q.2)]
          have hZe : (fun p : ℝ × ℝ => Zμ (lam / μ * p.1, p.2)) = fun p => Z (lam * p.1, p.2) :=
            funext fun p => congrArg Z (Prod.ext (by field_simp [hμ.ne']) rfl)
          have hge : (fun p : ℝ × ℝ => P.p p.2 * gμ (lam / μ * p.1, p.2)) = fun p => P.p p.2 * g (lam * p.1, p.2) :=
            funext fun p => congrArg (fun r => P.p p.2 * g r) (Prod.ext (by field_simp [hμ.ne']) rfl)
          rw [hZe, hge, div_eq_inv_mul X (lam / μ)]
      rw [hT1, hT2]
      have hd1 := deriv_comp_mul_left lam⁻¹ (f := fun t => Tcut ϱ d 1 P (fun p => Z (lam * p.1, p.2))
        (fun p => P.p p.2 * g (lam * p.1, p.2)) (t, q.2)) q.1
      have hd2 := deriv_comp_mul_left (lam / μ)⁻¹ (f := fun t => Tcut ϱ d 1 P (fun p => Z (lam * p.1, p.2))
        (fun p => P.p p.2 * g (lam * p.1, p.2)) (t, q.2)) (q.1 / μ)
      rw [hd1, hd2, smul_eq_mul, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hlam.ne', one_mul,
        ← mul_assoc, mul_inv_cancel₀ hlm.ne', one_mul]
      exact congrArg (deriv (fun t => Tcut ϱ d 1 P (fun p => Z (lam * p.1, p.2))
        (fun p => P.p p.2 * g (lam * p.1, p.2)) (t, q.2))) (by field_simp [hμ.ne', hlam.ne'])
    cases k with
    | some d => exact hcut_eq d
    | none =>
      have hconv1 := dxT_tendsto_of_c1 ϱ hP hN hlam hZt_eps hg_per hg_cd1 (a := q) hqE
      have hZt2 : CmLe P 2 (fun p => Zμ (lam / μ * p.1, p.2)) (stripExtSmallEps hP) := by
        have hZe : (fun p : ℝ × ℝ => Zμ (lam / μ * p.1, p.2)) = fun p => Z (lam * p.1, p.2) :=
          funext fun p => congrArg Z (Prod.ext (by field_simp [hμ.ne']) rfl)
        rwa [hZe]
      have hgμ_per : PerX (N / μ) gμ := fun p => by
        dsimp only [gμ]; rw [show μ * (p.1 + 2 * π * (N / μ)) = μ * p.1 + 2 * π * N by field_simp [hμ.ne']]
        exact hg_per (μ * p.1, p.2)
      have hgμ_cd1 : ContDiffOn ℝ (1 : ℕ) gμ (univ ×ˢ P.E) :=
        hg_cd1.comp ((contDiff_const.mul contDiff_fst).prodMk contDiff_snd).contDiffOn fun _ h => ⟨trivial, h.2⟩
      have hconv2 := dxT_tendsto_of_c1 ϱ hP (div_pos hN hμ) hlm hZt2 hgμ_per hgμ_cd1 (a := (q.1 / μ, q.2)) hqE
      dsimp only [dxT]
      rw [← limUnder_const_mul_of_tendsto (t := lam) hconv1, ← limUnder_const_mul_of_tendsto (t := lam / μ) hconv2]
      exact congrArg (limUnder atTop) (funext hcut_eq)
  dsimp only [linF]
  rw [hprod_d, hdiv_eq, hdxT_eq]
  have hmu : lam * (μ⁻¹ * deriv (fun X => graphAZ ϱ k P (lam / μ) 0 Φμ Zμ (X, q.2) * gμ (X, q.2)) (q.1 / μ)) =
      (lam / μ) * deriv (fun X => graphAZ ϱ k P (lam / μ) 0 Φμ Zμ (X, q.2) * gμ (X, q.2)) (q.1 / μ) := by
    rw [← mul_assoc, div_eq_mul_inv]
  dsimp only [Φμ, Zμ, gμ] at hmu ⊢
  rw [mul_div_cancel₀ _ hμ.ne']; linarith

private lemma cmLe_smul_l {P : Profile} (hP : P.IsStrip) {k : ℕ} (c : ℝ) {f : ℝ × ℝ → ℝ} {A : ℝ}
    (hf : CmLe P k f A) : CmLe P k (fun p => c * f p) (|c| * A) := by
  have hU_D : UniqueDiffOn ℝ ((univ : Set ℝ) ×ˢ P.E) := by
    have hE_eq : P.E = Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi := symE_eq_union hP.lo_pos
    rw [hE_eq]
    exact uniqueDiffOn_univ.prod fun y hy => hy.elim
      (fun h => (uniqueDiffOn_Icc (show -P.hi < -P.lo by linarith [hP.lo_lt_hi]) y h).mono subset_union_left)
      (fun h => (uniqueDiffOn_Icc hP.lo_lt_hi y h).mono subset_union_right)
  refine ⟨contDiffOn_const.mul hf.1, fun i hi p hp => ?_⟩
  have hfn : (fun q => c * f q) = c • f := rfl
  rw [hfn, iteratedFDerivWithin_const_smul_apply (a := c)
    (hf.1.of_le (by exact_mod_cast hi) p hp) hU_D hp, norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hf.2 i hi p hp) (abs_nonneg c)

private lemma snd_cmLe {P : Profile} (hP : P.IsStrip) (k : ℕ) :
    CmLe P k (fun p : ℝ × ℝ => p.2) (max P.hi 1) := by
  have hU_D : UniqueDiffOn ℝ ((univ : Set ℝ) ×ˢ P.E) := by
    have hE_eq : P.E = Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi := symE_eq_union hP.lo_pos
    rw [hE_eq]
    exact uniqueDiffOn_univ.prod fun y hy => hy.elim
      (fun h => (uniqueDiffOn_Icc (show -P.hi < -P.lo by linarith [hP.lo_lt_hi]) y h).mono subset_union_left)
      (fun h => (uniqueDiffOn_Icc hP.lo_lt_hi y h).mono subset_union_right)
  refine ⟨contDiff_snd.contDiffOn.of_le le_top, fun r hr p hp => ?_⟩
  rw [iteratedFDerivWithin_eq_iteratedFDeriv hU_D (contDiff_snd.contDiffAt.of_le le_top) hp]
  rcases r with _ | _ | r
  · rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
    exact hp.2.2.trans (le_max_left _ _)
  · rw [norm_iteratedFDeriv_one]
    have hfd : fderiv ℝ (fun q : ℝ × ℝ => q.2) p = ContinuousLinearMap.snd ℝ ℝ ℝ :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.fderiv
    rw [hfd]
    exact (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by simpa using norm_snd_le v).trans (le_max_right _ _)
  · have hfd : fderiv ℝ (fun q : ℝ × ℝ => q.2) = fun _ => ContinuousLinearMap.snd ℝ ℝ ℝ :=
      funext fun _ => (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.fderiv
    have h0 : iteratedFDeriv ℝ (r + 2) (fun q : ℝ × ℝ => q.2) p = 0 := by
      have h1 : iteratedFDeriv ℝ ((r + 1) + 1) (fun q : ℝ × ℝ => q.2) p =
          (iteratedFDeriv ℝ (r + 1) (fderiv ℝ (fun q : ℝ × ℝ => q.2)) p).uncurryRight := by
        rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply]
        rfl
      rw [h1, hfd, iteratedFDeriv_const_of_ne (by omega : r + 1 ≠ 0)]
      ext v; simp
    rw [h0, norm_zero]; positivity

private lemma transportCoeff_perX_l (ϱ : GevreyBump) (k : Option ℝ) (P : Profile)
    {N lam Bhat : ℝ} {Φ : ℝ × ℝ → ℝ × ℝ} {Z u : ℝ × ℝ → ℝ}
    (hΦ : PerX N Φ) (hZ : PerX N Z) (hu : PerX N u) :
    PerX N (transportCoeff ϱ k P lam Bhat Φ Z u) := fun q => by
  dsimp only [transportCoeff, graphAZ, graphA]
  have hZu : PerX N (fun a => Z a + u a) := fun a => by dsimp only; rw [hZ a, hu a]
  have hv1 := congrArg Prod.fst (graphVel_perX ϱ k P N (lam := lam) hZu q)
  have hv2 := congrArg Prod.fst (graphVel_perX ϱ k P N (lam := lam) hZ q)
  dsimp only [graphVel] at hv1 hv2
  rw [hv1, hv2, hZ q, hu q, hΦ (q.1, q.2 + (Z q + u q)), hΦ (q.1, q.2 + Z q)]

private lemma quadQ_perX_l (ϱ : GevreyBump) (k : Option ℝ) (P : Profile)
    {N lam Bhat : ℝ} {Φ : ℝ × ℝ → ℝ × ℝ} {Z u : ℝ × ℝ → ℝ}
    (hΦ : PerX N Φ) (hZ : PerX N Z) (hu : PerX N u) :
    PerX N (quadQ ϱ k P lam Bhat Φ Z u) := fun q => by
  dsimp only [quadQ]
  have hZu : PerX N (fun a => Z a + u a) := fun a => by dsimp only; rw [hZ a, hu a]
  have hdx_per : ∀ (W : ℝ × ℝ → ℝ), PerX N W → deriv (fun x => W (x, q.2)) (q.1 + 2 * π * N) = deriv (fun x => W (x, q.2)) q.1 :=
    fun W hW => by
      have hfn : (fun x => W (x, q.2)) = fun x => W (x + 2 * π * N, q.2) := funext fun x => (hW (x, q.2)).symm
      have hsh := deriv_comp_add_const (fun x => W (x, q.2)) (2 * π * N) q.1
      rw [← hfn] at hsh; exact hsh.symm
  have hgf_per : ∀ (W : ℝ × ℝ → ℝ), PerX N W → graphF ϱ k P lam Bhat Φ W (q.1 + 2 * π * N, q.2) = graphF ϱ k P lam Bhat Φ W q :=
    fun W hW => by
      dsimp only [graphF, graphRHS, graphC, graphA]
      have hv := graphVel_perX ϱ k P N (lam := lam) hW q
      dsimp only [graphVel] at hv
      rw [hv, hW q, hΦ (q.1, q.2 + W q), hdx_per W hW]
  have hlin_per : linF ϱ k P lam Bhat Φ Z u (q.1 + 2 * π * N, q.2) = linF ϱ k P lam Bhat Φ Z u q := by
    dsimp only [linF]
    have hAZ : PerX N (graphAZ ϱ k P lam Bhat Φ Z) := fun a => by
      dsimp only [graphAZ, graphA]
      have hv1 := congrArg Prod.fst (graphVel_perX ϱ k P N (lam := lam) hZ a)
      dsimp only [graphVel] at hv1
      rw [hv1, hZ a, hΦ (a.1, a.2 + Z a)]
    have hdx_prod := hdx_per (fun a => graphAZ ϱ k P lam Bhat Φ Z a * u a) (fun a => by dsimp only; rw [hAZ a, hu a])
    have hpu : PerX N (fun a => P.p a.2 * u a) := fun a => by dsimp only; rw [hu a]
    have hdxT := dxT_perX ϱ k lam N P hZ hpu q
    have hdiv : divΦ lam Φ (q.1 + 2 * π * N, q.2 + Z (q.1 + 2 * π * N, q.2)) = divΦ lam Φ (q.1, q.2 + Z q) := by
      dsimp only [divΦ]
      have hfn : Φ = fun z => Φ (z + (2 * π * N, (0 : ℝ))) := funext fun z => by
        have hz : z + (2 * π * N, (0 : ℝ)) = (z.1 + 2 * π * N, z.2) := by ext <;> simp
        rw [hz]; exact (hΦ z).symm
      rw [hZ q]
      have hfd := fderiv_comp_add_right (𝕜 := ℝ) (f := Φ) (a := (2 * π * N, (0 : ℝ))) (x := (q.1, q.2 + Z q))
      rw [← hfn] at hfd
      have hfd' : fderiv ℝ Φ (q.1 + 2 * π * N, q.2 + Z q) = fderiv ℝ Φ (q.1, q.2 + Z q) := by
        simpa only [Prod.mk_add_mk, add_zero] using hfd.symm
      rw [hfd']
    rw [hdx_prod, hdxT, hdiv, hu q]
  rw [hgf_per _ hZu, hgf_per _ hZ, hlin_per, transportCoeff_perX_l ϱ k P hΦ hZ hu q, hdx_per u hu]

/-- **Large-`λ` uniform `H^{m-1}` convergence of `transportCoeff` and `quadQ` on `Icc 0 1`**
(`lam ∈ [lam₀, Q^{3000}]`, `|Bhat| ≤ Q^{2000}`): ALL smallness exponents `P_in, d_min` are
100% independent of `Q, N, lv` (via rational fixed-center rescaling `μ = K₀ * N / M` to `Λ = 2`)! -/
theorem transportCoeff_and_quadQ_unif_tendsto_large_lam (ϱ : GevreyBump) {P : Profile} (hP : P.IsStrip)
    {m : ℕ} (hm : 8 ≤ m) {lam₀ : ℝ} (hlam₀ : 0 < lam₀) :
    ∃ P_in d_min : ℝ, 0 < P_in ∧ 0 < d_min ∧
      ∀ {Q : ℝ} {N : ℕ} {k : Option ℝ}
        {lam Bhat : ℝ → ℝ} {lamn Bhatn : ℕ → ℝ → ℝ}
        {Φ : ℝ → ℝ × ℝ → ℝ × ℝ} {Φn : ℕ → ℝ → ℝ × ℝ → ℝ × ℝ}
        {Z : ℝ → ℝ × ℝ → ℝ} {Zn : ℕ → ℝ → ℝ × ℝ → ℝ}
        {u : ℝ → ℝ × ℝ → ℝ},
        2 ≤ Q → 1 ≤ N → KindOK d_min k →
        ContinuousOn lam (Icc (0 : ℝ) 1) →
        (∀ t ∈ Icc (0 : ℝ) 1, HmGraph N P m (u t) (Q ^ (-P_in))) →
        HmContOn N P (m - 1) (Icc (0 : ℝ) 1) u →
        (∀ t ∈ Icc (0 : ℝ) 1,
          lam₀ ≤ lam t ∧ lam t ≤ Q ^ (3000 : ℝ) ∧ |Bhat t| ≤ Q ^ (2000 : ℝ) ∧
          PerX N (Φ t) ∧ FieldCmLe (m + 2) (Φ t) (Q ^ (-P_in)) ∧
          PerX N (Z t) ∧ CmLe P (m + 2) (Z t) (Q ^ (-P_in))) →
        (∀ n, ∀ t ∈ Icc (0 : ℝ) 1,
          lam₀ ≤ lamn n t ∧ lamn n t ≤ Q ^ (3000 : ℝ) ∧ |Bhatn n t| ≤ Q ^ (2000 : ℝ) ∧
          PerX N (Φn n t) ∧ FieldCmLe (m + 2) (Φn n t) (Q ^ (-P_in)) ∧
          PerX N (Zn n t) ∧ CmLe P (m + 2) (Zn n t) (Q ^ (-P_in))) →
        (∀ ε > 0, ∃ n₀, ∀ n ≥ n₀, ∀ t ∈ Icc (0 : ℝ) 1,
          |lamn n t - lam t| ≤ ε ∧ |Bhatn n t - Bhat t| ≤ ε ∧
          FieldCmLe (m + 2) (fun p => Φn n t p - Φ t p) ε ∧
          CmLe P (m + 2) (fun p => Zn n t p - Z t p) ε) →
        (∀ ε > 0, ∃ n₀, ∀ n ≥ n₀, ∀ t ∈ Icc (0 : ℝ) 1,
          HmLe N P (m - 1) (fun p =>
            transportCoeff ϱ k P (lamn n t) (Bhatn n t) (Φn n t) (Zn n t) (u t) p -
            transportCoeff ϱ k P (lam t) (Bhat t) (Φ t) (Z t) (u t) p) ε) ∧
        (∀ ε > 0, ∃ n₀, ∀ n ≥ n₀, ∀ t ∈ Icc (0 : ℝ) 1,
          HmLe N P (m - 1) (fun p =>
            quadQ ϱ k P (lamn n t) (Bhatn n t) (Φn n t) (Zn n t) (u t) p -
            quadQ ϱ k P (lam t) (Bhat t) (Φ t) (Z t) (u t) p) ε) := by
  have hΛ2 : (1 : ℝ) ≤ (2 : ℝ) := by norm_num
  obtain ⟨ε_tc, η_tc, d_tc, hεtc_pos, hηtc_pos, hdtc_pos, hTCC⟩ := transportCoeff_cont_Hm ϱ hP hm hΛ2
  obtain ⟨ε_q, η_q, d_q, hεq_pos, hηq_pos, hdq_pos, hQC⟩ := quadQ_cont_Hm ϱ hP hm hΛ2
  obtain ⟨Pq, Cq, dq, hdq_pos', hQL⟩ := quadratic_large_lam ϱ hP m hm lam₀ hlam₀
  obtain ⟨ε_az, d_az, hεaz_pos, hdaz_pos, hAZd⟩ := graphAZ_diff_x_one ϱ hP m (by omega)
  let M_lam : ℝ := max 1 lam₀⁻¹
  let ε_req : ℝ := min 1 (min (stripExtSmallEps hP) (min ε_az (min (min ε_tc ε_q) (min η_tc η_q))))
  have hεreq_pos : 0 < ε_req := lt_min zero_lt_one (lt_min (stripExtSmallEps_pos hP)
    (lt_min hεaz_pos (lt_min (lt_min hεtc_pos hεq_pos) (lt_min hηtc_pos hηq_pos))))
  let K_c : ℝ := 4 * (2 * M_lam) ^ (m + 2) * (1 / ε_req) + 2
  obtain ⟨M0, hM0⟩ := exists_nat_gt K_c
  have hK_le : K_c ≤ (2 : ℝ) ^ M0 := (hM0.trans (by exact_mod_cast Nat.lt_two_pow_self)).le
  let P_in : ℝ := max Pq (3000 * ((m : ℝ) + 4) + (M0 : ℝ) + 4)
  let d_min : ℝ := max (max d_tc d_q) (max dq d_az)
  have hPin_pos : 0 < P_in := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  have hdmin_pos : 0 < d_min := lt_of_lt_of_le hdtc_pos ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨P_in, d_min, hPin_pos, hdmin_pos, ?_⟩
  intro Q N k lam Bhat lamn Bhatn Φ Φn Z Zn u hQ hN hk hlam_cont hu_gr hu_cont hlim hseq hconv
  have hQ_pos : 0 < Q := by linarith
  have hQ1 : 1 ≤ Q := by linarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
  have hPin_Pq : Pq ≤ P_in := le_max_left _ _
  have hQ_Pin_Pq : Q ^ (-P_in) ≤ Q ^ (-Pq) := Real.rpow_le_rpow_of_exponent_le hQ1 (by linarith)
  have hK_Q : K_c ≤ Q ^ (M0 : ℝ) := by
    rw [Real.rpow_natCast]; exact hK_le.trans (pow_le_pow_left₀ (by norm_num) hQ M0)
  have hk_tc : KindOK d_tc k := by cases k with | none => trivial | some d => exact ((le_max_left _ _).trans (le_max_left _ _)).trans hk
  have hk_q : KindOK d_q k := by cases k with | none => trivial | some d => exact ((le_max_right _ _).trans (le_max_left _ _)).trans hk
  have hk_dq : KindOK dq k := by cases k with | none => trivial | some d => exact ((le_max_left _ _).trans (le_max_right _ _)).trans hk
  have hk_az : KindOK d_az k := by cases k with | none => trivial | some d => exact ((le_max_right _ _).trans (le_max_right _ _)).trans hk
  -- Key scaling bound: for any `c ∈ [lam₀, 2 * Q^{3000}]`, `(max 1 c)^{m+2} * Q^{-P_in} ≤ ε_req`
  -- and for rational rescale `(K₀, M, μ)` of `lam t₀`, `s_m(μ, K₀) * Q^{-P_in} ≤ ε_req`!
  have hscale_cm : ∀ c : ℝ, 0 < c → c ≤ 2 * Q ^ (3000 : ℝ) →
      (max 1 c) ^ (m + 2) * Q ^ (-P_in) ≤ ε_req := fun c hc_pos hc_hi => by
    have hmax_le : max 1 c ≤ 2 * Q ^ (3000 : ℝ) :=
      max_le (by have := Real.one_le_rpow hQ1 (show (0 : ℝ) ≤ 3000 by norm_num); linarith) hc_hi
    have hpow : (max 1 c) ^ (m + 2) ≤ (2 : ℝ) ^ (m + 2) * Q ^ (3000 * ((m : ℝ) + 2)) := by
      calc (max 1 c) ^ (m + 2) ≤ (2 * Q ^ (3000 : ℝ)) ^ (m + 2) := pow_le_pow_left₀ (by positivity) hmax_le _
        _ = (2 : ℝ) ^ (m + 2) * (Q ^ (3000 : ℝ)) ^ (m + 2) := mul_pow _ _ _
        _ = (2 : ℝ) ^ (m + 2) * Q ^ (3000 * ((m : ℝ) + 2)) := by
            rw [← Real.rpow_natCast (Q ^ (3000 : ℝ)) (m + 2), ← Real.rpow_mul hQ_pos.le]; push_cast; ring_nf
    have h2m_le : (2 : ℝ) ^ (m + 2) * (1 / ε_req) ≤ K_c := by
      have h1 : (2 : ℝ) ^ (m + 2) ≤ (2 * M_lam) ^ (m + 2) :=
        pow_le_pow_left₀ (by positivity) (by have : (1 : ℝ) ≤ M_lam := le_max_left _ _; linarith) _
      have h2 : (2 : ℝ) ^ (m + 2) * (1 / ε_req) ≤ (2 * M_lam) ^ (m + 2) * (1 / ε_req) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
      dsimp only [K_c]
      have hnn : 0 ≤ (2 * M_lam) ^ (m + 2) * (1 / ε_req) := by positivity
      linarith
    have hmul : (max 1 c) ^ (m + 2) * (1 / ε_req) ≤ Q ^ P_in := by
      calc (max 1 c) ^ (m + 2) * (1 / ε_req)
          ≤ ((2 : ℝ) ^ (m + 2) * (1 / ε_req)) * Q ^ (3000 * ((m : ℝ) + 2)) := by
            have := mul_le_mul_of_nonneg_right hpow (by positivity : 0 ≤ 1 / ε_req); linarith
        _ ≤ Q ^ (M0 : ℝ) * Q ^ (3000 * ((m : ℝ) + 2)) :=
            mul_le_mul_of_nonneg_right (h2m_le.trans hK_Q) (by positivity)
        _ = Q ^ ((M0 : ℝ) + 3000 * ((m : ℝ) + 2)) := (Real.rpow_add hQ_pos _ _).symm
        _ ≤ Q ^ P_in := Real.rpow_le_rpow_of_exponent_le hQ1
            ((show (M0 : ℝ) + 3000 * ((m : ℝ) + 2) ≤ 3000 * ((m : ℝ) + 4) + (M0 : ℝ) + 4 by linarith).trans (le_max_right _ _))
    rw [Real.rpow_neg hQ_pos.le, ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos hQ_pos _)]
    have h1 := mul_le_mul_of_nonneg_left hmul hεreq_pos.le
    rw [show ε_req * ((max 1 c) ^ (m + 2) * (1 / ε_req)) = (max 1 c) ^ (m + 2) by field_simp [hεreq_pos.ne']] at h1
    linarith
  have hscale_sm : ∀ (K₀ : ℕ) (μ : ℝ), lam₀ ≤ μ → μ ≤ (3 / 2) * Q ^ (3000 : ℝ) →
      (K₀ : ℝ) ≤ 2 * Q ^ (3000 : ℝ) + 2 →
      √(K₀ : ℝ) * max (μ ^ m / √μ) (1 / √μ) * Q ^ (-P_in) ≤ ε_req := fun K₀ μ hμ_lo hμ_hi hK₀_le => by
    have hμ_pos : 0 < μ := lt_of_lt_of_le hlam₀ hμ_lo
    have hK4 : (K₀ : ℝ) ≤ 4 * Q ^ (3000 : ℝ) := by
      have : 1 ≤ Q ^ (3000 : ℝ) := Real.one_le_rpow hQ1 (by norm_num); linarith
    have hsqrtK : √(K₀ : ℝ) ≤ 2 * Q ^ (1500 : ℝ) := by
      have hsq : (K₀ : ℝ) ≤ (2 * Q ^ (1500 : ℝ)) ^ 2 := by
        have h2 : (2 * Q ^ (1500 : ℝ)) ^ 2 = 4 * Q ^ (3000 : ℝ) := by
          rw [mul_pow, ← Real.rpow_natCast (Q ^ (1500 : ℝ)) 2, ← Real.rpow_mul hQ_pos.le]
          norm_num
        rw [h2]; exact hK4
      have h3 := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (by positivity : 0 ≤ 2 * Q ^ (1500 : ℝ))] at h3
    have hinv_sqrt : 1 / √μ ≤ M_lam := by
      rcases le_total μ 1 with h | h
      · have hsq : μ ≤ √μ := by simpa [Real.sqrt_sq hμ_pos.le] using Real.sqrt_le_sqrt (show μ ^ 2 ≤ μ by nlinarith)
        calc 1 / √μ ≤ 1 / μ := div_le_div_of_nonneg_left zero_le_one hμ_pos hsq
          _ = μ⁻¹ := one_div μ
          _ ≤ lam₀⁻¹ := inv_anti₀ hlam₀ hμ_lo
          _ ≤ M_lam := le_max_right _ _
      · exact (div_le_one_of_le₀ (by simpa using Real.sqrt_le_sqrt h) (Real.sqrt_nonneg _)).trans (le_max_left _ _)
    have hμ_pow : μ ^ m ≤ 2 ^ m * Q ^ (3000 * (m : ℝ)) := by
      have hμ2 : μ ≤ 2 * Q ^ (3000 : ℝ) := by linarith [Real.rpow_pos_of_pos hQ_pos (3000 : ℝ)]
      calc μ ^ m ≤ (2 * Q ^ (3000 : ℝ)) ^ m := pow_le_pow_left₀ hμ_pos.le hμ2 m
        _ = 2 ^ m * (Q ^ (3000 : ℝ)) ^ m := mul_pow _ _ _
        _ = 2 ^ m * Q ^ (3000 * (m : ℝ)) := by
            rw [← Real.rpow_natCast (Q ^ (3000 : ℝ)) m, ← Real.rpow_mul hQ_pos.le]
    have hmax_le : max (μ ^ m / √μ) (1 / √μ) ≤ M_lam * 2 ^ m * Q ^ (3000 * (m : ℝ)) := by
      refine max_le ?_ ?_
      · rw [div_eq_mul_inv, show μ ^ m * (√μ)⁻¹ = (1 / √μ) * μ ^ m by ring]
        calc (1 / √μ) * μ ^ m ≤ M_lam * (2 ^ m * Q ^ (3000 * (m : ℝ))) :=
              mul_le_mul hinv_sqrt hμ_pow (pow_nonneg hμ_pos.le m) (by positivity)
          _ = M_lam * 2 ^ m * Q ^ (3000 * (m : ℝ)) := by ring
      · exact hinv_sqrt.trans (by
          have h1 : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
          have h2 : (1 : ℝ) ≤ Q ^ (3000 * (m : ℝ)) := Real.one_le_rpow hQ1 (by positivity)
          have h3 : (1 : ℝ) ≤ 2 ^ m * Q ^ (3000 * (m : ℝ)) := one_le_mul_of_one_le_of_one_le h1 h2
          calc M_lam = M_lam * 1 := (mul_one _).symm
            _ ≤ M_lam * (2 ^ m * Q ^ (3000 * (m : ℝ))) := mul_le_mul_of_nonneg_left h3 (by positivity)
            _ = M_lam * 2 ^ m * Q ^ (3000 * (m : ℝ)) := by ring)
    have hprod_le : √(K₀ : ℝ) * max (μ ^ m / √μ) (1 / √μ) ≤
        (2 * M_lam * 2 ^ m) * Q ^ (1500 + 3000 * (m : ℝ)) := by
      calc √(K₀ : ℝ) * max (μ ^ m / √μ) (1 / √μ)
          ≤ (2 * Q ^ (1500 : ℝ)) * (M_lam * 2 ^ m * Q ^ (3000 * (m : ℝ))) :=
            mul_le_mul hsqrtK hmax_le (le_trans (by positivity) (le_max_right _ _)) (by positivity)
        _ = (2 * M_lam * 2 ^ m) * (Q ^ (1500 : ℝ) * Q ^ (3000 * (m : ℝ))) := by ring
        _ = (2 * M_lam * 2 ^ m) * Q ^ (1500 + 3000 * (m : ℝ)) := by rw [← Real.rpow_add hQ_pos]
    have hc_le : 2 * M_lam * 2 ^ m * (1 / ε_req) ≤ K_c := by
      have hM1 : (1 : ℝ) ≤ M_lam := le_max_left _ _
      have h1 : 2 * M_lam * 2 ^ m ≤ 4 * (2 * M_lam) ^ (m + 2) := by
        rw [mul_pow]
        have h2 : (2 : ℝ) ^ (m + 2) = 4 * (2 : ℝ) ^ m := by ring
        have h3 : M_lam ≤ M_lam ^ (m + 2) := le_self_pow₀ hM1 (by omega)
        rw [h2]; nlinarith [pow_nonneg (show (0 : ℝ) ≤ 2 by norm_num) m]
      dsimp only [K_c]; nlinarith [div_pos zero_lt_one hεreq_pos]
    have hmul : √(K₀ : ℝ) * max (μ ^ m / √μ) (1 / √μ) * (1 / ε_req) ≤ Q ^ P_in := by
      calc √(K₀ : ℝ) * max (μ ^ m / √μ) (1 / √μ) * (1 / ε_req)
          ≤ (2 * M_lam * 2 ^ m * (1 / ε_req)) * Q ^ (1500 + 3000 * (m : ℝ)) := by
            have := mul_le_mul_of_nonneg_right hprod_le (by positivity : 0 ≤ 1 / ε_req); linarith
        _ ≤ Q ^ (M0 : ℝ) * Q ^ (1500 + 3000 * (m : ℝ)) :=
            mul_le_mul_of_nonneg_right (hc_le.trans hK_Q) (by positivity)
        _ = Q ^ ((M0 : ℝ) + (1500 + 3000 * (m : ℝ))) := (Real.rpow_add hQ_pos _ _).symm
        _ ≤ Q ^ P_in := Real.rpow_le_rpow_of_exponent_le hQ1
            ((show (M0 : ℝ) + (1500 + 3000 * (m : ℝ)) ≤ 3000 * ((m : ℝ) + 4) + (M0 : ℝ) + 4 by linarith).trans (le_max_right _ _))
    rw [Real.rpow_neg hQ_pos.le, ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos hQ_pos _)]
    have h1 := mul_le_mul_of_nonneg_left hmul hεreq_pos.le
    rw [show ε_req * (√(K₀ : ℝ) * max (μ ^ m / √μ) (1 / √μ) * (1 / ε_req)) =
      √(K₀ : ℝ) * max (μ ^ m / √μ) (1 / √μ) by field_simp [hεreq_pos.ne']] at h1
    linarith
  -- Helper: local compact finite-cover convergence on `Icc 0 1`!
  have hcover : ∀ (E : ℕ → ℝ → (ℝ × ℝ → ℝ) → ℝ × ℝ → ℝ) (M_lip : ℝ), 0 ≤ M_lip →
      (∀ t₀ ∈ Icc (0 : ℝ) 1, ∀ ε > 0, ∃ δ > 0, ∃ n₀ : ℕ,
        ∀ n ≥ n₀, ∀ t ∈ Icc (0 : ℝ) 1, |t - t₀| < δ → HmLe N P (m - 1) (E n t (u t₀)) ε) →
      (∀ n, ∀ t ∈ Icc (0 : ℝ) 1, ∀ t₀ ∈ Icc (0 : ℝ) 1, ∀ ζ ≥ 0,
        HmLe N P (m - 1) (fun p => u t p - u t₀ p) ζ →
        HmLe N P (m - 1) (fun p => E n t (u t) p - E n t (u t₀) p) (M_lip * ζ)) →
      ∀ ε > 0, ∃ n₀, ∀ n ≥ n₀, ∀ t ∈ Icc (0 : ℝ) 1, HmLe N P (m - 1) (E n t (u t)) ε := by
    intro E M_lip hMlip hloc hlip ε hε
    let ζ : ℝ := ε / (2 * (M_lip + 1))
    have hζ_pos : 0 < ζ := by positivity
    have hex : ∀ t₀ : Icc (0 : ℝ) 1, ∃ δ > 0, ∃ n₀ : ℕ,
        (∀ t ∈ Icc (0 : ℝ) 1, |t - t₀.1| < δ → HmLe N P (m - 1) (fun p => u t p - u t₀.1 p) ζ) ∧
        (∀ n ≥ n₀, ∀ t ∈ Icc (0 : ℝ) 1, |t - t₀.1| < δ → HmLe N P (m - 1) (E n t (u t₀.1)) (ε / 2)) := by
      intro t₀
      obtain ⟨δ₁, hδ₁, h1⟩ := hu_cont t₀.1 t₀.2 ζ hζ_pos
      obtain ⟨δ₂, hδ₂, n₀, h2⟩ := hloc t₀.1 t₀.2 (ε / 2) (by positivity)
      exact ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, n₀,
        fun t ht hd => h1 t ht (hd.trans_le (min_le_left _ _)),
        fun n hn t ht hd => h2 n hn t ht (hd.trans_le (min_le_right _ _))⟩
    choose δ_of hδ_pos n_of hu_c hE_c using hex
    obtain ⟨F, hF_cov⟩ := isCompact_Icc.elim_finite_subcover
      (fun t₀ : Icc (0 : ℝ) 1 => Metric.ball (t₀ : ℝ) (δ_of t₀))
      (fun _ => Metric.isOpen_ball)
      (fun t ht => mem_iUnion.2 ⟨⟨t, ht⟩, Metric.mem_ball_self (hδ_pos ⟨t, ht⟩)⟩)
    refine ⟨F.sup n_of, fun n hn t ht => ?_⟩
    have hmem := hF_cov ht
    simp only [mem_iUnion] at hmem
    obtain ⟨t₀, ht₀F, hball⟩ := hmem
    have hdist : |t - t₀.1| < δ_of t₀ := by simpa only [Metric.mem_ball, Real.dist_eq] using hball
    have hA := hE_c t₀ n ((Finset.le_sup ht₀F).trans hn) t ht hdist
    have hB0 := hlip n t ht t₀.1 t₀.2 ζ hζ_pos.le (hu_c t₀ t ht hdist)
    have hB : HmLe N P (m - 1) (fun p => E n t (u t) p - E n t (u t₀.1) p) (ε / 2) :=
      hmLe_mono_C' hP (by positivity) (by
        dsimp only [ζ]
        have h1 : M_lip ≤ M_lip + 1 := by linarith
        have h2 : M_lip / (2 * (M_lip + 1)) ≤ 1 / 2 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
        calc M_lip * (ε / (2 * (M_lip + 1))) = (M_lip / (2 * (M_lip + 1))) * ε := by ring
          _ ≤ (1 / 2) * ε := mul_le_mul_of_nonneg_right h2 hε.le
          _ = ε / 2 := by ring) hB0
    have hsum := hmLe_add' hN_pos hP (by positivity) (by positivity) hA hB
    refine hmLe_mono_C' hP (by positivity) (by linarith)
      (hmLe_congr_E' hN_pos hP (fun p _ => by ring) hsum)
  constructor
  · -- Part 1: `transportCoeff`!
    refine hcover
      (fun n t f p =>
        transportCoeff ϱ k P (lamn n t) (Bhatn n t) (Φn n t) (Zn n t) f p -
        transportCoeff ϱ k P (lam t) (Bhat t) (Φ t) (Z t) f p)
      (2 * Q ^ Cq) (by positivity) ?_ ?_
    · -- Local fixed-`t₀` convergence via rational center `μ = K₀ * N / M`!
      intro t₀ ht₀ ε hε
      obtain ⟨hlo0, hhi0, _, _, _, _, _⟩ := hlim t₀ ht₀
      have hlam0_pos : 0 < lam t₀ := lt_of_lt_of_le hlam₀ hlo0
      obtain ⟨K₀, M, μ, hK₀_1, hM_2, hμ_pos, hlam_le_μ, hμ_le, hdiv_ge, hdiv_le, hMeq, hK₀_le⟩ :=
        rational_rescale_params hN hlam0_pos
      have hM_ge1 : 1 ≤ M := by omega
      have hμ_lo : lam₀ ≤ μ := hlo0.trans hlam_le_μ
      have hμ_hi : μ ≤ (3 / 2) * Q ^ (3000 : ℝ) := hμ_le.trans (mul_le_mul_of_nonneg_left hhi0 (by norm_num))
      have hK₀_Q : (K₀ : ℝ) ≤ 2 * Q ^ (3000 : ℝ) + 2 := hK₀_le.trans (by linarith)
      have hper_sc : ∀ {α : Type} {g : ℝ × ℝ → α}, PerX (N : ℝ) g → PerX (M : ℝ) (fun p => g (μ * p.1, p.2)) :=
        fun {α g} hg p => by
          dsimp only
          have harg : μ * (p.1 + 2 * π * (M : ℝ)) = μ * p.1 + ((K₀ : ℤ) : ℝ) * (2 * π * (N : ℝ)) := by
            rw [hMeq]; push_cast; field_simp [hμ_pos.ne']
          rw [harg]
          exact (show Function.Periodic (fun x => g (x, p.2)) (2 * π * (N : ℝ)) from fun x => hg (x, p.2)).int_mul K₀ (μ * p.1)
      set s_m : ℝ := √(K₀ : ℝ) * max (μ ^ m / √μ) (1 / √μ)
      set r_m1 : ℝ := (√(K₀ : ℝ))⁻¹ * max (√μ) (√μ / μ ^ (m - 1))
      have hrm1_pos : 0 < r_m1 := mul_pos (inv_pos.2 (Real.sqrt_pos.2 (by exact_mod_cast (by omega : 0 < K₀))))
        (lt_of_lt_of_le (Real.sqrt_pos.2 hμ_pos) (le_max_left _ _))
      let uμ : ℝ × ℝ → ℝ := fun p => u t₀ (μ * p.1, p.2)
      have huμ_gr : HmGraph M P m uμ η_tc := by
        have hup := hmLeJ_rescale_up hP hN_pos hμ_pos hK₀_1 (hu_gr t₀ ht₀).per (hu_gr t₀ ht₀).bound
        rw [← hMeq] at hup
        exact ⟨hper_sc (hu_gr t₀ ht₀).per,
          (hu_gr t₀ ht₀).c1.comp ((contDiff_const.mul contDiff_fst).prodMk contDiff_snd).contDiffOn fun _ h => ⟨trivial, h.2⟩,
          hmLe_mono_C' hP (by positivity)
            ((hscale_sm K₀ μ hμ_lo hμ_hi hK₀_Q).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
              ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))) hup⟩
      obtain ⟨δ_tc, hδtc_pos, hTC⟩ := hTCC hM_ge1 hk_tc huμ_gr (show 0 < ε / (2 * μ * r_m1) by positivity)
      -- Continuity of `lam` at `t₀`: `|lam t - lam t₀| < lam t₀ / 12`!
      obtain ⟨δ_l, hδl_pos, hδl⟩ := Metric.continuousOn_iff.1 hlam_cont t₀ ht₀ (lam t₀ / 12) (by positivity)
      -- Convergence tolerance `η_c`:
      let S_μ : ℝ := (max 1 μ) ^ (m + 2)
      have hSμ_pos : 0 < S_μ := by dsimp only [S_μ]; positivity
      let M_B : ℝ := Q ^ (3000 : ℝ) + Q ^ (2000 : ℝ) + 1
      let η_c : ℝ := min (min (lam t₀ / 12) (μ * δ_tc))
        (min (δ_tc / S_μ) (ε / (2 * M_B * (Q ^ (-P_in) + 1))))
      have hηc_pos : 0 < η_c := lt_min (lt_min (by positivity) (by positivity)) (lt_min (by positivity) (by positivity))
      obtain ⟨n₀, hn₀⟩ := hconv η_c hηc_pos
      refine ⟨δ_l, hδl_pos, n₀, fun n hn t ht hdt => ?_⟩
      obtain ⟨hlo, hhi, hBh, hΦp, hΦc, hZp, hZc⟩ := hlim t ht
      obtain ⟨hlon, hhin, hBhn, hΦpn, hΦcn, hZpn, hZcn⟩ := hseq n t ht
      obtain ⟨hld, hBhd, hΦd, hZd⟩ := hn₀ n hn t ht
      have hlam_t_close : |lam t - lam t₀| < lam t₀ / 12 := by
        have := hδl t ht (by rwa [Real.dist_eq]); rwa [Real.dist_eq] at this
      have hlam_n_close : |lamn n t - lam t| ≤ lam t₀ / 12 := hld.trans ((min_le_left _ _).trans (min_le_left _ _))
      have hlm_lo : (2 : ℝ)⁻¹ ≤ lam t / μ := by
        have h1 : (11 / 12) * lam t₀ ≤ lam t := by linarith [(abs_lt.1 hlam_t_close).1]
        rw [inv_eq_one_div, div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) hμ_pos]; linarith
      have hlm_hi : lam t / μ ≤ 2 := by
        have h1 : lam t ≤ (13 / 12) * lam t₀ := by linarith [(abs_lt.1 hlam_t_close).2]
        rw [div_le_iff₀ hμ_pos]; linarith
      have hlmn_lo : (2 : ℝ)⁻¹ ≤ lamn n t / μ := by
        have h1 : (10 / 12) * lam t₀ ≤ lamn n t := by linarith [(abs_lt.1 hlam_t_close).1, (abs_le.1 hlam_n_close).1]
        rw [inv_eq_one_div, div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) hμ_pos]; linarith
      have hlmn_hi : lamn n t / μ ≤ 2 := by
        have h1 : lamn n t ≤ (14 / 12) * lam t₀ := by linarith [(abs_lt.1 hlam_t_close).2, (abs_le.1 hlam_n_close).2]
        rw [div_le_iff₀ hμ_pos]; linarith
      have hμ_2Q : μ ≤ 2 * Q ^ (3000 : ℝ) := hμ_hi.trans (by linarith [Real.rpow_pos_of_pos hQ_pos (3000 : ℝ)])
      have hsc_ε : S_μ * Q ^ (-P_in) ≤ ε_req := hscale_cm μ hμ_pos hμ_2Q
      have hsc_Φ : ∀ {G : ℝ × ℝ → ℝ × ℝ}, FieldCmLe (m + 2) G (Q ^ (-P_in)) →
          FieldCmLe (m + 2) (fun p => G (μ * p.1, p.2)) 2 := fun hG => by
        have h1 := fieldCmLe_scaleX μ hG
        rw [abs_of_pos hμ_pos] at h1
        exact ⟨h1.1, fun r hr z => (h1.2 r hr z).trans (hsc_ε.trans ((min_le_left _ _).trans (by norm_num)))⟩
      have hsc_Z : ∀ {G : ℝ × ℝ → ℝ}, CmLe P (m + 2) G (Q ^ (-P_in)) →
          CmLe P (m + 2) (fun p => G (μ * p.1, p.2)) ε_tc := fun hG => by
        have h1 := cmLe_scaleX hP (c := μ) hG
        rw [abs_of_pos hμ_pos] at h1
        exact cmLe_mono_C (hsc_ε.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
          ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))))) h1
      have hΦd_μ : FieldCmLe (m + 2) (fun p => Φn n t (μ * p.1, p.2) - Φ t (μ * p.1, p.2)) δ_tc := by
        have h1 := fieldCmLe_scaleX μ hΦd
        rw [abs_of_pos hμ_pos] at h1
        refine ⟨h1.1, fun r hr z => (h1.2 r hr z).trans ?_⟩
        have hle : η_c ≤ δ_tc / S_μ := (min_le_right _ _).trans (min_le_left _ _)
        have h2 := (le_div_iff₀ hSμ_pos).1 hle
        dsimp only [S_μ] at h2 ⊢; linarith
      have hZd_μ : CmLe P (m + 2) (fun p => Zn n t (μ * p.1, p.2) - Z t (μ * p.1, p.2)) δ_tc := by
        have h1 := cmLe_scaleX hP (c := μ) hZd
        rw [abs_of_pos hμ_pos] at h1
        refine cmLe_mono_C ?_ h1
        have hle : η_c ≤ δ_tc / S_μ := (min_le_right _ _).trans (min_le_left _ _)
        have h2 := (le_div_iff₀ hSμ_pos).1 hle
        dsimp only [S_μ] at h2 ⊢; linarith
      have hld_μ : |lamn n t / μ - lam t / μ| ≤ δ_tc := by
        rw [← sub_div, abs_div, abs_of_pos hμ_pos, div_le_iff₀ hμ_pos]
        have hle := hld.trans ((min_le_left _ _).trans (min_le_right _ _)); linarith
      have htc_μ := hTC (Bhat₁ := 0) (Bhat₂ := 0) hlmn_lo hlmn_hi hlm_lo hlm_hi (by norm_num) (by norm_num)
        (hper_sc hΦpn) (hper_sc hΦp) (hsc_Φ hΦcn) (hsc_Φ hΦc)
        (hper_sc hZpn) (hper_sc hZp) (hsc_Z hZcn) (hsc_Z hZc)
        hld_μ (by simpa using hδtc_pos.le) hΦd_μ hZd_μ
      have hper_b : ∀ {α : Type} {g : ℝ × ℝ → α}, PerX (N : ℝ) g → PerX ((N : ℝ) / μ) (fun p => g (μ * p.1, p.2)) :=
        fun {α g} hg p => by
          dsimp only; rw [show μ * (p.1 + 2 * π * ((N : ℝ) / μ)) = μ * p.1 + 2 * π * (N : ℝ) by field_simp [hμ_pos.ne']]
          exact hg (μ * p.1, p.2)
      have htc_diff_per : PerX ((N : ℝ) / μ) (fun a =>
          transportCoeff ϱ k P (lamn n t / μ) 0 (fun p => Φn n t (μ * p.1, p.2)) (fun p => Zn n t (μ * p.1, p.2)) uμ a -
          transportCoeff ϱ k P (lam t / μ) 0 (fun p => Φ t (μ * p.1, p.2)) (fun p => Z t (μ * p.1, p.2)) uμ a) := fun a => by
        dsimp only
        rw [transportCoeff_perX_l ϱ k P (hper_b hΦpn) (hper_b hZpn) (hper_b (hu_gr t₀ ht₀).per) a,
          transportCoeff_perX_l ϱ k P (hper_b hΦp) (hper_b hZp) (hper_b (hu_gr t₀ ht₀).per) a]
      rw [hMeq] at htc_μ
      have hdown := hmLeJ_rescale_down hP hN_pos hμ_pos hK₀_1 htc_diff_per htc_μ
      have hpart1 : HmLe N P (m - 1) (fun p => μ * (
          transportCoeff ϱ k P (lamn n t / μ) 0 (fun q => Φn n t (μ * q.1, q.2)) (fun q => Zn n t (μ * q.1, q.2)) uμ (p.1 / μ, p.2) -
          transportCoeff ϱ k P (lam t / μ) 0 (fun q => Φ t (μ * q.1, q.2)) (fun q => Z t (μ * q.1, q.2)) uμ (p.1 / μ, p.2))) (ε / 2) := by
        have hsm := Nonlinear.HmLe_smul μ hdown
        rw [abs_of_pos hμ_pos] at hsm
        refine hmLe_mono_C' hP (by positivity) ?_ hsm
        dsimp only [r_m1] at hrm1_pos ⊢
        have heq : μ * (((√(K₀ : ℝ))⁻¹ * max (√μ) (√μ / μ ^ (m - 1))) * (ε / (2 * μ * ((√(K₀ : ℝ))⁻¹ * max (√μ) (√μ / μ ^ (m - 1)))))) = ε / 2 := by
          field_simp [hμ_pos.ne', hrm1_pos.ne']
        linarith
      have hpart2 : HmLe N P (m - 1) (fun p => (lamn n t * Bhatn n t - lam t * Bhat t) * u t₀ p) (ε / 2) := by
        have hcoef : |lamn n t * Bhatn n t - lam t * Bhat t| ≤ M_B * η_c := by
          have hsp : lamn n t * Bhatn n t - lam t * Bhat t =
              lamn n t * (Bhatn n t - Bhat t) + (lamn n t - lam t) * Bhat t := by ring
          rw [hsp]
          calc |lamn n t * (Bhatn n t - Bhat t) + (lamn n t - lam t) * Bhat t|
              ≤ |lamn n t| * |Bhatn n t - Bhat t| + |lamn n t - lam t| * |Bhat t| :=
                (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul])
            _ ≤ Q ^ (3000 : ℝ) * η_c + η_c * Q ^ (2000 : ℝ) := by
                rw [abs_of_pos (lt_of_lt_of_le hlam₀ hlon)]
                exact add_le_add (mul_le_mul hhin hBhd (abs_nonneg _) (by positivity))
                  (mul_le_mul hld hBh (abs_nonneg _) hηc_pos.le)
            _ ≤ M_B * η_c := by
                have h1 : Q ^ (3000 : ℝ) + Q ^ (2000 : ℝ) ≤ M_B := by dsimp only [M_B]; linarith
                calc Q ^ (3000 : ℝ) * η_c + η_c * Q ^ (2000 : ℝ)
                    = (Q ^ (3000 : ℝ) + Q ^ (2000 : ℝ)) * η_c := by ring
                  _ ≤ M_B * η_c := mul_le_mul_of_nonneg_right h1 hηc_pos.le
        have hsm := Nonlinear.HmLe_smul (lamn n t * Bhatn n t - lam t * Bhat t)
          (Nonlinear.HmLe_mono_m (Nat.sub_le m 1) (hu_gr t₀ ht₀).bound)
        refine hmLe_mono_C' hP (by positivity) ?_ hsm
        have hle : η_c ≤ ε / (2 * M_B * (Q ^ (-P_in) + 1)) := (min_le_right _ _).trans (min_le_right _ _)
        have hMB_pos : 0 < M_B := by dsimp only [M_B]; positivity
        have hQnn : 0 ≤ Q ^ (-P_in) := by positivity
        have hstep1 : |lamn n t * Bhatn n t - lam t * Bhat t| * Q ^ (-P_in) ≤ (M_B * η_c) * (Q ^ (-P_in) + 1) :=
          mul_le_mul hcoef (by linarith) hQnn (by positivity)
        have hstep2 : (M_B * η_c) * (Q ^ (-P_in) + 1) ≤ (M_B * (ε / (2 * M_B * (Q ^ (-P_in) + 1)))) * (Q ^ (-P_in) + 1) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle hMB_pos.le) (by positivity)
        have hstep3 : (M_B * (ε / (2 * M_B * (Q ^ (-P_in) + 1)))) * (Q ^ (-P_in) + 1) = ε / 2 := by
          field_simp [hMB_pos.ne', (show (0 : ℝ) < Q ^ (-P_in) + 1 by positivity).ne']
        linarith
      have hsum := hmLe_add' hN_pos hP (by positivity) (by positivity) hpart1 hpart2
      refine hmLe_mono_C' hP (by positivity) (by linarith) (hmLe_congr_E' hN_pos hP (fun p _ => ?_) hsum)
      rw [transportCoeff_scaleX_mu ϱ k P (lt_of_lt_of_le hlam₀ hlon).ne' hμ_pos.ne' (Bhatn n t) (Φn n t) (Zn n t) (u t₀) p,
        transportCoeff_scaleX_mu ϱ k P (lt_of_lt_of_le hlam₀ hlo).ne' hμ_pos.ne' (Bhat t) (Φ t) (Z t) (u t₀) p]
      dsimp only [uμ]; ring
    · -- Uniform `u`-Lipschitz from `quadratic_large_lam`!
      intro n t ht t₀ ht₀ ζ hζ hdiff
      obtain ⟨hlo, hhi, hBh, hΦp, hΦc, hZp, hZc⟩ := hlim t ht
      obtain ⟨hlon, hhin, hBhn, hΦpn, hΦcn, hZpn, hZcn⟩ := hseq n t ht
      have hΦc' : FieldCmLe (m + 2) (Φ t) (Q ^ (-Pq)) := ⟨hΦc.1, fun r hr z => (hΦc.2 r hr z).trans hQ_Pin_Pq⟩
      have hΦcn' : FieldCmLe (m + 2) (Φn n t) (Q ^ (-Pq)) := ⟨hΦcn.1, fun r hr z => (hΦcn.2 r hr z).trans hQ_Pin_Pq⟩
      have h1 := (hQL Q N (lamn n t) (Bhatn n t) k (Φn n t) (Zn n t) hQ hN hlon hhin hBhn hk_dq
        hΦpn hΦcn' hZpn (cmLe_mono_C hQ_Pin_Pq hZcn)).2 (u t) (u t₀) (Q ^ (-P_in)) ζ
        (by positivity) hQ_Pin_Pq hζ (hu_gr t ht) (hu_gr t₀ ht₀) hdiff
      have h2 := (hQL Q N (lam t) (Bhat t) k (Φ t) (Z t) hQ hN hlo hhi hBh hk_dq
        hΦp hΦc' hZp (cmLe_mono_C hQ_Pin_Pq hZc)).2 (u t) (u t₀) (Q ^ (-P_in)) ζ
        (by positivity) hQ_Pin_Pq hζ (hu_gr t ht) (hu_gr t₀ ht₀) hdiff
      exact hmLe_mono_C' hP (by positivity) (by ring_nf; exact le_rfl)
        (hmLe_congr_E' hN_pos hP (fun p _ => by ring)
          (hmLe_sub' hN_pos hP (by positivity) (by positivity) h1.1 h2.1))
  · -- Part 2: `quadQ`!
    refine hcover
      (fun n t f p =>
        quadQ ϱ k P (lamn n t) (Bhatn n t) (Φn n t) (Zn n t) f p -
        quadQ ϱ k P (lam t) (Bhat t) (Φ t) (Z t) f p)
      (2 * Q ^ Cq * Q ^ (-P_in)) (by positivity) ?_ ?_
    · intro t₀ ht₀ ε hε
      obtain ⟨hlo0, hhi0, _, _, _, _, _⟩ := hlim t₀ ht₀
      have hlam0_pos : 0 < lam t₀ := lt_of_lt_of_le hlam₀ hlo0
      obtain ⟨K₀, M, μ, hK₀_1, hM_2, hμ_pos, hlam_le_μ, hμ_le, hdiv_ge, hdiv_le, hMeq, hK₀_le⟩ :=
        rational_rescale_params hN hlam0_pos
      have hM_ge1 : 1 ≤ M := by omega
      have hμ_lo : lam₀ ≤ μ := hlo0.trans hlam_le_μ
      have hμ_hi : μ ≤ (3 / 2) * Q ^ (3000 : ℝ) := hμ_le.trans (mul_le_mul_of_nonneg_left hhi0 (by norm_num))
      have hK₀_Q : (K₀ : ℝ) ≤ 2 * Q ^ (3000 : ℝ) + 2 := hK₀_le.trans (by linarith)
      have hper_sc : ∀ {α : Type} {g : ℝ × ℝ → α}, PerX (N : ℝ) g → PerX (M : ℝ) (fun p => g (μ * p.1, p.2)) :=
        fun {α g} hg p => by
          dsimp only
          have harg : μ * (p.1 + 2 * π * (M : ℝ)) = μ * p.1 + ((K₀ : ℤ) : ℝ) * (2 * π * (N : ℝ)) := by
            rw [hMeq]; push_cast; field_simp [hμ_pos.ne']
          rw [harg]
          exact (show Function.Periodic (fun x => g (x, p.2)) (2 * π * (N : ℝ)) from fun x => hg (x, p.2)).int_mul K₀ (μ * p.1)
      set r_m1 : ℝ := (√(K₀ : ℝ))⁻¹ * max (√μ) (√μ / μ ^ (m - 1))
      have hrm1_pos : 0 < r_m1 := mul_pos (inv_pos.2 (Real.sqrt_pos.2 (by exact_mod_cast (by omega : 0 < K₀))))
        (lt_of_lt_of_le (Real.sqrt_pos.2 hμ_pos) (le_max_left _ _))
      let uμ : ℝ × ℝ → ℝ := fun p => u t₀ (μ * p.1, p.2)
      have huμ_gr : HmGraph M P m uμ η_q := by
        have hup := hmLeJ_rescale_up hP hN_pos hμ_pos hK₀_1 (hu_gr t₀ ht₀).per (hu_gr t₀ ht₀).bound
        rw [← hMeq] at hup
        exact ⟨hper_sc (hu_gr t₀ ht₀).per,
          (hu_gr t₀ ht₀).c1.comp ((contDiff_const.mul contDiff_fst).prodMk contDiff_snd).contDiffOn fun _ h => ⟨trivial, h.2⟩,
          hmLe_mono_C' hP (by positivity)
            ((hscale_sm K₀ μ hμ_lo hμ_hi hK₀_Q).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
              ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))))) hup⟩
      obtain ⟨δ_q, hδq_pos, hQQ⟩ := hQC hM_ge1 hk_q huμ_gr (show 0 < ε / r_m1 by positivity)
      obtain ⟨δ_l, hδl_pos, hδl⟩ := Metric.continuousOn_iff.1 hlam_cont t₀ ht₀ (lam t₀ / 12) (by positivity)
      let S_μ : ℝ := (max 1 μ) ^ (m + 2)
      have hSμ_pos : 0 < S_μ := by dsimp only [S_μ]; positivity
      let η_c : ℝ := min (min (lam t₀ / 12) (μ * δ_q)) (δ_q / S_μ)
      have hηc_pos : 0 < η_c := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
      obtain ⟨n₀, hn₀⟩ := hconv η_c hηc_pos
      refine ⟨δ_l, hδl_pos, n₀, fun n hn t ht hdt => ?_⟩
      obtain ⟨hlo, hhi, _, hΦp, hΦc, hZp, hZc⟩ := hlim t ht
      obtain ⟨hlon, hhin, _, hΦpn, hΦcn, hZpn, hZcn⟩ := hseq n t ht
      obtain ⟨hld, _, hΦd, hZd⟩ := hn₀ n hn t ht
      have hlam_t_close : |lam t - lam t₀| < lam t₀ / 12 := by
        have := hδl t ht (by rwa [Real.dist_eq]); rwa [Real.dist_eq] at this
      have hlam_n_close : |lamn n t - lam t| ≤ lam t₀ / 12 := hld.trans ((min_le_left _ _).trans (min_le_left _ _))
      have hlm_lo : (2 : ℝ)⁻¹ ≤ lam t / μ := by
        have h1 : (11 / 12) * lam t₀ ≤ lam t := by linarith [(abs_lt.1 hlam_t_close).1]
        rw [inv_eq_one_div, div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) hμ_pos]; linarith
      have hlm_hi : lam t / μ ≤ 2 := by
        have h1 : lam t ≤ (13 / 12) * lam t₀ := by linarith [(abs_lt.1 hlam_t_close).2]
        rw [div_le_iff₀ hμ_pos]; linarith
      have hlmn_lo : (2 : ℝ)⁻¹ ≤ lamn n t / μ := by
        have h1 : (10 / 12) * lam t₀ ≤ lamn n t := by linarith [(abs_lt.1 hlam_t_close).1, (abs_le.1 hlam_n_close).1]
        rw [inv_eq_one_div, div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) hμ_pos]; linarith
      have hlmn_hi : lamn n t / μ ≤ 2 := by
        have h1 : lamn n t ≤ (14 / 12) * lam t₀ := by linarith [(abs_lt.1 hlam_t_close).2, (abs_le.1 hlam_n_close).2]
        rw [div_le_iff₀ hμ_pos]; linarith
      have hμ_2Q : μ ≤ 2 * Q ^ (3000 : ℝ) := hμ_hi.trans (by linarith [Real.rpow_pos_of_pos hQ_pos (3000 : ℝ)])
      have hsc_ε : S_μ * Q ^ (-P_in) ≤ ε_req := hscale_cm μ hμ_pos hμ_2Q
      have hsc_Φ : ∀ {G : ℝ × ℝ → ℝ × ℝ}, FieldCmLe (m + 2) G (Q ^ (-P_in)) →
          FieldCmLe (m + 2) (fun p => G (μ * p.1, p.2)) 2 := fun hG => by
        have h1 := fieldCmLe_scaleX μ hG
        rw [abs_of_pos hμ_pos] at h1
        exact ⟨h1.1, fun r hr z => (h1.2 r hr z).trans (hsc_ε.trans ((min_le_left _ _).trans (by norm_num)))⟩
      have hsc_Z : ∀ {G : ℝ × ℝ → ℝ}, CmLe P (m + 2) G (Q ^ (-P_in)) →
          CmLe P (m + 2) (fun p => G (μ * p.1, p.2)) ε_q := fun hG => by
        have h1 := cmLe_scaleX hP (c := μ) hG
        rw [abs_of_pos hμ_pos] at h1
        exact cmLe_mono_C (hsc_ε.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
          ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))))) h1
      have hΦd_μ : FieldCmLe (m + 2) (fun p => Φn n t (μ * p.1, p.2) - Φ t (μ * p.1, p.2)) δ_q := by
        have h1 := fieldCmLe_scaleX μ hΦd
        rw [abs_of_pos hμ_pos] at h1
        refine ⟨h1.1, fun r hr z => (h1.2 r hr z).trans ?_⟩
        have h2 := (le_div_iff₀ hSμ_pos).1 (min_le_right _ _ : η_c ≤ δ_q / S_μ)
        dsimp only [S_μ] at h2 ⊢; linarith
      have hZd_μ : CmLe P (m + 2) (fun p => Zn n t (μ * p.1, p.2) - Z t (μ * p.1, p.2)) δ_q := by
        have h1 := cmLe_scaleX hP (c := μ) hZd
        rw [abs_of_pos hμ_pos] at h1
        refine cmLe_mono_C ?_ h1
        have h2 := (le_div_iff₀ hSμ_pos).1 (min_le_right _ _ : η_c ≤ δ_q / S_μ)
        dsimp only [S_μ] at h2 ⊢; linarith
      have hld_μ : |lamn n t / μ - lam t / μ| ≤ δ_q := by
        rw [← sub_div, abs_div, abs_of_pos hμ_pos, div_le_iff₀ hμ_pos]
        have hle := hld.trans ((min_le_left _ _).trans (min_le_right _ _)); linarith
      have hqq_μ := hQQ (Bhat₁ := 0) (Bhat₂ := 0) hlmn_lo hlmn_hi hlm_lo hlm_hi (by norm_num) (by norm_num)
        (hper_sc hΦpn) (hper_sc hΦp) (hsc_Φ hΦcn) (hsc_Φ hΦc)
        (hper_sc hZpn) (hper_sc hZp) (hsc_Z hZcn) (hsc_Z hZc)
        hld_μ (by simpa using hδq_pos.le) hΦd_μ hZd_μ
      have hper_b : ∀ {α : Type} {g : ℝ × ℝ → α}, PerX (N : ℝ) g → PerX ((N : ℝ) / μ) (fun p => g (μ * p.1, p.2)) :=
        fun {α g} hg p => by
          dsimp only; rw [show μ * (p.1 + 2 * π * ((N : ℝ) / μ)) = μ * p.1 + 2 * π * (N : ℝ) by field_simp [hμ_pos.ne']]
          exact hg (μ * p.1, p.2)
      have hΦ_d : Differentiable ℝ (Φ t) := (hΦc.1.of_le (by exact_mod_cast (by omega : 1 ≤ m + 2))).differentiable one_ne_zero
      have hΦn_d : Differentiable ℝ (Φn n t) := (hΦcn.1.of_le (by exact_mod_cast (by omega : 1 ≤ m + 2))).differentiable one_ne_zero
      have hΦμ_d : Differentiable ℝ (fun p : ℝ × ℝ => Φ t (μ * p.1, p.2)) :=
        hΦ_d.comp ((differentiable_fst.const_mul μ).prodMk differentiable_snd)
      have hΦnμ_d : Differentiable ℝ (fun p : ℝ × ℝ => Φn n t (μ * p.1, p.2)) :=
        hΦn_d.comp ((differentiable_fst.const_mul μ).prodMk differentiable_snd)
      have hq_diff_per : PerX ((N : ℝ) / μ) (fun a =>
          quadQ ϱ k P (lamn n t / μ) 0 (fun p => Φn n t (μ * p.1, p.2)) (fun p => Zn n t (μ * p.1, p.2)) uμ a -
          quadQ ϱ k P (lam t / μ) 0 (fun p => Φ t (μ * p.1, p.2)) (fun p => Z t (μ * p.1, p.2)) uμ a) := fun a => by
        dsimp only
        rw [quadQ_perX_l ϱ k P (hper_b hΦpn) (hper_b hZpn) (hper_b (hu_gr t₀ ht₀).per) a,
          quadQ_perX_l ϱ k P (hper_b hΦp) (hper_b hZp) (hper_b (hu_gr t₀ ht₀).per) a]
      rw [hMeq] at hqq_μ
      have hdown := hmLeJ_rescale_down hP hN_pos hμ_pos hK₀_1 hq_diff_per hqq_μ
      have hdown_eq : r_m1 * (ε / r_m1) = ε := mul_div_cancel₀ ε hrm1_pos.ne'
      have hAZ_ok : ∀ (lam' : ℝ) (Φ' : ℝ × ℝ → ℝ × ℝ) (Z' : ℝ × ℝ → ℝ),
          0 < lam' → lam' ≤ Q ^ (3000 : ℝ) → PerX N Z' → CmLe P (m + 2) Z' (Q ^ (-P_in)) →
          FieldCmLe (m + 2) Φ' (Q ^ (-P_in)) →
          CmLe P 2 (fun p => Z' (lam' * p.1, p.2)) (stripExtSmallEps hP) ∧
          ∀ a : ℝ × ℝ, a.2 ∈ P.E → DifferentiableAt ℝ (fun x => graphAZ ϱ k P 1 0
            (fun p => Φ' (lam' * p.1, p.2)) (fun p => Z' (lam' * p.1, p.2)) (x, a.2)) a.1 :=
        fun lam' Φ' Z' hlp hlhi hZp' hZc' hΦc' => by
          have hsc := cmLe_scaleX hP (c := lam') hZc'
          rw [abs_of_pos hlp] at hsc
          have hsc_e := cmLe_mono_C (hscale_cm lam' hlp (hlhi.trans (by linarith [Real.rpow_pos_of_pos hQ_pos (3000 : ℝ)]))) hsc
          refine ⟨cmLe_mono_C ((min_le_right _ _).trans (min_le_left _ _)) (cmLe_mono_order (by omega) hsc_e), ?_⟩
          let K' : ℕ := max 1 (Nat.ceil lam')
          have hK'1 : 1 ≤ K' := le_max_left _ _
          have hN'_ge1 : (1 : ℝ) ≤ (K' : ℝ) * ((N : ℝ) / lam') := by
            have h1 : lam' ≤ (K' : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 (Nat.ceil lam'))
            have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
            rw [mul_div_assoc', one_le_div hlp]
            exact h1.trans (le_mul_of_one_le_right (by positivity) hN1)
          have hZt_per : PerX ((K' : ℝ) * ((N : ℝ) / lam')) (fun p => Z' (lam' * p.1, p.2)) := fun p => by
            dsimp only
            have harg : lam' * (p.1 + 2 * π * ((K' : ℝ) * ((N : ℝ) / lam'))) =
                lam' * p.1 + ((K' : ℤ) : ℝ) * (2 * π * (N : ℝ)) := by push_cast; field_simp [hlp.ne']
            rw [harg]
            exact (show Function.Periodic (fun x => Z' (x, p.2)) (2 * π * (N : ℝ)) from fun x => hZp' (x, p.2)).int_mul K' (lam' * p.1)
          exact hAZd _ k _ _ hN'_ge1 hk_az hZt_per
            (cmLe_mono_C ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))) hsc_e)
            ((hΦc'.1.of_le (by exact_mod_cast (by omega : 1 ≤ m + 2))).comp ((contDiff_const.mul contDiff_fst).prodMk contDiff_snd))
      have hAZ1 := hAZ_ok (lamn n t) (Φn n t) (Zn n t) (lt_of_lt_of_le hlam₀ hlon) hhin hZpn hZcn hΦcn
      have hAZ2 := hAZ_ok (lam t) (Φ t) (Z t) (lt_of_lt_of_le hlam₀ hlo) hhi hZp hZc hΦc
      refine hmLe_mono_C' hP (by positivity) (by dsimp only [r_m1] at hdown_eq ⊢; linarith)
        (hmLe_congr_E' hN_pos hP (fun p hp => ?_) hdown)
      rw [quadQ_scaleX_mu ϱ k hP hN_pos (lt_of_lt_of_le hlam₀ hlon) hμ_pos (Bhatn n t) (Φn n t) (Zn n t) (u t₀)
          hΦn_d hAZ1.1 hAZ1.2 (hZcn.1.of_le (by exact_mod_cast (by omega : 1 ≤ m + 2))) (hu_gr t₀ ht₀).per (hu_gr t₀ ht₀).c1 hp,
        quadQ_scaleX_mu ϱ k hP hN_pos (lt_of_lt_of_le hlam₀ hlo) hμ_pos (Bhat t) (Φ t) (Z t) (u t₀)
          hΦ_d hAZ2.1 hAZ2.2 (hZc.1.of_le (by exact_mod_cast (by omega : 1 ≤ m + 2))) (hu_gr t₀ ht₀).per (hu_gr t₀ ht₀).c1 hp]
    · -- Uniform `u`-Lipschitz from `quadratic_large_lam`!
      intro n t ht t₀ ht₀ ζ hζ hdiff
      obtain ⟨hlo, hhi, hBh, hΦp, hΦc, hZp, hZc⟩ := hlim t ht
      obtain ⟨hlon, hhin, hBhn, hΦpn, hΦcn, hZpn, hZcn⟩ := hseq n t ht
      have hΦc' : FieldCmLe (m + 2) (Φ t) (Q ^ (-Pq)) := ⟨hΦc.1, fun r hr z => (hΦc.2 r hr z).trans hQ_Pin_Pq⟩
      have hΦcn' : FieldCmLe (m + 2) (Φn n t) (Q ^ (-Pq)) := ⟨hΦcn.1, fun r hr z => (hΦcn.2 r hr z).trans hQ_Pin_Pq⟩
      have h1 := (hQL Q N (lamn n t) (Bhatn n t) k (Φn n t) (Zn n t) hQ hN hlon hhin hBhn hk_dq
        hΦpn hΦcn' hZpn (cmLe_mono_C hQ_Pin_Pq hZcn)).2 (u t) (u t₀) (Q ^ (-P_in)) ζ
        (by positivity) hQ_Pin_Pq hζ (hu_gr t ht) (hu_gr t₀ ht₀) hdiff
      have h2 := (hQL Q N (lam t) (Bhat t) k (Φ t) (Z t) hQ hN hlo hhi hBh hk_dq
        hΦp hΦc' hZp (cmLe_mono_C hQ_Pin_Pq hZc)).2 (u t) (u t₀) (Q ^ (-P_in)) ζ
        (by positivity) hQ_Pin_Pq hζ (hu_gr t ht) (hu_gr t₀ ht₀) hdiff
      exact hmLe_mono_C' hP (by positivity) (by ring_nf; exact le_rfl)
        (hmLe_congr_E' hN_pos hP (fun p _ => by ring)
          (hmLe_sub' hN_pos hP (by positivity) (by positivity) h1.2 h2.2))

private lemma csm_tendsto_large_lam (ϱ : GevreyBump) {P : Profile} (hP : P.IsStrip)
    {m : ℕ} (hm : 8 ≤ m) {lam₀ : ℝ} (hlam₀ : 0 < lam₀)
    {ε_azb d_azb P_in : ℝ}
    (hAZC : ∀ {M : ℝ} {k : Option ℝ}, (1 : ℝ) ≤ M → KindOK d_azb k →
      ∀ {ε : ℝ}, 0 < ε → ∃ δ > 0, ∀ {lam₁ lam₂ Bhat₁ Bhat₂ : ℝ}
        {Φ₁ Φ₂ : ℝ × ℝ → ℝ × ℝ} {Z₁ Z₂ : ℝ × ℝ → ℝ},
        (2 : ℝ)⁻¹ ≤ lam₁ → lam₁ ≤ 2 → (2 : ℝ)⁻¹ ≤ lam₂ → lam₂ ≤ 2 →
        |Bhat₁| ≤ 2 → |Bhat₂| ≤ 2 →
        PerX M Z₁ → PerX M Z₂ → CmLe P (m + 2) Z₁ ε_azb → CmLe P (m + 2) Z₂ ε_azb →
        FieldCmLe (m + 2) Φ₁ 2 → FieldCmLe (m + 2) Φ₂ 2 →
        |lam₁ - lam₂| ≤ δ → |Bhat₁ - Bhat₂| ≤ δ →
        CmLe P (m + 2) (fun p => Z₁ p - Z₂ p) δ → FieldCmLe (m + 2) (fun p => Φ₁ p - Φ₂ p) δ →
        CmLe P (m - 1) (fun p => lam₁ * graphAZ ϱ k P lam₁ Bhat₁ Φ₁ Z₁ p -
          lam₂ * graphAZ ϱ k P lam₂ Bhat₂ Φ₂ Z₂ p) ε)
    {Q : ℝ} {N : ℕ} {k : Option ℝ} {se s0 : ℝ} {s0n : ℕ → ℝ}
    {cf : Coeffs} {cfn : ℕ → Coeffs}
    {Φ : ℝ → ℝ × ℝ → ℝ × ℝ} {Φn : ℕ → ℝ → ℝ × ℝ → ℝ × ℝ}
    {Z : ℝ → ℝ × ℝ → ℝ} {Zn : ℕ → ℝ → ℝ × ℝ → ℝ}
    {pt : EarlyPert} {ptn : ℕ → EarlyPert}
    (hQ : 2 ≤ Q) (hN : 1 ≤ N) (hk_azb : KindOK d_azb k) (hs0 : s0 ≤ se) (hs0n : ∀ n, s0n n ≤ se)
    (hlam_cont : ContinuousOn cf.lam (Icc s0 se))
    (hscale_cm : ∀ c : ℝ, 0 < c → c ≤ 2 * Q ^ (3000 : ℝ) →
      (max 1 c) ^ (m + 2) * Q ^ (-P_in) ≤ min 1 ε_azb)
    (hlim : ∀ s ∈ Icc s0 se,
      lam₀ ≤ cf.lam s ∧ cf.lam s ≤ Q ^ (3000 : ℝ) ∧ |cf.Bhat s| ≤ Q ^ (2000 : ℝ) ∧ |cf.B s| ≤ Q ^ (2000 : ℝ) ∧
      PerX N (Φ s) ∧ FieldCmLe (m + 2) (Φ s) (Q ^ (-P_in)) ∧
      PerX N (Z s) ∧ CmLe P (m + 2) (Z s) (Q ^ (-P_in)))
    (hseq : ∀ n, ∀ s ∈ Icc (s0n n) se,
      lam₀ ≤ (cfn n).lam s ∧ (cfn n).lam s ≤ Q ^ (3000 : ℝ) ∧ |(cfn n).Bhat s| ≤ Q ^ (2000 : ℝ) ∧ |(cfn n).B s| ≤ Q ^ (2000 : ℝ) ∧
      PerX N (Φn n s) ∧ FieldCmLe (m + 2) (Φn n s) (Q ^ (-P_in)) ∧
      PerX N (Zn n s) ∧ CmLe P (m + 2) (Zn n s) (Q ^ (-P_in)))
    (hcsm : ∀ s ∈ Icc s0 se, ∀ p : ℝ × ℝ, p.2 ∈ P.E →
      pt.csm s p = cf.lam s * (graphAZ ϱ k P (cf.lam s) (cf.Bhat s) (Φ s) (Z s) p - (stripU P p.2 + cf.B s * p.2)))
    (hcsmn : ∀ n, ∀ s ∈ Icc (s0n n) se, ∀ p : ℝ × ℝ, p.2 ∈ P.E →
      (ptn n).csm s p = (cfn n).lam s * (graphAZ ϱ k P ((cfn n).lam s) ((cfn n).Bhat s) (Φn n s) (Zn n s) p -
        (stripU P p.2 + (cfn n).B s * p.2)))
    (hconv : ∀ ε > 0, ∃ n₀, ∀ n ≥ n₀, ∀ τ ∈ Icc (0 : ℝ) 1,
      |(cfn n).lam (timeI (s0n n) se τ) - cf.lam (timeI s0 se τ)| ≤ ε ∧
      |(cfn n).Bhat (timeI (s0n n) se τ) - cf.Bhat (timeI s0 se τ)| ≤ ε ∧
      |(cfn n).B (timeI (s0n n) se τ) - cf.B (timeI s0 se τ)| ≤ ε ∧
      FieldCmLe (m + 2) (fun p => Φn n (timeI (s0n n) se τ) p - Φ (timeI s0 se τ) p) ε ∧
      CmLe P (m + 2) (fun p => Zn n (timeI (s0n n) se τ) p - Z (timeI s0 se τ) p) ε ∧
      HmLe N P (m - 1) (fun p => (ptn n).cr (timeI (s0n n) se τ) p - pt.cr (timeI s0 se τ) p) ε) :
    ∀ ε > 0, ∃ n₀, ∀ n ≥ n₀, ∀ τ ∈ Icc (0 : ℝ) 1,
      CmLe P (m - 1) (fun p => (ptn n).csm (timeI (s0n n) se τ) p - pt.csm (timeI s0 se τ) p) ε := by
  have hQ_pos : 0 < Q := by linarith
  have htime_mem : ∀ τ ∈ Icc (0 : ℝ) 1, timeI s0 se τ ∈ Icc s0 se := fun τ hτ => by
    unfold timeI; exact ⟨by nlinarith [hτ.1], by nlinarith [hτ.2]⟩
  have htimen_mem : ∀ n, ∀ τ ∈ Icc (0 : ℝ) 1, timeI (s0n n) se τ ∈ Icc (s0n n) se := fun n τ hτ => by
    have hle := hs0n n; unfold timeI; exact ⟨by nlinarith [hτ.1], by nlinarith [hτ.2]⟩
  have hlamτ_cont : ContinuousOn (fun τ => cf.lam (timeI s0 se τ)) (Icc (0 : ℝ) 1) :=
    hlam_cont.comp (continuous_const.add (continuous_id.mul continuous_const)).continuousOn htime_mem
  have hy_cm : CmLe P (m - 1) (fun p : ℝ × ℝ => p.2) (max P.hi 1) := snd_cmLe hP (m - 1)
  intro ε hε
  obtain ⟨M_U, hMU_pos, hU_cm⟩ := stripU_cmLe hP (m - 1)
  have hloc_csm : ∀ τ₀ : Icc (0 : ℝ) 1, ∃ δ > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ τ ∈ Icc (0 : ℝ) 1,
      |τ - τ₀.1| < δ → CmLe P (m - 1) (fun p => (ptn n).csm (timeI (s0n n) se τ) p - pt.csm (timeI s0 se τ) p) ε := by
    intro τ₀
    obtain ⟨hlo0, hhi0, _, _, _, _, _, _⟩ := hlim (timeI s0 se τ₀.1) (htime_mem τ₀.1 τ₀.2)
    have hlam0_pos : 0 < cf.lam (timeI s0 se τ₀.1) := lt_of_lt_of_le hlam₀ hlo0
    obtain ⟨K₀, M, μ, hK₀_1, hM_2, hμ_pos, hlam_le_μ, hμ_le, hdiv_ge, hdiv_le, hMeq, _⟩ :=
      rational_rescale_params hN hlam0_pos
    have hM_ge1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : 1 ≤ M)
    have hμ_2Q : μ ≤ 2 * Q ^ (3000 : ℝ) :=
      hμ_le.trans (by linarith [mul_le_mul_of_nonneg_left hhi0 (show (0 : ℝ) ≤ 3 / 2 by norm_num), Real.rpow_pos_of_pos hQ_pos (3000 : ℝ)])
    have hper_sc : ∀ {α : Type} {g : ℝ × ℝ → α}, PerX (N : ℝ) g → PerX (M : ℝ) (fun p => g (μ * p.1, p.2)) :=
      fun {α g} hg p => by
        dsimp only
        have harg : μ * (p.1 + 2 * π * (M : ℝ)) = μ * p.1 + ((K₀ : ℤ) : ℝ) * (2 * π * (N : ℝ)) := by
          rw [hMeq]; push_cast; field_simp [hμ_pos.ne']
        rw [harg]
        exact (show Function.Periodic (fun x => g (x, p.2)) (2 * π * (N : ℝ)) from fun x => hg (x, p.2)).int_mul K₀ (μ * p.1)
    let S_inv : ℝ := (max 1 μ⁻¹) ^ (m - 1)
    let S_μ : ℝ := (max 1 μ) ^ (m + 2)
    have hSinv_pos : 0 < S_inv := by dsimp only [S_inv]; positivity
    have hSμ_pos : 0 < S_μ := by dsimp only [S_μ]; positivity
    obtain ⟨δ_az, hδaz_pos, hAZ⟩ := hAZC hM_ge1 hk_azb (show 0 < ε / (3 * μ * S_inv) by positivity)
    obtain ⟨δ_l, hδl_pos, hδl⟩ := Metric.continuousOn_iff.1 hlamτ_cont τ₀.1 τ₀.2 (cf.lam (timeI s0 se τ₀.1) / 12) (by positivity)
    let M_el : ℝ := (Q ^ (3000 : ℝ) + Q ^ (2000 : ℝ) + 1) * (M_U + max P.hi 1 + Q ^ (-P_in) + 2) +
      Q ^ (3000 : ℝ) * Q ^ (2000 : ℝ) + 1
    have hMel_pos : 0 < M_el := by dsimp only [M_el]; positivity
    let η_c : ℝ := min (min (cf.lam (timeI s0 se τ₀.1) / 12) (μ * δ_az))
      (min (δ_az / S_μ) (ε / (6 * M_el)))
    have hηc_pos : 0 < η_c := lt_min (lt_min (by positivity) (by positivity)) (lt_min (by positivity) (by positivity))
    obtain ⟨n₀, hn₀⟩ := hconv η_c hηc_pos
    refine ⟨δ_l, hδl_pos, n₀, fun n hn τ hτ hdist => ?_⟩
    set s := timeI s0 se τ
    set sn := timeI (s0n n) se τ
    have hs : s ∈ Icc s0 se := htime_mem τ hτ
    have hsn : sn ∈ Icc (s0n n) se := htimen_mem n τ hτ
    obtain ⟨hlo, hhi, hBh, hB, hΦp, hΦc, hZp, hZc⟩ := hlim s hs
    obtain ⟨hlon, hhin, hBhn, hBn, hΦpn, hΦcn, hZpn, hZcn⟩ := hseq n sn hsn
    obtain ⟨hld, hBhd, hBd, hΦd, hZd, _⟩ := hn₀ n hn τ hτ
    have hlam_t_close : |cf.lam s - cf.lam (timeI s0 se τ₀.1)| < cf.lam (timeI s0 se τ₀.1) / 12 := by
      have := hδl τ hτ (by rwa [Real.dist_eq]); rwa [Real.dist_eq] at this
    have hlam_n_close : |(cfn n).lam sn - cf.lam s| ≤ cf.lam (timeI s0 se τ₀.1) / 12 :=
      hld.trans ((min_le_left _ _).trans (min_le_left _ _))
    have hlm_lo : (2 : ℝ)⁻¹ ≤ cf.lam s / μ := by
      have h1 : (11 / 12) * cf.lam (timeI s0 se τ₀.1) ≤ cf.lam s := by linarith [(abs_lt.1 hlam_t_close).1]
      rw [inv_eq_one_div, div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) hμ_pos]; linarith
    have hlm_hi : cf.lam s / μ ≤ 2 := by
      have h1 : cf.lam s ≤ (13 / 12) * cf.lam (timeI s0 se τ₀.1) := by linarith [(abs_lt.1 hlam_t_close).2]
      rw [div_le_iff₀ hμ_pos]; linarith
    have hlmn_lo : (2 : ℝ)⁻¹ ≤ (cfn n).lam sn / μ := by
      have h1 : (10 / 12) * cf.lam (timeI s0 se τ₀.1) ≤ (cfn n).lam sn := by
        linarith [(abs_lt.1 hlam_t_close).1, (abs_le.1 hlam_n_close).1]
      rw [inv_eq_one_div, div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) hμ_pos]; linarith
    have hlmn_hi : (cfn n).lam sn / μ ≤ 2 := by
      have h1 : (cfn n).lam sn ≤ (14 / 12) * cf.lam (timeI s0 se τ₀.1) := by
        linarith [(abs_lt.1 hlam_t_close).2, (abs_le.1 hlam_n_close).2]
      rw [div_le_iff₀ hμ_pos]; linarith
    have hsc_ε : S_μ * Q ^ (-P_in) ≤ min 1 ε_azb := hscale_cm μ hμ_pos hμ_2Q
    have hsc_Φ : ∀ {G : ℝ × ℝ → ℝ × ℝ}, FieldCmLe (m + 2) G (Q ^ (-P_in)) →
        FieldCmLe (m + 2) (fun p => G (μ * p.1, p.2)) 2 := fun hG => by
      have h1 := fieldCmLe_scaleX μ hG
      rw [abs_of_pos hμ_pos] at h1
      exact ⟨h1.1, fun r hr z => (h1.2 r hr z).trans (hsc_ε.trans ((min_le_left _ _).trans (by norm_num)))⟩
    have hsc_Z : ∀ {G : ℝ × ℝ → ℝ}, CmLe P (m + 2) G (Q ^ (-P_in)) →
        CmLe P (m + 2) (fun p => G (μ * p.1, p.2)) ε_azb := fun hG => by
      have h1 := cmLe_scaleX hP (c := μ) hG
      rw [abs_of_pos hμ_pos] at h1
      exact cmLe_mono_C (hsc_ε.trans (min_le_right _ _)) h1
    have hΦd_μ : FieldCmLe (m + 2) (fun p => Φn n sn (μ * p.1, p.2) - Φ s (μ * p.1, p.2)) δ_az := by
      have h1 := fieldCmLe_scaleX μ hΦd
      rw [abs_of_pos hμ_pos] at h1
      refine ⟨h1.1, fun r hr z => (h1.2 r hr z).trans ?_⟩
      have hle : η_c ≤ δ_az / S_μ := (min_le_right _ _).trans (min_le_left _ _)
      have h2 := (le_div_iff₀ hSμ_pos).1 hle
      dsimp only [S_μ] at h2 ⊢; linarith
    have hZd_μ : CmLe P (m + 2) (fun p => Zn n sn (μ * p.1, p.2) - Z s (μ * p.1, p.2)) δ_az := by
      have h1 := cmLe_scaleX hP (c := μ) hZd
      rw [abs_of_pos hμ_pos] at h1
      refine cmLe_mono_C ?_ h1
      have hle : η_c ≤ δ_az / S_μ := (min_le_right _ _).trans (min_le_left _ _)
      have h2 := (le_div_iff₀ hSμ_pos).1 hle
      dsimp only [S_μ] at h2 ⊢; linarith
    have hld_μ : |(cfn n).lam sn / μ - cf.lam s / μ| ≤ δ_az := by
      rw [← sub_div, abs_div, abs_of_pos hμ_pos, div_le_iff₀ hμ_pos]
      have hle := hld.trans ((min_le_left _ _).trans (min_le_right _ _)); linarith
    have hA_μ := hAZ (Bhat₁ := 0) (Bhat₂ := 0) hlmn_lo hlmn_hi hlm_lo hlm_hi (by norm_num) (by norm_num)
      (hper_sc hZpn) (hper_sc hZp) (hsc_Z hZcn) (hsc_Z hZc) (hsc_Φ hΦcn) (hsc_Φ hΦc)
      hld_μ (by simpa using hδaz_pos.le) hZd_μ hΦd_μ
    have hA_sc := cmLe_scaleX hP (c := μ⁻¹) hA_μ
    rw [abs_of_pos (inv_pos.2 hμ_pos)] at hA_sc
    have hA : CmLe P (m - 1) (fun p =>
        (cfn n).lam sn * graphAZ ϱ k P ((cfn n).lam sn) 0 (Φn n sn) (Zn n sn) p -
        cf.lam s * graphAZ ϱ k P (cf.lam s) 0 (Φ s) (Z s) p) (ε / 3) := by
      have hsm := cmLe_smul_l hP μ hA_sc
      rw [abs_of_pos hμ_pos] at hsm
      have hcongr : ∀ p ∈ (univ : Set ℝ) ×ˢ P.E,
          μ * (((cfn n).lam sn / μ) * graphAZ ϱ k P ((cfn n).lam sn / μ) 0
              (fun q => Φn n sn (μ * q.1, q.2)) (fun q => Zn n sn (μ * q.1, q.2)) (μ⁻¹ * p.1, p.2) -
            (cf.lam s / μ) * graphAZ ϱ k P (cf.lam s / μ) 0
              (fun q => Φ s (μ * q.1, q.2)) (fun q => Z s (μ * q.1, q.2)) (μ⁻¹ * p.1, p.2)) =
          (cfn n).lam sn * graphAZ ϱ k P ((cfn n).lam sn) 0 (Φn n sn) (Zn n sn) p -
          cf.lam s * graphAZ ϱ k P (cf.lam s) 0 (Φ s) (Z s) p := fun p _ => by
        have hg_eq : ∀ (lam' : ℝ) (Φ' : ℝ × ℝ → ℝ × ℝ) (Z' : ℝ × ℝ → ℝ), 0 < lam' →
            graphAZ ϱ k P (lam' / μ) 0 (fun q => Φ' (μ * q.1, q.2)) (fun q => Z' (μ * q.1, q.2)) (μ⁻¹ * p.1, p.2) =
            graphAZ ϱ k P lam' 0 Φ' Z' p := fun lam' Φ' Z' hlp => by
          dsimp only [graphAZ, graphA]
          have h1 := congrArg Prod.fst (graphVel_scaleX ϱ k P hlp.ne' Z' p)
          have h2 := congrArg Prod.fst (graphVel_scaleX ϱ k P (div_pos hlp hμ_pos).ne' (fun q => Z' (μ * q.1, q.2)) (μ⁻¹ * p.1, p.2))
          have hZe : (fun q : ℝ × ℝ => Z' (μ * (lam' / μ * q.1), q.2)) = fun q => Z' (lam' * q.1, q.2) :=
            funext fun q => congrArg Z' (Prod.ext (by field_simp [hμ_pos.ne']) rfl)
          have hxe : (μ⁻¹ * p.1) / (lam' / μ) = p.1 / lam' := by field_simp [hμ_pos.ne', hlp.ne']
          have hμp : μ * (μ⁻¹ * p.1) = p.1 := mul_inv_cancel_left₀ hμ_pos.ne' p.1
          have hμl : μ * (lam' / μ * (p.1 / lam')) = p.1 := by field_simp [hμ_pos.ne', hlp.ne']
          have hll : lam' * (p.1 / lam') = p.1 := mul_div_cancel₀ p.1 hlp.ne'
          dsimp only [graphVel] at h1 h2
          rw [hZe, hxe, hμp, hμl] at h2
          rw [hll] at h1
          rw [hμp, hxe, h2, ← h1]
        rw [hg_eq _ _ _ (lt_of_lt_of_le hlam₀ hlon), hg_eq _ _ _ (lt_of_lt_of_le hlam₀ hlo)]
        field_simp [hμ_pos.ne']
      refine cmLe_mono_C ?_ (cmLe_congr hP hcongr hsm)
      have heq : μ * (S_inv * (ε / (3 * μ * S_inv))) = ε / 3 := by
        dsimp only [S_inv] at hSinv_pos ⊢; field_simp [hμ_pos.ne', hSinv_pos.ne']
      dsimp only [S_inv]; linarith
    have hη_eps : M_el * η_c ≤ ε / 6 := by
      have h1 : η_c ≤ ε / (6 * M_el) := (min_le_right _ _).trans (min_le_right _ _)
      have h2 := (le_div_iff₀ (by positivity : 0 < 6 * M_el)).1 h1; linarith
    have hB1 : CmLe P (m - 1) (fun p =>
        ((cfn n).lam sn * (cfn n).Bhat sn - cf.lam s * cf.Bhat s) * (p.2 + Zn n sn p)) (ε / 6) := by
      have hcf : |(cfn n).lam sn * (cfn n).Bhat sn - cf.lam s * cf.Bhat s| ≤ (Q ^ (3000 : ℝ) + Q ^ (2000 : ℝ)) * η_c := by
        have hsp : (cfn n).lam sn * (cfn n).Bhat sn - cf.lam s * cf.Bhat s =
            (cfn n).lam sn * ((cfn n).Bhat sn - cf.Bhat s) + ((cfn n).lam sn - cf.lam s) * cf.Bhat s := by ring
        rw [hsp]
        calc |(cfn n).lam sn * ((cfn n).Bhat sn - cf.Bhat s) + ((cfn n).lam sn - cf.lam s) * cf.Bhat s|
            ≤ |(cfn n).lam sn| * |(cfn n).Bhat sn - cf.Bhat s| + |(cfn n).lam sn - cf.lam s| * |cf.Bhat s| :=
              (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul])
          _ ≤ Q ^ (3000 : ℝ) * η_c + η_c * Q ^ (2000 : ℝ) := by
              rw [abs_of_pos (lt_of_lt_of_le hlam₀ hlon)]
              exact add_le_add (mul_le_mul hhin hBhd (abs_nonneg _) (by positivity))
                (mul_le_mul hld hBh (abs_nonneg _) hηc_pos.le)
          _ = (Q ^ (3000 : ℝ) + Q ^ (2000 : ℝ)) * η_c := by ring
      have hyZ := cmLe_add hP hy_cm (cmLe_mono_order (by omega : m - 1 ≤ m + 2) hZcn)
      have hsm := cmLe_smul_l hP ((cfn n).lam sn * (cfn n).Bhat sn - cf.lam s * cf.Bhat s) hyZ
      refine cmLe_mono_C ?_ hsm
      have hle_M : (Q ^ (3000 : ℝ) + Q ^ (2000 : ℝ)) * (max P.hi 1 + Q ^ (-P_in)) ≤ M_el := by
        have h1 : (Q ^ (3000 : ℝ) + Q ^ (2000 : ℝ)) * (max P.hi 1 + Q ^ (-P_in)) ≤
            (Q ^ (3000 : ℝ) + Q ^ (2000 : ℝ) + 1) * (M_U + max P.hi 1 + Q ^ (-P_in) + 2) :=
          mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
        have h2 : 0 ≤ Q ^ (3000 : ℝ) * Q ^ (2000 : ℝ) := by positivity
        dsimp only [M_el]; linarith
      calc |(cfn n).lam sn * (cfn n).Bhat sn - cf.lam s * cf.Bhat s| * (max P.hi 1 + Q ^ (-P_in))
          ≤ ((Q ^ (3000 : ℝ) + Q ^ (2000 : ℝ)) * η_c) * (max P.hi 1 + Q ^ (-P_in)) :=
            mul_le_mul_of_nonneg_right hcf (by positivity)
        _ = ((Q ^ (3000 : ℝ) + Q ^ (2000 : ℝ)) * (max P.hi 1 + Q ^ (-P_in))) * η_c := by ring
        _ ≤ M_el * η_c := mul_le_mul_of_nonneg_right hle_M hηc_pos.le
        _ ≤ ε / 6 := hη_eps
    have hB2 : CmLe P (m - 1) (fun p => (cf.lam s * cf.Bhat s) * (Zn n sn p - Z s p)) (ε / 6) := by
      have hsm := cmLe_smul_l hP (cf.lam s * cf.Bhat s) (cmLe_mono_order (by omega : m - 1 ≤ m + 2) hZd)
      refine cmLe_mono_C ?_ hsm
      have hcf : |cf.lam s * cf.Bhat s| ≤ Q ^ (3000 : ℝ) * Q ^ (2000 : ℝ) := by
        rw [abs_mul, abs_of_pos (lt_of_lt_of_le hlam₀ hlo)]
        exact mul_le_mul hhi hBh (abs_nonneg _) (by positivity)
      have hle_M : Q ^ (3000 : ℝ) * Q ^ (2000 : ℝ) ≤ M_el := by
        dsimp only [M_el]
        have : 0 ≤ (Q ^ (3000 : ℝ) + Q ^ (2000 : ℝ) + 1) * (M_U + max P.hi 1 + Q ^ (-P_in) + 2) := by positivity
        linarith
      exact ((mul_le_mul_of_nonneg_right hcf hηc_pos.le).trans (mul_le_mul_of_nonneg_right hle_M hηc_pos.le)).trans hη_eps
    have hB3 : CmLe P (m - 1) (fun p => -(((cfn n).lam sn - cf.lam s) * stripU P p.2)) (ε / 6) := by
      have hsm := cmLe_smul_l hP (-((cfn n).lam sn - cf.lam s)) hU_cm
      rw [abs_neg] at hsm
      refine cmLe_mono_C ?_ (cmLe_congr hP (fun p _ => by ring) hsm)
      have hle_M : M_U ≤ M_el := by
        have h1 : 1 * M_U ≤ (Q ^ (3000 : ℝ) + Q ^ (2000 : ℝ) + 1) * (M_U + max P.hi 1 + Q ^ (-P_in) + 2) :=
          mul_le_mul (by linarith [Real.rpow_pos_of_pos hQ_pos (3000 : ℝ), Real.rpow_pos_of_pos hQ_pos (2000 : ℝ)])
            (by linarith [le_max_right P.hi 1, Real.rpow_pos_of_pos hQ_pos (-P_in)]) hMU_pos.le (by positivity)
        have h2 : 0 ≤ Q ^ (3000 : ℝ) * Q ^ (2000 : ℝ) := by positivity
        dsimp only [M_el]; linarith
      exact ((mul_le_mul_of_nonneg_right hld hMU_pos.le).trans
        (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hle_M hηc_pos.le)).trans hη_eps
    have hB4 : CmLe P (m - 1) (fun p => -(((cfn n).lam sn * (cfn n).B sn - cf.lam s * cf.B s) * p.2)) (ε / 6) := by
      have hcf : |(cfn n).lam sn * (cfn n).B sn - cf.lam s * cf.B s| ≤ (Q ^ (3000 : ℝ) + Q ^ (2000 : ℝ)) * η_c := by
        have hsp : (cfn n).lam sn * (cfn n).B sn - cf.lam s * cf.B s =
            (cfn n).lam sn * ((cfn n).B sn - cf.B s) + ((cfn n).lam sn - cf.lam s) * cf.B s := by ring
        rw [hsp]
        calc |(cfn n).lam sn * ((cfn n).B sn - cf.B s) + ((cfn n).lam sn - cf.lam s) * cf.B s|
            ≤ |(cfn n).lam sn| * |(cfn n).B sn - cf.B s| + |(cfn n).lam sn - cf.lam s| * |cf.B s| :=
              (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul])
          _ ≤ Q ^ (3000 : ℝ) * η_c + η_c * Q ^ (2000 : ℝ) := by
              rw [abs_of_pos (lt_of_lt_of_le hlam₀ hlon)]
              exact add_le_add (mul_le_mul hhin hBd (abs_nonneg _) (by positivity))
                (mul_le_mul hld hB (abs_nonneg _) hηc_pos.le)
          _ = (Q ^ (3000 : ℝ) + Q ^ (2000 : ℝ)) * η_c := by ring
      have hsm := cmLe_smul_l hP (-((cfn n).lam sn * (cfn n).B sn - cf.lam s * cf.B s)) hy_cm
      rw [abs_neg] at hsm
      refine cmLe_mono_C ?_ (cmLe_congr hP (fun p _ => by ring) hsm)
      have hle_M : (Q ^ (3000 : ℝ) + Q ^ (2000 : ℝ)) * max P.hi 1 ≤ M_el := by
        have h1 : (Q ^ (3000 : ℝ) + Q ^ (2000 : ℝ)) * max P.hi 1 ≤
            (Q ^ (3000 : ℝ) + Q ^ (2000 : ℝ) + 1) * (M_U + max P.hi 1 + Q ^ (-P_in) + 2) :=
          mul_le_mul (by linarith) (by linarith [hMU_pos, Real.rpow_pos_of_pos hQ_pos (-P_in)]) (by positivity) (by positivity)
        have h2 : 0 ≤ Q ^ (3000 : ℝ) * Q ^ (2000 : ℝ) := by positivity
        dsimp only [M_el]; linarith
      calc |(cfn n).lam sn * (cfn n).B sn - cf.lam s * cf.B s| * max P.hi 1
          ≤ ((Q ^ (3000 : ℝ) + Q ^ (2000 : ℝ)) * η_c) * max P.hi 1 :=
            mul_le_mul_of_nonneg_right hcf (by positivity)
        _ = ((Q ^ (3000 : ℝ) + Q ^ (2000 : ℝ)) * max P.hi 1) * η_c := by ring
        _ ≤ M_el * η_c := mul_le_mul_of_nonneg_right hle_M hηc_pos.le
        _ ≤ ε / 6 := hη_eps
    have htot := cmLe_add hP (cmLe_add hP hA (cmLe_add hP hB1 hB2)) (cmLe_add hP hB3 hB4)
    refine cmLe_mono_C (by linarith) (cmLe_congr hP (fun p hp => ?_) htot)
    rw [hcsmn n sn hsn p hp.2, hcsm s hs p hp.2]
    dsimp only [graphAZ, graphA]; ring
  choose δ_of hδ_pos n_of hloc using hloc_csm
  obtain ⟨F, hF_cov⟩ := isCompact_Icc.elim_finite_subcover
    (fun τ₀ : Icc (0 : ℝ) 1 => Metric.ball (τ₀ : ℝ) (δ_of τ₀))
    (fun _ => Metric.isOpen_ball)
    (fun τ hτ => mem_iUnion.2 ⟨⟨τ, hτ⟩, Metric.mem_ball_self (hδ_pos ⟨τ, hτ⟩)⟩)
  refine ⟨F.sup n_of, fun n hn τ hτ => ?_⟩
  have hmem := hF_cov hτ
  simp only [mem_iUnion] at hmem
  obtain ⟨τ₀, hτ₀F, hball⟩ := hmem
  exact hloc τ₀ n ((Finset.le_sup hτ₀F).trans hn) τ hτ (by simpa only [Metric.mem_ball, Real.dist_eq] using hball)

private lemma shear_dx_diff_hmLe {P : Profile} (hP : P.IsStrip) {m : ℕ} (hm : 8 ≤ m)
    {C_cm : ℝ} (hCcm_pos : 0 < C_cm)
    (hCmHm : ∀ (N : ℝ) (g f : ℝ × ℝ → ℝ) (B A : ℝ),
      0 < N → 0 ≤ B → 0 ≤ A → PerX N g → CmLe P (m - 1) g B → HmLe N P (m - 1) f A →
      HmLe N P (m - 1) (fun q => g q * f q) (C_cm * B * A))
    {N : ℕ} (hN : 1 ≤ N) {Q P_in lam₀ lam₁ lam₂ Bhat₁ Bhat₂ B η_c M_sh ε : ℝ}
    (hQ : 2 ≤ Q) (hlam₀ : 0 < lam₀) (hηc_pos : 0 < η_c) (hMsh_pos : 0 < M_sh)
    {Z₁ Z₂ g0 : ℝ × ℝ → ℝ}
    (hlo₁ : lam₀ ≤ lam₁) (hhi₁ : lam₁ ≤ Q ^ (3000 : ℝ))
    (hlo₂ : lam₀ ≤ lam₂) (hhi₂ : lam₂ ≤ Q ^ (3000 : ℝ)) (hBh₂ : |Bhat₂| ≤ Q ^ (2000 : ℝ))
    (hZp₁ : PerX N Z₁) (hZc₁ : CmLe P (m + 2) Z₁ (Q ^ (-P_in)))
    (hZp₂ : PerX N Z₂) (hZc₂ : CmLe P (m + 2) Z₂ (Q ^ (-P_in)))
    (hld : |lam₁ - lam₂| ≤ η_c) (hBhd : |Bhat₁ - Bhat₂| ≤ η_c)
    (hZd : CmLe P (m + 2) (fun p => Z₁ p - Z₂ p) η_c)
    (hg_gr : HmGraph N P m g0 (|B| + 1))
    (hMsh_def : M_sh = C_cm * ((Q ^ (3000 : ℝ) + Q ^ (2000 : ℝ)) * (max P.hi 1 + Q ^ (-P_in) + 1) +
      Q ^ (3000 : ℝ) * Q ^ (2000 : ℝ)) * (2 * (|B| + 1)) + 1)
    (hη_le : η_c ≤ ε / (8 * M_sh)) :
    HmLe N P (m - 1) (fun p =>
      -(lam₁ * Bhat₁) * deriv (fun x => (p.2 + Z₁ (x, p.2)) * g0 (x, p.2)) p.1 +
      (lam₂ * Bhat₂) * deriv (fun x => (p.2 + Z₂ (x, p.2)) * g0 (x, p.2)) p.1) (ε / 8) := by
  have hQ_pos : 0 < Q := by linarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
  have hy_cm : CmLe P (m - 1) (fun p : ℝ × ℝ => p.2) (max P.hi 1) := snd_cmLe hP (m - 1)
  have hdx_g : HmLe N P (m - 1) (dx g0) (|B| + 1) :=
    hmLe_dx hP hN_pos (by omega : 1 ≤ m) hg_gr.per hg_gr.c1 hg_gr.bound
  have hg_m1 : HmLe N P (m - 1) g0 (|B| + 1) :=
    Nonlinear.HmLe_mono_m (Nat.sub_le m 1) hg_gr.bound
  have hdx_yZg : ∀ (Z' : ℝ × ℝ → ℝ) (A_z : ℝ), 0 ≤ A_z → PerX N Z' → CmLe P m Z' A_z →
      HmLe N P (m - 1) (fun p => deriv (fun x => (p.2 + Z' (x, p.2)) * g0 (x, p.2)) p.1)
        (C_cm * (max P.hi 1 + A_z) * (|B| + 1) + C_cm * A_z * (|B| + 1)) := fun Z' A_z hAz hZp' hZc' => by
    have hyZ_cm : CmLe P (m - 1) (fun p => p.2 + Z' p) (max P.hi 1 + A_z) :=
      cmLe_add hP hy_cm (cmLe_mono_order (by omega) hZc')
    have hdxZ_cm : CmLe P (m - 1) (dx Z') A_z := cmLe_dx hP (cmLe_mono_order (by omega) hZc')
    have h1 := hCmHm (N : ℝ) _ _ _ _ hN_pos (by positivity) (by positivity)
      (fun q => by dsimp only; rw [hZp' q]) hyZ_cm hdx_g
    have h2 := hCmHm (N : ℝ) _ _ _ _ hN_pos hAz (by positivity)
      (fun q => by
        dsimp only [dx]
        have hfn : (fun x => Z' (x, q.2)) = fun x => Z' (x + 2 * π * N, q.2) := funext fun x => (hZp' (x, q.2)).symm
        have hsh := deriv_comp_add_const (fun x => Z' (x, q.2)) (2 * π * N) q.1
        rw [← hfn] at hsh; exact hsh.symm) hdxZ_cm hg_m1
    refine hmLe_congr_E' hN_pos hP (fun p hp => ?_) (hmLe_add' hN_pos hP (by positivity) (by positivity) h1 h2)
    have hZd' : DifferentiableAt ℝ (fun x => Z' (x, p.2)) p.1 :=
      (((hZc'.1.of_le (by exact_mod_cast (by omega : 1 ≤ m))).comp
        (contDiff_id.prodMk contDiff_const).contDiffOn fun _ _ => ⟨trivial, hp⟩).differentiableOn one_ne_zero).differentiableAt Filter.univ_mem
    have hgd' : DifferentiableAt ℝ (fun x => g0 (x, p.2)) p.1 :=
      ((hg_gr.c1.comp
        (contDiff_id.prodMk contDiff_const).contDiffOn fun _ _ => ⟨trivial, hp⟩).differentiableOn one_ne_zero).differentiableAt Filter.univ_mem
    rw [deriv_fun_mul ((differentiableAt_const p.2).fun_add hZd') hgd',
      deriv_fun_add (differentiableAt_const p.2) hZd', deriv_const, zero_add]
    dsimp only [dx]; ring
  have hpart_a : HmLe N P (m - 1) (fun p =>
      -(lam₁ * Bhat₁ - lam₂ * Bhat₂) *
        deriv (fun x => (p.2 + Z₁ (x, p.2)) * g0 (x, p.2)) p.1)
      ((Q ^ (3000 : ℝ) + Q ^ (2000 : ℝ)) * η_c * (C_cm * (max P.hi 1 + Q ^ (-P_in)) * (|B| + 1) + C_cm * Q ^ (-P_in) * (|B| + 1))) := by
    have hcf : |lam₁ * Bhat₁ - lam₂ * Bhat₂| ≤ (Q ^ (3000 : ℝ) + Q ^ (2000 : ℝ)) * η_c := by
      have hsp : lam₁ * Bhat₁ - lam₂ * Bhat₂ = lam₁ * (Bhat₁ - Bhat₂) + (lam₁ - lam₂) * Bhat₂ := by ring
      rw [hsp]
      calc |lam₁ * (Bhat₁ - Bhat₂) + (lam₁ - lam₂) * Bhat₂|
          ≤ |lam₁| * |Bhat₁ - Bhat₂| + |lam₁ - lam₂| * |Bhat₂| :=
            (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul])
        _ ≤ Q ^ (3000 : ℝ) * η_c + η_c * Q ^ (2000 : ℝ) := by
            rw [abs_of_pos (lt_of_lt_of_le hlam₀ hlo₁)]
            exact add_le_add (mul_le_mul hhi₁ hBhd (abs_nonneg _) (by positivity))
              (mul_le_mul hld hBh₂ (abs_nonneg _) hηc_pos.le)
        _ = (Q ^ (3000 : ℝ) + Q ^ (2000 : ℝ)) * η_c := by ring
    have hbase := hdx_yZg Z₁ (Q ^ (-P_in)) (by positivity) hZp₁ (cmLe_mono_order (by omega) hZc₁)
    have hsm := Nonlinear.HmLe_smul (-(lam₁ * Bhat₁ - lam₂ * Bhat₂)) hbase
    rw [abs_neg] at hsm
    exact hmLe_mono_C' hP (by positivity) (mul_le_mul_of_nonneg_right hcf (by positivity)) hsm
  have hpart_b : HmLe N P (m - 1) (fun p =>
      -(lam₂ * Bhat₂) * deriv (fun x => (Z₁ (x, p.2) - Z₂ (x, p.2)) * g0 (x, p.2)) p.1)
      ((Q ^ (3000 : ℝ) * Q ^ (2000 : ℝ)) * (2 * C_cm * η_c * (|B| + 1))) := by
    have hZdp : PerX N (fun q => Z₁ q - Z₂ q) := fun q => by dsimp only; rw [hZp₁ q, hZp₂ q]
    have h1 := hCmHm (N : ℝ) _ _ _ _ hN_pos hηc_pos.le (by positivity) hZdp (cmLe_mono_order (by omega) hZd) hdx_g
    have h2 := hCmHm (N : ℝ) _ _ _ _ hN_pos hηc_pos.le (by positivity)
      (fun q => by
        dsimp only [dx]
        have hfn : (fun x => Z₁ (x, q.2) - Z₂ (x, q.2)) = fun x => Z₁ (x + 2 * π * N, q.2) - Z₂ (x + 2 * π * N, q.2) :=
          funext fun x => (hZdp (x, q.2)).symm
        have hsh := deriv_comp_add_const (fun x => Z₁ (x, q.2) - Z₂ (x, q.2)) (2 * π * N) q.1
        rw [← hfn] at hsh; exact hsh.symm)
      (cmLe_dx hP (cmLe_mono_order (by omega) hZd)) hg_m1
    have hbase : HmLe N P (m - 1) (fun p => deriv (fun x => (Z₁ (x, p.2) - Z₂ (x, p.2)) * g0 (x, p.2)) p.1)
        (2 * C_cm * η_c * (|B| + 1)) := by
      refine hmLe_mono_C' hP (by positivity) (by ring_nf; exact le_rfl)
        (hmLe_congr_E' hN_pos hP (fun p hp => ?_) (hmLe_add' hN_pos hP (by positivity) (by positivity) h1 h2))
      have hZd' : DifferentiableAt ℝ (fun x => Z₁ (x, p.2) - Z₂ (x, p.2)) p.1 :=
        (((hZd.1.of_le (by exact_mod_cast (by omega : 1 ≤ m + 2))).comp
          (contDiff_id.prodMk contDiff_const).contDiffOn fun _ _ => ⟨trivial, hp⟩).differentiableOn one_ne_zero).differentiableAt Filter.univ_mem
      have hgd' : DifferentiableAt ℝ (fun x => g0 (x, p.2)) p.1 :=
        ((hg_gr.c1.comp
          (contDiff_id.prodMk contDiff_const).contDiffOn fun _ _ => ⟨trivial, hp⟩).differentiableOn one_ne_zero).differentiableAt Filter.univ_mem
      rw [deriv_fun_mul hZd' hgd']; dsimp only [dx]; ring
    have hsm := Nonlinear.HmLe_smul (-(lam₂ * Bhat₂)) hbase
    rw [abs_neg, abs_mul, abs_of_pos (lt_of_lt_of_le hlam₀ hlo₂)] at hsm
    exact hmLe_mono_C' hP (mul_nonneg (mul_nonneg (lt_of_lt_of_le hlam₀ hlo₂).le (abs_nonneg _)) (by positivity))
      (mul_le_mul_of_nonneg_right (mul_le_mul hhi₂ hBh₂ (abs_nonneg _) (by positivity)) (by positivity)) hsm
  have hsum := hmLe_add' hN_pos hP (by positivity) (by positivity) hpart_a hpart_b
  refine hmLe_mono_C' hP (by positivity) ?_ (hmLe_congr_E' hN_pos hP (fun p hp => ?_) hsum)
  · have h1 : M_sh * η_c ≤ ε / 8 := by
      have := (le_div_iff₀ (by positivity : 0 < 8 * M_sh)).1 hη_le; linarith
    have h2 : (Q ^ (3000 : ℝ) + Q ^ (2000 : ℝ)) * η_c * (C_cm * (max P.hi 1 + Q ^ (-P_in)) * (|B| + 1) + C_cm * Q ^ (-P_in) * (|B| + 1)) +
        Q ^ (3000 : ℝ) * Q ^ (2000 : ℝ) * (2 * C_cm * η_c * (|B| + 1)) ≤ M_sh * η_c := by
      have hcoef_le : (Q ^ (3000 : ℝ) + Q ^ (2000 : ℝ)) * (C_cm * (max P.hi 1 + Q ^ (-P_in)) * (|B| + 1) + C_cm * Q ^ (-P_in) * (|B| + 1)) +
          Q ^ (3000 : ℝ) * Q ^ (2000 : ℝ) * (2 * C_cm * (|B| + 1)) ≤ M_sh := by
        have ha : C_cm * (max P.hi 1 + Q ^ (-P_in)) * (|B| + 1) + C_cm * Q ^ (-P_in) * (|B| + 1) ≤
            C_cm * (max P.hi 1 + Q ^ (-P_in) + 1) * (2 * (|B| + 1)) := by
          have h0 : 0 ≤ C_cm * (|B| + 1) := by positivity
          have h3 : (max P.hi 1 + Q ^ (-P_in)) + Q ^ (-P_in) ≤ 2 * (max P.hi 1 + Q ^ (-P_in) + 1) := by
            linarith [le_max_right P.hi 1]
          calc C_cm * (max P.hi 1 + Q ^ (-P_in)) * (|B| + 1) + C_cm * Q ^ (-P_in) * (|B| + 1)
              = (C_cm * (|B| + 1)) * ((max P.hi 1 + Q ^ (-P_in)) + Q ^ (-P_in)) := by ring
            _ ≤ (C_cm * (|B| + 1)) * (2 * (max P.hi 1 + Q ^ (-P_in) + 1)) := mul_le_mul_of_nonneg_left h3 h0
            _ = C_cm * (max P.hi 1 + Q ^ (-P_in) + 1) * (2 * (|B| + 1)) := by ring
        have hb := mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ Q ^ (3000 : ℝ) + Q ^ (2000 : ℝ))
        rw [hMsh_def]; linarith
      calc (Q ^ (3000 : ℝ) + Q ^ (2000 : ℝ)) * η_c * (C_cm * (max P.hi 1 + Q ^ (-P_in)) * (|B| + 1) + C_cm * Q ^ (-P_in) * (|B| + 1)) +
            Q ^ (3000 : ℝ) * Q ^ (2000 : ℝ) * (2 * C_cm * η_c * (|B| + 1))
          = ((Q ^ (3000 : ℝ) + Q ^ (2000 : ℝ)) * (C_cm * (max P.hi 1 + Q ^ (-P_in)) * (|B| + 1) + C_cm * Q ^ (-P_in) * (|B| + 1)) +
            Q ^ (3000 : ℝ) * Q ^ (2000 : ℝ) * (2 * C_cm * (|B| + 1))) * η_c := by ring
        _ ≤ M_sh * η_c := mul_le_mul_of_nonneg_right hcoef_le hηc_pos.le
    linarith
  · have hZnd : DifferentiableAt ℝ (fun x => Z₁ (x, p.2)) p.1 :=
      (((hZc₁.1.of_le (by exact_mod_cast (by omega : 1 ≤ m + 2))).comp
        (contDiff_id.prodMk contDiff_const).contDiffOn fun _ _ => ⟨trivial, hp⟩).differentiableOn one_ne_zero).differentiableAt Filter.univ_mem
    have hZd' : DifferentiableAt ℝ (fun x => Z₂ (x, p.2)) p.1 :=
      (((hZc₂.1.of_le (by exact_mod_cast (by omega : 1 ≤ m + 2))).comp
        (contDiff_id.prodMk contDiff_const).contDiffOn fun _ _ => ⟨trivial, hp⟩).differentiableOn one_ne_zero).differentiableAt Filter.univ_mem
    have hgd' : DifferentiableAt ℝ (fun x => g0 (x, p.2)) p.1 :=
      ((hg_gr.c1.comp
        (contDiff_id.prodMk contDiff_const).contDiffOn fun _ _ => ⟨trivial, hp⟩).differentiableOn one_ne_zero).differentiableAt Filter.univ_mem
    have hsub_d : deriv (fun x => (Z₁ (x, p.2) - Z₂ (x, p.2)) * g0 (x, p.2)) p.1 =
        deriv (fun x => (p.2 + Z₁ (x, p.2)) * g0 (x, p.2)) p.1 -
        deriv (fun x => (p.2 + Z₂ (x, p.2)) * g0 (x, p.2)) p.1 := by
      have hfn : (fun x => (Z₁ (x, p.2) - Z₂ (x, p.2)) * g0 (x, p.2)) =
          fun x => (p.2 + Z₁ (x, p.2)) * g0 (x, p.2) - (p.2 + Z₂ (x, p.2)) * g0 (x, p.2) :=
        funext fun x => by ring
      rw [hfn, deriv_fun_sub (((differentiableAt_const p.2).fun_add hZnd).fun_mul hgd')
        (((differentiableAt_const p.2).fun_add hZd').fun_mul hgd')]
    rw [hsub_d]; ring

/-- **Large-`λ` `EarlyPertTendsto` on `𝓘 = [s₀, s_e]`** for `ptn, pt` from `linF_early_explicit`
plus any converging `cr_n → cr` (`lam ∈ [lam₀, Q^{3000}]`, `|Bhat|, |B| ≤ Q^{2000}`): ALL
smallness exponents `P_in, d_min` are 100% independent of `Q, N, lv`! -/
theorem earlyPert_tendsto_large_lam (ϱ : GevreyBump) {P : Profile} (hP : P.IsStrip)
    {m : ℕ} (hm : 8 ≤ m) {lam₀ : ℝ} (hlam₀ : 0 < lam₀) :
    ∃ P_in d_min : ℝ, 0 < P_in ∧ 0 < d_min ∧
      ∀ {Q : ℝ} {N : ℕ} {k : Option ℝ} {se s0 : ℝ} {s0n : ℕ → ℝ}
        {cf : Coeffs} {cfn : ℕ → Coeffs}
        {Φ : ℝ → ℝ × ℝ → ℝ × ℝ} {Φn : ℕ → ℝ → ℝ × ℝ → ℝ × ℝ}
        {Z : ℝ → ℝ × ℝ → ℝ} {Zn : ℕ → ℝ → ℝ × ℝ → ℝ}
        {pt : EarlyPert} {ptn : ℕ → EarlyPert} {ε_pt : ℝ},
        2 ≤ Q → 1 ≤ N → KindOK d_min k → s0 ≤ se → (∀ n, s0n n ≤ se) →
        ContinuousOn cf.lam (Icc s0 se) →
        0 ≤ ε_pt → pt.OK N P m (Icc s0 se) ε_pt → (∀ n, (ptn n).OK N P m (Icc (s0n n) se) ε_pt) →
        (∀ s ∈ Icc s0 se,
          lam₀ ≤ cf.lam s ∧ cf.lam s ≤ Q ^ (3000 : ℝ) ∧ |cf.Bhat s| ≤ Q ^ (2000 : ℝ) ∧ |cf.B s| ≤ Q ^ (2000 : ℝ) ∧
          PerX N (Φ s) ∧ FieldCmLe (m + 2) (Φ s) (Q ^ (-P_in)) ∧
          PerX N (Z s) ∧ CmLe P (m + 2) (Z s) (Q ^ (-P_in))) →
        (∀ n, ∀ s ∈ Icc (s0n n) se,
          lam₀ ≤ (cfn n).lam s ∧ (cfn n).lam s ≤ Q ^ (3000 : ℝ) ∧ |(cfn n).Bhat s| ≤ Q ^ (2000 : ℝ) ∧ |(cfn n).B s| ≤ Q ^ (2000 : ℝ) ∧
          PerX N (Φn n s) ∧ FieldCmLe (m + 2) (Φn n s) (Q ^ (-P_in)) ∧
          PerX N (Zn n s) ∧ CmLe P (m + 2) (Zn n s) (Q ^ (-P_in))) →
        (∀ s ∈ Icc s0 se, ∀ p : ℝ × ℝ, p.2 ∈ P.E →
          pt.csm s p = cf.lam s * (graphAZ ϱ k P (cf.lam s) (cf.Bhat s) (Φ s) (Z s) p - (stripU P p.2 + cf.B s * p.2))) →
        (∀ n, ∀ s ∈ Icc (s0n n) se, ∀ p : ℝ × ℝ, p.2 ∈ P.E →
          (ptn n).csm s p = (cfn n).lam s * (graphAZ ϱ k P ((cfn n).lam s) ((cfn n).Bhat s) (Φn n s) (Zn n s) p -
            (stripU P p.2 + (cfn n).B s * p.2))) →
        (∀ s ∈ Icc s0 se, ∀ (f : ℝ × ℝ → ℝ) (A : ℝ), HmGraph N P (m - 1) f A → ∀ p : ℝ × ℝ, p.2 ∈ P.E →
          linF ϱ k P (cf.lam s) (cf.Bhat s) (Φ s) (Z s) f p =
            flatL ϱ P (cf.lam s) (cf.B s) f p - pt.csm s p * dx f p + pt.R s f p) →
        (∀ n, ∀ s ∈ Icc (s0n n) se, ∀ (f : ℝ × ℝ → ℝ) (A : ℝ), HmGraph N P (m - 1) f A → ∀ p : ℝ × ℝ, p.2 ∈ P.E →
          linF ϱ k P ((cfn n).lam s) ((cfn n).Bhat s) (Φn n s) (Zn n s) f p =
            flatL ϱ P ((cfn n).lam s) ((cfn n).B s) f p - (ptn n).csm s p * dx f p + (ptn n).R s f p) →
        (∀ ε > 0, ∃ n₀, ∀ n ≥ n₀, ∀ τ ∈ Icc (0 : ℝ) 1,
          |(cfn n).lam (timeI (s0n n) se τ) - cf.lam (timeI s0 se τ)| ≤ ε ∧
          |(cfn n).Bhat (timeI (s0n n) se τ) - cf.Bhat (timeI s0 se τ)| ≤ ε ∧
          |(cfn n).B (timeI (s0n n) se τ) - cf.B (timeI s0 se τ)| ≤ ε ∧
          FieldCmLe (m + 2) (fun p => Φn n (timeI (s0n n) se τ) p - Φ (timeI s0 se τ) p) ε ∧
          CmLe P (m + 2) (fun p => Zn n (timeI (s0n n) se τ) p - Z (timeI s0 se τ) p) ε ∧
          HmLe N P (m - 1) (fun p => (ptn n).cr (timeI (s0n n) se τ) p - pt.cr (timeI s0 se τ) p) ε) →
        EarlyPertTendsto N P m se s0n s0 ptn pt := by
  have hΛ2 : (1 : ℝ) ≤ (2 : ℝ) := by norm_num
  obtain ⟨ε_l, d_l, hεl_pos, hdl_pos, hLinC⟩ := linF_cont_Hm ϱ hP hm hΛ2
  obtain ⟨ε_az, d_az, hεaz_pos, hdaz_pos, hAZd⟩ := graphAZ_diff_x_one ϱ hP m (by omega)
  obtain ⟨ε_azb, d_azb, hεazb_pos, hdazb_pos, hAZC⟩ := cmLe_lam_graphAZ_diff ϱ hP hm hΛ2
  obtain ⟨C_cm, hCcm_pos, hCmHm⟩ := cmLe_mul_hmLe hP (m - 1)
  let M_lam : ℝ := max 1 lam₀⁻¹
  let ε_req : ℝ := min 1 (min (stripExtSmallEps hP) (min ε_az (min ε_l ε_azb)))
  have hεreq_pos : 0 < ε_req := lt_min zero_lt_one (lt_min (stripExtSmallEps_pos hP)
    (lt_min hεaz_pos (lt_min hεl_pos hεazb_pos)))
  let K_c : ℝ := 4 * (2 * M_lam) ^ (m + 2) * (1 / ε_req) + 2
  obtain ⟨M0, hM0⟩ := exists_nat_gt K_c
  have hK_le : K_c ≤ (2 : ℝ) ^ M0 := (hM0.trans (by exact_mod_cast Nat.lt_two_pow_self)).le
  let P_in : ℝ := 3000 * ((m : ℝ) + 4) + (M0 : ℝ) + 4
  let d_min : ℝ := max d_l (max d_az d_azb)
  have hPin_pos : 0 < P_in := by dsimp only [P_in]; positivity
  have hdmin_pos : 0 < d_min := lt_of_lt_of_le hdl_pos (le_max_left _ _)
  refine ⟨P_in, d_min, hPin_pos, hdmin_pos, ?_⟩
  intro Q N k se s0 s0n cf cfn Φ Φn Z Zn pt ptn ε_pt hQ hN hk hs0 hs0n hlam_cont hεpt hpt_ok hptn_ok
    hlim hseq hcsm hcsmn hlin hlinn hconv
  have hQ_pos : 0 < Q := by linarith
  have hQ1 : 1 ≤ Q := by linarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
  have hK_Q : K_c ≤ Q ^ (M0 : ℝ) := by
    rw [Real.rpow_natCast]; exact hK_le.trans (pow_le_pow_left₀ (by norm_num) hQ M0)
  have hk_l : KindOK d_l k := by cases k with | none => trivial | some d => exact (le_max_left _ _).trans hk
  have hk_az : KindOK d_az k := by cases k with | none => trivial | some d => exact ((le_max_left _ _).trans (le_max_right _ _)).trans hk
  have hk_azb : KindOK d_azb k := by cases k with | none => trivial | some d => exact ((le_max_right _ _).trans (le_max_right _ _)).trans hk
  have htime_mem : ∀ τ ∈ Icc (0 : ℝ) 1, timeI s0 se τ ∈ Icc s0 se := fun τ hτ => by
    unfold timeI; exact ⟨by nlinarith [hτ.1], by nlinarith [hτ.2]⟩
  have htimen_mem : ∀ n, ∀ τ ∈ Icc (0 : ℝ) 1, timeI (s0n n) se τ ∈ Icc (s0n n) se := fun n τ hτ => by
    have hle := hs0n n; unfold timeI; exact ⟨by nlinarith [hτ.1], by nlinarith [hτ.2]⟩
  have hlamτ_cont : ContinuousOn (fun τ => cf.lam (timeI s0 se τ)) (Icc (0 : ℝ) 1) :=
    hlam_cont.comp (continuous_const.add (continuous_id.mul continuous_const)).continuousOn htime_mem
  have hscale_cm : ∀ c : ℝ, 0 < c → c ≤ 2 * Q ^ (3000 : ℝ) →
      (max 1 c) ^ (m + 2) * Q ^ (-P_in) ≤ ε_req := fun c hc_pos hc_hi => by
    have hmax_le : max 1 c ≤ 2 * Q ^ (3000 : ℝ) :=
      max_le (by have := Real.one_le_rpow hQ1 (show (0 : ℝ) ≤ 3000 by norm_num); linarith) hc_hi
    have hpow : (max 1 c) ^ (m + 2) ≤ (2 : ℝ) ^ (m + 2) * Q ^ (3000 * ((m : ℝ) + 2)) := by
      calc (max 1 c) ^ (m + 2) ≤ (2 * Q ^ (3000 : ℝ)) ^ (m + 2) := pow_le_pow_left₀ (by positivity) hmax_le _
        _ = (2 : ℝ) ^ (m + 2) * (Q ^ (3000 : ℝ)) ^ (m + 2) := mul_pow _ _ _
        _ = (2 : ℝ) ^ (m + 2) * Q ^ (3000 * ((m : ℝ) + 2)) := by
            rw [← Real.rpow_natCast (Q ^ (3000 : ℝ)) (m + 2), ← Real.rpow_mul hQ_pos.le]; push_cast; ring_nf
    have h2m_le : (2 : ℝ) ^ (m + 2) * (1 / ε_req) ≤ K_c := by
      have h1 : (2 : ℝ) ^ (m + 2) ≤ (2 * M_lam) ^ (m + 2) :=
        pow_le_pow_left₀ (by positivity) (by have : (1 : ℝ) ≤ M_lam := le_max_left _ _; linarith) _
      have h2 : (2 : ℝ) ^ (m + 2) * (1 / ε_req) ≤ (2 * M_lam) ^ (m + 2) * (1 / ε_req) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
      dsimp only [K_c]
      have hnn : 0 ≤ (2 * M_lam) ^ (m + 2) * (1 / ε_req) := by positivity
      linarith
    have hmul : (max 1 c) ^ (m + 2) * (1 / ε_req) ≤ Q ^ P_in := by
      calc (max 1 c) ^ (m + 2) * (1 / ε_req)
          ≤ ((2 : ℝ) ^ (m + 2) * (1 / ε_req)) * Q ^ (3000 * ((m : ℝ) + 2)) := by
            have := mul_le_mul_of_nonneg_right hpow (by positivity : 0 ≤ 1 / ε_req); linarith
        _ ≤ Q ^ (M0 : ℝ) * Q ^ (3000 * ((m : ℝ) + 2)) :=
            mul_le_mul_of_nonneg_right (h2m_le.trans hK_Q) (by positivity)
        _ = Q ^ ((M0 : ℝ) + 3000 * ((m : ℝ) + 2)) := (Real.rpow_add hQ_pos _ _).symm
        _ ≤ Q ^ P_in := Real.rpow_le_rpow_of_exponent_le hQ1 (by dsimp only [P_in]; linarith)
    rw [Real.rpow_neg hQ_pos.le, ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos hQ_pos _)]
    have h1 := mul_le_mul_of_nonneg_left hmul hεreq_pos.le
    rw [show ε_req * ((max 1 c) ^ (m + 2) * (1 / ε_req)) = (max 1 c) ^ (m + 2) by field_simp [hεreq_pos.ne']] at h1
    linarith
  -- Step 1: Uniform `CmLe P (m - 1)` convergence of `csm` on `Icc 0 1`!
  have hy_cm : CmLe P (m - 1) (fun p : ℝ × ℝ => p.2) (max P.hi 1) := snd_cmLe hP (m - 1)
  have hcsm_tend : ∀ ε > 0, ∃ n₀, ∀ n ≥ n₀, ∀ τ ∈ Icc (0 : ℝ) 1,
      CmLe P (m - 1) (fun p => (ptn n).csm (timeI (s0n n) se τ) p - pt.csm (timeI s0 se τ) p) ε :=
    csm_tendsto_large_lam ϱ hP hm hlam₀ (fun {_ _} hM hk {_} hε => hAZC hM hk hε) hQ hN hk_azb hs0 hs0n hlam_cont
      (fun c hc_pos hc_hi => (hscale_cm c hc_pos hc_hi).trans
        (le_min (min_le_left _ _) ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))))
      hlim hseq hcsm hcsmn hconv
  -- Assemble `EarlyPertTendsto`:
  constructor
  · intro ε hε
    obtain ⟨n₁, hn₁⟩ := hcsm_tend ε hε
    obtain ⟨n₂, hn₂⟩ := hconv ε hε
    exact ⟨max n₁ n₂, fun n hn τ hτ =>
      ⟨hn₁ n ((le_max_left _ _).trans hn) τ hτ, (hn₂ n ((le_max_right _ _).trans hn) τ hτ).2.2.2.2.2⟩⟩
  · -- Part 2: `R` convergence on any fixed `H^m`-bounded, `H^{m-1}`-continuous curve `g` on `Icc 0 1`!
    intro g B hg_gr hg_cont ε hε
    have hg_gr_abs : ∀ τ ∈ Icc (0 : ℝ) 1, HmGraph N P m (g τ) (|B| + 1) := fun τ hτ =>
      ⟨(hg_gr τ hτ).per, (hg_gr τ hτ).c1, hmLe_mono_C' hP (abs_nonneg B) (by linarith) (hmLe_abs (hg_gr τ hτ).bound)⟩
    -- Use `pt.OK.R_bd` + `(ptn n).OK.R_bd` for `τ`-variation `g τ - g τ₀`!
    let ζ : ℝ := ε / (4 * (ε_pt + 1))
    have hζ_pos : 0 < ζ := by positivity
    -- Fixed `Λ_flat := max (Q ^ 3000) (max (2 / lam₀) 2)` for `flatL_cont_Hm` (which has NO smallness threshold!)
    let Λ_fl : ℝ := max (Q ^ (3000 : ℝ)) (max (2 / lam₀) 2)
    have hΛfl_ge1 : 1 ≤ Λ_fl := (by norm_num : (1 : ℝ) ≤ 2).trans ((le_max_right _ _).trans (le_max_right _ _))
    have hΛfl_inv : Λ_fl⁻¹ ≤ lam₀ := by
      have h1 : 2 / lam₀ ≤ Λ_fl := (le_max_left _ _).trans (le_max_right _ _)
      have h2 : lam₀⁻¹ ≤ 2 / lam₀ := by rw [inv_eq_one_div]; exact div_le_div_of_nonneg_right (by norm_num) hlam₀.le
      have := inv_anti₀ (inv_pos.2 hlam₀) (h2.trans h1)
      rwa [inv_inv] at this
    have hΛfl_Q3 : Q ^ (3000 : ℝ) ≤ Λ_fl := le_max_left _ _
    have hΛfl_Q2 : Q ^ (2000 : ℝ) ≤ Λ_fl :=
      (Real.rpow_le_rpow_of_exponent_le hQ1 (by norm_num : (2000 : ℝ) ≤ 3000)).trans hΛfl_Q3
    -- Local convergence around each `τ₀ ∈ Icc 0 1` at fixed `g τ₀`:
    have hloc_R : ∀ τ₀ : Icc (0 : ℝ) 1, ∃ δ > 0, ∃ n₀ : ℕ,
        (∀ τ ∈ Icc (0 : ℝ) 1, |τ - τ₀.1| < δ → HmLe N P (m - 1) (fun p => g τ p - g τ₀.1 p) ζ) ∧
        (∀ n ≥ n₀, ∀ τ ∈ Icc (0 : ℝ) 1, |τ - τ₀.1| < δ →
          HmLe N P (m - 1) (fun p => (ptn n).R (timeI (s0n n) se τ) (g τ₀.1) p -
            pt.R (timeI s0 se τ) (g τ₀.1) p) (ε / 2)) := by
      intro τ₀
      obtain ⟨δ_g, hδg_pos, hδg⟩ := hg_cont τ₀.1 τ₀.2 ζ hζ_pos
      obtain ⟨hlo0, hhi0, _, _, _, _, _, _⟩ := hlim (timeI s0 se τ₀.1) (htime_mem τ₀.1 τ₀.2)
      have hlam0_pos : 0 < cf.lam (timeI s0 se τ₀.1) := lt_of_lt_of_le hlam₀ hlo0
      obtain ⟨K₀, M, μ, hK₀_1, hM_2, hμ_pos, hlam_le_μ, hμ_le, hdiv_ge, hdiv_le, hMeq, _⟩ :=
        rational_rescale_params hN hlam0_pos
      have hM_ge1 : 1 ≤ M := by omega
      have hμ_2Q : μ ≤ 2 * Q ^ (3000 : ℝ) :=
        hμ_le.trans (by linarith [mul_le_mul_of_nonneg_left hhi0 (show (0 : ℝ) ≤ 3 / 2 by norm_num), Real.rpow_pos_of_pos hQ_pos (3000 : ℝ)])
      have hper_sc : ∀ {α : Type} {f : ℝ × ℝ → α}, PerX (N : ℝ) f → PerX (M : ℝ) (fun p => f (μ * p.1, p.2)) :=
        fun {α f} hf p => by
          dsimp only
          have harg : μ * (p.1 + 2 * π * (M : ℝ)) = μ * p.1 + ((K₀ : ℤ) : ℝ) * (2 * π * (N : ℝ)) := by
            rw [hMeq]; push_cast; field_simp [hμ_pos.ne']
          rw [harg]
          exact (show Function.Periodic (fun x => f (x, p.2)) (2 * π * (N : ℝ)) from fun x => hf (x, p.2)).int_mul K₀ (μ * p.1)
      set s_m : ℝ := √(K₀ : ℝ) * max (μ ^ m / √μ) (1 / √μ)
      set r_m1 : ℝ := (√(K₀ : ℝ))⁻¹ * max (√μ) (√μ / μ ^ (m - 1))
      have hsm_nn : 0 ≤ s_m := mul_nonneg (Real.sqrt_nonneg _) (le_trans (by positivity) (le_max_right _ _))
      have hrm1_pos : 0 < r_m1 := mul_pos (inv_pos.2 (Real.sqrt_pos.2 (by exact_mod_cast (by omega : 0 < K₀))))
        (lt_of_lt_of_le (Real.sqrt_pos.2 hμ_pos) (le_max_left _ _))
      let gμ : ℝ × ℝ → ℝ := fun p => g τ₀.1 (μ * p.1, p.2)
      have hgμ_gr : HmGraph M P m gμ (s_m * (|B| + 1)) := by
        have hup := hmLeJ_rescale_up hP hN_pos hμ_pos hK₀_1 (hg_gr_abs τ₀.1 τ₀.2).per (hg_gr_abs τ₀.1 τ₀.2).bound
        rw [← hMeq] at hup
        exact ⟨hper_sc (hg_gr_abs τ₀.1 τ₀.2).per,
          (hg_gr_abs τ₀.1 τ₀.2).c1.comp ((contDiff_const.mul contDiff_fst).prodMk contDiff_snd).contDiffOn fun _ h => ⟨trivial, h.2⟩,
          hup⟩
      -- 1. `linF_cont_Hm` at `Λ = 2` for `gμ`:
      obtain ⟨δ_lin, hδlin_pos, hLin⟩ := hLinC hM_ge1 hk_l (by positivity) hgμ_gr (show 0 < ε / (8 * r_m1) by positivity)
      -- 2. `flatL_cont_Hm` at `Λ_fl` for `g τ₀`:
      obtain ⟨δ_fl, hδfl_pos, hFl⟩ := flatL_cont_Hm ϱ hP hm hΛfl_ge1 hN (by positivity) (hg_gr_abs τ₀.1 τ₀.2)
        (show 0 < ε / 8 by positivity)
      -- 3. `csm` convergence for `(csm_n - csm) * dx (g τ₀)`:
      obtain ⟨n_csm, hn_csm⟩ := hcsm_tend (ε / (8 * C_cm * (|B| + 1))) (by positivity)
      -- 4. Continuity of `lam` at `τ₀`:
      obtain ⟨δ_l, hδl_pos, hδl⟩ := Metric.continuousOn_iff.1 hlamτ_cont τ₀.1 τ₀.2 (cf.lam (timeI s0 se τ₀.1) / 12) (by positivity)
      -- 5. Shear-term `-(lam * Bhat) * dx ((y + Z) * g τ₀)` tolerance:
      let S_μ : ℝ := (max 1 μ) ^ (m + 2)
      have hSμ_pos : 0 < S_μ := by dsimp only [S_μ]; positivity
      let M_sh : ℝ := C_cm * ((Q ^ (3000 : ℝ) + Q ^ (2000 : ℝ)) * (max P.hi 1 + Q ^ (-P_in) + 1) +
        Q ^ (3000 : ℝ) * Q ^ (2000 : ℝ)) * (2 * (|B| + 1)) + 1
      have hMsh_pos : 0 < M_sh := by dsimp only [M_sh]; positivity
      let η_c : ℝ := min (min (cf.lam (timeI s0 se τ₀.1) / 12) (μ * δ_lin))
        (min (min (δ_lin / S_μ) δ_fl) (ε / (8 * M_sh)))
      have hηc_pos : 0 < η_c := lt_min (lt_min (by positivity) (by positivity))
        (lt_min (lt_min (by positivity) hδfl_pos) (by positivity))
      obtain ⟨n_c, hn_c⟩ := hconv η_c hηc_pos
      refine ⟨min δ_g δ_l, lt_min hδg_pos hδl_pos, max n_csm n_c,
        fun τ hτ hd => hδg τ hτ (hd.trans_le (min_le_left _ _)),
        fun n hn τ hτ hd => ?_⟩
      set s := timeI s0 se τ
      set sn := timeI (s0n n) se τ
      have hs : s ∈ Icc s0 se := htime_mem τ hτ
      have hsn : sn ∈ Icc (s0n n) se := htimen_mem n τ hτ
      obtain ⟨hlo, hhi, hBh, hB, hΦp, hΦc, hZp, hZc⟩ := hlim s hs
      obtain ⟨hlon, hhin, hBhn, hBn, hΦpn, hΦcn, hZpn, hZcn⟩ := hseq n sn hsn
      obtain ⟨hld, hBhd, hBd, hΦd, hZd, _⟩ := hn_c n ((le_max_right _ _).trans hn) τ hτ
      have hlam_t_close : |cf.lam s - cf.lam (timeI s0 se τ₀.1)| < cf.lam (timeI s0 se τ₀.1) / 12 := by
        have := hδl τ hτ (by rw [Real.dist_eq]; exact hd.trans_le (min_le_right _ _)); rwa [Real.dist_eq] at this
      have hlam_n_close : |(cfn n).lam sn - cf.lam s| ≤ cf.lam (timeI s0 se τ₀.1) / 12 :=
        hld.trans ((min_le_left _ _).trans (min_le_left _ _))
      have hlm_lo : (2 : ℝ)⁻¹ ≤ cf.lam s / μ := by
        have h1 : (11 / 12) * cf.lam (timeI s0 se τ₀.1) ≤ cf.lam s := by linarith [(abs_lt.1 hlam_t_close).1]
        rw [inv_eq_one_div, div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) hμ_pos]; linarith
      have hlm_hi : cf.lam s / μ ≤ 2 := by
        have h1 : cf.lam s ≤ (13 / 12) * cf.lam (timeI s0 se τ₀.1) := by linarith [(abs_lt.1 hlam_t_close).2]
        rw [div_le_iff₀ hμ_pos]; linarith
      have hlmn_lo : (2 : ℝ)⁻¹ ≤ (cfn n).lam sn / μ := by
        have h1 : (10 / 12) * cf.lam (timeI s0 se τ₀.1) ≤ (cfn n).lam sn := by
          linarith [(abs_lt.1 hlam_t_close).1, (abs_le.1 hlam_n_close).1]
        rw [inv_eq_one_div, div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) hμ_pos]; linarith
      have hlmn_hi : (cfn n).lam sn / μ ≤ 2 := by
        have h1 : (cfn n).lam sn ≤ (14 / 12) * cf.lam (timeI s0 se τ₀.1) := by
          linarith [(abs_lt.1 hlam_t_close).2, (abs_le.1 hlam_n_close).2]
        rw [div_le_iff₀ hμ_pos]; linarith
      have hsc_ε : S_μ * Q ^ (-P_in) ≤ ε_req := hscale_cm μ hμ_pos hμ_2Q
      have hsc_Φ : ∀ {G : ℝ × ℝ → ℝ × ℝ}, FieldCmLe (m + 2) G (Q ^ (-P_in)) →
          FieldCmLe (m + 2) (fun p => G (μ * p.1, p.2)) 2 := fun hG => by
        have h1 := fieldCmLe_scaleX μ hG
        rw [abs_of_pos hμ_pos] at h1
        exact ⟨h1.1, fun r hr z => (h1.2 r hr z).trans (hsc_ε.trans ((min_le_left _ _).trans (by norm_num)))⟩
      have hsc_Z : ∀ {G : ℝ × ℝ → ℝ}, CmLe P (m + 2) G (Q ^ (-P_in)) →
          CmLe P (m + 2) (fun p => G (μ * p.1, p.2)) ε_l := fun hG => by
        have h1 := cmLe_scaleX hP (c := μ) hG
        rw [abs_of_pos hμ_pos] at h1
        exact cmLe_mono_C (hsc_ε.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
          ((min_le_right _ _).trans (min_le_left _ _))))) h1
      have hΦd_μ : FieldCmLe (m + 2) (fun p => Φn n sn (μ * p.1, p.2) - Φ s (μ * p.1, p.2)) δ_lin := by
        have h1 := fieldCmLe_scaleX μ hΦd
        rw [abs_of_pos hμ_pos] at h1
        refine ⟨h1.1, fun r hr z => (h1.2 r hr z).trans ?_⟩
        have hle : η_c ≤ δ_lin / S_μ := ((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
        have h2 := (le_div_iff₀ hSμ_pos).1 hle
        dsimp only [S_μ] at h2 ⊢; linarith
      have hZd_μ : CmLe P (m + 2) (fun p => Zn n sn (μ * p.1, p.2) - Z s (μ * p.1, p.2)) δ_lin := by
        have h1 := cmLe_scaleX hP (c := μ) hZd
        rw [abs_of_pos hμ_pos] at h1
        refine cmLe_mono_C ?_ h1
        have hle : η_c ≤ δ_lin / S_μ := ((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
        have h2 := (le_div_iff₀ hSμ_pos).1 hle
        dsimp only [S_μ] at h2 ⊢; linarith
      have hld_μ : |(cfn n).lam sn / μ - cf.lam s / μ| ≤ δ_lin := by
        rw [← sub_div, abs_div, abs_of_pos hμ_pos, div_le_iff₀ hμ_pos]
        have hle := hld.trans ((min_le_left _ _).trans (min_le_right _ _)); linarith
      -- Term 1: `linF(lam_n/μ, 0, Φ̃_n, Z̃_n, gμ) - linF(lam/μ, 0, Φ̃, Z̃, gμ)` rescaled back!
      have hlin_μ := hLin (Bhat₁ := 0) (Bhat₂ := 0) hlmn_lo hlmn_hi hlm_lo hlm_hi (by norm_num) (by norm_num)
        (hper_sc hΦpn) (hper_sc hΦp) (hsc_Φ hΦcn) (hsc_Φ hΦc)
        (hper_sc hZpn) (hper_sc hZp) (hsc_Z hZcn) (hsc_Z hZc)
        hld_μ (by simpa using hδlin_pos.le) hΦd_μ hZd_μ
      have hper_b : ∀ {α : Type} {f : ℝ × ℝ → α}, PerX (N : ℝ) f → PerX ((N : ℝ) / μ) (fun p => f (μ * p.1, p.2)) :=
        fun {α f} hf p => by
          dsimp only; rw [show μ * (p.1 + 2 * π * ((N : ℝ) / μ)) = μ * p.1 + 2 * π * (N : ℝ) by field_simp [hμ_pos.ne']]
          exact hf (μ * p.1, p.2)
      have hlin_per : ∀ (lam' : ℝ) (Φ' : ℝ × ℝ → ℝ × ℝ) (Z' : ℝ × ℝ → ℝ),
          PerX (N : ℝ) Φ' → PerX (N : ℝ) Z' → Differentiable ℝ Φ' →
          PerX ((N : ℝ) / μ) (linF ϱ k P (lam' / μ) 0 (fun p => Φ' (μ * p.1, p.2)) (fun p => Z' (μ * p.1, p.2)) gμ) :=
        fun lam' Φ' Z' hΦp' hZp' _ a => by
          dsimp only [linF, gμ]
          have hZp'b : ∀ q : ℝ × ℝ, Z' (μ * (q.1 + 2 * π * ((N : ℝ) / μ)), q.2) = Z' (μ * q.1, q.2) := hper_b hZp'
          have hΦp'b : ∀ q : ℝ × ℝ, Φ' (μ * (q.1 + 2 * π * ((N : ℝ) / μ)), q.2) = Φ' (μ * q.1, q.2) := hper_b hΦp'
          have hgp : ∀ q : ℝ × ℝ, g τ₀.1 (μ * (q.1 + 2 * π * ((N : ℝ) / μ)), q.2) = g τ₀.1 (μ * q.1, q.2) :=
            hper_b (hg_gr_abs τ₀.1 τ₀.2).per
          have hAZp : PerX ((N : ℝ) / μ) (graphAZ ϱ k P (lam' / μ) 0 (fun p => Φ' (μ * p.1, p.2)) (fun p => Z' (μ * p.1, p.2))) := fun q => by
            dsimp only [graphAZ, graphA]
            have hv1 := congrArg Prod.fst (graphVel_perX ϱ k P ((N : ℝ) / μ) (lam := lam' / μ) (hper_b hZp') q)
            dsimp only [graphVel] at hv1
            rw [hv1, hZp'b q, hΦp'b (q.1, q.2 + Z' (μ * q.1, q.2))]
          have hprod_p : PerX ((N : ℝ) / μ) (fun q => graphAZ ϱ k P (lam' / μ) 0 (fun p => Φ' (μ * p.1, p.2))
              (fun p => Z' (μ * p.1, p.2)) q * g τ₀.1 (μ * q.1, q.2)) := fun q => by
            dsimp only; rw [hAZp q, hgp q]
          have hdxp : deriv (fun x => graphAZ ϱ k P (lam' / μ) 0 (fun p => Φ' (μ * p.1, p.2))
                (fun p => Z' (μ * p.1, p.2)) (x, a.2) * g τ₀.1 (μ * x, a.2)) (a.1 + 2 * π * ((N : ℝ) / μ)) =
              deriv (fun x => graphAZ ϱ k P (lam' / μ) 0 (fun p => Φ' (μ * p.1, p.2))
                (fun p => Z' (μ * p.1, p.2)) (x, a.2) * g τ₀.1 (μ * x, a.2)) a.1 := by
            have hfn : (fun x => graphAZ ϱ k P (lam' / μ) 0 (fun p => Φ' (μ * p.1, p.2))
                  (fun p => Z' (μ * p.1, p.2)) (x, a.2) * g τ₀.1 (μ * x, a.2)) =
                fun x => graphAZ ϱ k P (lam' / μ) 0 (fun p => Φ' (μ * p.1, p.2))
                  (fun p => Z' (μ * p.1, p.2)) (x + 2 * π * ((N : ℝ) / μ), a.2) *
                  g τ₀.1 (μ * (x + 2 * π * ((N : ℝ) / μ)), a.2) := funext fun x => (hprod_p (x, a.2)).symm
            have hsh := deriv_comp_add_const (fun x => graphAZ ϱ k P (lam' / μ) 0 (fun p => Φ' (μ * p.1, p.2))
              (fun p => Z' (μ * p.1, p.2)) (x, a.2) * g τ₀.1 (μ * x, a.2)) (2 * π * ((N : ℝ) / μ)) a.1
            rw [← hfn] at hsh; exact hsh.symm
          have hdxTp : dxT ϱ k (lam' / μ) P (fun p => Z' (μ * p.1, p.2)) (fun p => P.p p.2 * g τ₀.1 (μ * p.1, p.2))
                (a.1 + 2 * π * ((N : ℝ) / μ), a.2) =
              dxT ϱ k (lam' / μ) P (fun p => Z' (μ * p.1, p.2)) (fun p => P.p p.2 * g τ₀.1 (μ * p.1, p.2)) a :=
            dxT_perX ϱ k (lam' / μ) ((N : ℝ) / μ) P (hper_b hZp') (fun q => by dsimp only; rw [hgp q]) a
          have hdivp : divΦ (lam' / μ) (fun p => Φ' (μ * p.1, p.2))
                (a.1 + 2 * π * ((N : ℝ) / μ), a.2 + Z' (μ * (a.1 + 2 * π * ((N : ℝ) / μ)), a.2)) =
              divΦ (lam' / μ) (fun p => Φ' (μ * p.1, p.2)) (a.1, a.2 + Z' (μ * a.1, a.2)) := by
            dsimp only [divΦ]
            have hfn : (fun z : ℝ × ℝ => Φ' (μ * z.1, z.2)) =
                fun z => Φ' (μ * (z + (2 * π * ((N : ℝ) / μ), (0 : ℝ))).1, (z + (2 * π * ((N : ℝ) / μ), (0 : ℝ))).2) :=
              funext fun z => by
                have hz : (z + (2 * π * ((N : ℝ) / μ), (0 : ℝ))) = (z.1 + 2 * π * ((N : ℝ) / μ), z.2) := by ext <;> simp
                rw [hz]; exact (hΦp'b z).symm
            rw [hZp'b a]
            have hfd := fderiv_comp_add_right (𝕜 := ℝ) (f := fun z : ℝ × ℝ => Φ' (μ * z.1, z.2))
              (a := (2 * π * ((N : ℝ) / μ), (0 : ℝ))) (x := (a.1, a.2 + Z' (μ * a.1, a.2)))
            rw [← hfn] at hfd
            have hfd' : fderiv ℝ (fun z : ℝ × ℝ => Φ' (μ * z.1, z.2)) (a.1 + 2 * π * ((N : ℝ) / μ), a.2 + Z' (μ * a.1, a.2)) =
                fderiv ℝ (fun z : ℝ × ℝ => Φ' (μ * z.1, z.2)) (a.1, a.2 + Z' (μ * a.1, a.2)) := by
              simpa only [Prod.mk_add_mk, add_zero] using hfd.symm
            rw [hfd']
          rw [hdxp, hdxTp, hdivp, hgp a]
      have hΦ_d : Differentiable ℝ (Φ s) := (hΦc.1.of_le (by exact_mod_cast (by omega : 1 ≤ m + 2))).differentiable one_ne_zero
      have hΦn_d : Differentiable ℝ (Φn n sn) := (hΦcn.1.of_le (by exact_mod_cast (by omega : 1 ≤ m + 2))).differentiable one_ne_zero
      rw [hMeq] at hlin_μ
      have hT1_raw := hmLeJ_rescale_down hP hN_pos hμ_pos hK₀_1
        (fun a => by
          change linF ϱ k P ((cfn n).lam sn / μ) 0 (fun p => Φn n sn (μ * p.1, p.2)) (fun p => Zn n sn (μ * p.1, p.2)) gμ
              (a.1 + 2 * π * ((N : ℝ) / μ), a.2) -
            linF ϱ k P (cf.lam s / μ) 0 (fun p => Φ s (μ * p.1, p.2)) (fun p => Z s (μ * p.1, p.2)) gμ
              (a.1 + 2 * π * ((N : ℝ) / μ), a.2) = _
          rw [hlin_per _ _ _ hΦpn hZpn hΦn_d a, hlin_per _ _ _ hΦp hZp hΦ_d a]) hlin_μ
      have hT1 : HmLe N P (m - 1) (fun p =>
          linF ϱ k P ((cfn n).lam sn / μ) 0 (fun q => Φn n sn (μ * q.1, q.2)) (fun q => Zn n sn (μ * q.1, q.2)) gμ (p.1 / μ, p.2) -
          linF ϱ k P (cf.lam s / μ) 0 (fun q => Φ s (μ * q.1, q.2)) (fun q => Z s (μ * q.1, q.2)) gμ (p.1 / μ, p.2)) (ε / 8) := by
        refine hmLe_mono_C' hP (by positivity) ?_ hT1_raw
        change r_m1 * (ε / (8 * r_m1)) ≤ ε / 8
        have heq : r_m1 * (ε / (8 * r_m1)) = ε / 8 := by field_simp [hrm1_pos.ne']
        exact heq.le
      -- Term 2: `-(lam_n * Bhat_n) * dx((y + Z_n) * g0) + (lam * Bhat) * dx((y + Z) * g0)`:
      have hT2 : HmLe N P (m - 1) (fun p =>
          -((cfn n).lam sn * (cfn n).Bhat sn) * deriv (fun x => (p.2 + Zn n sn (x, p.2)) * g τ₀.1 (x, p.2)) p.1 +
          (cf.lam s * cf.Bhat s) * deriv (fun x => (p.2 + Z s (x, p.2)) * g τ₀.1 (x, p.2)) p.1) (ε / 8) :=
        shear_dx_diff_hmLe hP hm hCcm_pos hCmHm hN hQ hlam₀ hηc_pos hMsh_pos
          hlon hhin hlo hhi hBh hZpn hZcn hZp hZc hld hBhd hZd (hg_gr_abs τ₀.1 τ₀.2)
          rfl ((min_le_right _ _).trans (min_le_right _ _))
      -- Term 3: `flatL_n(g0) - flatL(g0)`:
      have hT3 : HmLe N P (m - 1) (fun p => -(flatL ϱ P ((cfn n).lam sn) ((cfn n).B sn) (g τ₀.1) p -
          flatL ϱ P (cf.lam s) (cf.B s) (g τ₀.1) p)) (ε / 8) := by
        have hfl_b := hFl (hΛfl_inv.trans hlon) (hhin.trans hΛfl_Q3) (hΛfl_inv.trans hlo) (hhi.trans hΛfl_Q3)
          (hBn.trans hΛfl_Q2) (hB.trans hΛfl_Q2)
          (hld.trans (((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_right _ _)))
          (hBd.trans (((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_right _ _)))
        have hneg := Nonlinear.HmLe_smul (-1 : ℝ) hfl_b
        rw [abs_neg, abs_one, one_mul] at hneg
        exact hmLe_congr_E' hN_pos hP (fun p _ => by ring) hneg
      -- Term 4: `(ptn.csm - pt.csm) * dx (g0)`:
      have hT4 : HmLe N P (m - 1) (fun p => ((ptn n).csm sn p - pt.csm s p) * dx (g τ₀.1) p) (ε / 8) := by
        have hcsm_d := hn_csm n ((le_max_left _ _).trans hn) τ hτ
        have hcsm_p : PerX N (fun p => (ptn n).csm sn p - pt.csm s p) := fun p => by
          dsimp only; rw [((hptn_ok n).csm_bd sn hsn).1 p, (hpt_ok.csm_bd s hs).1 p]
        have hdx_g := hmLe_dx hP hN_pos (by omega : 1 ≤ m) (hg_gr_abs τ₀.1 τ₀.2).per (hg_gr_abs τ₀.1 τ₀.2).c1 (hg_gr_abs τ₀.1 τ₀.2).bound
        have hp := hCmHm (N : ℝ) _ _ _ _ hN_pos (by positivity) (by positivity) hcsm_p hcsm_d hdx_g
        refine hmLe_mono_C' hP (by positivity) ?_ hp
        have heq : C_cm * (ε / (8 * C_cm * (|B| + 1))) * (|B| + 1) = ε / 8 := by
          field_simp [hCcm_pos.ne', (show (0 : ℝ) < |B| + 1 by positivity).ne']
        linarith
      -- Combine Terms 1..4 via `linF_scaleX_mu` and `hlin`/`hlinn`!
      have hAZ0_ok : ∀ (lam' : ℝ) (Φ' : ℝ × ℝ → ℝ × ℝ) (Z' : ℝ × ℝ → ℝ),
          0 < lam' → lam' ≤ Q ^ (3000 : ℝ) → (2 : ℝ)⁻¹ ≤ lam' / μ → lam' / μ ≤ 2 →
          PerX N Z' → CmLe P (m + 2) Z' (Q ^ (-P_in)) → FieldCmLe (m + 2) Φ' (Q ^ (-P_in)) →
          CmLe P 2 (fun p => Z' (lam' * p.1, p.2)) (stripExtSmallEps hP) ∧
          ∀ a : ℝ × ℝ, a.2 ∈ P.E → DifferentiableAt ℝ (fun x => graphAZ ϱ k P (lam' / μ) 0
            (fun p => Φ' (μ * p.1, p.2)) (fun p => Z' (μ * p.1, p.2)) (x, a.2)) a.1 :=
        fun lam' Φ' Z' hlp hlhi hlm_l hlm_h hZp' hZc' hΦc' => by
          have hsc := cmLe_scaleX hP (c := lam') hZc'
          rw [abs_of_pos hlp] at hsc
          have hsc_e := cmLe_mono_C (hscale_cm lam' hlp (hlhi.trans (by linarith [Real.rpow_pos_of_pos hQ_pos (3000 : ℝ)]))) hsc
          refine ⟨cmLe_mono_C ((min_le_right _ _).trans (min_le_left _ _)) (cmLe_mono_order (by omega) hsc_e), fun a ha => ?_⟩
          let K' : ℕ := max 1 (Nat.ceil lam')
          have hN'_ge1 : (1 : ℝ) ≤ (K' : ℝ) * ((N : ℝ) / lam') := by
            have h1 : lam' ≤ (K' : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 (Nat.ceil lam'))
            have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
            rw [mul_div_assoc', one_le_div hlp]
            exact h1.trans (le_mul_of_one_le_right (Nat.cast_nonneg K') hN1)
          have hZt_per : PerX ((K' : ℝ) * ((N : ℝ) / lam')) (fun p => Z' (lam' * p.1, p.2)) := fun p => by
            dsimp only
            have harg : lam' * (p.1 + 2 * π * ((K' : ℝ) * ((N : ℝ) / lam'))) =
                lam' * p.1 + ((K' : ℤ) : ℝ) * (2 * π * (N : ℝ)) := by push_cast; field_simp [hlp.ne']
            rw [harg]
            exact (show Function.Periodic (fun x => Z' (x, p.2)) (2 * π * (N : ℝ)) from fun x => hZp' (x, p.2)).int_mul K' (lam' * p.1)
          have hd1 := hAZd ((K' : ℝ) * ((N : ℝ) / lam')) k (fun p => Φ' (lam' * p.1, p.2))
            (fun p => Z' (lam' * p.1, p.2)) hN'_ge1 hk_az hZt_per
            (cmLe_mono_C ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))) hsc_e)
            ((hΦc'.1.of_le (by exact_mod_cast (by omega : 1 ≤ m + 2))).comp ((contDiff_const.mul contDiff_fst).prodMk contDiff_snd))
            (a.1 / (lam' / μ), a.2) ha
          have hcomp : DifferentiableAt ℝ (fun x => graphAZ ϱ k P 1 0 (fun p => Φ' (lam' * p.1, p.2))
              (fun p => Z' (lam' * p.1, p.2)) (x / (lam' / μ), a.2)) a.1 :=
            hd1.comp (f := fun x : ℝ => x / (lam' / μ)) a.1 (differentiableAt_id.div_const (lam' / μ))
          refine hcomp.congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
          dsimp only [graphAZ, graphA]
          have hv := graphVel_scaleX ϱ k P (div_pos hlp hμ_pos).ne' (fun p => Z' (μ * p.1, p.2)) (x, a.2)
          have hZe : (fun p : ℝ × ℝ => Z' (μ * (lam' / μ * p.1), p.2)) = fun p => Z' (lam' * p.1, p.2) := by
            ext p; congr 2; field_simp [hμ_pos.ne']
          have hxe : lam' * (x / (lam' / μ)) = μ * x := by field_simp [hμ_pos.ne', hlp.ne']
          have hxe2 : μ * (lam' / μ * (x / (lam' / μ))) = μ * x := by field_simp [hμ_pos.ne', hlp.ne']
          dsimp only [graphVel] at hv
          rw [hv, hZe, hxe, hxe2]
      have hAZ1 := hAZ0_ok ((cfn n).lam sn) (Φn n sn) (Zn n sn) (lt_of_lt_of_le hlam₀ hlon) hhin hlmn_lo hlmn_hi hZpn hZcn hΦcn
      have hAZ2 := hAZ0_ok (cf.lam s) (Φ s) (Z s) (lt_of_lt_of_le hlam₀ hlo) hhi hlm_lo hlm_hi hZp hZc hΦc
      have hsum := hmLe_add' hN_pos hP (by positivity) (by positivity)
        (hmLe_add' hN_pos hP (by positivity) (by positivity) hT1 hT2)
        (hmLe_add' hN_pos hP (by positivity) (by positivity) hT3 hT4)
      refine hmLe_mono_C' hP (by positivity) (by linarith) (hmLe_congr_E' hN_pos hP (fun p hp => ?_) hsum)
      have hg0_m1 : HmGraph N P (m - 1) (g τ₀.1) (|B| + 1) :=
        ⟨(hg_gr_abs τ₀.1 τ₀.2).per, (hg_gr_abs τ₀.1 τ₀.2).c1, Nonlinear.HmLe_mono_m (Nat.sub_le m 1) (hg_gr_abs τ₀.1 τ₀.2).bound⟩
      have hl1 := hlinn n sn hsn (g τ₀.1) (|B| + 1) hg0_m1 p hp
      have hl2 := hlin s hs (g τ₀.1) (|B| + 1) hg0_m1 p hp
      have hsc1 := linF_scaleX_mu ϱ k hP hN_pos (lt_of_lt_of_le hlam₀ hlon) hμ_pos ((cfn n).Bhat sn)
        (Φn n sn) (Zn n sn) (g τ₀.1) hΦn_d hAZ1.1 hAZ1.2
        (hZcn.1.of_le (by exact_mod_cast (by omega : 1 ≤ m + 2))) (hg_gr_abs τ₀.1 τ₀.2).per (hg_gr_abs τ₀.1 τ₀.2).c1 hp
      have hsc2 := linF_scaleX_mu ϱ k hP hN_pos (lt_of_lt_of_le hlam₀ hlo) hμ_pos (cf.Bhat s)
        (Φ s) (Z s) (g τ₀.1) hΦ_d hAZ2.1 hAZ2.2
        (hZc.1.of_le (by exact_mod_cast (by omega : 1 ≤ m + 2))) (hg_gr_abs τ₀.1 τ₀.2).per (hg_gr_abs τ₀.1 τ₀.2).c1 hp
      dsimp only [gμ] at hsc1 hsc2 ⊢
      linarith
    choose δ_of hδ_pos n_of hg_c hR_c using hloc_R
    obtain ⟨F, hF_cov⟩ := isCompact_Icc.elim_finite_subcover
      (fun τ₀ : Icc (0 : ℝ) 1 => Metric.ball (τ₀ : ℝ) (δ_of τ₀))
      (fun _ => Metric.isOpen_ball)
      (fun τ hτ => mem_iUnion.2 ⟨⟨τ, hτ⟩, Metric.mem_ball_self (hδ_pos ⟨τ, hτ⟩)⟩)
    refine ⟨F.sup n_of, fun n hn τ hτ => ?_⟩
    have hmem := hF_cov hτ
    simp only [mem_iUnion] at hmem
    obtain ⟨τ₀, hτ₀F, hball⟩ := hmem
    have hdist : |τ - τ₀.1| < δ_of τ₀ := by simpa only [Metric.mem_ball, Real.dist_eq] using hball
    set s := timeI s0 se τ
    set sn := timeI (s0n n) se τ
    have hs : s ∈ Icc s0 se := htime_mem τ hτ
    have hsn : sn ∈ Icc (s0n n) se := htimen_mem n τ hτ
    have hA := hR_c τ₀ n ((Finset.le_sup hτ₀F).trans hn) τ hτ hdist
    have hdiff_per : PerX N (fun p => g τ p - g τ₀.1 p) := fun p => by
      dsimp only; rw [(hg_gr τ hτ).per p, (hg_gr τ₀.1 τ₀.2).per p]
    have hdiff_cont : ContinuousOn (fun p => g τ p - g τ₀.1 p) (univ ×ˢ P.E) :=
      (hg_gr τ hτ).c1.continuousOn.sub (hg_gr τ₀.1 τ₀.2).c1.continuousOn
    have hdiff_hm := hg_c τ₀ τ hτ hdist
    have hRn_d := ((hptn_ok n).R_bd sn hsn (m - 1) (Or.inl rfl) _ ζ hdiff_per hdiff_cont hdiff_hm).2.2
    have hR_d := (hpt_ok.R_bd s hs (m - 1) (Or.inl rfl) _ ζ hdiff_per hdiff_cont hdiff_hm).2.2
    have hB_raw := hmLe_sub' hN_pos hP (by positivity) (by positivity) hRn_d hR_d
    have hB : HmLe N P (m - 1) (fun p => (ptn n).R sn (fun q => g τ q - g τ₀.1 q) p -
        pt.R s (fun q => g τ q - g τ₀.1 q) p) (ε / 2) :=
      hmLe_mono_C' hP (by positivity) (by
        dsimp only [ζ]
        have h1 : 2 * ε_pt / (4 * (ε_pt + 1)) ≤ 1 / 2 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
        calc ε_pt * (ε / (4 * (ε_pt + 1))) + ε_pt * (ε / (4 * (ε_pt + 1)))
            = (2 * ε_pt / (4 * (ε_pt + 1))) * ε := by ring
          _ ≤ (1 / 2) * ε := mul_le_mul_of_nonneg_right h1 hε.le
          _ = ε / 2 := by ring) hB_raw
    have hsum := hmLe_add' hN_pos hP (by positivity) (by positivity) hA hB
    refine hmLe_mono_C' hP (by positivity) (by linarith) (hmLe_congr_E' hN_pos hP (fun p hp => ?_) hsum)
    have hlin1 := (hptn_ok n).R_lin sn hsn (g τ) (g τ₀.1) (-1 : ℝ) p hp
    have hlin2 := hpt_ok.R_lin s hs (g τ) (g τ₀.1) (-1 : ℝ) p hp
    have hfeq : (fun a => g τ a + (-1 : ℝ) * g τ₀.1 a) = fun q => g τ q - g τ₀.1 q := funext fun _ => by ring
    rw [hfeq] at hlin1 hlin2; linarith

/-! ### Section 4: Continuous-Curve Banach Space `C(Icc a b, CylHmSub N P m)` Helpers -/

/-- Construct an element of `C(Icc a b, CylHmSub N P m)` from an `HmContOn` curve `f` bounded in `H^m`. -/
def contCylMk {N : ℕ} (hN : 1 ≤ N) {P : Profile} (hP : P.IsStrip) {m : ℕ} {a b : ℝ}
    (f : ℝ → ℝ × ℝ → ℝ)
    (hbd : ∀ t ∈ Icc a b, ∃ B ≥ 0, HmLe N P m (f t) B)
    (hcont : HmContOn N P m (Icc a b) f) :
    C(Icc a b, CylHmSub N P m) :=
  ⟨fun t => cylHmOfFn N P m (f t.1), by
    rw [Metric.continuous_iff]
    intro t₁ ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := hcont t₁.1 t₁.2 (ε / 2) (by positivity)
    refine ⟨δ, hδ_pos, fun t ht => ?_⟩
    rw [dist_eq_norm]
    obtain ⟨B₁, hB₁, hf₁⟩ := hbd t₁.1 t₁.2
    obtain ⟨B, hB, hf⟩ := hbd t.1 t.2
    have hsub := cylHmOfFn_norm_sub_le hN hP hB hB₁ (by positivity) hf hf₁
      (hδ t.1 t.2 (by simpa only [Subtype.dist_eq, Real.dist_eq] using ht))
    linarith⟩

lemma contCylMk_apply {N : ℕ} (hN : 1 ≤ N) {P : Profile} (hP : P.IsStrip) {m : ℕ} {a b : ℝ}
    (f : ℝ → ℝ × ℝ → ℝ) (hbd : ∀ t ∈ Icc a b, ∃ B ≥ 0, HmLe N P m (f t) B)
    (hcont : HmContOn N P m (Icc a b) f) (t : Icc a b) :
    contCylMk hN hP f hbd hcont t = cylHmOfFn N P m (f t.1) := rfl

lemma contCyl_norm_le_iff {N : ℕ} {P : Profile} {m : ℕ} {a b C : ℝ} (hC : 0 ≤ C)
    (w : C(Icc a b, CylHmSub N P m)) :
    ‖w‖ ≤ C ↔ ∀ t : Icc a b, ‖w t‖ ≤ C :=
  ContinuousMap.norm_le w hC

lemma contCyl_tendsto_iff {N : ℕ} {P : Profile} {m : ℕ} {a b : ℝ}
    {wn : ℕ → C(Icc a b, CylHmSub N P m)} {w : C(Icc a b, CylHmSub N P m)} :
    Tendsto wn atTop (𝓝 w) ↔ ∀ ε > 0, ∃ n₀, ∀ n ≥ n₀, ∀ t : Icc a b, ‖wn n t - w t‖ ≤ ε := by
  rw [Metric.tendsto_atTop]
  constructor
  · intro h ε hε
    obtain ⟨n₀, hn₀⟩ := h ε hε
    refine ⟨n₀, fun n hn t => ?_⟩
    have hlt := hn₀ n hn
    rw [dist_eq_norm] at hlt
    exact (ContinuousMap.norm_coe_le_norm (wn n - w) t).trans hlt.le
  · intro h ε hε
    obtain ⟨n₀, hn₀⟩ := h (ε / 2) (by positivity)
    refine ⟨n₀, fun n hn => ?_⟩
    rw [dist_eq_norm]
    have hle : ‖wn n - w‖ ≤ ε / 2 := (ContinuousMap.norm_le (wn n - w) (by positivity)).2 (hn₀ n hn)
    linarith

lemma continuous_contCyl_eval {α E : Type*} [TopologicalSpace α] [CompactSpace α]
    [NormedAddCommGroup E] (t : α) :
    Continuous (fun w : C(α, E) => w t) := by
  refine LipschitzWith.continuous (K := 1) fun u v => ?_
  rw [edist_dist, edist_dist, ENNReal.coe_one, one_mul]
  exact ENNReal.ofReal_le_ofReal (by
    rw [dist_eq_norm, dist_eq_norm]
    exact ContinuousMap.norm_coe_le_norm (u - v) t)

/-- Closedness of uniform `H^{m'}` ball inside `C(Icc a b, CylHmSub N P m)`. -/
theorem isClosed_contCyl_hmLe {N : ℕ} (hN : 1 ≤ N) {P : Profile} (hP : P.IsStrip)
    {m m' : ℕ} (hm : 2 ≤ m) {a b B : ℝ} :
    IsClosed {w : C(Icc a b, CylHmSub N P m) | ∀ t : Icc a b, HmLe (N : ℝ) P m' (cylHmRep (w t)) B} := by
  have hset : {w : C(Icc a b, CylHmSub N P m) | ∀ t : Icc a b, HmLe (N : ℝ) P m' (cylHmRep (w t)) B} =
      ⋂ t : Icc a b, (fun w : C(Icc a b, CylHmSub N P m) => w t) ⁻¹'
        {v : CylHmSub N P m | HmLe (N : ℝ) P m' (cylHmRep v) B} := by
    ext w; simp
  rw [hset]
  exact isClosed_iInter fun t =>
    (isClosed_cylHmSub_hmLe hN hP hm).preimage (continuous_contCyl_eval t)

/-- Closedness of uniform `OddGraph` subspace inside `C(Icc a b, CylHmSub N P m)`. -/
theorem isClosed_contCyl_oddGraph {N : ℕ} (hN : 1 ≤ N) {P : Profile} (hP : P.IsStrip)
    {m : ℕ} (hm : 2 ≤ m) {a b : ℝ} :
    IsClosed {w : C(Icc a b, CylHmSub N P m) | ∀ t : Icc a b, OddGraph (cylHmRep (w t))} := by
  have hset : {w : C(Icc a b, CylHmSub N P m) | ∀ t : Icc a b, OddGraph (cylHmRep (w t))} =
      ⋂ t : Icc a b, (fun w : C(Icc a b, CylHmSub N P m) => w t) ⁻¹'
        {v : CylHmSub N P m | OddGraph (cylHmRep v)} := by
    ext w; simp
  rw [hset]
  exact isClosed_iInter fun t =>
    (isClosed_cylHmSub_oddGraph hN hP hm).preimage (continuous_contCyl_eval t)

end SQG.NonlinClose

