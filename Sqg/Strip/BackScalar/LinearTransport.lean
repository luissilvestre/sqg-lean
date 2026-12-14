/-
Characteristic flow `affFlow` and linear transport solver for velocities of the form
`v(t, p) = (2 χ(t) p.1 + b_*(t) p.2, 0) + V_bd(t, p)` on `[0, t0] × ℝ²`,
obtained by conjugating with the explicit invertible affine flow `phiAffCLM`.

Provides:
1. `affFlow`: global flow on `[0, t0] × ℝ²`, `ContDiff ℝ m` in space, `ContDiffOn ℝ 1` in `(t, p)`.
2. `solveHomTransport`: homogeneous backward transport `𝒯 W = 0`, `W(t0) = W_T`, preserving `[0, 1]`.
3. `norm_iteratedFDeriv_affFlow_le`: unweighted quantitative `C^m` growth bound
   `‖iteratedFDeriv ℝ r (affFlow ... s t) p‖ ≤ C_r * exp (c_r * Λ * t0)` depending ONLY on
   `Λ ≥ ‖L_aff‖ + ‖D V_bd‖` and `B ≥ ‖V_bd‖_{C^m}` (independent of `exp(l)`!).

Zero `sorry`, strictly standard Lean axioms.
-/
import Sqg.Strip.BackScalar.AffineFlow
import Sqg.Strip.BackScalar.FlowRegularity

open Real Set MeasureTheory Filter Topology
open scoped ContDiff NNReal

local notation "I" => unitInterval

noncomputable section

namespace SQG.BackScalar

/-! ### Part 1: Pulled-back bounded velocity `pullbackVel` -/

/-- The bounded velocity `V_bd` pulled back by the explicit affine flow `Φ_aff(t)`:
`Ṽ(t, ξ) = Φ_aff(t)⁻¹ (V_bd(t, Φ_aff(t) ξ))`. -/
def pullbackVel (M F : ℝ → Mat2) (V_bd : ℝ → ℝ × ℝ → ℝ × ℝ) (t : ℝ) (ξ : ℝ × ℝ) : ℝ × ℝ :=
  phiAffInvCLM M F t (V_bd t (phiAffCLM M F t ξ))

/-- `pullbackVel M F V_bd` satisfies `BoundedVel t0 m B_pull` for some `B_pull ≥ 0`. -/
lemma boundedVel_pullbackVel {K : OldConsts} {τ : ℝ} {lv : Level} {M F : ℝ → Mat2} {b0 : ℝ → ℝ}
    (hold : OldHyp K τ lv M F b0) {t0 B : ℝ} (ht0_pos : 0 < t0) (ht0_le : t0 ≤ lv.T)
    {m : ℕ} {V_bd : ℝ → ℝ × ℝ → ℝ × ℝ} (hV : BoundedVel t0 m B V_bd) :
    ∃ B_pull : ℝ, BoundedVel t0 m B_pull (pullbackVel M F V_bd) := by
  have hT_nn : 0 ≤ lv.T := ht0_pos.le.trans ht0_le
  have hsub : Icc 0 t0 ⊆ Icc 0 lv.T := Icc_subset_Icc_right ht0_le
  have hphi_cont : ContinuousOn (phiAffCLM M F) (Icc 0 t0) :=
    (continuousOn_phiAffCLM hold hT_nn).mono hsub
  have hphiInv_cont : ContinuousOn (phiAffInvCLM M F) (Icc 0 t0) :=
    (continuousOn_phiAffInvCLM hold hT_nn).mono hsub
  obtain ⟨M1, hM1⟩ := isCompact_Icc.exists_bound_of_continuousOn hphi_cont
  obtain ⟨M2, hM2⟩ := isCompact_Icc.exists_bound_of_continuousOn hphiInv_cont
  let M1' : ℝ := max 1 M1
  let M2' : ℝ := max 1 M2
  have hM1'_ge1 : 1 ≤ M1' := le_max_left _ _
  have hM2'_ge1 : 1 ≤ M2' := le_max_left _ _
  let B_pull : ℝ := M2' * B * M1' ^ m
  refine ⟨B_pull, by dsimp [B_pull]; have := hV.B_nonneg; positivity, ?_, ?_, ?_⟩
  · intro t ht
    exact (phiAffInvCLM M F t).contDiff.comp ((hV.smooth t ht).comp (phiAffCLM M F t).contDiff)
  · intro r hr
    -- Express `iteratedFDeriv ℝ r (pullbackVel M F V_bd t) ξ` explicitly via `comp_left` and `comp_right`!
    have hcongr : EqOn (fun a : ℝ × (ℝ × ℝ) => iteratedFDeriv ℝ r (pullbackVel M F V_bd a.1) a.2)
        (fun a => (phiAffInvCLM M F a.1).compContinuousMultilinearMap
          ((iteratedFDeriv ℝ r (V_bd a.1) (phiAffCLM M F a.1 a.2)).compContinuousLinearMap
            fun _ => phiAffCLM M F a.1))
        (Icc 0 t0 ×ˢ univ) := by
      rintro ⟨t, ξ⟩ ⟨ht, -⟩
      have hcd1 : ContDiff ℝ m (V_bd t ∘ phiAffCLM M F t) :=
        (hV.smooth t ht).comp (phiAffCLM M F t).contDiff
      have h1 := (phiAffInvCLM M F t).iteratedFDeriv_comp_left (f := V_bd t ∘ phiAffCLM M F t)
        (hcd1.contDiffAt (x := ξ)) (show (r : WithTop ℕ∞) ≤ m by exact_mod_cast hr)
      have h2 := (phiAffCLM M F t).iteratedFDeriv_comp_right (f := V_bd t)
        (hV.smooth t ht) ξ (show (r : WithTop ℕ∞) ≤ m by exact_mod_cast hr)
      change iteratedFDeriv ℝ r ((phiAffInvCLM M F t) ∘ (V_bd t ∘ phiAffCLM M F t)) ξ = _
      rw [h1, h2]
    refine ContinuousOn.congr ?_ hcongr
    -- Continuity of `(t, ξ) ↦ L(t).compCMM ((T(t, ξ)).compCLM (fun _ => A(t)))`
    have hT_cont : ContinuousOn (fun a : ℝ × (ℝ × ℝ) =>
        iteratedFDeriv ℝ r (V_bd a.1) (phiAffCLM M F a.1 a.2)) (Icc 0 t0 ×ˢ univ) := by
      refine (hV.cont r hr).comp (f := fun a : ℝ × (ℝ × ℝ) => (a.1, phiAffCLM M F a.1 a.2)) ?_
        (fun a ha => ⟨ha.1, mem_univ _⟩)
      exact continuousOn_fst.prodMk
        ((hphi_cont.comp continuousOn_fst (fun (a : ℝ × (ℝ × ℝ)) (ha : a ∈ Icc 0 t0 ×ˢ univ) => ha.1)).clm_apply continuousOn_snd)
    -- Step A: `(T, A) ↦ T.compContinuousLinearMap (fun _ => A)` is continuous (multilinear/polynomial!)
    -- Prove continuity directly via `Metric.continuousOn_iff` or `Continuous.compContinuousMultilinearMap`!
    -- Even easier: `(T, A) ↦ T.compCLM (fun _ => A)` is continuous on finite-dim `ℝ²` by basis evaluation!
    -- Wait: in Mathlib, `ContinuousMultilinearMap.compContinuousLinearMapL` is a continuous multilinear map,
    -- or directly: `fderiv` / `iteratedFDeriv` norm bound on `T₁ ∘ A₁ - T₀ ∘ A₀` is 15 lines!
    rw [Metric.continuousOn_iff]
    rintro ⟨t₀, ξ₀⟩ ⟨ht₀, -⟩ ε hε
    set T₀ := iteratedFDeriv ℝ r (V_bd t₀) (phiAffCLM M F t₀ ξ₀)
    set A₀ := phiAffCLM M F t₀
    set L₀ := phiAffInvCLM M F t₀
    have hA_cont : ContinuousWithinAt (fun a : ℝ × (ℝ × ℝ) => phiAffCLM M F a.1) (Icc 0 t0 ×ˢ univ) (t₀, ξ₀) :=
      (hphi_cont.comp continuousOn_fst (fun (a : ℝ × (ℝ × ℝ)) (ha : a ∈ Icc 0 t0 ×ˢ univ) => ha.1)) (t₀, ξ₀) ⟨ht₀, mem_univ _⟩
    have hL_cont : ContinuousWithinAt (fun a : ℝ × (ℝ × ℝ) => phiAffInvCLM M F a.1) (Icc 0 t0 ×ˢ univ) (t₀, ξ₀) :=
      (hphiInv_cont.comp continuousOn_fst (fun (a : ℝ × (ℝ × ℝ)) (ha : a ∈ Icc 0 t0 ×ˢ univ) => ha.1)) (t₀, ξ₀) ⟨ht₀, mem_univ _⟩
    have hT_c := hT_cont (t₀, ξ₀) ⟨ht₀, mem_univ _⟩
    -- Telescoping: `‖L ∘ (T ∘ A^r) - L₀ ∘ (T₀ ∘ A₀^r)‖ ≤ ‖L - L₀‖ * ‖T ∘ A^r‖ + ‖L₀‖ * ‖T - T₀‖ * ‖A‖^r + ‖L₀‖ * ‖T₀‖ * r * M1'^(r-1) * ‖A - A₀‖`!
    let K_all : ℝ := M2' * (B + 1) * M1' ^ r * (r + 1)
    have hK_pos : 0 < K_all := by dsimp [K_all]; have := hV.B_nonneg; positivity
    let η : ℝ := ε / (3 * K_all)
    have hη : 0 < η := by positivity
    obtain ⟨δ₁, hδ₁, hL_cl⟩ := Metric.continuousWithinAt_iff.mp hL_cont (min 1 η) (lt_min one_pos hη)
    obtain ⟨δ₂, hδ₂, hT_cl⟩ := Metric.continuousWithinAt_iff.mp hT_c (min 1 η) (lt_min one_pos hη)
    obtain ⟨δ₃, hδ₃, hA_cl⟩ := Metric.continuousWithinAt_iff.mp hA_cont (min 1 η) (lt_min one_pos hη)
    refine ⟨min δ₁ (min δ₂ δ₃), lt_min hδ₁ (lt_min hδ₂ hδ₃), ?_⟩
    rintro ⟨t, ξ⟩ ⟨ht, -⟩ hdist
    have hL_d : ‖phiAffInvCLM M F t - L₀‖ < η := by
      have := hL_cl ⟨ht, mem_univ _⟩ (hdist.trans_le (min_le_left _ _))
      rw [dist_eq_norm] at this; exact this.trans_le (min_le_right _ _)
    have hT_d : ‖iteratedFDeriv ℝ r (V_bd t) (phiAffCLM M F t ξ) - T₀‖ < η := by
      have := hT_cl ⟨ht, mem_univ _⟩ (hdist.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
      rw [dist_eq_norm] at this; exact this.trans_le (min_le_right _ _)
    have hA_d : ‖phiAffCLM M F t - A₀‖ < η := by
      have := hA_cl ⟨ht, mem_univ _⟩ (hdist.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
      rw [dist_eq_norm] at this; exact this.trans_le (min_le_right _ _)
    set T := iteratedFDeriv ℝ r (V_bd t) (phiAffCLM M F t ξ)
    set A := phiAffCLM M F t
    set L := phiAffInvCLM M F t
    have hA_bd : ‖A‖ ≤ M1' := (hM1 t ht).trans (le_max_right _ _)
    have hA0_bd : ‖A₀‖ ≤ M1' := (hM1 t₀ ht₀).trans (le_max_right _ _)
    have hL0_bd : ‖L₀‖ ≤ M2' := (hM2 t₀ ht₀).trans (le_max_right _ _)
    have hT_bd : ‖T‖ ≤ B := hV.bound t ht r hr _
    have hT0_bd : ‖T₀‖ ≤ B := hV.bound t₀ ht₀ r hr _
    -- Telescoping bound on `‖T₀.compCLM (fun _ => A) - T₀.compCLM (fun _ => A₀)‖ ≤ r * ‖T₀‖ * M1'^r * ‖A - A₀‖`
    have hcomp_diff : ‖T₀.compContinuousLinearMap (fun _ => A) - T₀.compContinuousLinearMap (fun _ => A₀)‖ ≤
        (r : ℝ) * ‖T₀‖ * M1' ^ r * ‖A - A₀‖ := by
      refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v => ?_
      change ‖T₀ (fun i => A (v i)) - T₀ (fun i => A₀ (v i))‖ ≤ _
      have htel : ∀ k : ℕ, k ≤ r →
          ‖T₀ (fun i => if (i : ℕ) < k then A (v i) else A₀ (v i)) - T₀ (fun i => A₀ (v i))‖ ≤
            (k : ℝ) * ‖T₀‖ * M1' ^ r * ‖A - A₀‖ * ∏ i : Fin r, ‖v i‖ := by
        intro k
        induction k with
        | zero => intro _; simp
        | succ k ih =>
          intro hk
          let fk : Fin r := ⟨k, by omega⟩
          let w1 : Fin r → ℝ × ℝ := fun i => if (i : ℕ) < k + 1 then A (v i) else A₀ (v i)
          let w0 : Fin r → ℝ × ℝ := fun i => if (i : ℕ) < k then A (v i) else A₀ (v i)
          have hstep : T₀ w1 - T₀ w0 = T₀ (Function.update w0 fk (A (v fk) - A₀ (v fk))) := by
            have hw1 : w1 = Function.update w0 fk (A (v fk)) := by
              funext i; by_cases hi : i = fk
              · subst hi; simp [w1, w0, fk]
              · have hne : (i : ℕ) ≠ k := fun h => hi (Fin.ext h)
                simp only [Function.update_of_ne hi, w1, w0]
                have hiff : (i : ℕ) < k + 1 ↔ (i : ℕ) < k := by omega
                simp [hiff]
            have hw0 : w0 = Function.update w0 fk (A₀ (v fk)) := by
              funext i; by_cases hi : i = fk
              · subst hi; simp [w0, fk]
              · simp [Function.update_of_ne hi]
            calc T₀ w1 - T₀ w0
                = T₀ (Function.update w0 fk (A (v fk))) - T₀ (Function.update w0 fk (A₀ (v fk))) := by
                  rw [← hw1, ← hw0]
              _ = T₀ (Function.update w0 fk (A (v fk) - A₀ (v fk))) :=
                  (T₀.map_update_sub w0 fk (A (v fk)) (A₀ (v fk))).symm
          have hstep_bd : ‖T₀ w1 - T₀ w0‖ ≤ ‖T₀‖ * M1' ^ r * ‖A - A₀‖ * ∏ i : Fin r, ‖v i‖ := by
            rw [hstep]
            refine (T₀.le_opNorm _).trans ?_
            have hprod_le : ∏ i : Fin r, ‖Function.update w0 fk (A (v fk) - A₀ (v fk)) i‖ ≤
                M1' ^ r * ‖A - A₀‖ * ∏ i : Fin r, ‖v i‖ := by
              have hfac : ∀ i : Fin r,
                  ‖Function.update w0 fk (A (v fk) - A₀ (v fk)) i‖ ≤
                    (if i = fk then M1' * ‖A - A₀‖ else M1') * ‖v i‖ := by
                intro i
                by_cases hi : i = fk
                · subst hi
                  simp only [Function.update_self, ↓reduceIte]
                  have h1 : ‖A (v fk) - A₀ (v fk)‖ = ‖(A - A₀) (v fk)‖ := rfl
                  rw [h1]
                  calc ‖(A - A₀) (v fk)‖ ≤ ‖A - A₀‖ * ‖v fk‖ := (A - A₀).le_opNorm _
                    _ = 1 * ‖A - A₀‖ * ‖v fk‖ := by ring
                    _ ≤ M1' * ‖A - A₀‖ * ‖v fk‖ :=
                        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hM1'_ge1 (norm_nonneg _)) (norm_nonneg _)
                · simp only [Function.update_of_ne hi, hi, ↓reduceIte, w0]
                  split_ifs
                  · exact (A.le_opNorm _).trans (mul_le_mul_of_nonneg_right hA_bd (norm_nonneg _))
                  · exact (A₀.le_opNorm _).trans (mul_le_mul_of_nonneg_right hA0_bd (norm_nonneg _))
              have hpr : ∏ i : Fin r, ‖Function.update w0 fk (A (v fk) - A₀ (v fk)) i‖ ≤
                  ∏ i : Fin r, (if i = fk then M1' * ‖A - A₀‖ else M1') * ‖v i‖ := by
                gcongr with i _
                exact hfac i
              rw [Finset.prod_mul_distrib] at hpr
              have hconst : ∏ i : Fin r, (if i = fk then M1' * ‖A - A₀‖ else M1') = M1' ^ r * ‖A - A₀‖ := by
                rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ fk)]
                simp only [↓reduceIte]
                have hrest : ∏ i ∈ Finset.univ.erase fk, (if i = fk then M1' * ‖A - A₀‖ else M1') =
                    ∏ _i ∈ Finset.univ.erase fk, M1' :=
                  Finset.prod_congr rfl fun i hi => by simp [(Finset.mem_erase.mp hi).1]
                rw [hrest, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ fk),
                  Finset.card_univ, Fintype.card_fin]
                have hpow : M1' * ‖A - A₀‖ * M1' ^ (r - 1) = M1' ^ (r - 1 + 1) * ‖A - A₀‖ := by
                  rw [pow_succ]; ring
                rw [hpow, Nat.sub_add_cancel (by omega)]
              rwa [hconst] at hpr
            calc ‖T₀‖ * ∏ i : Fin r, ‖Function.update w0 fk (A (v fk) - A₀ (v fk)) i‖
                ≤ ‖T₀‖ * (M1' ^ r * ‖A - A₀‖ * ∏ i : Fin r, ‖v i‖) :=
                  mul_le_mul_of_nonneg_left hprod_le (norm_nonneg _)
              _ = ‖T₀‖ * M1' ^ r * ‖A - A₀‖ * ∏ i : Fin r, ‖v i‖ := by ring
          have hih := ih (by omega)
          calc ‖T₀ w1 - T₀ (fun i => A₀ (v i))‖
              ≤ ‖T₀ w1 - T₀ w0‖ + ‖T₀ w0 - T₀ (fun i => A₀ (v i))‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
            _ ≤ ‖T₀‖ * M1' ^ r * ‖A - A₀‖ * ∏ i : Fin r, ‖v i‖ +
                  (k : ℝ) * ‖T₀‖ * M1' ^ r * ‖A - A₀‖ * ∏ i : Fin r, ‖v i‖ := add_le_add hstep_bd hih
            _ = ((k + 1 : ℕ) : ℝ) * ‖T₀‖ * M1' ^ r * ‖A - A₀‖ * ∏ i : Fin r, ‖v i‖ := by push_cast; ring
      have hfin := htel r le_rfl
      have hcongr_r : (fun i : Fin r => if (i : ℕ) < r then A (v i) else A₀ (v i)) = fun i => A (v i) :=
        funext fun i => by simp [i.isLt]
      rwa [hcongr_r] at hfin
    -- Combine the 3 telescoping pieces for `L ∘ (T ∘ A^r) - L₀ ∘ (T₀ ∘ A₀^r)`!
    set S := T.compContinuousLinearMap (fun _ => A)
    set S₀ := T₀.compContinuousLinearMap (fun _ => A₀)
    have hS_bd : ‖S‖ ≤ B * M1' ^ r := by
      refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact mul_le_mul hT_bd (pow_le_pow_left₀ (norm_nonneg _) hA_bd r) (by positivity) hV.B_nonneg
    have hS_diff : ‖S - S₀‖ ≤ ‖T - T₀‖ * M1' ^ r + (r : ℝ) * B * M1' ^ r * ‖A - A₀‖ := by
      have hmid : S - S₀ = (T - T₀).compContinuousLinearMap (fun _ => A) +
          (T₀.compContinuousLinearMap (fun _ => A) - S₀) :=
        ContinuousMultilinearMap.ext fun v => by simp [S, S₀]
      rw [hmid]
      have h1 : ‖(T - T₀).compContinuousLinearMap (fun _ => A)‖ ≤ ‖T - T₀‖ * M1' ^ r := by
        refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hA_bd r) (norm_nonneg _)
      have h2 : ‖T₀.compContinuousLinearMap (fun _ => A) - S₀‖ ≤ (r : ℝ) * B * M1' ^ r * ‖A - A₀‖ :=
        hcomp_diff.trans (by
          have : 0 ≤ (r : ℝ) * M1' ^ r * ‖A - A₀‖ := by positivity
          nlinarith [hT0_bd])
      exact (norm_add_le _ _).trans (add_le_add h1 h2)
    have hmain : L.compContinuousMultilinearMap S - L₀.compContinuousMultilinearMap S₀ =
        (L - L₀).compContinuousMultilinearMap S + L₀.compContinuousMultilinearMap (S - S₀) :=
      ContinuousMultilinearMap.ext fun v => by simp
    rw [dist_eq_norm, hmain]
    have hterm1 : ‖(L - L₀).compContinuousMultilinearMap S‖ ≤ η * (B * M1' ^ r) := by
      refine (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans ?_
      exact mul_le_mul hL_d.le hS_bd (norm_nonneg _) hη.le
    have hterm2 : ‖L₀.compContinuousMultilinearMap (S - S₀)‖ ≤
        M2' * (η * M1' ^ r + (r : ℝ) * B * M1' ^ r * η) := by
      refine (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans ?_
      have hsd : ‖S - S₀‖ ≤ η * M1' ^ r + (r : ℝ) * B * M1' ^ r * η :=
        hS_diff.trans (add_le_add
          (mul_le_mul_of_nonneg_right hT_d.le (by positivity))
          (mul_le_mul_of_nonneg_left hA_d.le (by have := hV.B_nonneg; positivity)))
      exact mul_le_mul hL0_bd hsd (norm_nonneg _) (by positivity)
    have htot : η * (B * M1' ^ r) + M2' * (η * M1' ^ r + (r : ℝ) * B * M1' ^ r * η) ≤
        2 * K_all * η := by
      have h1 : B * M1' ^ r ≤ K_all := by
        dsimp only [K_all]
        have hM1r : 0 ≤ M1' ^ r := by positivity
        have hB1 : B ≤ B + 1 := by linarith
        have hr1 : (1 : ℝ) ≤ (r : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) r]
        have hM2B : B ≤ M2' * (B + 1) := by nlinarith [hV.B_nonneg, hM2'_ge1]
        have hstep : B * M1' ^ r ≤ M2' * (B + 1) * M1' ^ r := mul_le_mul_of_nonneg_right hM2B hM1r
        nlinarith [mul_nonneg (show 0 ≤ M2' * (B + 1) by have := hV.B_nonneg; positivity) hM1r]
      have h2 : M2' * M1' ^ r + M2' * (r : ℝ) * B * M1' ^ r ≤ K_all := by
        dsimp only [K_all]
        have hM1r : 0 ≤ M1' ^ r := by positivity
        have hnn : 0 ≤ M2' * M1' ^ r := by positivity
        have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
        have hB0 : 0 ≤ B := hV.B_nonneg
        nlinarith
      nlinarith [hη]
    have hlt : 2 * K_all * η < ε := by
      dsimp only [η]
      rw [mul_div_assoc', div_lt_iff₀ (by positivity : (0 : ℝ) < 3 * K_all)]
      nlinarith
    exact ((norm_add_le _ _).trans (add_le_add hterm1 hterm2)).trans_lt (htot.trans_lt hlt)
  · intro t ht r hr ξ
    have hcd1 : ContDiff ℝ m (V_bd t ∘ phiAffCLM M F t) :=
      (hV.smooth t ht).comp (phiAffCLM M F t).contDiff
    have h1 := (phiAffInvCLM M F t).iteratedFDeriv_comp_left (f := V_bd t ∘ phiAffCLM M F t)
      (hcd1.contDiffAt (x := ξ)) (show (r : WithTop ℕ∞) ≤ m by exact_mod_cast hr)
    have h2 := (phiAffCLM M F t).iteratedFDeriv_comp_right (f := V_bd t)
      (hV.smooth t ht) ξ (show (r : WithTop ℕ∞) ≤ m by exact_mod_cast hr)
    change ‖iteratedFDeriv ℝ r ((phiAffInvCLM M F t) ∘ (V_bd t ∘ phiAffCLM M F t)) ξ‖ ≤ B_pull
    rw [h1, h2]
    have hL : ‖phiAffInvCLM M F t‖ ≤ M2' := (hM2 t ht).trans (le_max_right _ _)
    have hA : ‖phiAffCLM M F t‖ ≤ M1' := (hM1 t ht).trans (le_max_right _ _)
    calc ‖(phiAffInvCLM M F t).compContinuousMultilinearMap
            ((iteratedFDeriv ℝ r (V_bd t) (phiAffCLM M F t ξ)).compContinuousLinearMap
              fun _ => phiAffCLM M F t)‖
        ≤ ‖phiAffInvCLM M F t‖ *
            ‖(iteratedFDeriv ℝ r (V_bd t) (phiAffCLM M F t ξ)).compContinuousLinearMap
              fun _ => phiAffCLM M F t‖ :=
          ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _
      _ ≤ M2' * (‖iteratedFDeriv ℝ r (V_bd t) (phiAffCLM M F t ξ)‖ * ∏ _ : Fin r, ‖phiAffCLM M F t‖) :=
          mul_le_mul hL (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _)
            (norm_nonneg _) (by positivity)
      _ ≤ M2' * (B * M1' ^ r) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul (hV.bound t ht r hr _) (pow_le_pow_left₀ (norm_nonneg _) hA r)
              (by positivity) hV.B_nonneg) (by positivity)
      _ ≤ M2' * (B * M1' ^ m) := by
          gcongr; exact hV.B_nonneg
      _ = B_pull := by dsimp [B_pull]; ring

/-! ### Part 2: Full affine+bounded flow `affFlow` and homogeneous linear transport -/

/-- Characteristic flow `Φ(s, t, p)` of `v(s, p) = affFieldCLM M F s p + V_bd s p` on `[0, t0]`. -/
def affFlow (M F : ℝ → Mat2) (V_bd : ℝ → ℝ × ℝ → ℝ × ℝ) (t0 s t : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  phiAffCLM M F s (bdFlow (pullbackVel M F V_bd) t0 s t (phiAffInvCLM M F t p))

lemma affFlow_self {K : OldConsts} {τ : ℝ} {lv : Level} {M F : ℝ → Mat2} {b0 : ℝ → ℝ}
    (hold : OldHyp K τ lv M F b0) {t0 B : ℝ} (ht0_pos : 0 < t0) (ht0_le : t0 ≤ lv.T)
    {m : ℕ} (hm : 1 ≤ m) {V_bd : ℝ → ℝ × ℝ → ℝ × ℝ} (hV : BoundedVel t0 m B V_bd)
    {t : ℝ} (ht : t ∈ Icc 0 t0) (p : ℝ × ℝ) :
    affFlow M F V_bd t0 t t p = p := by
  obtain ⟨B_pull, hVp⟩ := boundedVel_pullbackVel hold ht0_pos ht0_le hV
  unfold affFlow
  rw [(bdFlow_spec ht0_pos hm hVp ht _).1]
  exact phiAffCLM_phiAffInvCLM (hold.flow.g_pos hold.trace ⟨ht.1, ht.2.trans ht0_le⟩).ne' p

lemma affFlow_hasDerivWithinAt {K : OldConsts} {τ : ℝ} {lv : Level} {M F : ℝ → Mat2} {b0 : ℝ → ℝ}
    (hold : OldHyp K τ lv M F b0) {t0 B : ℝ} (ht0_pos : 0 < t0) (ht0_le : t0 ≤ lv.T)
    {m : ℕ} (hm : 1 ≤ m) {V_bd : ℝ → ℝ × ℝ → ℝ × ℝ} (hV : BoundedVel t0 m B V_bd)
    {t s : ℝ} (ht : t ∈ Icc 0 t0) (hs : s ∈ Icc 0 t0) (p : ℝ × ℝ) :
    HasDerivWithinAt (fun σ => affFlow M F V_bd t0 σ t p)
      (affFieldCLM M F s (affFlow M F V_bd t0 s t p) + V_bd s (affFlow M F V_bd t0 s t p))
      (Icc 0 t0) s := by
  obtain ⟨B_pull, hVp⟩ := boundedVel_pullbackVel hold ht0_pos ht0_le hV
  have hT_pos : 0 < lv.T := ht0_pos.trans_le ht0_le
  have hsub : Icc 0 t0 ⊆ Icc 0 lv.T := Icc_subset_Icc_right ht0_le
  have hsT : s ∈ Icc 0 lv.T := hsub hs
  have hgs_ne : Frame.g F s ≠ 0 := (hold.flow.g_pos hold.trace hsT).ne'
  set ψ : ℝ → ℝ × ℝ := fun σ => bdFlow (pullbackVel M F V_bd) t0 σ t (phiAffInvCLM M F t p)
  have hψ_d : HasDerivWithinAt ψ (pullbackVel M F V_bd s (ψ s)) (Icc 0 t0) s :=
    (bdFlow_spec ht0_pos hm hVp ht _).2 s hs
  -- Compute derivative of `σ ↦ phiAffCLM M F σ (ψ σ)` componentwise!
  have hg2 := (hasDerivWithinAt_g_sq hold hsT).mono hsub
  have hbeta := (hasDerivWithinAt_betaAff hold hT_pos hsT).mono hsub
  have hψ1 : HasDerivWithinAt (fun σ => (ψ σ).1) (pullbackVel M F V_bd s (ψ s)).1 (Icc 0 t0) s :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt s hψ_d
  have hψ2 : HasDerivWithinAt (fun σ => (ψ σ).2) (pullbackVel M F V_bd s (ψ s)).2 (Icc 0 t0) s := by
    have h := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt s hψ_d
    exact h
  have h1 := hg2.mul hψ1
  have h2 := (hg2.mul hbeta).mul hψ2
  have hfst := h1.add h2
  have hprod := hfst.prodMk hψ2
  have hfun : (fun σ => affFlow M F V_bd t0 σ t p) =
      fun σ => (Frame.g F σ ^ 2 * (ψ σ).1 + Frame.g F σ ^ 2 * betaAff M F σ * (ψ σ).2, (ψ σ).2) :=
    funext fun σ => phiAffCLM_apply M F σ (ψ σ)
  rw [hfun]
  convert hprod using 1
  have hgs2 : Frame.g F s ^ 2 ≠ 0 := pow_ne_zero 2 hgs_ne
  ext
  · simp only [affFlow, affFieldCLM_apply, phiAffCLM_apply, pullbackVel, phiAffInvCLM_apply,
      Prod.fst_add, Pi.mul_apply, ψ]
    field_simp [hgs2]; ring
  · simp [affFlow, affFieldCLM_apply, pullbackVel, phiAffInvCLM_apply, ψ]

lemma contDiff_affFlow_space {K : OldConsts} {τ : ℝ} {lv : Level} {M F : ℝ → Mat2} {b0 : ℝ → ℝ}
    (hold : OldHyp K τ lv M F b0) {t0 B : ℝ} (ht0_pos : 0 < t0) (ht0_le : t0 ≤ lv.T)
    {m : ℕ} (hm : 1 ≤ m) {V_bd : ℝ → ℝ × ℝ → ℝ × ℝ} (hV : BoundedVel t0 m B V_bd)
    {s t : ℝ} (hs : s ∈ Icc 0 t0) (ht : t ∈ Icc 0 t0) :
    ContDiff ℝ m (fun p => affFlow M F V_bd t0 s t p) := by
  obtain ⟨B_pull, hVp⟩ := boundedVel_pullbackVel hold ht0_pos ht0_le hV
  exact (phiAffCLM M F s).contDiff.comp
    ((contDiff_bdFlow_space ht0_pos hm hVp hs ht).comp (phiAffInvCLM M F t).contDiff)

lemma contDiffOn_affFlow_one {K : OldConsts} {τ : ℝ} {lv : Level} {M F : ℝ → Mat2} {b0 : ℝ → ℝ}
    (hold : OldHyp K τ lv M F b0) {t0 B : ℝ} (ht0_pos : 0 < t0) (ht0_le : t0 ≤ lv.T)
    {m : ℕ} (hm : 1 ≤ m) {V_bd : ℝ → ℝ × ℝ → ℝ × ℝ} (hV : BoundedVel t0 m B V_bd)
    {s : ℝ} (hs : s ∈ Icc 0 t0) :
    ContDiffOn ℝ 1 (fun a : ℝ × (ℝ × ℝ) => affFlow M F V_bd t0 s a.1 a.2) (Icc 0 t0 ×ˢ univ) := by
  obtain ⟨B_pull, hVp⟩ := boundedVel_pullbackVel hold ht0_pos ht0_le hV
  have hT_pos : 0 < lv.T := ht0_pos.trans_le ht0_le
  have hsub : Icc 0 t0 ⊆ Icc 0 lv.T := Icc_subset_Icc_right ht0_le
  -- First show `(t, p) ↦ (t, phiAffInvCLM M F t p)` is `ContDiffOn ℝ 1` on `Icc 0 t0 ×ˢ univ`!
  have hinv_c1 : ContDiffOn ℝ 1 (fun a : ℝ × (ℝ × ℝ) => phiAffInvCLM M F a.1 a.2) (Icc 0 t0 ×ˢ univ) := by
    have hg2_inv : ContDiffOn ℝ 1 (fun t => (Frame.g F t ^ 2)⁻¹) (Icc 0 t0) := by
      have hud := uniqueDiffOn_Icc ht0_pos
      rw [show (1 : WithTop ℕ∞) = ((0 : ℕ) : WithTop ℕ∞) + 1 by norm_num,
        contDiffOn_succ_iff_derivWithin hud]
      refine ⟨fun t ht => ((hasDerivWithinAt_g_sq hold (hsub ht)).mono hsub |>.inv
          (pow_ne_zero 2 (hold.flow.g_pos hold.trace (hsub ht)).ne')).differentiableWithinAt,
        by simp, ?_⟩
      rw [Nat.cast_zero, contDiffOn_zero]
      have hcongr : EqOn (derivWithin (fun t => (Frame.g F t ^ 2)⁻¹) (Icc 0 t0))
          (fun t => -(2 * Frame.chi M F t * Frame.g F t ^ 2) / (Frame.g F t ^ 2) ^ 2) (Icc 0 t0) :=
        fun t ht => ((hasDerivWithinAt_g_sq hold (hsub ht)).mono hsub |>.inv
          (pow_ne_zero 2 (hold.flow.g_pos hold.trace (hsub ht)).ne')).derivWithin (hud t ht)
      refine ContinuousOn.congr ?_ hcongr
      have hchi := (continuousOn_frame_chi hold).mono hsub
      have hg2 := ((SQG.FinishAux.continuousOn_frame_g hold).mono hsub).pow 2
      exact (((continuousOn_const.mul hchi).mul hg2).neg).div (hg2.pow 2) fun t ht =>
        pow_ne_zero 2 (pow_ne_zero 2 (hold.flow.g_pos hold.trace (hsub ht)).ne')
    have hbeta_c1 : ContDiffOn ℝ 1 (betaAff M F) (Icc 0 t0) := by
      have hud := uniqueDiffOn_Icc ht0_pos
      rw [show (1 : WithTop ℕ∞) = ((0 : ℕ) : WithTop ℕ∞) + 1 by norm_num,
        contDiffOn_succ_iff_derivWithin hud]
      refine ⟨fun t ht => ((hasDerivWithinAt_betaAff hold hT_pos (hsub ht)).mono hsub).differentiableWithinAt,
        by simp, ?_⟩
      rw [Nat.cast_zero, contDiffOn_zero]
      have hcongr : EqOn (derivWithin (betaAff M F) (Icc 0 t0))
          (fun t => (Frame.g F t ^ 2)⁻¹ * Frame.bStar M F t) (Icc 0 t0) :=
        fun t ht => ((hasDerivWithinAt_betaAff hold hT_pos (hsub ht)).mono hsub).derivWithin (hud t ht)
      refine ContinuousOn.congr ?_ hcongr
      have hg2i := (((SQG.FinishAux.continuousOn_frame_g hold).mono hsub).pow 2).inv₀ fun t ht =>
        pow_ne_zero 2 (hold.flow.g_pos hold.trace (hsub ht)).ne'
      exact hg2i.mul ((continuousOn_frame_bStar hold).mono hsub)
    have h1 : ContDiffOn ℝ 1 (fun a : ℝ × (ℝ × ℝ) => (Frame.g F a.1 ^ 2)⁻¹ * a.2.1 - betaAff M F a.1 * a.2.2)
        (Icc 0 t0 ×ˢ univ) :=
      ((hg2_inv.comp contDiffOn_fst (fun (a : ℝ × (ℝ × ℝ)) (ha : a ∈ Icc 0 t0 ×ˢ univ) => ha.1)).mul
        (contDiff_fst.comp contDiff_snd).contDiffOn).sub
        ((hbeta_c1.comp contDiffOn_fst (fun (a : ℝ × (ℝ × ℝ)) (ha : a ∈ Icc 0 t0 ×ˢ univ) => ha.1)).mul
          (contDiff_snd.comp contDiff_snd).contDiffOn)
    have h2 : ContDiffOn ℝ 1 (fun a : ℝ × (ℝ × ℝ) => a.2.2) (Icc 0 t0 ×ˢ univ) :=
      (contDiff_snd.comp contDiff_snd).contDiffOn
    have heq : (fun a : ℝ × (ℝ × ℝ) => phiAffInvCLM M F a.1 a.2) =
        fun a => ((Frame.g F a.1 ^ 2)⁻¹ * a.2.1 - betaAff M F a.1 * a.2.2, a.2.2) :=
      funext fun a => phiAffInvCLM_apply M F a.1 a.2
    rw [heq]
    exact h1.prodMk h2
  have hpair : ContDiffOn ℝ 1 (fun a : ℝ × (ℝ × ℝ) => (a.1, phiAffInvCLM M F a.1 a.2)) (Icc 0 t0 ×ˢ univ) :=
    contDiffOn_fst.prodMk hinv_c1
  have hbd := (contDiffOn_bdFlow_one ht0_pos hm hVp hs).comp hpair (fun a ha => ⟨ha.1, mem_univ _⟩)
  exact (phiAffCLM M F s).contDiff.comp_contDiffOn hbd

/-- **Homogeneous backward linear transport solver**:
`W(t, p) = W_T (Φ(t0, t, p))` solves `∂_t W + (2 χ X + b_* Y) ∂_X W + V_bd · ∇W = 0` on `(0, t0) × ℝ²`,
with `W(t0) = W_T`, `ContDiffOn ℝ 1` in `(t, p)`, `ContDiff ℝ m` in `p`, and preserves `[0, 1]`. -/
def solveHomTransport (M F : ℝ → Mat2) (V_bd : ℝ → ℝ × ℝ → ℝ × ℝ) (t0 : ℝ)
    (W_T : ℝ × ℝ → ℝ) (t : ℝ) (p : ℝ × ℝ) : ℝ :=
  W_T (affFlow M F V_bd t0 t0 t p)

theorem solveHomTransport_spec {K : OldConsts} {τ : ℝ} {lv : Level} {M F : ℝ → Mat2} {b0 : ℝ → ℝ}
    (hold : OldHyp K τ lv M F b0) {t0 B : ℝ} (ht0_pos : 0 < t0) (ht0_le : t0 ≤ lv.T)
    {m : ℕ} (hm : 1 ≤ m) {V_bd : ℝ → ℝ × ℝ → ℝ × ℝ} (hV : BoundedVel t0 m B V_bd)
    {W_T : ℝ × ℝ → ℝ} (hWT : ContDiff ℝ m W_T) :
    let W := solveHomTransport M F V_bd t0 W_T
    ContDiffOn ℝ 1 (fun a : ℝ × (ℝ × ℝ) => W a.1 a.2) (Icc 0 t0 ×ˢ univ) ∧
    (∀ t ∈ Icc 0 t0, ContDiff ℝ m (W t)) ∧
    (∀ p, W t0 p = W_T p) ∧
    (∀ t ∈ Ioo 0 t0, ∀ p : ℝ × ℝ,
      deriv (fun s => W s p) t +
        (2 * Frame.chi M F t * p.1 + Frame.bStar M F t * p.2) * fderiv ℝ (W t) p (1, 0) +
        fderiv ℝ (W t) p (V_bd t p) = 0) := by
  intro W
  have hm1 : (1 : WithTop ℕ∞) ≤ (m : WithTop ℕ∞) := by exact_mod_cast hm
  have ht0_mem : t0 ∈ Icc 0 t0 := ⟨ht0_pos.le, le_rfl⟩
  have hW_c1 : ContDiffOn ℝ 1 (fun a : ℝ × (ℝ × ℝ) => W a.1 a.2) (Icc 0 t0 ×ˢ univ) :=
    (hWT.of_le hm1).comp_contDiffOn (contDiffOn_affFlow_one hold ht0_pos ht0_le hm hV ht0_mem)
  have hW_sp : ∀ t ∈ Icc 0 t0, ContDiff ℝ m (W t) := fun t ht =>
    hWT.comp (contDiff_affFlow_space hold ht0_pos ht0_le hm hV ht0_mem ht)
  have hW_term : ∀ p, W t0 p = W_T p := fun p => by
    dsimp only [W, solveHomTransport]
    rw [affFlow_self hold ht0_pos ht0_le hm hV ht0_mem p]
  refine ⟨hW_c1, hW_sp, hW_term, fun t ht p => ?_⟩
  -- Along the characteristic `γ(s) = affFlow M F V_bd t0 s t p`, `W(s, γ(s))` is CONSTANT (`= W_T (Φ(t0, t, p))`)!
  -- Differentiating `s ↦ W(s, γ(s))` at `s = t` immediately gives the transport PDE!
  have ht_mem : t ∈ Icc 0 t0 := ⟨ht.1.le, ht.2.le⟩
  obtain ⟨B_pull, hVp⟩ := boundedVel_pullbackVel hold ht0_pos ht0_le hV
  set γ : ℝ → ℝ × ℝ := fun s => affFlow M F V_bd t0 s t p
  have hγ_t : γ t = p := affFlow_self hold ht0_pos ht0_le hm hV ht_mem p
  have hγ_deriv : HasDerivAt γ (affFieldCLM M F t p + V_bd t p) t := by
    have hd : HasDerivWithinAt γ (affFieldCLM M F t (γ t) + V_bd t (γ t)) (Icc 0 t0) t :=
      affFlow_hasDerivWithinAt hold ht0_pos ht0_le hm hV ht_mem ht_mem p
    rw [hγ_t] at hd
    exact hd.hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have hconst : ∀ s ∈ Icc 0 t0, W s (γ s) = W t p := by
    intro s hs
    have hgs_ne : Frame.g F s ≠ 0 := (hold.flow.g_pos hold.trace ⟨hs.1, hs.2.trans ht0_le⟩).ne'
    dsimp only [W, solveHomTransport, γ, affFlow]
    rw [phiAffInvCLM_phiAffCLM hgs_ne, bdFlow_semigroup ht0_pos hm hVp ht0_mem hs ht_mem]
  have hzero_deriv : HasDerivAt (fun s => W s (γ s)) 0 t := by
    have hev : (fun s => W s (γ s)) =ᶠ[𝓝 t] fun _ => W t p := by
      filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
      exact hconst s hs
    exact (hasDerivAt_const t (W t p)).congr_of_eventuallyEq hev
  -- Chain rule on `s ↦ W s (γ s)` at `s = t`
  have hopen : IsOpen (Ioo 0 t0 ×ˢ (univ : Set (ℝ × ℝ))) := isOpen_Ioo.prod isOpen_univ
  have hW_at : DifferentiableAt ℝ (fun a : ℝ × (ℝ × ℝ) => W a.1 a.2) (t, p) :=
    (hW_c1.differentiableOn (by simp)).differentiableAt
      (Filter.mem_of_superset (hopen.mem_nhds ⟨ht, mem_univ _⟩) (prod_mono Ioo_subset_Icc_self subset_rfl))
  have hpair : HasDerivAt (fun s => (s, γ s)) (1, affFieldCLM M F t p + V_bd t p) t :=
    (hasDerivAt_id t).prodMk hγ_deriv
  have hW_at_γ : HasFDerivAt (fun a : ℝ × (ℝ × ℝ) => W a.1 a.2)
      (fderiv ℝ (fun a : ℝ × (ℝ × ℝ) => W a.1 a.2) (t, p)) (t, γ t) := by
    rw [hγ_t]; exact hW_at.hasFDerivAt
  have hchain := hW_at_γ.comp_hasDerivAt t hpair
  have ht_slice := hW_at.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id' t).prodMk (hasDerivAt_const t p))
  change HasDerivAt (fun s => W s p) (fderiv ℝ (fun a : ℝ × (ℝ × ℝ) => W a.1 a.2) (t, p) (1, 0)) t at ht_slice
  have hx_slice : HasFDerivAt (W t)
      ((fderiv ℝ (fun a : ℝ × (ℝ × ℝ) => W a.1 a.2) (t, p)).comp
        (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ))) p :=
    hW_at.hasFDerivAt.comp p (hasFDerivAt_prodMk_right t p)
  have hval : fderiv ℝ (fun a : ℝ × (ℝ × ℝ) => W a.1 a.2) (t, p) (1, affFieldCLM M F t p + V_bd t p) =
      deriv (fun s => W s p) t +
        (2 * Frame.chi M F t * p.1 + Frame.bStar M F t * p.2) * fderiv ℝ (W t) p (1, 0) +
        fderiv ℝ (W t) p (V_bd t p) := by
    have hsplit : (1, affFieldCLM M F t p + V_bd t p) =
        ((1 : ℝ), (0 : ℝ × ℝ)) + (0, affFieldCLM M F t p) + (0, V_bd t p) := by
      ext <;> simp
    rw [hsplit, map_add, map_add, ht_slice.deriv, hx_slice.fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply]
    have hvec : affFieldCLM M F t p =
        (2 * Frame.chi M F t * p.1 + Frame.bStar M F t * p.2) • ((1 : ℝ), (0 : ℝ)) := by
      ext <;> simp [affFieldCLM_apply]
    have hsmul : (0, affFieldCLM M F t p) =
        (2 * Frame.chi M F t * p.1 + Frame.bStar M F t * p.2) • ((0 : ℝ), ((1 : ℝ), (0 : ℝ))) := by
      rw [hvec]; ext <;> simp
    rw [hsmul, map_smul, smul_eq_mul]
  rw [← hval]
  exact hchain.unique hzero_deriv

/-! ### Part 3: Unweighted quantitative `C^m` growth bound on `affFlow` -/

/-- Forward linear Grönwall inequality on `[0, 1]` for a continuous function `N : ℝ → ℝ`. -/
lemma forward_linear_gronwall_unit {C K : ℝ} (hK : 0 ≤ K) {N : ℝ → ℝ}
    (hN_cont : ContinuousOn N (Icc (0 : ℝ) 1))
    (hineq : ∀ σ ∈ Icc (0 : ℝ) 1, N σ ≤ C + K * ∫ τ in (0 : ℝ)..σ, N τ) :
    ∀ σ ∈ Icc (0 : ℝ) 1, N σ ≤ C * exp (K * σ) := by
  -- Reflect `σ ↦ 1 - σ` and apply `SQG.FinishAux.backward_linear_gronwall`!
  let M : ℝ → ℝ := fun u => N (1 - u)
  have hM_cont : ContinuousOn M (Icc (0 : ℝ) 1) :=
    hN_cont.comp (continuousOn_const.sub continuousOn_id) fun u hu => ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have hM_ineq : ∀ u ∈ Icc (0 : ℝ) 1, M u ≤ C + ∫ v in u..(1 : ℝ), K * M v := by
    intro u hu
    have h1 := hineq (1 - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩
    have hsub : ∫ v in u..(1 : ℝ), K * N (1 - v) = K * ∫ τ in (0 : ℝ)..(1 - u), N τ := by
      rw [intervalIntegral.integral_const_mul]
      congr 1
      have hcomp := intervalIntegral.integral_comp_sub_left (f := N) (a := u) (b := 1) (d := 1)
      simp [hcomp]
    rw [hsub]; exact h1
  have hgr := SQG.FinishAux.backward_linear_gronwall (t₁ := 0) (t₂ := 1) (C := C) zero_le_one
    hM_cont continuousOn_const (fun _ _ => hK) hM_ineq
  intro σ hσ
  have h1 := hgr (1 - σ) ⟨by linarith [hσ.2], by linarith [hσ.1]⟩
  simp only [M, sub_sub_cancel, intervalIntegral.integral_const, smul_eq_mul] at h1
  simpa [mul_comm] using h1

/-- Basis norm bound for a multilinear map on `ℝ × ℝ`:
`‖T‖ ≤ ∑ w : Fin r → Fin 2, ‖T (fun i => basis2 (w i))‖`. -/
private def basis2 (b : Fin 2) : ℝ × ℝ := if b = 0 then (1, 0) else (0, 1)

private lemma norm_basis2 (b : Fin 2) : ‖basis2 b‖ = 1 := by
  fin_cases b <;> simp [basis2, Prod.norm_def]

private lemma norm_cmm_le_sum_basis2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r : ℕ) (T : ContinuousMultilinearMap ℝ (fun _ : Fin r => ℝ × ℝ) E) :
    ‖T‖ ≤ ∑ w : Fin r → Fin 2, ‖T (fun i => basis2 (w i))‖ := by
  refine ContinuousMultilinearMap.opNorm_le_bound (Finset.sum_nonneg fun _ _ => norm_nonneg _) fun v => ?_
  -- Expand each `v i = (v i).1 • basis2 0 + (v i).2 • basis2 1` via multilinearity
  have hexp : ∀ k : ℕ, k ≤ r →
      ‖T (fun i => v i)‖ ≤
        (∑ w : Fin r → Fin 2, ‖T (fun i => basis2 (w i))‖) * ∏ i : Fin r, ‖v i‖ := by
    intro _ _
    -- Prove by induction on `k` (number of coordinates expanded)
    have haux : ∀ k : ℕ, (hk : k ≤ r) →
        ∀ (u : Fin r → ℝ × ℝ),
          ‖T u‖ ≤
            ∑ w : Fin k → Fin 2,
              (∏ j : Fin k, ‖u ⟨j.1, by omega⟩‖) *
                ‖T (fun i => if h : (i : ℕ) < k then basis2 (w ⟨i.1, h⟩) else u i)‖ := by
      intro k
      induction k with
      | zero =>
        intro _ u
        simp only [Finset.univ_unique, Finset.sum_singleton, Nat.not_lt_zero, ↓reduceDIte]
        simp
      | succ k ih =>
        intro hk u
        have hstep := ih (by omega) u
        refine hstep.trans ?_
        -- Split each `w : Fin k → Fin 2` into two extensions `w₀, w₁ : Fin (k + 1) → Fin 2`!
        let fk : Fin r := ⟨k, by omega⟩
        have hsplit_one : ∀ w : Fin k → Fin 2,
            (∏ j : Fin k, ‖u ⟨j.1, by omega⟩‖) *
              ‖T (fun i => if h : (i : ℕ) < k then basis2 (w ⟨i.1, h⟩) else u i)‖ ≤
            (∏ j : Fin (k + 1), ‖u ⟨j.1, by omega⟩‖) *
              (‖T (fun i => if h : (i : ℕ) < k + 1 then
                  basis2 (if h' : (i : ℕ) < k then w ⟨i.1, h'⟩ else 0) else u i)‖ +
               ‖T (fun i => if h : (i : ℕ) < k + 1 then
                  basis2 (if h' : (i : ℕ) < k then w ⟨i.1, h'⟩ else 1) else u i)‖) := by
          intro w
          let z : Fin r → ℝ × ℝ := fun i => if h : (i : ℕ) < k then basis2 (w ⟨i.1, h⟩) else u i
          have hzk : z fk = u fk := by simp [z, fk]
          have hu_dec : u fk = (u fk).1 • basis2 0 + (u fk).2 • basis2 1 := by
            ext <;> simp [basis2]
          have hz_eq : T z = (u fk).1 • T (Function.update z fk (basis2 0)) +
              (u fk).2 • T (Function.update z fk (basis2 1)) := by
            have h1 : z = Function.update z fk ((u fk).1 • basis2 0 + (u fk).2 • basis2 1) := by
              rw [← hu_dec, ← hzk, Function.update_eq_self]
            conv_lhs => rw [h1]
            rw [T.map_update_add, T.map_update_smul, T.map_update_smul]
          have hupd0 : Function.update z fk (basis2 0) =
              fun (i : Fin r) => if h : (i : ℕ) < k + 1 then
                basis2 (if h' : (i : ℕ) < k then w ⟨i.1, h'⟩ else 0) else u i := by
            funext i; by_cases hi : i = fk
            · subst hi; simp [fk]
            · have hne : (i : ℕ) ≠ k := fun h => hi (Fin.ext h)
              simp only [Function.update_of_ne hi, z]
              split_ifs with h1 h2 h3
              · rfl
              · omega
              · omega
              · rfl
          have hupd1 : Function.update z fk (basis2 1) =
              fun (i : Fin r) => if h : (i : ℕ) < k + 1 then
                basis2 (if h' : (i : ℕ) < k then w ⟨i.1, h'⟩ else 1) else u i := by
            funext i; by_cases hi : i = fk
            · subst hi; simp [fk]
            · have hne : (i : ℕ) ≠ k := fun h => hi (Fin.ext h)
              simp only [Function.update_of_ne hi, z]
              split_ifs with h1 h2 h3
              · rfl
              · omega
              · omega
              · rfl
          have hnorm_z : ‖T z‖ ≤ ‖u fk‖ *
              (‖T (Function.update z fk (basis2 0))‖ + ‖T (Function.update z fk (basis2 1))‖) := by
            rw [hz_eq]
            have h1 : |(u fk).1| ≤ ‖u fk‖ := by have := norm_fst_le (u fk); rwa [Real.norm_eq_abs] at this
            have h2 : |(u fk).2| ≤ ‖u fk‖ := by have := norm_snd_le (u fk); rwa [Real.norm_eq_abs] at this
            calc ‖(u fk).1 • T (Function.update z fk (basis2 0)) +
                  (u fk).2 • T (Function.update z fk (basis2 1))‖
                ≤ ‖(u fk).1 • T (Function.update z fk (basis2 0))‖ +
                  ‖(u fk).2 • T (Function.update z fk (basis2 1))‖ := norm_add_le _ _
              _ = |(u fk).1| * ‖T (Function.update z fk (basis2 0))‖ +
                  |(u fk).2| * ‖T (Function.update z fk (basis2 1))‖ := by
                  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
              _ ≤ ‖u fk‖ * ‖T (Function.update z fk (basis2 0))‖ +
                  ‖u fk‖ * ‖T (Function.update z fk (basis2 1))‖ :=
                  add_le_add (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))
                    (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
              _ = ‖u fk‖ * (‖T (Function.update z fk (basis2 0))‖ +
                  ‖T (Function.update z fk (basis2 1))‖) := by ring
          have hprod_succ : (∏ j : Fin k, ‖u ⟨j.1, by omega⟩‖) * ‖u fk‖ =
              ∏ j : Fin (k + 1), ‖u ⟨j.1, by omega⟩‖ := by
            rw [Fin.prod_univ_castSucc]; rfl
          rw [← hupd0, ← hupd1, ← hprod_succ, mul_assoc]
          exact mul_le_mul_of_nonneg_left hnorm_z (Finset.prod_nonneg fun _ _ => norm_nonneg _)
        refine (Finset.sum_le_sum fun w _ => hsplit_one w).trans ?_
        -- Reindex sum over `Fin (k + 1) → Fin 2` via `Fin.snoc`!
        let eEquiv : (Fin k → Fin 2) × Fin 2 ≃ (Fin (k + 1) → Fin 2) :=
          { toFun := fun p j => if h : (j : ℕ) < k then p.1 ⟨j.1, h⟩ else p.2
            invFun := fun f => (fun j => f ⟨j.1, by omega⟩, f ⟨k, by omega⟩)
            left_inv := fun ⟨w, b⟩ => by
              ext i
              · simp [i.isLt]
              · simp
            right_inv := fun f => by
              ext j
              by_cases hj : (j : ℕ) < k
              · simp [hj]
              · have hjk : j = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (Nat.eq_of_lt_succ_of_not_lt j.isLt hj)
                rw [hjk]; simp }
        rw [← Equiv.sum_comp eEquiv, Fintype.sum_prod_type]
        refine Finset.sum_le_sum fun w _ => ?_
        rw [Fin.sum_univ_two, mul_add]
        apply le_of_eq; congr 1
    have hfull := haux r le_rfl v
    have hcongr : ∀ w : Fin r → Fin 2,
        (fun i : Fin r => if h : (i : ℕ) < r then basis2 (w ⟨i.1, h⟩) else v i) =
          fun i => basis2 (w i) := fun w => funext fun i => by simp [i.isLt]
    simp_rw [hcongr] at hfull
    rw [← Finset.mul_sum] at hfull
    have hprod_eq : ∏ j : Fin r, ‖v ⟨j.1, j.isLt⟩‖ = ∏ i : Fin r, ‖v i‖ := rfl
    rw [mul_comm, ← hprod_eq]
    exact hfull
  exact hexp r le_rfl

private lemma clm_iteratedFDeriv_eq_zero {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) {r : ℕ} (hr : 2 ≤ r) (x : E) :
    iteratedFDeriv ℝ r L x = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 2 := ⟨r - 2, by omega⟩
  rw [← norm_eq_zero, ← norm_iteratedFDeriv_fderiv]
  have hfd : fderiv ℝ (fun y : E => L y) = fun _ => L := funext fun y => L.fderiv
  rw [hfd, iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k)]
  simp

/-- **Unweighted quantitative `C^m` growth bound on `affFlow`:**
If `‖affFieldCLM M F σ‖ + ‖fderiv ℝ (V_bd σ) q‖ ≤ Λ` (`1 ≤ Λ`) and `BoundedVel t0 m B V_bd`,
then for every `1 ≤ r ≤ m` there exists `C_r ≥ 1` (depending ONLY on `r` and `B`) and `c_r : ℕ`
such that for all `s, t ∈ Icc 0 t0` and all `p : ℝ × ℝ`:
`‖iteratedFDeriv ℝ r (fun q => affFlow M F V_bd t0 s t q) p‖ ≤ C_r * exp ((c_r : ℝ) * Λ * t0)`. -/
theorem norm_iteratedFDeriv_affFlow_le (m : ℕ) (B : ℝ) (hB : 0 ≤ B) :
    ∀ r, 1 ≤ r → r ≤ m → ∃ (C : ℝ) (c : ℕ), 1 ≤ C ∧
      ∀ {K : OldConsts} {τ : ℝ} {lv : Level} {M F : ℝ → Mat2} {b0 : ℝ → ℝ},
        OldHyp K τ lv M F b0 →
        ∀ {t0 Λ : ℝ}, 0 < t0 → t0 ≤ lv.T → 1 ≤ Λ →
          (∀ σ ∈ Icc 0 t0, ‖affFieldCLM M F σ‖ + B ≤ Λ) →
          ∀ {V_bd : ℝ → ℝ × ℝ → ℝ × ℝ}, BoundedVel t0 m B V_bd →
          ∀ {s t : ℝ}, s ∈ Icc 0 t0 → t ∈ Icc 0 t0 → ∀ p : ℝ × ℝ,
            ‖iteratedFDeriv ℝ r (fun q => affFlow M F V_bd t0 s t q) p‖ ≤
              C * exp ((c : ℝ) * Λ * t0) := by
  -- Strong induction on `r`!
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro hr1 hrm
    -- Build the inductive constants for all `1 ≤ j < r`
    have hprev : ∀ j, 1 ≤ j → j < r → ∃ (Cj : ℝ) (cj : ℕ), 1 ≤ Cj ∧
        ∀ {K : OldConsts} {τ : ℝ} {lv : Level} {M F : ℝ → Mat2} {b0 : ℝ → ℝ},
          OldHyp K τ lv M F b0 →
          ∀ {t0 Λ : ℝ}, 0 < t0 → t0 ≤ lv.T → 1 ≤ Λ →
            (∀ σ ∈ Icc 0 t0, ‖affFieldCLM M F σ‖ + B ≤ Λ) →
            ∀ {V_bd : ℝ → ℝ × ℝ → ℝ × ℝ}, BoundedVel t0 m B V_bd →
            ∀ {s t : ℝ}, s ∈ Icc 0 t0 → t ∈ Icc 0 t0 → ∀ p : ℝ × ℝ,
              ‖iteratedFDeriv ℝ j (fun q => affFlow M F V_bd t0 s t q) p‖ ≤
                Cj * exp ((cj : ℝ) * Λ * t0) :=
      fun j hj1 hjr => ih j hjr hj1 (by omega)
    -- Extract a SINGLE uniform constant `(Cp, cp)` covering ALL `1 ≤ j < r`!
    have hex_prev : ∃ (Cp : ℝ) (cp : ℕ), 1 ≤ Cp ∧
        ∀ j, 1 ≤ j → j < r →
          ∀ {K : OldConsts} {τ : ℝ} {lv : Level} {M F : ℝ → Mat2} {b0 : ℝ → ℝ},
            OldHyp K τ lv M F b0 →
            ∀ {t0 Λ : ℝ}, 0 < t0 → t0 ≤ lv.T → 1 ≤ Λ →
              (∀ σ ∈ Icc 0 t0, ‖affFieldCLM M F σ‖ + B ≤ Λ) →
              ∀ {V_bd : ℝ → ℝ × ℝ → ℝ × ℝ}, BoundedVel t0 m B V_bd →
              ∀ {s t : ℝ}, s ∈ Icc 0 t0 → t ∈ Icc 0 t0 → ∀ p : ℝ × ℝ,
                ‖iteratedFDeriv ℝ j (fun q => affFlow M F V_bd t0 s t q) p‖ ≤
                  Cp * exp ((cp : ℝ) * Λ * t0) := by
      choose Cj cj hCj1 hCj using hprev
      let Cp : ℝ := 1 + ∑ j ∈ Finset.range r, if h : 1 ≤ j ∧ j < r then Cj j h.1 h.2 else 0
      let cp : ℕ := ∑ j ∈ Finset.range r, if h : 1 ≤ j ∧ j < r then cj j h.1 h.2 else 0
      refine ⟨Cp, cp, by
        dsimp only [Cp]
        have hnn : 0 ≤ ∑ j ∈ Finset.range r, if h : 1 ≤ j ∧ j < r then Cj j h.1 h.2 else 0 :=
          Finset.sum_nonneg fun j _ => by split_ifs with h; exact (by linarith [hCj1 j h.1 h.2]); exact le_rfl
        linarith, fun j hj1 hjr {K τ lv M F b0} hold {t0 Λ} ht0_pos ht0_le hΛ hΛ_bd {V_bd} hV {s t} hs ht p => ?_⟩
      have hCj_le : Cj j hj1 hjr ≤ Cp := by
        dsimp only [Cp]
        have hmem : j ∈ Finset.range r := Finset.mem_range.mpr hjr
        have h1 : (if h : 1 ≤ j ∧ j < r then Cj j h.1 h.2 else 0) ≤
            ∑ i ∈ Finset.range r, if h : 1 ≤ i ∧ i < r then Cj i h.1 h.2 else 0 :=
          Finset.single_le_sum (f := fun i => if h : 1 ≤ i ∧ i < r then Cj i h.1 h.2 else 0)
            (fun i _ => by split_ifs with h; exact (by linarith [hCj1 i h.1 h.2]); exact le_rfl) hmem
        simp only [hj1, hjr, and_self, ↓reduceDIte] at h1
        linarith
      have hcj_le : cj j hj1 hjr ≤ cp := by
        dsimp only [cp]
        have hmem : j ∈ Finset.range r := Finset.mem_range.mpr hjr
        have h1 := Finset.single_le_sum (f := fun i => if h : 1 ≤ i ∧ i < r then cj i h.1 h.2 else 0)
          (fun _ _ => Nat.zero_le _) hmem
        simpa [hj1, hjr] using h1
      have h1 := hCj j hj1 hjr hold ht0_pos ht0_le hΛ hΛ_bd hV hs ht p
      have hexp : exp ((cj j hj1 hjr : ℝ) * Λ * t0) ≤ exp ((cp : ℝ) * Λ * t0) :=
        Real.exp_le_exp.mpr (by
          have hcast : (cj j hj1 hjr : ℝ) ≤ (cp : ℝ) := Nat.cast_le.mpr hcj_le
          have hpos : 0 ≤ Λ * t0 := by positivity
          nlinarith)
      exact h1.trans (mul_le_mul hCj_le hexp (exp_pos _).le (by linarith [hCj1 j hj1 hjr]))
    obtain ⟨Cp, cp, hCp1, hPrev⟩ := hex_prev
    -- Choose `(C, c)` for order `r`!
    -- For `r = 1`: `C = 2`, `c = 2`.
    -- For `r = k + 1 ≥ 2`: remainder is bounded by `R_rem * exp ((r * cp + 1) * Λ * t0)` where
    -- `R_rem = 2^r * (r! * (B + 1) * (2 * Cp)^r * 2^r)` (generous explicit constant!).
    let R_rem : ℝ := (2 : ℝ) ^ r * ((r.factorial : ℝ) * (B + 1) * (2 * Cp) ^ r * (2 : ℝ) ^ r)
    let C_out : ℝ := max 2 ((2 : ℝ) ^ r + (2 : ℝ) ^ r * R_rem)
    let c_out : ℕ := r * cp + 2 ^ r + 2
    refine ⟨C_out, c_out, by dsimp [C_out]; linarith [le_max_left (2 : ℝ) ((2 : ℝ) ^ r + (2 : ℝ) ^ r * R_rem)],
      fun {K τ lv M F b0} hold {t0 Λ} ht0_pos ht0_le hΛ hΛ_bd {V_bd} hV {s t} hs ht p => ?_⟩
    -- Build the `C^m` curve `Y_aff : ℝ² → C(I, ℝ²)` sending `q ↦ (σ ↦ affFlow M F V_bd t0 (t + σ (s - t)) t q)`!
    obtain ⟨B_pull, hVp⟩ := boundedVel_pullbackVel hold ht0_pos ht0_le hV
    have hT_nn : 0 ≤ lv.T := ht0_pos.le.trans ht0_le
    have hsub : Icc 0 t0 ⊆ Icc 0 lv.T := Icc_subset_Icc_right ht0_le
    have hmemI : ∀ σ ∈ Icc (0 : ℝ) 1, t + σ * (s - t) ∈ Icc 0 t0 := fun σ hσ => by
      constructor <;> nlinarith [hs.1, hs.2, ht.1, ht.2, hσ.1, hσ.2]
    let phiCurve : C(I, (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) :=
      ⟨fun σ => phiAffCLM M F (t + (σ : ℝ) * (s - t)),
        ((continuousOn_phiAffCLM hold hT_nn).mono hsub).comp_continuous
          (f := fun σ : I => t + (σ : ℝ) * (s - t)) (by fun_prop) (fun σ => hmemI σ σ.2)⟩
    let Yaff : (ℝ × ℝ) → C(I, ℝ × ℝ) := fun q =>
      appC phiCurve (rescaledCurve (pullbackVel M F V_bd) t0 s t (phiAffInvCLM M F t q))
    have hYaff_apply : ∀ q (σ : I),
        Yaff q σ = affFlow M F V_bd t0 (t + (σ : ℝ) * (s - t)) t q := fun q σ => by
      change phiAffCLM M F (t + (σ : ℝ) * (s - t))
        (rescaledCurve (pullbackVel M F V_bd) t0 s t (phiAffInvCLM M F t q) σ) = _
      rw [rescaledCurve_apply ht0_pos (by omega) hVp hs ht _ σ]; rfl
    have hYaff_cd : ContDiff ℝ m Yaff :=
      (appC phiCurve).contDiff.comp
        ((contDiff_rescaledCurve ht0_pos (by omega) hVp hs ht).comp (phiAffInvCLM M F t).contDiff)
    -- Integral equation in `C(I, ℝ²)`: `Yaff q = constCurveCLM q + intC (nem gaff (Yaff q))`
    let gaff : ℝ → ℝ × ℝ → ℝ × ℝ := fun σ x =>
      (s - t) • (affFieldCLM M F (t + σ * (s - t)) x + V_bd (t + σ * (s - t)) x)
    have hgaff_sp : SpatialContDiff m gaff := by
      refine ⟨fun σ hσ => (contDiff_const (c := s - t)).smul
        ((affFieldCLM M F (t + σ * (s - t))).contDiff.add (hV.smooth _ (hmemI σ hσ))),
        fun k hk => ?_⟩
      -- Show `(σ, x) ↦ iteratedFDeriv ℝ k (gaff σ) x` is continuous on `[0, 1] × ℝ²`
      let smL : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := (s - t) • ContinuousLinearMap.id ℝ (ℝ × ℝ)
      have hcongr : EqOn (fun q : ℝ × (ℝ × ℝ) => iteratedFDeriv ℝ k (gaff q.1) q.2)
          (fun q => smL.compContinuousMultilinearMap
            (iteratedFDeriv ℝ k (fun x => affFieldCLM M F (t + q.1 * (s - t)) x) q.2 +
             iteratedFDeriv ℝ k (V_bd (t + q.1 * (s - t))) q.2))
          (Icc (0 : ℝ) 1 ×ˢ univ) := by
        rintro ⟨σ, x⟩ ⟨hσ, -⟩
        have hcdA : ContDiffAt ℝ k (fun y => affFieldCLM M F (t + σ * (s - t)) y) x :=
          (affFieldCLM M F (t + σ * (s - t))).contDiff.contDiffAt.of_le le_top
        have hcdV : ContDiffAt ℝ k (V_bd (t + σ * (s - t))) x :=
          ((hV.smooth _ (hmemI σ hσ)).contDiffAt (x := x)).of_le (by exact_mod_cast hk)
        have h1 := smL.iteratedFDeriv_comp_left (f := fun y => affFieldCLM M F (t + σ * (s - t)) y +
          V_bd (t + σ * (s - t)) y) (hcdA.add hcdV) le_rfl
        have h2 := iteratedFDeriv_add_apply (x := x) (i := k) hcdA hcdV
        exact h1.trans (congrArg smL.compContinuousMultilinearMap h2)
      refine ContinuousOn.congr ?_ hcongr
      have hV_c : ContinuousOn (fun q : ℝ × (ℝ × ℝ) =>
          iteratedFDeriv ℝ k (V_bd (t + q.1 * (s - t))) q.2) (Icc (0 : ℝ) 1 ×ˢ univ) :=
        (hV.cont k hk).comp (f := fun q : ℝ × (ℝ × ℝ) => (t + q.1 * (s - t), q.2))
          (by fun_prop) (fun q hq => ⟨hmemI q.1 hq.1, mem_univ _⟩)
      have hA_c : ContinuousOn (fun q : ℝ × (ℝ × ℝ) =>
          iteratedFDeriv ℝ k (fun x => affFieldCLM M F (t + q.1 * (s - t)) x) q.2)
          (Icc (0 : ℝ) 1 ×ˢ univ) := by
        have hL_c : ContinuousOn (fun q : ℝ × (ℝ × ℝ) => affFieldCLM M F (t + q.1 * (s - t)))
            (Icc (0 : ℝ) 1 ×ˢ univ) :=
          ((continuousOn_affFieldCLM hold).mono hsub).comp
            (f := fun q : ℝ × (ℝ × ℝ) => t + q.1 * (s - t)) (by fun_prop)
            (fun q hq => hmemI q.1 hq.1)
        match k with
        | 0 =>
          have heq : (fun q : ℝ × (ℝ × ℝ) => iteratedFDeriv ℝ 0 (fun x => affFieldCLM M F (t + q.1 * (s - t)) x) q.2) =
              (continuousMultilinearCurryFin0 ℝ (ℝ × ℝ) (ℝ × ℝ)).symm ∘
                (fun q : ℝ × (ℝ × ℝ) => affFieldCLM M F (t + q.1 * (s - t)) q.2) := by
            funext q; exact ContinuousMultilinearMap.ext fun v => by simp
          rw [heq]
          exact (continuousMultilinearCurryFin0 ℝ (ℝ × ℝ) (ℝ × ℝ)).symm.continuous.comp_continuousOn
            (hL_c.clm_apply continuousOn_snd)
        | 1 =>
          have heq : (fun q : ℝ × (ℝ × ℝ) => iteratedFDeriv ℝ 1 (fun x => affFieldCLM M F (t + q.1 * (s - t)) x) q.2) =
              (continuousMultilinearCurryFin1 ℝ (ℝ × ℝ) (ℝ × ℝ)).symm ∘
                (fun q : ℝ × (ℝ × ℝ) => affFieldCLM M F (t + q.1 * (s - t))) := by
            funext q; exact ContinuousMultilinearMap.ext fun v => by
              rw [iteratedFDeriv_one_apply, ContinuousLinearMap.fderiv]; rfl
          rw [heq]
          exact (continuousMultilinearCurryFin1 ℝ (ℝ × ℝ) (ℝ × ℝ)).symm.continuous.comp_continuousOn hL_c
        | k + 2 =>
          have heq : (fun q : ℝ × (ℝ × ℝ) => iteratedFDeriv ℝ (k + 2) (fun x => affFieldCLM M F (t + q.1 * (s - t)) x) q.2) =
              fun _ => 0 := by
            funext q
            exact clm_iteratedFDeriv_eq_zero (affFieldCLM M F (t + q.1 * (s - t))) (by omega) q.2
          rw [heq]; exact continuousOn_const
      exact (ContinuousLinearMap.compContinuousMultilinearMapL ℝ
        (fun _ : Fin k => ℝ × ℝ) (ℝ × ℝ) (ℝ × ℝ) smL).continuous.comp_continuousOn (hA_c.add hV_c)
    have hYaff_eq : Yaff = fun q => constCurveCLM q + intC (nem gaff (Yaff q)) := by
      funext q
      apply ContinuousMap.ext; intro σ
      change Yaff q σ = q + intC (nem gaff (Yaff q)) σ
      have hderiv : ∀ τ : I, HasDerivWithinAt
          (fun u : ℝ => affFlow M F V_bd t0 (t + u * (s - t)) t q)
          (nem gaff (Yaff q) τ) (Icc (0 : ℝ) 1) τ := by
        intro τ
        have hfl := affFlow_hasDerivWithinAt hold ht0_pos ht0_le (by omega) hV ht (hmemI τ τ.2) q
        have hcomp := hasDerivWithinAt_comp_affine (f := fun σ => affFlow M F V_bd t0 σ t q) hfl hmemI
        have hnem : nem gaff (Yaff q) τ =
            (s - t) • (affFieldCLM M F (t + (τ : ℝ) * (s - t)) (affFlow M F V_bd t0 (t + (τ : ℝ) * (s - t)) t q) +
              V_bd (t + (τ : ℝ) * (s - t)) (affFlow M F V_bd t0 (t + (τ : ℝ) * (s - t)) t q)) := by
          have h1 := nem_apply (S := univ) (g := gaff) hgaff_sp.continuousOn
            (β := Yaff q) (fun _ => mem_univ _) τ
          rw [h1, hYaff_apply q τ]
        exact hnem.symm ▸ hcomp
      have hftc := eq_add_intC_of_hasDerivWithinAt hderiv σ
      have h0 : affFlow M F V_bd t0 (t + 0 * (s - t)) t q = q := by
        simpa using affFlow_self hold ht0_pos ht0_le (by omega) hV ht q
      rw [hYaff_apply q σ, hftc, h0]
    -- Apply `iteratedFDeriv ℝ r` to `hYaff_eq` at `p`!
    have hnem_cd : ContDiff ℝ m (fun q => nem gaff (Yaff q)) :=
      (contDiff_nem_spatial m (ℝ × ℝ) gaff hgaff_sp).comp hYaff_cd
    have hD_Yaff : iteratedFDeriv ℝ r Yaff p =
        iteratedFDeriv ℝ r constCurveCLM p +
          (intC (F := ℝ × ℝ)).compContinuousMultilinearMap
            (iteratedFDeriv ℝ r (fun q => nem gaff (Yaff q)) p) := by
      have h1 : ContDiffAt ℝ r constCurveCLM p := constCurveCLM.contDiff.contDiffAt.of_le le_top
      have h2 : ContDiffAt ℝ r (fun q => intC (nem gaff (Yaff q))) p :=
        (intC.contDiff.comp hnem_cd).contDiffAt.of_le (by exact_mod_cast hrm)
      have hadd := iteratedFDeriv_add_apply (x := p) (i := r) h1 h2
      have hcomp := (intC (F := ℝ × ℝ)).iteratedFDeriv_comp_left
        (hnem_cd.contDiffAt (x := p)) (show (r : WithTop ℕ∞) ≤ m by exact_mod_cast hrm)
      conv_lhs => rw [hYaff_eq]
      exact hadd.trans (congrArg (iteratedFDeriv ℝ r constCurveCLM p + ·) hcomp)
    -- Evaluation at `σ : I` relates `iteratedFDeriv ℝ r Yaff p v σ` to `iteratedFDeriv ℝ r (Φ (t + σ (s - t)) t) p v`!
    have hev_Yaff : ∀ (σ : I) (v : Fin r → ℝ × ℝ),
        (iteratedFDeriv ℝ r Yaff p v) σ =
          iteratedFDeriv ℝ r (fun q => affFlow M F V_bd t0 (t + (σ : ℝ) * (s - t)) t q) p v := by
      intro σ v
      let ev : C(I, ℝ × ℝ) →L[ℝ] ℝ × ℝ :=
        LinearMap.mkContinuous
          { toFun := fun f => f σ, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
          1 (fun f => by rw [one_mul]; exact f.norm_coe_le_norm σ)
      have hcomp := ev.iteratedFDeriv_comp_left (hYaff_cd.contDiffAt (x := p))
        (show (r : WithTop ℕ∞) ≤ m by exact_mod_cast hrm)
      have hfun : ev ∘ Yaff = fun q => affFlow M F V_bd t0 (t + (σ : ℝ) * (s - t)) t q :=
        funext fun q => hYaff_apply q σ
      rw [hfun] at hcomp
      exact (congrFun (congrArg DFunLike.coe hcomp) v).symm
    have hev_nem : ∀ (σ : I) (v : Fin r → ℝ × ℝ),
        (iteratedFDeriv ℝ r (fun q => nem gaff (Yaff q)) p v) σ =
          iteratedFDeriv ℝ r (fun q => gaff (σ : ℝ) (affFlow M F V_bd t0 (t + (σ : ℝ) * (s - t)) t q)) p v := by
      intro σ v
      let ev : C(I, ℝ × ℝ) →L[ℝ] ℝ × ℝ :=
        LinearMap.mkContinuous
          { toFun := fun f => f σ, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
          1 (fun f => by rw [one_mul]; exact f.norm_coe_le_norm σ)
      have hcomp := ev.iteratedFDeriv_comp_left (hnem_cd.contDiffAt (x := p))
        (show (r : WithTop ℕ∞) ≤ m by exact_mod_cast hrm)
      have hfun : ev ∘ (fun q => nem gaff (Yaff q)) =
          fun q => gaff (σ : ℝ) (affFlow M F V_bd t0 (t + (σ : ℝ) * (s - t)) t q) := funext fun q => by
        change nem gaff (Yaff q) σ = _
        rw [nem_apply (S := univ) (g := gaff) hgaff_sp.continuousOn (fun _ => mem_univ _) σ, hYaff_apply q σ]
      rw [hfun] at hcomp
      exact (congrFun (congrArg DFunLike.coe hcomp) v).symm
    -- Define the continuous scalar function `N(σ) = ∑ w : Fin r → Fin 2, ‖(iteratedFDeriv ℝ r Yaff p (basis2 ∘ w)) σ‖`!
    let N : ℝ → ℝ := fun σ =>
      ∑ w : Fin r → Fin 2,
        ‖(iteratedFDeriv ℝ r Yaff p (fun i => basis2 (w i))) (projIcc 0 1 zero_le_one σ)‖
    have hN_cont : ContinuousOn N (Icc (0 : ℝ) 1) := by
      have hcont : Continuous N := by
        dsimp only [N]
        fun_prop
      exact hcont.continuousOn
    have hnorm_le_N : ∀ σ : I,
        ‖iteratedFDeriv ℝ r (fun q => affFlow M F V_bd t0 (t + (σ : ℝ) * (s - t)) t q) p‖ ≤ N σ := by
      intro σ
      refine (norm_cmm_le_sum_basis2 r _).trans (le_of_eq ?_)
      dsimp only [N]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [projIcc_of_mem zero_le_one σ.2, hev_Yaff σ]
    -- Bound the integrand norm `‖iteratedFDeriv ℝ r (fun q => gaff τ (Φ τ q)) p‖` for every `τ : I`!
    have hst_le : |s - t| ≤ t0 := by rw [abs_le]; constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]
    have hintegrand_bd : ∀ τ : I,
        ‖iteratedFDeriv ℝ r (fun q => gaff (τ : ℝ) (affFlow M F V_bd t0 (t + (τ : ℝ) * (s - t)) t q)) p‖ ≤
          |s - t| * (Λ * N τ + if r = 1 then 0 else R_rem * exp (((r * cp : ℕ) : ℝ) * Λ * t0)) := by
      intro τ
      set tτ := t + (τ : ℝ) * (s - t)
      have htτ : tτ ∈ Icc 0 t0 := hmemI τ τ.2
      set Φτ : ℝ × ℝ → ℝ × ℝ := fun q => affFlow M F V_bd t0 tτ t q
      have hΦτ_cd : ContDiff ℝ m Φτ := contDiff_affFlow_space hold ht0_pos ht0_le (by omega) hV htτ ht
      let smL : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := (s - t) • ContinuousLinearMap.id ℝ (ℝ × ℝ)
      have hsm_norm : ‖smL‖ ≤ |s - t| := ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg _) fun x => by
        change ‖(s - t) • x‖ ≤ |s - t| * ‖x‖; rw [norm_smul, Real.norm_eq_abs]
      have hcdA : ContDiffAt ℝ r (fun q => affFieldCLM M F tτ (Φτ q)) p :=
        ((affFieldCLM M F tτ).contDiff.comp hΦτ_cd).contDiffAt.of_le (by exact_mod_cast hrm)
      have hcdV : ContDiffAt ℝ r (fun q => V_bd tτ (Φτ q)) p :=
        ((hV.smooth tτ htτ).comp hΦτ_cd).contDiffAt.of_le (by exact_mod_cast hrm)
      have h1 := smL.iteratedFDeriv_comp_left (f := fun q => affFieldCLM M F tτ (Φτ q) + V_bd tτ (Φτ q))
        (hcdA.add hcdV) le_rfl
      have h2 := iteratedFDeriv_add_apply (x := p) (i := r) hcdA hcdV
      have h3 := (affFieldCLM M F tτ).iteratedFDeriv_comp_left (hΦτ_cd.contDiffAt (x := p))
        (show (r : WithTop ℕ∞) ≤ m by exact_mod_cast hrm)
      change ‖iteratedFDeriv ℝ r (smL ∘ (fun q => affFieldCLM M F tτ (Φτ q) + V_bd tτ (Φτ q))) p‖ ≤ _
      rw [h1, show (fun q => affFieldCLM M F tτ (Φτ q) + V_bd tτ (Φτ q)) =
        (fun q => affFieldCLM M F tτ (Φτ q)) + (fun q => V_bd tτ (Φτ q)) from rfl, h2]
      refine (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans ?_
      refine (mul_le_mul_of_nonneg_right hsm_norm (norm_nonneg _)).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      -- Now bound `‖D^r (affFieldCLM ∘ Φτ) p + D^r (V_bd ∘ Φτ) p‖`!
      have hA_term : ‖iteratedFDeriv ℝ r (fun q => affFieldCLM M F tτ (Φτ q)) p‖ ≤
          ‖affFieldCLM M F tτ‖ * N τ := by
        change ‖iteratedFDeriv ℝ r ((affFieldCLM M F tτ) ∘ Φτ) p‖ ≤ _
        rw [h3]
        exact (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans
          (mul_le_mul_of_nonneg_left (hnorm_le_N τ) (norm_nonneg _))
      -- Bound `‖D^r (V_bd tτ ∘ Φτ) p‖`:
      rcases eq_or_lt_of_le hr1 with rfl | hr2
      · -- Case `r = 1`: `D^1 (V_bd ∘ Φτ) = fderiv V_bd (Φτ p) ∘ fderiv Φτ p`, norm `≤ B * N τ`!
        simp only [↓reduceIte, add_zero]
        have hV_term : ‖iteratedFDeriv ℝ 1 (fun q => V_bd tτ (Φτ q)) p‖ ≤ B * N τ := by
          rw [norm_iteratedFDeriv_one]
          have hf1 := ((hV.smooth tτ htτ).differentiable (by exact_mod_cast (show m ≠ 0 by omega)) (Φτ p)).hasFDerivAt
          have hf2 := (hΦτ_cd.differentiable (by exact_mod_cast (show m ≠ 0 by omega)) p).hasFDerivAt
          change ‖fderiv ℝ (V_bd tτ ∘ Φτ) p‖ ≤ B * N τ
          rw [(hf1.comp p hf2).fderiv]
          have hN1 : ‖fderiv ℝ Φτ p‖ ≤ N τ := by
            have := hnorm_le_N τ; rwa [norm_iteratedFDeriv_one] at this
          exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_mul (hV.fderiv_norm_le (by omega) htτ (Φτ p)) hN1 (norm_nonneg _) hB)
        have hsum_bd := (norm_add_le _ _).trans (add_le_add hA_term hV_term)
        have hΛτ := hΛ_bd tτ htτ
        have hN_nn : 0 ≤ N τ := Finset.sum_nonneg fun _ _ => norm_nonneg _
        nlinarith only [hsum_bd, hΛτ, hN_nn]
      · -- Case `r = k + 1 ≥ 2`: `D^{k+1} (V_bd ∘ Φτ) = D^k (fderiv V_bd (Φτ ·) ∘ fderiv Φτ ·)`!
        have hr_ne1 : r ≠ 1 := by omega
        simp only [hr_ne1, ↓reduceIte]
        obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
        have hk1 : 1 ≤ k := by omega
        have hV_term : ‖iteratedFDeriv ℝ (k + 1) (fun q => V_bd tτ (Φτ q)) p‖ ≤
            B * N τ + R_rem * exp ((((k + 1) * cp : ℕ) : ℝ) * Λ * t0) := by
          -- Use `norm_iteratedFDeriv_fderiv`: `‖D^{k+1} (V_bd ∘ Φτ) p‖ = ‖D^k (fderiv (V_bd ∘ Φτ)) p‖`!
          rw [← norm_iteratedFDeriv_fderiv]
          have hfd_eq : fderiv ℝ (fun q => V_bd tτ (Φτ q)) =
              fun q => (fderiv ℝ (V_bd tτ) (Φτ q)).comp (fderiv ℝ Φτ q) := funext fun q => by
            have hf1 := ((hV.smooth tτ htτ).differentiable (by exact_mod_cast (show m ≠ 0 by omega)) (Φτ q)).hasFDerivAt
            have hf2 := (hΦτ_cd.differentiable (by exact_mod_cast (show m ≠ 0 by omega)) q).hasFDerivAt
            exact (hf1.comp q hf2).fderiv
          rw [hfd_eq]
          -- Apply bilinear Leibniz rule `ContinuousLinearMap.compL` to `A(q) = fderiv (V_bd tτ) (Φτ q)` and `B(q) = fderiv Φτ q`!
          set Afun : ℝ × ℝ → ((ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) := fun q => fderiv ℝ (V_bd tτ) (Φτ q)
          set Bfun : ℝ × ℝ → ((ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) := fun q => fderiv ℝ Φτ q
          have hA_cd : ContDiff ℝ k Afun :=
            (((hV.smooth tτ htτ).of_le (by exact_mod_cast hrm)).fderiv_right le_rfl).comp
              (hΦτ_cd.of_le (by exact_mod_cast (show k ≤ m by omega)))
          have hB_cd : ContDiff ℝ k Bfun :=
            (hΦτ_cd.of_le (by exact_mod_cast hrm)).fderiv_right le_rfl
          have hleib : ‖iteratedFDeriv ℝ k (fun q => (Afun q).comp (Bfun q)) p‖ ≤
              ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) *
                ‖iteratedFDeriv ℝ j Afun p‖ * ‖iteratedFDeriv ℝ (k - j) Bfun p‖ := by
            have hcompL := (ContinuousLinearMap.compL ℝ (ℝ × ℝ) (ℝ × ℝ) (ℝ × ℝ)).norm_iteratedFDeriv_le_of_bilinear
              (f := Afun) (g := Bfun) hA_cd hB_cd p (n := k) le_rfl
            have hcompL_norm := ContinuousLinearMap.norm_compL_le ℝ (ℝ × ℝ) (ℝ × ℝ) (ℝ × ℝ)
            refine hcompL.trans ?_
            have hsum_nn : 0 ≤ ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) *
                ‖iteratedFDeriv ℝ j Afun p‖ * ‖iteratedFDeriv ℝ (k - j) Bfun p‖ :=
              Finset.sum_nonneg fun _ _ => by positivity
            exact (mul_le_mul_of_nonneg_right hcompL_norm hsum_nn).trans (by rw [one_mul])
          -- Split `j = 0` from `1 ≤ j ≤ k`!
          rw [Finset.sum_range_succ'] at hleib
          have hj0 : (k.choose 0 : ℝ) * ‖iteratedFDeriv ℝ 0 Afun p‖ * ‖iteratedFDeriv ℝ (k - 0) Bfun p‖ ≤ B * N τ := by
            simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, norm_iteratedFDeriv_zero,
              Nat.sub_zero, Bfun, norm_iteratedFDeriv_fderiv]
            exact mul_le_mul (hV.fderiv_norm_le (by omega) htτ (Φτ p)) (hnorm_le_N τ) (norm_nonneg _) hB
          -- Bound each `j = j' + 1` term (`0 ≤ j' < k`, so `1 ≤ j' + 1 ≤ k` and `1 ≤ k - (j' + 1) + 1 ≤ k`)!
          have hj_pos : ∀ j' ∈ Finset.range k,
              (k.choose (j' + 1) : ℝ) * ‖iteratedFDeriv ℝ (j' + 1) Afun p‖ *
                ‖iteratedFDeriv ℝ (k - (j' + 1)) Bfun p‖ ≤
              (k.choose (j' + 1) : ℝ) *
                (((k + 1).factorial : ℝ) * (B + 1) * (2 * Cp) ^ (k + 1) * (2 : ℝ) ^ (k + 1) *
                  exp ((((k + 1) * cp : ℕ) : ℝ) * Λ * t0)) := by
            intro j' hj'
            have hj'lt : j' < k := Finset.mem_range.mp hj'
            have hB_j : ‖iteratedFDeriv ℝ (k - (j' + 1)) Bfun p‖ ≤ Cp * exp ((cp : ℝ) * Λ * t0) := by
              change ‖iteratedFDeriv ℝ (k - (j' + 1)) (fderiv ℝ Φτ) p‖ ≤ _
              rw [norm_iteratedFDeriv_fderiv]
              exact hPrev (k - (j' + 1) + 1) (by omega) (by omega) hold ht0_pos ht0_le hΛ hΛ_bd hV htτ ht p
            -- Bound `‖iteratedFDeriv ℝ (j' + 1) Afun p‖ = ‖iteratedFDeriv ℝ (j' + 1) (fderiv (V_bd tτ) ∘ Φτ) p‖`
            -- via `norm_iteratedFDeriv_comp_le`!
            have hExp_ge1 : 1 ≤ exp ((cp : ℝ) * Λ * t0) :=
              one_le_exp (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith only [hΛ])) ht0_pos.le)
            have hD_ge1 : 1 ≤ Cp * exp ((cp : ℝ) * Λ * t0) := by nlinarith only [hCp1, hExp_ge1]
            have hA_j : ‖iteratedFDeriv ℝ (j' + 1) Afun p‖ ≤
                ((j' + 1).factorial : ℝ) * B * (Cp * exp ((cp : ℝ) * Λ * t0)) ^ (j' + 1) := by
              have hcomp_bd := norm_iteratedFDeriv_comp_le (𝕜 := ℝ) (n := j' + 1) (N := (k : WithTop ℕ∞))
                (g := fderiv ℝ (V_bd tτ)) (f := Φτ)
                (((hV.smooth tτ htτ).of_le (by exact_mod_cast hrm)).fderiv_right le_rfl)
                (hΦτ_cd.of_le (by exact_mod_cast (show k ≤ m by omega)))
                (by exact_mod_cast (show j' + 1 ≤ k by omega))
                p (C := B) (D := Cp * exp ((cp : ℝ) * Λ * t0))
                (fun l hl => by
                  rw [norm_iteratedFDeriv_fderiv]
                  exact hV.bound tτ htτ (l + 1) (by omega) (Φτ p))
                (fun l hl1 hl2 =>
                  (hPrev l hl1 (by omega) hold ht0_pos ht0_le hΛ hΛ_bd hV htτ ht p).trans
                    (le_self_pow₀ hD_ge1 (by omega)))
              exact hcomp_bd
            -- Combine `hA_j * hB_j`!
            have hpow_le : (Cp * exp ((cp : ℝ) * Λ * t0)) ^ (j' + 1) * (Cp * exp ((cp : ℝ) * Λ * t0)) ≤
                (2 * Cp) ^ (k + 1) * exp ((((k + 1) * cp : ℕ) : ℝ) * Λ * t0) := by
              have h1 : (Cp * exp ((cp : ℝ) * Λ * t0)) ^ (j' + 1) * (Cp * exp ((cp : ℝ) * Λ * t0)) =
                  Cp ^ (j' + 2) * (exp ((cp : ℝ) * Λ * t0)) ^ (j' + 2) := by
                rw [mul_pow]; ring
              rw [h1, ← Real.exp_natCast_mul]
              have hCpow : Cp ^ (j' + 2) ≤ (2 * Cp) ^ (k + 1) := by
                calc Cp ^ (j' + 2) ≤ Cp ^ (k + 1) := pow_le_pow_right₀ hCp1 (by omega)
                  _ ≤ (2 * Cp) ^ (k + 1) := pow_le_pow_left₀ (by linarith only [hCp1]) (by linarith only [hCp1]) (k + 1)
              have hEpow : exp (((j' + 2 : ℕ) : ℝ) * ((cp : ℝ) * Λ * t0)) ≤
                  exp ((((k + 1) * cp : ℕ) : ℝ) * Λ * t0) := by
                apply Real.exp_le_exp.mpr
                have hle : ((j' + 2 : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
                have hnn : 0 ≤ (cp : ℝ) * Λ * t0 :=
                  mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith only [hΛ])) ht0_pos.le
                rw [Nat.cast_mul]; nlinarith only [hle, hnn]
              exact mul_le_mul hCpow hEpow (exp_pos _).le (pow_nonneg (by linarith only [hCp1]) _)
            have hfac_le : ((j' + 1).factorial : ℝ) ≤ ((k + 1).factorial : ℝ) :=
              Nat.cast_le.mpr (Nat.factorial_le (by omega))
            have hprod_AB : ‖iteratedFDeriv ℝ (j' + 1) Afun p‖ * ‖iteratedFDeriv ℝ (k - (j' + 1)) Bfun p‖ ≤
                ((k + 1).factorial : ℝ) * (B + 1) * (2 * Cp) ^ (k + 1) * (2 : ℝ) ^ (k + 1) *
                  exp ((((k + 1) * cp : ℕ) : ℝ) * Λ * t0) := by
              have h2pow : (1 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := one_le_pow₀ (by norm_num)
              have hA_rhs_nn : 0 ≤ ((j' + 1).factorial : ℝ) * B * (Cp * exp ((cp : ℝ) * Λ * t0)) ^ (j' + 1) :=
                mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hB) (pow_nonneg (by linarith only [hD_ge1]) _)
              have hpow_lhs_nn : 0 ≤ (Cp * exp ((cp : ℝ) * Λ * t0)) ^ (j' + 1) * (Cp * exp ((cp : ℝ) * Λ * t0)) :=
                mul_nonneg (pow_nonneg (by linarith only [hD_ge1]) _) (by linarith only [hD_ge1])
              have hfacB_nn : 0 ≤ ((k + 1).factorial : ℝ) * (B + 1) :=
                mul_nonneg (Nat.cast_nonneg _) (by linarith only [hB])
              have h2Cp_nn : 0 ≤ (2 * Cp) ^ (k + 1) := pow_nonneg (by linarith only [hCp1]) _
              calc ‖iteratedFDeriv ℝ (j' + 1) Afun p‖ * ‖iteratedFDeriv ℝ (k - (j' + 1)) Bfun p‖
                  ≤ (((j' + 1).factorial : ℝ) * B * (Cp * exp ((cp : ℝ) * Λ * t0)) ^ (j' + 1)) *
                      (Cp * exp ((cp : ℝ) * Λ * t0)) :=
                    mul_le_mul hA_j hB_j (norm_nonneg _) hA_rhs_nn
                _ = ((j' + 1).factorial : ℝ) * B *
                      ((Cp * exp ((cp : ℝ) * Λ * t0)) ^ (j' + 1) * (Cp * exp ((cp : ℝ) * Λ * t0))) := by ring
                _ ≤ ((k + 1).factorial : ℝ) * (B + 1) *
                      ((2 * Cp) ^ (k + 1) * exp ((((k + 1) * cp : ℕ) : ℝ) * Λ * t0)) := by
                    have h1 : ((j' + 1).factorial : ℝ) * B ≤ ((k + 1).factorial : ℝ) * (B + 1) :=
                      mul_le_mul hfac_le (by linarith only) hB (Nat.cast_nonneg _)
                    exact mul_le_mul h1 hpow_le hpow_lhs_nn hfacB_nn
                _ ≤ ((k + 1).factorial : ℝ) * (B + 1) * (2 * Cp) ^ (k + 1) * (2 : ℝ) ^ (k + 1) *
                      exp ((((k + 1) * cp : ℕ) : ℝ) * Λ * t0) := by
                    have hnn : 0 ≤ ((k + 1).factorial : ℝ) * (B + 1) * (2 * Cp) ^ (k + 1) *
                        exp ((((k + 1) * cp : ℕ) : ℝ) * Λ * t0) :=
                      mul_nonneg (mul_nonneg hfacB_nn h2Cp_nn) (exp_pos _).le
                    nlinarith only [h2pow, hnn]
            have hch_nn : (0 : ℝ) ≤ (k.choose (j' + 1) : ℝ) := Nat.cast_nonneg _
            calc (k.choose (j' + 1) : ℝ) * ‖iteratedFDeriv ℝ (j' + 1) Afun p‖ *
                  ‖iteratedFDeriv ℝ (k - (j' + 1)) Bfun p‖
                = (k.choose (j' + 1) : ℝ) *
                    (‖iteratedFDeriv ℝ (j' + 1) Afun p‖ * ‖iteratedFDeriv ℝ (k - (j' + 1)) Bfun p‖) := by ring
              _ ≤ _ := mul_le_mul_of_nonneg_left hprod_AB hch_nn
          have hsum_pos : ∑ j' ∈ Finset.range k, (k.choose (j' + 1) : ℝ) *
                ‖iteratedFDeriv ℝ (j' + 1) Afun p‖ * ‖iteratedFDeriv ℝ (k - (j' + 1)) Bfun p‖ ≤
              R_rem * exp ((((k + 1) * cp : ℕ) : ℝ) * Λ * t0) := by
            refine (Finset.sum_le_sum hj_pos).trans ?_
            rw [← Finset.sum_mul]
            have hch_sum : ∑ j' ∈ Finset.range k, (k.choose (j' + 1) : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by
              have h1 : (∑ j' ∈ Finset.range k, k.choose (j' + 1) : ℕ) ≤ 2 ^ k := by
                have htot := Nat.sum_range_choose k
                rw [Finset.sum_range_succ'] at htot
                omega
              have h2 : (∑ j' ∈ Finset.range k, (k.choose (j' + 1) : ℝ)) ≤ (2 : ℝ) ^ k := by
                exact_mod_cast h1
              exact h2.trans (pow_le_pow_right₀ (by norm_num) (by omega))
            have hnn : 0 ≤ ((k + 1).factorial : ℝ) * (B + 1) * (2 * Cp) ^ (k + 1) * (2 : ℝ) ^ (k + 1) *
                exp ((((k + 1) * cp : ℕ) : ℝ) * Λ * t0) :=
              mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith only [hB]))
                (pow_nonneg (by linarith only [hCp1]) _)) (pow_nonneg zero_le_two _)) (exp_pos _).le
            calc (∑ j' ∈ Finset.range k, (k.choose (j' + 1) : ℝ)) *
                  (((k + 1).factorial : ℝ) * (B + 1) * (2 * Cp) ^ (k + 1) * (2 : ℝ) ^ (k + 1) *
                    exp ((((k + 1) * cp : ℕ) : ℝ) * Λ * t0))
                ≤ (2 : ℝ) ^ (k + 1) * (((k + 1).factorial : ℝ) * (B + 1) * (2 * Cp) ^ (k + 1) *
                    (2 : ℝ) ^ (k + 1) * exp ((((k + 1) * cp : ℕ) : ℝ) * Λ * t0)) :=
                  mul_le_mul_of_nonneg_right hch_sum hnn
              _ = R_rem * exp ((((k + 1) * cp : ℕ) : ℝ) * Λ * t0) := by dsimp only [R_rem]; ring
          linarith only [hleib, hj0, hsum_pos]
        have hsum_bd := (norm_add_le _ _).trans (add_le_add hA_term hV_term)
        have hΛτ := hΛ_bd tτ htτ
        have hN_nn : 0 ≤ N τ := Finset.sum_nonneg fun _ _ => norm_nonneg _
        nlinarith only [hsum_bd, hΛτ, hN_nn]
    -- Now assemble the integral Grönwall inequality for `N σ` on `[0, 1]`!
    let C_init : ℝ := (2 : ℝ) ^ r + (2 : ℝ) ^ r * t0 * (if r = 1 then 0 else R_rem * exp (((r * cp : ℕ) : ℝ) * Λ * t0))
    let K_gron : ℝ := (2 : ℝ) ^ r * t0 * Λ
    have hN_ineq : ∀ σ ∈ Icc (0 : ℝ) 1, N σ ≤ C_init + K_gron * ∫ τ in (0 : ℝ)..σ, N τ := by
      intro σ hσ
      set σI : I := ⟨σ, hσ⟩
      have hterm_w : ∀ w : Fin r → Fin 2,
          ‖(iteratedFDeriv ℝ r Yaff p (fun i => basis2 (w i))) σI‖ ≤
            1 + t0 * (if r = 1 then 0 else R_rem * exp (((r * cp : ℕ) : ℝ) * Λ * t0)) +
              (t0 * Λ) * ∫ τ in (0 : ℝ)..σ, N τ := by
        intro w
        have heval := congrFun (congrArg (fun f : C(I, ℝ × ℝ) => (f : I → ℝ × ℝ))
          (congrFun (congrArg DFunLike.coe hD_Yaff) (fun i => basis2 (w i)))) σI
        change ‖(iteratedFDeriv ℝ r Yaff p (fun i => basis2 (w i))) σI‖ ≤ _
        rw [heval]
        change ‖(iteratedFDeriv ℝ r constCurveCLM p (fun i => basis2 (w i))) σI +
            intC (iteratedFDeriv ℝ r (fun q => nem gaff (Yaff q)) p (fun i => basis2 (w i))) σI‖ ≤ _
        have hconst_bd : ‖(iteratedFDeriv ℝ r constCurveCLM p (fun i => basis2 (w i))) σI‖ ≤ 1 := by
          rcases eq_or_lt_of_le hr1 with rfl | hr2
          · have h1 : iteratedFDeriv ℝ 1 constCurveCLM p (fun i => basis2 (w i)) =
                constCurveCLM (basis2 (w 0)) := by
              simp [ContinuousLinearMap.fderiv]
            rw [h1, constCurveCLM_apply, norm_basis2]
          · have h0 : iteratedFDeriv ℝ r constCurveCLM p = 0 := clm_iteratedFDeriv_eq_zero constCurveCLM hr2 p
            rw [h0]; simp
        have hint_bd : ‖intC (iteratedFDeriv ℝ r (fun q => nem gaff (Yaff q)) p (fun i => basis2 (w i))) σI‖ ≤
            t0 * (if r = 1 then 0 else R_rem * exp (((r * cp : ℕ) : ℝ) * Λ * t0)) +
              (t0 * Λ) * ∫ τ in (0 : ℝ)..σ, N τ := by
          rw [intC_apply]
          calc ‖∫ τ in (0 : ℝ)..σ, (iteratedFDeriv ℝ r (fun q => nem gaff (Yaff q)) p
                  (fun i => basis2 (w i))) (projIcc 0 1 zero_le_one τ)‖
              ≤ ∫ τ in (0 : ℝ)..σ, ‖(iteratedFDeriv ℝ r (fun q => nem gaff (Yaff q)) p
                  (fun i => basis2 (w i))) (projIcc 0 1 zero_le_one τ)‖ :=
                intervalIntegral.norm_integral_le_integral_norm hσ.1
            _ ≤ ∫ τ in (0 : ℝ)..σ, (t0 * Λ * N τ +
                  t0 * (if r = 1 then 0 else R_rem * exp (((r * cp : ℕ) : ℝ) * Λ * t0))) := by
                refine intervalIntegral.integral_mono_on hσ.1
                  ((continuous_comp_projIcc _).norm.intervalIntegrable _ _)
                  (((hN_cont.mono (Icc_subset_Icc le_rfl hσ.2)).const_mul _ |>.add
                    continuousOn_const).intervalIntegrable_of_Icc hσ.1) fun τ hτ => ?_
                have hτI : τ ∈ Icc (0 : ℝ) 1 := ⟨hτ.1, hτ.2.trans hσ.2⟩
                rw [projIcc_of_mem zero_le_one hτI]
                set τI : I := ⟨τ, hτI⟩
                rw [hev_nem τI]
                have h1 := (iteratedFDeriv ℝ r (fun q => gaff τ (affFlow M F V_bd t0 (t + τ * (s - t)) t q)) p).le_opNorm
                  (fun i => basis2 (w i))
                simp only [norm_basis2, Finset.prod_const_one, mul_one] at h1
                have h2 := hintegrand_bd τI
                have hN_nn : 0 ≤ N τ := Finset.sum_nonneg fun _ _ => norm_nonneg _
                have hrem_nn : 0 ≤ (if r = 1 then 0 else R_rem * exp (((r * cp : ℕ) : ℝ) * Λ * t0)) := by
                  split_ifs; exact le_rfl; dsimp [R_rem]; positivity
                have h3 : |s - t| * (Λ * N τ + if r = 1 then 0 else R_rem * exp (((r * cp : ℕ) : ℝ) * Λ * t0)) ≤
                    t0 * (Λ * N τ + if r = 1 then 0 else R_rem * exp (((r * cp : ℕ) : ℝ) * Λ * t0)) :=
                  mul_le_mul_of_nonneg_right hst_le (by positivity)
                linarith
            _ = (t0 * Λ) * (∫ τ in (0 : ℝ)..σ, N τ) +
                  σ * (t0 * (if r = 1 then 0 else R_rem * exp (((r * cp : ℕ) : ℝ) * Λ * t0))) := by
                rw [intervalIntegral.integral_add
                  (((hN_cont.mono (Icc_subset_Icc le_rfl hσ.2)).const_mul _).intervalIntegrable_of_Icc hσ.1)
                  intervalIntegrable_const, intervalIntegral.integral_const_mul,
                  intervalIntegral.integral_const, sub_zero, smul_eq_mul]
            _ ≤ (t0 * Λ) * (∫ τ in (0 : ℝ)..σ, N τ) +
                  1 * (t0 * (if r = 1 then 0 else R_rem * exp (((r * cp : ℕ) : ℝ) * Λ * t0))) := by
                have hrem_nn : 0 ≤ t0 * (if r = 1 then 0 else R_rem * exp (((r * cp : ℕ) : ℝ) * Λ * t0)) := by
                  split_ifs; exact mul_nonneg ht0_pos.le le_rfl; dsimp [R_rem]; positivity
                linarith [mul_le_mul_of_nonneg_right hσ.2 hrem_nn]
            _ = _ := by ring
        have htri := norm_add_le
          ((iteratedFDeriv ℝ r constCurveCLM p (fun i => basis2 (w i))) σI)
          (intC (iteratedFDeriv ℝ r (fun q => nem gaff (Yaff q)) p (fun i => basis2 (w i))) σI)
        linarith
      have hcard : (Finset.univ : Finset (Fin r → Fin 2)).card = 2 ^ r := by simp
      calc N σ = ∑ w : Fin r → Fin 2, ‖(iteratedFDeriv ℝ r Yaff p (fun i => basis2 (w i))) σI‖ := by
            dsimp only [N]; refine Finset.sum_congr rfl fun w _ => ?_; rw [projIcc_of_mem zero_le_one hσ]
        _ ≤ ∑ _w : Fin r → Fin 2, (1 + t0 * (if r = 1 then 0 else R_rem * exp (((r * cp : ℕ) : ℝ) * Λ * t0)) +
              (t0 * Λ) * ∫ τ in (0 : ℝ)..σ, N τ) := Finset.sum_le_sum fun w _ => hterm_w w
        _ = (2 : ℝ) ^ r * (1 + t0 * (if r = 1 then 0 else R_rem * exp (((r * cp : ℕ) : ℝ) * Λ * t0)) +
              (t0 * Λ) * ∫ τ in (0 : ℝ)..σ, N τ) := by
            rw [Finset.sum_const, hcard, nsmul_eq_mul]; push_cast; rfl
        _ = C_init + K_gron * ∫ τ in (0 : ℝ)..σ, N τ := by dsimp only [C_init, K_gron]; ring
    have hgron := forward_linear_gronwall_unit (by positivity) hN_cont hN_ineq 1 ⟨zero_le_one, le_rfl⟩
    have hfinal_le : ‖iteratedFDeriv ℝ r (fun q => affFlow M F V_bd t0 s t q) p‖ ≤ N 1 := by
      have h1 := hnorm_le_N 1
      simpa using h1
    refine hfinal_le.trans (hgron.trans ?_)
    -- Bound `C_init * exp (K_gron * 1) ≤ C_out * exp (c_out * Λ * t0)`!
    have ht0_exp : t0 ≤ exp (Λ * t0) := by
      have h1 : t0 ≤ Λ * t0 := by nlinarith
      exact h1.trans (le_trans (by linarith) (Real.add_one_le_exp (Λ * t0)))
    have hCinit_le : C_init ≤ C_out * exp ((((r * cp + 1 : ℕ) : ℝ) * Λ * t0)) := by
      dsimp only [C_init]
      have hExp1 : 1 ≤ exp ((((r * cp + 1 : ℕ) : ℝ) * Λ * t0)) := one_le_exp (by positivity)
      have hterm2 : t0 * (if r = 1 then 0 else R_rem * exp (((r * cp : ℕ) : ℝ) * Λ * t0)) ≤
          R_rem * exp ((((r * cp + 1 : ℕ) : ℝ) * Λ * t0)) := by
        split_ifs
        · rw [mul_zero]; dsimp [R_rem]; positivity
        · calc t0 * (R_rem * exp (((r * cp : ℕ) : ℝ) * Λ * t0))
              = R_rem * (t0 * exp (((r * cp : ℕ) : ℝ) * Λ * t0)) := by ring
            _ ≤ R_rem * (exp (Λ * t0) * exp (((r * cp : ℕ) : ℝ) * Λ * t0)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ht0_exp (exp_pos _).le)
                  (by dsimp [R_rem]; positivity)
            _ = R_rem * exp ((((r * cp + 1 : ℕ) : ℝ) * Λ * t0)) := by
                rw [← Real.exp_add]; congr 2; push_cast; ring
      have hC_ge : (2 : ℝ) ^ r + (2 : ℝ) ^ r * R_rem ≤ C_out := le_max_right _ _
      calc (2 : ℝ) ^ r + (2 : ℝ) ^ r * t0 * (if r = 1 then 0 else R_rem * exp (((r * cp : ℕ) : ℝ) * Λ * t0))
          = (2 : ℝ) ^ r * 1 + (2 : ℝ) ^ r * (t0 * (if r = 1 then 0 else R_rem * exp (((r * cp : ℕ) : ℝ) * Λ * t0))) := by ring
        _ ≤ (2 : ℝ) ^ r * exp ((((r * cp + 1 : ℕ) : ℝ) * Λ * t0)) +
              (2 : ℝ) ^ r * (R_rem * exp ((((r * cp + 1 : ℕ) : ℝ) * Λ * t0))) :=
            add_le_add (mul_le_mul_of_nonneg_left hExp1 (by positivity))
              (mul_le_mul_of_nonneg_left hterm2 (by positivity))
        _ = ((2 : ℝ) ^ r + (2 : ℝ) ^ r * R_rem) * exp ((((r * cp + 1 : ℕ) : ℝ) * Λ * t0)) := by ring
        _ ≤ C_out * exp ((((r * cp + 1 : ℕ) : ℝ) * Λ * t0)) :=
            mul_le_mul_of_nonneg_right hC_ge (exp_pos _).le
    calc C_init * exp (K_gron * 1)
        ≤ (C_out * exp ((((r * cp + 1 : ℕ) : ℝ) * Λ * t0))) * exp (K_gron * 1) :=
          mul_le_mul_of_nonneg_right hCinit_le (exp_pos _).le
      _ = C_out * exp ((((r * cp + 1 : ℕ) : ℝ) * Λ * t0) + K_gron * 1) := by
          rw [mul_assoc, ← Real.exp_add]
      _ ≤ C_out * exp ((c_out : ℝ) * Λ * t0) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by dsimp [C_out]; positivity)
          dsimp only [K_gron, c_out]
          push_cast
          nlinarith [mul_nonneg (show 0 ≤ Λ by linarith) ht0_pos.le]

end SQG.BackScalar
