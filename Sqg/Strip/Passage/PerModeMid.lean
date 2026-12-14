/-
`sqg.tex`, Section 9 (`s:passage`, §§9.1–9.6, lines 1620–1880):
Unified mid-frequency (`Q^{-3010} ≤ k ≤ 3/2`) exact-projection `H1D j` graph solver
`mid_freq_graph_solver` assembled from the helper engines in `PerModeMidAux.lean`.
-/
import Sqg.Strip.Passage.PerModeMidAux

open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal RealInnerProductSpace

noncomputable section

namespace SQG.PassageAux

set_option maxHeartbeats 800000 in
/-- Helper 5 for `mid_freq_graph_solver`: build the raw inhomogeneous solver `Z_inh` and
homogeneous solutions `Z_hom1, Z_hom2` anchored at `s_anc`, with linearity, `inclPairCLM`
consistency, pair intertwining, and raw `D.Q ^ C_raw` weighted `H1D j` bounds. -/
private theorem mid_freq_raw_solvers {S : Shear} {c C cr Cr α₀ C_fr : ℝ} (hS : GoodShear S c C)
    (hCr : 0 ≤ Cr) (m : ℕ) (D : SmoothCoeffsData S cr Cr α₀ C_fr)
    {k : ℝ} (hk_lo : D.Q ^ (-3010 : ℝ) ≤ k) (hk_hi : k ≤ 3 / 2)
    (C_pass : ℝ) (hCpass_pos : 0 < C_pass)
    (s_anc : ℝ) (hsanc_I : s_anc ∈ Icc D.s₀ D.s_b) (hsanc_all : s_anc ∈ Icc D.s₀ D.s_e)
    (v_anc : L2Eplus S.P.lo S.P.hi × L2Eplus S.P.lo S.P.hi)
    (vSol_c : (ℝ → L2Eplus S.P.lo S.P.hi × L2Eplus S.P.lo S.P.hi) → ℝ → ℝ →
      L2Eplus S.P.lo S.P.hi × L2Eplus S.P.lo S.P.hi)
    (c_anc_c : (ℝ → L2Eplus S.P.lo S.P.hi × L2Eplus S.P.lo S.P.hi) → ℝ → ℝ)
    (hode_c : let hk : 0 < k := lt_of_lt_of_le (rpow_pos_of_pos D.Q_pos _) hk_lo
      let M_mode := D.toSmoothMode hk le_rfl (D.s0_lt_se hS) le_rfl
      ∀ (g : ℝ → L2Eplus S.P.lo S.P.hi × L2Eplus S.P.lo S.P.hi) (a : ℝ),
      ContinuousOn g (Icc D.s₀ D.s_e) →
      (∀ t ∈ Icc D.s₀ D.s_e, HasDerivWithinAt (vSol_c g a)
        (pairOp (M_mode.κ t) (opDExt hS M_mode t) (opKExt hS M_mode t) (vSol_c g a t) + g t)
        (Icc D.s₀ D.s_e) t) ∧
      vSol_c g a s_anc = c_anc_c g a • v_anc ∧
      |c_anc_c g a| / D.wt s_anc ≤ D.Q ^ C_pass * (|a| + ∫ τ in D.s₀..D.s_e, ‖g τ‖ / D.wt τ) ∧
      ∀ s ∈ Icc D.s₀ D.s_e,
        ‖vSol_c g a s‖ / D.wt s ≤ D.Q ^ C_pass * (|a| + ∫ τ in D.s₀..D.s_e, ‖g τ‖ / D.wt τ))
    (c_anc_L1 : Lp (L2Eplus S.P.lo S.P.hi × L2Eplus S.P.lo S.P.hi) 1 (volume.restrict (Icc D.s₀ D.s_e)) →L[ℝ] ℝ)
    (vSol_L1 : Lp (L2Eplus S.P.lo S.P.hi × L2Eplus S.P.lo S.P.hi) 1 (volume.restrict (Icc D.s₀ D.s_e)) →L[ℝ]
      C(Icc D.s₀ D.s_e, L2Eplus S.P.lo S.P.hi × L2Eplus S.P.lo S.P.hi))
    (_hcL1_bd : ∀ x, |c_anc_L1 x| / D.wt s_anc ≤ D.Q ^ C_pass * ∫ τ in D.s₀..D.s_e, ‖(x : ℝ → _) τ‖ / D.wt τ)
    (hvL1_bd : ∀ x (s : Icc D.s₀ D.s_e), ‖vSol_L1 x s‖ / D.wt s ≤ D.Q ^ C_pass * ∫ τ in D.s₀..D.s_e, ‖(x : ℝ → _) τ‖ / D.wt τ)
    (hvL1_mild : let hk : 0 < k := lt_of_lt_of_le (rpow_pos_of_pos D.Q_pos _) hk_lo
      let M_mode := D.toSmoothMode hk le_rfl (D.s0_lt_se hS) le_rfl
      ∀ (g : ℝ → L2Eplus S.P.lo S.P.hi × L2Eplus S.P.lo S.P.hi) (M_g : ℝ)
        (hgm : AEStronglyMeasurable g (volume.restrict (Icc D.s₀ D.s_e)))
        (hgb : ∀ τ ∈ Icc D.s₀ D.s_e, ‖g τ‖ ≤ M_g),
      let x := (memLp_one_Icc_of_bdd hgm hgb).toLp g
      vSol_L1 x ⟨s_anc, hsanc_all⟩ = c_anc_L1 x • v_anc ∧
      ∀ t : Icc D.s₀ D.s_e, vSol_L1 x t = c_anc_L1 x • v_anc +
        ∫ τ in s_anc..(t : ℝ),
          (pairOp (M_mode.κ τ) (opDExt hS M_mode τ) (opKExt hS M_mode τ)
            (vSol_L1 x (Set.projIcc D.s₀ D.s_e (D.s0_lt_se hS).le τ)) + g τ))
    (Z_anc1 : ∀ (j : ℕ), j ≤ m → H1D S.P.lo S.P.hi j × H1D S.P.lo S.P.hi j)
    (hZanc1_inc : ∀ {i j : ℕ} (hij : i ≤ j) (hj : j ≤ m), inclPairCLM hS hij (Z_anc1 j hj) = Z_anc1 i (hij.trans hj))
    (hZanc1_props : let E_anc : ℝ := 1501 * ((2 * m + 1) * m : ℝ) + 3015 * ((m + 1 : ℕ) : ℝ) + 2000
      ∀ (j : ℕ) (hj : j ≤ m),
        toPair2CLM hS j (Z_anc1 j hj) = v_anc ∧ toPair1CLM hS j (Z_anc1 j hj) = 0 ∧
        ‖Z_anc1 j hj‖ ≤ D.Q ^ E_anc * ‖v_anc‖)
    (K_rec : Fin (m + 1) → ℝ) (hKrec_pos : ∀ r, 0 < K_rec r)
    (hKrec : ∀ j : Fin (m + 1),
      ∀ {s_a s_b s_star : ℝ} (hsab : s_a ≤ s_b) (hss : s_star ∈ Icc s_a s_b)
        {κ B wt : ℝ → ℝ},
        ContinuousOn κ (Icc s_a s_b) → ContinuousOn B (Icc s_a s_b) →
        (∀ t ∈ Icc s_a s_b, 0 < κ t) → (∀ t ∈ Icc s_a s_b, 0 ≤ B t) →
        ContinuousOn wt (Icc s_a s_b) → (∀ t ∈ Icc s_a s_b, 0 < wt t) →
        MonotoneOn wt (Icc s_a s_b) → (∀ t ∈ Icc s_a s_star, wt t = wt s_star) →
        ∀ {F : ℝ → H1D S.P.lo S.P.hi j.1 × H1D S.P.lo S.P.hi j.1} {M_F : ℝ},
        AEStronglyMeasurable F (volume.restrict (Icc s_a s_b)) →
        (∀ t ∈ Icc s_a s_b, ‖F t‖ ≤ M_F) →
        ∀ (ab : C(Icc s_a s_b, H1D S.P.lo S.P.hi j.1 × H1D S.P.lo S.P.hi j.1)),
        (∀ t : Icc s_a s_b, ab t = ab ⟨s_star, hss⟩ + ∫ τ in s_star..(t : ℝ),
          ((if h : 0 < κ τ then graphOpPair hS j.1 h (B τ) else 0) (ab (Set.projIcc s_a s_b hsab τ)) + F τ)) →
        ∀ s : Icc s_a s_b,
          ‖ab s‖ / wt s ≤ K_rec j * (1 + ∫ t in s_a..s_b, κ t * (1 + B t)) ^ j.1 *
            (‖ab ⟨s_star, hss⟩‖ / wt s_star +
              ∫ t in s_a..s_b,
                (‖toPair1CLM hS j.1 (ab (Set.projIcc s_a s_b hsab t))‖ +
                 ‖toPair2CLM hS j.1 (ab (Set.projIcc s_a s_b hsab t))‖ + ‖F t‖) / wt t))
    (hK_inh : 2 * ((∑ r : Fin (m + 1), K_rec r) + 1) * (4 + 2 * Cr) ^ m *
      (((∑ r : Fin (m + 1), (‖toPair1CLM hS r.1‖ + ‖toPair2CLM hS r.1‖)) + 1) + 1) ≤ D.Q)
    (hK_hom : 2 * ((∑ r : Fin (m + 1), K_rec r) + 1) * (4 + 2 * Cr) ^ m ≤ D.Q) :
    let I := Icc D.s₀ D.s_e
    let HPair := L2Eplus S.P.lo S.P.hi × L2Eplus S.P.lo S.P.hi
    let E_anc : ℝ := 1501 * ((2 * m + 1) * m : ℝ) + 3015 * ((m + 1 : ℕ) : ℝ) + 2000
    let C_raw : ℝ := C_pass + 4505 * (m : ℝ) + E_anc + 20
    let Aop : ∀ j : ℕ, ℝ → ((H1D S.P.lo S.P.hi j × H1D S.P.lo S.P.hi j) →L[ℝ]
      (H1D S.P.lo S.P.hi j × H1D S.P.lo S.P.hi j)) :=
      fun j τ => if h : 0 < k * D.lam τ then graphOpPair hS j h (D.B τ) else 0
    ∃ (pairLp : ∀ (j : ℕ), (ℝ → H1D S.P.lo S.P.hi j × H1D S.P.lo S.P.hi j) →
        Lp HPair 1 (volume.restrict I) × Lp HPair 1 (volume.restrict I))
      (Z_inh : ∀ (j : ℕ), j ≤ m → (ℝ → H1D S.P.lo S.P.hi j × H1D S.P.lo S.P.hi j) →
        C(I, H1D S.P.lo S.P.hi j × H1D S.P.lo S.P.hi j))
      (Z_hom1 Z_hom2 : ∀ (j : ℕ), j ≤ m → C(I, H1D S.P.lo S.P.hi j × H1D S.P.lo S.P.hi j)),
      (∀ (j : ℕ) (F : ℝ → H1D S.P.lo S.P.hi j × H1D S.P.lo S.P.hi j) (M : ℝ),
        AEStronglyMeasurable F (volume.restrict I) → (∀ τ ∈ I, ‖F τ‖ ≤ M) →
        ((pairLp j F).1 : ℝ → HPair) =ᵐ[volume.restrict I] (fun τ => toPair1CLM hS j (F τ)) ∧
        ((pairLp j F).2 : ℝ → HPair) =ᵐ[volume.restrict I] (fun τ => toPair2CLM hS j (F τ))) ∧
      (∀ (j : ℕ) (F₁ F₂ : ℝ → H1D S.P.lo S.P.hi j × H1D S.P.lo S.P.hi j) (t M₁ M₂ : ℝ),
        AEStronglyMeasurable F₁ (volume.restrict I) → (∀ τ ∈ I, ‖F₁ τ‖ ≤ M₁) →
        AEStronglyMeasurable F₂ (volume.restrict I) → (∀ τ ∈ I, ‖F₂ τ‖ ≤ M₂) →
        (pairLp j (fun τ => F₁ τ + t • F₂ τ)).1 = (pairLp j F₁).1 + t • (pairLp j F₂).1 ∧
        (pairLp j (fun τ => F₁ τ + t • F₂ τ)).2 = (pairLp j F₁).2 + t • (pairLp j F₂).2) ∧
      (∀ {i j : ℕ} (hij : i ≤ j) (F : ℝ → H1D S.P.lo S.P.hi j × H1D S.P.lo S.P.hi j) (M : ℝ),
        AEStronglyMeasurable F (volume.restrict I) → (∀ τ ∈ I, ‖F τ‖ ≤ M) →
        pairLp i (fun τ => inclPairCLM hS hij (F τ)) = pairLp j F) ∧
      (∀ (j : ℕ) (hj : j ≤ m) (F : ℝ → H1D S.P.lo S.P.hi j × H1D S.P.lo S.P.hi j) (M : ℝ),
        AEStronglyMeasurable F (volume.restrict I) → (∀ τ ∈ I, ‖F τ‖ ≤ M) →
        (∀ t : I, Z_inh j hj F t = Z_inh j hj F ⟨s_anc, hsanc_all⟩ +
          ∫ τ in s_anc..(t : ℝ), (Aop j τ (Z_inh j hj F (Set.projIcc D.s₀ D.s_e (D.s0_lt_se hS).le τ)) + F τ)) ∧
        (∀ s : I, toPair1CLM hS j (Z_inh j hj F s) = vSol_L1 (pairLp j F).1 s ∧
          toPair2CLM hS j (Z_inh j hj F s) = vSol_L1 (pairLp j F).2 s) ∧
        (∀ s : I, ‖Z_inh j hj F s‖ / D.wt s ≤ D.Q ^ C_raw * ∫ τ in D.s₀..D.s_e, ‖F τ‖ / D.wt τ)) ∧
      (∀ (j : ℕ) (hj : j ≤ m) (F₁ F₂ : ℝ → H1D S.P.lo S.P.hi j × H1D S.P.lo S.P.hi j) (t M₁ M₂ : ℝ),
        AEStronglyMeasurable F₁ (volume.restrict I) → (∀ τ ∈ I, ‖F₁ τ‖ ≤ M₁) →
        AEStronglyMeasurable F₂ (volume.restrict I) → (∀ τ ∈ I, ‖F₂ τ‖ ≤ M₂) →
        Z_inh j hj (fun τ => F₁ τ + t • F₂ τ) = Z_inh j hj F₁ + t • Z_inh j hj F₂) ∧
      (∀ {i j : ℕ} (hij : i ≤ j) (hj : j ≤ m) (F : ℝ → H1D S.P.lo S.P.hi j × H1D S.P.lo S.P.hi j) (M : ℝ),
        AEStronglyMeasurable F (volume.restrict I) → (∀ τ ∈ I, ‖F τ‖ ≤ M) →
        ∀ s : I, inclPairCLM hS hij (Z_inh j hj F s) = Z_inh i (hij.trans hj) (fun τ => inclPairCLM hS hij (F τ)) s) ∧
      (∀ (j : ℕ) (hj : j ≤ m),
        (∀ t : I, Z_hom1 j hj t = Z_hom1 j hj ⟨s_anc, hsanc_all⟩ +
          ∫ τ in s_anc..(t : ℝ), (Aop j τ (Z_hom1 j hj (Set.projIcc D.s₀ D.s_e (D.s0_lt_se hS).le τ)) + 0)) ∧
        (∀ t : I, Z_hom2 j hj t = Z_hom2 j hj ⟨s_anc, hsanc_all⟩ +
          ∫ τ in s_anc..(t : ℝ), (Aop j τ (Z_hom2 j hj (Set.projIcc D.s₀ D.s_e (D.s0_lt_se hS).le τ)) + 0)) ∧
        (∀ s : I, Z_hom2 j hj s = rotPairCLM hS j (Z_hom1 j hj s)) ∧
        (∀ s : I, toPair2CLM hS j (Z_hom1 j hj s) = vSol_c (fun _ => 0) 1 s ∧ toPair1CLM hS j (Z_hom1 j hj s) = 0) ∧
        (∀ s : I, toPair2CLM hS j (Z_hom2 j hj s) = 0 ∧ toPair1CLM hS j (Z_hom2 j hj s) = -vSol_c (fun _ => 0) 1 s) ∧
        (∀ s : I, ‖Z_hom1 j hj s‖ / D.wt s ≤ D.Q ^ C_raw)) ∧
      (∀ {i j : ℕ} (hij : i ≤ j) (hj : j ≤ m) (s : I),
        inclPairCLM hS hij (Z_hom1 j hj s) = Z_hom1 i (hij.trans hj) s ∧
        inclPairCLM hS hij (Z_hom2 j hj s) = Z_hom2 i (hij.trans hj) s) := by
  classical
  have hQpos : 0 < D.Q := D.Q_pos
  have hQ1 : 1 ≤ D.Q := D.Q_ge_one
  have hk : 0 < k := lt_of_lt_of_le (rpow_pos_of_pos hQpos _) hk_lo
  have hs0e : D.s₀ < D.s_e := D.s0_lt_se hS
  let I := Icc D.s₀ D.s_e
  let proj := Set.projIcc D.s₀ D.s_e hs0e.le
  let M_mode := D.toSmoothMode hk le_rfl hs0e le_rfl
  let HPair := L2Eplus S.P.lo S.P.hi × L2Eplus S.P.lo S.P.hi
  let pairAop : ℝ → (HPair →L[ℝ] HPair) := fun τ => pairOp (M_mode.κ τ) (opDExt hS M_mode τ) (opKExt hS M_mode τ)
  have hpairA_cont : ContinuousOn pairAop I := continuousOn_pairOpExt hS M_mode
  obtain ⟨M_pA0, hMpA0⟩ := isCompact_Icc.exists_bound_of_continuousOn hpairA_cont
  have hpairA_bd : ∀ τ ∈ I, ‖pairAop τ‖ ≤ max M_pA0 0 := fun τ hτ => (hMpA0 τ hτ).trans (le_max_left _ _)
  have hwt_min : 0 < D.wt D.s₀ := D.wt_pos D.s₀
  have hwt_ge0 : ∀ τ ∈ I, D.wt D.s₀ ≤ D.wt τ := fun τ hτ => D.wt_mono hS hτ.1
  have hκ_cont : ContinuousOn (fun τ => k * D.lam τ) I :=
    continuousOn_const.mul (fun t ht => (D.hlam_deriv t ht).continuousWithinAt)
  have hB_cont : ContinuousOn D.B I := fun t ht => (D.hB_deriv t ht).continuousWithinAt
  have hκ_pos : ∀ τ ∈ I, 0 < k * D.lam τ := fun τ hτ => mul_pos hk (D.hlam_pos τ hτ)
  have hB_nn : ∀ τ ∈ I, 0 ≤ D.B τ := fun τ hτ => (D.hB_pos τ hτ).le
  set K_max : ℝ := (∑ r : Fin (m + 1), K_rec r) + 1
  set P_max : ℝ := (∑ r : Fin (m + 1), (‖toPair1CLM hS r.1‖ + ‖toPair2CLM hS r.1‖)) + 1
  have hKm_pos : 0 < K_max := by
    dsimp [K_max]; linarith [Finset.sum_nonneg (s := (Finset.univ : Finset (Fin (m + 1)))) fun r _ => (hKrec_pos r).le]
  have hPm_pos : 0 < P_max := by
    dsimp [P_max]; linarith [Finset.sum_nonneg (s := (Finset.univ : Finset (Fin (m + 1)))) fun r _ =>
      add_nonneg (norm_nonneg (toPair1CLM hS r.1)) (norm_nonneg (toPair2CLM hS r.1))]
  set E_anc : ℝ := 1501 * ((2 * m + 1) * m : ℝ) + 3015 * ((m + 1 : ℕ) : ℝ) + 2000
  set C_raw : ℝ := C_pass + 4505 * (m : ℝ) + E_anc + 20
  let Z_anc2 : ∀ (j : ℕ), j ≤ m → H1D S.P.lo S.P.hi j × H1D S.P.lo S.P.hi j :=
    fun j hj => rotPairCLM hS j (Z_anc1 j hj)
  have hZanc2_inc : ∀ {i j : ℕ} (hij : i ≤ j) (hj : j ≤ m), inclPairCLM hS hij (Z_anc2 j hj) = Z_anc2 i (hij.trans hj) :=
    fun hij hj => by dsimp only [Z_anc2]; rw [rotPairCLM_inclPairCLM, hZanc1_inc hij hj]
  have hZanc2_props : ∀ (j : ℕ) (hj : j ≤ m),
      toPair2CLM hS j (Z_anc2 j hj) = 0 ∧ toPair1CLM hS j (Z_anc2 j hj) = -v_anc ∧
      ‖Z_anc2 j hj‖ ≤ D.Q ^ E_anc * ‖v_anc‖ := fun j hj => by
    dsimp only [Z_anc2]
    rw [(toPair_rotPairCLM hS j _).1, (toPair_rotPairCLM hS j _).2, rotPairCLM_norm]
    exact ⟨(hZanc1_props j hj).2.1, congrArg Neg.neg (hZanc1_props j hj).1, (hZanc1_props j hj).2.2⟩
  -- Graph operator family `Aop j τ` and mild ODE existence/uniqueness anchored at `s_anc`!
  let Aop : ∀ j : ℕ, ℝ → ((H1D S.P.lo S.P.hi j × H1D S.P.lo S.P.hi j) →L[ℝ]
      (H1D S.P.lo S.P.hi j × H1D S.P.lo S.P.hi j)) :=
    fun j τ => if h : 0 < k * D.lam τ then graphOpPair hS j h (D.B τ) else 0
  have hA_cont : ∀ j : ℕ, ContinuousOn (Aop j) I := fun j =>
    continuousOn_graphOpPair_path hS j hκ_cont hB_cont hκ_pos
  have hZ_ex : ∀ (j : ℕ) (z₀ : H1D S.P.lo S.P.hi j × H1D S.P.lo S.P.hi j)
      (F : ℝ → H1D S.P.lo S.P.hi j × H1D S.P.lo S.P.hi j),
      AEStronglyMeasurable F (volume.restrict I) → (∃ M, ∀ τ ∈ I, ‖F τ‖ ≤ M) →
      ∃! z : C(I, H1D S.P.lo S.P.hi j × H1D S.P.lo S.P.hi j),
        ∀ t : I, z t = z₀ + ∫ τ in s_anc..(t : ℝ), (Aop j τ (z (proj τ)) + F τ) := fun j z₀ F hFm ⟨M, hFb⟩ => by
    obtain ⟨M_A0, hMA0⟩ := isCompact_Icc.exists_bound_of_continuousOn (hA_cont j)
    exact linear_banach_ode_exists_unique hs0e.le hsanc_all (le_max_right M_A0 0) (le_max_right M 0)
      (Aop j) F (continuousOn_aestronglyMeasurable_Icc (hA_cont j)) hFm
      (fun τ hτ => (hMA0 τ hτ).trans (le_max_left _ _)) (fun τ hτ => (hFb τ hτ).trans (le_max_left _ _)) z₀
  have hint_A : ∀ (j : ℕ) (z : C(I, H1D S.P.lo S.P.hi j × H1D S.P.lo S.P.hi j))
      (F : ℝ → H1D S.P.lo S.P.hi j × H1D S.P.lo S.P.hi j) (M : ℝ),
      AEStronglyMeasurable F (volume.restrict I) → (∀ τ ∈ I, ‖F τ‖ ≤ M) →
      ∀ s₁ s₂ : ℝ, s₁ ∈ I → s₂ ∈ I →
        IntervalIntegrable (fun τ => Aop j τ (z (proj τ)) + F τ) volume s₁ s₂ := by
    intro j z F M hFm hFb s₁ s₂ hs₁ hs₂
    have hAz_c : ContinuousOn (fun τ => Aop j τ (z (proj τ))) I :=
      (hA_cont j).clm_apply (z.continuous.comp continuous_projIcc).continuousOn
    have hAz_ii : IntervalIntegrable (fun τ => Aop j τ (z (proj τ))) volume s₁ s₂ :=
      (hAz_c.mono (uIcc_subset_Icc hs₁ hs₂)).intervalIntegrable
    have hF_ii : IntervalIntegrable F volume s₁ s₂ := by
      rw [intervalIntegrable_iff]
      exact IntegrableOn.mono_set (memLp_one_iff_integrable.1 (memLp_one_Icc_of_bdd hFm hFb))
        (Ioc_subset_Icc_self.trans (uIcc_subset_Icc hs₁ hs₂))
    exact hAz_ii.add hF_ii
  -- Helper: global integral bound `1 + ∫_{D.s₀}^{D.s_e} (k * D.lam t) * (1 + D.B t) ≤ (4 + 2 * Cr) * D.Q ^ 4502`
  have hJ_global : 1 + ∫ t in D.s₀..D.s_e, (k * D.lam t) * (1 + D.B t) ≤ (4 + 2 * Cr) * D.Q ^ (4502 : ℝ) := by
    have hmono := intervalIntegral.integral_mono_on hs0e.le
      ((hκ_cont.mul (continuousOn_const.add hB_cont)).intervalIntegrable_of_Icc hs0e.le)
      (intervalIntegrable_const (μ := volume)) fun t ht => by
        have hlam_le : D.lam t ≤ D.Q ^ (3000 : ℝ) := by
          calc D.lam t ≤ D.lam D.s₀ := D.lam_antitone (left_mem_Icc.2 hs0e.le) ht ht.1
            _ = D.Q ^ 3000 := D.hlam_s0
            _ = D.Q ^ (3000 : ℝ) := by rw [show (3000 : ℝ) = (3000 : ℕ) by norm_num, rpow_natCast]
        have hκ_le : k * D.lam t ≤ (3 / 2 : ℝ) * D.Q ^ (3000 : ℝ) :=
          mul_le_mul hk_hi hlam_le (D.hlam_pos t ht).le (by norm_num)
        have h1B_le : 1 + D.B t ≤ (1 + Cr) * D.Q ^ (1499 : ℝ) := by
          have h1Q : 1 ≤ D.Q ^ (1499 : ℝ) := one_le_rpow hQ1 (by norm_num)
          have hsq : √(D.lam t) ≤ D.Q ^ (1500 : ℝ) := by
            rw [sqrt_eq_rpow]
            calc D.lam t ^ (1 / 2 : ℝ) ≤ (D.Q ^ (3000 : ℝ)) ^ (1 / 2 : ℝ) :=
                  rpow_le_rpow (D.hlam_pos t ht).le hlam_le (by norm_num)
              _ = D.Q ^ (1500 : ℝ) := by rw [← rpow_mul hQpos.le]; norm_num
          have hB1 : D.B t ≤ Cr * D.Q ^ (1499 : ℝ) := by
            calc D.B t ≤ Cr * √(D.lam t) / D.Q := (D.hB_bd t ht).2
              _ ≤ Cr * D.Q ^ (1500 : ℝ) / D.Q := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq hCr) hQpos.le
              _ = Cr * D.Q ^ (1499 : ℝ) := by rw [mul_div_assoc, ← rpow_sub_one hQpos.ne']; norm_num
          nlinarith only [h1Q, hB1]
        calc (k * D.lam t) * (1 + D.B t)
            ≤ ((3 / 2 : ℝ) * D.Q ^ (3000 : ℝ)) * ((1 + Cr) * D.Q ^ (1499 : ℝ)) :=
              mul_le_mul hκ_le h1B_le (by linarith [D.hB_pos t ht]) (by positivity)
          _ = ((3 / 2 : ℝ) * (1 + Cr)) * (D.Q ^ (3000 : ℝ) * D.Q ^ (1499 : ℝ)) := by ring
          _ = ((3 / 2 : ℝ) * (1 + Cr)) * D.Q ^ (4499 : ℝ) := by rw [← rpow_add hQpos]; norm_num
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    have hlen : D.s_e - D.s₀ ≤ D.Q ^ (2 : ℝ) := by simpa [rpow_two] using D.se_sub_s0_le hS
    have h1Q : 1 ≤ D.Q ^ (4502 : ℝ) := one_le_rpow hQ1 (by norm_num)
    have hint_le : (∫ t in D.s₀..D.s_e, (k * D.lam t) * (1 + D.B t)) ≤ (3 / 2 * (1 + Cr)) * D.Q ^ (4501 : ℝ) := by
      calc _ ≤ (D.s_e - D.s₀) * ((3 / 2 : ℝ) * (1 + Cr) * D.Q ^ (4499 : ℝ)) := hmono
        _ ≤ D.Q ^ (2 : ℝ) * ((3 / 2 : ℝ) * (1 + Cr) * D.Q ^ (4499 : ℝ)) :=
            mul_le_mul_of_nonneg_right hlen (by positivity)
        _ = (3 / 2 * (1 + Cr)) * (D.Q ^ (2 : ℝ) * D.Q ^ (4499 : ℝ)) := by ring
        _ = (3 / 2 * (1 + Cr)) * D.Q ^ (4501 : ℝ) := by rw [← rpow_add hQpos]; norm_num
    have hQ4501 : D.Q ^ (4501 : ℝ) ≤ D.Q ^ (4502 : ℝ) := rpow_le_rpow_of_exponent_le hQ1 (by norm_num)
    have hcoef : (3 / 2 * (1 + Cr)) * D.Q ^ (4501 : ℝ) ≤ (3 / 2 * (1 + Cr)) * D.Q ^ (4502 : ℝ) :=
      mul_le_mul_of_nonneg_left hQ4501 (by positivity)
    nlinarith only [h1Q, hint_le, hcoef, hCr]
  -- Step A: Build raw inhomogeneous solver `Z_inh j hj F` anchored at `s_anc`!
  let pairLp : ∀ (j : ℕ), (ℝ → H1D S.P.lo S.P.hi j × H1D S.P.lo S.P.hi j) →
      Lp HPair 1 (volume.restrict I) × Lp HPair 1 (volume.restrict I) := fun j F =>
    if h : AEStronglyMeasurable F (volume.restrict I) ∧ ∃ M, ∀ τ ∈ I, ‖F τ‖ ≤ M then
      ((memLp_one_Icc_of_bdd ((toPair1CLM hS j).continuous.comp_aestronglyMeasurable h.1)
          (M := ‖toPair1CLM hS j‖ * max h.2.choose 0) fun τ hτ =>
            ((toPair1CLM hS j).le_opNorm _).trans
              (mul_le_mul_of_nonneg_left ((h.2.choose_spec τ hτ).trans (le_max_left _ _)) (norm_nonneg _))).toLp
          (fun τ => toPair1CLM hS j (F τ)),
       (memLp_one_Icc_of_bdd ((toPair2CLM hS j).continuous.comp_aestronglyMeasurable h.1)
          (M := ‖toPair2CLM hS j‖ * max h.2.choose 0) fun τ hτ =>
            ((toPair2CLM hS j).le_opNorm _).trans
              (mul_le_mul_of_nonneg_left ((h.2.choose_spec τ hτ).trans (le_max_left _ _)) (norm_nonneg _))).toLp
          (fun τ => toPair2CLM hS j (F τ)))
    else (0, 0)
  have hpairLp_ae : ∀ (j : ℕ) (F : ℝ → H1D S.P.lo S.P.hi j × H1D S.P.lo S.P.hi j) (M : ℝ),
      AEStronglyMeasurable F (volume.restrict I) → (∀ τ ∈ I, ‖F τ‖ ≤ M) →
      (((pairLp j F).1 : Lp HPair 1 (volume.restrict I)) : ℝ → HPair) =ᵐ[volume.restrict I]
        (fun τ => toPair1CLM hS j (F τ)) ∧
      (((pairLp j F).2 : Lp HPair 1 (volume.restrict I)) : ℝ → HPair) =ᵐ[volume.restrict I]
        (fun τ => toPair2CLM hS j (F τ)) := by
    intro j F M hFm hFb
    have hcond : AEStronglyMeasurable F (volume.restrict I) ∧ ∃ M', ∀ τ ∈ I, ‖F τ‖ ≤ M' := ⟨hFm, ⟨M, hFb⟩⟩
    dsimp only [pairLp]; rw [dite_eq_left hcond]; dsimp only
    exact ⟨MemLp.coeFn_toLp _, MemLp.coeFn_toLp _⟩
  have hpairLp_lin : ∀ (j : ℕ) (F₁ F₂ : ℝ → H1D S.P.lo S.P.hi j × H1D S.P.lo S.P.hi j) (t M₁ M₂ : ℝ),
      AEStronglyMeasurable F₁ (volume.restrict I) → (∀ τ ∈ I, ‖F₁ τ‖ ≤ M₁) →
      AEStronglyMeasurable F₂ (volume.restrict I) → (∀ τ ∈ I, ‖F₂ τ‖ ≤ M₂) →
      (pairLp j (fun τ => F₁ τ + t • F₂ τ)).1 = (pairLp j F₁).1 + t • (pairLp j F₂).1 ∧
      (pairLp j (fun τ => F₁ τ + t • F₂ τ)).2 = (pairLp j F₁).2 + t • (pairLp j F₂).2 := by
    intro j F₁ F₂ t M₁ M₂ h1m h1b h2m h2b
    have hcm : AEStronglyMeasurable (fun τ => F₁ τ + t • F₂ τ) (volume.restrict I) := h1m.add (h2m.const_smul t)
    have hcb : ∀ τ ∈ I, ‖F₁ τ + t • F₂ τ‖ ≤ max M₁ 0 + |t| * max M₂ 0 := fun τ hτ => by
      refine (norm_add_le _ _).trans (add_le_add ((h1b τ hτ).trans (le_max_left _ _)) ?_)
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left ((h2b τ hτ).trans (le_max_left _ _)) (abs_nonneg _)
    have h1 := hpairLp_ae j F₁ M₁ h1m h1b
    have h2 := hpairLp_ae j F₂ M₂ h2m h2b
    have hc := hpairLp_ae j (fun τ => F₁ τ + t • F₂ τ) _ hcm hcb
    constructor
    · refine Lp.ext ?_
      filter_upwards [hc.1, Lp.coeFn_add (pairLp j F₁).1 (t • (pairLp j F₂).1),
        Lp.coeFn_smul t (pairLp j F₂).1, h1.1, h2.1] with τ ha hb hs h1' h2'
      rw [ha, hb, Pi.add_apply, hs, Pi.smul_apply, h1', h2', map_add, map_smul]
    · refine Lp.ext ?_
      filter_upwards [hc.2, Lp.coeFn_add (pairLp j F₁).2 (t • (pairLp j F₂).2),
        Lp.coeFn_smul t (pairLp j F₂).2, h1.2, h2.2] with τ ha hb hs h1' h2'
      rw [ha, hb, Pi.add_apply, hs, Pi.smul_apply, h1', h2', map_add, map_smul]
  have hpairLp_inc : ∀ {i j : ℕ} (hij : i ≤ j) (F : ℝ → H1D S.P.lo S.P.hi j × H1D S.P.lo S.P.hi j) (M : ℝ),
      AEStronglyMeasurable F (volume.restrict I) → (∀ τ ∈ I, ‖F τ‖ ≤ M) →
      pairLp i (fun τ => inclPairCLM hS hij (F τ)) = pairLp j F := by
    intro i j hij F M hFm hFb
    have him : AEStronglyMeasurable (fun τ => inclPairCLM hS hij (F τ)) (volume.restrict I) :=
      (inclPairCLM hS hij).continuous.comp_aestronglyMeasurable hFm
    have hib : ∀ τ ∈ I, ‖inclPairCLM hS hij (F τ)‖ ≤ ‖inclPairCLM hS hij‖ * max M 0 := fun τ hτ =>
      ((inclPairCLM hS hij).le_opNorm _).trans (mul_le_mul_of_nonneg_left ((hFb τ hτ).trans (le_max_left _ _)) (norm_nonneg _))
    have h1 := hpairLp_ae j F M hFm hFb
    have h2 := hpairLp_ae i (fun τ => inclPairCLM hS hij (F τ)) _ him hib
    apply Prod.ext
    · refine Lp.ext ?_
      filter_upwards [h2.1, h1.1] with τ ha hb; rw [ha, hb, toPair1CLM_inclPairCLM]
    · refine Lp.ext ?_
      filter_upwards [h2.2, h1.2] with τ ha hb; rw [ha, hb, toPair2CLM_inclPairCLM]
  let Z_inh : ∀ (j : ℕ), j ≤ m →
      (ℝ → H1D S.P.lo S.P.hi j × H1D S.P.lo S.P.hi j) →
      C(I, H1D S.P.lo S.P.hi j × H1D S.P.lo S.P.hi j) := fun j hj F =>
    if h : AEStronglyMeasurable F (volume.restrict I) ∧ ∃ M, ∀ τ ∈ I, ‖F τ‖ ≤ M then
      (hZ_ex j (c_anc_L1 (pairLp j F).2 • Z_anc1 j hj + (-c_anc_L1 (pairLp j F).1) • Z_anc2 j hj) F h.1 h.2).choose
    else 0
  have hZinh_spec : ∀ (j : ℕ) (hj : j ≤ m) (F : ℝ → H1D S.P.lo S.P.hi j × H1D S.P.lo S.P.hi j) (M : ℝ),
      AEStronglyMeasurable F (volume.restrict I) → (∀ τ ∈ I, ‖F τ‖ ≤ M) →
      let z₀ := c_anc_L1 (pairLp j F).2 • Z_anc1 j hj + (-c_anc_L1 (pairLp j F).1) • Z_anc2 j hj
      (∀ t : I, Z_inh j hj F t = z₀ + ∫ τ in s_anc..(t : ℝ), (Aop j τ (Z_inh j hj F (proj τ)) + F τ)) ∧
      (∀ z : C(I, H1D S.P.lo S.P.hi j × H1D S.P.lo S.P.hi j),
        (∀ t : I, z t = z₀ + ∫ τ in s_anc..(t : ℝ), (Aop j τ (z (proj τ)) + F τ)) → z = Z_inh j hj F) := by
    intro j hj F M hFm hFb
    have hcond : AEStronglyMeasurable F (volume.restrict I) ∧ ∃ M', ∀ τ ∈ I, ‖F τ‖ ≤ M' := ⟨hFm, ⟨M, hFb⟩⟩
    dsimp only [Z_inh]; rw [dite_eq_left hcond]
    exact ⟨(hZ_ex j _ F hFm ⟨M, hFb⟩).choose_spec.1, (hZ_ex j _ F hFm ⟨M, hFb⟩).choose_spec.2⟩
  -- Intertwining: `toPair1 (Z_inh j hj F) = vSol_L1 (pairLp j F).1` and `toPair2 (Z_inh j hj F) = vSol_L1 (pairLp j F).2`!
  have hZinh_pairs : ∀ (j : ℕ) (hj : j ≤ m) (F : ℝ → H1D S.P.lo S.P.hi j × H1D S.P.lo S.P.hi j) (M : ℝ),
      AEStronglyMeasurable F (volume.restrict I) → (∀ τ ∈ I, ‖F τ‖ ≤ M) →
      (∀ s : I, toPair1CLM hS j (Z_inh j hj F s) = vSol_L1 (pairLp j F).1 s) ∧
      (∀ s : I, toPair2CLM hS j (Z_inh j hj F s) = vSol_L1 (pairLp j F).2 s) := by
    intro j hj F M hFm hFb
    have hsp := (hZinh_spec j hj F M hFm hFb).1
    have hae := hpairLp_ae j F M hFm hFb
    have hM1 : ∀ τ ∈ I, ‖toPair1CLM hS j (F τ)‖ ≤ ‖toPair1CLM hS j‖ * max M 0 := fun τ hτ =>
      ((toPair1CLM hS j).le_opNorm _).trans (mul_le_mul_of_nonneg_left ((hFb τ hτ).trans (le_max_left _ _)) (norm_nonneg _))
    have hM2 : ∀ τ ∈ I, ‖toPair2CLM hS j (F τ)‖ ≤ ‖toPair2CLM hS j‖ * max M 0 := fun τ hτ =>
      ((toPair2CLM hS j).le_opNorm _).trans (mul_le_mul_of_nonneg_left ((hFb τ hτ).trans (le_max_left _ _)) (norm_nonneg _))
    have hml1 := memLp_one_Icc_of_bdd ((toPair1CLM hS j).continuous.comp_aestronglyMeasurable hFm) hM1
    have hml2 := memLp_one_Icc_of_bdd ((toPair2CLM hS j).continuous.comp_aestronglyMeasurable hFm) hM2
    have hx1_eq : (pairLp j F).1 = hml1.toLp (fun τ => toPair1CLM hS j (F τ)) := by
      refine Lp.ext ?_; filter_upwards [hae.1, hml1.coeFn_toLp] with τ h1 h2; rw [h1, h2]
    have hx2_eq : (pairLp j F).2 = hml2.toLp (fun τ => toPair2CLM hS j (F τ)) := by
      refine Lp.ext ?_; filter_upwards [hae.2, hml2.coeFn_toLp] with τ h1 h2; rw [h1, h2]
    constructor
    · have hv1 := (hvL1_mild (fun τ => toPair1CLM hS j (F τ)) _ ((toPair1CLM hS j).continuous.comp_aestronglyMeasurable hFm) hM1).2
      rw [← hx1_eq] at hv1
      have hcomm1 : ∀ τ ∈ I, ∀ z, toPair1CLM hS j (Aop j τ z) = pairAop τ (toPair1CLM hS j z) := fun τ hτ z => by
        dsimp only [Aop, pairAop]; rw [dite_eq_left (hκ_pos τ hτ), opDExt_eq hS M_mode hτ, opKExt_eq hS M_mode hτ]
        exact toPair1CLM_graphOpPair hS j (hκ_pos τ hτ) (hB_nn τ hτ) z
      have hintw := graph_weight_intertwines_mild hs0e.le hsanc_all (toPair1CLM hS j) (Aop j) pairAop
        F (fun τ => toPair1CLM hS j (F τ)) hcomm1 (fun _ _ => rfl) (Z_inh j hj F)
        (c_anc_L1 (pairLp j F).2 • Z_anc1 j hj + (-c_anc_L1 (pairLp j F).1) • Z_anc2 j hj)
        (fun t => hint_A j _ F M hFm hFb s_anc t hsanc_all t.2) hsp
      have hz0_p1 : toPair1CLM hS j (c_anc_L1 (pairLp j F).2 • Z_anc1 j hj + (-c_anc_L1 (pairLp j F).1) • Z_anc2 j hj) =
          c_anc_L1 (pairLp j F).1 • v_anc := by
        rw [map_add, map_smul, map_smul, (hZanc1_props j hj).2.1, (hZanc2_props j hj).2.1, smul_zero, zero_add,
          smul_neg, neg_smul, neg_neg]
      rw [hz0_p1] at hintw
      let y1 : C(I, HPair) := ⟨fun u => toPair1CLM hS j (Z_inh j hj F u), (toPair1CLM hS j).continuous.comp (Z_inh j hj F).continuous⟩
      have heq1 := (linear_banach_ode_exists_unique hs0e.le hsanc_all (le_max_right M_pA0 0) (by positivity)
        pairAop (fun τ => toPair1CLM hS j (F τ)) (continuousOn_aestronglyMeasurable_Icc hpairA_cont)
        ((toPair1CLM hS j).continuous.comp_aestronglyMeasurable hFm) hpairA_bd hM1 (c_anc_L1 (pairLp j F).1 • v_anc)).unique
        (y₁ := y1) (y₂ := vSol_L1 (pairLp j F).1) hintw hv1
      exact fun s => congrArg (fun f : C(I, HPair) => f s) heq1
    · have hv2 := (hvL1_mild (fun τ => toPair2CLM hS j (F τ)) _ ((toPair2CLM hS j).continuous.comp_aestronglyMeasurable hFm) hM2).2
      rw [← hx2_eq] at hv2
      have hcomm2 : ∀ τ ∈ I, ∀ z, toPair2CLM hS j (Aop j τ z) = pairAop τ (toPair2CLM hS j z) := fun τ hτ z => by
        dsimp only [Aop, pairAop]; rw [dite_eq_left (hκ_pos τ hτ), opDExt_eq hS M_mode hτ, opKExt_eq hS M_mode hτ]
        exact toPair2CLM_graphOpPair hS j (hκ_pos τ hτ) (hB_nn τ hτ) z
      have hintw := graph_weight_intertwines_mild hs0e.le hsanc_all (toPair2CLM hS j) (Aop j) pairAop
        F (fun τ => toPair2CLM hS j (F τ)) hcomm2 (fun _ _ => rfl) (Z_inh j hj F)
        (c_anc_L1 (pairLp j F).2 • Z_anc1 j hj + (-c_anc_L1 (pairLp j F).1) • Z_anc2 j hj)
        (fun t => hint_A j _ F M hFm hFb s_anc t hsanc_all t.2) hsp
      have hz0_p2 : toPair2CLM hS j (c_anc_L1 (pairLp j F).2 • Z_anc1 j hj + (-c_anc_L1 (pairLp j F).1) • Z_anc2 j hj) =
          c_anc_L1 (pairLp j F).2 • v_anc := by
        rw [map_add, map_smul, map_smul, (hZanc1_props j hj).1, (hZanc2_props j hj).1, smul_zero, add_zero]
      rw [hz0_p2] at hintw
      let y2 : C(I, HPair) := ⟨fun u => toPair2CLM hS j (Z_inh j hj F u), (toPair2CLM hS j).continuous.comp (Z_inh j hj F).continuous⟩
      have heq2 := (linear_banach_ode_exists_unique hs0e.le hsanc_all (le_max_right M_pA0 0) (by positivity)
        pairAop (fun τ => toPair2CLM hS j (F τ)) (continuousOn_aestronglyMeasurable_Icc hpairA_cont)
        ((toPair2CLM hS j).continuous.comp_aestronglyMeasurable hFm) hpairA_bd hM2 (c_anc_L1 (pairLp j F).2 • v_anc)).unique
        (y₁ := y2) (y₂ := vSol_L1 (pairLp j F).2) hintw hv2
      exact fun s => congrArg (fun f : C(I, HPair) => f s) heq2
  -- Helper: weighted `H1D j` bound on `Z_inh j hj F` (`≤ D.Q ^ C_raw * ∫ ‖F‖ / D.wt`)!
  have hZinh_bd : ∀ (j : ℕ) (hj : j ≤ m) (F : ℝ → H1D S.P.lo S.P.hi j × H1D S.P.lo S.P.hi j) (M : ℝ),
      AEStronglyMeasurable F (volume.restrict I) → (∀ τ ∈ I, ‖F τ‖ ≤ M) →
      ∀ s : I, ‖Z_inh j hj F s‖ / D.wt s ≤ D.Q ^ C_raw * ∫ τ in D.s₀..D.s_e, ‖F τ‖ / D.wt τ := by
    intro j hj F M hFm hFb s
    set IF : ℝ := ∫ τ in D.s₀..D.s_e, ‖F τ‖ / D.wt τ
    have hIF_nn : 0 ≤ IF := intervalIntegral.integral_nonneg hs0e.le fun τ _ => div_nonneg (norm_nonneg _) (D.wt_pos τ).le
    have hF_w_int : IntervalIntegrable (fun τ => ‖F τ‖ / D.wt τ) volume D.s₀ D.s_e := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hs0e.le]
      refine (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne) (C := max M 0 / D.wt D.s₀)).mono'
        (aestronglyMeasurable_norm_div_Icc hFm D.wt_continuous.continuousOn fun τ _ => D.wt_pos τ) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (norm_nonneg _) (D.wt_pos τ).le)]
      exact div_le_div₀ (le_max_right _ _) ((hFb τ hτ).trans (le_max_left _ _)) hwt_min (hwt_ge0 τ hτ)
    have hae := hpairLp_ae j F M hFm hFb
    have hint_p1 : (∫ τ in D.s₀..D.s_e, ‖((pairLp j F).1 : ℝ → HPair) τ‖ / D.wt τ) ≤ ‖toPair1CLM hS j‖ * IF := by
      have hcongr : (∫ τ in D.s₀..D.s_e, ‖((pairLp j F).1 : ℝ → HPair) τ‖ / D.wt τ) =
          ∫ τ in D.s₀..D.s_e, ‖toPair1CLM hS j (F τ)‖ / D.wt τ := by
        rw [intervalIntegral.integral_of_le hs0e.le, intervalIntegral.integral_of_le hs0e.le,
          MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo,
          ← MeasureTheory.integral_Icc_eq_integral_Ioo, ← MeasureTheory.integral_Icc_eq_integral_Ioo]
        refine integral_congr_ae ?_; filter_upwards [hae.1] with τ hτ; rw [hτ]
      rw [hcongr, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hs0e.le ?_ (hF_w_int.const_mul _) fun τ _ => by
        rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right ((toPair1CLM hS j).le_opNorm _) (D.wt_pos τ).le
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hs0e.le]
      refine (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne) (C := ‖toPair1CLM hS j‖ * max M 0 / D.wt D.s₀)).mono'
        (aestronglyMeasurable_norm_div_Icc ((toPair1CLM hS j).continuous.comp_aestronglyMeasurable hFm)
          D.wt_continuous.continuousOn fun τ _ => D.wt_pos τ) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (norm_nonneg _) (D.wt_pos τ).le)]
      exact div_le_div₀ (by positivity)
        (((toPair1CLM hS j).le_opNorm _).trans (mul_le_mul_of_nonneg_left ((hFb τ hτ).trans (le_max_left _ _)) (norm_nonneg _)))
        hwt_min (hwt_ge0 τ hτ)
    have hint_p2 : (∫ τ in D.s₀..D.s_e, ‖((pairLp j F).2 : ℝ → HPair) τ‖ / D.wt τ) ≤ ‖toPair2CLM hS j‖ * IF := by
      have hcongr : (∫ τ in D.s₀..D.s_e, ‖((pairLp j F).2 : ℝ → HPair) τ‖ / D.wt τ) =
          ∫ τ in D.s₀..D.s_e, ‖toPair2CLM hS j (F τ)‖ / D.wt τ := by
        rw [intervalIntegral.integral_of_le hs0e.le, intervalIntegral.integral_of_le hs0e.le,
          MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo,
          ← MeasureTheory.integral_Icc_eq_integral_Ioo, ← MeasureTheory.integral_Icc_eq_integral_Ioo]
        refine integral_congr_ae ?_; filter_upwards [hae.2] with τ hτ; rw [hτ]
      rw [hcongr, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hs0e.le ?_ (hF_w_int.const_mul _) fun τ _ => by
        rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right ((toPair2CLM hS j).le_opNorm _) (D.wt_pos τ).le
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hs0e.le]
      refine (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne) (C := ‖toPair2CLM hS j‖ * max M 0 / D.wt D.s₀)).mono'
        (aestronglyMeasurable_norm_div_Icc ((toPair2CLM hS j).continuous.comp_aestronglyMeasurable hFm)
          D.wt_continuous.continuousOn fun τ _ => D.wt_pos τ) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (norm_nonneg _) (D.wt_pos τ).le)]
      exact div_le_div₀ (by positivity)
        (((toPair2CLM hS j).le_opNorm _).trans (mul_le_mul_of_nonneg_left ((hFb τ hτ).trans (le_max_left _ _)) (norm_nonneg _)))
        hwt_min (hwt_ge0 τ hτ)
    have hP_le : ‖toPair1CLM hS j‖ + ‖toPair2CLM hS j‖ ≤ P_max := by
      have h1 := Finset.single_le_sum (f := fun r : Fin (m + 1) => ‖toPair1CLM hS r.1‖ + ‖toPair2CLM hS r.1‖)
        (fun _ _ => add_nonneg (norm_nonneg _) (norm_nonneg _)) (Finset.mem_univ (⟨j, Nat.lt_succ_of_le hj⟩ : Fin (m + 1)))
      dsimp only [P_max]; linarith
    have hK_le : K_rec ⟨j, Nat.lt_succ_of_le hj⟩ ≤ K_max := by
      have h1 := Finset.single_le_sum (f := fun r : Fin (m + 1) => K_rec r)
        (fun r _ => (hKrec_pos r).le) (Finset.mem_univ (⟨j, Nat.lt_succ_of_le hj⟩ : Fin (m + 1)))
      dsimp only [K_max]; linarith
    have hpairs := hZinh_pairs j hj F M hFm hFb
    have hsp := (hZinh_spec j hj F M hFm hFb).1
    have hanc_eq : Z_inh j hj F ⟨s_anc, hsanc_all⟩ =
        c_anc_L1 (pairLp j F).2 • Z_anc1 j hj + (-c_anc_L1 (pairLp j F).1) • Z_anc2 j hj := by
      simpa using hsp ⟨s_anc, hsanc_all⟩
    -- Bound anchor datum `‖Z_inh s_anc‖ / D.wt s_anc` using `|c_anc| * ‖v_anc‖ = ‖vSol_L1 s_anc‖`!
    have hanc_bd : ‖Z_inh j hj F ⟨s_anc, hsanc_all⟩‖ / D.wt s_anc ≤ D.Q ^ (E_anc + C_pass) * P_max * IF := by
      have hM1 : ∀ τ ∈ I, ‖toPair1CLM hS j (F τ)‖ ≤ ‖toPair1CLM hS j‖ * max M 0 := fun τ hτ =>
        ((toPair1CLM hS j).le_opNorm _).trans (mul_le_mul_of_nonneg_left ((hFb τ hτ).trans (le_max_left _ _)) (norm_nonneg _))
      have hM2 : ∀ τ ∈ I, ‖toPair2CLM hS j (F τ)‖ ≤ ‖toPair2CLM hS j‖ * max M 0 := fun τ hτ =>
        ((toPair2CLM hS j).le_opNorm _).trans (mul_le_mul_of_nonneg_left ((hFb τ hτ).trans (le_max_left _ _)) (norm_nonneg _))
      have hml1 := memLp_one_Icc_of_bdd ((toPair1CLM hS j).continuous.comp_aestronglyMeasurable hFm) hM1
      have hml2 := memLp_one_Icc_of_bdd ((toPair2CLM hS j).continuous.comp_aestronglyMeasurable hFm) hM2
      have hx1_eq : (pairLp j F).1 = hml1.toLp (fun τ => toPair1CLM hS j (F τ)) := by
        refine Lp.ext ?_; filter_upwards [hae.1, hml1.coeFn_toLp] with τ h1 h2; rw [h1, h2]
      have hx2_eq : (pairLp j F).2 = hml2.toLp (fun τ => toPair2CLM hS j (F τ)) := by
        refine Lp.ext ?_; filter_upwards [hae.2, hml2.coeFn_toLp] with τ h1 h2; rw [h1, h2]
      have hv1_anc : vSol_L1 (pairLp j F).1 ⟨s_anc, hsanc_all⟩ = c_anc_L1 (pairLp j F).1 • v_anc := by
        have h := (hvL1_mild (fun τ => toPair1CLM hS j (F τ)) _ ((toPair1CLM hS j).continuous.comp_aestronglyMeasurable hFm) hM1).1
        rwa [← hx1_eq] at h
      have hv2_anc : vSol_L1 (pairLp j F).2 ⟨s_anc, hsanc_all⟩ = c_anc_L1 (pairLp j F).2 • v_anc := by
        have h := (hvL1_mild (fun τ => toPair2CLM hS j (F τ)) _ ((toPair2CLM hS j).continuous.comp_aestronglyMeasurable hFm) hM2).1
        rwa [← hx2_eq] at h
      have h1_n : ‖c_anc_L1 (pairLp j F).2 • Z_anc1 j hj‖ ≤ D.Q ^ E_anc * ‖vSol_L1 (pairLp j F).2 ⟨s_anc, hsanc_all⟩‖ := by
        rw [norm_smul, Real.norm_eq_abs, hv2_anc, norm_smul, Real.norm_eq_abs]
        calc |c_anc_L1 (pairLp j F).2| * ‖Z_anc1 j hj‖
            ≤ |c_anc_L1 (pairLp j F).2| * (D.Q ^ E_anc * ‖v_anc‖) :=
              mul_le_mul_of_nonneg_left (hZanc1_props j hj).2.2 (abs_nonneg _)
          _ = D.Q ^ E_anc * (|c_anc_L1 (pairLp j F).2| * ‖v_anc‖) := by ring
      have h2_n : ‖(-c_anc_L1 (pairLp j F).1) • Z_anc2 j hj‖ ≤ D.Q ^ E_anc * ‖vSol_L1 (pairLp j F).1 ⟨s_anc, hsanc_all⟩‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_neg, hv1_anc, norm_smul, Real.norm_eq_abs]
        calc |c_anc_L1 (pairLp j F).1| * ‖Z_anc2 j hj‖
            ≤ |c_anc_L1 (pairLp j F).1| * (D.Q ^ E_anc * ‖v_anc‖) :=
              mul_le_mul_of_nonneg_left (hZanc2_props j hj).2.2 (abs_nonneg _)
          _ = D.Q ^ E_anc * (|c_anc_L1 (pairLp j F).1| * ‖v_anc‖) := by ring
      have hv1_bd : ‖vSol_L1 (pairLp j F).1 ⟨s_anc, hsanc_all⟩‖ / D.wt s_anc ≤ D.Q ^ C_pass * (‖toPair1CLM hS j‖ * IF) :=
        (hvL1_bd (pairLp j F).1 ⟨s_anc, hsanc_all⟩).trans (mul_le_mul_of_nonneg_left hint_p1 (by positivity))
      have hv2_bd : ‖vSol_L1 (pairLp j F).2 ⟨s_anc, hsanc_all⟩‖ / D.wt s_anc ≤ D.Q ^ C_pass * (‖toPair2CLM hS j‖ * IF) :=
        (hvL1_bd (pairLp j F).2 ⟨s_anc, hsanc_all⟩).trans (mul_le_mul_of_nonneg_left hint_p2 (by positivity))
      rw [hanc_eq]
      calc ‖c_anc_L1 (pairLp j F).2 • Z_anc1 j hj + (-c_anc_L1 (pairLp j F).1) • Z_anc2 j hj‖ / D.wt s_anc
          ≤ (‖c_anc_L1 (pairLp j F).2 • Z_anc1 j hj‖ + ‖(-c_anc_L1 (pairLp j F).1) • Z_anc2 j hj‖) / D.wt s_anc :=
            div_le_div_of_nonneg_right (norm_add_le _ _) (D.wt_pos s_anc).le
        _ ≤ (D.Q ^ E_anc * ‖vSol_L1 (pairLp j F).2 ⟨s_anc, hsanc_all⟩‖ +
              D.Q ^ E_anc * ‖vSol_L1 (pairLp j F).1 ⟨s_anc, hsanc_all⟩‖) / D.wt s_anc :=
            div_le_div_of_nonneg_right (add_le_add h1_n h2_n) (D.wt_pos s_anc).le
        _ = D.Q ^ E_anc * (‖vSol_L1 (pairLp j F).2 ⟨s_anc, hsanc_all⟩‖ / D.wt s_anc +
              ‖vSol_L1 (pairLp j F).1 ⟨s_anc, hsanc_all⟩‖ / D.wt s_anc) := by ring
        _ ≤ D.Q ^ E_anc * (D.Q ^ C_pass * (‖toPair2CLM hS j‖ * IF) + D.Q ^ C_pass * (‖toPair1CLM hS j‖ * IF)) :=
            mul_le_mul_of_nonneg_left (add_le_add hv2_bd hv1_bd) (by positivity)
        _ = (D.Q ^ E_anc * D.Q ^ C_pass) * (‖toPair1CLM hS j‖ + ‖toPair2CLM hS j‖) * IF := by ring
        _ ≤ D.Q ^ (E_anc + C_pass) * P_max * IF := by
            rw [← rpow_add hQpos]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hP_le (by positivity)) hIF_nn
    -- Apply `graph_vertical_recovery_bound_measurable` with `s_star = s_anc`!
    have hwt_const : ∀ t ∈ Icc D.s₀ s_anc, D.wt t = D.wt s_anc := fun t ht => by
      rw [D.wt_const_on_Icc_sb hS (ht.2.trans hsanc_I.2), D.wt_const_on_Icc_sb hS hsanc_I.2]
    have hrec_j := hKrec ⟨j, Nat.lt_succ_of_le hj⟩ hs0e.le hsanc_all hκ_cont hB_cont hκ_pos hB_nn
      D.wt_continuous.continuousOn (fun _ _ => D.wt_pos _) ((D.wt_mono hS).monotoneOn _) hwt_const
      hFm hFb (Z_inh j hj F) (fun t => by rw [hanc_eq]; exact hsp t) s
    have hp_cont : IntervalIntegrable (fun t => (‖toPair1CLM hS j (Z_inh j hj F (proj t))‖ +
        ‖toPair2CLM hS j (Z_inh j hj F (proj t))‖) / D.wt t) volume D.s₀ D.s_e :=
      ((((toPair1CLM hS j).continuous.comp ((Z_inh j hj F).continuous.comp continuous_projIcc)).norm.continuousOn.add
        ((toPair2CLM hS j).continuous.comp ((Z_inh j hj F).continuous.comp continuous_projIcc)).norm.continuousOn).div
        D.wt_continuous.continuousOn fun t _ => (D.wt_pos t).ne').intervalIntegrable_of_Icc hs0e.le
    have hint_rhs : (∫ t in D.s₀..D.s_e, (‖toPair1CLM hS j (Z_inh j hj F (proj t))‖ +
          ‖toPair2CLM hS j (Z_inh j hj F (proj t))‖ + ‖F t‖) / D.wt t) ≤
        ((P_max + 1) * D.Q ^ (C_pass + 2)) * IF := by
      have hsp_int : (∫ t in D.s₀..D.s_e, (‖toPair1CLM hS j (Z_inh j hj F (proj t))‖ +
            ‖toPair2CLM hS j (Z_inh j hj F (proj t))‖ + ‖F t‖) / D.wt t) =
          (∫ t in D.s₀..D.s_e, (‖toPair1CLM hS j (Z_inh j hj F (proj t))‖ +
            ‖toPair2CLM hS j (Z_inh j hj F (proj t))‖) / D.wt t) + IF := by
        rw [← intervalIntegral.integral_add hp_cont hF_w_int]
        exact intervalIntegral.integral_congr fun t _ => add_div _ _ _
      rw [hsp_int]
      have hmono := intervalIntegral.integral_mono_on hs0e.le hp_cont (intervalIntegrable_const (μ := volume)) fun t ht => by
        have hwt_t : D.wt t = D.wt (proj t) := by
          have : (proj t : ℝ) = t := by simp [proj, Set.projIcc_of_mem hs0e.le ht]
          rw [this]
        rw [add_div, hwt_t, hpairs.1 (proj t), hpairs.2 (proj t)]
        calc ‖vSol_L1 (pairLp j F).1 (proj t)‖ / D.wt (proj t) + ‖vSol_L1 (pairLp j F).2 (proj t)‖ / D.wt (proj t)
            ≤ D.Q ^ C_pass * (‖toPair1CLM hS j‖ * IF) + D.Q ^ C_pass * (‖toPair2CLM hS j‖ * IF) :=
              add_le_add ((hvL1_bd _ _).trans (mul_le_mul_of_nonneg_left hint_p1 (by positivity)))
                ((hvL1_bd _ _).trans (mul_le_mul_of_nonneg_left hint_p2 (by positivity)))
          _ = D.Q ^ C_pass * (‖toPair1CLM hS j‖ + ‖toPair2CLM hS j‖) * IF := by ring
          _ ≤ D.Q ^ C_pass * P_max * IF := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hP_le (by positivity)) hIF_nn
      rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
      have hlen : D.s_e - D.s₀ ≤ D.Q ^ (2 : ℝ) := by simpa [rpow_two] using D.se_sub_s0_le hS
      have h1Q : 1 ≤ D.Q ^ (C_pass + 2) := one_le_rpow hQ1 (by linarith)
      calc _ ≤ (D.s_e - D.s₀) * (D.Q ^ C_pass * P_max * IF) + IF := add_le_add hmono le_rfl
        _ ≤ D.Q ^ (2 : ℝ) * (D.Q ^ C_pass * P_max * IF) + D.Q ^ (C_pass + 2) * IF :=
            add_le_add (mul_le_mul_of_nonneg_right hlen (by positivity)) (le_mul_of_one_le_left hIF_nn h1Q)
        _ = (P_max * (D.Q ^ C_pass * D.Q ^ (2 : ℝ)) + D.Q ^ (C_pass + 2)) * IF := by ring
        _ = ((P_max + 1) * D.Q ^ (C_pass + 2)) * IF := by rw [← rpow_add hQpos]; ring
    have hpow_J : (1 + ∫ t in D.s₀..D.s_e, (k * D.lam t) * (1 + D.B t)) ^ j ≤
        (4 + 2 * Cr) ^ m * D.Q ^ (4502 * (m : ℝ)) := by
      have h1_le : 1 ≤ (4 + 2 * Cr) * D.Q ^ (4502 : ℝ) :=
        one_le_mul_of_one_le_of_one_le (by linarith) (one_le_rpow hQ1 (by norm_num))
      calc _ ≤ ((4 + 2 * Cr) * D.Q ^ (4502 : ℝ)) ^ j :=
            pow_le_pow_left₀ (by
              have : 0 ≤ ∫ t in D.s₀..D.s_e, (k * D.lam t) * (1 + D.B t) :=
                intervalIntegral.integral_nonneg hs0e.le fun t ht => mul_nonneg (hκ_pos t ht).le (by linarith [hB_nn t ht])
              linarith) hJ_global j
        _ ≤ ((4 + 2 * Cr) * D.Q ^ (4502 : ℝ)) ^ m := pow_le_pow_right₀ h1_le hj
        _ = (4 + 2 * Cr) ^ m * D.Q ^ (4502 * (m : ℝ)) := by
            rw [mul_pow, ← rpow_natCast (D.Q ^ (4502 : ℝ)) m, ← rpow_mul hQpos.le]
    have hsum_bd : ‖Z_inh j hj F ⟨s_anc, hsanc_all⟩‖ / D.wt s_anc +
          ∫ t in D.s₀..D.s_e, (‖toPair1CLM hS j (Z_inh j hj F (proj t))‖ +
            ‖toPair2CLM hS j (Z_inh j hj F (proj t))‖ + ‖F t‖) / D.wt t ≤
        (2 * (P_max + 1)) * D.Q ^ (E_anc + C_pass + 2) * IF := by
      have h1 : D.Q ^ (E_anc + C_pass) ≤ D.Q ^ (E_anc + C_pass + 2) := rpow_le_rpow_of_exponent_le hQ1 (by linarith)
      have hE_nn : 0 ≤ E_anc := by dsimp [E_anc]; positivity
      have h2 : D.Q ^ (C_pass + 2) ≤ D.Q ^ (E_anc + C_pass + 2) :=
        rpow_le_rpow_of_exponent_le hQ1 (by linarith)
      have hP1 : P_max ≤ P_max + 1 := by linarith
      calc _ ≤ D.Q ^ (E_anc + C_pass) * P_max * IF + ((P_max + 1) * D.Q ^ (C_pass + 2)) * IF := add_le_add hanc_bd hint_rhs
        _ ≤ D.Q ^ (E_anc + C_pass + 2) * (P_max + 1) * IF + ((P_max + 1) * D.Q ^ (E_anc + C_pass + 2)) * IF :=
            add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul h1 hP1 (by linarith [hPm_pos]) (by positivity)) hIF_nn)
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by linarith [hPm_pos])) hIF_nn)
        _ = (2 * (P_max + 1)) * D.Q ^ (E_anc + C_pass + 2) * IF := by ring
    calc ‖Z_inh j hj F s‖ / D.wt s
        ≤ K_rec ⟨j, Nat.lt_succ_of_le hj⟩ * (1 + ∫ t in D.s₀..D.s_e, (k * D.lam t) * (1 + D.B t)) ^ j *
            (‖Z_inh j hj F ⟨s_anc, hsanc_all⟩‖ / D.wt s_anc +
              ∫ t in D.s₀..D.s_e, (‖toPair1CLM hS j (Z_inh j hj F (proj t))‖ +
                ‖toPair2CLM hS j (Z_inh j hj F (proj t))‖ + ‖F t‖) / D.wt t) := hrec_j
      _ ≤ (K_max * ((4 + 2 * Cr) ^ m * D.Q ^ (4502 * (m : ℝ)))) *
            ((2 * (P_max + 1)) * D.Q ^ (E_anc + C_pass + 2) * IF) := by
          have hJ_nn : 0 ≤ (1 + ∫ t in D.s₀..D.s_e, (k * D.lam t) * (1 + D.B t)) ^ j := by
            have : 0 ≤ ∫ t in D.s₀..D.s_e, (k * D.lam t) * (1 + D.B t) :=
              intervalIntegral.integral_nonneg hs0e.le fun t ht => mul_nonneg (hκ_pos t ht).le (by linarith [hB_nn t ht])
            positivity
          exact mul_le_mul (mul_le_mul hK_le hpow_J hJ_nn hKm_pos.le) hsum_bd
            (add_nonneg (div_nonneg (norm_nonneg _) (D.wt_pos s_anc).le)
              (intervalIntegral.integral_nonneg hs0e.le fun t _ => div_nonneg (by positivity) (D.wt_pos t).le))
            (by positivity)
      _ = (2 * K_max * (4 + 2 * Cr) ^ m * (P_max + 1)) *
            (D.Q ^ (4502 * (m : ℝ)) * D.Q ^ (E_anc + C_pass + 2)) * IF := by ring
      _ ≤ D.Q * D.Q ^ (4502 * (m : ℝ) + (E_anc + C_pass + 2)) * IF := by
          rw [← rpow_add hQpos]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK_inh (by positivity)) hIF_nn
      _ = D.Q ^ (1 + (4502 * (m : ℝ) + (E_anc + C_pass + 2))) * IF := by
          rw [mul_comm D.Q, ← rpow_add_one hQpos.ne', add_comm]
      _ ≤ D.Q ^ C_raw * IF :=
          mul_le_mul_of_nonneg_right (rpow_le_rpow_of_exponent_le hQ1 (by dsimp [C_raw]; linarith)) hIF_nn
  -- Step B: Build homogeneous solution `Z_hom1 j hj` (and `Z_hom2 := rotPairCLM ∘ Z_hom1`) anchored at `s_anc`!
  let c_hom : ℝ := c_anc_c (fun _ => 0) 1
  let Z_hom1 : ∀ (j : ℕ), j ≤ m → C(I, H1D S.P.lo S.P.hi j × H1D S.P.lo S.P.hi j) := fun j hj =>
    (hZ_ex j (c_hom • Z_anc1 j hj) (fun _ => 0) aestronglyMeasurable_const ⟨0, fun _ _ => by simp⟩).choose
  have hZhom1_spec : ∀ (j : ℕ) (hj : j ≤ m),
      (∀ t : I, Z_hom1 j hj t = c_hom • Z_anc1 j hj + ∫ τ in s_anc..(t : ℝ), (Aop j τ (Z_hom1 j hj (proj τ)) + 0)) ∧
      (∀ z : C(I, H1D S.P.lo S.P.hi j × H1D S.P.lo S.P.hi j),
        (∀ t : I, z t = c_hom • Z_anc1 j hj + ∫ τ in s_anc..(t : ℝ), (Aop j τ (z (proj τ)) + 0)) → z = Z_hom1 j hj) :=
    fun j hj =>
      let h := hZ_ex j (c_hom • Z_anc1 j hj) (fun _ => 0) aestronglyMeasurable_const ⟨0, fun _ _ => by simp⟩
      ⟨h.choose_spec.1, h.choose_spec.2⟩
  let Z_hom2 : ∀ (j : ℕ), j ≤ m → C(I, H1D S.P.lo S.P.hi j × H1D S.P.lo S.P.hi j) := fun j hj =>
    ⟨fun s => rotPairCLM hS j (Z_hom1 j hj s), (rotPairCLM hS j).continuous.comp (Z_hom1 j hj).continuous⟩
  have hZhom1_inc : ∀ {i j : ℕ} (hij : i ≤ j) (hj : j ≤ m) (s : I),
      inclPairCLM hS hij (Z_hom1 j hj s) = Z_hom1 i (hij.trans hj) s := by
    intro i j hij hj s
    have hcomm : ∀ τ ∈ I, ∀ z, inclPairCLM hS hij (Aop j τ z) = Aop i τ (inclPairCLM hS hij z) := fun τ hτ z => by
      dsimp only [Aop]; rw [dite_eq_left (hκ_pos τ hτ), dite_eq_left (hκ_pos τ hτ)]
      exact inclPairCLM_graphOpPair hS hij (hκ_pos τ hτ) (D.B τ) z
    have hintw := graph_weight_intertwines_mild hs0e.le hsanc_all (inclPairCLM hS hij) (Aop j) (Aop i)
      (fun _ => 0) (fun _ => 0) hcomm (fun _ _ => map_zero _) (Z_hom1 j hj) (c_hom • Z_anc1 j hj)
      (fun t => hint_A j _ (fun _ => 0) 0 aestronglyMeasurable_const (fun _ _ => by simp) s_anc t hsanc_all t.2)
      (hZhom1_spec j hj).1
    rw [map_smul, hZanc1_inc hij hj] at hintw
    let z_i : C(I, _) := ⟨fun u => inclPairCLM hS hij (Z_hom1 j hj u), (inclPairCLM hS hij).continuous.comp (Z_hom1 j hj).continuous⟩
    exact congrArg (fun f : C(I, _) => f s) ((hZhom1_spec i (hij.trans hj)).2 z_i hintw)
  have hZhom2_inc : ∀ {i j : ℕ} (hij : i ≤ j) (hj : j ≤ m) (s : I),
      inclPairCLM hS hij (Z_hom2 j hj s) = Z_hom2 i (hij.trans hj) s := fun {i j} hij hj s => by
    change inclPairCLM hS hij (rotPairCLM hS j (Z_hom1 j hj s)) = rotPairCLM hS i (Z_hom1 i (hij.trans hj) s)
    rw [rotPairCLM_inclPairCLM, hZhom1_inc hij hj s]
  have hZhom2_mild : ∀ (j : ℕ) (hj : j ≤ m) (t : I),
      Z_hom2 j hj t = c_hom • Z_anc2 j hj + ∫ τ in s_anc..(t : ℝ), (Aop j τ (Z_hom2 j hj (proj τ)) + 0) := by
    intro j hj t
    have hcomm : ∀ τ ∈ I, ∀ z, rotPairCLM hS j (Aop j τ z) = Aop j τ (rotPairCLM hS j z) := fun τ hτ z => by
      dsimp only [Aop]; rw [dite_eq_left (hκ_pos τ hτ)]; exact rotPairCLM_graphOpPair hS j (hκ_pos τ hτ) (D.B τ) z
    have hintw := graph_weight_intertwines_mild hs0e.le hsanc_all (rotPairCLM hS j) (Aop j) (Aop j)
      (fun _ => 0) (fun _ => 0) hcomm (fun _ _ => map_zero _) (Z_hom1 j hj) (c_hom • Z_anc1 j hj)
      (fun u => hint_A j _ (fun _ => 0) 0 aestronglyMeasurable_const (fun _ _ => by simp) s_anc u hsanc_all u.2)
      (hZhom1_spec j hj).1 t
    rw [map_smul] at hintw; exact hintw
  -- Intertwining for `Z_hom1` & `Z_hom2`: `toPair2 (Z_hom1) = vSol_c 0 1`, `toPair1 (Z_hom1) = 0`,
  -- `toPair2 (Z_hom2) = 0`, `toPair1 (Z_hom2) = -vSol_c 0 1`!
  have hZhom1_pairs : ∀ (j : ℕ) (hj : j ≤ m) (s : I),
      toPair2CLM hS j (Z_hom1 j hj s) = vSol_c (fun _ => 0) 1 s ∧
      toPair1CLM hS j (Z_hom1 j hj s) = 0 := by
    intro j hj
    have hd_v := (hode_c (fun _ => 0) 1 continuousOn_const).1
    have hanc_v := (hode_c (fun _ => 0) 1 continuousOn_const).2.1
    let v_homC : C(I, HPair) := ⟨fun u => vSol_c (fun _ => 0) 1 u,
      ContinuousOn.comp_continuous (fun τ hτ => (hd_v τ hτ).continuousWithinAt) continuous_subtypeVal fun u => u.2⟩
    have hv_mild : ∀ u : I, v_homC u = c_hom • v_anc + ∫ τ in s_anc..(u : ℝ), (pairAop τ (v_homC (proj τ)) + 0) := fun u => by
      have hrhs_c : ContinuousOn (fun τ => pairAop τ (vSol_c (fun _ => 0) 1 τ) + 0) I :=
        (hpairA_cont.clm_apply fun τ hτ => (hd_v τ hτ).continuousWithinAt).add continuousOn_const
      have hftc : (∫ τ in s_anc..(u : ℝ), (pairAop τ (vSol_c (fun _ => 0) 1 τ) + 0)) =
          vSol_c (fun _ => 0) 1 u - vSol_c (fun _ => 0) 1 s_anc := by
        rcases le_total s_anc u with hle | hle
        · exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hle
            (fun τ hτ => (hd_v τ ⟨hsanc_all.1.trans hτ.1, hτ.2.trans u.2.2⟩).continuousWithinAt.mono (Icc_subset_Icc hsanc_all.1 u.2.2))
            (fun τ hτ => (hd_v τ ⟨hsanc_all.1.trans hτ.1.le, hτ.2.le.trans u.2.2⟩).hasDerivAt
              (Icc_mem_nhds (lt_of_le_of_lt hsanc_all.1 hτ.1) (lt_of_lt_of_le hτ.2 u.2.2)))
            ((hrhs_c.mono (Icc_subset_Icc hsanc_all.1 u.2.2)).intervalIntegrable_of_Icc hle)
        · rw [intervalIntegral.integral_symm,
            intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hle
              (fun τ hτ => (hd_v τ ⟨u.2.1.trans hτ.1, hτ.2.trans hsanc_all.2⟩).continuousWithinAt.mono (Icc_subset_Icc u.2.1 hsanc_all.2))
              (fun τ hτ => (hd_v τ ⟨u.2.1.trans hτ.1.le, hτ.2.le.trans hsanc_all.2⟩).hasDerivAt
                (Icc_mem_nhds (lt_of_le_of_lt u.2.1 hτ.1) (lt_of_lt_of_le hτ.2 hsanc_all.2)))
              ((hrhs_c.mono (Icc_subset_Icc u.2.1 hsanc_all.2)).intervalIntegrable_of_Icc hle)]
          abel
      have hcongr : (∫ τ in s_anc..(u : ℝ), (pairAop τ (v_homC (proj τ)) + 0)) =
          ∫ τ in s_anc..(u : ℝ), (pairAop τ (vSol_c (fun _ => 0) 1 τ) + 0) :=
        intervalIntegral.integral_congr fun τ hτ => by
          dsimp [v_homC, proj]; rw [Set.projIcc_of_mem hs0e.le ((uIcc_subset_Icc hsanc_all u.2) hτ)]
      dsimp only [v_homC]; rw [hcongr, hftc, hanc_v]; abel
    have hcomm2 : ∀ τ ∈ I, ∀ z, toPair2CLM hS j (Aop j τ z) = pairAop τ (toPair2CLM hS j z) := fun τ hτ z => by
      dsimp only [Aop, pairAop]; rw [dite_eq_left (hκ_pos τ hτ), opDExt_eq hS M_mode hτ, opKExt_eq hS M_mode hτ]
      exact toPair2CLM_graphOpPair hS j (hκ_pos τ hτ) (hB_nn τ hτ) z
    have hcomm1 : ∀ τ ∈ I, ∀ z, toPair1CLM hS j (Aop j τ z) = pairAop τ (toPair1CLM hS j z) := fun τ hτ z => by
      dsimp only [Aop, pairAop]; rw [dite_eq_left (hκ_pos τ hτ), opDExt_eq hS M_mode hτ, opKExt_eq hS M_mode hτ]
      exact toPair1CLM_graphOpPair hS j (hκ_pos τ hτ) (hB_nn τ hτ) z
    have hintw2 := graph_weight_intertwines_mild hs0e.le hsanc_all (toPair2CLM hS j) (Aop j) pairAop
      (fun _ => 0) (fun _ => 0) hcomm2 (fun _ _ => map_zero _) (Z_hom1 j hj) (c_hom • Z_anc1 j hj)
      (fun u => hint_A j _ (fun _ => 0) 0 aestronglyMeasurable_const (fun _ _ => by simp) s_anc u hsanc_all u.2)
      (hZhom1_spec j hj).1
    rw [map_smul, (hZanc1_props j hj).1] at hintw2
    have hintw1 := graph_weight_intertwines_mild hs0e.le hsanc_all (toPair1CLM hS j) (Aop j) pairAop
      (fun _ => 0) (fun _ => 0) hcomm1 (fun _ _ => map_zero _) (Z_hom1 j hj) (c_hom • Z_anc1 j hj)
      (fun u => hint_A j _ (fun _ => 0) 0 aestronglyMeasurable_const (fun _ _ => by simp) s_anc u hsanc_all u.2)
      (hZhom1_spec j hj).1
    rw [map_smul, (hZanc1_props j hj).2.1, smul_zero] at hintw1
    let y2 : C(I, HPair) := ⟨fun u => toPair2CLM hS j (Z_hom1 j hj u), (toPair2CLM hS j).continuous.comp (Z_hom1 j hj).continuous⟩
    let y1 : C(I, HPair) := ⟨fun u => toPair1CLM hS j (Z_hom1 j hj u), (toPair1CLM hS j).continuous.comp (Z_hom1 j hj).continuous⟩
    have heq2 := (linear_banach_ode_exists_unique hs0e.le hsanc_all (le_max_right M_pA0 0) le_rfl
      pairAop (fun _ => 0) (continuousOn_aestronglyMeasurable_Icc hpairA_cont) aestronglyMeasurable_const
      hpairA_bd (fun _ _ => by simp) (c_hom • v_anc)).unique (y₁ := y2) (y₂ := v_homC) hintw2 hv_mild
    have heq1 := (linear_banach_ode_exists_unique hs0e.le hsanc_all (le_max_right M_pA0 0) le_rfl
      pairAop (fun _ => 0) (continuousOn_aestronglyMeasurable_Icc hpairA_cont) aestronglyMeasurable_const
      hpairA_bd (fun _ _ => by simp) 0).unique (y₁ := y1) (y₂ := 0) hintw1 (fun u => by simp)
    exact fun s => ⟨congrArg (fun f : C(I, HPair) => f s) heq2, congrArg (fun f : C(I, HPair) => f s) heq1⟩
  have hZhom2_pairs : ∀ (j : ℕ) (hj : j ≤ m) (s : I),
      toPair2CLM hS j (Z_hom2 j hj s) = 0 ∧
      toPair1CLM hS j (Z_hom2 j hj s) = -vSol_c (fun _ => 0) 1 s := fun j hj s => by
    change toPair2CLM hS j (rotPairCLM hS j (Z_hom1 j hj s)) = 0 ∧
      toPair1CLM hS j (rotPairCLM hS j (Z_hom1 j hj s)) = -vSol_c (fun _ => 0) 1 s
    rw [(toPair_rotPairCLM hS j _).1, (toPair_rotPairCLM hS j _).2, (hZhom1_pairs j hj s).1, (hZhom1_pairs j hj s).2]
    exact ⟨rfl, rfl⟩
  -- Weighted `H1D j` bound on `Z_hom1 j hj` (`‖Z_hom1 j hj s‖ / D.wt s ≤ D.Q ^ C_raw`)!
  have hZhom1_bd : ∀ (j : ℕ) (hj : j ≤ m) (s : I), ‖Z_hom1 j hj s‖ / D.wt s ≤ D.Q ^ C_raw := by
    intro j hj s
    have hsp := (hZhom1_spec j hj).1
    have hanc_eq : Z_hom1 j hj ⟨s_anc, hsanc_all⟩ = c_hom • Z_anc1 j hj := by simpa using hsp ⟨s_anc, hsanc_all⟩
    have hv_bd := (hode_c (fun _ => 0) 1 continuousOn_const).2.2.2
    have hanc_v := (hode_c (fun _ => 0) 1 continuousOn_const).2.1
    have hv_bd' : ∀ t ∈ I, ‖vSol_c (fun _ => 0) 1 t‖ / D.wt t ≤ D.Q ^ C_pass := fun t ht => by
      have h := hv_bd t ht; simpa using h
    have hanc_bd : ‖Z_hom1 j hj ⟨s_anc, hsanc_all⟩‖ / D.wt s_anc ≤ D.Q ^ (E_anc + C_pass) := by
      rw [hanc_eq, norm_smul, Real.norm_eq_abs]
      have h1 : |c_hom| * ‖Z_anc1 j hj‖ ≤ D.Q ^ E_anc * ‖vSol_c (fun _ => 0) 1 s_anc‖ := by
        rw [hanc_v, norm_smul, Real.norm_eq_abs]
        calc |c_hom| * ‖Z_anc1 j hj‖ ≤ |c_hom| * (D.Q ^ E_anc * ‖v_anc‖) :=
              mul_le_mul_of_nonneg_left (hZanc1_props j hj).2.2 (abs_nonneg _)
          _ = D.Q ^ E_anc * (|c_hom| * ‖v_anc‖) := by ring
      calc |c_hom| * ‖Z_anc1 j hj‖ / D.wt s_anc
          ≤ D.Q ^ E_anc * (‖vSol_c (fun _ => 0) 1 s_anc‖ / D.wt s_anc) := by
            rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right h1 (D.wt_pos s_anc).le
        _ ≤ D.Q ^ E_anc * D.Q ^ C_pass := mul_le_mul_of_nonneg_left (hv_bd' s_anc hsanc_all) (by positivity)
        _ = D.Q ^ (E_anc + C_pass) := (rpow_add hQpos _ _).symm
    have hwt_const : ∀ t ∈ Icc D.s₀ s_anc, D.wt t = D.wt s_anc := fun t ht => by
      rw [D.wt_const_on_Icc_sb hS (ht.2.trans hsanc_I.2), D.wt_const_on_Icc_sb hS hsanc_I.2]
    have hrec_j := hKrec ⟨j, Nat.lt_succ_of_le hj⟩ hs0e.le hsanc_all hκ_cont hB_cont hκ_pos hB_nn
      D.wt_continuous.continuousOn (fun _ _ => D.wt_pos _) ((D.wt_mono hS).monotoneOn _) hwt_const
      (F := fun _ => (0 : H1D S.P.lo S.P.hi j × H1D S.P.lo S.P.hi j)) (M_F := 0)
      aestronglyMeasurable_const (fun _ _ => by simp) (Z_hom1 j hj)
      (fun t => by rw [hanc_eq]; exact hsp t) s
    have hK_le : K_rec ⟨j, Nat.lt_succ_of_le hj⟩ ≤ K_max := by
      have h1 := Finset.single_le_sum (f := fun r : Fin (m + 1) => K_rec r)
        (fun r _ => (hKrec_pos r).le) (Finset.mem_univ (⟨j, Nat.lt_succ_of_le hj⟩ : Fin (m + 1)))
      dsimp only [K_max]; linarith
    have hint_rhs : (∫ t in D.s₀..D.s_e, (‖toPair1CLM hS j (Z_hom1 j hj (proj t))‖ +
          ‖toPair2CLM hS j (Z_hom1 j hj (proj t))‖ + ‖(0 : H1D S.P.lo S.P.hi j × H1D S.P.lo S.P.hi j)‖) / D.wt t) ≤
        D.Q ^ (C_pass + 2) := by
      have hp_cont : ContinuousOn (fun t => (‖toPair1CLM hS j (Z_hom1 j hj (proj t))‖ +
          ‖toPair2CLM hS j (Z_hom1 j hj (proj t))‖ + ‖(0 : H1D S.P.lo S.P.hi j × H1D S.P.lo S.P.hi j)‖) / D.wt t) I :=
        ((((toPair1CLM hS j).continuous.comp ((Z_hom1 j hj).continuous.comp continuous_projIcc)).norm.continuousOn.add
          ((toPair2CLM hS j).continuous.comp ((Z_hom1 j hj).continuous.comp continuous_projIcc)).norm.continuousOn).add
          continuousOn_const).div D.wt_continuous.continuousOn fun t _ => (D.wt_pos t).ne'
      have hmono := intervalIntegral.integral_mono_on hs0e.le (hp_cont.intervalIntegrable_of_Icc hs0e.le)
        (intervalIntegrable_const (μ := volume)) fun t ht => by
          have hpt : (proj t : ℝ) = t := by simp [proj, Set.projIcc_of_mem hs0e.le ht]
          rw [(hZhom1_pairs j hj (proj t)).2, (hZhom1_pairs j hj (proj t)).1, norm_zero, norm_zero, zero_add, add_zero, hpt]
          exact hv_bd' t ht
      rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
      have hlen : D.s_e - D.s₀ ≤ D.Q ^ (2 : ℝ) := by simpa [rpow_two] using D.se_sub_s0_le hS
      calc _ ≤ (D.s_e - D.s₀) * D.Q ^ C_pass := hmono
        _ ≤ D.Q ^ (2 : ℝ) * D.Q ^ C_pass := mul_le_mul_of_nonneg_right hlen (by positivity)
        _ = D.Q ^ (C_pass + 2) := by rw [← rpow_add hQpos]; congr 1; ring
    have hpow_J : (1 + ∫ t in D.s₀..D.s_e, (k * D.lam t) * (1 + D.B t)) ^ j ≤
        (4 + 2 * Cr) ^ m * D.Q ^ (4502 * (m : ℝ)) := by
      have h1_le : 1 ≤ (4 + 2 * Cr) * D.Q ^ (4502 : ℝ) :=
        one_le_mul_of_one_le_of_one_le (by linarith) (one_le_rpow hQ1 (by norm_num))
      calc _ ≤ ((4 + 2 * Cr) * D.Q ^ (4502 : ℝ)) ^ j :=
            pow_le_pow_left₀ (by
              have : 0 ≤ ∫ t in D.s₀..D.s_e, (k * D.lam t) * (1 + D.B t) :=
                intervalIntegral.integral_nonneg hs0e.le fun t ht => mul_nonneg (hκ_pos t ht).le (by linarith [hB_nn t ht])
              linarith) hJ_global j
        _ ≤ ((4 + 2 * Cr) * D.Q ^ (4502 : ℝ)) ^ m := pow_le_pow_right₀ h1_le hj
        _ = (4 + 2 * Cr) ^ m * D.Q ^ (4502 * (m : ℝ)) := by
            rw [mul_pow, ← rpow_natCast (D.Q ^ (4502 : ℝ)) m, ← rpow_mul hQpos.le]
    have hsum_bd : ‖Z_hom1 j hj ⟨s_anc, hsanc_all⟩‖ / D.wt s_anc +
          ∫ t in D.s₀..D.s_e, (‖toPair1CLM hS j (Z_hom1 j hj (proj t))‖ +
            ‖toPair2CLM hS j (Z_hom1 j hj (proj t))‖ + ‖(0 : H1D S.P.lo S.P.hi j × H1D S.P.lo S.P.hi j)‖) / D.wt t ≤
        2 * D.Q ^ (E_anc + C_pass + 2) := by
      have h1 : D.Q ^ (E_anc + C_pass) ≤ D.Q ^ (E_anc + C_pass + 2) := rpow_le_rpow_of_exponent_le hQ1 (by linarith)
      have hE_nn : 0 ≤ E_anc := by dsimp [E_anc]; positivity
      have h2 : D.Q ^ (C_pass + 2) ≤ D.Q ^ (E_anc + C_pass + 2) :=
        rpow_le_rpow_of_exponent_le hQ1 (by linarith)
      linarith
    calc ‖Z_hom1 j hj s‖ / D.wt s
        ≤ K_rec ⟨j, Nat.lt_succ_of_le hj⟩ * (1 + ∫ t in D.s₀..D.s_e, (k * D.lam t) * (1 + D.B t)) ^ j *
            (‖Z_hom1 j hj ⟨s_anc, hsanc_all⟩‖ / D.wt s_anc +
              ∫ t in D.s₀..D.s_e, (‖toPair1CLM hS j (Z_hom1 j hj (proj t))‖ +
                ‖toPair2CLM hS j (Z_hom1 j hj (proj t))‖ + ‖(0 : H1D S.P.lo S.P.hi j × H1D S.P.lo S.P.hi j)‖) / D.wt t) := hrec_j
      _ ≤ (K_max * ((4 + 2 * Cr) ^ m * D.Q ^ (4502 * (m : ℝ)))) * (2 * D.Q ^ (E_anc + C_pass + 2)) := by
          have hJ_nn : 0 ≤ (1 + ∫ t in D.s₀..D.s_e, (k * D.lam t) * (1 + D.B t)) ^ j := by
            have : 0 ≤ ∫ t in D.s₀..D.s_e, (k * D.lam t) * (1 + D.B t) :=
              intervalIntegral.integral_nonneg hs0e.le fun t ht => mul_nonneg (hκ_pos t ht).le (by linarith [hB_nn t ht])
            positivity
          exact mul_le_mul (mul_le_mul hK_le hpow_J hJ_nn hKm_pos.le) hsum_bd
            (add_nonneg (div_nonneg (norm_nonneg _) (D.wt_pos s_anc).le)
              (intervalIntegral.integral_nonneg hs0e.le fun t _ => div_nonneg (by positivity) (D.wt_pos t).le))
            (by positivity)
      _ = (2 * K_max * (4 + 2 * Cr) ^ m) * (D.Q ^ (4502 * (m : ℝ)) * D.Q ^ (E_anc + C_pass + 2)) := by ring
      _ ≤ D.Q * D.Q ^ (4502 * (m : ℝ) + (E_anc + C_pass + 2)) := by
          rw [← rpow_add hQpos]; exact mul_le_mul_of_nonneg_right hK_hom (by positivity)
      _ = D.Q ^ (1 + (4502 * (m : ℝ) + (E_anc + C_pass + 2))) := by
          rw [mul_comm D.Q, ← rpow_add_one hQpos.ne', add_comm]
      _ ≤ D.Q ^ C_raw := rpow_le_rpow_of_exponent_le hQ1 (by dsimp [C_raw]; linarith)
  have hZinh_lin : ∀ (j : ℕ) (hj : j ≤ m) (F₁ F₂ : ℝ → H1D S.P.lo S.P.hi j × H1D S.P.lo S.P.hi j) (t M₁ M₂ : ℝ),
      AEStronglyMeasurable F₁ (volume.restrict I) → (∀ τ ∈ I, ‖F₁ τ‖ ≤ M₁) →
      AEStronglyMeasurable F₂ (volume.restrict I) → (∀ τ ∈ I, ‖F₂ τ‖ ≤ M₂) →
      Z_inh j hj (fun τ => F₁ τ + t • F₂ τ) = Z_inh j hj F₁ + t • Z_inh j hj F₂ := by
    intro j hj F₁ F₂ t M₁ M₂ h1m h1b h2m h2b
    have hcm : AEStronglyMeasurable (fun τ => F₁ τ + t • F₂ τ) (volume.restrict I) := h1m.add (h2m.const_smul t)
    have hcb : ∀ τ ∈ I, ‖F₁ τ + t • F₂ τ‖ ≤ max M₁ 0 + |t| * max M₂ 0 := fun τ hτ => by
      refine (norm_add_le _ _).trans (add_le_add ((h1b τ hτ).trans (le_max_left _ _)) ?_)
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left ((h2b τ hτ).trans (le_max_left _ _)) (abs_nonneg _)
    have hlin := linear_banach_ode_linear hs0e.le hsanc_all (Aop j) F₁ F₂
      (c_anc_L1 (pairLp j F₁).2 • Z_anc1 j hj + (-c_anc_L1 (pairLp j F₁).1) • Z_anc2 j hj)
      (c_anc_L1 (pairLp j F₂).2 • Z_anc1 j hj + (-c_anc_L1 (pairLp j F₂).1) • Z_anc2 j hj) t
      (Z_inh j hj F₁) (Z_inh j hj F₂)
      (fun u => hint_A j _ F₁ M₁ h1m h1b s_anc u hsanc_all u.2)
      (fun u => hint_A j _ F₂ M₂ h2m h2b s_anc u hsanc_all u.2)
      (hZinh_spec j hj F₁ M₁ h1m h1b).1 (hZinh_spec j hj F₂ M₂ h2m h2b).1
    have hpl := hpairLp_lin j F₁ F₂ t M₁ M₂ h1m h1b h2m h2b
    have hz0_eq :
        (c_anc_L1 (pairLp j F₁).2 • Z_anc1 j hj + (-c_anc_L1 (pairLp j F₁).1) • Z_anc2 j hj) +
          t • (c_anc_L1 (pairLp j F₂).2 • Z_anc1 j hj + (-c_anc_L1 (pairLp j F₂).1) • Z_anc2 j hj) =
        c_anc_L1 (pairLp j (fun τ => F₁ τ + t • F₂ τ)).2 • Z_anc1 j hj +
          (-c_anc_L1 (pairLp j (fun τ => F₁ τ + t • F₂ τ)).1) • Z_anc2 j hj := by
      rw [hpl.1, hpl.2, map_add, map_smul, map_add, map_smul, smul_eq_mul, smul_eq_mul]
      module
    rw [hz0_eq] at hlin
    exact ((hZinh_spec j hj _ _ hcm hcb).2 (Z_inh j hj F₁ + t • Z_inh j hj F₂) hlin).symm
  have hZinh_inc : ∀ {i j : ℕ} (hij : i ≤ j) (hj : j ≤ m) (F : ℝ → H1D S.P.lo S.P.hi j × H1D S.P.lo S.P.hi j) (M : ℝ),
      AEStronglyMeasurable F (volume.restrict I) → (∀ τ ∈ I, ‖F τ‖ ≤ M) →
      ∀ s : I, inclPairCLM hS hij (Z_inh j hj F s) = Z_inh i (hij.trans hj) (fun τ => inclPairCLM hS hij (F τ)) s := by
    intro i j hij hj F M hFm hFb s
    have him : AEStronglyMeasurable (fun τ => inclPairCLM hS hij (F τ)) (volume.restrict I) :=
      (inclPairCLM hS hij).continuous.comp_aestronglyMeasurable hFm
    have hib : ∀ τ ∈ I, ‖inclPairCLM hS hij (F τ)‖ ≤ ‖inclPairCLM hS hij‖ * max M 0 := fun τ hτ =>
      ((inclPairCLM hS hij).le_opNorm _).trans (mul_le_mul_of_nonneg_left ((hFb τ hτ).trans (le_max_left _ _)) (norm_nonneg _))
    have hcomm : ∀ τ ∈ I, ∀ z, inclPairCLM hS hij (Aop j τ z) = Aop i τ (inclPairCLM hS hij z) := fun τ hτ z => by
      dsimp only [Aop]; rw [dite_eq_left (hκ_pos τ hτ), dite_eq_left (hκ_pos τ hτ)]
      exact inclPairCLM_graphOpPair hS hij (hκ_pos τ hτ) (D.B τ) z
    have hintw := graph_weight_intertwines_mild hs0e.le hsanc_all (inclPairCLM hS hij) (Aop j) (Aop i)
      F (fun τ => inclPairCLM hS hij (F τ)) hcomm (fun _ _ => rfl) (Z_inh j hj F)
      (c_anc_L1 (pairLp j F).2 • Z_anc1 j hj + (-c_anc_L1 (pairLp j F).1) • Z_anc2 j hj)
      (fun u => hint_A j _ F M hFm hFb s_anc u hsanc_all u.2) (hZinh_spec j hj F M hFm hFb).1
    rw [map_add, map_smul, map_smul, hZanc1_inc hij hj, hZanc2_inc hij hj, ← hpairLp_inc hij F M hFm hFb] at hintw
    let z_i : C(I, _) := ⟨fun u => inclPairCLM hS hij (Z_inh j hj F u), (inclPairCLM hS hij).continuous.comp (Z_inh j hj F).continuous⟩
    exact congrArg (fun f : C(I, _) => f s) ((hZinh_spec i (hij.trans hj) _ _ him hib).2 z_i hintw)
  refine ⟨pairLp, Z_inh, Z_hom1, Z_hom2, hpairLp_ae, hpairLp_lin, hpairLp_inc,
    fun j hj F M hFm hFb => ⟨fun t => ?_, fun s => ⟨(hZinh_pairs j hj F M hFm hFb).1 s, (hZinh_pairs j hj F M hFm hFb).2 s⟩, hZinh_bd j hj F M hFm hFb⟩,
    hZinh_lin, hZinh_inc, fun j hj => ⟨fun t => ?_, fun t => ?_, fun s => rfl, hZhom1_pairs j hj, hZhom2_pairs j hj, hZhom1_bd j hj⟩,
    fun hij hj s => ⟨hZhom1_inc hij hj s, hZhom2_inc hij hj s⟩⟩
  · have hsp := (hZinh_spec j hj F M hFm hFb).1
    have ha := hsp ⟨s_anc, hsanc_all⟩; simp only [intervalIntegral.integral_same, add_zero] at ha
    rw [ha]; exact hsp t
  · have hsp := (hZhom1_spec j hj).1
    have ha := hsp ⟨s_anc, hsanc_all⟩; simp only [intervalIntegral.integral_same, add_zero] at ha
    rw [ha]; exact hsp t
  · have hsp := hZhom2_mild j hj
    have ha := hsp ⟨s_anc, hsanc_all⟩; simp only [intervalIntegral.integral_same, add_zero] at ha
    rw [ha]; exact hsp t

set_option maxHeartbeats 600000 in
/-- **Unified mid-frequency (`D.Q ^ (-3010 : ℝ) ≤ k ≤ 3 / 2`) `H1D j` graph solver (`sqg.tex` §§9.1–9.6):**
for every derivative order `m : ℕ`, produces constants `C_mid > 0, L₀ ≥ 1` (depending only on
`S, c, C, cr, Cr, α₀, C_fr, m`) such that for all `L ≥ L₀` and `D.Q ^ (-3010 : ℝ) ≤ k ≤ 3 / 2`,
there exists a linear `H1D.inclCLM`-consistent family of mild graph ODE solvers `ZSol j hj F α β`
for ALL `j ≤ m` and ALL bounded `AEStronglyMeasurable` forcings `F : ℝ → H1D j × H1D j` satisfying:
1. Exact linearity in `(F, α, β)`,
2. Exact `H1D.inclCLM` consistency across `i ≤ j ≤ m`,
3. Exact mild graph ODE `Z' = graphOpPair (k * D.lam) D.B Z + F` on `[D.s₀, D.s_e]`,
4. Exact frozen projection `frozenGrowCoord (toPair2 (Z s_e)) = α` and `-frozenGrowCoord (toPair1 (Z s_e)) = β`
   whenever `D.h ≤ S.sigma (k * D.lamf) 0`,
5. Uniform weighted `H1D j` bound `‖Z s‖ / D.wt s ≤ D.Q ^ C_mid * ((if D.h ≤ S.sigma κ_f 0 then |α| + |β| else 0) + ∫ ‖F‖ / D.wt)`,
6. Sharp supercritical `H1D j` alignment at `D.s_e` against the exact `eigenLiftH1D` vector
   `(α • W_re_f - β • W_im_f, -(β • W_re_f + α • W_im_f))`:
   `‖Z s_e - Z_f‖ ≤ D.Q ^ C_mid * ∫ ‖F‖ / D.wt + (D.L ^ C_mid / D.Q) * (|α| + |β|)`! -/
theorem mid_freq_graph_solver {S : Shear} {c C cr Cr α₀ C_fr : ℝ} (hS : GoodShear S c C)
    (hcr : 0 < cr) (hCr : 0 ≤ Cr) (hα₀ : 0 < α₀) (hCfr : 0 ≤ C_fr) (m : ℕ) :
    ∃ C_mid L₀ : ℝ, 0 < C_mid ∧ 1 ≤ L₀ ∧
      ∀ (D : SmoothCoeffsData S cr Cr α₀ C_fr), L₀ ≤ D.L →
        ∀ {k : ℝ} (hk_lo : D.Q ^ (-3010 : ℝ) ≤ k), k ≤ 3 / 2 →
          let κ_f := k * D.lamf
          let hk : 0 < k := lt_of_lt_of_le (rpow_pos_of_pos D.Q_pos _) hk_lo
          ∃ (ZSol : ∀ (j : ℕ), j ≤ m →
              (ℝ → H1D S.P.lo S.P.hi j × H1D S.P.lo S.P.hi j) → ℝ → ℝ →
              C(Icc D.s₀ D.s_e, H1D S.P.lo S.P.hi j × H1D S.P.lo S.P.hi j)),
            -- 1. Linearity in `(F, α, β)`
            (∀ (j : ℕ) (hj : j ≤ m) (F₁ F₂ : ℝ → H1D S.P.lo S.P.hi j × H1D S.P.lo S.P.hi j)
              (α₁ α₂ β₁ β₂ t M₁ M₂ : ℝ),
              AEStronglyMeasurable F₁ (volume.restrict (Icc D.s₀ D.s_e)) → (∀ τ ∈ Icc D.s₀ D.s_e, ‖F₁ τ‖ ≤ M₁) →
              AEStronglyMeasurable F₂ (volume.restrict (Icc D.s₀ D.s_e)) → (∀ τ ∈ Icc D.s₀ D.s_e, ‖F₂ τ‖ ≤ M₂) →
              ∀ s : Icc D.s₀ D.s_e,
                ZSol j hj (fun τ => F₁ τ + t • F₂ τ) (α₁ + t * α₂) (β₁ + t * β₂) s =
                  ZSol j hj F₁ α₁ β₁ s + t • ZSol j hj F₂ α₂ β₂ s) ∧
            -- 2. Exact `H1D.inclCLM` consistency across `i ≤ j ≤ m`
            (∀ {i j : ℕ} (hij : i ≤ j) (hj : j ≤ m) (F : ℝ → H1D S.P.lo S.P.hi j × H1D S.P.lo S.P.hi j)
              (α β M : ℝ),
              AEStronglyMeasurable F (volume.restrict (Icc D.s₀ D.s_e)) → (∀ τ ∈ Icc D.s₀ D.s_e, ‖F τ‖ ≤ M) →
              ∀ s : Icc D.s₀ D.s_e,
                inclPairCLM hS hij (ZSol j hj F α β s) =
                  ZSol i (hij.trans hj) (fun τ => inclPairCLM hS hij (F τ)) α β s) ∧
            -- 3. Exact mild ODE, exact projection, weighted `H1D j` bound, and sharp alignment
            (∀ (j : ℕ) (hj : j ≤ m) (F : ℝ → H1D S.P.lo S.P.hi j × H1D S.P.lo S.P.hi j) (α β M : ℝ),
              AEStronglyMeasurable F (volume.restrict (Icc D.s₀ D.s_e)) → (∀ τ ∈ Icc D.s₀ D.s_e, ‖F τ‖ ≤ M) →
              (∀ t : Icc D.s₀ D.s_e,
                ZSol j hj F α β t = ZSol j hj F α β ⟨D.s₀, left_mem_Icc.2 (D.s0_lt_se hS).le⟩ +
                  ∫ τ in D.s₀..(t : ℝ),
                    ((if h : 0 < k * D.lam τ then graphOpPair hS j h (D.B τ) else 0)
                      (ZSol j hj F α β (Set.projIcc D.s₀ D.s_e (D.s0_lt_se hS).le τ)) + F τ)) ∧
              (∀ s : Icc D.s₀ D.s_e,
                ‖ZSol j hj F α β s‖ / D.wt s ≤
                  D.Q ^ C_mid * ((if D.h ≤ S.sigma κ_f 0 then |α| + |β| else 0) +
                    ∫ τ in D.s₀..D.s_e, ‖F τ‖ / D.wt τ)) ∧
              (D.h ≤ S.sigma κ_f 0 →
                frozenGrowCoord hS κ_f (toPair2CLM hS j (ZSol j hj F α β ⟨D.s_e, right_mem_Icc.2 (D.s0_lt_se hS).le⟩)) = α ∧
                -frozenGrowCoord hS κ_f (toPair1CLM hS j (ZSol j hj F α β ⟨D.s_e, right_mem_Icc.2 (D.s0_lt_se hS).le⟩)) = β ∧
                ∀ (W_re_f W_im_f : H1D S.P.lo S.P.hi j),
                  graphOpSingle hS j (mul_pos hk (D.lamf_pos hS)) 0 W_re_f = (-S.zOf κ_f 0) • W_im_f →
                  graphOpSingle hS j (mul_pos hk (D.lamf_pos hS)) 0 W_im_f = S.zOf κ_f 0 • W_re_f →
                  evenSignL2CLM hS (H1D.derivL2CLM hS.strip.lo_pos hS.strip.lo_lt_hi j 0 W_re_f) = qOfL2 hS κ_f 0 →
                  oddSignL2CLM hS (H1D.derivL2CLM hS.strip.lo_pos hS.strip.lo_lt_hi j 0 W_re_f) = 0 →
                  evenSignL2CLM hS (H1D.derivL2CLM hS.strip.lo_pos hS.strip.lo_lt_hi j 0 W_im_f) = 0 →
                  oddSignL2CLM hS (H1D.derivL2CLM hS.strip.lo_pos hS.strip.lo_lt_hi j 0 W_im_f) = pOfL2 hS κ_f 0 →
                  ‖ZSol j hj F α β ⟨D.s_e, right_mem_Icc.2 (D.s0_lt_se hS).le⟩ -
                      (α • W_re_f - β • W_im_f, -(β • W_re_f + α • W_im_f))‖ ≤
                    D.Q ^ C_mid * (∫ τ in D.s₀..D.s_e, ‖F τ‖ / D.wt τ) +
                      (D.L ^ C_mid / D.Q) * (|α| + |β|))) := by
  classical
  -- Gather all fixed constants depending only on `(S, c, C, cr, Cr, α₀, C_fr, m)`
  obtain ⟨C_pass, L_pass, hCpass_pos, hLpass1, hpass⟩ :=
    pair_passage_solver (S := S) (cr := cr) (Cr := Cr) (α₀ := α₀) (C_fr := C_fr) hS hcr hCr hα₀ hCfr
  obtain ⟨L_pm, hLpm1, hpm⟩ :=
    mode_param_Q_bounds (S := S) (cr := cr) (Cr := Cr) (α₀ := α₀) (C_fr := C_fr) hS hCr
  obtain ⟨C_lift, hClift_pos, hlift_fam⟩ := exists_eigenLiftH1D_family hS m
  obtain ⟨C_fg, hCfg_pos, hCfg⟩ := frozenGrowCoord_opNorm_le hS
  obtain ⟨C_qp, hCqp_pos, hCqp⟩ := crit_qP_norm_le hS
  obtain ⟨C_p, hCp_pos, hCp⟩ := opDK_opNorm_le_blocks hS
  obtain ⟨C_op_dk0, hCopdk0_nn, hCopdk0⟩ := opDCLM_sub_opNorm_le hS
  set C_op_dk : ℝ := max ‖opMultY hS‖ C_op_dk0
  have hCopdk_nn : 0 ≤ C_op_dk := le_trans (norm_nonneg _) (le_max_left _ _)
  have hCopdk : ∀ {κ' κ B' B : ℝ} (hκ' : 0 < κ') (hκ : 0 < κ) (hB' : 0 ≤ B') (hB : 0 ≤ B),
      ‖opDCLM hS hκ hB - opDCLM hS hκ' hB'‖ ≤ C_op_dk * (|B - B'| + |κ - κ'| / min κ' κ) := fun {κ' κ B' B} hκ' hκ hB' hB => by
    have h1 := hCopdk0 hκ' hκ hB' hB
    have hmp : 0 < min κ' κ := lt_min hκ' hκ
    have hle1 : |B - B'| * ‖opMultY hS‖ ≤ C_op_dk * |B - B'| := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)
    have hle2 : C_op_dk0 * |κ - κ'| / min κ' κ ≤ C_op_dk * (|κ - κ'| / min κ' κ) := by
      rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) (div_nonneg (abs_nonneg _) hmp.le)
    linarith only [h1, hle1, hle2]
  obtain ⟨C_op_k0, hCopk0_nn, hCopk0⟩ := opKCLM_sub_opNorm_le hS
  set C_op_k : ℝ := max ‖opMultY hS‖ C_op_k0
  have hCopk_nn : 0 ≤ C_op_k := le_trans (norm_nonneg _) (le_max_left _ _)
  have hCopk : ∀ {κ' κ B' B : ℝ} (hκ' : 0 < κ') (hκ : 0 < κ) (hB' : 0 ≤ B') (hB : 0 ≤ B),
      ‖opKCLM hS hκ hB - opKCLM hS hκ' hB'‖ ≤ C_op_k * (|B - B'| + |κ - κ'| / min κ' κ) := fun {κ' κ B' B} hκ' hκ hB' hB => by
    have h1 := hCopk0 hκ' hκ hB' hB
    have hmp : 0 < min κ' κ := lt_min hκ' hκ
    have hle1 : |B - B'| * ‖opMultY hS‖ ≤ C_op_k * |B - B'| := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)
    have hle2 : C_op_k0 * |κ - κ'| / min κ' κ ≤ C_op_k * (|κ - κ'| / min κ' κ) := by
      rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) (div_nonneg (abs_nonneg _) hmp.le)
    linarith only [h1, hle1, hle2]
  have hrec_all : ∀ j : Fin (m + 1), ∃ K_j : ℝ, 0 < K_j ∧
      ∀ {s_a s_b s_star : ℝ} (hsab : s_a ≤ s_b) (hss : s_star ∈ Icc s_a s_b)
        {κ B wt : ℝ → ℝ},
        ContinuousOn κ (Icc s_a s_b) → ContinuousOn B (Icc s_a s_b) →
        (∀ t ∈ Icc s_a s_b, 0 < κ t) → (∀ t ∈ Icc s_a s_b, 0 ≤ B t) →
        ContinuousOn wt (Icc s_a s_b) → (∀ t ∈ Icc s_a s_b, 0 < wt t) →
        MonotoneOn wt (Icc s_a s_b) → (∀ t ∈ Icc s_a s_star, wt t = wt s_star) →
        ∀ {F : ℝ → H1D S.P.lo S.P.hi j.1 × H1D S.P.lo S.P.hi j.1} {M_F : ℝ},
        AEStronglyMeasurable F (volume.restrict (Icc s_a s_b)) →
        (∀ t ∈ Icc s_a s_b, ‖F t‖ ≤ M_F) →
        ∀ (ab : C(Icc s_a s_b, H1D S.P.lo S.P.hi j.1 × H1D S.P.lo S.P.hi j.1)),
        (∀ t : Icc s_a s_b, ab t = ab ⟨s_star, hss⟩ + ∫ τ in s_star..(t : ℝ),
          ((if h : 0 < κ τ then graphOpPair hS j.1 h (B τ) else 0) (ab (Set.projIcc s_a s_b hsab τ)) + F τ)) →
        ∀ s : Icc s_a s_b,
          ‖ab s‖ / wt s ≤ K_j * (1 + ∫ t in s_a..s_b, κ t * (1 + B t)) ^ j.1 *
            (‖ab ⟨s_star, hss⟩‖ / wt s_star +
              ∫ t in s_a..s_b,
                (‖toPair1CLM hS j.1 (ab (Set.projIcc s_a s_b hsab t))‖ +
                 ‖toPair2CLM hS j.1 (ab (Set.projIcc s_a s_b hsab t))‖ + ‖F t‖) / wt t) :=
    fun j => graph_vertical_recovery_bound_measurable hS j.1
  choose K_rec hKrec_pos hKrec using hrec_all
  have hlip_all : ∀ j : Fin (m + 1), ∃ C_l : ℝ, 0 ≤ C_l ∧
      ∀ {κ' κ : ℝ} (hκ' : 0 < κ') (hκ : 0 < κ) (B' B : ℝ),
        ‖graphOpPair hS j.1 hκ B - graphOpPair hS j.1 hκ' B'‖ ≤
          C_l * (|κ - κ'| * (1 + |B| + (min κ' κ)⁻¹) + κ' * |B - B'| +
            max κ' κ * log (max κ' κ / min κ' κ)) :=
    fun j => graphOpPair_sub_opNorm_le hS j.1
  choose C_lip hClip_nn hClip using hlip_all
  have hlamC_pos : 0 < S.lamC := (blocks_crossing hS 0 le_rfl).1
  obtain ⟨K_max, hKmax_def⟩ : ∃ x : ℝ, x = (∑ j : Fin (m + 1), K_rec j) + 1 := ⟨_, rfl⟩
  obtain ⟨P_max, hPmax_def⟩ : ∃ x : ℝ, x = (∑ j : Fin (m + 1), (‖toPair1CLM hS j.1‖ + ‖toPair2CLM hS j.1‖)) + 1 := ⟨_, rfl⟩
  obtain ⟨Lip_max, hLipmax_def⟩ : ∃ x : ℝ, x = (∑ j : Fin (m + 1), C_lip j) + 1 := ⟨_, rfl⟩
  have hKm_ge1 : 1 ≤ K_max := by
    rw [hKmax_def]; linarith only [Finset.sum_nonneg (s := (Finset.univ : Finset (Fin (m + 1)))) fun r _ => (hKrec_pos r).le]
  have hPm_ge1 : 1 ≤ P_max := by
    rw [hPmax_def]; linarith only [Finset.sum_nonneg (s := (Finset.univ : Finset (Fin (m + 1)))) fun r _ =>
      add_nonneg (norm_nonneg (toPair1CLM hS r.1)) (norm_nonneg (toPair2CLM hS r.1))]
  have hLm_ge1 : 1 ≤ Lip_max := by
    rw [hLipmax_def]; linarith only [Finset.sum_nonneg (s := (Finset.univ : Finset (Fin (m + 1)))) fun r _ => hClip_nn r]
  have hKm_pos : 0 < K_max := by linarith only [hKm_ge1]
  have hPm_pos : 0 < P_max := by linarith only [hPm_ge1]
  have hLm_pos : 0 < Lip_max := by linarith only [hLm_ge1]
  -- Exponents for raw `Q`-bounds and sharp `L`-alignment
  set E_anc : ℝ := (1501 * ((2 * m + 1) * m : ℝ) + 3015 * ((m + 1 : ℕ) : ℝ) + 2000)
  set C_raw : ℝ := C_pass + 4505 * (m : ℝ) + E_anc + 20
  set E_lift_f : ℝ := 25 * ((m + 1 : ℕ) : ℝ) + 45 + 15 * ((2 * m + 1) * m : ℝ)
  set C_al_base : ℝ := C_pass + C_fr + E_lift_f + 14 * (m : ℝ) + 220
  set C_mid : ℝ := max (C_raw + C_pass + 50) (C_al_base + E_lift_f + 60)
  -- Simple nonnegative sum `K_big` dominating every fixed constant needed below!
  have ht1 : 0 ≤ (1 + Cr) + 3012 * C_qp * (1 + Cr) := by positivity
  have ht2 : 0 ≤ 1 + 2 * S.lamC⁻¹ := by positivity
  have ht3 : 0 ≤ 2 * C_lift := by positivity
  have ht4 : 0 ≤ 2 * K_max * (4 + 2 * Cr) ^ m * (P_max + 1) := by positivity
  have ht5 : 0 ≤ 18 * C_qp * S.lamC⁻¹ := by positivity
  have ht6 : 0 ≤ C_fg * 52 := by positivity
  have ht7 : 0 ≤ 1 + 26 * C_qp := by positivity
  have ht8 : 0 ≤ C_lift * (2 : ℝ) ^ (m + 1) * (104 * C_qp) := by positivity
  have ht9 : 0 ≤ Lip_max * (12 + 3 / 2 * S.lamC) := by positivity
  have ht10 : 0 ≤ 81 * C_p + (C_op_dk + C_op_k) * (3 / 2 * S.lamC + 3) := by positivity
  have ht11 : 0 ≤ 104 * C_qp := by positivity
  have ht12 : 0 ≤ 1 + 6 * α₀ := by positivity
  have ht13 : 0 ≤ K_max * (3 + 4 * S.lamC⁻¹) := by positivity
  have ht14 : 0 ≤ 4 * P_max := by positivity
  obtain ⟨K_big, hKbig_def⟩ : ∃ x : ℝ, x =
      101 + ((1 + Cr) + 3012 * C_qp * (1 + Cr)) + (1 + 2 * S.lamC⁻¹) + (2 * C_lift) +
      (2 * K_max * (4 + 2 * Cr) ^ m * (P_max + 1)) + (18 * C_qp * S.lamC⁻¹) + (C_fg * 52) +
      (1 + 26 * C_qp) + (C_lift * (2 : ℝ) ^ (m + 1) * (104 * C_qp)) +
      (Lip_max * (12 + 3 / 2 * S.lamC)) + (81 * C_p + (C_op_dk + C_op_k) * (3 / 2 * S.lamC + 3)) +
      (104 * C_qp) + (1 + 6 * α₀) + (K_max * (3 + 4 * S.lamC⁻¹)) + (4 * P_max) := ⟨_, rfl⟩
  have hKbig_ge101 : 101 ≤ K_big := by
    rw [hKbig_def]; linarith only [ht1, ht2, ht3, ht4, ht5, ht6, ht7, ht8, ht9, ht10, ht11, ht12, ht13, ht14]
  have hKbig_pos : 0 < K_big := by linarith only [hKbig_ge101]
  set L_exp_α : ℝ := max (exp (4 / α₀ + 1)) ((32 * (C_raw + E_lift_f + 10) / α₀ + 1) ^ 2)
  obtain ⟨L₀, hL0_def⟩ : ∃ x : ℝ, x = max (max L_pass L_pm)
    (max (max (exp 2) L_exp_α)
      (max (exp (|(C_al_base + E_lift_f + 40)| + |log (1 / (16 * K_big))| + 1))
           (16 * K_big))) := ⟨_, rfl⟩
  have hL0_ge1 : 1 ≤ L₀ := by rw [hL0_def]; exact hLpass1.trans ((le_max_left _ _).trans (le_max_left _ _))
  have hCmid_pos : 0 < C_mid := lt_of_lt_of_le (by dsimp [C_raw, E_anc]; positivity) (le_max_left _ _)
  refine ⟨C_mid, L₀, hCmid_pos, hL0_ge1, fun D hL {k} hk_lo hk_hi => ?_⟩
  rw [hL0_def] at hL
  have hL_pass : L_pass ≤ D.L := ((le_max_left _ _).trans (le_max_left _ _)).trans hL
  have hL_pm : L_pm ≤ D.L := ((le_max_right _ _).trans (le_max_left _ _)).trans hL
  have hL_exp2 : exp 2 ≤ D.L := (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hL
  have hL_expα : L_exp_α ≤ D.L := (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hL
  have hL_Kbig : 16 * K_big ≤ D.L := ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hL
  have hL_exp_C : exp (|(C_al_base + E_lift_f + 40)| + |log (1 / (16 * K_big))| + 1) ≤ D.L :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hL
  clear hL hL0_def
  have hQpos : 0 < D.Q := D.Q_pos
  have hQ1 : 1 ≤ D.Q := D.Q_ge_one
  have hLpos : 0 < D.L := D.L_pos
  have hL1 : 1 ≤ D.L := D.hL_ge
  have hk : 0 < k := lt_of_lt_of_le (rpow_pos_of_pos hQpos _) hk_lo
  set κ_f : ℝ := k * D.lamf
  have hκf_pos : 0 < κ_f := mul_pos hk (D.lamf_pos hS)
  have hs0e : D.s₀ < D.s_e := D.s0_lt_se hS
  let I := Icc D.s₀ D.s_e
  let proj := Set.projIcc D.s₀ D.s_e hs0e.le
  let M_mode := D.toSmoothMode hk le_rfl hs0e le_rfl
  obtain ⟨hQ_ge2, _, hpar⟩ := hpm D hL_pm hk_lo hk_hi
  have hκ_cont : ContinuousOn (fun τ => k * D.lam τ) I :=
    continuousOn_const.mul (fun t ht => (D.hlam_deriv t ht).continuousWithinAt)
  have hB_cont : ContinuousOn D.B I := fun t ht => (D.hB_deriv t ht).continuousWithinAt
  have hκ_pos : ∀ τ ∈ I, 0 < k * D.lam τ := fun τ hτ => mul_pos hk (D.hlam_pos τ hτ)
  have hB_nn : ∀ τ ∈ I, 0 ≤ D.B τ := fun τ hτ => (D.hB_pos τ hτ).le
  have hL_le_Q : D.L ≤ D.Q := by
    have hlog2 : 2 ≤ log D.L := by
      calc (2 : ℝ) = log (exp 2) := (log_exp 2).symm
        _ ≤ log D.L := log_le_log (exp_pos 2) hL_exp2
    rw [D.hQ_eq]
    calc D.L = exp (log D.L) := (exp_log hLpos).symm
      _ ≤ exp (log D.L ^ 2) := exp_le_exp.2 (by nlinarith only [hlog2])
  have hKbig_le_L : 16 * K_big ≤ D.L := hL_Kbig
  have hKbig_le_Q : 16 * K_big ≤ D.Q := hL_Kbig.trans hL_le_Q
  have hlogQ_le_Q : log D.Q ≤ D.Q := (Real.log_le_sub_one_of_pos hQpos).trans (by linarith)
  have hL_C_le_Q : D.L ^ (C_al_base + E_lift_f + 40) ≤ (1 / (16 * K_big)) * D.Q := by
    have h := rpow_le_mul_Q (L := D.L) (p := C_al_base + E_lift_f + 40) (ε := 1 / (16 * K_big)) (by positivity) hL_exp_C
    rwa [← D.hQ_eq] at h
  -- Obtain the `pair_passage_solver` output for this `(D, k)`!
  obtain ⟨s_anc, v_anc, vSol_c, c_anc_c, hsanc_I, hvanc_cases, hlin_c, hode_c, halign_c⟩ :=
    hpass D hL_pass hk_lo hk_hi
  have hsanc_all : s_anc ∈ I := ⟨hsanc_I.1, hsanc_I.2.trans (D.sb_lt_se hS).le⟩
  -- Extend `c_anc_c · 0` and `vSol_c · 0` to `L¹(I, L2Eplus × L2Eplus)` via `L1_extend_from_continuousOn`!
  let HPair := L2Eplus S.P.lo S.P.hi × L2Eplus S.P.lo S.P.hi
  let pairAop : ℝ → (HPair →L[ℝ] HPair) := fun τ => pairOp (M_mode.κ τ) (opDExt hS M_mode τ) (opKExt hS M_mode τ)
  have hpairA_cont : ContinuousOn pairAop I := continuousOn_pairOpExt hS M_mode
  obtain ⟨M_pA0, hMpA0⟩ := isCompact_Icc.exists_bound_of_continuousOn hpairA_cont
  have hpairA_bd : ∀ τ ∈ I, ‖pairAop τ‖ ≤ max M_pA0 0 := fun τ hτ => (hMpA0 τ hτ).trans (le_max_left _ _)
  have hwt_min : 0 < D.wt D.s₀ := D.wt_pos D.s₀
  have hwt_ge0 : ∀ τ ∈ I, D.wt D.s₀ ≤ D.wt τ := fun τ hτ => D.wt_mono hS hτ.1
  obtain ⟨c_anc_L1, vSol_L1, hcL1_bd, hvL1_bd, hvL1_mild⟩ :=
    mid_freq_L1_extend hS D hk C_pass s_anc hsanc_all v_anc vSol_c c_anc_c hlin_c hode_c
  -- Helper scalar bounds from `K_big ≤ 16 * K_big ≤ D.L ≤ D.Q`
  have hKbig_le_L' : K_big ≤ D.L := by linarith only [hKbig_le_L, hKbig_pos]
  have hKbig_le_Q' : K_big ≤ D.Q := hKbig_le_L'.trans hL_le_Q
  have hK1_anc : (1 + Cr) + 3012 * C_qp * (1 + Cr) ≤ D.Q := by
    have h1 : (1 + Cr) + 3012 * C_qp * (1 + Cr) ≤ K_big := by
      rw [hKbig_def]; linarith only [ht2, ht3, ht4, ht5, ht6, ht7, ht8, ht9, ht10, ht11, ht12, ht13, ht14]
    exact h1.trans hKbig_le_Q'
  have hK2_anc : 1 + 2 * S.lamC⁻¹ ≤ D.Q ^ (5 : ℝ) := by
    have h1 : 1 + 2 * S.lamC⁻¹ ≤ K_big := by
      rw [hKbig_def]; linarith only [ht1, ht3, ht4, ht5, ht6, ht7, ht8, ht9, ht10, ht11, ht12, ht13, ht14]
    exact (h1.trans hKbig_le_Q').trans ((rpow_one D.Q).symm.trans_le (rpow_le_rpow_of_exponent_le hQ1 (by norm_num)))
  have h2Clift_anc : 2 * C_lift ≤ D.Q := by
    have h1 : 2 * C_lift ≤ K_big := by
      rw [hKbig_def]; linarith only [ht1, ht2, ht4, ht5, ht6, ht7, ht8, ht9, ht10, ht11, ht12, ht13, ht14]
    exact h1.trans hKbig_le_Q'
  have hlift_fam' : ∀ {κ B : ℝ} (hκ : 0 < κ), 0 ≤ B → S.Delta κ B < 0 →
      ∃ (W_re W_im : ∀ (j : ℕ), j ≤ m → H1D S.P.lo S.P.hi j),
        (∀ {i j : ℕ} (hij : i ≤ j) (hj : j ≤ m),
          H1D.inclCLM hS.strip.lo_pos hS.strip.lo_lt_hi hij (W_re j hj) = W_re i (hij.trans hj) ∧
          H1D.inclCLM hS.strip.lo_pos hS.strip.lo_lt_hi hij (W_im j hj) = W_im i (hij.trans hj)) ∧
        (∀ (j : ℕ) (hj : j ≤ m),
          0 < S.zOf κ B ∧
          graphOpSingle hS j hκ B (W_re j hj) = (-S.zOf κ B) • W_im j hj ∧
          graphOpSingle hS j hκ B (W_im j hj) = S.zOf κ B • W_re j hj ∧
          evenSignL2CLM hS (H1D.derivL2CLM hS.strip.lo_pos hS.strip.lo_lt_hi j 0 (W_re j hj)) = qOfL2 hS κ B ∧
          oddSignL2CLM hS (H1D.derivL2CLM hS.strip.lo_pos hS.strip.lo_lt_hi j 0 (W_re j hj)) = 0 ∧
          evenSignL2CLM hS (H1D.derivL2CLM hS.strip.lo_pos hS.strip.lo_lt_hi j 0 (W_im j hj)) = 0 ∧
          oddSignL2CLM hS (H1D.derivL2CLM hS.strip.lo_pos hS.strip.lo_lt_hi j 0 (W_im j hj)) = pOfL2 hS κ B ∧
          ‖W_re j hj‖ + ‖W_im j hj‖ ≤
            C_lift * (1 + B + S.zOf κ B) ^ ((2 * m + 1) * m) * (1 + κ⁻¹) ^ (m + 1) *
              (‖qOfL2 hS κ B‖ + ‖pOfL2 hS κ B‖)) := fun hκ hB hΔ => by
    obtain ⟨Wre, Wim, hinc, hp⟩ := hlift_fam hκ hB hΔ
    exact ⟨Wre, Wim, hinc, fun j hj => ⟨(crit_triple_props hS hκ hB hΔ).1, (hp j hj).2⟩⟩
  obtain ⟨Z_anc1, hZanc1_inc, hZanc1_props⟩ :=
    mid_freq_anchor_lift hS hCr m D hk_lo s_anc hsanc_all v_anc hvanc_cases
      C_lift C_qp hClift_pos hCqp_pos hlift_fam'
      hCqp (hpar s_anc hsanc_all).2.2.1 hK1_anc hK2_anc h2Clift_anc
  have hK_inh : 2 * K_max * (4 + 2 * Cr) ^ m * (P_max + 1) ≤ D.Q := by
    have h1 : 2 * K_max * (4 + 2 * Cr) ^ m * (P_max + 1) ≤ K_big := by
      rw [hKbig_def]; linarith only [ht1, ht2, ht3, ht5, ht6, ht7, ht8, ht9, ht10, ht11, ht12, ht13, ht14]
    exact h1.trans hKbig_le_Q'
  have hK_hom : 2 * K_max * (4 + 2 * Cr) ^ m ≤ D.Q := by
    have h1 : 2 * K_max * (4 + 2 * Cr) ^ m ≤ 2 * K_max * (4 + 2 * Cr) ^ m * (P_max + 1) :=
      le_mul_of_one_le_right (by positivity) (by linarith only [hPm_pos])
    exact h1.trans hK_inh
  have hK_inh' : 2 * ((∑ j : Fin (m + 1), K_rec j) + 1) * (4 + 2 * Cr) ^ m *
      ((∑ j : Fin (m + 1), (‖toPair1CLM hS j.1‖ + ‖toPair2CLM hS j.1‖)) + 1 + 1) ≤ D.Q := by
    rwa [← hKmax_def, ← hPmax_def]
  have hK_hom' : 2 * ((∑ j : Fin (m + 1), K_rec j) + 1) * (4 + 2 * Cr) ^ m ≤ D.Q := by
    rwa [← hKmax_def]
  obtain ⟨pairLp, Z_inh, Z_hom1, Z_hom2, hpairLp_ae, hpairLp_lin, hpairLp_inc,
      hZinh_all, hZinh_lin, hZinh_inc, hZhom_all, hZhom_inc⟩ :=
    mid_freq_raw_solvers hS hCr m D hk_lo hk_hi C_pass hCpass_pos s_anc hsanc_I hsanc_all v_anc vSol_c c_anc_c
      hode_c c_anc_L1 vSol_L1 hcL1_bd hvL1_bd hvL1_mild Z_anc1 hZanc1_inc hZanc1_props
      K_rec hKrec_pos hKrec hK_inh' hK_hom'
  let Aop : ∀ j : ℕ, ℝ → ((H1D S.P.lo S.P.hi j × H1D S.P.lo S.P.hi j) →L[ℝ]
      (H1D S.P.lo S.P.hi j × H1D S.P.lo S.P.hi j)) :=
    fun j τ => if h : 0 < k * D.lam τ then graphOpPair hS j h (D.B τ) else 0
  have hA_cont : ∀ j : ℕ, ContinuousOn (Aop j) I := fun j =>
    continuousOn_graphOpPair_path hS j hκ_cont hB_cont hκ_pos
  have hint_A : ∀ (j : ℕ) (z : C(I, H1D S.P.lo S.P.hi j × H1D S.P.lo S.P.hi j))
      (F : ℝ → H1D S.P.lo S.P.hi j × H1D S.P.lo S.P.hi j) (M : ℝ),
      AEStronglyMeasurable F (volume.restrict I) → (∀ τ ∈ I, ‖F τ‖ ≤ M) →
      ∀ s₁ s₂ : ℝ, s₁ ∈ I → s₂ ∈ I →
        IntervalIntegrable (fun τ => Aop j τ (z (proj τ)) + F τ) volume s₁ s₂ := by
    intro j z F M hFm hFb s₁ s₂ hs₁ hs₂
    have hAz_c : ContinuousOn (fun τ => Aop j τ (z (proj τ))) I :=
      (hA_cont j).clm_apply (z.continuous.comp continuous_projIcc).continuousOn
    have hAz_ii : IntervalIntegrable (fun τ => Aop j τ (z (proj τ))) volume s₁ s₂ :=
      (hAz_c.mono (uIcc_subset_Icc hs₁ hs₂)).intervalIntegrable
    have hF_ii : IntervalIntegrable F volume s₁ s₂ := by
      rw [intervalIntegrable_iff]
      exact IntegrableOn.mono_set (memLp_one_iff_integrable.1 (memLp_one_Icc_of_bdd hFm hFb))
        (Ioc_subset_Icc_self.trans (uIcc_subset_Icc hs₁ hs₂))
    exact hAz_ii.add hF_ii
  -- Step C: Supercritical sharp `[s_mid, D.s_e]` alignment & calibration scalar `γ`!
  set γ : ℝ := frozenGrowCoord hS κ_f (vSol_c (fun _ => 0) 1 D.s_e)
  have hsup_align : D.h ≤ S.sigma κ_f 0 →
      S.Delta κ_f 0 < 0 ∧
      1 / 2 ≤ γ ∧ |γ - 1| ≤ D.L ^ (C_pass + 30) / D.Q ∧
      ‖frozenGrowCoord hS κ_f‖ ≤ D.L ^ (28 : ℝ) ∧
      ∀ (j : ℕ) (hj : j ≤ m) (W_re_f W_im_f : H1D S.P.lo S.P.hi j),
        graphOpSingle hS j hκf_pos 0 W_re_f = (-S.zOf κ_f 0) • W_im_f →
        graphOpSingle hS j hκf_pos 0 W_im_f = S.zOf κ_f 0 • W_re_f →
        evenSignL2CLM hS (H1D.derivL2CLM hS.strip.lo_pos hS.strip.lo_lt_hi j 0 W_re_f) = qOfL2 hS κ_f 0 →
        oddSignL2CLM hS (H1D.derivL2CLM hS.strip.lo_pos hS.strip.lo_lt_hi j 0 W_re_f) = 0 →
        evenSignL2CLM hS (H1D.derivL2CLM hS.strip.lo_pos hS.strip.lo_lt_hi j 0 W_im_f) = 0 →
        oddSignL2CLM hS (H1D.derivL2CLM hS.strip.lo_pos hS.strip.lo_lt_hi j 0 W_im_f) = pOfL2 hS κ_f 0 →
        ‖(W_re_f, -W_im_f)‖ ≤ D.L ^ E_lift_f ∧
        ‖Z_hom1 j hj ⟨D.s_e, right_mem_Icc.2 hs0e.le⟩ - (W_re_f, -W_im_f)‖ ≤
          D.L ^ (C_al_base + E_lift_f + 10) / D.Q := by
    intro hsup
    have hL_ge_100 : 100 ≤ D.L := (by linarith only [hKbig_ge101] : 100 ≤ K_big).trans hKbig_le_L'
    have hK_18 : 18 * C_qp * S.lamC⁻¹ ≤ D.L :=
      (by rw [hKbig_def]; linarith only [ht1, ht2, ht3, ht4, ht6, ht7, ht8, ht9, ht10, ht11, ht12, ht13, ht14] : _ ≤ K_big).trans hKbig_le_L'
    have hCfg_52 : C_fg * 52 ≤ D.L :=
      (by rw [hKbig_def]; linarith only [ht1, ht2, ht3, ht4, ht5, ht7, ht8, ht9, ht10, ht11, ht12, ht13, ht14] : _ ≤ K_big).trans hKbig_le_L'
    have hK1_f : 1 + 26 * C_qp ≤ D.L :=
      (by rw [hKbig_def]; linarith only [ht1, ht2, ht3, ht4, ht5, ht6, ht8, ht9, ht10, ht11, ht12, ht13, ht14] : _ ≤ K_big).trans hKbig_le_L'
    have hK_lift : C_lift * (2 : ℝ) ^ (m + 1) * (104 * C_qp) ≤ D.L :=
      (by rw [hKbig_def]; linarith only [ht1, ht2, ht3, ht4, ht5, ht6, ht7, ht9, ht10, ht11, ht12, ht13, ht14] : _ ≤ K_big).trans hKbig_le_L'
    have hsmall_γ : D.L ^ (C_pass + 30) / D.Q ≤ 1 / 2 := by
      have h1 : D.L ^ (C_pass + 30) ≤ D.L ^ (C_al_base + E_lift_f + 40) :=
        rpow_le_rpow_of_exponent_le hL1 (by have h0m : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m; dsimp [C_al_base, E_lift_f]; nlinarith only [hCpass_pos, hCfr, h0m])
      have h2 : (1 / (16 * K_big)) ≤ 1 / 2 :=
        one_div_le_one_div_of_le two_pos (by linarith only [hKbig_ge101])
      rw [div_le_iff₀ hQpos]
      calc D.L ^ (C_pass + 30) ≤ D.L ^ (C_al_base + E_lift_f + 40) := h1
        _ ≤ (1 / (16 * K_big)) * D.Q := hL_C_le_Q
        _ ≤ (1 / 2 : ℝ) * D.Q := mul_le_mul_of_nonneg_right h2 hQpos.le
    have halign_c' : D.h ≤ S.sigma (k * D.lamf) 0 → ∀ a : ℝ,
        ∃ u : ℝ → ℝ, u D.s_e = a ∧
          (∀ t ∈ Icc ((D.s_b + D.s_e) / 2) D.s_e, |u t| ≤ |a| * exp (-(D.h * (D.s_e - t) / 2))) ∧
          ∀ t ∈ Icc ((D.s_b + D.s_e) / 2) D.s_e,
            ‖vSol_c (fun _ => 0) a t - u t • (qOfL2 hS (k * D.lamf) 0, pOfL2 hS (k * D.lamf) 0)‖ ≤
              (D.L ^ C_pass / D.Q) * |a| := fun hs a => by
      obtain ⟨u, hu_se, hu_bd, _, hu_al⟩ := halign_c hs a
      refine ⟨u, hu_se, fun t ht => by simpa only [mul_comm] using hu_bd t ht, fun t ht => ?_⟩
      have hexp1 : exp (-(D.h * (D.s_e - t) / 2)) ≤ 1 :=
        exp_le_one_iff.2 (neg_nonpos.2 (div_nonneg (mul_nonneg (D.h_pos hS).le (sub_nonneg.2 ht.2)) two_pos.le))
      exact (hu_al t ht).trans (mul_le_mul_of_nonneg_left
        ((hu_bd t ht).trans (mul_le_of_le_one_left (abs_nonneg a) hexp1)) (by positivity))
    obtain ⟨hΔf, hzf_lo, hκf_lo, hell_f, hfg_bd, ⟨u_hom, _, hu_bd, hu_al⟩, hγ_ge_half, hγ_err, hZf_bound⟩ :=
      mid_freq_frozen_params hS m D hk_lo hk_hi hsup C_pass C_lift C_fg C_qp hClift_pos hCfg_pos hCqp_pos
        hlift_fam' hCfg hCqp vSol_c halign_c' hL_ge_100 hK_18 hCfg_52 hK1_f hK_lift hsmall_γ
    have hL_le_L2 : D.L ≤ D.L ^ (2 : ℝ) := (rpow_one D.L).symm.trans_le (rpow_le_rpow_of_exponent_le hL1 (by norm_num))
    have hK_lip : ((∑ j : Fin (m + 1), C_lip j) + 1) * (12 + 3 / 2 * S.lamC) ≤ D.L ^ (2 : ℝ) := by
      rw [← hLipmax_def]
      exact ((by rw [hKbig_def]; linarith only [ht1, ht2, ht3, ht4, ht5, ht6, ht7, ht8, ht10, ht11, ht12, ht13, ht14] : _ ≤ K_big).trans hKbig_le_L').trans hL_le_L2
    have hK_dk : 81 * C_p + (C_op_dk + C_op_k) * (3 / 2 * S.lamC + 3) ≤ D.L :=
      (by rw [hKbig_def]; linarith only [ht1, ht2, ht3, ht4, ht5, ht6, ht7, ht8, ht9, ht11, ht12, ht13, ht14] : _ ≤ K_big).trans hKbig_le_L'
    have hK_104 : 104 * C_qp ≤ D.L :=
      (by rw [hKbig_def]; linarith only [ht1, ht2, ht3, ht4, ht5, ht6, ht7, ht8, ht9, ht10, ht12, ht13, ht14] : _ ≤ K_big).trans hKbig_le_L'
    have h16α : 1 + 6 * α₀ ≤ D.L :=
      (by rw [hKbig_def]; linarith only [ht1, ht2, ht3, ht4, ht5, ht6, ht7, ht8, ht9, ht10, ht11, ht13, ht14] : _ ≤ K_big).trans hKbig_le_L'
    have hK_const : ((∑ j : Fin (m + 1), K_rec j) + 1) * (3 + 4 * S.lamC⁻¹) ≤ D.L ^ (2 : ℝ) := by
      rw [← hKmax_def]
      exact ((by rw [hKbig_def]; linarith only [ht1, ht2, ht3, ht4, ht5, ht6, ht7, ht8, ht9, ht10, ht11, ht12, ht14] : _ ≤ K_big).trans hKbig_le_L').trans hL_le_L2
    refine ⟨hΔf, hγ_ge_half, hγ_err, hfg_bd, fun j hj W_re_f W_im_f hMre hMim hev_re hodd_re hev_im hodd_im => ?_⟩
    have hZf1_norm := hZf_bound j hj W_re_f W_im_f hMre hMim hev_re hodd_re hev_im hodd_im
    refine ⟨hZf1_norm, mid_freq_terminal_align hS hα₀ hCfr m D hk_lo hk_hi hsup
      C_pass C_qp C_p C_op_dk C_op_k hCpass_pos hCqp_pos hCp_pos hCopdk_nn hCopk_nn
      hCqp hCp hCopdk hCopk K_rec hKrec_pos hKrec C_lip hClip_nn hClip
      K_big C_raw hKbig_ge101 (by dsimp [C_raw, E_anc]; positivity) hL_exp2 hL_expα hL_le_Q hL_C_le_Q
      hK_lip hK_dk hK_104 h16α hK_const s_anc hsanc_all vSol_c
      (hode_c (fun _ => 0) 1 continuousOn_const).1 u_hom hu_bd hu_al
      hΔf hzf_lo hκf_lo hell_f hfg_bd hγ_err j hj (Z_hom1 j hj)
      (hZhom_all j hj).1 (hZhom_all j hj).2.2.2.1 (hZhom_all j hj).2.2.2.2.2
      W_re_f W_im_f hMre hMim hev_re hodd_re hev_im hodd_im hZf1_norm⟩
  -- Step D: Define the calibrated exact-projection solver `ZSol j hj F α β`!
  let c1 : ∀ (j : ℕ), (ℝ → H1D S.P.lo S.P.hi j × H1D S.P.lo S.P.hi j) → ℝ → ℝ := fun j F α =>
    (α - frozenGrowCoord hS κ_f (vSol_L1 (pairLp j F).2 ⟨D.s_e, right_mem_Icc.2 hs0e.le⟩)) / γ
  let c2 : ∀ (j : ℕ), (ℝ → H1D S.P.lo S.P.hi j × H1D S.P.lo S.P.hi j) → ℝ → ℝ := fun j F β =>
    (β + frozenGrowCoord hS κ_f (vSol_L1 (pairLp j F).1 ⟨D.s_e, right_mem_Icc.2 hs0e.le⟩)) / γ
  let ZSol : ∀ (j : ℕ), j ≤ m →
      (ℝ → H1D S.P.lo S.P.hi j × H1D S.P.lo S.P.hi j) → ℝ → ℝ →
      C(I, H1D S.P.lo S.P.hi j × H1D S.P.lo S.P.hi j) := fun j hj F α β =>
    if D.h ≤ S.sigma κ_f 0 then
      Z_inh j hj F + c1 j F α • Z_hom1 j hj + c2 j F β • Z_hom2 j hj
    else
      Z_inh j hj F
  refine ⟨ZSol, ?_, ?_, ?_⟩
  · -- 1. Linearity in `(F, α, β)`
    intro j hj F₁ F₂ α₁ α₂ β₁ β₂ t M₁ M₂ h1m h1b h2m h2b s
    dsimp only [ZSol]
    split_ifs with hsup
    · have hpl := hpairLp_lin j F₁ F₂ t M₁ M₂ h1m h1b h2m h2b
      have hc1_lin : c1 j (fun τ => F₁ τ + t • F₂ τ) (α₁ + t * α₂) = c1 j F₁ α₁ + t * c1 j F₂ α₂ := by
        dsimp only [c1]; rw [hpl.2, map_add, map_smul]
        change (α₁ + t * α₂ - frozenGrowCoord hS κ_f (vSol_L1 (pairLp j F₁).2 ⟨D.s_e, _⟩ +
          t • vSol_L1 (pairLp j F₂).2 ⟨D.s_e, _⟩)) / γ = _
        rw [map_add, map_smul, smul_eq_mul]; ring
      have hc2_lin : c2 j (fun τ => F₁ τ + t • F₂ τ) (β₁ + t * β₂) = c2 j F₁ β₁ + t * c2 j F₂ β₂ := by
        dsimp only [c2]; rw [hpl.1, map_add, map_smul]
        change (β₁ + t * β₂ + frozenGrowCoord hS κ_f (vSol_L1 (pairLp j F₁).1 ⟨D.s_e, _⟩ +
          t • vSol_L1 (pairLp j F₂).1 ⟨D.s_e, _⟩)) / γ = _
        rw [map_add, map_smul, smul_eq_mul]; ring
      rw [hZinh_lin j hj F₁ F₂ t M₁ M₂ h1m h1b h2m h2b, hc1_lin, hc2_lin]
      change (Z_inh j hj F₁ s + t • Z_inh j hj F₂ s) + (c1 j F₁ α₁ + t * c1 j F₂ α₂) • Z_hom1 j hj s +
          (c2 j F₁ β₁ + t * c2 j F₂ β₂) • Z_hom2 j hj s =
        (Z_inh j hj F₁ s + c1 j F₁ α₁ • Z_hom1 j hj s + c2 j F₁ β₁ • Z_hom2 j hj s) +
          t • (Z_inh j hj F₂ s + c1 j F₂ α₂ • Z_hom1 j hj s + c2 j F₂ β₂ • Z_hom2 j hj s)
      module
    · rw [hZinh_lin j hj F₁ F₂ t M₁ M₂ h1m h1b h2m h2b]; rfl
  · -- 2. `inclPairCLM` consistency
    intro i j hij hj F α β M hFm hFb s
    dsimp only [ZSol]
    split_ifs with hsup
    · have hp := hpairLp_inc hij F M hFm hFb
      have hc1_eq : c1 i (fun τ => inclPairCLM hS hij (F τ)) α = c1 j F α := by dsimp only [c1]; rw [hp]
      have hc2_eq : c2 i (fun τ => inclPairCLM hS hij (F τ)) β = c2 j F β := by dsimp only [c2]; rw [hp]
      change inclPairCLM hS hij (Z_inh j hj F s + c1 j F α • Z_hom1 j hj s + c2 j F β • Z_hom2 j hj s) =
        Z_inh i (hij.trans hj) (fun τ => inclPairCLM hS hij (F τ)) s +
          c1 i (fun τ => inclPairCLM hS hij (F τ)) α • Z_hom1 i (hij.trans hj) s +
          c2 i (fun τ => inclPairCLM hS hij (F τ)) β • Z_hom2 i (hij.trans hj) s
      rw [map_add, map_add, map_smul, map_smul, hZinh_inc hij hj F M hFm hFb s,
        (hZhom_inc hij hj s).1, (hZhom_inc hij hj s).2, hc1_eq, hc2_eq]
    · exact hZinh_inc hij hj F M hFm hFb s
  · -- 3. Mild ODE, weighted `H1D j` bound, exact projection, and sharp alignment!
    intro j hj F α β M hFm hFb
    -- First show `ZSol` satisfies the mild ODE anchored at `s_anc`, hence ALSO anchored at `D.s₀`!
    have hZ_mild_anc : ∀ t : I, ZSol j hj F α β t = ZSol j hj F α β ⟨s_anc, hsanc_all⟩ +
        ∫ τ in s_anc..(t : ℝ), (Aop j τ (ZSol j hj F α β (proj τ)) + F τ) := by
      intro t
      dsimp only [ZSol]
      split_ifs with hsup
      · have hlin1 := linear_banach_ode_linear hs0e.le hsanc_all (Aop j) F (fun _ => 0)
          (Z_inh j hj F ⟨s_anc, hsanc_all⟩) (Z_hom1 j hj ⟨s_anc, hsanc_all⟩) (c1 j F α) (Z_inh j hj F) (Z_hom1 j hj)
          (fun u => hint_A j _ F M hFm hFb s_anc u hsanc_all u.2)
          (fun u => hint_A j _ (fun _ => 0) 0 aestronglyMeasurable_const (fun _ _ => by simp) s_anc u hsanc_all u.2)
          (hZinh_all j hj F M hFm hFb).1 (hZhom_all j hj).1
        have hlin2 := linear_banach_ode_linear hs0e.le hsanc_all (Aop j)
          (fun τ => F τ + c1 j F α • (0 : H1D S.P.lo S.P.hi j × H1D S.P.lo S.P.hi j)) (fun _ => 0)
          (Z_inh j hj F ⟨s_anc, hsanc_all⟩ + c1 j F α • Z_hom1 j hj ⟨s_anc, hsanc_all⟩)
          (Z_hom2 j hj ⟨s_anc, hsanc_all⟩) (c2 j F β) (Z_inh j hj F + c1 j F α • Z_hom1 j hj) (Z_hom2 j hj)
          (fun u => by
            have h := hint_A j (Z_inh j hj F + c1 j F α • Z_hom1 j hj) F M hFm hFb s_anc u hsanc_all u.2
            simpa using h)
          (fun u => hint_A j _ (fun _ => 0) 0 aestronglyMeasurable_const (fun _ _ => by simp) s_anc u hsanc_all u.2)
          hlin1 (hZhom_all j hj).2.1
        have hanc_val := hlin2 ⟨s_anc, hsanc_all⟩
        simp only [intervalIntegral.integral_same, add_zero] at hanc_val
        have ht_val := hlin2 t
        rw [← hanc_val] at ht_val
        simpa using ht_val
      · exact (hZinh_all j hj F M hFm hFb).1 t
    have hZ_mild_s0 : ∀ t : I, ZSol j hj F α β t = ZSol j hj F α β ⟨D.s₀, left_mem_Icc.2 hs0e.le⟩ +
        ∫ τ in D.s₀..(t : ℝ), (Aop j τ (ZSol j hj F α β (proj τ)) + F τ) := fun t => by
      have h1 := hZ_mild_anc t
      have h2 := hZ_mild_anc ⟨D.s₀, left_mem_Icc.2 hs0e.le⟩
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        (hint_A j (ZSol j hj F α β) F M hFm hFb s_anc D.s₀ hsanc_all (left_mem_Icc.2 hs0e.le))
        (hint_A j (ZSol j hj F α β) F M hFm hFb D.s₀ t (left_mem_Icc.2 hs0e.le) t.2)
      rw [h1, h2, ← hadd]; abel
    -- Common estimate on `‖vSol_L1 (pairLp j F).1 s_e‖` and `‖vSol_L1 (pairLp j F).2 s_e‖` in terms of `IF`!
    set IF : ℝ := ∫ τ in D.s₀..D.s_e, ‖F τ‖ / D.wt τ
    have hIF_nn : 0 ≤ IF := intervalIntegral.integral_nonneg hs0e.le fun τ _ => div_nonneg (norm_nonneg _) (D.wt_pos τ).le
    have hse_vL1 : ‖vSol_L1 (pairLp j F).1 ⟨D.s_e, right_mem_Icc.2 hs0e.le⟩‖ +
        ‖vSol_L1 (pairLp j F).2 ⟨D.s_e, right_mem_Icc.2 hs0e.le⟩‖ ≤ D.Q ^ C_pass * P_max * IF := by
      have hae := hpairLp_ae j F M hFm hFb
      have hF_w_int : IntervalIntegrable (fun τ => ‖F τ‖ / D.wt τ) volume D.s₀ D.s_e := by
        rw [intervalIntegrable_iff_integrableOn_Icc_of_le hs0e.le]
        refine (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne) (C := max M 0 / D.wt D.s₀)).mono'
          (aestronglyMeasurable_norm_div_Icc hFm D.wt_continuous.continuousOn fun τ _ => D.wt_pos τ) ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
        rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (norm_nonneg _) (D.wt_pos τ).le)]
        exact div_le_div₀ (le_max_right _ _) ((hFb τ hτ).trans (le_max_left _ _)) hwt_min (hwt_ge0 τ hτ)
      have hint_p : ∀ (idx : Bool),
          (∫ τ in D.s₀..D.s_e, ‖(if idx then ((pairLp j F).1 : ℝ → HPair) τ else ((pairLp j F).2 : ℝ → HPair) τ)‖ / D.wt τ) ≤
          (if idx then ‖toPair1CLM hS j‖ else ‖toPair2CLM hS j‖) * IF := by
        intro idx; cases idx
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have hcongr : (∫ τ in D.s₀..D.s_e, ‖((pairLp j F).2 : ℝ → HPair) τ‖ / D.wt τ) =
              ∫ τ in D.s₀..D.s_e, ‖toPair2CLM hS j (F τ)‖ / D.wt τ := by
            rw [intervalIntegral.integral_of_le hs0e.le, intervalIntegral.integral_of_le hs0e.le,
              MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo,
              ← MeasureTheory.integral_Icc_eq_integral_Ioo, ← MeasureTheory.integral_Icc_eq_integral_Ioo]
            refine integral_congr_ae ?_; filter_upwards [hae.2] with τ hτ; rw [hτ]
          rw [hcongr, ← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_mono_on hs0e.le ?_ (hF_w_int.const_mul _) fun τ _ => by
            rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right ((toPair2CLM hS j).le_opNorm _) (D.wt_pos τ).le
          rw [intervalIntegrable_iff_integrableOn_Icc_of_le hs0e.le]
          refine (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne) (C := ‖toPair2CLM hS j‖ * max M 0 / D.wt D.s₀)).mono'
            (aestronglyMeasurable_norm_div_Icc ((toPair2CLM hS j).continuous.comp_aestronglyMeasurable hFm)
              D.wt_continuous.continuousOn fun τ _ => D.wt_pos τ) ?_
          filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
          rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (norm_nonneg _) (D.wt_pos τ).le)]
          exact div_le_div₀ (by positivity)
            (((toPair2CLM hS j).le_opNorm _).trans (mul_le_mul_of_nonneg_left ((hFb τ hτ).trans (le_max_left _ _)) (norm_nonneg _)))
            hwt_min (hwt_ge0 τ hτ)
        · simp only [↓reduceIte]
          have hcongr : (∫ τ in D.s₀..D.s_e, ‖((pairLp j F).1 : ℝ → HPair) τ‖ / D.wt τ) =
              ∫ τ in D.s₀..D.s_e, ‖toPair1CLM hS j (F τ)‖ / D.wt τ := by
            rw [intervalIntegral.integral_of_le hs0e.le, intervalIntegral.integral_of_le hs0e.le,
              MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo,
              ← MeasureTheory.integral_Icc_eq_integral_Ioo, ← MeasureTheory.integral_Icc_eq_integral_Ioo]
            refine integral_congr_ae ?_; filter_upwards [hae.1] with τ hτ; rw [hτ]
          rw [hcongr, ← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_mono_on hs0e.le ?_ (hF_w_int.const_mul _) fun τ _ => by
            rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right ((toPair1CLM hS j).le_opNorm _) (D.wt_pos τ).le
          rw [intervalIntegrable_iff_integrableOn_Icc_of_le hs0e.le]
          refine (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne) (C := ‖toPair1CLM hS j‖ * max M 0 / D.wt D.s₀)).mono'
            (aestronglyMeasurable_norm_div_Icc ((toPair1CLM hS j).continuous.comp_aestronglyMeasurable hFm)
              D.wt_continuous.continuousOn fun τ _ => D.wt_pos τ) ?_
          filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
          rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (norm_nonneg _) (D.wt_pos τ).le)]
          exact div_le_div₀ (by positivity)
            (((toPair1CLM hS j).le_opNorm _).trans (mul_le_mul_of_nonneg_left ((hFb τ hτ).trans (le_max_left _ _)) (norm_nonneg _)))
            hwt_min (hwt_ge0 τ hτ)
      have h1 := hvL1_bd (pairLp j F).1 ⟨D.s_e, right_mem_Icc.2 hs0e.le⟩
      have h2 := hvL1_bd (pairLp j F).2 ⟨D.s_e, right_mem_Icc.2 hs0e.le⟩
      rw [D.wt_se, div_one] at h1 h2
      have hP_le : ‖toPair1CLM hS j‖ + ‖toPair2CLM hS j‖ ≤ P_max := by
        have h := Finset.single_le_sum (f := fun r : Fin (m + 1) => ‖toPair1CLM hS r.1‖ + ‖toPair2CLM hS r.1‖)
          (fun _ _ => add_nonneg (norm_nonneg _) (norm_nonneg _)) (Finset.mem_univ (⟨j, Nat.lt_succ_of_le hj⟩ : Fin (m + 1)))
        rw [hPmax_def]; linarith only [h]
      calc ‖vSol_L1 (pairLp j F).1 ⟨D.s_e, right_mem_Icc.2 hs0e.le⟩‖ +
            ‖vSol_L1 (pairLp j F).2 ⟨D.s_e, right_mem_Icc.2 hs0e.le⟩‖
          ≤ D.Q ^ C_pass * (‖toPair1CLM hS j‖ * IF) + D.Q ^ C_pass * (‖toPair2CLM hS j‖ * IF) :=
            add_le_add (h1.trans (mul_le_mul_of_nonneg_left (by simpa using hint_p true) (by positivity)))
              (h2.trans (mul_le_mul_of_nonneg_left (by simpa using hint_p false) (by positivity)))
        _ = D.Q ^ C_pass * (‖toPair1CLM hS j‖ + ‖toPair2CLM hS j‖) * IF := by ring
        _ ≤ D.Q ^ C_pass * P_max * IF := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hP_le (by positivity)) hIF_nn
    have hP_le_Q : 4 * P_max ≤ D.Q :=
      (by rw [hKbig_def]; linarith only [ht1, ht2, ht3, ht4, ht5, ht6, ht7, ht8, ht9, ht10, ht11, ht12, ht13] : 4 * P_max ≤ K_big).trans hKbig_le_Q'
    have hCmid_ge1 : C_raw + C_pass + 50 ≤ C_mid := le_max_left _ _
    have hCmid_ge2 : C_al_base + E_lift_f + 60 ≤ C_mid := le_max_right _ _
    refine ⟨hZ_mild_s0, ?_, ?_⟩
    · -- Weighted `H1D j` bound on ALL of `[D.s₀, D.s_e]`!
      intro s
      dsimp only [ZSol]
      split_ifs with hsup
      · obtain ⟨_, hγ_half, _, hfg_bd, _⟩ := hsup_align hsup
        have hγ_pos : 0 < γ := by linarith
        have hfg_Q : ‖frozenGrowCoord hS κ_f‖ ≤ D.Q ^ (28 : ℝ) :=
          hfg_bd.trans (rpow_le_rpow hLpos.le hL_le_Q (by norm_num))
        have hc_sum : |c1 j F α| + |c2 j F β| ≤ 2 * (|α| + |β|) + D.Q ^ (C_pass + 29) * IF := by
          have hc1_le : |c1 j F α| ≤ 2 * (|α| + ‖frozenGrowCoord hS κ_f‖ * ‖vSol_L1 (pairLp j F).2 ⟨D.s_e, right_mem_Icc.2 hs0e.le⟩‖) := by
            dsimp only [c1]; rw [abs_div, abs_of_pos hγ_pos]
            calc _ ≤ (|α| + |frozenGrowCoord hS κ_f (vSol_L1 (pairLp j F).2 ⟨D.s_e, right_mem_Icc.2 hs0e.le⟩)|) / (1 / 2) :=
                  div_le_div₀ (by positivity) (abs_sub _ _) (by norm_num) hγ_half
              _ ≤ 2 * (|α| + ‖frozenGrowCoord hS κ_f‖ * ‖vSol_L1 (pairLp j F).2 ⟨D.s_e, right_mem_Icc.2 hs0e.le⟩‖) := by
                  rw [div_div_eq_mul_div, div_one, mul_comm]; exact mul_le_mul_of_nonneg_left (add_le_add le_rfl ((frozenGrowCoord hS κ_f).le_opNorm _)) two_pos.le
          have hc2_le : |c2 j F β| ≤ 2 * (|β| + ‖frozenGrowCoord hS κ_f‖ * ‖vSol_L1 (pairLp j F).1 ⟨D.s_e, right_mem_Icc.2 hs0e.le⟩‖) := by
            dsimp only [c2]; rw [abs_div, abs_of_pos hγ_pos]
            calc _ ≤ (|β| + |frozenGrowCoord hS κ_f (vSol_L1 (pairLp j F).1 ⟨D.s_e, right_mem_Icc.2 hs0e.le⟩)|) / (1 / 2) :=
                  div_le_div₀ (by positivity) (abs_add_le _ _) (by norm_num) hγ_half
              _ ≤ 2 * (|β| + ‖frozenGrowCoord hS κ_f‖ * ‖vSol_L1 (pairLp j F).1 ⟨D.s_e, right_mem_Icc.2 hs0e.le⟩‖) := by
                  rw [div_div_eq_mul_div, div_one, mul_comm]; exact mul_le_mul_of_nonneg_left (add_le_add le_rfl ((frozenGrowCoord hS κ_f).le_opNorm _)) two_pos.le
          have hpair_term : 2 * ‖frozenGrowCoord hS κ_f‖ *
              (‖vSol_L1 (pairLp j F).1 ⟨D.s_e, right_mem_Icc.2 hs0e.le⟩‖ +
               ‖vSol_L1 (pairLp j F).2 ⟨D.s_e, right_mem_Icc.2 hs0e.le⟩‖) ≤ D.Q ^ (C_pass + 29) * IF := by
            calc _ ≤ 2 * D.Q ^ (28 : ℝ) * (D.Q ^ C_pass * P_max * IF) :=
                  mul_le_mul (mul_le_mul_of_nonneg_left hfg_Q two_pos.le) hse_vL1 (by positivity) (by positivity)
              _ = (2 * P_max) * (D.Q ^ (28 : ℝ) * D.Q ^ C_pass) * IF := by ring
              _ ≤ D.Q * D.Q ^ (C_pass + 28) * IF := by
                  rw [← rpow_add hQpos, add_comm (28 : ℝ) C_pass]
                  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith only [hP_le_Q, hPm_pos]) (by positivity)) hIF_nn
              _ = D.Q ^ (C_pass + 29) * IF := by
                  rw [mul_comm D.Q, ← rpow_add_one hQpos.ne']; congr 2; ring
          linarith only [hc1_le, hc2_le, hpair_term]
        have hZ2_bd : ‖Z_hom2 j hj s‖ / D.wt s ≤ D.Q ^ C_raw := by
          rw [(hZhom_all j hj).2.2.1 s]
          rw [rotPairCLM_norm]; exact (hZhom_all j hj).2.2.2.2.2 s
        have htri : ‖(Z_inh j hj F + c1 j F α • Z_hom1 j hj + c2 j F β • Z_hom2 j hj) s‖ / D.wt s ≤
            D.Q ^ C_raw * IF + (|c1 j F α| + |c2 j F β|) * D.Q ^ C_raw := by
          change ‖Z_inh j hj F s + c1 j F α • Z_hom1 j hj s + c2 j F β • Z_hom2 j hj s‖ / D.wt s ≤ _
          have h1 : ‖Z_inh j hj F s + c1 j F α • Z_hom1 j hj s + c2 j F β • Z_hom2 j hj s‖ ≤
              ‖Z_inh j hj F s‖ + |c1 j F α| * ‖Z_hom1 j hj s‖ + |c2 j F β| * ‖Z_hom2 j hj s‖ := by
            calc _ ≤ ‖Z_inh j hj F s + c1 j F α • Z_hom1 j hj s‖ + ‖c2 j F β • Z_hom2 j hj s‖ := norm_add_le _ _
              _ ≤ (‖Z_inh j hj F s‖ + ‖c1 j F α • Z_hom1 j hj s‖) + ‖c2 j F β • Z_hom2 j hj s‖ := add_le_add (norm_add_le _ _) le_rfl
              _ = _ := by rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
          calc _ ≤ ‖Z_inh j hj F s‖ / D.wt s + |c1 j F α| * (‖Z_hom1 j hj s‖ / D.wt s) +
                |c2 j F β| * (‖Z_hom2 j hj s‖ / D.wt s) := by
                have := div_le_div_of_nonneg_right h1 (D.wt_pos s).le
                rw [add_div, add_div, mul_div_assoc, mul_div_assoc] at this; exact this
            _ ≤ D.Q ^ C_raw * IF + |c1 j F α| * D.Q ^ C_raw + |c2 j F β| * D.Q ^ C_raw :=
                add_le_add (add_le_add ((hZinh_all j hj F M hFm hFb).2.2 s) (mul_le_mul_of_nonneg_left ((hZhom_all j hj).2.2.2.2.2 s) (abs_nonneg _)))
                  (mul_le_mul_of_nonneg_left hZ2_bd (abs_nonneg _))
            _ = D.Q ^ C_raw * IF + (|c1 j F α| + |c2 j F β|) * D.Q ^ C_raw := by ring
        have h2Q : 2 * D.Q ^ C_raw ≤ D.Q ^ C_mid := by
          have : 2 * D.Q ^ C_raw ≤ D.Q * D.Q ^ C_raw := mul_le_mul_of_nonneg_right hQ_ge2 (by positivity)
          exact this.trans (by
            rw [mul_comm D.Q, ← rpow_add_one hQpos.ne']
            exact rpow_le_rpow_of_exponent_le hQ1 (by linarith only [hCmid_ge1, hCpass_pos]))
        have hQ_IF : D.Q ^ C_raw + D.Q ^ (C_pass + 29) * D.Q ^ C_raw ≤ D.Q ^ C_mid := by
          rw [← rpow_add hQpos]
          have h1 : D.Q ^ C_raw ≤ D.Q ^ (C_pass + 29 + C_raw) := rpow_le_rpow_of_exponent_le hQ1 (by linarith only [hCpass_pos])
          have h2 : 2 * D.Q ^ (C_pass + 29 + C_raw) ≤ D.Q ^ C_mid := by
            calc 2 * D.Q ^ (C_pass + 29 + C_raw) ≤ D.Q * D.Q ^ (C_pass + 29 + C_raw) :=
                  mul_le_mul_of_nonneg_right hQ_ge2 (by positivity)
              _ = D.Q ^ (1 + (C_pass + 29 + C_raw)) := by
                  rw [mul_comm D.Q, ← rpow_add_one hQpos.ne', add_comm]
              _ ≤ D.Q ^ C_mid := rpow_le_rpow_of_exponent_le hQ1 (by linarith only [hCmid_ge1])
          linarith only [h1, h2]
        calc ‖(Z_inh j hj F + c1 j F α • Z_hom1 j hj + c2 j F β • Z_hom2 j hj) s‖ / D.wt s
            ≤ D.Q ^ C_raw * IF + (2 * (|α| + |β|) + D.Q ^ (C_pass + 29) * IF) * D.Q ^ C_raw :=
              htri.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hc_sum (by positivity)))
          _ = (2 * D.Q ^ C_raw) * (|α| + |β|) + (D.Q ^ C_raw + D.Q ^ (C_pass + 29) * D.Q ^ C_raw) * IF := by ring
          _ ≤ D.Q ^ C_mid * (|α| + |β|) + D.Q ^ C_mid * IF :=
              add_le_add (mul_le_mul_of_nonneg_right h2Q (by positivity)) (mul_le_mul_of_nonneg_right hQ_IF hIF_nn)
          _ = D.Q ^ C_mid * ((|α| + |β|) + IF) := by ring
      · rw [zero_add]
        exact ((hZinh_all j hj F M hFm hFb).2.2 s).trans (mul_le_mul_of_nonneg_right
          (rpow_le_rpow_of_exponent_le hQ1 (by linarith only [hCmid_ge1, hCpass_pos])) hIF_nn)
    · -- Exact frozen projection and sharp `H1D j` alignment at `D.s_e` when `D.h ≤ S.sigma κ_f 0`!
      intro hsup
      obtain ⟨_, hγ_half, hγ_err, hfg_bd, hhom_al⟩ := hsup_align hsup
      have hγ_pos : 0 < γ := by linarith only [hγ_half]
      have hγ_ne : γ ≠ 0 := hγ_pos.ne'
      have hZ_eq : ZSol j hj F α β = Z_inh j hj F + c1 j F α • Z_hom1 j hj + c2 j F β • Z_hom2 j hj := by
        dsimp only [ZSol]; rw [ite_eq_left hsup]
      have hse_mem : D.s_e ∈ I := right_mem_Icc.2 hs0e.le
      refine ⟨?_, ?_, ?_⟩
      · -- `frozenGrowCoord (toPair2 (ZSol s_e)) = α`
        rw [hZ_eq]
        change frozenGrowCoord hS κ_f (toPair2CLM hS j (Z_inh j hj F ⟨D.s_e, hse_mem⟩ +
          c1 j F α • Z_hom1 j hj ⟨D.s_e, hse_mem⟩ + c2 j F β • Z_hom2 j hj ⟨D.s_e, hse_mem⟩)) = α
        rw [map_add, map_add, map_smul, map_smul, map_add, map_add, map_smul, map_smul,
          ((hZinh_all j hj F M hFm hFb).2.1 ⟨D.s_e, hse_mem⟩).2, ((hZhom_all j hj).2.2.2.1 ⟨D.s_e, hse_mem⟩).1,
          ((hZhom_all j hj).2.2.2.2.1 ⟨D.s_e, hse_mem⟩).1, map_zero, smul_zero, add_zero, smul_eq_mul]
        dsimp only [c1]
        have hγ_eq : frozenGrowCoord hS κ_f (vSol_c (fun _ => 0) 1 D.s_e) = γ := rfl
        rw [hγ_eq]; field_simp [hγ_ne]; ring
      · -- `-frozenGrowCoord (toPair1 (ZSol s_e)) = β`
        rw [hZ_eq]
        change -frozenGrowCoord hS κ_f (toPair1CLM hS j (Z_inh j hj F ⟨D.s_e, hse_mem⟩ +
          c1 j F α • Z_hom1 j hj ⟨D.s_e, hse_mem⟩ + c2 j F β • Z_hom2 j hj ⟨D.s_e, hse_mem⟩)) = β
        rw [map_add, map_add, map_smul, map_smul, map_add, map_add, map_smul, map_smul,
          ((hZinh_all j hj F M hFm hFb).2.1 ⟨D.s_e, hse_mem⟩).1, ((hZhom_all j hj).2.2.2.1 ⟨D.s_e, hse_mem⟩).2,
          ((hZhom_all j hj).2.2.2.2.1 ⟨D.s_e, hse_mem⟩).2, map_zero, smul_zero, add_zero, map_neg, smul_eq_mul]
        dsimp only [c2]
        have hγ_eq : frozenGrowCoord hS κ_f (vSol_c (fun _ => 0) 1 D.s_e) = γ := rfl
        rw [hγ_eq]; field_simp [hγ_ne]; ring
      · -- Sharp `H1D j` alignment at `D.s_e`!
        intro W_re_f W_im_f hMre hMim hev_re hodd_re hev_im hodd_im
        obtain ⟨hZf1_norm, hhom1_err⟩ := hhom_al j hj W_re_f W_im_f hMre hMim hev_re hodd_re hev_im hodd_im
        set Z_f1 : H1D S.P.lo S.P.hi j × H1D S.P.lo S.P.hi j := (W_re_f, -W_im_f)
        set Z_f2 : H1D S.P.lo S.P.hi j × H1D S.P.lo S.P.hi j := rotPairCLM hS j Z_f1
        have hZ_target : (α • W_re_f - β • W_im_f, -(β • W_re_f + α • W_im_f)) = α • Z_f1 + β • Z_f2 := by
          apply Prod.ext <;> simp only [Z_f1, Z_f2, rotPairCLM_apply, Prod.fst_add, Prod.snd_add,
            Prod.smul_fst, Prod.smul_snd, smul_neg] <;> module
        rw [hZ_eq, hZ_target]
        set d1 : ℝ := -(frozenGrowCoord hS κ_f (vSol_L1 (pairLp j F).2 ⟨D.s_e, hse_mem⟩)) / γ
        set d2 : ℝ := (frozenGrowCoord hS κ_f (vSol_L1 (pairLp j F).1 ⟨D.s_e, hse_mem⟩)) / γ
        have hc1_sp : c1 j F α = α * γ⁻¹ + d1 := by dsimp [c1, d1]; ring
        have hc2_sp : c2 j F β = β * γ⁻¹ + d2 := by dsimp [c2, d2]; ring
        have hdecomp : (Z_inh j hj F ⟨D.s_e, hse_mem⟩ + c1 j F α • Z_hom1 j hj ⟨D.s_e, hse_mem⟩ +
              c2 j F β • Z_hom2 j hj ⟨D.s_e, hse_mem⟩) - (α • Z_f1 + β • Z_f2) =
            (Z_inh j hj F ⟨D.s_e, hse_mem⟩ + d1 • Z_hom1 j hj ⟨D.s_e, hse_mem⟩ + d2 • Z_hom2 j hj ⟨D.s_e, hse_mem⟩) +
            (α • (γ⁻¹ • Z_hom1 j hj ⟨D.s_e, hse_mem⟩ - Z_f1) + β • (γ⁻¹ • Z_hom2 j hj ⟨D.s_e, hse_mem⟩ - Z_f2)) := by
          rw [hc1_sp, hc2_sp, add_smul, add_smul, mul_smul, mul_smul, smul_sub, smul_sub]; abel
        change ‖(Z_inh j hj F ⟨D.s_e, hse_mem⟩ + c1 j F α • Z_hom1 j hj ⟨D.s_e, hse_mem⟩ +
              c2 j F β • Z_hom2 j hj ⟨D.s_e, hse_mem⟩) - (α • Z_f1 + β • Z_f2)‖ ≤ _
        rw [hdecomp]
        -- Bound Part 1 (forcing error): `≤ D.Q ^ C_mid * IF`
        have hpart1 : ‖Z_inh j hj F ⟨D.s_e, hse_mem⟩ + d1 • Z_hom1 j hj ⟨D.s_e, hse_mem⟩ +
            d2 • Z_hom2 j hj ⟨D.s_e, hse_mem⟩‖ ≤ D.Q ^ C_mid * IF := by
          have hfg_Q : ‖frozenGrowCoord hS κ_f‖ ≤ D.Q ^ (28 : ℝ) :=
            hfg_bd.trans (rpow_le_rpow hLpos.le hL_le_Q (by norm_num))
          have hd_sum : |d1| + |d2| ≤ D.Q ^ (C_pass + 29) * IF := by
            have hd1 : |d1| ≤ 2 * ‖frozenGrowCoord hS κ_f‖ * ‖vSol_L1 (pairLp j F).2 ⟨D.s_e, hse_mem⟩‖ := by
              dsimp only [d1]; rw [abs_div, abs_neg, abs_of_pos hγ_pos]
              calc _ ≤ |frozenGrowCoord hS κ_f (vSol_L1 (pairLp j F).2 ⟨D.s_e, hse_mem⟩)| / (1 / 2) :=
                    div_le_div₀ (abs_nonneg _) le_rfl (by norm_num) hγ_half
                _ = 2 * |frozenGrowCoord hS κ_f (vSol_L1 (pairLp j F).2 ⟨D.s_e, hse_mem⟩)| := by ring
                _ ≤ 2 * (‖frozenGrowCoord hS κ_f‖ * ‖vSol_L1 (pairLp j F).2 ⟨D.s_e, hse_mem⟩‖) :=
                    mul_le_mul_of_nonneg_left ((frozenGrowCoord hS κ_f).le_opNorm _) two_pos.le
                _ = _ := by ring
            have hd2 : |d2| ≤ 2 * ‖frozenGrowCoord hS κ_f‖ * ‖vSol_L1 (pairLp j F).1 ⟨D.s_e, hse_mem⟩‖ := by
              dsimp only [d2]; rw [abs_div, abs_of_pos hγ_pos]
              calc _ ≤ |frozenGrowCoord hS κ_f (vSol_L1 (pairLp j F).1 ⟨D.s_e, hse_mem⟩)| / (1 / 2) :=
                    div_le_div₀ (abs_nonneg _) le_rfl (by norm_num) hγ_half
                _ = 2 * |frozenGrowCoord hS κ_f (vSol_L1 (pairLp j F).1 ⟨D.s_e, hse_mem⟩)| := by ring
                _ ≤ 2 * (‖frozenGrowCoord hS κ_f‖ * ‖vSol_L1 (pairLp j F).1 ⟨D.s_e, hse_mem⟩‖) :=
                    mul_le_mul_of_nonneg_left ((frozenGrowCoord hS κ_f).le_opNorm _) two_pos.le
                _ = _ := by ring
            calc |d1| + |d2| ≤ 2 * ‖frozenGrowCoord hS κ_f‖ *
                  (‖vSol_L1 (pairLp j F).1 ⟨D.s_e, hse_mem⟩‖ + ‖vSol_L1 (pairLp j F).2 ⟨D.s_e, hse_mem⟩‖) := by linarith
              _ ≤ 2 * D.Q ^ (28 : ℝ) * (D.Q ^ C_pass * P_max * IF) :=
                  mul_le_mul (mul_le_mul_of_nonneg_left hfg_Q two_pos.le) hse_vL1 (by positivity) (by positivity)
              _ = (2 * P_max) * (D.Q ^ (28 : ℝ) * D.Q ^ C_pass) * IF := by ring
              _ ≤ D.Q * D.Q ^ (C_pass + 28) * IF := by
                  rw [← rpow_add hQpos, add_comm (28 : ℝ) C_pass]
                  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith only [hP_le_Q, hPm_pos]) (by positivity)) hIF_nn
              _ = D.Q ^ (C_pass + 29) * IF := by
                  rw [mul_comm D.Q, ← rpow_add_one hQpos.ne']; congr 2; ring
          have hinh_se := (hZinh_all j hj F M hFm hFb).2.2 ⟨D.s_e, hse_mem⟩
          have hhom1_se := (hZhom_all j hj).2.2.2.2.2 ⟨D.s_e, hse_mem⟩
          rw [D.wt_se, div_one] at hinh_se hhom1_se
          have hhom2_se : ‖Z_hom2 j hj ⟨D.s_e, hse_mem⟩‖ ≤ D.Q ^ C_raw := by
            rw [(hZhom_all j hj).2.2.1 ⟨D.s_e, hse_mem⟩]
            rw [rotPairCLM_norm]; exact hhom1_se
          have hQ_IF : D.Q ^ C_raw + D.Q ^ (C_pass + 29) * D.Q ^ C_raw ≤ D.Q ^ C_mid := by
            rw [← rpow_add hQpos]
            have h1 : D.Q ^ C_raw ≤ D.Q ^ (C_pass + 29 + C_raw) := rpow_le_rpow_of_exponent_le hQ1 (by linarith only [hCpass_pos])
            calc D.Q ^ C_raw + D.Q ^ (C_pass + 29 + C_raw) ≤ 2 * D.Q ^ (C_pass + 29 + C_raw) := by linarith only [h1]
              _ ≤ D.Q * D.Q ^ (C_pass + 29 + C_raw) := mul_le_mul_of_nonneg_right hQ_ge2 (by positivity)
              _ = D.Q ^ (1 + (C_pass + 29 + C_raw)) := by
                  rw [mul_comm D.Q, ← rpow_add_one hQpos.ne', add_comm]
              _ ≤ D.Q ^ C_mid := rpow_le_rpow_of_exponent_le hQ1 (by linarith only [hCmid_ge1])
          calc ‖Z_inh j hj F ⟨D.s_e, hse_mem⟩ + d1 • Z_hom1 j hj ⟨D.s_e, hse_mem⟩ + d2 • Z_hom2 j hj ⟨D.s_e, hse_mem⟩‖
              ≤ ‖Z_inh j hj F ⟨D.s_e, hse_mem⟩‖ + |d1| * ‖Z_hom1 j hj ⟨D.s_e, hse_mem⟩‖ + |d2| * ‖Z_hom2 j hj ⟨D.s_e, hse_mem⟩‖ := by
                calc _ ≤ ‖Z_inh j hj F ⟨D.s_e, hse_mem⟩ + d1 • Z_hom1 j hj ⟨D.s_e, hse_mem⟩‖ + ‖d2 • Z_hom2 j hj ⟨D.s_e, hse_mem⟩‖ := norm_add_le _ _
                  _ ≤ (‖Z_inh j hj F ⟨D.s_e, hse_mem⟩‖ + ‖d1 • Z_hom1 j hj ⟨D.s_e, hse_mem⟩‖) + ‖d2 • Z_hom2 j hj ⟨D.s_e, hse_mem⟩‖ :=
                      add_le_add (norm_add_le _ _) le_rfl
                  _ = _ := by rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
            _ ≤ D.Q ^ C_raw * IF + (|d1| + |d2|) * D.Q ^ C_raw := by
                have := mul_le_mul_of_nonneg_left hhom1_se (abs_nonneg d1)
                have := mul_le_mul_of_nonneg_left hhom2_se (abs_nonneg d2); linarith
            _ ≤ D.Q ^ C_raw * IF + (D.Q ^ (C_pass + 29) * IF) * D.Q ^ C_raw :=
                add_le_add le_rfl (mul_le_mul_of_nonneg_right hd_sum (by positivity))
            _ = (D.Q ^ C_raw + D.Q ^ (C_pass + 29) * D.Q ^ C_raw) * IF := by ring
            _ ≤ D.Q ^ C_mid * IF := mul_le_mul_of_nonneg_right hQ_IF hIF_nn
        -- Bound Part 2 (homogeneous alignment error): `≤ (D.L ^ C_mid / D.Q) * (|α| + |β|)`!
        have hcal_err : ‖γ⁻¹ • Z_hom1 j hj ⟨D.s_e, hse_mem⟩ - Z_f1‖ ≤ D.L ^ C_mid / D.Q := by
          have hsp : γ⁻¹ • Z_hom1 j hj ⟨D.s_e, hse_mem⟩ - Z_f1 =
              γ⁻¹ • (Z_hom1 j hj ⟨D.s_e, hse_mem⟩ - Z_f1) + (γ⁻¹ - 1) • Z_f1 := by rw [smul_sub, sub_smul, one_smul]; abel
          rw [hsp]
          refine (norm_add_le _ _).trans ?_
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hγ_pos)]
          have hinv_le : γ⁻¹ ≤ 2 := by rw [inv_le_comm₀ hγ_pos two_pos]; linarith
          have hinv_sub : |γ⁻¹ - 1| ≤ 2 * |γ - 1| := by
            have heq : γ⁻¹ - 1 = -(γ - 1) / γ := by field_simp [hγ_ne]; ring
            rw [heq, abs_div, abs_neg, abs_of_pos hγ_pos]
            calc |γ - 1| / γ ≤ |γ - 1| / (1 / 2) := div_le_div₀ (abs_nonneg _) le_rfl (by norm_num) hγ_half
              _ = 2 * |γ - 1| := by ring
          have h1 : γ⁻¹ * ‖Z_hom1 j hj ⟨D.s_e, hse_mem⟩ - Z_f1‖ ≤ 2 * (D.L ^ (C_al_base + E_lift_f + 10) / D.Q) :=
            mul_le_mul hinv_le hhom1_err (norm_nonneg _) two_pos.le
          have h2 : |γ⁻¹ - 1| * ‖Z_f1‖ ≤ 2 * (D.L ^ (C_pass + E_lift_f + 30) / D.Q) := by
            calc |γ⁻¹ - 1| * ‖Z_f1‖ ≤ (2 * (D.L ^ (C_pass + 30) / D.Q)) * D.L ^ E_lift_f :=
                  mul_le_mul (hinv_sub.trans (mul_le_mul_of_nonneg_left hγ_err two_pos.le)) hZf1_norm (norm_nonneg _) (by positivity)
              _ = 2 * ((D.L ^ (C_pass + 30) * D.L ^ E_lift_f) / D.Q) := by ring
              _ = 2 * (D.L ^ (C_pass + E_lift_f + 30) / D.Q) := by rw [← rpow_add hLpos]; congr 3; ring
          have hL_le : D.L ^ (C_pass + E_lift_f + 30) ≤ D.L ^ (C_al_base + E_lift_f + 10) :=
            rpow_le_rpow_of_exponent_le hL1 (by
              have h0m : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
              dsimp only [C_al_base, E_lift_f]; nlinarith only [hCfr, h0m])
          have h4L : 4 * D.L ^ (C_al_base + E_lift_f + 10) ≤ D.L ^ C_mid := by
            have h4le : (4 : ℝ) ≤ D.L ^ (2 : ℝ) := by
              have hL4 : (4 : ℝ) ≤ D.L := by
                have h2 : (2 : ℝ) ≤ exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
                have h4e : (4 : ℝ) ≤ exp 2 := by rw [show (2 : ℝ) = 1 + 1 by norm_num, exp_add]; nlinarith only [h2]
                exact h4e.trans hL_exp2
              calc (4 : ℝ) ≤ D.L := hL4
                _ = D.L ^ (1 : ℝ) := (rpow_one D.L).symm
                _ ≤ D.L ^ (2 : ℝ) := rpow_le_rpow_of_exponent_le hL1 (by norm_num)
            calc 4 * D.L ^ (C_al_base + E_lift_f + 10)
                ≤ D.L ^ (2 : ℝ) * D.L ^ (C_al_base + E_lift_f + 10) := mul_le_mul_of_nonneg_right h4le (by positivity)
              _ = D.L ^ (C_al_base + E_lift_f + 12) := by rw [← rpow_add hLpos]; congr 1; ring
              _ ≤ D.L ^ C_mid := rpow_le_rpow_of_exponent_le hL1 (by linarith only [hCmid_ge2])
          calc γ⁻¹ * ‖Z_hom1 j hj ⟨D.s_e, hse_mem⟩ - Z_f1‖ + |γ⁻¹ - 1| * ‖Z_f1‖
              ≤ 2 * (D.L ^ (C_al_base + E_lift_f + 10) / D.Q) + 2 * (D.L ^ (C_pass + E_lift_f + 30) / D.Q) := add_le_add h1 h2
            _ ≤ (4 * D.L ^ (C_al_base + E_lift_f + 10)) / D.Q := by
                have hdiv := div_le_div_of_nonneg_right hL_le hQpos.le
                have h4eq : 4 * D.L ^ (C_al_base + E_lift_f + 10) / D.Q =
                    2 * (D.L ^ (C_al_base + E_lift_f + 10) / D.Q) + 2 * (D.L ^ (C_al_base + E_lift_f + 10) / D.Q) := by ring
                rw [h4eq]; linarith only [hdiv]
            _ ≤ D.L ^ C_mid / D.Q := div_le_div_of_nonneg_right h4L hQpos.le
        have hcal_err2 : ‖γ⁻¹ • Z_hom2 j hj ⟨D.s_e, hse_mem⟩ - Z_f2‖ ≤ D.L ^ C_mid / D.Q := by
          have heq : γ⁻¹ • Z_hom2 j hj ⟨D.s_e, hse_mem⟩ - Z_f2 =
              rotPairCLM hS j (γ⁻¹ • Z_hom1 j hj ⟨D.s_e, hse_mem⟩ - Z_f1) := by
            dsimp only [Z_f2]; rw [map_sub, map_smul, (hZhom_all j hj).2.2.1 ⟨D.s_e, hse_mem⟩]
          rw [heq, rotPairCLM_norm]; exact hcal_err
        have hpart2 : ‖α • (γ⁻¹ • Z_hom1 j hj ⟨D.s_e, hse_mem⟩ - Z_f1) +
            β • (γ⁻¹ • Z_hom2 j hj ⟨D.s_e, hse_mem⟩ - Z_f2)‖ ≤ (D.L ^ C_mid / D.Q) * (|α| + |β|) := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
          calc |α| * ‖γ⁻¹ • Z_hom1 j hj ⟨D.s_e, hse_mem⟩ - Z_f1‖ + |β| * ‖γ⁻¹ • Z_hom2 j hj ⟨D.s_e, hse_mem⟩ - Z_f2‖
              ≤ |α| * (D.L ^ C_mid / D.Q) + |β| * (D.L ^ C_mid / D.Q) :=
                add_le_add (mul_le_mul_of_nonneg_left hcal_err (abs_nonneg _)) (mul_le_mul_of_nonneg_left hcal_err2 (abs_nonneg _))
            _ = (D.L ^ C_mid / D.Q) * (|α| + |β|) := by ring
        exact (norm_add_le _ _).trans (add_le_add hpart1 hpart2)

end SQG.PassageAux

