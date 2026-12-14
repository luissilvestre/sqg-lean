/-
Large-`λ` quadratic bounds and differences (`sqg.tex` §11.2, line 2176) and `OddGraph`
symmetry preservation for `graphVel`, `graphF`, `linF`, `transportCoeff`, and `quadQ`.

Key mathematical mechanism:
Under the horizontal rescaling `X = x / λ`, `Z̃(X, y) = Z(λ X, y)`, `f̃(X, y) = f(λ X, y)`,
`Φ̃(X, y) = Φ(λ X, y)`:
1. `transportCoeff(λ, B̂, Φ, Z, f)(x, y) = λ * transportCoeff(1, 0, Φ̃, Z̃, f̃)(x/λ, y) + (λ B̂) f(x, y)`.
2. `quadQ(λ, B̂, Φ, Z, f)(x, y) = quadQ(1, 0, Φ̃, Z̃, f̃)(x/λ, y)` (the `B̂` terms cancel identically!).
3. Choosing `K₀ = max 1 ⌈λ⌉` so `N' = K₀ (N / λ) ≥ 1`, `quadratic_bounds` and `quadratic_differences`
   at `Λ = 1`, `λ' = 1`, `B̂' = 0` apply directly, and `hmLeJ_rescale_up`/`hmLeJ_rescale_down` cancel
   `√K₀` identically, yielding `Q^{C_m}` bounds on the entire early interval `𝓘` (`λ ∈ [λ₀, Q^{3000}]`,
   `|B̂| ≤ Q^{2000}`).

Imports stay strictly upstream of `Sqg/Strip/Nonlinear.lean`. Zero local `sorry`s; only upstream
`SQG.{quadratic_bounds,quadratic_differences}` are invoked.
-/
import Sqg.Strip.NonlinClose.LinFEarly

set_option maxSynthPendingDepth 3

open Real Set MeasureTheory Filter
open scoped ContDiff Topology Classical

noncomputable section

namespace SQG.NonlinClose

open SQG SQG.Cyl SQG.PassageAux

/-! ### 1. Horizontal rescaling of `FieldCmLe`, `divΦ`, `graphF`, `linF`, `transportCoeff`, `quadQ` -/

/-- Horizontal rescaling of a globally `C^m`-bounded vector field `Φ : ℝ² → ℝ²`. -/
lemma fieldCmLe_scaleX {m : ℕ} {Φ : ℝ × ℝ → ℝ × ℝ} {B : ℝ} (c : ℝ)
    (hΦ : FieldCmLe m Φ B) :
    FieldCmLe m (fun p => Φ (c * p.1, p.2)) ((max 1 |c|) ^ m * B) := by
  let L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    (c • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hL_norm : ‖L‖ ≤ max 1 |c| := ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => by
    change max ‖c * v.1‖ ‖v.2‖ ≤ max 1 |c| * max ‖v.1‖ ‖v.2‖
    simp only [Real.norm_eq_abs, abs_mul]
    refine max_le ?_ ?_
    · exact (mul_le_mul_of_nonneg_left (le_max_left _ _) (abs_nonneg c)).trans
        (mul_le_mul_of_nonneg_right (le_max_right 1 |c|) (le_trans (abs_nonneg _) (le_max_left _ _)))
    · exact (le_max_right _ _).trans
        (le_mul_of_one_le_left (le_trans (abs_nonneg _) (le_max_right _ _)) (le_max_left 1 |c|))
  have hfun : (fun p => Φ (c * p.1, p.2)) = Φ ∘ ⇑L := rfl
  refine ⟨hΦ.1.comp L.contDiff, fun i hi z => ?_⟩
  rw [hfun]
  have hcomp := L.iteratedFDeriv_comp_right hΦ.1 (x := z) (i := i) (by exact_mod_cast hi)
  rw [hcomp]
  have hB_nn : 0 ≤ B := (norm_nonneg _).trans (hΦ.2 0 (Nat.zero_le _) (0, 0))
  calc ‖(iteratedFDeriv ℝ i Φ (L z)).compContinuousLinearMap fun _ => L‖
      ≤ ‖iteratedFDeriv ℝ i Φ (L z)‖ * ∏ _l : Fin i, ‖L‖ :=
        ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
    _ ≤ B * (max 1 |c|) ^ i := by
        simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        exact mul_le_mul (hΦ.2 i hi (L z)) (pow_le_pow_left₀ (norm_nonneg L) hL_norm i)
          (pow_nonneg (norm_nonneg L) i) hB_nn
    _ = (max 1 |c|) ^ i * B := mul_comm _ _
    _ ≤ (max 1 |c|) ^ m * B :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (le_max_left 1 |c|) hi) hB_nn

lemma divΦ_scaleX {lam : ℝ} {Φ : ℝ × ℝ → ℝ × ℝ} (hΦ : Differentiable ℝ Φ) (p : ℝ × ℝ) :
    divΦ 1 (fun q => Φ (lam * q.1, q.2)) p = divΦ lam Φ (lam * p.1, p.2) := by
  let L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    (lam • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hcomp : HasFDerivAt (fun q => Φ (lam * q.1, q.2)) ((fderiv ℝ Φ (lam * p.1, p.2)).comp L) p :=
    (hΦ (lam * p.1, p.2)).hasFDerivAt.comp p L.hasFDerivAt
  dsimp only [divΦ]
  rw [hcomp.fderiv, one_mul]
  have h1 : L (1, 0) = lam • ((1 : ℝ), (0 : ℝ)) := by ext <;> simp [L]
  have h2 : L (0, 1) = ((0 : ℝ), (1 : ℝ)) := by ext <;> simp [L]
  simp only [ContinuousLinearMap.comp_apply, h1, h2, map_smul, Prod.smul_fst, smul_eq_mul]

/-- Differentiability of `x ↦ graphAZ ϱ k P 1 0 Φ Z (x, y)` on `y ∈ P.E` for small `C^{m+2}` `Z`
and `C^{m+2}` `Φ`. -/
lemma graphAZ_diff_x_one (ϱ : GevreyBump) {P : Profile} (hP : P.IsStrip) (m : ℕ) (hm : 7 ≤ m) :
    ∃ ε₀ d₀ : ℝ, 0 < ε₀ ∧ 0 < d₀ ∧ ∀ (N : ℝ) (k : Option ℝ) (Φ : ℝ × ℝ → ℝ × ℝ) (Z : ℝ × ℝ → ℝ),
      1 ≤ N → KindOK d₀ k → PerX N Z → CmLe P (m + 2) Z ε₀ → ContDiff ℝ (1 : ℕ) Φ →
      ∀ a : ℝ × ℝ, a.2 ∈ P.E →
        DifferentiableAt ℝ (fun x => graphAZ ϱ k P 1 0 Φ Z (x, a.2)) a.1 := by
  obtain ⟨Csv, εsv, dsv, hεsv, hSV⟩ := kernel_smoothV ϱ P hP m hm 1 zero_lt_one
  obtain ⟨Cfl, dfl, _, hdfl, hFlat⟩ := SQG.RefClose.flatVel_diff_CmLe2 ϱ hP (m + 1) (by omega)
  refine ⟨εsv, max dsv dfl, hεsv, lt_of_lt_of_le hdfl (le_max_right _ _),
    fun N k Φ Z hN hk hZ_per hZ_cm hΦ_cd a haE => ?_⟩
  have hsv := (hSV N k hN (by cases k <;> [trivial; exact (le_max_left _ _).trans hk]) Z εsv hZ_per le_rfl hZ_cm).1
  have hT1_cd1 : ContDiffOn ℝ (1 : ℕ) (fun q => (graphVel ϱ k P 1 Z q - graphVel ϱ k P 1 (fun _ => 0) q).1) (univ ×ˢ P.E) :=
    hsv.1.of_le (show ((1 : ℕ) : WithTop ℕ∞) ≤ ((m + 1 : ℕ) : WithTop ℕ∞) from by exact_mod_cast (by omega : 1 ≤ m + 1))
  have hT2_cd1 : ContDiffOn ℝ (1 : ℕ) (fun q => (graphVel ϱ k P 1 (fun _ => 0) q).1 - stripU P q.2) (univ ×ˢ P.E) := by
    cases k with
    | none =>
      have h0 : ∀ q ∈ (univ : Set ℝ) ×ˢ P.E, (graphVel ϱ none P 1 (fun _ => 0) q).1 - stripU P q.2 = 0 := fun q _ => by
        have hth : physScalar P 1 (fun _ => 0) = fun v => P.b v.2 := by
          ext v; dsimp only [physScalar]; simpa only [one_mul] using graphScalar_flat P hP (v.1, v.2)
        dsimp only [graphVel, selfVel, fullVel]
        rw [hth, add_zero, (fullVel_flat ϱ P hP _).limUnder_eq, sub_self]
      exact contDiffOn_const.congr h0
    | some d =>
      have hd_fl : dfl ≤ d := (le_max_right _ _).trans hk
      have hfl := (hFlat d 1 hd_fl zero_lt_one).1
      have hnone : ∀ q : ℝ × ℝ, (graphVel ϱ none P 1 (fun _ => 0) q).1 = stripU P q.2 := fun q => by
        have hth : physScalar P 1 (fun _ => 0) = fun v => P.b v.2 := by
          ext v; dsimp only [physScalar]; simpa only [one_mul] using graphScalar_flat P hP (v.1, v.2)
        dsimp only [graphVel, selfVel, fullVel]
        rw [hth, add_zero, (fullVel_flat ϱ P hP _).limUnder_eq]
      exact (hfl.1.of_le (show ((1 : ℕ) : WithTop ℕ∞) ≤ ((m + 1 : ℕ) : WithTop ℕ∞) from by
        exact_mod_cast (by omega : 1 ≤ m + 1))).congr fun q _ => by simp [hnone q]
  have hZ_cd1 : ContDiffOn ℝ (1 : ℕ) Z (univ ×ˢ P.E) :=
    hZ_cm.1.of_le (show ((1 : ℕ) : WithTop ℕ∞) ≤ ((m + 2 : ℕ) : WithTop ℕ∞) from by exact_mod_cast (by omega : 1 ≤ m + 2))
  have hΦ1_cd1 : ContDiffOn ℝ (1 : ℕ) (fun q => (Φ (q.1, q.2 + Z q)).1) (univ ×ˢ P.E) :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).contDiff.comp hΦ_cd).comp_contDiffOn
      (contDiffOn_fst.prodMk (contDiffOn_snd.add hZ_cd1))
  have hsum_cd1 : ContDiffOn ℝ (1 : ℕ)
      (fun q => ((graphVel ϱ k P 1 Z q - graphVel ϱ k P 1 (fun _ => 0) q).1 +
        ((graphVel ϱ k P 1 (fun _ => 0) q).1 - stripU P q.2)) + (Φ (q.1, q.2 + Z q)).1)
      (univ ×ˢ P.E) :=
    (hT1_cd1.add hT2_cd1).add hΦ1_cd1
  have hslice : ContDiffOn ℝ (1 : ℕ) (fun x : ℝ => graphAZ ϱ k P 1 0 Φ Z (x, a.2) - stripU P a.2) univ := by
    have hcomp := hsum_cd1.comp ((contDiff_id.prodMk contDiff_const).contDiffOn (s := univ)) fun x _ => ⟨trivial, haE⟩
    exact hcomp.congr fun x _ => by dsimp only [graphAZ, graphA, graphVel, Function.comp_def, id_eq, Prod.fst_sub]; ring
  have hd : DifferentiableAt ℝ (fun x : ℝ => graphAZ ϱ k P 1 0 Φ Z (x, a.2) - stripU P a.2) a.1 :=
    (hslice.differentiableOn (by simp)).differentiableAt Filter.univ_mem
  simpa only [sub_add_cancel] using hd.add_const (stripU P a.2)

/-- Exact rescaling & `B̂`-splitting identity for `transportCoeff` (no differentiability needed!). -/
lemma transportCoeff_scaleX_zeroB (ϱ : GevreyBump) (k : Option ℝ) (P : Profile)
    {lam : ℝ} (hlam : lam ≠ 0) (Bhat : ℝ) (Φ : ℝ × ℝ → ℝ × ℝ) (Z f : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    transportCoeff ϱ k P lam Bhat Φ Z f q =
      lam * transportCoeff ϱ k P 1 0 (fun p => Φ (lam * p.1, p.2))
          (fun p => Z (lam * p.1, p.2)) (fun p => f (lam * p.1, p.2)) (q.1 / lam, q.2) +
        (lam * Bhat) * f q := by
  dsimp only [transportCoeff, graphAZ, graphA]
  have h1 := graphVel_scaleX ϱ k P hlam (fun a => Z a + f a) q
  have h2 := graphVel_scaleX ϱ k P hlam Z q
  dsimp only [graphVel] at h1 h2
  rw [h1, h2]
  have hl : lam * (q.1 / lam) = q.1 := mul_div_cancel₀ q.1 hlam
  simp only [hl, div_one, zero_mul, add_zero]
  ring

/-- Exact rescaling & `B̂`-cancellation identity for `quadQ`: the shear `B̂` cancels identically! -/
lemma quadQ_scaleX_indep_B (ϱ : GevreyBump) (k : Option ℝ) {P : Profile} (hP : P.IsStrip)
    {N lam : ℝ} (hN : 0 < N) (hlam : 0 < lam) (Bhat : ℝ) (Φ : ℝ × ℝ → ℝ × ℝ) (Z f : ℝ × ℝ → ℝ)
    (hΦ_d : Differentiable ℝ Φ)
    (hZt_eps : CmLe P 2 (fun p => Z (lam * p.1, p.2)) (stripExtSmallEps hP))
    (hAZ0_d : ∀ a : ℝ × ℝ, a.2 ∈ P.E →
      DifferentiableAt ℝ (fun x => graphAZ ϱ k P 1 0 (fun p => Φ (lam * p.1, p.2))
        (fun p => Z (lam * p.1, p.2)) (x, a.2)) a.1)
    (hZ_cd1 : ContDiffOn ℝ (1 : ℕ) Z (univ ×ˢ P.E))
    (hf_per : PerX N f) (hf_cd1 : ContDiffOn ℝ (1 : ℕ) f (univ ×ˢ P.E))
    {q : ℝ × ℝ} (hqE : q.2 ∈ P.E) :
    quadQ ϱ k P lam Bhat Φ Z f q =
      quadQ ϱ k P 1 0 (fun p => Φ (lam * p.1, p.2))
        (fun p => Z (lam * p.1, p.2)) (fun p => f (lam * p.1, p.2)) (q.1 / lam, q.2) := by
  let Φt : ℝ × ℝ → ℝ × ℝ := fun p => Φ (lam * p.1, p.2)
  let Zt : ℝ × ℝ → ℝ := fun p => Z (lam * p.1, p.2)
  let ft : ℝ × ℝ → ℝ := fun p => f (lam * p.1, p.2)
  let X : ℝ := q.1 / lam
  have hX : lam * X = q.1 := mul_div_cancel₀ q.1 hlam.ne'
  -- Step 1: Differentiability in `x` of `Z`, `f`, `Zt`, `ft`, `graphAZ_0` at `q` / `(X, q.2)`!
  have hZ_dx : DifferentiableAt ℝ (fun x => Z (x, q.2)) q.1 :=
    ((hZ_cd1.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun _ _ => ⟨trivial, hqE⟩).differentiableOn
      (by simp)).differentiableAt Filter.univ_mem
  have hf_dx : DifferentiableAt ℝ (fun x => f (x, q.2)) q.1 :=
    ((hf_cd1.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun _ _ => ⟨trivial, hqE⟩).differentiableOn
      (by simp)).differentiableAt Filter.univ_mem
  have hZt_dx : DifferentiableAt ℝ (fun x => Zt (x, q.2)) X := by
    have hZ_dx' : DifferentiableAt ℝ (fun x => Z (x, q.2)) (lam * X) := hX.symm ▸ hZ_dx
    exact hZ_dx'.comp X (differentiableAt_id.const_mul lam)
  have hft_dx : DifferentiableAt ℝ (fun x => ft (x, q.2)) X := by
    have hf_dx' : DifferentiableAt ℝ (fun x => f (x, q.2)) (lam * X) := hX.symm ▸ hf_dx
    exact hf_dx'.comp X (differentiableAt_id.const_mul lam)
  -- Step 2: Rescaling of horizontal derivatives `lam * deriv g q.1 = deriv (g (lam * ·)) X`!
  have hderiv_sc : ∀ g : ℝ → ℝ, lam * deriv g q.1 = deriv (fun t => g (lam * t)) X := fun g => by
    rw [deriv_comp_mul_left lam g X, hX, smul_eq_mul]
  have hZ_sc : lam * deriv (fun x => Z (x, q.2)) q.1 = deriv (fun x => Zt (x, q.2)) X :=
    hderiv_sc (fun x => Z (x, q.2))
  have hf_sc : lam * deriv (fun x => f (x, q.2)) q.1 = deriv (fun x => ft (x, q.2)) X :=
    hderiv_sc (fun x => f (x, q.2))
  have hZf_sc : lam * deriv (fun x => Z (x, q.2) + f (x, q.2)) q.1 =
      deriv (fun x => Zt (x, q.2) + ft (x, q.2)) X :=
    hderiv_sc (fun x => Z (x, q.2) + f (x, q.2))
  -- Step 3: Rescaling of `graphAZ`, `graphC`, `dxT`, `divΦ`!
  have hAZ_eq : ∀ x : ℝ, graphAZ ϱ k P lam Bhat Φ Z (lam * x, q.2) =
      graphAZ ϱ k P 1 0 Φt Zt (x, q.2) + Bhat * (q.2 + Zt (x, q.2)) := fun x => by
    dsimp only [graphAZ, graphA]
    have hgv := graphVel_scaleX ϱ k P hlam.ne' Z (lam * x, q.2)
    dsimp only [graphVel] at hgv
    rw [hgv]
    have hx : lam * x / lam = x := mul_div_cancel_left₀ x hlam.ne'
    simp only [hx, div_one, zero_mul, add_zero, Φt, Zt]; ring
  have hAZ_Zf_eq : graphAZ ϱ k P lam Bhat Φ (fun a => Z a + f a) q =
      graphAZ ϱ k P 1 0 Φt (fun a => Zt a + ft a) (X, q.2) + Bhat * (q.2 + Zt (X, q.2) + ft (X, q.2)) := by
    dsimp only [graphAZ, graphA]
    have hgv := graphVel_scaleX ϱ k P hlam.ne' (fun a => Z a + f a) q
    dsimp only [graphVel] at hgv
    rw [hgv]
    simp only [X, hX, div_one, zero_mul, add_zero, Φt, Zt, ft]; ring
  have hC_Z_eq : graphC lam Φ (selfVel ϱ k (physScalar P lam Z)) Z q =
      graphC 1 Φt (selfVel ϱ k (physScalar P 1 Zt)) Zt (X, q.2) := by
    dsimp only [graphC]
    have hgv := graphVel_scaleX ϱ k P hlam.ne' Z q
    dsimp only [graphVel] at hgv; rw [hgv]
    simp only [X, hX, div_one, Φt, Zt]
  have hC_Zf_eq : graphC lam Φ (selfVel ϱ k (physScalar P lam (fun a => Z a + f a))) (fun a => Z a + f a) q =
      graphC 1 Φt (selfVel ϱ k (physScalar P 1 (fun a => Zt a + ft a))) (fun a => Zt a + ft a) (X, q.2) := by
    dsimp only [graphC]
    have hgv := graphVel_scaleX ϱ k P hlam.ne' (fun a => Z a + f a) q
    dsimp only [graphVel] at hgv; rw [hgv]
    simp only [X, hX, div_one, Φt, Zt, ft]
  have hdxT_eq : lam * dxT ϱ k lam P Z (fun p => P.p p.2 * f p) q =
      dxT ϱ k 1 P Zt (fun p => P.p p.2 * ft p) (X, q.2) := by
    have hpf_per : PerX N (fun p => P.p p.2 * f p) := fun p => by dsimp only; rw [hf_per p]
    have hpf_cd1 : ContDiffOn ℝ (1 : ℕ) (fun p => P.p p.2 * f p) (univ ×ˢ P.E) :=
      ((profile_p_smooth hP).of_le (by simp) |>.comp contDiff_snd).contDiffOn.mul hf_cd1
    exact ((dxT_props_of_c1 ϱ hP hN hlam hZt_eps).1 hpf_per hpf_cd1 hqE).2.2 k
  have hdiv_eq : divΦ lam Φ (q.1, q.2 + Z q) = divΦ 1 Φt (X, q.2 + Zt (X, q.2)) := by
    have h1 := divΦ_scaleX (lam := lam) hΦ_d (X, q.2 + Zt (X, q.2))
    dsimp only [Φt, Zt] at h1 ⊢
    rw [hX] at h1 ⊢
    exact h1.symm
  -- Step 4: Split `lam * deriv (graphAZ * f) q.1` into `Bhat = 0` part + `Bhat` part!
  have hlin_deriv : lam * deriv (fun x => graphAZ ϱ k P lam Bhat Φ Z (x, q.2) * f (x, q.2)) q.1 =
      deriv (fun x => graphAZ ϱ k P 1 0 Φt Zt (x, q.2) * ft (x, q.2)) X +
      Bhat * (deriv (fun x => Zt (x, q.2)) X * ft (X, q.2) +
        (q.2 + Zt (X, q.2)) * deriv (fun x => ft (x, q.2)) X) := by
    rw [hderiv_sc (fun x => graphAZ ϱ k P lam Bhat Φ Z (x, q.2) * f (x, q.2))]
    have hfun : (fun t => graphAZ ϱ k P lam Bhat Φ Z (lam * t, q.2) * f (lam * t, q.2)) =
        fun t => graphAZ ϱ k P 1 0 Φt Zt (t, q.2) * ft (t, q.2) +
          Bhat * ((q.2 + Zt (t, q.2)) * ft (t, q.2)) := funext fun t => by
      rw [hAZ_eq t]; dsimp only [ft]; ring
    rw [hfun]
    have hd1 : DifferentiableAt ℝ (fun t => graphAZ ϱ k P 1 0 Φt Zt (t, q.2) * ft (t, q.2)) X :=
      (hAZ0_d (X, q.2) hqE).mul hft_dx
    have hd2 : HasDerivAt (fun t => Bhat * ((q.2 + Zt (t, q.2)) * ft (t, q.2)))
        (Bhat * (deriv (fun t => Zt (t, q.2)) X * ft (X, q.2) +
          (q.2 + Zt (X, q.2)) * deriv (fun t => ft (t, q.2)) X)) X := by
      have ha : HasDerivAt (fun t => q.2 + Zt (t, q.2)) (deriv (fun t => Zt (t, q.2)) X) X := by
        simpa only [zero_add] using (hasDerivAt_const X q.2).fun_add hZt_dx.hasDerivAt
      exact (ha.fun_mul hft_dx.hasDerivAt).const_mul Bhat
    rw [deriv_fun_add hd1 hd2.differentiableAt, hd2.deriv]
  -- Step 5: Plug all rescaled pieces into `quadQ` — the `Bhat` terms cancel identically by `ring`!
  have hAZ_Z_q : graphAZ ϱ k P lam Bhat Φ Z q =
      graphAZ ϱ k P 1 0 Φt Zt (X, q.2) + Bhat * (q.2 + Zt (X, q.2)) := by
    have := hAZ_eq X; rwa [hX] at this
  have hZf_d : deriv (fun x => Zt (x, q.2) + ft (x, q.2)) X =
      deriv (fun x => Zt (x, q.2)) X + deriv (fun x => ft (x, q.2)) X :=
    deriv_fun_add hZt_dx hft_dx
  unfold quadQ graphF graphRHS linF transportCoeff
  change (graphC lam Φ (selfVel ϱ k (physScalar P lam (fun a => Z a + f a))) (fun a => Z a + f a) q -
      lam * graphAZ ϱ k P lam Bhat Φ (fun a => Z a + f a) q * deriv (fun x => Z (x, q.2) + f (x, q.2)) q.1) -
    (graphC lam Φ (selfVel ϱ k (physScalar P lam Z)) Z q -
      lam * graphAZ ϱ k P lam Bhat Φ Z q * deriv (fun x => Z (x, q.2)) q.1) -
    (-(lam * deriv (fun x => graphAZ ϱ k P lam Bhat Φ Z (x, q.2) * f (x, q.2)) q.1) +
      lam * dxT ϱ k lam P Z (fun p => P.p p.2 * f p) q + divΦ lam Φ (q.1, q.2 + Z q) * f q) +
    lam * (graphAZ ϱ k P lam Bhat Φ (fun a => Z a + f a) q - graphAZ ϱ k P lam Bhat Φ Z q) *
      deriv (fun x => f (x, q.2)) q.1 =
    (graphC 1 Φt (selfVel ϱ k (physScalar P 1 (fun a => Zt a + ft a))) (fun a => Zt a + ft a) (X, q.2) -
      1 * graphAZ ϱ k P 1 0 Φt (fun a => Zt a + ft a) (X, q.2) * deriv (fun x => Zt (x, q.2) + ft (x, q.2)) X) -
    (graphC 1 Φt (selfVel ϱ k (physScalar P 1 Zt)) Zt (X, q.2) -
      1 * graphAZ ϱ k P 1 0 Φt Zt (X, q.2) * deriv (fun x => Zt (x, q.2)) X) -
    (-(1 * deriv (fun x => graphAZ ϱ k P 1 0 Φt Zt (x, q.2) * ft (x, q.2)) X) +
      1 * dxT ϱ k 1 P Zt (fun p => P.p p.2 * ft p) (X, q.2) +
      divΦ 1 Φt (X, q.2 + Zt (X, q.2)) * ft (X, q.2)) +
    1 * (graphAZ ϱ k P 1 0 Φt (fun a => Zt a + ft a) (X, q.2) - graphAZ ϱ k P 1 0 Φt Zt (X, q.2)) *
      deriv (fun x => ft (x, q.2)) X
  have hf_q : f q = ft (X, q.2) := by dsimp only [ft]; rw [hX]
  have h1 : lam * graphAZ ϱ k P lam Bhat Φ (fun a => Z a + f a) q * deriv (fun x => Z (x, q.2) + f (x, q.2)) q.1 =
      graphAZ ϱ k P lam Bhat Φ (fun a => Z a + f a) q * (lam * deriv (fun x => Z (x, q.2) + f (x, q.2)) q.1) := by ring
  have h2 : lam * graphAZ ϱ k P lam Bhat Φ Z q * deriv (fun x => Z (x, q.2)) q.1 =
      graphAZ ϱ k P lam Bhat Φ Z q * (lam * deriv (fun x => Z (x, q.2)) q.1) := by ring
  have h3 : lam * (graphAZ ϱ k P lam Bhat Φ (fun a => Z a + f a) q - graphAZ ϱ k P lam Bhat Φ Z q) *
      deriv (fun x => f (x, q.2)) q.1 =
      (graphAZ ϱ k P lam Bhat Φ (fun a => Z a + f a) q - graphAZ ϱ k P lam Bhat Φ Z q) *
        (lam * deriv (fun x => f (x, q.2)) q.1) := by ring
  rw [h1, h2, h3, hZf_sc, hZ_sc, hf_sc, hC_Zf_eq, hC_Z_eq, hAZ_Zf_eq, hAZ_Z_q, hlin_deriv,
    hdxT_eq, hdiv_eq, hf_q, hZf_d]
  ring

/-! ### 2. Large-`λ` quadratic bounds and differences (`sqg.tex` line 2176) -/

/-- Helper: `r_i * s_i ≤ (max lam lam⁻¹) ^ m` and `s_i ≤ √K₀ * max (lam^i / √lam) (1 / √lam)`. -/
private lemma rescale_sr_product {lam : ℝ} (hlam : 0 < lam) {K₀ : ℕ} (hK₀ : 1 ≤ K₀) {i m : ℕ}
    (hi : i ≤ m) :
    ((√(K₀ : ℝ))⁻¹ * max (√lam) (√lam / lam ^ i)) * (√(K₀ : ℝ) * max (lam ^ i / √lam) (1 / √lam)) ≤
      (max lam lam⁻¹) ^ m := by
  have hK₀_pos : (0 : ℝ) < (K₀ : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hK₀)
  have hsqrtK : (√(K₀ : ℝ))⁻¹ * √(K₀ : ℝ) = 1 := inv_mul_cancel₀ (Real.sqrt_pos.2 hK₀_pos).ne'
  have hprod_eq :
      ((√(K₀ : ℝ))⁻¹ * max (√lam) (√lam / lam ^ i)) * (√(K₀ : ℝ) * max (lam ^ i / √lam) (1 / √lam)) =
        max (√lam) (√lam / lam ^ i) * max (lam ^ i / √lam) (1 / √lam) := by
    calc _ = ((√(K₀ : ℝ))⁻¹ * √(K₀ : ℝ)) * (max (√lam) (√lam / lam ^ i) * max (lam ^ i / √lam) (1 / √lam)) := by ring
      _ = _ := by rw [hsqrtK, one_mul]
  rw [hprod_eq]
  have hge1 : 1 ≤ max lam lam⁻¹ := by
    rcases le_total lam 1 with hle | hge
    · exact (one_le_inv₀ hlam |>.2 hle).trans (le_max_right _ _)
    · exact hge.trans (le_max_left _ _)
  refine le_trans ?_ (pow_le_pow_right₀ hge1 hi)
  rcases le_total lam 1 with hle | hge
  · have hpow1 : lam ^ i ≤ 1 := pow_le_one₀ hlam.le hle
    have hmax1 : max (√lam) (√lam / lam ^ i) = √lam / lam ^ i :=
      max_eq_right (le_div_iff₀ (pow_pos hlam i) |>.2 (by nlinarith [Real.sqrt_nonneg lam]))
    have hmax2 : max (lam ^ i / √lam) (1 / √lam) = 1 / √lam :=
      max_eq_right (div_le_div_of_nonneg_right hpow1 (Real.sqrt_nonneg lam))
    rw [hmax1, hmax2]
    have heq : √lam / lam ^ i * (1 / √lam) = lam⁻¹ ^ i := by
      rw [inv_pow]; field_simp [(Real.sqrt_pos.2 hlam).ne', (pow_pos hlam i).ne']
    rw [heq]; exact pow_le_pow_left₀ (by positivity) (le_max_right lam lam⁻¹) i
  · have hpow1 : 1 ≤ lam ^ i := one_le_pow₀ hge
    have hmax1 : max (√lam) (√lam / lam ^ i) = √lam :=
      max_eq_left (div_le_self (Real.sqrt_nonneg lam) hpow1)
    have hmax2 : max (lam ^ i / √lam) (1 / √lam) = lam ^ i / √lam :=
      max_eq_left (div_le_div_of_nonneg_right hpow1 (Real.sqrt_nonneg lam))
    rw [hmax1, hmax2]
    have heq : √lam * (lam ^ i / √lam) = lam ^ i := by field_simp [(Real.sqrt_pos.2 hlam).ne']
    rw [heq]; exact pow_le_pow_left₀ hlam.le (le_max_left lam lam⁻¹) i

private lemma transportCoeff_perX (ϱ : GevreyBump) (k : Option ℝ) (P : Profile)
    {M : ℝ} {Φ : ℝ × ℝ → ℝ × ℝ} {Z f : ℝ × ℝ → ℝ}
    (hΦ : PerX M Φ) (hZ : PerX M Z) (hf : PerX M f) :
    PerX M (transportCoeff ϱ k P 1 0 Φ Z f) := fun p => by
  have hZf : PerX M (fun a => Z a + f a) := fun r => by dsimp only; rw [hZ r, hf r]
  have hgv1 := graphVel_perX ϱ k P M (lam := 1) hZf p
  have hgv2 := graphVel_perX ϱ k P M (lam := 1) hZ p
  dsimp only [graphVel] at hgv1 hgv2
  dsimp only [transportCoeff, graphAZ, graphA]
  rw [hgv1, hgv2, hZ p, hf p, hΦ (p.1, p.2 + (Z p + f p)), hΦ (p.1, p.2 + Z p)]

private lemma quadQ_perX (ϱ : GevreyBump) (k : Option ℝ) (P : Profile)
    {M : ℝ} {Φ : ℝ × ℝ → ℝ × ℝ} {Z f : ℝ × ℝ → ℝ}
    (hΦ_d : Differentiable ℝ Φ) (hΦ : PerX M Φ) (hZ : PerX M Z) (hf : PerX M f) :
    PerX M (quadQ ϱ k P 1 0 Φ Z f) := fun p => by
  have hZf : PerX M (fun a => Z a + f a) := fun r => by dsimp only; rw [hZ r, hf r]
  have hdx_per : ∀ (h : ℝ × ℝ → ℝ), PerX M h →
      deriv (fun x => h (x, p.2)) (p.1 + 2 * π * M) = deriv (fun x => h (x, p.2)) p.1 := fun h hh => by
    have hcomp := deriv_comp_add_const (fun x => h (x, p.2)) (2 * π * M) p.1
    have hfn : (fun x => h (x + 2 * π * M, p.2)) = fun x => h (x, p.2) := funext fun x => hh (x, p.2)
    rw [hfn] at hcomp; exact hcomp.symm
  have hAZ : PerX M (graphAZ ϱ k P 1 0 Φ Z) := fun r => by
    dsimp only [graphAZ, graphA]
    have hgv := graphVel_perX ϱ k P M (lam := 1) hZ r
    dsimp only [graphVel] at hgv
    rw [hgv, hZ r, hΦ (r.1, r.2 + Z r)]
  have hAZf : PerX M (graphAZ ϱ k P 1 0 Φ (fun a => Z a + f a)) := fun r => by
    dsimp only [graphAZ, graphA]
    have hgv := graphVel_perX ϱ k P M (lam := 1) hZf r
    dsimp only [graphVel] at hgv
    rw [hgv, hZ r, hf r, hΦ (r.1, r.2 + (Z r + f r))]
  have hAZ_f : PerX M (fun r => graphAZ ϱ k P 1 0 Φ Z r * f r) := fun r => by
    dsimp only; rw [hAZ r, hf r]
  have hdiv : divΦ 1 Φ (p.1 + 2 * π * M, p.2 + Z (p.1 + 2 * π * M, p.2)) = divΦ 1 Φ (p.1, p.2 + Z p) := by
    rw [hZ p]; dsimp only [divΦ]
    have hshift : Φ ∘ (fun r : ℝ × ℝ => (r.1 + 2 * π * M, r.2)) = Φ := funext fun r => hΦ r
    have hd1 := (hΦ_d (p.1 + 2 * π * M, p.2 + Z p)).hasFDerivAt.comp (p.1, p.2 + Z p)
      (((hasFDerivAt_fst (𝕜 := ℝ)).add_const (2 * π * M)).prodMk (hasFDerivAt_snd (𝕜 := ℝ)))
    have hL : (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ) = ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
      ext <;> simp
    rw [hL, ContinuousLinearMap.comp_id, hshift] at hd1; rw [← hd1.fderiv]
  have hpf : PerX M (fun r => P.p r.2 * f r) := fun r => by dsimp only; rw [hf r]
  have hgv1 := graphVel_perX ϱ k P M (lam := 1) hZf p
  have hgv2 := graphVel_perX ϱ k P M (lam := 1) hZ p
  dsimp only [graphVel] at hgv1 hgv2
  unfold quadQ graphF graphRHS graphC linF transportCoeff
  change ((selfVel ϱ k (physScalar P 1 (fun a => Z a + f a)) _).2 + (Φ _).2 -
      1 * graphAZ ϱ k P 1 0 Φ (fun a => Z a + f a) _ * deriv _ _) -
    ((selfVel ϱ k (physScalar P 1 Z) _).2 + (Φ _).2 -
      1 * graphAZ ϱ k P 1 0 Φ Z _ * deriv _ _) -
    (-(1 * deriv (fun x => graphAZ ϱ k P 1 0 Φ Z (x, p.2) * f (x, p.2)) _) +
      1 * dxT ϱ k 1 P Z (fun r => P.p r.2 * f r) _ + divΦ 1 Φ _ * f _) +
    1 * (graphAZ ϱ k P 1 0 Φ (fun a => Z a + f a) _ - graphAZ ϱ k P 1 0 Φ Z _) * deriv _ _ = _
  rw [hgv1, hgv2, hAZf p, hAZ p, hdx_per _ hZf, hdx_per _ hZ, hdx_per _ hAZ_f,
    hdx_per _ hf, dxT_perX ϱ k 1 M P hZ hpf p, hdiv, hf p, hZ p]
  dsimp only
  rw [hZ p, hf p, hΦ (p.1, p.2 + (Z p + f p)), hΦ (p.1, p.2 + Z p)]
  rfl

/-- **Large-`λ` quadratic bounds and differences (`sqg.tex` line 2176):**
For `λ ∈ [lam₀, Q^{3000}]`, `|B̂| ≤ Q^{2000}`, `Z, Φ` small in `C^{m+2}` at `Q^{-Pq}`, and
`f, g` in `H^m` with norm `≤ η ≤ Q^{-Pq}`, both `transportCoeff` and `quadQ` satisfy `Q^{Cq}`
bounds and `H^{m-1}` difference bounds uniformly in `N ≥ 1`. -/
theorem quadratic_large_lam (ϱ : GevreyBump) {P : Profile} (hP : P.IsStrip) (m : ℕ) (hm : 8 ≤ m)
    (lam₀ : ℝ) (hlam₀ : 0 < lam₀) :
    ∃ Pq Cq d₀ : ℝ, 0 < d₀ ∧
      ∀ (Q : ℝ) (N : ℕ) (lam Bhat : ℝ) (k : Option ℝ) (Φ : ℝ × ℝ → ℝ × ℝ) (Z : ℝ × ℝ → ℝ),
        2 ≤ Q → 1 ≤ N → lam₀ ≤ lam → lam ≤ Q ^ (3000 : ℝ) → |Bhat| ≤ Q ^ (2000 : ℝ) →
        KindOK d₀ k → PerX N Φ → FieldCmLe (m + 2) Φ (Q ^ (-Pq)) →
        PerX N Z → CmLe P (m + 2) Z (Q ^ (-Pq)) →
        (∀ (f : ℝ × ℝ → ℝ) (η : ℝ), 0 ≤ η → η ≤ Q ^ (-Pq) → HmGraph N P m f η →
          HmLe N P m (transportCoeff ϱ k P lam Bhat Φ Z f) (Q ^ Cq * η) ∧
          HmLe N P m (quadQ ϱ k P lam Bhat Φ Z f) (Q ^ Cq * η ^ 2)) ∧
        (∀ (f g : ℝ × ℝ → ℝ) (η ζ : ℝ), 0 ≤ η → η ≤ Q ^ (-Pq) → 0 ≤ ζ →
          HmGraph N P m f η → HmGraph N P m g η → HmLe N P (m - 1) (fun q => f q - g q) ζ →
          HmLe N P (m - 1) (fun q => transportCoeff ϱ k P lam Bhat Φ Z f q -
            transportCoeff ϱ k P lam Bhat Φ Z g q) (Q ^ Cq * ζ) ∧
          HmLe N P (m - 1) (fun q => quadQ ϱ k P lam Bhat Φ Z f q -
            quadQ ϱ k P lam Bhat Φ Z g q) (Q ^ Cq * η * ζ)) := by
  obtain ⟨Cqb, εqb, dqb, hεqb, hQB⟩ := quadratic_bounds ϱ P hP m (by omega) 1 le_rfl
  obtain ⟨Cqd, εqd, dqd, hεqd, hQD⟩ := quadratic_differences ϱ P hP m hm 1 le_rfl
  obtain ⟨εaz, daz, hεaz, hdaz, hAZd⟩ := graphAZ_diff_x_one ϱ hP m (by omega)
  let M_lam : ℝ := max 1 lam₀⁻¹
  have hMlam_ge1 : 1 ≤ M_lam := le_max_left _ _
  let ε_req : ℝ := min 1 (min (stripExtSmallEps hP) (min εaz (min εqb εqd)))
  have hε_req_pos : 0 < ε_req :=
    lt_min zero_lt_one (lt_min (stripExtSmallEps_pos hP) (lt_min hεaz (lt_min hεqb hεqd)))
  let d₀ : ℝ := max 1 (max daz (max dqb dqd))
  have hd₀_pos : 0 < d₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let K_const : ℝ := max (max (max |Cqb| |Cqd|) 1) (max (1 / ε_req) (M_lam ^ (m + 2))) * (2 * M_lam ^ (m + 2)) + 2
  have hK_pos : 0 < K_const := by positivity
  obtain ⟨M0, hM0_nat⟩ := exists_nat_gt K_const
  have hK_le_pow : K_const ≤ (2 : ℝ) ^ M0 :=
    (hM0_nat.trans (by exact_mod_cast Nat.lt_two_pow_self)).le
  let E_scale : ℝ := 3000 * ((m : ℝ) + 4)
  let Pq : ℝ := E_scale + (M0 : ℝ) + 2
  let Cq : ℝ := 3000 * (2 * (m : ℝ) + 5) + 2 * (M0 : ℝ) + 2
  refine ⟨Pq, Cq, d₀, hd₀_pos, fun Q N lam Bhat k Φ Z hQ hN hlam_lo hlam_hi hBhat hk hΦ_per hΦ_cm hZ_per hZ_cm => ?_⟩
  have hQ_pos : 0 < Q := by linarith
  have hQ1 : 1 ≤ Q := by linarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hlam_pos : 0 < lam := lt_of_lt_of_le hlam₀ hlam_lo
  have hK_le_Q : K_const ≤ Q ^ (M0 : ℝ) := by
    rw [Real.rpow_natCast]
    exact hK_le_pow.trans (pow_le_pow_left₀ (by norm_num) hQ M0)
  have hmax_lam : max 1 lam ≤ Q ^ (3000 : ℝ) := max_le (Real.one_le_rpow hQ1 (by norm_num)) hlam_hi
  have hlaminv_le : lam⁻¹ ≤ M_lam := (inv_anti₀ hlam₀ hlam_lo).trans (le_max_right _ _)
  have hmax_both : max lam lam⁻¹ ≤ M_lam * Q ^ (3000 : ℝ) :=
    max_le (hlam_hi.trans (le_mul_of_one_le_left (by positivity) hMlam_ge1))
      (hlaminv_le.trans (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hQ1 (by norm_num))))
  -- Choose `K₀ = max 1 ⌈lam⌉` so `N' = K₀ * (N / lam) ≥ 1`, and `√K₀ ≤ 2 * Q ^ 1500`!
  let K₀ : ℕ := max 1 (Nat.ceil lam)
  have hK₀ : 1 ≤ K₀ := le_max_left _ _
  have hK₀_pos : (0 : ℝ) < (K₀ : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hK₀)
  have hK₀_ge_lam : lam ≤ (K₀ : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 (Nat.ceil lam))
  have hK₀_le : (K₀ : ℝ) ≤ 2 * Q ^ (3000 : ℝ) := by
    have hQ3000 : 1 ≤ Q ^ (3000 : ℝ) := Real.one_le_rpow hQ1 (by norm_num)
    have hceil : (Nat.ceil lam : ℝ) < lam + 1 := Nat.ceil_lt_add_one hlam_pos.le
    rcases le_total 1 (Nat.ceil lam) with h | h
    · rw [show K₀ = Nat.ceil lam from max_eq_right h]; linarith
    · rw [show K₀ = 1 from max_eq_left h]; push_cast; linarith
  have hsqrtK_le : √(K₀ : ℝ) ≤ 2 * Q ^ (1500 : ℝ) := by
    have hsq : (K₀ : ℝ) ≤ (2 * Q ^ (1500 : ℝ)) ^ 2 := by
      have h1 : (2 * Q ^ (1500 : ℝ)) ^ 2 = 4 * Q ^ (3000 : ℝ) := by
        rw [mul_pow, ← Real.rpow_natCast (Q ^ (1500 : ℝ)) 2, ← Real.rpow_mul hQ_pos.le]
        norm_num
      rw [h1]; linarith [Real.rpow_pos_of_pos hQ_pos (3000 : ℝ)]
    have := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (by positivity)] at this
  set N' : ℝ := (K₀ : ℝ) * ((N : ℝ) / lam)
  have hN'_ge1 : 1 ≤ N' := by
    dsimp only [N']
    have h1 : lam * (1 / lam) ≤ (K₀ : ℝ) * ((N : ℝ) / lam) :=
      mul_le_mul hK₀_ge_lam (div_le_div_of_nonneg_right hN1 hlam_pos.le) (by positivity) hK₀_pos.le
    rwa [mul_one_div_cancel hlam_pos.ne'] at h1
  let Φt : ℝ × ℝ → ℝ × ℝ := fun p => Φ (lam * p.1, p.2)
  let Zt : ℝ × ℝ → ℝ := fun p => Z (lam * p.1, p.2)
  have hper_scale : ∀ {α : Type} {h : ℝ × ℝ → α}, PerX N h → PerX N' (fun p => h (lam * p.1, p.2)) :=
    fun {_ h} hh p => by
      dsimp only [N']
      have harg : lam * (p.1 + 2 * π * ((K₀ : ℝ) * ((N : ℝ) / lam))) =
          lam * p.1 + ((K₀ : ℤ) : ℝ) * (2 * π * (N : ℝ)) := by push_cast; field_simp [hlam_pos.ne']
      rw [harg]
      exact (show Function.Periodic (fun t => h (t, p.2)) (2 * π * (N : ℝ)) from fun t => hh (t, p.2)).int_mul K₀ (lam * p.1)
  have hΦt_per : PerX N' Φt := hper_scale hΦ_per
  have hZt_per : PerX N' Zt := hper_scale hZ_per
  -- Bound `Q ^ E_scale * Q ^ (-Pq) ≤ ε_req`!
  have hQ_Es_Pq : Q ^ E_scale * Q ^ (-Pq) ≤ ε_req := by
    have h1 : 1 / ε_req ≤ K_const := by
      have ha : 1 / ε_req ≤ max (1 / ε_req) (M_lam ^ (m + 2)) := le_max_left _ _
      have hb : max (1 / ε_req) (M_lam ^ (m + 2)) ≤ max (max (max |Cqb| |Cqd|) 1) (max (1 / ε_req) (M_lam ^ (m + 2))) :=
        le_max_right _ _
      have hc : 1 ≤ 2 * M_lam ^ (m + 2) := by
        have : 1 ≤ M_lam ^ (m + 2) := one_le_pow₀ hMlam_ge1
        linarith
      have hd : 0 ≤ max (max (max |Cqb| |Cqd|) 1) (max (1 / ε_req) (M_lam ^ (m + 2))) :=
        le_trans zero_le_one ((le_max_right _ _).trans (le_max_left _ _))
      have he : max (max (max |Cqb| |Cqd|) 1) (max (1 / ε_req) (M_lam ^ (m + 2))) ≤
          max (max (max |Cqb| |Cqd|) 1) (max (1 / ε_req) (M_lam ^ (m + 2))) * (2 * M_lam ^ (m + 2)) :=
        le_mul_of_one_le_right hd hc
      dsimp only [K_const]; linarith
    have h2 : K_const * (Q ^ E_scale * Q ^ (-Pq)) ≤ 1 := by
      calc K_const * (Q ^ E_scale * Q ^ (-Pq))
          ≤ Q ^ (M0 : ℝ) * (Q ^ E_scale * Q ^ (-Pq)) :=
            mul_le_mul_of_nonneg_right hK_le_Q (by positivity)
        _ = Q ^ ((M0 : ℝ) + E_scale + -Pq) := by
            rw [← mul_assoc, ← Real.rpow_add hQ_pos, ← Real.rpow_add hQ_pos]
        _ ≤ Q ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le hQ1 (by dsimp only [Pq]; linarith)
        _ = 1 := Real.rpow_zero _
    have h3 : (1 / ε_req) * (Q ^ E_scale * Q ^ (-Pq)) ≤ 1 :=
      (mul_le_mul_of_nonneg_right h1 (by positivity)).trans h2
    rwa [one_div, inv_mul_le_iff₀ hε_req_pos, mul_one] at h3
  have hQ_m2_le : (max 1 lam) ^ (m + 2) ≤ Q ^ E_scale := by
    calc (max 1 lam) ^ (m + 2)
        ≤ (Q ^ (3000 : ℝ)) ^ (m + 2) := pow_le_pow_left₀ (by positivity) hmax_lam (m + 2)
      _ = Q ^ (3000 * ((m : ℝ) + 2)) := by
          rw [← Real.rpow_natCast (Q ^ (3000 : ℝ)) (m + 2), ← Real.rpow_mul hQ_pos.le]; push_cast; ring_nf
      _ ≤ Q ^ E_scale := Real.rpow_le_rpow_of_exponent_le hQ1 (by dsimp only [E_scale]; linarith)
  have hΦt_cm : FieldCmLe (m + 2) Φt 1 := by
    have h1 := fieldCmLe_scaleX lam hΦ_cm
    rw [abs_of_pos hlam_pos] at h1
    refine ⟨h1.1, fun i hi z => (h1.2 i hi z).trans ?_⟩
    calc (max 1 lam) ^ (m + 2) * Q ^ (-Pq) ≤ Q ^ E_scale * Q ^ (-Pq) :=
          mul_le_mul_of_nonneg_right hQ_m2_le (by positivity)
      _ ≤ ε_req := hQ_Es_Pq
      _ ≤ 1 := min_le_left _ _
  have hZt_cm_req : CmLe P (m + 2) Zt ε_req := by
    have h1 := cmLe_scaleX hP (c := lam) hZ_cm
    rw [abs_of_pos hlam_pos] at h1
    refine cmLe_mono_C ?_ h1
    exact (mul_le_mul_of_nonneg_right hQ_m2_le (by positivity)).trans hQ_Es_Pq
  have hRef_qb : RefOK P m 1 εqb N' 1 0 Φt Zt :=
    ⟨by norm_num, le_rfl, by simp, hΦt_cm, hΦt_per, hZt_per,
      cmLe_mono_C ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))) hZt_cm_req⟩
  have hRef_qd : RefOK P m 1 εqd N' 1 0 Φt Zt :=
    ⟨by norm_num, le_rfl, by simp, hΦt_cm, hΦt_per, hZt_per,
      cmLe_mono_C ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))) hZt_cm_req⟩
  have hAZ0_d : ∀ a : ℝ × ℝ, a.2 ∈ P.E → DifferentiableAt ℝ (fun x => graphAZ ϱ k P 1 0 Φt Zt (x, a.2)) a.1 :=
    hAZd N' k Φt Zt hN'_ge1 (by cases k <;> [trivial; exact ((le_max_left _ _).trans (le_max_right _ _)).trans hk])
      hZt_per (cmLe_mono_C ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))) hZt_cm_req)
      (hΦt_cm.1.of_le (show ((1 : ℕ) : WithTop ℕ∞) ≤ ((m + 2 : ℕ) : WithTop ℕ∞) from by exact_mod_cast (by omega : 1 ≤ m + 2)))
  have hΦ_d : Differentiable ℝ Φ :=
    (hΦ_cm.1.of_le (show ((1 : ℕ) : WithTop ℕ∞) ≤ ((m + 2 : ℕ) : WithTop ℕ∞) from by exact_mod_cast (by omega : 1 ≤ m + 2))).differentiable (by simp)
  have hZ_cd1 : ContDiffOn ℝ (1 : ℕ) Z (univ ×ˢ P.E) :=
    hZ_cm.1.of_le (show ((1 : ℕ) : WithTop ℕ∞) ≤ ((m + 2 : ℕ) : WithTop ℕ∞) from by exact_mod_cast (by omega : 1 ≤ m + 2))
  have hZt_eps : CmLe P 2 Zt (stripExtSmallEps hP) :=
    cmLe_mono_C ((min_le_right _ _).trans (min_le_left _ _)) (cmLe_mono_order (by omega) hZt_cm_req)
  -- Rescaling factor bound `s_m = √K₀ * max (lam^m / √lam) (1 / √lam) ≤ 2 * M_lam * Q ^ (3000 * (m + 1))`!
  set s_m : ℝ := √(K₀ : ℝ) * max (lam ^ m / √lam) (1 / √lam)
  set r_m : ℝ := (√(K₀ : ℝ))⁻¹ * max (√lam) (√lam / lam ^ m)
  have hsm_nn : 0 ≤ s_m := mul_nonneg (Real.sqrt_nonneg _) (le_trans (by positivity) (le_max_right _ _))
  have hrm_nn : 0 ≤ r_m := mul_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)) (le_trans (Real.sqrt_nonneg _) (le_max_left _ _))
  have hsm_le : s_m ≤ 2 * M_lam * Q ^ (3000 * ((m : ℝ) + 1)) := by
    have hinv_sqrt : 1 / √lam ≤ M_lam := by
      have h1 : lam⁻¹ ≤ M_lam := hlaminv_le
      rcases le_total lam 1 with hle | hge
      · have hsq : √lam ≥ lam := by
          have : lam ^ 2 ≤ lam := by nlinarith
          have := Real.sqrt_le_sqrt this
          rwa [Real.sqrt_sq hlam_pos.le] at this
        calc 1 / √lam ≤ 1 / lam := div_le_div_of_nonneg_left zero_le_one hlam_pos hsq
          _ = lam⁻¹ := one_div lam
          _ ≤ M_lam := h1
      · have hge1 : 1 ≤ √lam := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hge
        exact (div_le_one_of_le₀ hge1 (Real.sqrt_nonneg _)).trans hMlam_ge1
    have hlam_m_le : lam ^ m / √lam ≤ M_lam * Q ^ (3000 * (m : ℝ)) := by
      have h1 : lam ^ m ≤ Q ^ (3000 * (m : ℝ)) := by
        calc lam ^ m ≤ (Q ^ (3000 : ℝ)) ^ m := pow_le_pow_left₀ hlam_pos.le hlam_hi m
          _ = Q ^ (3000 * (m : ℝ)) := by
              rw [← Real.rpow_natCast (Q ^ (3000 : ℝ)) m, ← Real.rpow_mul hQ_pos.le]
      rw [div_eq_mul_inv, show lam ^ m * (√lam)⁻¹ = (1 / √lam) * lam ^ m by ring]
      exact mul_le_mul hinv_sqrt h1 (pow_nonneg hlam_pos.le m) (by positivity)
    have hmax_le : max (lam ^ m / √lam) (1 / √lam) ≤ M_lam * Q ^ (3000 * (m : ℝ)) :=
      max_le hlam_m_le (hinv_sqrt.trans (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hQ1 (by positivity))))
    calc s_m ≤ (2 * Q ^ (1500 : ℝ)) * (M_lam * Q ^ (3000 * (m : ℝ))) :=
          mul_le_mul hsqrtK_le hmax_le (le_trans (by positivity) (le_max_right _ _)) (by positivity)
      _ = 2 * M_lam * (Q ^ (1500 : ℝ) * Q ^ (3000 * (m : ℝ))) := by ring
      _ ≤ 2 * M_lam * Q ^ (3000 * ((m : ℝ) + 1)) := by
          rw [← Real.rpow_add hQ_pos]
          exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hQ1 (by linarith)) (by positivity)
  have hsm_le_Es : s_m * Q ^ (-Pq) ≤ ε_req := by
    have h2M_le : 2 * M_lam ≤ 2 * M_lam ^ (m + 2) := by
      have : M_lam ≤ M_lam ^ (m + 2) := le_self_pow₀ hMlam_ge1 (by omega)
      linarith
    have hK_prod : 2 * M_lam * (1 / ε_req) ≤ K_const := by
      have ha : 1 / ε_req ≤ max (max (max |Cqb| |Cqd|) 1) (max (1 / ε_req) (M_lam ^ (m + 2))) :=
        (le_max_left _ _).trans (le_max_right _ _)
      have hb : 2 * M_lam * (1 / ε_req) ≤
          max (max (max |Cqb| |Cqd|) 1) (max (1 / ε_req) (M_lam ^ (m + 2))) * (2 * M_lam ^ (m + 2)) := by
        rw [mul_comm (2 * M_lam)]
        exact mul_le_mul ha h2M_le (by positivity) (le_trans zero_le_one ((le_max_right _ _).trans (le_max_left _ _)))
      dsimp only [K_const]; linarith
    have h1 : (1 / ε_req) * (s_m * Q ^ (-Pq)) ≤ 1 := by
      calc (1 / ε_req) * (s_m * Q ^ (-Pq))
          ≤ (1 / ε_req) * (2 * M_lam * Q ^ (3000 * ((m : ℝ) + 1)) * Q ^ (-Pq)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsm_le (by positivity)) (by positivity)
        _ = (2 * M_lam * (1 / ε_req)) * (Q ^ (3000 * ((m : ℝ) + 1)) * Q ^ (-Pq)) := by ring
        _ ≤ K_const * (Q ^ E_scale * Q ^ (-Pq)) :=
            mul_le_mul hK_prod (mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow_of_exponent_le hQ1 (by dsimp only [E_scale]; linarith)) (by positivity))
              (by positivity) hK_pos.le
        _ ≤ Q ^ (M0 : ℝ) * (Q ^ E_scale * Q ^ (-Pq)) := mul_le_mul_of_nonneg_right hK_le_Q (by positivity)
        _ = Q ^ ((M0 : ℝ) + E_scale + -Pq) := by
            rw [← mul_assoc, ← Real.rpow_add hQ_pos, ← Real.rpow_add hQ_pos]
        _ ≤ Q ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le hQ1 (by dsimp only [Pq]; linarith)
        _ = 1 := Real.rpow_zero _
    rwa [one_div, inv_mul_le_iff₀ hε_req_pos, mul_one] at h1
  -- Helper constant bounds for `Cq`:
  have hCqb_M_le : max |Cqb| |Cqd| * M_lam ^ m ≤ Q ^ (M0 : ℝ) := by
    have h1 : max |Cqb| |Cqd| * M_lam ^ m ≤ K_const := by
      have ha : max |Cqb| |Cqd| ≤ max (max (max |Cqb| |Cqd|) 1) (max (1 / ε_req) (M_lam ^ (m + 2))) :=
        (le_max_left _ _).trans (le_max_left _ _)
      have hb : M_lam ^ m ≤ 2 * M_lam ^ (m + 2) := by
        have : M_lam ^ m ≤ M_lam ^ (m + 2) := pow_le_pow_right₀ hMlam_ge1 (by omega)
        linarith [pow_nonneg (le_trans zero_le_one hMlam_ge1) m]
      have hc := mul_le_mul ha hb (by positivity) (le_trans zero_le_one ((le_max_right _ _).trans (le_max_left _ _)))
      dsimp only [K_const]; linarith
    exact h1.trans hK_le_Q
  have h2M_Q_le : 2 * M_lam ≤ Q ^ (M0 : ℝ) := by
    have h1 : 2 * M_lam ≤ K_const := by
      have ha : (1 : ℝ) ≤ max (max (max |Cqb| |Cqd|) 1) (max (1 / ε_req) (M_lam ^ (m + 2))) :=
        (le_max_right _ _).trans (le_max_left _ _)
      have hb : 2 * M_lam ≤ 2 * M_lam ^ (m + 2) := by
        have : M_lam ≤ M_lam ^ (m + 2) := le_self_pow₀ hMlam_ge1 (by omega)
        linarith
      have hc := mul_le_mul ha hb (by positivity) (le_trans zero_le_one ha)
      rw [one_mul] at hc
      dsimp only [K_const]; linarith
    exact h1.trans hK_le_Q
  have hmax_pow : (max lam lam⁻¹) ^ m ≤ M_lam ^ m * Q ^ (3000 * (m : ℝ)) := by
    calc (max lam lam⁻¹) ^ m
        ≤ (M_lam * Q ^ (3000 : ℝ)) ^ m := pow_le_pow_left₀ (le_trans hlam_pos.le (le_max_left _ _)) hmax_both m
      _ = M_lam ^ m * (Q ^ (3000 : ℝ)) ^ m := mul_pow _ _ _
      _ = M_lam ^ m * Q ^ (3000 * (m : ℝ)) := by
          rw [← Real.rpow_natCast (Q ^ (3000 : ℝ)) m, ← Real.rpow_mul hQ_pos.le]
  have hΦt_d : Differentiable ℝ Φt :=
    (hΦt_cm.1.of_le (show ((1 : ℕ) : WithTop ℕ∞) ≤ ((m + 2 : ℕ) : WithTop ℕ∞) from by
      exact_mod_cast (by omega : 1 ≤ m + 2))).differentiable (by simp)
  have hper_b : ∀ {α : Type} {h : ℝ × ℝ → α}, PerX N h → PerX ((N : ℝ) / lam) (fun r => h (lam * r.1, r.2)) :=
    fun {_ h} hh r => by
      dsimp only
      rw [show lam * (r.1 + 2 * π * ((N : ℝ) / lam)) = lam * r.1 + 2 * π * (N : ℝ) by field_simp [hlam_pos.ne']]
      exact hh (lam * r.1, r.2)
  -- Now prove both parts!
  constructor
  · -- Part 1: `transportCoeff` and `quadQ` bounds at order `m`!
    intro f η hη0 hη_le hf
    let ft : ℝ × ℝ → ℝ := fun p => f (lam * p.1, p.2)
    have hft_per : PerX N' ft := hper_scale hf.per
    have hft_cd1 : ContDiffOn ℝ (1 : ℕ) ft (univ ×ˢ P.E) :=
      hf.c1.comp ((contDiff_const.mul contDiff_fst).prodMk contDiff_snd).contDiffOn fun _ hp => ⟨trivial, hp.2⟩
    have hft_hm : HmLe N' P m ft (s_m * η) := hmLeJ_rescale_up hP hN_pos hlam_pos hK₀ hf.per hf.bound
    have hft_graph : HmGraph N' P m ft (s_m * η) := ⟨hft_per, hft_cd1, hft_hm⟩
    have hsmη_le : s_m * η ≤ εqb :=
      ((mul_le_mul_of_nonneg_left hη_le hsm_nn).trans hsm_le_Es).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
    have hqb := hQB N' 1 0 k Φt Zt ft (s_m * η) hN'_ge1
      (by cases k <;> [trivial; exact ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hk])
      hRef_qb (mul_nonneg hsm_nn hη0) hsmη_le hft_graph
    have htc_per : PerX ((N : ℝ) / lam) (transportCoeff ϱ k P 1 0 Φt Zt ft) :=
      transportCoeff_perX ϱ k P (hper_b hΦ_per) (hper_b hZ_per) (hper_b hf.per)
    have hq_per : PerX ((N : ℝ) / lam) (quadQ ϱ k P 1 0 Φt Zt ft) :=
      quadQ_perX ϱ k P hΦt_d (hper_b hΦ_per) (hper_b hZ_per) (hper_b hf.per)
    constructor
    · -- `transportCoeff` bound!
      have h1 := hmLeJ_rescale_down hP hN_pos hlam_pos hK₀ htc_per (hmLe_abs hqb.1)
      have h2 := Nonlinear.HmLe_smul lam h1
      have h3 := Nonlinear.HmLe_smul (lam * Bhat) hf.bound
      have hadd := Nonlinear.HmLe_add (by positivity) (by positivity) h2 h3
      have hcongr : HmLe N P m (transportCoeff ϱ k P lam Bhat Φ Z f)
          (|lam| * (r_m * |Cqb * (s_m * η)|) + |lam * Bhat| * η) :=
        Nonlinear.HmLe_congr_E (fun q _ => (transportCoeff_scaleX_zeroB ϱ k P hlam_pos.ne' Bhat Φ Z f q).symm) hadd
      refine Nonlinear.HmLe_mono_C (by positivity) ?_ hcongr
      simp only [abs_mul, abs_of_pos hlam_pos, abs_of_nonneg hsm_nn, abs_of_nonneg hη0]
      have hsr := rescale_sr_product hlam_pos hK₀ (le_rfl : m ≤ m)
      have hterm1 : lam * (r_m * (|Cqb| * (s_m * η))) ≤ Q ^ (3000 * ((m : ℝ) + 1) + (M0 : ℝ)) * η := by
        calc lam * (r_m * (|Cqb| * (s_m * η)))
            = lam * |Cqb| * (r_m * s_m) * η := by ring
          _ ≤ Q ^ (3000 : ℝ) * max |Cqb| |Cqd| * (max lam lam⁻¹) ^ m * η := by
              have ha : lam * |Cqb| ≤ Q ^ (3000 : ℝ) * max |Cqb| |Cqd| :=
                mul_le_mul hlam_hi (le_max_left _ _) (abs_nonneg _) (by positivity)
              have hb : lam * |Cqb| * (r_m * s_m) ≤ Q ^ (3000 : ℝ) * max |Cqb| |Cqd| * (max lam lam⁻¹) ^ m :=
                mul_le_mul ha hsr (mul_nonneg hrm_nn hsm_nn) (by positivity)
              exact mul_le_mul_of_nonneg_right hb hη0
          _ ≤ Q ^ (3000 : ℝ) * max |Cqb| |Cqd| * (M_lam ^ m * Q ^ (3000 * (m : ℝ))) * η := by
              have hnn : 0 ≤ Q ^ (3000 : ℝ) * max |Cqb| |Cqd| := by positivity
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmax_pow hnn) hη0
          _ = (max |Cqb| |Cqd| * M_lam ^ m) * (Q ^ (3000 : ℝ) * Q ^ (3000 * (m : ℝ))) * η := by ring
          _ ≤ Q ^ (M0 : ℝ) * (Q ^ (3000 : ℝ) * Q ^ (3000 * (m : ℝ))) * η :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCqb_M_le (by positivity)) hη0
          _ = Q ^ (3000 * ((m : ℝ) + 1) + (M0 : ℝ)) * η := by
              rw [← Real.rpow_add hQ_pos, ← Real.rpow_add hQ_pos]; congr 2; ring
      have hterm2 : lam * |Bhat| * η ≤ Q ^ (5000 : ℝ) * η := by
        calc lam * |Bhat| * η ≤ (Q ^ (3000 : ℝ) * Q ^ (2000 : ℝ)) * η :=
              mul_le_mul_of_nonneg_right (mul_le_mul hlam_hi hBhat (abs_nonneg _) (by positivity)) hη0
          _ = Q ^ (5000 : ℝ) * η := by rw [← Real.rpow_add hQ_pos]; norm_num
      have hsum_le : Q ^ (3000 * ((m : ℝ) + 1) + (M0 : ℝ)) + Q ^ (5000 : ℝ) ≤ Q ^ Cq := by
        have h1 : Q ^ (3000 * ((m : ℝ) + 1) + (M0 : ℝ)) ≤ Q ^ (Cq - 1) :=
          Real.rpow_le_rpow_of_exponent_le hQ1 (by dsimp only [Cq]; linarith)
        have h2 : Q ^ (5000 : ℝ) ≤ Q ^ (Cq - 1) :=
          Real.rpow_le_rpow_of_exponent_le hQ1 (by dsimp only [Cq]; linarith)
        have h3 : 2 * Q ^ (Cq - 1) ≤ Q * Q ^ (Cq - 1) :=
          mul_le_mul_of_nonneg_right hQ (by positivity)
        have h4 : Q * Q ^ (Cq - 1) = Q ^ Cq := by
          calc Q * Q ^ (Cq - 1) = Q ^ (1 : ℝ) * Q ^ (Cq - 1) := by rw [Real.rpow_one]
            _ = Q ^ (1 + (Cq - 1)) := (Real.rpow_add hQ_pos _ _).symm
            _ = Q ^ Cq := by ring_nf
        linarith
      calc lam * (r_m * (|Cqb| * (s_m * η))) + lam * |Bhat| * η
          ≤ Q ^ (3000 * ((m : ℝ) + 1) + (M0 : ℝ)) * η + Q ^ (5000 : ℝ) * η := add_le_add hterm1 hterm2
        _ = (Q ^ (3000 * ((m : ℝ) + 1) + (M0 : ℝ)) + Q ^ (5000 : ℝ)) * η := by ring
        _ ≤ Q ^ Cq * η := mul_le_mul_of_nonneg_right hsum_le hη0
    · -- `quadQ` bound!
      have h1 := hmLeJ_rescale_down hP hN_pos hlam_pos hK₀ hq_per (hmLe_abs hqb.2)
      have hcongr : HmLe N P m (quadQ ϱ k P lam Bhat Φ Z f) (r_m * |Cqb * (s_m * η) ^ 2|) :=
        Nonlinear.HmLe_congr_E (fun q hqE => (quadQ_scaleX_indep_B ϱ k hP hN_pos hlam_pos Bhat Φ Z f
          hΦ_d hZt_eps hAZ0_d hZ_cd1 hf.per hf.c1 hqE).symm) h1
      refine Nonlinear.HmLe_mono_C (by positivity) ?_ hcongr
      simp only [abs_mul, abs_of_nonneg (sq_nonneg (s_m * η))]
      have hsr := rescale_sr_product hlam_pos hK₀ (le_rfl : m ≤ m)
      calc r_m * (|Cqb| * (s_m * η) ^ 2)
          = |Cqb| * (r_m * s_m) * s_m * η ^ 2 := by ring
        _ ≤ max |Cqb| |Cqd| * (max lam lam⁻¹) ^ m * (2 * M_lam * Q ^ (3000 * ((m : ℝ) + 1))) * η ^ 2 := by
            have ha : |Cqb| * (r_m * s_m) ≤ max |Cqb| |Cqd| * (max lam lam⁻¹) ^ m :=
              mul_le_mul (le_max_left _ _) hsr (mul_nonneg hrm_nn hsm_nn) (by positivity)
            exact mul_le_mul_of_nonneg_right (mul_le_mul ha hsm_le hsm_nn (by positivity)) (sq_nonneg η)
        _ ≤ max |Cqb| |Cqd| * (M_lam ^ m * Q ^ (3000 * (m : ℝ))) * (2 * M_lam * Q ^ (3000 * ((m : ℝ) + 1))) * η ^ 2 := by
            have ha : max |Cqb| |Cqd| * (max lam lam⁻¹) ^ m ≤ max |Cqb| |Cqd| * (M_lam ^ m * Q ^ (3000 * (m : ℝ))) :=
              mul_le_mul_of_nonneg_left hmax_pow (by positivity)
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha (by positivity)) (sq_nonneg η)
        _ = (max |Cqb| |Cqd| * M_lam ^ m) * (2 * M_lam) * (Q ^ (3000 * (m : ℝ)) * Q ^ (3000 * ((m : ℝ) + 1))) * η ^ 2 := by ring
        _ ≤ (Q ^ (M0 : ℝ) * Q ^ (M0 : ℝ)) * (Q ^ (3000 * (m : ℝ)) * Q ^ (3000 * ((m : ℝ) + 1))) * η ^ 2 := by
            have ha := mul_le_mul hCqb_M_le h2M_Q_le (by positivity) (by positivity)
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha (by positivity)) (sq_nonneg η)
        _ ≤ Q ^ Cq * η ^ 2 := by
            rw [← Real.rpow_add hQ_pos, ← Real.rpow_add hQ_pos, ← Real.rpow_add hQ_pos]
            refine mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hQ1 ?_) (sq_nonneg η)
            dsimp only [Cq]; linarith
  · -- Part 2: `transportCoeff` and `quadQ` differences at order `m - 1`!
    intro f g η ζ hη0 hη_le hζ0 hf hg hdiff
    let ft : ℝ × ℝ → ℝ := fun p => f (lam * p.1, p.2)
    let gt : ℝ × ℝ → ℝ := fun p => g (lam * p.1, p.2)
    have hft_graph : HmGraph N' P m ft (s_m * η) :=
      ⟨hper_scale hf.per,
        hf.c1.comp ((contDiff_const.mul contDiff_fst).prodMk contDiff_snd).contDiffOn fun _ hp => ⟨trivial, hp.2⟩,
        hmLeJ_rescale_up hP hN_pos hlam_pos hK₀ hf.per hf.bound⟩
    have hgt_graph : HmGraph N' P m gt (s_m * η) :=
      ⟨hper_scale hg.per,
        hg.c1.comp ((contDiff_const.mul contDiff_fst).prodMk contDiff_snd).contDiffOn fun _ hp => ⟨trivial, hp.2⟩,
        hmLeJ_rescale_up hP hN_pos hlam_pos hK₀ hg.per hg.bound⟩
    set s_m1 : ℝ := √(K₀ : ℝ) * max (lam ^ (m - 1) / √lam) (1 / √lam)
    set r_m1 : ℝ := (√(K₀ : ℝ))⁻¹ * max (√lam) (√lam / lam ^ (m - 1))
    have hsm1_nn : 0 ≤ s_m1 := mul_nonneg (Real.sqrt_nonneg _) (le_trans (by positivity) (le_max_right _ _))
    have hrm1_nn : 0 ≤ r_m1 := mul_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)) (le_trans (Real.sqrt_nonneg _) (le_max_left _ _))
    have hdiff_per : PerX N (fun q => f q - g q) := fun q => by dsimp only; rw [hf.per q, hg.per q]
    have hdiff_up : HmLe N' P (m - 1) (fun p => ft p - gt p) (s_m1 * ζ) :=
      hmLeJ_rescale_up hP hN_pos hlam_pos hK₀ hdiff_per hdiff
    have hsmη_le : s_m * η ≤ εqd :=
      ((mul_le_mul_of_nonneg_left hη_le hsm_nn).trans hsm_le_Es).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
    have hqd := hQD N' 1 0 k Φt Zt ft gt (s_m * η) (s_m1 * ζ) hN'_ge1
      (by cases k <;> [trivial; exact ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hk])
      hRef_qd (mul_nonneg hsm_nn hη0) hsmη_le hft_graph hgt_graph hdiff_up
    have htc_diff_per : PerX ((N : ℝ) / lam)
        (fun a => transportCoeff ϱ k P 1 0 Φt Zt ft a - transportCoeff ϱ k P 1 0 Φt Zt gt a) := fun p => by
      dsimp only
      rw [transportCoeff_perX ϱ k P (hper_b hΦ_per) (hper_b hZ_per) (hper_b hf.per) p,
        transportCoeff_perX ϱ k P (hper_b hΦ_per) (hper_b hZ_per) (hper_b hg.per) p]
    have hq_diff_per : PerX ((N : ℝ) / lam)
        (fun a => quadQ ϱ k P 1 0 Φt Zt ft a - quadQ ϱ k P 1 0 Φt Zt gt a) := fun p => by
      dsimp only
      rw [quadQ_perX ϱ k P hΦt_d (hper_b hΦ_per) (hper_b hZ_per) (hper_b hf.per) p,
        quadQ_perX ϱ k P hΦt_d (hper_b hΦ_per) (hper_b hZ_per) (hper_b hg.per) p]
    have hsr1 := rescale_sr_product hlam_pos hK₀ (Nat.sub_le m 1)
    constructor
    · -- `transportCoeff` difference!
      have h1 := hmLeJ_rescale_down hP hN_pos hlam_pos hK₀ htc_diff_per (hmLe_abs hqd.1)
      have h2 := Nonlinear.HmLe_smul lam h1
      have h3 := Nonlinear.HmLe_smul (lam * Bhat) hdiff
      have hadd := Nonlinear.HmLe_add (by positivity) (by positivity) h2 h3
      have hcongr : HmLe N P (m - 1)
          (fun q => transportCoeff ϱ k P lam Bhat Φ Z f q - transportCoeff ϱ k P lam Bhat Φ Z g q)
          (|lam| * (r_m1 * |Cqd * (s_m1 * ζ)|) + |lam * Bhat| * ζ) :=
        Nonlinear.HmLe_congr_E (fun q _ => by
          rw [transportCoeff_scaleX_zeroB ϱ k P hlam_pos.ne' Bhat Φ Z f q,
            transportCoeff_scaleX_zeroB ϱ k P hlam_pos.ne' Bhat Φ Z g q]
          dsimp only [Φt, Zt, ft, gt]; ring) hadd
      refine Nonlinear.HmLe_mono_C (by positivity) ?_ hcongr
      simp only [abs_mul, abs_of_pos hlam_pos, abs_of_nonneg hsm1_nn, abs_of_nonneg hζ0]
      have hterm1 : lam * (r_m1 * (|Cqd| * (s_m1 * ζ))) ≤ Q ^ (3000 * ((m : ℝ) + 1) + (M0 : ℝ)) * ζ := by
        calc lam * (r_m1 * (|Cqd| * (s_m1 * ζ)))
            = lam * |Cqd| * (r_m1 * s_m1) * ζ := by ring
          _ ≤ Q ^ (3000 : ℝ) * max |Cqb| |Cqd| * (max lam lam⁻¹) ^ m * ζ := by
              have ha : lam * |Cqd| ≤ Q ^ (3000 : ℝ) * max |Cqb| |Cqd| :=
                mul_le_mul hlam_hi (le_max_right _ _) (abs_nonneg _) (by positivity)
              have hb : lam * |Cqd| * (r_m1 * s_m1) ≤ Q ^ (3000 : ℝ) * max |Cqb| |Cqd| * (max lam lam⁻¹) ^ m :=
                mul_le_mul ha hsr1 (mul_nonneg hrm1_nn hsm1_nn) (by positivity)
              exact mul_le_mul_of_nonneg_right hb hζ0
          _ ≤ Q ^ (3000 : ℝ) * max |Cqb| |Cqd| * (M_lam ^ m * Q ^ (3000 * (m : ℝ))) * ζ := by
              have hnn : 0 ≤ Q ^ (3000 : ℝ) * max |Cqb| |Cqd| := by positivity
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmax_pow hnn) hζ0
          _ = (max |Cqb| |Cqd| * M_lam ^ m) * (Q ^ (3000 : ℝ) * Q ^ (3000 * (m : ℝ))) * ζ := by ring
          _ ≤ Q ^ (M0 : ℝ) * (Q ^ (3000 : ℝ) * Q ^ (3000 * (m : ℝ))) * ζ :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCqb_M_le (by positivity)) hζ0
          _ = Q ^ (3000 * ((m : ℝ) + 1) + (M0 : ℝ)) * ζ := by
              rw [← Real.rpow_add hQ_pos, ← Real.rpow_add hQ_pos]; congr 2; ring
      have hterm2 : lam * |Bhat| * ζ ≤ Q ^ (5000 : ℝ) * ζ := by
        calc lam * |Bhat| * ζ ≤ (Q ^ (3000 : ℝ) * Q ^ (2000 : ℝ)) * ζ :=
              mul_le_mul_of_nonneg_right (mul_le_mul hlam_hi hBhat (abs_nonneg _) (by positivity)) hζ0
          _ = Q ^ (5000 : ℝ) * ζ := by rw [← Real.rpow_add hQ_pos]; norm_num
      have hsum_le : Q ^ (3000 * ((m : ℝ) + 1) + (M0 : ℝ)) + Q ^ (5000 : ℝ) ≤ Q ^ Cq := by
        have h1 : Q ^ (3000 * ((m : ℝ) + 1) + (M0 : ℝ)) ≤ Q ^ (Cq - 1) :=
          Real.rpow_le_rpow_of_exponent_le hQ1 (by dsimp only [Cq]; linarith)
        have h2 : Q ^ (5000 : ℝ) ≤ Q ^ (Cq - 1) :=
          Real.rpow_le_rpow_of_exponent_le hQ1 (by dsimp only [Cq]; linarith)
        have h3 : 2 * Q ^ (Cq - 1) ≤ Q * Q ^ (Cq - 1) :=
          mul_le_mul_of_nonneg_right hQ (by positivity)
        have h4 : Q * Q ^ (Cq - 1) = Q ^ Cq := by
          calc Q * Q ^ (Cq - 1) = Q ^ (1 : ℝ) * Q ^ (Cq - 1) := by rw [Real.rpow_one]
            _ = Q ^ (1 + (Cq - 1)) := (Real.rpow_add hQ_pos _ _).symm
            _ = Q ^ Cq := by ring_nf
        linarith
      calc lam * (r_m1 * (|Cqd| * (s_m1 * ζ))) + lam * |Bhat| * ζ
          ≤ Q ^ (3000 * ((m : ℝ) + 1) + (M0 : ℝ)) * ζ + Q ^ (5000 : ℝ) * ζ := add_le_add hterm1 hterm2
        _ = (Q ^ (3000 * ((m : ℝ) + 1) + (M0 : ℝ)) + Q ^ (5000 : ℝ)) * ζ := by ring
        _ ≤ Q ^ Cq * ζ := mul_le_mul_of_nonneg_right hsum_le hζ0
    · -- `quadQ` difference!
      have h1 := hmLeJ_rescale_down hP hN_pos hlam_pos hK₀ hq_diff_per (hmLe_abs hqd.2)
      have hcongr : HmLe N P (m - 1)
          (fun q => quadQ ϱ k P lam Bhat Φ Z f q - quadQ ϱ k P lam Bhat Φ Z g q)
          (r_m1 * |Cqd * (s_m * η) * (s_m1 * ζ)|) :=
        Nonlinear.HmLe_congr_E (fun q hqE => by
          rw [quadQ_scaleX_indep_B ϱ k hP hN_pos hlam_pos Bhat Φ Z f hΦ_d hZt_eps hAZ0_d hZ_cd1 hf.per hf.c1 hqE,
            quadQ_scaleX_indep_B ϱ k hP hN_pos hlam_pos Bhat Φ Z g hΦ_d hZt_eps hAZ0_d hZ_cd1 hg.per hg.c1 hqE]) h1
      refine Nonlinear.HmLe_mono_C (by positivity) ?_ hcongr
      simp only [abs_mul, abs_of_nonneg (mul_nonneg hsm_nn hη0), abs_of_nonneg (mul_nonneg hsm1_nn hζ0)]
      calc r_m1 * (|Cqd| * (s_m * η) * (s_m1 * ζ))
          = |Cqd| * (r_m1 * s_m1) * s_m * (η * ζ) := by ring
        _ ≤ max |Cqb| |Cqd| * (max lam lam⁻¹) ^ m * (2 * M_lam * Q ^ (3000 * ((m : ℝ) + 1))) * (η * ζ) := by
            have ha : |Cqd| * (r_m1 * s_m1) ≤ max |Cqb| |Cqd| * (max lam lam⁻¹) ^ m :=
              mul_le_mul (le_max_right _ _) hsr1 (mul_nonneg hrm1_nn hsm1_nn) (by positivity)
            exact mul_le_mul_of_nonneg_right (mul_le_mul ha hsm_le hsm_nn (by positivity)) (mul_nonneg hη0 hζ0)
        _ ≤ max |Cqb| |Cqd| * (M_lam ^ m * Q ^ (3000 * (m : ℝ))) * (2 * M_lam * Q ^ (3000 * ((m : ℝ) + 1))) * (η * ζ) := by
            have ha : max |Cqb| |Cqd| * (max lam lam⁻¹) ^ m ≤ max |Cqb| |Cqd| * (M_lam ^ m * Q ^ (3000 * (m : ℝ))) :=
              mul_le_mul_of_nonneg_left hmax_pow (by positivity)
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha (by positivity)) (mul_nonneg hη0 hζ0)
        _ = (max |Cqb| |Cqd| * M_lam ^ m) * (2 * M_lam) * (Q ^ (3000 * (m : ℝ)) * Q ^ (3000 * ((m : ℝ) + 1))) * (η * ζ) := by ring
        _ ≤ (Q ^ (M0 : ℝ) * Q ^ (M0 : ℝ)) * (Q ^ (3000 * (m : ℝ)) * Q ^ (3000 * ((m : ℝ) + 1))) * (η * ζ) := by
            have ha := mul_le_mul hCqb_M_le h2M_Q_le (by positivity) (by positivity)
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha (by positivity)) (mul_nonneg hη0 hζ0)
        _ ≤ Q ^ Cq * η * ζ := by
            rw [← Real.rpow_add hQ_pos, ← Real.rpow_add hQ_pos, ← Real.rpow_add hQ_pos, mul_assoc (Q ^ Cq)]
            refine mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hQ1 ?_) (mul_nonneg hη0 hζ0)
            dsimp only [Cq]; linarith

end SQG.NonlinClose
