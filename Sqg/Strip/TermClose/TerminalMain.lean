import Sqg.Strip.TermClose.Recovery
import Sqg.Strip.TermClose.CompactLimit

/-!
# Final Assembly for Proposition 10.2 (`SQG.TermClose.terminal_core`)

Combines:
1. `SQG.TermClose.galerkin_terminal_high_bound` (`TermClose/Recovery.lean`): uniform-in-`K`
   Galerkin terminal solutions `(U_K, α_K, β_K)` satisfying both `(e:terminallow)` (`C' L^{24.5}`)
   and `(e:terminalhigh)` (`L^{C_m}`) bounds at orders `i ∈ {m - 1, m}` (`8 ≤ m`);
2. `SQG.TermClose.terminal_compact_limit` (`TermClose/CompactLimit.lean`): subsequential
   `K → ∞` compactness limit `(f, α, β)` with `IsTerminalSolData` and exact lower semicontinuity
   of all three norm bounds (`H^i`, weighted `L²`, and `ranP` `L²`);
3. `SQG.TermClose.isTerminalSol_unique` (`TermClose/HighL2.lean`): unconditional uniqueness of
   `(f, α, β)` on `J × (ℝ × S.P.E)` and `Ap`.

Strictly upstream of `Sqg/Strip/Terminal.lean` (uses local upstream `LateRefData`, `LateRefData.OK`,
`HmContOnData`, `IsTerminalSolData`, `wtdFn`). Zero `sorry`, zero `maxHeartbeats`, standard Lean
axioms `[propext, Classical.choice, Quot.sound]` only.
-/

open MeasureTheory Set Real
open scoped BigOperators InnerProductSpace

namespace SQG.TermClose

open SQG SQG.Cyl SQG.PassageAux

private lemma lateRefData_ok_max_zero {rf : LateRefData} {N : ℕ} {P : Profile} {m : ℕ}
    {J : Set ℝ} {lv : Level} {lamf C₀ ε : ℝ} (hLpos : 0 < lv.L)
    (hOK : rf.OK N P m J lv lamf C₀ ε) :
    rf.OK N P m J lv lamf (max C₀ 0) ε := by
  refine ⟨hOK.kind, ?_, hOK.coef, hOK.cr_bd, hOK.meas⟩
  obtain ⟨Z₁, Z₂, hZ⟩ := hOK.split
  refine ⟨Z₁, Z₂, fun s hs => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := hZ s hs
  refine ⟨h1, h2, cmLe_mono h3 (div_le_div_of_nonneg_right (le_max_left C₀ 0) (by positivity)), h4, h5⟩

private lemma hmLe_abs_bound {N : ℝ} {P : Profile} {r : ℕ} {g : ℝ × ℝ → ℝ} {A : ℝ}
    (h : HmLe N P r g A) : HmLe N P r g |A| := by
  refine ⟨h.1, ?_⟩
  have h2 : hmSq N P r r g ≤ ENNReal.ofReal (A ^ 2) := h.2
  rwa [← sq_abs A] at h2

private lemma projEq_fullGalProj {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    {lv : Level} {lamf : ℝ} {N K i : ℕ} {Ap : Finset ℕ}
    (hN : 1 ≤ N) (hi1 : 1 ≤ i) (hK : 3 * N / 2 ≤ K)
    (hLpos : 0 < lv.L) (hlamf_ge : 2 / 3 * S.lamC ≤ lamf)
    (hAp : ApStrict S lv lamf N Ap)
    {g : ℝ × ℝ → ℝ} {Ag : ℝ} (hAg : 0 ≤ Ag)
    (hg_c : ContinuousOn g (univ ×ˢ S.P.E)) (hg_hm : HmLe (N : ℝ) S.P i g Ag)
    (hpg : ProjEq S lamf N Ap g (fun _ => 0) (fun _ => 0)) :
    ProjEq S lamf N Ap (fullGalSynth N K i (fullGalProj S.P.lo S.P.hi N K i g))
      (fun _ => 0) (fun _ => 0) := by
  have hP := hS.strip
  have hlo := hP.lo_pos
  have hE_meas : MeasurableSet S.P.E := measurableSet_symE hlo
  have hAp_sub : Ap ⊆ Finset.Icc 1 K := fun n hn => by
    have hn1 : 1 ≤ n := ((hAp n).1 hn).1
    have h2n := apOK_le_three_halves hS hN hLpos hlamf_ge hn1 ((hAp n).1 hn).2.le
    exact Finset.mem_Icc.2 ⟨hn1, by omega⟩
  obtain ⟨_, _, hPr⟩ := fullGalProj_props hP i hi1
  have hSyn_hm : HmLe (N : ℝ) S.P i (fullGalSynth N K i (fullGalProj S.P.lo S.P.hi N K i g)) Ag :=
    (fullGalProj_hmJSq_le hP hN hi1 le_rfl hAg hAg hg_c hg_hm hg_hm).2
  obtain ⟨_, hecs_g, _, _⟩ := hPr (K := K) hN hAg hg_c hg_hm
  obtain ⟨_, hecs_s, _, _⟩ := hPr (K := K) hN hAg (fullGalSynth_continuousOn hP hi1 _) hSyn_hm
  have h1 := fullGalProj_fullGalSynth hP hN hi1 (fullGalProj S.P.lo S.P.hi N K i g)
  intro n hn
  have hmem : n ∈ Finset.Icc 1 K := hAp_sub hn
  have hf_eq : ∀ y ∈ S.P.E,
      fcos N n (fullGalSynth N K i (fullGalProj S.P.lo S.P.hi N K i g)) y = fcos N n g y ∧
      fsin N n (fullGalSynth N K i (fullGalProj S.P.lo S.P.hi N K i g)) y = fsin N n g y := fun y hy => by
    have hcs := hecs_s ⟨n, hmem⟩ y hy
    rw [h1] at hcs
    exact ⟨hcs.1.symm.trans (hecs_g ⟨n, hmem⟩ y hy).1, hcs.2.symm.trans (hecs_g ⟨n, hmem⟩ y hy).2⟩
  have hpP : ∀ (Pv : ℝ → ℝ) (a b : ℝ → ℝ), (∀ y ∈ S.P.E, a y = b y) → S.pairP Pv a = S.pairP Pv b :=
    fun Pv a b hab => setIntegral_congr_fun hE_meas fun y hy => by rw [hab y hy]
  have hpQ : ∀ (q' : ℝ → ℝ) (a b : ℝ → ℝ), (∀ y ∈ S.P.E, a y = b y) → S.pairQ q' a = S.pairQ q' b :=
    fun q' a b hab => setIntegral_congr_fun hE_meas fun y hy => by rw [hab y hy]
  obtain ⟨hre, him⟩ := hpg n hn
  constructor
  · unfold Shear.growRe
    rw [hpP _ _ _ (fun y hy => (hf_eq y hy).1), hpQ _ _ _ (fun y hy => (hf_eq y hy).2)]
    exact hre
  · unfold Shear.growIm
    rw [hpP _ _ _ (fun y hy => (hf_eq y hy).2), hpQ _ _ _ (fun y hy => (hf_eq y hy).1)]
    exact him

/-- **Proposition 10.2 (`sqg.tex` §10.2, `p:terminal`, lines 1963–2106):**
Unconditional, `sorry`-free existence, uniqueness, `(e:terminallow)` (`C' L^{24.5}`), and
`(e:terminalhigh)` (`L^{C_m}`) theorem for the terminal problem on `[s_e, 0]` at orders
`i ∈ {m - 1, m}` (`8 ≤ m`).

Uses local upstream `LateRefData`, `LateRefData.OK`, `IsTerminalSolData`, `wtdFn`, and includes
`0 ≤ A₁ → 0 ≤ A₂ →` on both `(e:terminallow)` and `(e:terminalhigh)` per the approved interface. -/
theorem terminal_core (ϱ : GevreyBump) {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    (m : ℕ) (hm : 8 ≤ m) (C₀ : ℝ) :
    ∃ Pm Cm C' L₀ : ℝ, ∀ (lv : Level) (lamf : ℝ) (q Pv : ℝ → ℝ) (N : ℕ) (Ap : Finset ℕ)
      (rf : LateRefData),
      L₀ ≤ lv.L → LevelOK lv → Tuned S lv.L lamf q Pv → 1 ≤ N → ApStrict S lv lamf N Ap →
      rf.OK N S.P m (Icc (lv.se lamf) 0) lv lamf C₀ (lv.L ^ (-Pm)) →
      ∀ (i : ℕ) (fI : ℝ × ℝ → ℝ) (F : ℝ → ℝ × ℝ → ℝ) (AI : ℝ), (i = m - 1 ∨ i = m) →
        HmGraph N S.P i fI AI → ProjEq S lamf N Ap fI (fun _ => 0) (fun _ => 0) →
        Src N S.P i (Icc (lv.se lamf) 0) (lv.Omega lamf (lv.se lamf)) F →
        ∃ (f : ℝ → ℝ × ℝ → ℝ) (α β : ℕ → ℝ),
          IsTerminalSolData ϱ S lv lamf N Ap rf i fI F f α β ∧
          (∀ (f' : ℝ → ℝ × ℝ → ℝ) (α' β' : ℕ → ℝ),
            IsTerminalSolData ϱ S lv lamf N Ap rf i fI F f' α' β' →
            (∀ s ∈ Icc (lv.se lamf) 0, ∀ p : ℝ × ℝ, p.2 ∈ S.P.E → f' s p = f s p) ∧
              ∀ n ∈ Ap, α' n = α n ∧ β' n = β n) ∧
          (∀ A₁ A₂ : ℝ, 0 ≤ A₁ → 0 ≤ A₂ → HmLe N S.P 0 fI A₁ →
            WHmLe N S.P 0 (Icc (lv.se lamf) 0) (lv.Omega lamf (lv.se lamf)) F A₂ →
            WHmLe N S.P 0 (Icc (lv.se lamf) 0) (lv.Omega lamf (lv.se lamf))
                (fun s => wtdFn S.P (f s)) (C' * lv.L ^ (24.5 : ℝ) * (A₁ + A₂)) ∧
              HmLe N S.P 0 (ranP S lamf N Ap α β) (C' * lv.L ^ (24.5 : ℝ) * (A₁ + A₂))) ∧
          ∀ A₁ A₂ : ℝ, 0 ≤ A₁ → 0 ≤ A₂ → HmLe N S.P i fI A₁ →
            WHmLe N S.P i (Icc (lv.se lamf) 0) (lv.Omega lamf (lv.se lamf)) F A₂ →
            WHmLe N S.P i (Icc (lv.se lamf) 0) (lv.Omega lamf (lv.se lamf)) f
              (lv.L ^ Cm * (A₁ + A₂)) := by
  have hP := hS.strip
  set C₀' : ℝ := max C₀ 0
  have hC₀' : 0 ≤ C₀' := le_max_right C₀ 0
  obtain ⟨Pm, Cm, C_gal, L_rec, hPm28, hCm0, hCgal1, hLrec2, hRec⟩ :=
    galerkin_terminal_high_bound ϱ hS m hm C₀' hC₀'
  obtain ⟨L_lim, _, hLim⟩ := terminal_compact_limit ϱ hS m hm C₀' hC₀'
  obtain ⟨L_uniq, _, hUniq⟩ := isTerminalSol_unique ϱ hS m hm C₀' hC₀'
  obtain ⟨L_lam, hLam⟩ := tuned_lamf_ge_two_thirds hS
  let L₀ : ℝ := max (max L_rec L_lim) (max L_uniq (max L_lam 2))
  refine ⟨Pm, Cm, C_gal, L₀, ?_⟩
  intro lv lamf q Pv N Ap rf hL hLv hT hN hAp hOK i fI F AI hi hfI_gr hfI_proj hF_src
  have hL_rec : L_rec ≤ lv.L := ((le_max_left _ _).trans (le_max_left _ _)).trans hL
  have hL_lim : L_lim ≤ lv.L := ((le_max_right _ _).trans (le_max_left _ _)).trans hL
  have hL_uniq : L_uniq ≤ lv.L := ((le_max_left _ _).trans (le_max_right _ _)).trans hL
  have hL_lam : L_lam ≤ lv.L := (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hL
  have hL2 : 2 ≤ lv.L := hLrec2.trans hL_rec
  have hL1 : 1 ≤ lv.L := by linarith
  have hLpos : 0 < lv.L := by linarith
  have hi1 : 1 ≤ i := by omega
  have hlamf_ge : 2 / 3 * S.lamC ≤ lamf := hLam.2 hL_lam hT
  have hε0 : 0 ≤ lv.L ^ (-Pm) := by positivity
  have hε28 : lv.L ^ (-Pm) ≤ 1 / lv.L ^ 28 := by
    rw [one_div, ← Real.rpow_natCast lv.L 28, ← Real.rpow_neg hLpos.le]
    exact Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num; linarith)
  have hOK' : rf.OK N S.P m (Icc (lv.se lamf) 0) lv lamf C₀' (lv.L ^ (-Pm)) :=
    lateRefData_ok_max_zero hLpos hOK
  have hfI_abs_gr : HmGraph (N : ℝ) S.P i fI |AI| :=
    ⟨hfI_gr.per, hfI_gr.c1, hmLe_abs_bound hfI_gr.bound⟩
  obtain ⟨A_F0, hAF0⟩ := hF_src.bdd
  have hAF_abs : WHmLe (N : ℝ) S.P i (Icc (lv.se lamf) 0) (lv.Omega lamf (lv.se lamf)) F |A_F0| := fun s hs => by
    have hΩpos : 0 < lv.Omega lamf (lv.se lamf) s := by unfold Level.Omega; positivity
    have h1 := hmLe_abs_bound (hAF0 s hs)
    rwa [abs_mul, abs_of_pos hΩpos] at h1
  -- Extract `hse : lv.se lamf ≤ 0` from the `K₀ = max (3*N/2) 1` Galerkin package:
  have hK0_32 : 3 * N / 2 ≤ max (3 * N / 2) 1 := le_max_left _ _
  have hse : lv.se lamf ≤ 0 :=
    (hRec (K := max (3 * N / 2) 1) hL_rec hLv hT hN hK0_32 hi hAp hε0 le_rfl hOK').choose
  -- Construct the `K`-indexed Galerkin solution family for all `K ≥ max (3 * N / 2) 1`:
  have hFam : ∀ K (hK : max (3 * N / 2) 1 ≤ K),
      ∃ (Aop : ℝ → FullGalH S.P.lo S.P.hi K i →L[ℝ] FullGalH S.P.lo S.P.hi K i)
        (M_A : ℝ)
        (liftMap : (ℕ → ℝ) → (ℕ → ℝ) → FullGalH S.P.lo S.P.hi K i)
        (U : C(Icc (lv.se lamf) 0, FullGalH S.P.lo S.P.hi K i))
        (α β : ℕ → ℝ),
        0 ≤ M_A ∧
        (∀ τ ∈ Icc (lv.se lamf) 0, ‖Aop τ‖ ≤ M_A) ∧
        (∀ V, AEStronglyMeasurable (fun τ => Aop τ V) (volume.restrict (Icc (lv.se lamf) 0))) ∧
        (∀ τ ∈ Icc (lv.se lamf) 0, ∀ V : FullGalH S.P.lo S.P.hi K i,
          Aop τ V = fullGalProj S.P.lo S.P.hi N K i
            (fun p => linF ϱ rf.k S.P (rf.lam τ) (rf.Bhat τ) (rf.Φ τ) (rf.Z τ) (fullGalSynth N K i V) p -
              rf.cr τ p * dxFn (fullGalSynth N K i V) p)) ∧
        (∀ α' β', ∀ p : ℝ × ℝ, p.2 ∈ S.P.E → fullGalSynth N K i (liftMap α' β') p = liftZ S lamf N Ap α' β' p) ∧
        (∀ α' β', (liftMap α' β').1 = 0 ∧ ∀ n : {n : ℕ // n ∈ Finset.Icc 1 K}, n.1 ∉ Ap → (liftMap α' β').2 n = 0) ∧
        (∀ n, n ∉ Ap → α n = 0 ∧ β n = 0) ∧
        (∀ s : Icc (lv.se lamf) 0, U s = (fullGalProj S.P.lo S.P.hi N K i fI + liftMap α β) +
          ∫ τ in (lv.se lamf)..(s : ℝ),
            (Aop τ (U (Set.projIcc (lv.se lamf) 0 hse τ)) + fullGalProj S.P.lo S.P.hi N K i (F τ))) ∧
        ProjEq S lamf N Ap (fullGalSynth N K i (U ⟨0, right_mem_Icc.mpr hse⟩)) (fun _ => 0) (fun _ => 0) ∧
        (∀ A₁ A₂ : ℝ, 0 ≤ A₁ → 0 ≤ A₂ →
          HmLe (N : ℝ) S.P 0 (fullGalSynth N K i (fullGalProj S.P.lo S.P.hi N K i fI)) A₁ →
          (∀ s ∈ Icc (lv.se lamf) 0, HmLe (N : ℝ) S.P 0 (F s) (A₂ * lv.Omega lamf (lv.se lamf) s)) →
          (∀ s : Icc (lv.se lamf) 0,
            HmLe (N : ℝ) S.P 0 (wtdFn S.P (fullGalSynth N K i (U s)))
              (C_gal * lv.L ^ (24.5 : ℝ) * (A₁ + A₂) * lv.Omega lamf (lv.se lamf) s)) ∧
          HmLe (N : ℝ) S.P 0 (ranP S lamf N Ap α β) (C_gal * lv.L ^ (24.5 : ℝ) * (A₁ + A₂))) ∧
        (∀ A₁ A₂ : ℝ, 0 ≤ A₁ → 0 ≤ A₂ →
          HmLe (N : ℝ) S.P i (fullGalSynth N K i (fullGalProj S.P.lo S.P.hi N K i fI)) A₁ →
          (∀ s ∈ Icc (lv.se lamf) 0, HmLe (N : ℝ) S.P i (F s) (A₂ * lv.Omega lamf (lv.se lamf) s)) →
          ∀ s : Icc (lv.se lamf) 0,
            HmLe (N : ℝ) S.P i (fullGalSynth N K i (U s))
              (lv.L ^ Cm * (A₁ + A₂) * lv.Omega lamf (lv.se lamf) s)) := by
    intro K hK
    have hK_32 : 3 * N / 2 ≤ K := (le_max_left _ _).trans hK
    obtain ⟨_, Aop, M_A, liftMap, hMA, hAop_bd, hAop_sot, hAop_eq, _, hlift_eq, hlift_supp, hSolve⟩ :=
      hRec (K := K) hL_rec hLv hT hN hK_32 hi hAp hε0 le_rfl hOK'
    have hUI_proj : ProjEq S lamf N Ap (fullGalSynth N K i (fullGalProj S.P.lo S.P.hi N K i fI))
        (fun _ => 0) (fun _ => 0) :=
      projEq_fullGalProj hS hN hi1 hK_32 hLpos hlamf_ge hAp (abs_nonneg AI)
        hfI_gr.c1.continuousOn hfI_abs_gr.bound hfI_proj
    obtain ⟨U, α, β, hαβ_supp, hU_mild, hU_term, hLow, hHigh⟩ :=
      hSolve (fullGalProj S.P.lo S.P.hi N K i fI) F hUI_proj hF_src
    exact ⟨Aop, M_A, liftMap, U, α, β, hMA, hAop_bd, hAop_sot, hAop_eq, hlift_eq, hlift_supp,
      hαβ_supp, hU_mild, hU_term, hLow, hHigh⟩
  let Aop_seq : ∀ K : ℕ, max (3 * N / 2) 1 ≤ K →
      ℝ → FullGalH S.P.lo S.P.hi K i →L[ℝ] FullGalH S.P.lo S.P.hi K i :=
    fun K hK => (hFam K hK).choose
  let lift_seq : ∀ K : ℕ, max (3 * N / 2) 1 ≤ K →
      (ℕ → ℝ) → (ℕ → ℝ) → FullGalH S.P.lo S.P.hi K i :=
    fun K hK => (hFam K hK).choose_spec.choose_spec.choose
  let U_seq : ∀ K : ℕ, max (3 * N / 2) 1 ≤ K →
      C(Icc (lv.se lamf) 0, FullGalH S.P.lo S.P.hi K i) :=
    fun K hK => (hFam K hK).choose_spec.choose_spec.choose_spec.choose
  let α_seq : ∀ K : ℕ, max (3 * N / 2) 1 ≤ K → ℕ → ℝ :=
    fun K hK => (hFam K hK).choose_spec.choose_spec.choose_spec.choose_spec.choose
  let β_seq : ∀ K : ℕ, max (3 * N / 2) 1 ≤ K → ℕ → ℝ :=
    fun K hK => (hFam K hK).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose
  have hSpec : ∀ K (hK : max (3 * N / 2) 1 ≤ K),
      (∃ M_A : ℝ, 0 ≤ M_A ∧
        (∀ τ ∈ Icc (lv.se lamf) 0, ‖Aop_seq K hK τ‖ ≤ M_A) ∧
        (∀ V, AEStronglyMeasurable (fun τ => Aop_seq K hK τ V) (volume.restrict (Icc (lv.se lamf) 0)))) ∧
      (∀ τ ∈ Icc (lv.se lamf) 0, ∀ V : FullGalH S.P.lo S.P.hi K i,
        Aop_seq K hK τ V = fullGalProj S.P.lo S.P.hi N K i
          (fun p => linF ϱ rf.k S.P (rf.lam τ) (rf.Bhat τ) (rf.Φ τ) (rf.Z τ) (fullGalSynth N K i V) p -
            rf.cr τ p * dxFn (fullGalSynth N K i V) p)) ∧
      (∀ α' β', ∀ p : ℝ × ℝ, p.2 ∈ S.P.E → fullGalSynth N K i (lift_seq K hK α' β') p = liftZ S lamf N Ap α' β' p) ∧
      (∀ α' β', (lift_seq K hK α' β').1 = 0 ∧ ∀ n : {n : ℕ // n ∈ Finset.Icc 1 K}, n.1 ∉ Ap → (lift_seq K hK α' β').2 n = 0) ∧
      (∀ n, n ∉ Ap → α_seq K hK n = 0 ∧ β_seq K hK n = 0) ∧
      (∀ s : Icc (lv.se lamf) 0, U_seq K hK s = (fullGalProj S.P.lo S.P.hi N K i fI + lift_seq K hK (α_seq K hK) (β_seq K hK)) +
        ∫ τ in (lv.se lamf)..(s : ℝ),
          (Aop_seq K hK τ (U_seq K hK (Set.projIcc (lv.se lamf) 0 hse τ)) + fullGalProj S.P.lo S.P.hi N K i (F τ))) ∧
      ProjEq S lamf N Ap (fullGalSynth N K i (U_seq K hK ⟨0, right_mem_Icc.mpr hse⟩)) (fun _ => 0) (fun _ => 0) ∧
      (∀ A₁ A₂ : ℝ, 0 ≤ A₁ → 0 ≤ A₂ →
        HmLe (N : ℝ) S.P 0 (fullGalSynth N K i (fullGalProj S.P.lo S.P.hi N K i fI)) A₁ →
        (∀ s ∈ Icc (lv.se lamf) 0, HmLe (N : ℝ) S.P 0 (F s) (A₂ * lv.Omega lamf (lv.se lamf) s)) →
        (∀ s : Icc (lv.se lamf) 0,
          HmLe (N : ℝ) S.P 0 (wtdFn S.P (fullGalSynth N K i (U_seq K hK s)))
            (C_gal * lv.L ^ (24.5 : ℝ) * (A₁ + A₂) * lv.Omega lamf (lv.se lamf) s)) ∧
        HmLe (N : ℝ) S.P 0 (ranP S lamf N Ap (α_seq K hK) (β_seq K hK)) (C_gal * lv.L ^ (24.5 : ℝ) * (A₁ + A₂))) ∧
      (∀ A₁ A₂ : ℝ, 0 ≤ A₁ → 0 ≤ A₂ →
        HmLe (N : ℝ) S.P i (fullGalSynth N K i (fullGalProj S.P.lo S.P.hi N K i fI)) A₁ →
        (∀ s ∈ Icc (lv.se lamf) 0, HmLe (N : ℝ) S.P i (F s) (A₂ * lv.Omega lamf (lv.se lamf) s)) →
        ∀ s : Icc (lv.se lamf) 0,
          HmLe (N : ℝ) S.P i (fullGalSynth N K i (U_seq K hK s))
            (lv.L ^ Cm * (A₁ + A₂) * lv.Omega lamf (lv.se lamf) s)) := fun K hK => by
    have hsp := (hFam K hK).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
    exact ⟨⟨(hFam K hK).choose_spec.choose, hsp.1, hsp.2.1, hsp.2.2.1⟩,
      hsp.2.2.2.1, hsp.2.2.2.2.1, hsp.2.2.2.2.2.1, hsp.2.2.2.2.2.2.1,
      hsp.2.2.2.2.2.2.2.1, hsp.2.2.2.2.2.2.2.2.1, hsp.2.2.2.2.2.2.2.2.2.1, hsp.2.2.2.2.2.2.2.2.2.2⟩
  -- Pass to `K → ∞` via `terminal_compact_limit`:
  let M_hi : ℝ := max (lv.L ^ Cm * (|AI| + |A_F0|)) (C_gal * lv.L ^ (24.5 : ℝ) * (|AI| + |A_F0|))
  have hMhi_nn : 0 ≤ M_hi := le_trans (by positivity) (le_max_left _ _)
  obtain ⟨f, α, β, hsol, _, hLSC_hi, hLSC_wtd, hLSC_ran⟩ :=
    hLim (M_hi := M_hi) hL_lim hLv hT hN hi hAp hε0 hε28 hOK' (abs_nonneg AI) hfI_abs_gr hfI_proj
      hF_src hMhi_nn hse U_seq α_seq β_seq Aop_seq lift_seq (fun K hK => by
        obtain ⟨hM, hAop, hlift_e, hlift_s, hαβ_s, hmild, hterm, hLowK, hHighK⟩ := hSpec K hK
        have hUI_i : HmLe (N : ℝ) S.P i (fullGalSynth N K i (fullGalProj S.P.lo S.P.hi N K i fI)) |AI| :=
          (fullGalProj_hmJSq_le hP hN hi1 le_rfl (abs_nonneg AI) (abs_nonneg AI)
            hfI_gr.c1.continuousOn hfI_abs_gr.bound hfI_abs_gr.bound).2
        have hUI_0 : HmLe (N : ℝ) S.P 0 (fullGalSynth N K i (fullGalProj S.P.lo S.P.hi N K i fI)) |AI| :=
          hmLeRaw_mono_order (Nat.zero_le i) hUI_i
        have hF_0 : ∀ s ∈ Icc (lv.se lamf) 0, HmLe (N : ℝ) S.P 0 (F s) (|A_F0| * lv.Omega lamf (lv.se lamf) s) :=
          fun s hs => hmLeRaw_mono_order (Nat.zero_le i) (hAF_abs s hs)
        have hHi_bd := hHighK |AI| |A_F0| (abs_nonneg AI) (abs_nonneg A_F0) hUI_i hAF_abs
        have hRan_bd := (hLowK |AI| |A_F0| (abs_nonneg AI) (abs_nonneg A_F0) hUI_0 hF_0).2
        refine ⟨hM, hAop, hlift_e, hlift_s, hαβ_s, hmild, hterm, fun s => ?_, ?_⟩
        · have hΩnn : 0 ≤ lv.Omega lamf (lv.se lamf) (s : ℝ) := by unfold Level.Omega; positivity
          exact hmLeRaw_mono_bound (by positivity)
            (mul_le_mul_of_nonneg_right (le_max_left _ _) hΩnn) (hHi_bd s)
        · exact hmLeRaw_mono_bound (by positivity) (le_max_right _ _) hRan_bd)
  refine ⟨f, α, β, hsol, ?_, ?_, ?_⟩
  · -- Uniqueness via `isTerminalSol_unique`:
    intro f' α' β' hsol'
    exact hUniq hL_uniq hLv hT hN hi hAp hε0 hε28 hOK' hsol' hsol
  · -- `(e:terminallow)` via `hLSC_wtd` and `hLSC_ran`:
    intro A₁ A₂ hA1 hA2 hfI_0 hF_0
    have hM_nn : 0 ≤ C_gal * lv.L ^ (24.5 : ℝ) * (A₁ + A₂) := by positivity
    have hK_low : ∀ K (hK : max (3 * N / 2) 1 ≤ K),
        (∀ s : Icc (lv.se lamf) 0,
          HmLe (N : ℝ) S.P 0 (wtdFn S.P (fullGalSynth N K i (U_seq K hK s)))
            (C_gal * lv.L ^ (24.5 : ℝ) * (A₁ + A₂) * lv.Omega lamf (lv.se lamf) s)) ∧
        HmLe (N : ℝ) S.P 0 (ranP S lamf N Ap (α_seq K hK) (β_seq K hK))
          (C_gal * lv.L ^ (24.5 : ℝ) * (A₁ + A₂)) := fun K hK => by
      have hUI_0 : HmLe (N : ℝ) S.P 0 (fullGalSynth N K i (fullGalProj S.P.lo S.P.hi N K i fI)) A₁ :=
        (fullGalProj_hmJSq_le hP hN hi1 (Nat.zero_le i) (abs_nonneg AI) hA1
          hfI_gr.c1.continuousOn hfI_abs_gr.bound hfI_0).2
      exact (hSpec K hK).2.2.2.2.2.2.2.1 A₁ A₂ hA1 hA2 hUI_0 hF_0
    exact ⟨hLSC_wtd _ hM_nn (fun K hK => (hK_low K hK).1),
      hLSC_ran _ hM_nn (fun K hK => (hK_low K hK).2)⟩
  · -- `(e:terminalhigh)` via `hLSC_hi`:
    intro A₁ A₂ hA1 hA2 hfI_i hF_i
    have hM_nn : 0 ≤ lv.L ^ Cm * (A₁ + A₂) := by positivity
    refine hLSC_hi _ hM_nn fun K hK => ?_
    have hUI_i : HmLe (N : ℝ) S.P i (fullGalSynth N K i (fullGalProj S.P.lo S.P.hi N K i fI)) A₁ :=
      (fullGalProj_hmJSq_le hP hN hi1 le_rfl (abs_nonneg AI) hA1
        hfI_gr.c1.continuousOn hfI_abs_gr.bound hfI_i).2
    exact (hSpec K hK).2.2.2.2.2.2.2.2 A₁ A₂ hA1 hA2 hUI_i hF_i

end SQG.TermClose
