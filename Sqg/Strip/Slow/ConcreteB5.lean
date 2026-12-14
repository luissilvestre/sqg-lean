/-
Concrete Category B5 instantiation and complete zero-`sorry` proof of Lemma `l:slow`
(`sqg.tex` Section 12, lines 2227–2369).

Combines the three verified instantiation modules:
* `Sqg/Strip/Slow/FieldInst.lean` (`fieldInst_all`, discharging all 9 `(B5.1)` obligations),
* `Sqg/Strip/Slow/EarlyInst.lean` (`earlyInst_all`, discharging all 15 `(B5.2)` obligations),
* `Sqg/Strip/Slow/LateInst.lean` (`lateInst_all`, discharging all 27 `(B5.3)` obligations),

to construct `SlowB5` with explicit exponent `Cm = 172000` and invoke `slow_of_b5` from
`Sqg/Strip/Slow/Assembly.lean`.
-/
import Sqg.Strip.Slow.Assembly
import Sqg.Strip.Slow.LateInst

open Real Set MeasureTheory Filter
open scoped ContDiff Topology

noncomputable section

namespace SQG.Slow

/-- Complete zero-`sorry` proof of Lemma `l:slow` (`SQG.slow`, `sqg.tex` lines 2237–2369)
with `Cm = 172000`, using only standard Lean axioms `[propext, Classical.choice, Quot.sound]`. -/
theorem slow_proved (ϱ : GevreyBump) (P : Profile) (hP : P.IsStrip) (K : OldConsts)
    (τ c₁ CV cr Cr lamlo lamhi : ℝ) (hτ : 0 < τ) (_hτ1 : τ ≤ 1) (_hc₁ : 0 < c₁) (hCV : 0 < CV)
    (hcr : 0 < cr) (hlam : 0 < lamlo) (m : ℕ) :
    ∃ Cm Lm : ℝ, ∀ (L1 : ℝ) (j : ℕ) (lamf : ℝ) (𝒦 : Set StripInput) (t0 : StripInput → ℝ)
      (cf : StripInput → Coeffs),
      1 ≤ L1 → 2 ≤ j → Lm ≤ Params.L L1 j → lamlo ≤ lamf → lamf ≤ lamhi →
      (∀ h ∈ 𝒦, h.Admissible K τ c₁ CV (level L1 j) ∧
        Joint (level L1 j) lamf τ cr Cr h (t0 h) (cf h)) →
      (∀ hn : ℕ → StripInput, (∀ n, hn n ∈ 𝒦) →
        ∃ h ∈ 𝒦, ∃ φ : ℕ → ℕ, StrictMono φ ∧ StripInput.Tendsto (level L1 j) τ (hn ∘ φ) h) →
      ∃ sol : StripInput → SlowOut,
        (∀ h ∈ 𝒦, (sol h).Good ϱ P (level L1 j) h (t0 h) (cf h) m Cm) ∧
        ∀ (hn : ℕ → StripInput) (h : StripInput), (∀ n, hn n ∈ 𝒦) → h ∈ 𝒦 →
          StripInput.Tendsto (level L1 j) τ hn h →
          SlowOut.Tendsto P m ((level L1 j).se lamf) (fun n => t0 (hn n)) (t0 h)
            (fun n => (cf (hn n)).s0) (cf h).s0 (fun n => sol (hn n)) (sol h) := by
  by_cases hlamhi : lamlo ≤ lamhi
  · obtain ⟨Lf, _, hF⟩ := fieldInst_all ϱ K τ c₁ CV cr Cr lamlo lamhi hτ hCV hcr hlam hlamhi
      m 172000 (by norm_num)
    obtain ⟨Le, _, hE⟩ := earlyInst_all ϱ hP K τ c₁ CV cr Cr lamlo lamhi hτ hCV hcr hlam hlamhi
      m 172000 (by norm_num)
    obtain ⟨Ll, _, hL⟩ := lateInst_all ϱ hP K τ c₁ CV cr Cr lamlo lamhi hτ hCV hcr hlam hlamhi
      m 172000 (by norm_num)
    refine ⟨172000, max Lf (max Le Ll), fun L1 j lamf 𝒦 t0 cf hL1 hj hL_ge hlo hhi h𝒦 _ => ?_⟩
    obtain ⟨hVe_sm, hVe_ct, hVe_bd, hVe_err, hΦ_sm, hΦ_ct, hΦ_bd, hΦ_late, hfields_tend⟩ :=
      hF L1 j lamf 𝒦 t0 cf hL1 hj ((le_max_left _ _).trans hL_ge) hlo hhi h𝒦
    obtain ⟨hSe0, hSe_cl, hRe_nn, hTe0, hTe_lip, hTe_sym, hTe_cont, _,
      hevalE_init, hevalE_c1, hevalE_bd, hsmall_Q_D, hevalE_pde, hresE_cm, hevalE_tend⟩ :=
      hE L1 j lamf 𝒦 t0 cf hL1 hj
        (((le_max_left _ _).trans (le_max_right _ _)).trans hL_ge) hlo hhi h𝒦
    obtain ⟨hSb0, hSb_cl, hSb_add, hSb_smul,
      hRb_pos, hM0_nn, hLG_nn, hLs_pos,
      hLs_bd, hZi_bd, hZi_sym, hGb0, hGb_lip, hGb_sym, hGb_cont,
      hsmall_b0, hsmall_bL, hZi_tend, hGb_tend,
      hevalB_lin, hevalB_smul, hevalB_pt, hevalB_cm, hevalB_bd, hevalB_c1,
      hlate_res, hmatch_bd⟩ :=
      hL L1 j lamf 𝒦 t0 cf hL1 hj
        (((le_max_right _ _).trans (le_max_right _ _)).trans hL_ge) hlo hhi h𝒦
    let lv := level L1 j
    let Rb_ball : ℝ := 4 * lv.Q ^ (171000 : ℝ) / lv.D ^ (9 / 10 : ℝ)
    let Ls_max : ℝ := (|Cr| + 1) * lv.Q ^ (2 : ℝ)
    let b5 : SlowB5 ϱ P K τ c₁ CV cr Cr L1 j lamf 𝒦 t0 cf m 172000 :=
      { Ve := VeFun ϱ L1 j
        Φ := PhiFun ϱ K τ c₁ CV cr Cr lamf L1 j 𝒦 t0 cf
        Ve_smooth := hVe_sm
        Ve_cont := hVe_ct
        Ve_bd := hVe_bd
        earlyfield := hVe_err
        Φ_smooth := hΦ_sm
        Φ_cont := hΦ_ct
        Φ_bd := hΦ_bd
        latefield := hΦ_late
        fields_tendsto := hfields_tend
        Xe := EarlySpace P m
        instXeNorm := inferInstance
        instXeComplete := inferInstance
        Se_sym := EarlySym P m L1 j
        Se_zero := hSe0
        Se_closed := hSe_cl
        Re := lv.Q ^ (85000 : ℝ) / lv.D ^ (9 / 10 : ℝ)
        Re_nn := hRe_nn
        θe := 1 / 2
        θe_nn := by norm_num
        θe_lt1 := by norm_num
        Te := TeFun ϱ hP m L1 j t0
        Te_zero := hTe0
        Te_lip := hTe_lip
        Te_sym := hTe_sym
        Te_cont := hTe_cont
        evalE := evalEFun (P := P) (m := m) L1 j t0
        resGraphE := resGraphEFun ϱ hP m L1 j t0
        evalE_init := hevalE_init
        evalE_c1 := hevalE_c1
        evalE_bd := hevalE_bd
        small_Q_D := hsmall_Q_D
        evalE_pde := hevalE_pde
        resE_cm_bound := hresE_cm
        evalE_tendsto := hevalE_tend
        Xb := LateSpace P m L1 j
        instXbNorm := inferInstance
        instXbSpace := inferInstance
        instXbComplete := inferInstance
        Sb_sym := LateSym P m L1 j
        Sb_zero := hSb0
        Sb_closed := hSb_cl
        Sb_add := hSb_add
        Sb_smul := hSb_smul
        Rb_ball := Rb_ball
        M0_b := Rb_ball / (4 * Ls_max)
        LG_b := 1 / (2 * Ls_max)
        Ls_max := Ls_max
        Rb_pos := hRb_pos
        M0_nn := hM0_nn
        LG_nn := hLG_nn
        Ls_pos := hLs_pos
        Zi := ZiFun ϱ (P := P) m L1 j
        Gb := GbFun ϱ hP m L1 j t0 cf
        Ls_bd := hLs_bd
        Zi_bd := hZi_bd
        Zi_sym := hZi_sym
        Gb_zero := hGb0
        Gb_lip := hGb_lip
        Gb_sym := hGb_sym
        Gb_cont := hGb_cont
        hsmall_b0 := hsmall_b0
        hsmall_bL := hsmall_bL
        Zi_tendsto := hZi_tend
        Gb_tendsto := hGb_tend
        evalB := evalPerGraph
        evalB_linear := hevalB_lin
        evalB_smul := hevalB_smul
        evalB_pt_cont := hevalB_pt
        evalB_cm := hevalB_cm
        evalB_bd := hevalB_bd
        evalB_curve_c1 := hevalB_c1
        late_res_bd := hlate_res
        match_bd := hmatch_bd }
    exact slow_of_b5 ϱ P hP K τ c₁ CV cr Cr lamlo hτ hlam m 172000 L1 j lamf 𝒦 t0 cf hlo h𝒦 b5
  · exact ⟨172000, 3, fun _ _ _ _ _ _ _ _ _ hlo hhi _ _ => absurd (hlo.trans hhi) hlamhi⟩

end SQG.Slow
