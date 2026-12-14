/-
Core torus graph-velocity decomposition and flat 2D Fourier triangular bound for `SQG.first_graph`
(`sqg.tex` Section 11.5, lines 2215–2224).

Contents:
1. Uniform `SquareFam` two-basis decomposition `pStrip (fam μ) = c₀(μ) p₁ + c₁(μ) p₂`,
   smoothness and uniform `C^k` bounds for `pStrip (fam μ)` and `torusU (fam μ)`.
2. Unified smooth `2π`-periodic ring+far kernel `Ψsmooth ϱ d₀ d₁` and smooth velocity `uSmooth`.
3. Exact torus velocity `uT ϱ d₀ P Z`, `IsSQGVelocity`, smooth initial scalar
   `ContDiff ℝ ∞ (graphScalarT P Z0)`, `C²` extension `Kd_graphScalarT_eq_Tcut_c2`,
   and exact decomposition `uT_eq_velCut_add_uSmooth`.
4. Flat torus operator `flatT0` / `flatLT`, mode identification `flatLT_modeFun_eq_torusModeOp`,
   and exact 2D Fourier triangular `L²` bound `flatT0_triangular_L2`.
-/
import Sqg.Strip.Wave.TorusVel
import Sqg.Strip.Graphs.MultiVel
import Sqg.Strip.Graphs.StripExt
import Sqg.Strip.NonlinClose.SobolevRep
import Sqg.WellPosed.Vel

set_option maxSynthPendingDepth 3

open Real Set MeasureTheory Filter
open scoped ContDiff Topology ENNReal BigOperators Classical

noncomputable section

namespace SQG.NonlinClose2

open SQG SQG.WaveTorusVel SQG.MultiVel SQG.SmoothVel SQG.CylWeak SQG.CylSobolev
  SQG.NonlinClose

/-! ### Section 1: Uniform `SquareFam` Two-Basis Decomposition & `torusU` Bounds -/

/-- Strip cutoff of `P.p`: agrees with `P.p` on `[-π, π]` (hence on `P.E`) and vanishes outside. -/
def pStrip (P : Profile) (y : ℝ) : ℝ :=
  if |y| ≤ π then P.p y else 0

lemma pStrip_eq_p_of_abs_le {P : Profile} {y : ℝ} (hy : |y| ≤ π) :
    pStrip P y = P.p y := by
  simp [pStrip, hy]

lemma pStrip_eq_p_of_mem_E {P : Profile} (hP : P.IsTorus) {y : ℝ} (hy : y ∈ P.E) :
    pStrip P y = P.p y :=
  pStrip_eq_p_of_abs_le (le_of_lt (lt_of_le_of_lt hy.2 hP.hi_lt_pi))

lemma pStrip_eq_scale_stripOfTorus {P : Profile} (hP : P.IsTorus) (y : ℝ) :
    pStrip P y = (P.b 0 - P.b π) * (stripOfTorus P).p y := by
  have hc0 : 0 < P.b 0 - P.b π := torus_b_zero_sub_pi_pos hP
  unfold pStrip
  split_ifs with hy
  · rw [stripOfTorus_p hP hy, mul_div_cancel₀ _ hc0.ne']
  · simp [Profile.p, stripOfTorus, hy]

lemma pStrip_contDiff {P : Profile} (hP : P.IsTorus) : ContDiff ℝ ∞ (pStrip P) := by
  have hS : (stripOfTorus P).IsStrip := stripOfTorus_isStrip hP
  have hp_eq : pStrip P = fun y => (P.b 0 - P.b π) * (stripOfTorus P).p y :=
    funext (pStrip_eq_scale_stripOfTorus hP)
  rw [hp_eq]
  have hpS : ContDiff ℝ ∞ (stripOfTorus P).p := by
    have hfun : (stripOfTorus P).p = fun y => -deriv (stripOfTorus P).b y := by
      ext y; rw [hS.b_deriv y, neg_neg]
    rw [hfun]
    refine (contDiff_infty.mpr fun n => ?_).neg
    exact (contDiff_succ_iff_deriv.mp (hS.b_smooth.of_le (by simp : ((n + 1 : ℕ) : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞)))).2.2
  exact contDiff_const.mul hpS

lemma pStrip_zero_of_not_mem {P : Profile} (hP : P.IsTorus) {y : ℝ}
    (hy : |y| ∉ Ioo P.lo P.hi) : pStrip P y = 0 := by
  rw [pStrip_eq_scale_stripOfTorus hP]
  have hS : (stripOfTorus P).IsStrip := stripOfTorus_isStrip hP
  have hφ0 : (stripOfTorus P).φ |y| = 0 := hS.φ_zero |y| (abs_nonneg y) hy
  have hφy : (stripOfTorus P).φ y = 0 := by
    rcases le_total 0 y with h0 | h0
    · rwa [abs_of_nonneg h0] at hφ0
    · rw [abs_of_nonpos h0, hS.φ_even] at hφ0; exact hφ0
  simp [Profile.p, hφy]

lemma pStrip_odd {P : Profile} (hP : P.IsTorus) (y : ℝ) : pStrip P (-y) = -pStrip P y := by
  unfold pStrip
  rw [abs_neg]
  split_ifs
  · unfold Profile.p; rw [Real.sign_neg, hP.φ_even]; ring
  · simp

/-- `torusU P` is `C^∞` and `2π`-periodic for every torus profile `P.IsTorus`. -/
lemma torusU_contDiff_and_periodic {P : Profile} (hP : P.IsTorus) :
    ContDiff ℝ ∞ (torusU P) ∧ Function.Periodic (torusU P) (2 * π) := by
  have hb_cd : ContDiff ℝ ∞ (fun z : ℝ × ℝ => P.b z.2) := hP.b_smooth.comp contDiff_snd
  have hb_per : Periodic2 (fun z : ℝ × ℝ => P.b z.2) := fun x y =>
    ⟨rfl, torus_b_periodic hP y⟩
  obtain ⟨u, hu_cd, hu_sqg⟩ := exists_velocity hb_cd hb_per
  have hU_sqg : IsSQGVelocity (fun z : ℝ × ℝ => P.b z.2) (fun z => (torusU P z.2, 0)) :=
    torusU_isSQGVelocity hP
  have hu_eq : u = fun z : ℝ × ℝ => (torusU P z.2, 0) :=
    IsSQGVelocity.unique hu_sqg hU_sqg
  refine ⟨?_, fun y => ?_⟩
  · have hcomp : torusU P = fun y => (u (0, y)).1 := funext fun y => by rw [hu_eq]
    rw [hcomp]
    exact (ContinuousLinearMap.fst ℝ ℝ ℝ).contDiff.comp
      (hu_cd.comp (contDiff_const.prodMk contDiff_id))
  · have hper := (hu_sqg.2.1 0 y).2
    have h1 := congrArg Prod.fst hper
    simpa only [hu_eq] using h1

/-- Uniform two-basis decomposition for a `SquareFam`: there exist two fixed `μ₁, μ₂ ∈ (0, μ₀]`
and uniformly bounded coefficients `c₀, c₁ : ℝ → ℝ` such that for every `μ ∈ (0, μ₀]`,
`pStrip (fam μ) = c₀ μ • pStrip (fam μ₁) + c₁ μ • pStrip (fam μ₂)` and
`torusU (fam μ) = c₀ μ • torusU (fam μ₁) + c₁ μ • torusU (fam μ₂)`. -/
theorem squareFam_two_basis {a c C μ₀ : ℝ} {fam : ℝ → Profile}
    (hF : SquareFam a c C μ₀ fam) :
    ∃ (μ₁ μ₂ : ℝ) (Mα : ℝ) (c₀ c₁ : ℝ → ℝ),
      μ₁ ∈ Ioc 0 μ₀ ∧ μ₂ ∈ Ioc 0 μ₀ ∧ 0 < Mα ∧
      ∀ μ ∈ Ioc 0 μ₀,
        |c₀ μ| ≤ Mα ∧ |c₁ μ| ≤ Mα ∧
        (∀ y : ℝ, pStrip (fam μ) y = c₀ μ * pStrip (fam μ₁) y + c₁ μ * pStrip (fam μ₂) y) ∧
        (∀ y : ℝ, torusU (fam μ) y = c₀ μ * torusU (fam μ₁) y + c₁ μ * torusU (fam μ₂) y) := by
  obtain ⟨χ, α, αc, cc, hcc, hα⟩ := hF.formula
  -- Pick `μ₁` small enough that `α μ₁ - α (μ₁ / 2) > 0`!
  set μ₁ : ℝ := min μ₀ (√(cc / (4 * (|C| + 1))))
  have hμ₁_pos : 0 < μ₁ := lt_min hF.μ₀_pos (Real.sqrt_pos.mpr (by positivity))
  have hμ₁_mem : μ₁ ∈ Ioc 0 μ₀ := ⟨hμ₁_pos, min_le_left _ _⟩
  set μ₂ : ℝ := μ₁ / 2
  have hμ₂_pos : 0 < μ₂ := by positivity
  have hμ₂_mem : μ₂ ∈ Ioc 0 μ₀ := ⟨hμ₂_pos, by dsimp only [μ₂]; linarith [hμ₁_mem.2]⟩
  have hμ₁_sq : μ₁ ^ 2 ≤ cc / (4 * (|C| + 1)) := by
    have h1 : μ₁ ≤ √(cc / (4 * (|C| + 1))) := min_le_right _ _
    calc μ₁ ^ 2 ≤ (√(cc / (4 * (|C| + 1)))) ^ 2 :=
          pow_le_pow_left₀ hμ₁_pos.le h1 2
      _ = cc / (4 * (|C| + 1)) := Real.sq_sqrt (by positivity)
  have hCμ₁ : |C| * μ₁ ^ 4 ≤ (cc / 4) * μ₁ ^ 2 := by
    have h1 : |C| * μ₁ ^ 2 ≤ cc / 4 := by
      have h2 : |C| * (cc / (4 * (|C| + 1))) ≤ cc / 4 := by
        have hpos : 0 < |C| + 1 := by positivity
        have hrew : |C| * (cc / (4 * (|C| + 1))) = (cc / 4) * (|C| / (|C| + 1)) := by
          field_simp [hpos.ne']
        rw [hrew]
        exact mul_le_of_le_one_right (by positivity) ((div_le_one hpos).2 (by linarith))
      exact (mul_le_mul_of_nonneg_left hμ₁_sq (abs_nonneg C)).trans h2
    calc |C| * μ₁ ^ 4 = (|C| * μ₁ ^ 2) * μ₁ ^ 2 := by ring
      _ ≤ (cc / 4) * μ₁ ^ 2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
  have hα1 := (hα μ₁ hμ₁_mem).1
  have hα2 := (hα μ₂ hμ₂_mem).1
  have hC1 : C * μ₁ ^ 4 ≤ |C| * μ₁ ^ 4 := mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
  have hC2 : C * μ₂ ^ 4 ≤ |C| * μ₁ ^ 4 / 16 := by
    have heq : μ₂ ^ 4 = μ₁ ^ 4 / 16 := by dsimp only [μ₂]; ring
    rw [heq, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)) (by norm_num)
  have hdiff_pos : 0 < α μ₁ - α μ₂ := by
    have h1 := (abs_le.1 hα1).1
    have h2 := (abs_le.1 hα2).2
    have hμ₂sq : μ₂ ^ 2 = μ₁ ^ 2 / 4 := by dsimp only [μ₂]; ring
    rw [hμ₂sq] at h2
    have hpos : 0 < cc * μ₁ ^ 2 := by positivity
    linarith only [h1, h2, hC1, hC2, hCμ₁, hpos]
  set Δ : ℝ := α μ₁ - α μ₂
  let c₀ : ℝ → ℝ := fun μ => (α μ - α μ₂) / Δ
  let c₁ : ℝ → ℝ := fun μ => (α μ₁ - α μ) / Δ
  have hΔ_ne : α μ₁ - α μ₂ ≠ 0 := hdiff_pos.ne'
  have hc_sum : ∀ μ, c₀ μ + c₁ μ = 1 := fun μ => by
    dsimp only [c₀, c₁, Δ]; field_simp [hΔ_ne]; ring
  have hc_α : ∀ μ, c₀ μ * α μ₁ + c₁ μ * α μ₂ = α μ := fun μ => by
    dsimp only [c₀, c₁, Δ]; field_simp [hΔ_ne]; ring
  -- Uniform bound on `|α μ|` over `μ ∈ Ioc 0 μ₀`
  set Amax : ℝ := |αc| + cc * μ₀ ^ 2 + |C| * μ₀ ^ 4
  have hα_bd : ∀ μ ∈ Ioc 0 μ₀, |α μ| ≤ Amax := fun μ hμ => by
    have h1 := (hα μ hμ).1
    have hμ2 : μ ^ 2 ≤ μ₀ ^ 2 := pow_le_pow_left₀ hμ.1.le hμ.2 2
    have hμ4 : μ ^ 4 ≤ μ₀ ^ 4 := pow_le_pow_left₀ hμ.1.le hμ.2 4
    have htri := abs_sub_abs_le_abs_sub (α μ) (αc + cc * μ ^ 2)
    have h2 : |αc + cc * μ ^ 2| ≤ |αc| + cc * μ₀ ^ 2 := by
      calc |αc + cc * μ ^ 2| ≤ |αc| + |cc * μ ^ 2| := abs_add_le _ _
        _ = |αc| + cc * μ ^ 2 := by rw [abs_of_nonneg (show 0 ≤ cc * μ ^ 2 by positivity)]
        _ ≤ |αc| + cc * μ₀ ^ 2 := by nlinarith only [hcc, hμ2]
    have h3 : C * μ ^ 4 ≤ |C| * μ₀ ^ 4 :=
      (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)).trans
        (mul_le_mul_of_nonneg_left hμ4 (abs_nonneg C))
    dsimp only [Amax]; linarith only [h1, htri, h2, h3]
  set Mα : ℝ := (2 * Amax + 1) / Δ
  have hMα_pos : 0 < Mα := by
    have hA_nn : 0 ≤ Amax := by
      dsimp only [Amax]
      have hμ0 := hF.μ₀_pos.le
      positivity
    exact div_pos (by linarith) hdiff_pos
  refine ⟨μ₁, μ₂, Mα, c₀, c₁, hμ₁_mem, hμ₂_mem, hMα_pos, fun μ hμ => ?_⟩
  have hc0_bd : |c₀ μ| ≤ Mα := by
    dsimp only [c₀, Mα]
    rw [abs_div, abs_of_pos hdiff_pos]
    refine div_le_div_of_nonneg_right ?_ hdiff_pos.le
    calc |α μ - α μ₂| ≤ |α μ| + |α μ₂| := abs_sub _ _
      _ ≤ Amax + Amax := add_le_add (hα_bd μ hμ) (hα_bd μ₂ hμ₂_mem)
      _ ≤ 2 * Amax + 1 := by linarith
  have hc1_bd : |c₁ μ| ≤ Mα := by
    dsimp only [c₁, Mα]
    rw [abs_div, abs_of_pos hdiff_pos]
    refine div_le_div_of_nonneg_right ?_ hdiff_pos.le
    calc |α μ₁ - α μ| ≤ |α μ₁| + |α μ| := abs_sub _ _
      _ ≤ Amax + Amax := add_le_add (hα_bd μ₁ hμ₁_mem) (hα_bd μ hμ)
      _ ≤ 2 * Amax + 1 := by linarith
  have hp_eq_pi : ∀ y : ℝ, |y| ≤ π →
      (fam μ).p y = c₀ μ * (fam μ₁).p y + c₁ μ * (fam μ₂).p y := fun y hy => by
    have hφ2 : ∀ t ∈ Icc (0 : ℝ) π,
        (fam μ).φ t ^ 2 = c₀ μ * (fam μ₁).φ t ^ 2 + c₁ μ * (fam μ₂).φ t ^ 2 := fun t ht => by
      rw [(hα μ hμ).2 t ht, (hα μ₁ hμ₁_mem).2 t ht, (hα μ₂ hμ₂_mem).2 t ht]
      linear_combination (sin t * χ t ^ 2) * (hc_sum μ).symm +
        (sin t * χ t ^ 2 * cos (2 * t)) * (hc_α μ).symm
    have habs_mem : |y| ∈ Icc (0 : ℝ) π := ⟨abs_nonneg y, hy⟩
    have hφ_abs : ∀ ν ∈ Ioc 0 μ₀, (fam ν).φ y ^ 2 = (fam ν).φ |y| ^ 2 := fun ν hν => by
      rcases le_total 0 y with h0 | h0
      · rw [abs_of_nonneg h0]
      · rw [abs_of_nonpos h0, (hF.torus ν hν).φ_even]
    unfold Profile.p
    rw [hφ_abs μ hμ, hφ_abs μ₁ hμ₁_mem, hφ_abs μ₂ hμ₂_mem, hφ2 |y| habs_mem]
    ring
  have hpStrip_eq : ∀ y : ℝ,
      pStrip (fam μ) y = c₀ μ * pStrip (fam μ₁) y + c₁ μ * pStrip (fam μ₂) y := fun y => by
    unfold pStrip
    split_ifs with hy
    · exact hp_eq_pi y hy
    · ring
  have htorusU_eq : ∀ y : ℝ,
      torusU (fam μ) y = c₀ μ * torusU (fam μ₁) y + c₁ μ * torusU (fam μ₂) y := fun y => by
    have hint_log : ∀ ν ∈ Ioc 0 μ₀,
        IntervalIntegrable (fun z => log (2 * |sin ((y - z) / 2)|) * (fam ν).p z) volume (-π) π := fun ν hν => by
      -- `log (2 * |sin ((y - z)/2)|)` is in `L¹([-π, π])` and `(fam ν).p` is continuous!
      have hlog_int : IntegrableOn (fun z : ℝ => log (2 * |sin ((y - z) / 2)|)) (Icc (-π) π) volume := by
        -- Use `intervalIntegrable_log_abs`? Simpler: `log (2 * |sin t|)` is integrable on `[-π, π]` via
        -- `torusU_integrable` or direct bound `|log(2|sin(u/2)|)| ≤ C + |log|u|| + |log|2π - |u|||`.
        have hcomp : IntegrableOn (fun u : ℝ => log (2 * |sin (u / 2)|)) (Icc (y - π) (y + π)) volume := by
          -- Every `Icc (y - π) (y + π)` is covered by shifted `[-2π, 2π]` pieces where `sin(u/2)` has finitely many zeros!
          have hper : Function.Periodic (fun u : ℝ => log (2 * |sin (u / 2)|)) (2 * π) := fun u => by
            dsimp only
            rw [show (u + 2 * π) / 2 = u / 2 + π by ring, Real.sin_add_pi, abs_neg]
          have hbase : IntervalIntegrable (fun u : ℝ => log (2 * |sin (u / 2)|)) volume (-π) π := by
            have hmeas : AEStronglyMeasurable (fun u : ℝ => log (2 * |sin (u / 2)|))
                (volume.restrict (uIoc (-π) π)) :=
              (Real.measurable_log.comp (measurable_const.mul
                (Real.continuous_sin.comp (continuous_id.div_const 2)).measurable.abs)).aestronglyMeasurable
            have hdom : IntervalIntegrable (fun u : ℝ => log 2 + |log (2 / π)| + 2 * (|u| ^ (-(1 / 2 : ℝ)) + 1)) volume (-π) π := by
              refine intervalIntegrable_const.add ?_
              refine (IntervalIntegrable.add ?_ intervalIntegrable_const).const_mul 2
              have hrp : IntervalIntegrable (fun u : ℝ => |u| ^ (-(1 / 2 : ℝ))) volume (-π) π := by
                have hpos_i : IntervalIntegrable (fun u : ℝ => u ^ (-(1 / 2 : ℝ))) volume 0 π :=
                  intervalIntegral.intervalIntegrable_rpow' (by norm_num)
                have h1 : IntervalIntegrable (fun u : ℝ => |u| ^ (-(1 / 2 : ℝ))) volume 0 π := by
                  refine hpos_i.congr_ae ?_
                  rw [uIoc_of_le pi_pos.le]
                  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
                  rw [abs_of_pos hu.1]
                have h2 : IntervalIntegrable (fun u : ℝ => |u| ^ (-(1 / 2 : ℝ))) volume (-π) 0 := by
                  have hI1 : IntegrableOn (fun u : ℝ => |u| ^ (-(1 / 2 : ℝ))) (Icc 0 π) volume :=
                    (intervalIntegrable_iff_integrableOn_Icc_of_le pi_pos.le).1 h1
                  have hpre : (fun u : ℝ => -u) ⁻¹' Icc 0 π = Icc (-π) 0 := by
                    ext u; simp only [mem_preimage, mem_Icc]; constructor <;> intro ⟨a, b⟩ <;> exact ⟨by linarith, by linarith⟩
                  have hI2 : IntegrableOn (fun u : ℝ => |-u| ^ (-(1 / 2 : ℝ))) (Icc (-π) 0) volume := by
                    rw [← hpre]
                    exact ((Measure.measurePreserving_neg volume).restrict_preimage measurableSet_Icc).integrable_comp_of_integrable hI1
                  have hI2' : IntegrableOn (fun u : ℝ => |u| ^ (-(1 / 2 : ℝ))) (Icc (-π) 0) volume := by
                    simpa only [abs_neg] using hI2
                  exact (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith [pi_pos])).2 hI2'
                exact h2.trans h1
              exact hrp
            refine hdom.mono_fun hmeas ?_
            rw [uIoc_of_le (by linarith [pi_pos])]
            filter_upwards [ae_restrict_mem measurableSet_Ioc,
              ae_restrict_of_ae (by simp [ae_iff] : ∀ᵐ u : ℝ, u ≠ 0)] with u hu hu0
            rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
            have hu_abs : |u| ≤ π := abs_le.2 ⟨hu.1.le, hu.2⟩
            have hlow : (2 / π) * |u| ≤ 2 * |sin (u / 2)| := by
              have h1 : (2 / π) * (|u| / 2) ≤ sin (|u| / 2) :=
                Real.mul_le_sin (by positivity) (by linarith)
              have h2 : |sin (u / 2)| = sin (|u| / 2) := by
                rcases le_total 0 u with h0 | h0
                · rw [abs_of_nonneg h0, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [hu.2]))]
                · rw [abs_of_nonpos h0, show -u / 2 = -(u / 2) by ring, Real.sin_neg]
                  have hsn := Real.sin_nonneg_of_nonneg_of_le_pi (show 0 ≤ -(u / 2) by linarith) (by linarith [hu.1])
                  rw [Real.sin_neg] at hsn
                  exact abs_of_nonpos (by linarith)
              rw [h2]; linarith
            have hhi : 2 * |sin (u / 2)| ≤ 2 := by
              have := Real.abs_sin_le_one (u / 2); linarith
            have hu_pos : 0 < |u| := abs_pos.2 hu0
            have hpos : 0 < 2 * |sin (u / 2)| := lt_of_lt_of_le (by positivity) hlow
            have hlog_le : log (2 * |sin (u / 2)|) ≤ log 2 := Real.log_le_log hpos hhi
            have hlog_ge : log (2 / π) + log |u| ≤ log (2 * |sin (u / 2)|) := by
              rw [← Real.log_mul (by positivity) hu_pos.ne']
              exact Real.log_le_log (by positivity) hlow
            have hlog_u_bd : |log (|u|)| ≤ 2 * (|u| ^ (-(1 / 2 : ℝ)) + 1) := by
              have h1' : log (|u|) ≤ 2 * (|u| ^ (-(1 / 2 : ℝ)) + 1) := by
                have hlp : log π ≤ 2 := by
                  have hlt : π < exp 2 := by
                    calc π < 4 := Real.pi_lt_four
                      _ ≤ 1 + 2 + 2 ^ 2 / 2 := by norm_num
                      _ ≤ exp 2 := by
                        have := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num) 3
                        simp [Finset.sum_range_succ, Nat.factorial] at this
                        linarith
                  calc log π ≤ log (exp 2) := Real.log_le_log pi_pos hlt.le
                    _ = 2 := Real.log_exp 2
                have h2 : log (|u|) ≤ log π := Real.log_le_log hu_pos hu_abs
                have h3 : 0 ≤ |u| ^ (-(1 / 2 : ℝ)) := by positivity
                linarith
              have h2' : -(2 * (|u| ^ (-(1 / 2 : ℝ)) + 1)) ≤ log (|u|) := by
                have hinv : log (|u| ^ (-(1 / 2 : ℝ))) ≤ |u| ^ (-(1 / 2 : ℝ)) - 1 :=
                  Real.log_le_sub_one_of_pos (by positivity)
                rw [Real.log_rpow hu_pos] at hinv
                linarith
              exact abs_le.2 ⟨h2', h1'⟩
            rw [abs_le]
            constructor
            · linarith [neg_abs_le (log (2 / π)), neg_abs_le (log (|u|)), Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num), hlog_u_bd]
            · linarith [abs_nonneg (log (2 / π)), abs_nonneg (log (|u|)), hlog_u_bd]
          have hI_base : IntegrableOn (fun u : ℝ => log (2 * |sin (u / 2)|)) (Icc (-π) π) volume :=
            (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith [pi_pos])).1 hbase
          have hI_shift : ∀ k : ℤ, IntegrableOn (fun u : ℝ => log (2 * |sin (u / 2)|))
              (Icc (2 * π * (k : ℝ) - π) (2 * π * (k : ℝ) + π)) volume := fun k => by
            have heq : (fun u : ℝ => log (2 * |sin (u / 2)|)) =
                (fun u => log (2 * |sin (u / 2)|)) ∘ (fun u => u + -(2 * π * (k : ℝ))) := by
              ext u; dsimp only [Function.comp_apply]
              have := hper.int_mul (-k) u
              have harg : u + ((-k : ℤ) : ℝ) * (2 * π) = u + -(2 * π * (k : ℝ)) := by push_cast; ring
              rw [harg] at this
              exact this.symm
            rw [heq]
            have hpre : (fun u : ℝ => u + -(2 * π * (k : ℝ))) ⁻¹' Icc (-π) π =
                Icc (2 * π * (k : ℝ) - π) (2 * π * (k : ℝ) + π) := by
              ext u; simp only [mem_preimage, mem_Icc]; constructor <;> intro ⟨a, b⟩ <;> exact ⟨by linarith, by linarith⟩
            rw [← hpre]
            exact ((MeasureTheory.measurePreserving_add_right volume (-(2 * π * (k : ℝ)))).restrict_preimage measurableSet_Icc).integrable_comp_of_integrable hI_base
          let k : ℤ := ⌊y / (2 * π)⌋
          have hk1 : (k : ℝ) ≤ y / (2 * π) := Int.floor_le _
          have hk2 : y / (2 * π) < (k : ℝ) + 1 := Int.lt_floor_add_one _
          have hsub : Icc (y - π) (y + π) ⊆
              Icc (2 * π * (k : ℝ) - π) (2 * π * (k : ℝ) + π) ∪
              Icc (2 * π * ((k + 1 : ℤ) : ℝ) - π) (2 * π * ((k + 1 : ℤ) : ℝ) + π) := by
            intro u hu
            have h2pi : (0 : ℝ) < 2 * π := Real.two_pi_pos
            have hy1 : 2 * π * (k : ℝ) ≤ y := by have := (le_div_iff₀' h2pi).1 hk1; linarith
            have hy2 : y < 2 * π * ((k : ℝ) + 1) := by have := (div_lt_iff₀' h2pi).1 hk2; linarith
            by_cases hmid : u ≤ 2 * π * (k : ℝ) + π
            · exact Or.inl ⟨by linarith [hu.1], hmid⟩
            · exact Or.inr ⟨by push_cast; linarith, by push_cast; linarith [hu.2]⟩
          exact ((hI_shift k).union (hI_shift (k + 1))).mono_set hsub
        have hsub : (fun z : ℝ => log (2 * |sin ((y - z) / 2)|)) = (fun u => log (2 * |sin (u / 2)|)) ∘ (fun z => y - z) := rfl
        rw [hsub]
        have himg : (fun z : ℝ => y - z) ⁻¹' Icc (y - π) (y + π) = Icc (-π) π := by
          ext z; simp only [mem_preimage, mem_Icc]; constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
        rw [← himg]
        exact ((Measure.measurePreserving_sub_left volume y).restrict_preimage measurableSet_Icc).integrable_comp_of_integrable hcomp
      have hp_cont : ContinuousOn (fam ν).p (Icc (-π) π) := by
        have heq : EqOn (fam ν).p (pStrip (fam ν)) (Icc (-π) π) :=
          fun z hz => (pStrip_eq_p_of_abs_le (abs_le.2 hz)).symm
        exact (pStrip_contDiff (hF.torus ν hν)).continuous.continuousOn.congr heq
      obtain ⟨Mp, hMp⟩ := isCompact_Icc.exists_bound_of_continuousOn hp_cont
      refine (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith [pi_pos])).2 ?_
      refine (hlog_int.norm.const_mul (max Mp 0)).mono'
        (hlog_int.aestronglyMeasurable.mul (hp_cont.aestronglyMeasurable measurableSet_Icc)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with z hz
      rw [norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right ((hMp z hz).trans (le_max_left _ _)) (norm_nonneg _)
    unfold torusU
    have hcongr : ∫ z in (-π)..π, log (2 * |sin ((y - z) / 2)|) * (fam μ).p z =
        ∫ z in (-π)..π, (c₀ μ * (log (2 * |sin ((y - z) / 2)|) * (fam μ₁).p z) +
          c₁ μ * (log (2 * |sin ((y - z) / 2)|) * (fam μ₂).p z)) := by
      refine intervalIntegral.integral_congr fun z hz => ?_
      rw [uIcc_of_le (by linarith [pi_pos])] at hz
      rw [hp_eq_pi z (abs_le.2 hz)]; ring
    rw [hcongr, intervalIntegral.integral_add ((hint_log μ₁ hμ₁_mem).const_mul _) ((hint_log μ₂ hμ₂_mem).const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    ring
  exact ⟨hc0_bd, hc1_bd, hpStrip_eq, htorusU_eq⟩

/-- Uniform `C^k` bounds on `torusU (fam μ)` and `pStrip (fam μ)` over all `μ ∈ (0, μ₀]`. -/
theorem squareFam_torusU_and_pStrip_bounds {a c C μ₀ : ℝ} {fam : ℝ → Profile}
    (hF : SquareFam a c C μ₀ fam) (k : ℕ) :
    ∃ (CU Cp : ℝ), 0 < CU ∧ 0 < Cp ∧
      ∀ μ ∈ Ioc 0 μ₀, ∀ j ≤ k,
        (∀ y : ℝ, |iteratedDeriv j (torusU (fam μ)) y| ≤ CU) ∧
        (∀ y : ℝ, |iteratedDeriv j (pStrip (fam μ)) y| ≤ Cp) := by
  obtain ⟨μ₁, μ₂, Mα, c₀, c₁, hμ₁, hμ₂, hMα, hbasis⟩ := squareFam_two_basis hF
  have hU1 := torusU_contDiff_and_periodic (hF.torus μ₁ hμ₁)
  have hU2 := torusU_contDiff_and_periodic (hF.torus μ₂ hμ₂)
  have hp1 := pStrip_contDiff (hF.torus μ₁ hμ₁)
  have hp2 := pStrip_contDiff (hF.torus μ₂ hμ₂)
  have hbdd_per : ∀ (f : ℝ → ℝ), ContDiff ℝ ∞ f → Function.Periodic f (2 * π) →
      ∃ M > 0, ∀ j ≤ k, ∀ y : ℝ, |iteratedDeriv j f y| ≤ M := fun f hf hper => by
    have hper_j : ∀ j : ℕ, Function.Periodic (iteratedDeriv j f) (2 * π) := fun j => by
      induction j with
      | zero => simpa using hper
      | succ j ih =>
        intro y
        rw [iteratedDeriv_succ]
        have hcomp : (fun t => iteratedDeriv j f (t + 2 * π)) = iteratedDeriv j f := funext ih
        have hd := deriv_comp_add_const (iteratedDeriv j f) (2 * π) y
        rw [← hd, hcomp]
    have hj_bd : ∀ j : Fin (k + 1), ∃ M ≥ 0, ∀ y : ℝ, |iteratedDeriv j.1 f y| ≤ M := fun j => by
      have hc : Continuous (iteratedDeriv j.1 f) := hf.continuous_iteratedDeriv j.1 (by simp : (j.1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))
      obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
        (s := Icc (0 : ℝ) (2 * π)) hc.continuousOn
      refine ⟨max M 0, le_max_right _ _, fun y => ?_⟩
      let y' := toIocMod Real.two_pi_pos 0 y
      have hy' : y' ∈ Icc (0 : ℝ) (2 * π) := by
        have hm := toIocMod_mem_Ioc Real.two_pi_pos 0 y
        simp only [zero_add] at hm; exact ⟨hm.1.le, hm.2⟩
      have heq : iteratedDeriv j.1 f y = iteratedDeriv j.1 f y' := by
        have hsh : y = y' + (toIocDiv Real.two_pi_pos 0 y : ℤ) * (2 * π) := by
          have h := toIocMod_sub_self Real.two_pi_pos 0 y
          dsimp only [y']; rw [zsmul_eq_mul, Int.cast_neg] at h; linarith
        rw [hsh]; exact (hper_j j.1).int_mul _ _
      rw [heq]; exact (hM y' hy').trans (le_max_left _ _)
    choose Mf hMf_nn hMf using hj_bd
    refine ⟨(∑ j : Fin (k + 1), Mf j) + 1, by
      have : 0 ≤ ∑ j : Fin (k + 1), Mf j := Finset.sum_nonneg fun j _ => hMf_nn j
      linarith, fun j hj y => ?_⟩
    have h1 := hMf ⟨j, Nat.lt_succ_of_le hj⟩ y
    have h2 : Mf ⟨j, Nat.lt_succ_of_le hj⟩ ≤ ∑ l : Fin (k + 1), Mf l :=
      Finset.single_le_sum (fun l _ => hMf_nn l) (Finset.mem_univ _)
    linarith
  have hbdd_supp : ∀ (f : ℝ → ℝ), ContDiff ℝ ∞ f → (∀ y, |y| ∉ Ioo a (π - a) → f y = 0) →
      ∃ M > 0, ∀ j ≤ k, ∀ y : ℝ, |iteratedDeriv j f y| ≤ M := fun f hf hzero => by
    have hj_bd : ∀ j : Fin (k + 1), ∃ M ≥ 0, ∀ y : ℝ, |iteratedDeriv j.1 f y| ≤ M := fun j => by
      have hc : Continuous (iteratedDeriv j.1 f) := hf.continuous_iteratedDeriv j.1 (by simp : (j.1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))
      obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
        (s := Icc (-π) π) hc.continuousOn
      refine ⟨max M 0, le_max_right _ _, fun y => ?_⟩
      by_cases hy : |y| ≤ π
      · exact (hM y (abs_le.1 hy)).trans (le_max_left _ _)
      · push Not at hy
        have hopen : IsOpen {t : ℝ | π < |t|} := isOpen_lt continuous_const continuous_abs
        have hev : f =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
          filter_upwards [hopen.mem_nhds hy] with t ht
          exact hzero t fun h => by linarith [h.2, hF.a_pos]
        rw [(hev.iteratedDeriv j.1).eq_of_nhds]
        have hzero_d : iteratedDeriv j.1 (fun _ : ℝ => (0 : ℝ)) y = 0 := by
          cases h : j.1 with
          | zero => simp
          | succ n => simp
        rw [hzero_d, abs_zero]; exact le_max_right _ _
    choose Mf hMf_nn hMf using hj_bd
    refine ⟨(∑ j : Fin (k + 1), Mf j) + 1, by
      have : 0 ≤ ∑ j : Fin (k + 1), Mf j := Finset.sum_nonneg fun j _ => hMf_nn j
      linarith, fun j hj y => ?_⟩
    exact (hMf ⟨j, Nat.lt_succ_of_le hj⟩ y).trans
      ((Finset.single_le_sum (fun l _ => hMf_nn l) (Finset.mem_univ _)).trans (by linarith))
  obtain ⟨MU1, hMU1, hU1_bd⟩ := hbdd_per _ hU1.1 hU1.2
  obtain ⟨MU2, hMU2, hU2_bd⟩ := hbdd_per _ hU2.1 hU2.2
  obtain ⟨Mp1, hMp1, hp1_bd⟩ := hbdd_supp _ hp1 fun y hy => by
    apply pStrip_zero_of_not_mem (hF.torus μ₁ hμ₁)
    rwa [hF.lo_eq μ₁ hμ₁, hF.hi_eq μ₁ hμ₁]
  obtain ⟨Mp2, hMp2, hp2_bd⟩ := hbdd_supp _ hp2 fun y hy => by
    apply pStrip_zero_of_not_mem (hF.torus μ₂ hμ₂)
    rwa [hF.lo_eq μ₂ hμ₂, hF.hi_eq μ₂ hμ₂]
  refine ⟨Mα * (MU1 + MU2) + 1, Mα * (Mp1 + Mp2) + 1, by positivity, by positivity,
    fun μ hμ j hj => ?_⟩
  obtain ⟨hc0, hc1, hp_eq, hU_eq⟩ := hbasis μ hμ
  constructor
  · intro y
    have hfun : torusU (fam μ) = (fun t => c₀ μ * torusU (fam μ₁) t) + (fun t => c₁ μ * torusU (fam μ₂) t) :=
      funext fun t => by simp [hU_eq t]
    rw [hfun, iteratedDeriv_add ((contDiff_const.mul hU1.1).of_le (by simp)).contDiffAt
      ((contDiff_const.mul hU2.1).of_le (by simp)).contDiffAt,
      iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field]
    calc |c₀ μ * iteratedDeriv j (torusU (fam μ₁)) y + c₁ μ * iteratedDeriv j (torusU (fam μ₂)) y|
        ≤ |c₀ μ| * |iteratedDeriv j (torusU (fam μ₁)) y| + |c₁ μ| * |iteratedDeriv j (torusU (fam μ₂)) y| := by
          rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
      _ ≤ Mα * MU1 + Mα * MU2 := add_le_add
          (mul_le_mul hc0 (hU1_bd j hj y) (abs_nonneg _) hMα.le)
          (mul_le_mul hc1 (hU2_bd j hj y) (abs_nonneg _) hMα.le)
      _ ≤ Mα * (MU1 + MU2) + 1 := by linarith
  · intro y
    have hfun : pStrip (fam μ) = (fun t => c₀ μ * pStrip (fam μ₁) t) + (fun t => c₁ μ * pStrip (fam μ₂) t) :=
      funext fun t => by simp [hp_eq t]
    rw [hfun, iteratedDeriv_add ((contDiff_const.mul hp1).of_le (by simp)).contDiffAt
      ((contDiff_const.mul hp2).of_le (by simp)).contDiffAt,
      iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field]
    calc |c₀ μ * iteratedDeriv j (pStrip (fam μ₁)) y + c₁ μ * iteratedDeriv j (pStrip (fam μ₂)) y|
        ≤ |c₀ μ| * |iteratedDeriv j (pStrip (fam μ₁)) y| + |c₁ μ| * |iteratedDeriv j (pStrip (fam μ₂)) y| := by
          rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
      _ ≤ Mα * Mp1 + Mα * Mp2 := add_le_add
          (mul_le_mul hc0 (hp1_bd j hj y) (abs_nonneg _) hMα.le)
          (mul_le_mul hc1 (hp2_bd j hj y) (abs_nonneg _) hMα.le)
      _ ≤ Mα * (Mp1 + Mp2) + 1 := by linarith

/-! ### Section 2: Unified Smooth `2π`-Periodic Ring + Far Kernel `Ψsmooth` -/

/-- Small fixed near cutoff `d₀ = min (a / 4) (1 / 8)`. -/
def dZero (a : ℝ) : ℝ := min (a / 4) (1 / 8)

/-- Large fixed MultiVel cutoff `d₁ = 4 * (π - a + 1)`. -/
def dOne (a : ℝ) : ℝ := 4 * (π - a + 1)

lemma dZero_pos {a : ℝ} (ha : 0 < a) : 0 < dZero a :=
  lt_min (by positivity) (by norm_num)

lemma dZero_lt_quarter (a : ℝ) : dZero a < 1 / 4 :=
  lt_of_le_of_lt (min_le_right _ _) (by norm_num)

lemma dZero_le_a_div_four (a : ℝ) : dZero a ≤ a / 4 :=
  min_le_left _ _

lemma dZero_lt_dOne {a : ℝ} (ha : 0 < a) (ha' : a < π / 4) : dZero a < dOne a := by
  have h1 : dZero a ≤ 1 / 8 := min_le_right _ _
  have h2 : (4 : ℝ) < dOne a := by unfold dOne; linarith [Real.pi_gt_three]
  linarith

/-- Smooth compactly supported ring kernel `Gcut ϱ d₀ - Gcut ϱ d₁`, vanishing near `0`. -/
def Kring (ϱ : GevreyBump) (d₀ d₁ : ℝ) (z : ℝ × ℝ) : ℝ :=
  Gcut ϱ d₀ z - Gcut ϱ d₁ z

lemma Kring_zero_near (ϱ : GevreyBump) {d₀ d₁ : ℝ} (hd₀ : 0 < d₀) (h01 : d₀ ≤ d₁)
    {z : ℝ × ℝ} (hz : |z.1| ≤ d₀ / 2 ∧ |z.2| ≤ d₀ / 2) : Kring ϱ d₀ d₁ z = 0 := by
  unfold Kring Gcut
  have h1 : |z.1 / d₀| ≤ 1 / 2 := by rw [abs_div, abs_of_pos hd₀, div_le_iff₀ hd₀]; linarith [hz.1]
  have h2 : |z.2 / d₀| ≤ 1 / 2 := by rw [abs_div, abs_of_pos hd₀, div_le_iff₀ hd₀]; linarith [hz.2]
  have hd₁ : 0 < d₁ := lt_of_lt_of_le hd₀ h01
  have h3 : |z.1 / d₁| ≤ 1 / 2 := by rw [abs_div, abs_of_pos hd₁, div_le_iff₀ hd₁]; linarith [hz.1, h01]
  have h4 : |z.2 / d₁| ≤ 1 / 2 := by rw [abs_div, abs_of_pos hd₁, div_le_iff₀ hd₁]; linarith [hz.2, h01]
  rw [ϱ.one _ h1, ϱ.one _ h2, ϱ.one _ h3, ϱ.one _ h4, sub_self]

lemma Kring_zero_far (ϱ : GevreyBump) {d₀ d₁ : ℝ} (hd₀ : 0 < d₀) (h01 : d₀ ≤ d₁)
    {z : ℝ × ℝ} (hz : d₁ ≤ |z.1| ∨ d₁ ≤ |z.2|) : Kring ϱ d₀ d₁ z = 0 := by
  obtain ⟨r, hr, hzero⟩ := ϱ.support
  have hd₁ : 0 < d₁ := lt_of_lt_of_le hd₀ h01
  unfold Kring Gcut
  rcases hz with h1 | h2
  · have ha : r ≤ |z.1 / d₀| := le_trans hr.le (by rw [abs_div, abs_of_pos hd₀, le_div_iff₀ hd₀]; linarith)
    have hb : r ≤ |z.1 / d₁| := le_trans hr.le (by rw [abs_div, abs_of_pos hd₁, le_div_iff₀ hd₁]; linarith)
    rw [hzero _ ha, hzero _ hb]; ring
  · have ha : r ≤ |z.2 / d₀| := le_trans hr.le (by rw [abs_div, abs_of_pos hd₀, le_div_iff₀ hd₀]; linarith)
    have hb : r ≤ |z.2 / d₁| := le_trans hr.le (by rw [abs_div, abs_of_pos hd₁, le_div_iff₀ hd₁]; linarith)
    rw [hzero _ ha, hzero _ hb]; ring

lemma Kring_even (ϱ : GevreyBump) (d₀ d₁ : ℝ) (z : ℝ × ℝ) :
    Kring ϱ d₀ d₁ (-z) = Kring ϱ d₀ d₁ z := by
  unfold Kring Gcut
  simp only [Prod.fst_neg, Prod.snd_neg, neg_div, ϱ.even, neg_sq]

lemma Kring_refl_fst (ϱ : GevreyBump) (d₀ d₁ : ℝ) (u v : ℝ) :
    Kring ϱ d₀ d₁ (-u, v) = Kring ϱ d₀ d₁ (u, v) := by
  unfold Kring Gcut
  simp only [neg_div, ϱ.even, neg_sq]

lemma Kring_contDiff (ϱ : GevreyBump) {d₀ d₁ : ℝ} (hd₀ : 0 < d₀) (h01 : d₀ ≤ d₁) :
    ContDiff ℝ ∞ (Kring ϱ d₀ d₁) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : |z.1| < d₀ / 2 ∧ |z.2| < d₀ / 2
  · have hopen : IsOpen {w : ℝ × ℝ | |w.1| < d₀ / 2 ∧ |w.2| < d₀ / 2} :=
      (isOpen_lt (continuous_abs.comp continuous_fst) continuous_const).inter
        (isOpen_lt (continuous_abs.comp continuous_snd) continuous_const)
    have hev : Kring ϱ d₀ d₁ =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
      filter_upwards [hopen.mem_nhds hz] with w hw
      exact Kring_zero_near ϱ hd₀ h01 ⟨hw.1.le, hw.2.le⟩
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · have hsq_pos : 0 < z.1 ^ 2 + z.2 ^ 2 := by
      by_contra hle
      push Not at hle
      have h1 : z.1 = 0 := by nlinarith [sq_nonneg z.1, sq_nonneg z.2]
      have h2 : z.2 = 0 := by nlinarith [sq_nonneg z.1, sq_nonneg z.2]
      exact hz ⟨by rw [h1, abs_zero]; positivity, by rw [h2, abs_zero]; positivity⟩
    have hsqrt : ContDiffAt ℝ ∞ (fun w : ℝ × ℝ => √(w.1 ^ 2 + w.2 ^ 2)) z :=
      ((contDiffAt_fst.pow 2).add (contDiffAt_snd.pow 2)).sqrt hsq_pos.ne'
    have hG_cd : ∀ d : ℝ, ContDiffAt ℝ ∞ (Gcut ϱ d) z := fun d => by
      unfold Gcut
      have hb1 : ContDiffAt ℝ ∞ (fun w : ℝ × ℝ => ϱ.toFun (w.1 / d)) z :=
        (ϱ.smooth.comp (contDiff_fst.div_const d)).contDiffAt
      have hb2 : ContDiffAt ℝ ∞ (fun w : ℝ × ℝ => ϱ.toFun (w.2 / d)) z :=
        (ϱ.smooth.comp (contDiff_snd.div_const d)).contDiffAt
      have hden_ne : 2 * π * √(z.1 ^ 2 + z.2 ^ 2) ≠ 0 := by positivity
      exact (hb1.mul hb2).div (contDiffAt_const.mul hsqrt) hden_ne
    exact (hG_cd d₀).sub (hG_cd d₁)

lemma Kring_bounds (ϱ : GevreyBump) {d₀ d₁ : ℝ} (hd₀ : 0 < d₀) (h01 : d₀ ≤ d₁) (m : ℕ) :
    ∃ C ≥ 0, ∀ k ≤ m, ∀ z : ℝ × ℝ, ‖iteratedFDeriv ℝ k (Kring ϱ d₀ d₁) z‖ ≤ C := by
  have hd₁ : 0 < d₁ := lt_of_lt_of_le hd₀ h01
  have hcd := Kring_contDiff ϱ hd₀ h01
  set B : Set (ℝ × ℝ) := Icc (-d₁) d₁ ×ˢ Icc (-d₁) d₁
  have hB_comp : IsCompact B := isCompact_Icc.prod isCompact_Icc
  have hj : ∀ k : Fin (m + 1), ∃ C ≥ 0, ∀ z : ℝ × ℝ, ‖iteratedFDeriv ℝ k.1 (Kring ϱ d₀ d₁) z‖ ≤ C := fun k => by
    obtain ⟨M, hM⟩ := hB_comp.exists_bound_of_continuousOn
      (hcd.continuous_iteratedFDeriv (by simp)).continuousOn
    refine ⟨max M 0, le_max_right _ _, fun z => ?_⟩
    by_cases hz : z ∈ B
    · exact (hM z hz).trans (le_max_left _ _)
    · have hout : d₁ < |z.1| ∨ d₁ < |z.2| := by
        simp only [B, mem_prod, mem_Icc, not_and_or, not_le] at hz
        rcases hz with (h | h) | (h | h)
        · left; rw [abs_of_neg (by linarith)]; linarith
        · left; rw [abs_of_pos (by linarith)]; linarith
        · right; rw [abs_of_neg (by linarith)]; linarith
        · right; rw [abs_of_pos (by linarith)]; linarith
      have hopen : IsOpen {w : ℝ × ℝ | d₁ < |w.1| ∨ d₁ < |w.2|} :=
        (isOpen_lt continuous_const (continuous_abs.comp continuous_fst)).union
          (isOpen_lt continuous_const (continuous_abs.comp continuous_snd))
      have hev : Kring ϱ d₀ d₁ =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
        filter_upwards [hopen.mem_nhds hout] with w hw
        exact Kring_zero_far ϱ hd₀ h01 (hw.imp le_of_lt le_of_lt)
      rw [(hev.iteratedFDeriv ℝ k.1).eq_of_nhds]
      rcases Nat.eq_zero_or_pos k.1 with hk0 | hkpos
      · simp
      · rw [congrFun (iteratedFDeriv_const_of_ne hkpos.ne' (0 : ℝ)) z, Pi.zero_apply, norm_zero]
        exact le_max_right _ _
  choose Ck hCk_nn hCk using hj
  refine ⟨∑ k : Fin (m + 1), Ck k, Finset.sum_nonneg fun k _ => hCk_nn k, fun k hk z => ?_⟩
  exact (hCk ⟨k, Nat.lt_succ_of_le hk⟩ z).trans
    (Finset.single_le_sum (fun l _ => hCk_nn l) (Finset.mem_univ _))

/-- Vertical antiderivative `Φring ϱ d₀ d₁ (u, v) = ∫ s in 0..v, Kring ϱ d₀ d₁ (u, s)`. -/
def Φring (ϱ : GevreyBump) (d₀ d₁ : ℝ) (z : ℝ × ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..z.2, Kring ϱ d₀ d₁ (z.1, s)

lemma Φring_eq_mul_integral (ϱ : GevreyBump) (d₀ d₁ : ℝ) (z : ℝ × ℝ) :
    Φring ϱ d₀ d₁ z = z.2 * ∫ t in (0 : ℝ)..1, Kring ϱ d₀ d₁ (z.1, z.2 * t) := by
  unfold Φring
  by_cases hz2 : z.2 = 0
  · simp [hz2]
  · have h := intervalIntegral.integral_comp_mul_left (fun s => Kring ϱ d₀ d₁ (z.1, s))
      (a := (0 : ℝ)) (b := 1) hz2
    simp only [mul_zero, mul_one, smul_eq_mul] at h
    have h' := congrArg (z.2 * ·) h
    rw [← mul_assoc, mul_inv_cancel₀ hz2, one_mul] at h'
    exact h'.symm

lemma hasDerivAt_Φring_snd (ϱ : GevreyBump) {d₀ d₁ : ℝ} (hd₀ : 0 < d₀) (h01 : d₀ ≤ d₁)
    (u v : ℝ) :
    HasDerivAt (fun s => Φring ϱ d₀ d₁ (u, s)) (Kring ϱ d₀ d₁ (u, v)) v := by
  have hc : Continuous (fun s => Kring ϱ d₀ d₁ (u, s)) :=
    (Kring_contDiff ϱ hd₀ h01).continuous.comp (continuous_const.prodMk continuous_id)
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 v)
    (hc.stronglyMeasurableAtFilter volume (𝓝 v)) hc.continuousAt

lemma Φring_zero_far_fst (ϱ : GevreyBump) {d₀ d₁ : ℝ} (hd₀ : 0 < d₀) (h01 : d₀ ≤ d₁)
    {z : ℝ × ℝ} (hz : d₁ ≤ |z.1|) : Φring ϱ d₀ d₁ z = 0 := by
  unfold Φring
  have h0 : ∀ s, Kring ϱ d₀ d₁ (z.1, s) = 0 := fun s => Kring_zero_far ϱ hd₀ h01 (Or.inl hz)
  simp [h0]

lemma Φring_refl_fst (ϱ : GevreyBump) (d₀ d₁ : ℝ) (u v : ℝ) :
    Φring ϱ d₀ d₁ (-u, v) = Φring ϱ d₀ d₁ (u, v) := by
  unfold Φring
  exact intervalIntegral.integral_congr fun s _ => Kring_refl_fst ϱ d₀ d₁ u s

lemma Φring_odd (ϱ : GevreyBump) (d₀ d₁ : ℝ) (z : ℝ × ℝ) :
    Φring ϱ d₀ d₁ (-z) = -Φring ϱ d₀ d₁ z := by
  unfold Φring
  simp only [Prod.fst_neg, Prod.snd_neg]
  have hch := intervalIntegral.integral_comp_neg (fun s => Kring ϱ d₀ d₁ (-z.1, s)) (a := (0 : ℝ)) (b := z.2)
  rw [neg_zero, intervalIntegral.integral_symm (a := 0) (b := -z.2)] at hch
  have h1 : ∀ s, Kring ϱ d₀ d₁ (-z.1, -s) = Kring ϱ d₀ d₁ (z.1, s) := fun s => by
    simpa only [Prod.neg_mk] using Kring_even ϱ d₀ d₁ (z.1, s)
  simp_rw [h1] at hch
  linarith

lemma Φring_contDiff_and_bounds (ϱ : GevreyBump) {d₀ d₁ : ℝ} (hd₀ : 0 < d₀) (h01 : d₀ ≤ d₁) :
    ContDiff ℝ ∞ (Φring ϱ d₀ d₁) ∧
    ∀ (m : ℕ) (R : ℝ), 0 ≤ R →
      ∃ C ≥ 0, ∀ k ≤ m, ∀ z : ℝ × ℝ, |z.2| ≤ R → ‖iteratedFDeriv ℝ k (Φring ϱ d₀ d₁) z‖ ≤ C := by
  have hK_cd := Kring_contDiff ϱ hd₀ h01
  let Ψ : ℝ × (ℝ × ℝ) → ℝ := fun p => Kring ϱ d₀ d₁ (p.2.1, p.2.2 * p.1)
  have hΨ_cd : ContDiff ℝ ∞ Ψ :=
    hK_cd.comp ((contDiff_fst.comp contDiff_snd).prodMk ((contDiff_snd.comp contDiff_snd).mul contDiff_fst))
  have hΨ_bdd : ∀ k : ℕ, ∃ C ≥ 0, ∀ θ ∈ Icc (0 : ℝ) 1, ∀ z : ℝ × ℝ,
      ‖iteratedFDeriv ℝ k (fun y => Ψ (θ, y)) z‖ ≤ C := fun k => by
    obtain ⟨CK, hCK_nn, hCK⟩ := Kring_bounds ϱ hd₀ h01 k
    refine ⟨CK, hCK_nn, fun θ hθ z => ?_⟩
    let L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (θ • ContinuousLinearMap.snd ℝ ℝ ℝ)
    have hcomp : (fun y : ℝ × ℝ => Ψ (θ, y)) = Kring ϱ d₀ d₁ ∘ L := funext fun y => by
      simp [Ψ, L, mul_comm]
    rw [hcomp, L.iteratedFDeriv_comp_right (hK_cd.of_le (by simp)) z le_rfl]
    have hLn : ‖L‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
      rw [one_mul, Prod.norm_def, Prod.norm_def]
      change max |v.1| |θ * v.2| ≤ max |v.1| |v.2|
      rw [abs_mul, abs_of_nonneg hθ.1]
      exact max_le (le_max_left _ _) ((mul_le_of_le_one_left (abs_nonneg _) hθ.2).trans (le_max_right _ _))
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    have hprod : ∏ _i : Fin k, ‖L‖ ≤ 1 := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact pow_le_one₀ (norm_nonneg _) hLn
    calc ‖iteratedFDeriv ℝ k (Kring ϱ d₀ d₁) (L z)‖ * ∏ _i : Fin k, ‖L‖
        ≤ CK * 1 := mul_le_mul (hCK k le_rfl _) hprod (Finset.prod_nonneg fun _ _ => norm_nonneg _) hCK_nn
      _ = CK := mul_one _
  have hint := contDiff_integral_unit_interval hΨ_cd hΨ_bdd
  have hΦ_eq : Φring ϱ d₀ d₁ = fun z => z.2 * ∫ θ in (0 : ℝ)..1, Ψ (θ, z) :=
    funext (Φring_eq_mul_integral ϱ d₀ d₁)
  have hΦ_cd : ContDiff ℝ ∞ (Φring ϱ d₀ d₁) := by
    rw [hΦ_eq]; exact contDiff_snd.mul hint.1
  refine ⟨hΦ_cd, fun m R hR => ?_⟩
  have hd₁ : 0 < d₁ := lt_of_lt_of_le hd₀ h01
  set B : Set (ℝ × ℝ) := Icc (-d₁) d₁ ×ˢ Icc (-R) R
  have hB_comp : IsCompact B := isCompact_Icc.prod isCompact_Icc
  have hj : ∀ k : Fin (m + 1), ∃ C ≥ 0, ∀ z : ℝ × ℝ, |z.2| ≤ R → ‖iteratedFDeriv ℝ k.1 (Φring ϱ d₀ d₁) z‖ ≤ C := fun k => by
    obtain ⟨M, hM⟩ := hB_comp.exists_bound_of_continuousOn
      (hΦ_cd.continuous_iteratedFDeriv (by simp)).continuousOn
    refine ⟨max M 0, le_max_right _ _, fun z hz2 => ?_⟩
    by_cases hz1 : |z.1| ≤ d₁
    · exact (hM z ⟨abs_le.1 hz1, abs_le.1 hz2⟩).trans (le_max_left _ _)
    · push Not at hz1
      have hopen : IsOpen {w : ℝ × ℝ | d₁ < |w.1|} :=
        isOpen_lt continuous_const (continuous_abs.comp continuous_fst)
      have hev : Φring ϱ d₀ d₁ =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
        filter_upwards [hopen.mem_nhds hz1] with w hw
        exact Φring_zero_far_fst ϱ hd₀ h01 hw.le
      rw [(hev.iteratedFDeriv ℝ k.1).eq_of_nhds]
      rcases Nat.eq_zero_or_pos k.1 with hk0 | hkpos
      · simp
      · rw [congrFun (iteratedFDeriv_const_of_ne hkpos.ne' (0 : ℝ)) z, Pi.zero_apply, norm_zero]
        exact le_max_right _ _
  choose Ck hCk_nn hCk using hj
  refine ⟨∑ k : Fin (m + 1), Ck k, Finset.sum_nonneg fun k _ => hCk_nn k, fun k hk z hz2 => ?_⟩
  exact (hCk ⟨k, Nat.lt_succ_of_le hk⟩ z hz2).trans
    (Finset.single_le_sum (fun l _ => hCk_nn l) (Finset.mem_univ _))

/-- Horizontal derivative `∂_u Φring ϱ d₀ d₁ (u, v)` appearing after x-IBP of the ring vertical velocity. -/
def dxΦring (ϱ : GevreyBump) (d₀ d₁ : ℝ) (z : ℝ × ℝ) : ℝ :=
  deriv (fun u => Φring ϱ d₀ d₁ (u, z.2)) z.1

lemma dxΦring_eq_fderiv (ϱ : GevreyBump) {d₀ d₁ : ℝ} (hd₀ : 0 < d₀) (h01 : d₀ ≤ d₁)
    (z : ℝ × ℝ) :
    dxΦring ϱ d₀ d₁ z = fderiv ℝ (Φring ϱ d₀ d₁) z (1, 0) := by
  have hfd := ((Φring_contDiff_and_bounds ϱ hd₀ h01).1.differentiable (by simp) z).hasFDerivAt
  have hd : HasDerivAt (fun u : ℝ => (u, z.2)) (1, 0) z.1 :=
    (hasDerivAt_id z.1).prodMk (hasDerivAt_const z.1 z.2)
  exact (hfd.comp_hasDerivAt z.1 hd).deriv

lemma dxΦring_contDiff_and_bounds (ϱ : GevreyBump) {d₀ d₁ : ℝ} (hd₀ : 0 < d₀) (h01 : d₀ ≤ d₁) :
    ContDiff ℝ ∞ (dxΦring ϱ d₀ d₁) ∧
    ∀ (m : ℕ) (R : ℝ), 0 ≤ R →
      ∃ C ≥ 0, ∀ k ≤ m, ∀ z : ℝ × ℝ, |z.2| ≤ R → ‖iteratedFDeriv ℝ k (dxΦring ϱ d₀ d₁) z‖ ≤ C := by
  obtain ⟨hΦ_cd, hΦ_bd⟩ := Φring_contDiff_and_bounds ϱ hd₀ h01
  have hfun : dxΦring ϱ d₀ d₁ = fun z => fderiv ℝ (Φring ϱ d₀ d₁) z (1, 0) :=
    funext (dxΦring_eq_fderiv ϱ hd₀ h01)
  have hcd : ContDiff ℝ ∞ (dxΦring ϱ d₀ d₁) := by
    rw [hfun]
    exact (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).contDiff.comp (hΦ_cd.fderiv_right (by simp))
  refine ⟨hcd, fun m R hR => ?_⟩
  obtain ⟨C, hC_nn, hC⟩ := hΦ_bd (m + 1) R hR
  refine ⟨C, hC_nn, fun k hk z hz2 => ?_⟩
  rw [hfun]
  let ev : ((ℝ × ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))
  have hev_n : ‖ev‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun L => ?_
    rw [one_mul]; exact (L.le_opNorm (1, 0)).trans (by simp [Prod.norm_def])
  change ‖iteratedFDeriv ℝ k (ev ∘ fderiv ℝ (Φring ϱ d₀ d₁)) z‖ ≤ C
  have hfd_cd : ContDiffAt ℝ k (fderiv ℝ (Φring ϱ d₀ d₁)) z :=
    (hΦ_cd.fderiv_right (by simp : (∞ : WithTop ℕ∞) + 1 ≤ (∞ : WithTop ℕ∞))).contDiffAt.of_le (by simp)
  rw [ev.iteratedFDeriv_comp_left hfd_cd le_rfl]
  refine (ev.norm_compContinuousMultilinearMap_le _).trans ?_
  calc ‖ev‖ * ‖iteratedFDeriv ℝ k (fderiv ℝ (Φring ϱ d₀ d₁)) z‖
      ≤ 1 * ‖iteratedFDeriv ℝ (k + 1) (Φring ϱ d₀ d₁) z‖ := by
        rw [norm_iteratedFDeriv_fderiv]
        exact mul_le_mul_of_nonneg_right hev_n (norm_nonneg _)
    _ = ‖iteratedFDeriv ℝ (k + 1) (Φring ϱ d₀ d₁) z‖ := one_mul _
    _ ≤ C := hC (k + 1) (by omega) z hz2

lemma dxΦring_zero_far_fst (ϱ : GevreyBump) {d₀ d₁ : ℝ} (hd₀ : 0 < d₀) (h01 : d₀ ≤ d₁)
    {z : ℝ × ℝ} (hz : d₁ < |z.1|) : dxΦring ϱ d₀ d₁ z = 0 := by
  unfold dxΦring
  have hopen : IsOpen {u : ℝ | d₁ < |u|} := isOpen_lt continuous_const continuous_abs
  have hev : (fun u => Φring ϱ d₀ d₁ (u, z.2)) =ᶠ[𝓝 z.1] fun _ => (0 : ℝ) := by
    filter_upwards [hopen.mem_nhds hz] with u hu
    exact Φring_zero_far_fst ϱ hd₀ h01 hu.le
  rw [hev.deriv_eq, deriv_const]

lemma dxΦring_even (ϱ : GevreyBump) {d₀ d₁ : ℝ} (hd₀ : 0 < d₀) (h01 : d₀ ≤ d₁)
    (z : ℝ × ℝ) : dxΦring ϱ d₀ d₁ (-z) = dxΦring ϱ d₀ d₁ z := by
  unfold dxΦring
  simp only [Prod.fst_neg, Prod.snd_neg]
  have hdiff : HasDerivAt (fun u => Φring ϱ d₀ d₁ (u, z.2))
      (fderiv ℝ (Φring ϱ d₀ d₁) (z.1, z.2) (1, 0)) z.1 := by
    have h1 := ((Φring_contDiff_and_bounds ϱ hd₀ h01).1.differentiable (by simp) (z.1, z.2)).hasFDerivAt
    have h2 : HasDerivAt (fun u : ℝ => (u, z.2)) (1, 0) z.1 :=
      (hasDerivAt_id z.1).prodMk (hasDerivAt_const z.1 z.2)
    exact h1.comp_hasDerivAt z.1 h2
  have hfun : (fun u => Φring ϱ d₀ d₁ (u, -z.2)) = fun u => -Φring ϱ d₀ d₁ (-u, z.2) := by
    ext u; have := Φring_odd ϱ d₀ d₁ (-u, z.2); simpa using this
  rw [hfun]
  have h1 : HasDerivAt (fun u => -Φring ϱ d₀ d₁ (-u, z.2))
      (-(fderiv ℝ (Φring ϱ d₀ d₁) (z.1, z.2) (1, 0) * (-1))) (-z.1) := by
    have hdiff' : HasDerivAt (fun u => Φring ϱ d₀ d₁ (u, z.2))
        (fderiv ℝ (Φring ϱ d₀ d₁) (z.1, z.2) (1, 0)) (-(-z.1)) := by simpa only [neg_neg] using hdiff
    exact (hdiff'.comp (-z.1) (hasDerivAt_neg (-z.1))).neg
  rw [h1.deriv, hdiff.deriv]; ring

lemma dxΦring_odd_fst (ϱ : GevreyBump) {d₀ d₁ : ℝ} (hd₀ : 0 < d₀) (h01 : d₀ ≤ d₁)
    (u v : ℝ) : dxΦring ϱ d₀ d₁ (-u, v) = -dxΦring ϱ d₀ d₁ (u, v) := by
  unfold dxΦring
  have hdiff : HasDerivAt (fun t => Φring ϱ d₀ d₁ (t, v))
      (fderiv ℝ (Φring ϱ d₀ d₁) (u, v) (1, 0)) u := by
    have h1 := ((Φring_contDiff_and_bounds ϱ hd₀ h01).1.differentiable (by simp) (u, v)).hasFDerivAt
    have h2 : HasDerivAt (fun t : ℝ => (t, v)) (1, 0) u :=
      (hasDerivAt_id u).prodMk (hasDerivAt_const u v)
    exact h1.comp_hasDerivAt u h2
  have hfun : (fun t => Φring ϱ d₀ d₁ (t, v)) = fun t => Φring ϱ d₀ d₁ (-t, v) :=
    funext fun t => (Φring_refl_fst ϱ d₀ d₁ t v).symm
  have h1 : HasDerivAt (fun t => Φring ϱ d₀ d₁ (-t, v))
      (fderiv ℝ (Φring ϱ d₀ d₁) (u, v) (1, 0) * (-1)) (-u) := by
    have hdiff' : HasDerivAt (fun t => Φring ϱ d₀ d₁ (t, v))
        (fderiv ℝ (Φring ϱ d₀ d₁) (u, v) (1, 0)) (-(-u)) := by simpa only [neg_neg] using hdiff
    exact hdiff'.comp (-u) (hasDerivAt_neg (-u))
  rw [show deriv (fun t => Φring ϱ d₀ d₁ (t, v)) (-u) = deriv (fun t => Φring ϱ d₀ d₁ (-t, v)) (-u) from by
    conv_lhs => rw [hfun], h1.deriv, hdiff.deriv]; ring

/-- Periodization window `N_ring(d₁) = ⌈d₁ / (2π)⌉₊ + 2` for folding `Kring` / `dxΦring` to `[-π, π]`. -/
def ringPeriodN (d₁ : ℝ) : ℕ := ⌈d₁ / (2 * π)⌉₊ + 2

/-- `2π`-periodization of any compactly supported function `g` in `|u| ≤ d₁`:
`∑_{n = -N}^{N} g(u + 2π n, v)` agrees with the infinite periodization `∑'_{n : ℤ} g(u + 2π n, v)`
for `|u| ≤ 2π` (and in fact we define the globally `2π`-periodic version via `toIocMod`)! -/
def ringPerSum (d₁ : ℝ) (g : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc (-(ringPeriodN d₁ : ℤ)) (ringPeriodN d₁),
    g (toIocMod Real.two_pi_pos (-π) z.1 + 2 * π * (n : ℝ), z.2)

/-- For any `g` vanishing for `|u| > d₁`, `ringPerSum d₁ g` is `2π`-periodic in `z.1`,
and agrees locally near any `z₀` with a finite shift sum (hence inherits `ContDiff ℝ ∞` and bounds!). -/
lemma ringPerSum_eq_shift_sum {d₁ : ℝ} (hd₁ : 0 < d₁) {g : ℝ × ℝ → ℝ}
    (hg_supp : ∀ z : ℝ × ℝ, d₁ < |z.1| → g z = 0) (k₀ : ℤ) {z : ℝ × ℝ}
    (hz : |z.1 - 2 * π * (k₀ : ℝ)| ≤ 2 * π) :
    ringPerSum d₁ g z =
      ∑ n ∈ Finset.Icc (-(ringPeriodN d₁ : ℤ) - k₀) ((ringPeriodN d₁ : ℤ) - k₀),
        g (z.1 + 2 * π * (n : ℝ), z.2) := by
  have h2pi : (0 : ℝ) < 2 * π := Real.two_pi_pos
  set m : ℤ := toIocDiv h2pi (-π) z.1
  have hu_eq : toIocMod h2pi (-π) z.1 = z.1 - 2 * π * (m : ℝ) := by
    have h := toIocMod_sub_self h2pi (-π) z.1
    rw [zsmul_eq_mul, Int.cast_neg] at h; linarith
  have hu_mem : |toIocMod h2pi (-π) z.1| ≤ π := by
    have h := toIocMod_mem_Ioc h2pi (-π) z.1
    rw [show -π + 2 * π = π by ring] at h
    exact abs_le.2 ⟨h.1.le, h.2⟩
  -- Compare `∑_{n ∈ [-N, N]} g(z.1 + 2π(n - m))` with `∑_{n' ∈ [-N - k₀, N - k₀]} g(z.1 + 2π n')`:
  -- both equal `∑_{j ∈ [-M, M]} g(z.1 + 2π j)` for any huge `M` because all nonzero terms satisfy `|z.1 + 2π j| ≤ d₁`!
  have hnonzero : ∀ j : ℤ, g (z.1 + 2 * π * (j : ℝ), z.2) ≠ 0 →
      (-(ringPeriodN d₁ : ℤ) ≤ j + m ∧ j + m ≤ (ringPeriodN d₁ : ℤ)) ∧
      (-(ringPeriodN d₁ : ℤ) - k₀ ≤ j ∧ j ≤ (ringPeriodN d₁ : ℤ) - k₀) := by
    intro j hj
    have hle : |z.1 + 2 * π * (j : ℝ)| ≤ d₁ := by
      by_contra hgt; push Not at hgt; exact hj (hg_supp _ hgt)
    have hN_ge : d₁ / (2 * π) + 2 ≤ (ringPeriodN d₁ : ℝ) := by
      unfold ringPeriodN; push_cast; linarith [Nat.le_ceil (d₁ / (2 * π))]
    have hjm_abs : |((j + m : ℤ) : ℝ)| ≤ (ringPeriodN d₁ : ℝ) := by
      have h1 : 2 * π * |((j + m : ℤ) : ℝ)| ≤ d₁ + π := by
        have heq : 2 * π * ((j + m : ℤ) : ℝ) = (z.1 + 2 * π * (j : ℝ)) - toIocMod h2pi (-π) z.1 := by
          push_cast; rw [hu_eq]; ring
        calc 2 * π * |((j + m : ℤ) : ℝ)| = |2 * π * ((j + m : ℤ) : ℝ)| := by rw [abs_mul, abs_of_pos h2pi]
          _ = |(z.1 + 2 * π * (j : ℝ)) - toIocMod h2pi (-π) z.1| := by rw [heq]
          _ ≤ |z.1 + 2 * π * (j : ℝ)| + |toIocMod h2pi (-π) z.1| := abs_sub _ _
          _ ≤ d₁ + π := add_le_add hle hu_mem
      have h2 : |((j + m : ℤ) : ℝ)| ≤ d₁ / (2 * π) + 1 / 2 := by
        rw [show d₁ / (2 * π) + 1 / 2 = (d₁ + π) / (2 * π) by field_simp [pi_pos.ne']]
        exact (le_div_iff₀' h2pi).2 h1
      linarith
    have hjk_abs : |((j + k₀ : ℤ) : ℝ)| ≤ (ringPeriodN d₁ : ℝ) := by
      have h1 : 2 * π * |((j + k₀ : ℤ) : ℝ)| ≤ d₁ + 2 * π := by
        have heq : 2 * π * ((j + k₀ : ℤ) : ℝ) = (z.1 + 2 * π * (j : ℝ)) - (z.1 - 2 * π * (k₀ : ℝ)) := by
          push_cast; ring
        calc 2 * π * |((j + k₀ : ℤ) : ℝ)| = |2 * π * ((j + k₀ : ℤ) : ℝ)| := by rw [abs_mul, abs_of_pos h2pi]
          _ = |(z.1 + 2 * π * (j : ℝ)) - (z.1 - 2 * π * (k₀ : ℝ))| := by rw [heq]
          _ ≤ |z.1 + 2 * π * (j : ℝ)| + |z.1 - 2 * π * (k₀ : ℝ)| := abs_sub _ _
          _ ≤ d₁ + 2 * π := add_le_add hle hz
      have h2 : |((j + k₀ : ℤ) : ℝ)| ≤ d₁ / (2 * π) + 1 := by
        rw [show d₁ / (2 * π) + 1 = (d₁ + 2 * π) / (2 * π) by field_simp [pi_pos.ne']]
        exact (le_div_iff₀' h2pi).2 h1
      linarith
    have hjm_int : -(ringPeriodN d₁ : ℤ) ≤ j + m ∧ j + m ≤ (ringPeriodN d₁ : ℤ) := by
      have ⟨a1, a2⟩ := abs_le.1 hjm_abs
      exact ⟨by exact_mod_cast a1, by exact_mod_cast a2⟩
    have hjk_int : -(ringPeriodN d₁ : ℤ) ≤ j + k₀ ∧ j + k₀ ≤ (ringPeriodN d₁ : ℤ) := by
      have ⟨a1, a2⟩ := abs_le.1 hjk_abs
      exact ⟨by exact_mod_cast a1, by exact_mod_cast a2⟩
    exact ⟨hjm_int, by omega, by omega⟩
  unfold ringPerSum
  have hshift1 : ∑ n ∈ Finset.Icc (-(ringPeriodN d₁ : ℤ)) (ringPeriodN d₁),
      g (toIocMod h2pi (-π) z.1 + 2 * π * (n : ℝ), z.2) =
      ∑ j ∈ Finset.Icc (-(ringPeriodN d₁ : ℤ) - m) ((ringPeriodN d₁ : ℤ) - m),
        g (z.1 + 2 * π * (j : ℝ), z.2) := by
    refine Finset.sum_bij (fun n _ => n - m) ?_ ?_ ?_ ?_
    · intro n hn; simp only [Finset.mem_Icc] at hn ⊢; omega
    · intro n₁ _ n₂ _ h; omega
    · intro j hj; refine ⟨j + m, ?_, by omega⟩; simp only [Finset.mem_Icc] at hj ⊢; omega
    · intro n _; congr 1; ext
      · rw [hu_eq]; push_cast; ring
      · rfl
  rw [hshift1]
  set S₁ := Finset.Icc (-(ringPeriodN d₁ : ℤ) - m) ((ringPeriodN d₁ : ℤ) - m)
  set S₂ := Finset.Icc (-(ringPeriodN d₁ : ℤ) - k₀) ((ringPeriodN d₁ : ℤ) - k₀)
  have hsub1 : ∑ j ∈ S₁, g (z.1 + 2 * π * (j : ℝ), z.2) =
      ∑ j ∈ S₁ ∪ S₂, g (z.1 + 2 * π * (j : ℝ), z.2) := by
    refine Finset.sum_subset Finset.subset_union_left fun j _ hnot => ?_
    by_contra hne
    have hm := (hnonzero j hne).1
    exact hnot (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
  have hsub2 : ∑ j ∈ S₂, g (z.1 + 2 * π * (j : ℝ), z.2) =
      ∑ j ∈ S₁ ∪ S₂, g (z.1 + 2 * π * (j : ℝ), z.2) := by
    refine Finset.sum_subset Finset.subset_union_right fun j _ hnot => ?_
    by_contra hne
    have hk := (hnonzero j hne).2
    exact hnot (Finset.mem_Icc.2 hk)
  rw [hsub1, hsub2]

lemma ringPerSum_per_fst (d₁ : ℝ) (g : ℝ × ℝ → ℝ) (u v : ℝ) :
    ringPerSum d₁ g (u + 2 * π, v) = ringPerSum d₁ g (u, v) := by
  unfold ringPerSum
  simp only [toIocMod_add_right]

lemma ringPerSum_contDiff_and_bounds {d₁ : ℝ} (hd₁ : 0 < d₁) {g : ℝ × ℝ → ℝ}
    (hg_cd : ContDiff ℝ ∞ g) (hg_supp : ∀ z : ℝ × ℝ, d₁ < |z.1| → g z = 0)
    (hg_bd : ∀ (m : ℕ) (R : ℝ), 0 ≤ R →
      ∃ C ≥ 0, ∀ k ≤ m, ∀ z : ℝ × ℝ, |z.2| ≤ R → ‖iteratedFDeriv ℝ k g z‖ ≤ C) :
    ContDiff ℝ ∞ (ringPerSum d₁ g) ∧
    ∀ (m : ℕ) (R : ℝ), 0 ≤ R →
      ∃ C ≥ 0, ∀ k ≤ m, ∀ z : ℝ × ℝ, |z.2| ≤ R → ‖iteratedFDeriv ℝ k (ringPerSum d₁ g) z‖ ≤ C := by
  have h2pi : (0 : ℝ) < 2 * π := Real.two_pi_pos
  have hloc : ∀ z₀ : ℝ × ℝ, ∃ k₀ : ℤ,
      ringPerSum d₁ g =ᶠ[𝓝 z₀] fun z =>
        ∑ n ∈ Finset.Icc (-(ringPeriodN d₁ : ℤ) - k₀) ((ringPeriodN d₁ : ℤ) - k₀),
          g (z.1 + 2 * π * (n : ℝ), z.2) := fun z₀ => by
    let k₀ : ℤ := toIocDiv h2pi (-π) z₀.1
    have h0 : |z₀.1 - 2 * π * (k₀ : ℝ)| ≤ π := by
      have hu := toIocMod_mem_Ioc h2pi (-π) z₀.1
      rw [show -π + 2 * π = π by ring] at hu
      have heq := toIocMod_sub_self h2pi (-π) z₀.1
      rw [zsmul_eq_mul, Int.cast_neg] at heq
      have : z₀.1 - 2 * π * (k₀ : ℝ) = toIocMod h2pi (-π) z₀.1 := by dsimp only [k₀]; linarith
      rw [this]; exact abs_le.2 ⟨hu.1.le, hu.2⟩
    refine ⟨k₀, ?_⟩
    have hopen : IsOpen {z : ℝ × ℝ | |z.1 - 2 * π * (k₀ : ℝ)| < 2 * π} :=
      isOpen_lt (continuous_abs.comp (continuous_fst.sub continuous_const)) continuous_const
    filter_upwards [hopen.mem_nhds (lt_of_le_of_lt h0 (by linarith [pi_pos] : π < 2 * π))] with z hz
    exact ringPerSum_eq_shift_sum hd₁ hg_supp k₀ hz.le
  have hcd : ContDiff ℝ ∞ (ringPerSum d₁ g) := by
    rw [contDiff_iff_contDiffAt]
    intro z₀
    obtain ⟨k₀, hev⟩ := hloc z₀
    refine ContDiffAt.congr_of_eventuallyEq ?_ hev
    exact (ContDiff.sum fun n _ =>
      hg_cd.comp ((contDiff_fst.add contDiff_const).prodMk contDiff_snd)).contDiffAt
  refine ⟨hcd, fun m R hR => ?_⟩
  obtain ⟨Cg, hCg_nn, hCg⟩ := hg_bd m R hR
  refine ⟨(2 * (ringPeriodN d₁ : ℝ) + 1) * Cg, by positivity, fun k hk z₀ hz2 => ?_⟩
  obtain ⟨k₀, hev⟩ := hloc z₀
  rw [(hev.iteratedFDeriv ℝ k).eq_of_nhds]
  set S := Finset.Icc (-(ringPeriodN d₁ : ℤ) - k₀) ((ringPeriodN d₁ : ℤ) - k₀)
  have hsum_fd : iteratedFDeriv ℝ k (fun z : ℝ × ℝ => ∑ n ∈ S, g (z.1 + 2 * π * (n : ℝ), z.2)) z₀ =
      ∑ n ∈ S, iteratedFDeriv ℝ k (fun z : ℝ × ℝ => g (z.1 + 2 * π * (n : ℝ), z.2)) z₀ := by
    have h1 : (fun z : ℝ × ℝ => ∑ n ∈ S, g (z.1 + 2 * π * (n : ℝ), z.2)) =
        ∑ n ∈ S, fun z : ℝ × ℝ => g (z.1 + 2 * π * (n : ℝ), z.2) := by
      ext z; simp
    rw [h1]
    exact iteratedFDeriv_sum_apply fun n _ =>
      (hg_cd.comp ((contDiff_fst.add contDiff_const).prodMk contDiff_snd)).contDiffAt.of_le (by simp)
  rw [hsum_fd]
  have hcard : (S.card : ℝ) = 2 * (ringPeriodN d₁ : ℝ) + 1 := by
    have hnat : S.card = 2 * ringPeriodN d₁ + 1 := by
      dsimp only [S]; rw [Int.card_Icc]; omega
    rw [hnat]; push_cast; ring
  calc ‖∑ n ∈ S, iteratedFDeriv ℝ k (fun z : ℝ × ℝ => g (z.1 + 2 * π * (n : ℝ), z.2)) z₀‖
      ≤ ∑ n ∈ S, ‖iteratedFDeriv ℝ k (fun z : ℝ × ℝ => g (z.1 + 2 * π * (n : ℝ), z.2)) z₀‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _n ∈ S, Cg := Finset.sum_le_sum fun n _ => by
        have htr : (fun z : ℝ × ℝ => g (z.1 + 2 * π * (n : ℝ), z.2)) =
            fun z => g (z + (2 * π * (n : ℝ), 0)) := funext fun z => by congr 1; ext <;> simp
        rw [htr, iteratedFDeriv_comp_add_right]
        exact hCg k hk (z₀ + (2 * π * (n : ℝ), 0)) (by simpa using hz2)
    _ = (S.card : ℝ) * Cg := by simp
    _ = (2 * (ringPeriodN d₁ : ℝ) + 1) * Cg := by rw [hcard]

/-- Integral folding identity: for `g` supported in `|u| ≤ d₁` and `2π`-periodic `F`,
`∫ x' : ℝ, g (a₁ - x', v + F x') = ∫ x' in (-π)..π, ringPerSum d₁ g (a₁ - x', v + F x')`. -/
lemma integral_real_eq_interval_ringPerSum {d₁ : ℝ} (hd₁ : 0 < d₁) {g : ℝ × ℝ → ℝ}
    (hg_cont : Continuous g) (hg_supp : ∀ z : ℝ × ℝ, d₁ < |z.1| → g z = 0)
    {F : ℝ → ℝ} (hF_cont : Continuous F) (hF_per : Function.Periodic F (2 * π)) (a₁ v : ℝ) :
    (∫ x' : ℝ, g (a₁ - x', v + F x')) =
      ∫ x' in (-π)..π, ringPerSum d₁ g (a₁ - x', v + F x') := by
  have h2pi : (0 : ℝ) < 2 * π := Real.two_pi_pos
  have hpi_le : -π ≤ π := by linarith [pi_pos]
  -- Choose `M` large enough so `|a₁ - x'| ≤ d₁` implies `x' ∈ [-(2M+1)π, (2M+1)π]`!
  obtain ⟨M, hM_ge⟩ : ∃ M : ℕ, (|a₁| + d₁) / (2 * π) + 2 ≤ (M : ℝ) :=
    ⟨⌈(|a₁| + d₁) / (2 * π)⌉₊ + 2, by push_cast; linarith only [Nat.le_ceil ((|a₁| + d₁) / (2 * π))]⟩
  have hR_bound : ∀ x' : ℝ, |a₁ - x'| ≤ d₁ → |x'| ≤ 2 * π * (M : ℝ) - π := fun x' hx => by
    have hx1 : |x'| ≤ |a₁| + d₁ := by
      have := abs_sub_abs_le_abs_sub x' a₁; rw [abs_sub_comm] at this; linarith
    have h2 : |a₁| + d₁ ≤ 2 * π * (M : ℝ) - 4 * π := by
      have := (div_le_iff₀ h2pi).1 (show (|a₁| + d₁) / (2 * π) ≤ (M : ℝ) - 2 by linarith)
      linarith
    linarith [pi_pos]
  -- Write `∫_{ℝ}` as `∫_{-π - 2πM}^{π + 2πM}` = `∑_{k = -M}^M ∫_{-π + 2πk}^{π + 2πk}`!
  have hInt_eq : (∫ x' : ℝ, g (a₁ - x', v + F x')) =
      ∫ x' in (-π - 2 * π * (M : ℝ))..(π + 2 * π * (M : ℝ)), g (a₁ - x', v + F x') := by
    have hle_M : -π - 2 * π * (M : ℝ) ≤ π + 2 * π * (M : ℝ) := by
      have : (0 : ℝ) ≤ 2 * π * (M : ℝ) := by positivity
      linarith [pi_pos]
    rw [intervalIntegral.integral_of_le hle_M, setIntegral_eq_integral_of_forall_compl_eq_zero]
    intro x' hx'
    apply hg_supp
    by_contra hle; push Not at hle
    have hb := hR_bound x' hle
    have hmem : x' ∈ Ioc (-π - 2 * π * (M : ℝ)) (π + 2 * π * (M : ℝ)) := by
      have ⟨a1, a2⟩ := abs_le.1 hb
      exact ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
    exact hx' hmem
  have hcomp_cont : Continuous (fun x' : ℝ => g (a₁ - x', v + F x')) :=
    hg_cont.comp ((continuous_const.sub continuous_id).prodMk (continuous_const.add hF_cont))
  -- Split `[-π - 2πM, π + 2πM]` into `2M + 1` intervals `[2πk - π, 2πk + π]` (`k ∈ Icc (-M) M`)!
  have hsplit : ∀ K : ℕ,
      (∫ x' in (-π - 2 * π * (K : ℝ))..(π + 2 * π * (K : ℝ)), g (a₁ - x', v + F x')) =
      ∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
        ∫ x' in (-π)..π, g (a₁ - x' + 2 * π * (k : ℝ), v + F x') := by
    intro K
    induction K with
    | zero =>
      simp only [Nat.cast_zero, mul_zero, sub_zero, add_zero, neg_zero, Finset.Icc_self,
        Finset.sum_singleton, Int.cast_zero]
    | succ K ih =>
      have hL : (-π - 2 * π * ((K + 1 : ℕ) : ℝ)) = (-π - 2 * π * (K : ℝ)) - 2 * π := by push_cast; ring
      have hR : (π + 2 * π * ((K + 1 : ℕ) : ℝ)) = (π + 2 * π * (K : ℝ)) + 2 * π := by push_cast; ring
      rw [hL, hR]
      set A := -π - 2 * π * (K : ℝ)
      set B := π + 2 * π * (K : ℝ)
      have hadd1 := (intervalIntegral.integral_add_adjacent_intervals
        (hcomp_cont.intervalIntegrable (μ := volume) (A - 2 * π) A)
        (hcomp_cont.intervalIntegrable (μ := volume) A (B + 2 * π))).symm
      have hadd2 := (intervalIntegral.integral_add_adjacent_intervals
        (hcomp_cont.intervalIntegrable (μ := volume) A B)
        (hcomp_cont.intervalIntegrable (μ := volume) B (B + 2 * π))).symm
      rw [hadd1, hadd2, ih]
      -- Left piece `[A - 2π, A]` corresponds to `k = +(K + 1)`, right piece `[B, B + 2π]` to `k = -(K + 1)`!
      have hleft : (∫ x' in (A - 2 * π)..A, g (a₁ - x', v + F x')) =
          ∫ x' in (-π)..π, g (a₁ - x' + 2 * π * (((K + 1 : ℕ) : ℤ) : ℝ), v + F x') := by
        have hsh := intervalIntegral.integral_comp_add_right
          (fun x' => g (a₁ - x', v + F x')) (-(2 * π * ((K + 1 : ℕ) : ℝ))) (a := -π) (b := π)
        have ha : -π + -(2 * π * ((K + 1 : ℕ) : ℝ)) = A - 2 * π := by dsimp only [A]; push_cast; ring
        have hb : π + -(2 * π * ((K + 1 : ℕ) : ℝ)) = A := by dsimp only [A]; push_cast; ring
        rw [ha, hb] at hsh
        rw [← hsh]
        refine intervalIntegral.integral_congr fun x' _ => ?_
        have hF1 : F (x' + -(2 * π * ((K + 1 : ℕ) : ℝ))) = F x' := by
          have h1 := hF_per.int_mul (-(K + 1 : ℤ)) x'
          have harg : x' + ((-(K + 1 : ℤ) : ℤ) : ℝ) * (2 * π) = x' + -(2 * π * ((K + 1 : ℕ) : ℝ)) := by
            push_cast; ring
          rwa [harg] at h1
        rw [hF1]; congr 2; push_cast; ring
      have hright : (∫ x' in B..(B + 2 * π), g (a₁ - x', v + F x')) =
          ∫ x' in (-π)..π, g (a₁ - x' + 2 * π * ((-(K + 1 : ℤ)) : ℝ), v + F x') := by
        have hsh := intervalIntegral.integral_comp_add_right
          (fun x' => g (a₁ - x', v + F x')) (2 * π * ((K + 1 : ℕ) : ℝ)) (a := -π) (b := π)
        have ha : -π + 2 * π * ((K + 1 : ℕ) : ℝ) = B := by dsimp only [B]; push_cast; ring
        have hb : π + 2 * π * ((K + 1 : ℕ) : ℝ) = B + 2 * π := by dsimp only [B]; push_cast; ring
        rw [ha, hb] at hsh
        rw [← hsh]
        refine intervalIntegral.integral_congr fun x' _ => ?_
        have hF1 : F (x' + 2 * π * ((K + 1 : ℕ) : ℝ)) = F x' := by
          have h1 := hF_per.int_mul (K + 1 : ℤ) x'
          have harg : x' + (((K + 1 : ℤ) : ℤ) : ℝ) * (2 * π) = x' + 2 * π * ((K + 1 : ℕ) : ℝ) := by
            push_cast; ring
          rwa [harg] at h1
        rw [hF1]; congr 2; push_cast; ring
      rw [hleft, hright]
      have hIcc : Finset.Icc (-((K + 1 : ℕ) : ℤ)) ((K + 1 : ℕ) : ℤ) =
          insert (-((K + 1 : ℕ) : ℤ)) (insert ((K + 1 : ℕ) : ℤ) (Finset.Icc (-(K : ℤ)) (K : ℤ))) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
        Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
      push_cast; ring
  have hsum_int : ∀ (S : Finset ℤ),
      (∑ k ∈ S, ∫ x' in (-π)..π, g (a₁ - x' + 2 * π * (k : ℝ), v + F x')) =
      ∫ x' in (-π)..π, ∑ k ∈ S, g (a₁ - x' + 2 * π * (k : ℝ), v + F x') := fun S => by
    induction S using Finset.induction_on with
    | empty => simp
    | insert k S hk ih =>
      have hc1 : Continuous (fun x' => g (a₁ - x' + 2 * π * (k : ℝ), v + F x')) :=
        hg_cont.comp (((continuous_const.sub continuous_id).add continuous_const).prodMk
          (continuous_const.add hF_cont))
      have hc2 : Continuous (fun x' => ∑ j ∈ S, g (a₁ - x' + 2 * π * (j : ℝ), v + F x')) := by
        fun_prop
      rw [Finset.sum_insert hk, ih, ← intervalIntegral.integral_add
        (hc1.intervalIntegrable (μ := volume) (-π) π) (hc2.intervalIntegrable (μ := volume) (-π) π)]
      refine intervalIntegral.integral_congr fun x' _ => (Finset.sum_insert hk).symm
  rw [hInt_eq, hsplit M, hsum_int]
  refine intervalIntegral.integral_congr fun x' hx' => ?_
  rw [uIcc_of_le hpi_le] at hx'
  let k₀ : ℤ := toIocDiv h2pi (-π) (a₁ - x')
  have h0 : |(a₁ - x') - 2 * π * (k₀ : ℝ)| ≤ 2 * π := by
    have hu := toIocMod_mem_Ioc h2pi (-π) (a₁ - x')
    rw [show -π + 2 * π = π by ring] at hu
    have heq := toIocMod_sub_self h2pi (-π) (a₁ - x')
    rw [zsmul_eq_mul, Int.cast_neg] at heq
    have h1 : (a₁ - x') - 2 * π * (k₀ : ℝ) = toIocMod h2pi (-π) (a₁ - x') := by dsimp only [k₀]; linarith
    rw [h1]; exact (abs_le.2 ⟨hu.1.le, hu.2⟩).trans (by linarith [pi_pos])
  rw [ringPerSum_eq_shift_sum hd₁ hg_supp k₀ h0]
  set S₁ := Finset.Icc (-(M : ℤ)) (M : ℤ)
  set S₂ := Finset.Icc (-(ringPeriodN d₁ : ℤ) - k₀) ((ringPeriodN d₁ : ℤ) - k₀)
  have hsupp_both : ∀ k : ℤ, g (a₁ - x' + 2 * π * (k : ℝ), v + F x') ≠ 0 → k ∈ S₁ ∧ k ∈ S₂ := by
    intro k hk
    have hle : |a₁ - x' + 2 * π * (k : ℝ)| ≤ d₁ := by
      by_contra hgt; push Not at hgt; exact hk (hg_supp _ hgt)
    have hx'_abs : |x'| ≤ π := abs_le.2 hx'
    have hk_abs : 2 * π * |(k : ℝ)| ≤ |a₁| + d₁ + π := by
      have heq : 2 * π * (k : ℝ) = (a₁ - x' + 2 * π * (k : ℝ)) - a₁ + x' := by ring
      have hab1 : |(a₁ - x' + 2 * π * (k : ℝ)) - a₁| ≤ |a₁ - x' + 2 * π * (k : ℝ)| + |a₁| :=
        abs_sub (a₁ - x' + 2 * π * (k : ℝ)) a₁
      calc 2 * π * |(k : ℝ)| = |2 * π * (k : ℝ)| := by rw [abs_mul, abs_of_pos h2pi]
        _ = |(a₁ - x' + 2 * π * (k : ℝ)) - a₁ + x'| := congrArg abs heq
        _ ≤ |(a₁ - x' + 2 * π * (k : ℝ)) - a₁| + |x'| := abs_add_le _ _
        _ ≤ (|a₁ - x' + 2 * π * (k : ℝ)| + |a₁|) + |x'| := add_le_add hab1 le_rfl
        _ ≤ (d₁ + |a₁|) + π := add_le_add (add_le_add hle le_rfl) hx'_abs
        _ = |a₁| + d₁ + π := by ring
    have hk_le_M : |(k : ℝ)| ≤ (M : ℝ) := by
      have h1 : |(k : ℝ)| ≤ (|a₁| + d₁) / (2 * π) + 1 / 2 := by
        rw [show (|a₁| + d₁) / (2 * π) + 1 / 2 = (|a₁| + d₁ + π) / (2 * π) by field_simp [pi_pos.ne']]
        exact (le_div_iff₀' h2pi).2 hk_abs
      linarith only [h1, hM_ge]
    have h1 : k ∈ S₁ := by
      have ⟨a1, a2⟩ := abs_le.1 hk_le_M
      exact Finset.mem_Icc.2 ⟨by exact_mod_cast a1, by exact_mod_cast a2⟩
    obtain ⟨N₀, hN₀_eq, hN₀_ge⟩ : ∃ N₀ : ℕ, N₀ = ringPeriodN d₁ ∧ d₁ / (2 * π) + 2 ≤ (N₀ : ℝ) :=
      ⟨ringPeriodN d₁, rfl, by unfold ringPeriodN; push_cast; linarith only [Nat.le_ceil (d₁ / (2 * π))]⟩
    have hkk0_abs : 2 * π * |((k + k₀ : ℤ) : ℝ)| ≤ d₁ + 2 * π := by
      have heq : 2 * π * ((k + k₀ : ℤ) : ℝ) = (a₁ - x' + 2 * π * (k : ℝ)) - ((a₁ - x') - 2 * π * (k₀ : ℝ)) := by
        push_cast; ring
      calc 2 * π * |((k + k₀ : ℤ) : ℝ)| = |2 * π * ((k + k₀ : ℤ) : ℝ)| := by rw [abs_mul, abs_of_pos h2pi]
        _ = |(a₁ - x' + 2 * π * (k : ℝ)) - ((a₁ - x') - 2 * π * (k₀ : ℝ))| := by rw [heq]
        _ ≤ |a₁ - x' + 2 * π * (k : ℝ)| + |(a₁ - x') - 2 * π * (k₀ : ℝ)| := abs_sub _ _
        _ ≤ d₁ + 2 * π := add_le_add hle h0
    have hkk0_le : |((k + k₀ : ℤ) : ℝ)| ≤ (N₀ : ℝ) := by
      have h1' : |((k + k₀ : ℤ) : ℝ)| ≤ d₁ / (2 * π) + 1 := by
        rw [show d₁ / (2 * π) + 1 = (d₁ + 2 * π) / (2 * π) by field_simp [pi_pos.ne']]
        exact (le_div_iff₀' h2pi).2 hkk0_abs
      linarith only [h1', hN₀_ge]
    have ⟨b1, b2⟩ := abs_le.1 hkk0_le
    have h2 : k ∈ S₂ := Finset.mem_Icc.2 ⟨by
      have : -(N₀ : ℤ) ≤ k + k₀ := by exact_mod_cast b1
      rw [hN₀_eq] at this; omega, by
      have : k + k₀ ≤ (N₀ : ℤ) := by exact_mod_cast b2
      rw [hN₀_eq] at this; omega⟩
    exact ⟨h1, h2⟩
  have hs1 : ∑ k ∈ S₁, g (a₁ - x' + 2 * π * (k : ℝ), v + F x') =
      ∑ k ∈ S₁ ∪ S₂, g (a₁ - x' + 2 * π * (k : ℝ), v + F x') :=
    Finset.sum_subset Finset.subset_union_left fun k _ hnot => by
      by_contra hne; exact hnot (hsupp_both k hne).1
  have hs2 : ∑ k ∈ S₂, g (a₁ - x' + 2 * π * (k : ℝ), v + F x') =
      ∑ k ∈ S₁ ∪ S₂, g (a₁ - x' + 2 * π * (k : ℝ), v + F x') :=
    Finset.sum_subset Finset.subset_union_right fun k _ hnot => by
      by_contra hne; exact hnot (hsupp_both k hne).2
  rw [hs1, hs2]

/-- Unified smooth `2π`-periodic ring+far kernel `Ψsmooth ϱ d₀ d₁ : ℝ × ℝ → ℝ × ℝ`. -/
def Ψsmooth (ϱ : GevreyBump) (d₀ d₁ : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (ringPerSum d₁ (Kring ϱ d₀ d₁) z - (Φfar ϱ d₀ z).1,
   -ringPerSum d₁ (dxΦring ϱ d₀ d₁) z - (Φfar ϱ d₀ z).2)

lemma Ψsmooth_per_fst (ϱ : GevreyBump) (d₀ d₁ u v : ℝ) :
    Ψsmooth ϱ d₀ d₁ (u + 2 * π, v) = Ψsmooth ϱ d₀ d₁ (u, v) := by
  unfold Ψsmooth
  ext
  · simp [ringPerSum_per_fst, Φfar_per_fst]
  · simp [ringPerSum_per_fst, Φfar_per_fst]

lemma Ψsmooth_contDiff_and_bounds (ϱ : GevreyBump) {d₀ d₁ : ℝ} (hd₀ : 0 < d₀) (hd₀' : d₀ < 1 / 4)
    (h01 : d₀ ≤ d₁) :
    ContDiff ℝ ∞ (Ψsmooth ϱ d₀ d₁) ∧
    ∀ (m : ℕ) (R : ℝ), 0 ≤ R →
      ∃ C ≥ 0, ∀ k ≤ m, ∀ z : ℝ × ℝ, |z.2| ≤ R → ‖iteratedFDeriv ℝ k (Ψsmooth ϱ d₀ d₁) z‖ ≤ C := by
  have hd₁ : 0 < d₁ := lt_of_lt_of_le hd₀ h01
  obtain ⟨hK_cd, hK_bd⟩ := ringPerSum_contDiff_and_bounds hd₁ (Kring_contDiff ϱ hd₀ h01)
    (fun z hz => Kring_zero_far ϱ hd₀ h01 (Or.inl hz.le))
    (fun m _ _ => by
      obtain ⟨C, hC_nn, hC⟩ := Kring_bounds ϱ hd₀ h01 m
      exact ⟨C, hC_nn, fun k hk z _ => hC k hk z⟩)
  obtain ⟨hdx_cd0, hdx_bd0⟩ := dxΦring_contDiff_and_bounds ϱ hd₀ h01
  obtain ⟨hdx_cd, hdx_bd⟩ := ringPerSum_contDiff_and_bounds hd₁ hdx_cd0
    (fun z hz => dxΦring_zero_far_fst ϱ hd₀ h01 hz) hdx_bd0
  obtain ⟨hΦ_cd, hΦ_bd⟩ := Φfar_contDiff_and_bound ϱ hd₀ hd₀'
  have h1_cd : ContDiff ℝ ∞ (fun z => (Ψsmooth ϱ d₀ d₁ z).1) :=
    hK_cd.sub ((ContinuousLinearMap.fst ℝ ℝ ℝ).contDiff.comp hΦ_cd)
  have h2_cd : ContDiff ℝ ∞ (fun z => (Ψsmooth ϱ d₀ d₁ z).2) :=
    hdx_cd.neg.sub ((ContinuousLinearMap.snd ℝ ℝ ℝ).contDiff.comp hΦ_cd)
  refine ⟨h1_cd.prodMk h2_cd, fun m R hR => ?_⟩
  obtain ⟨C1, hC1_nn, hC1⟩ := hK_bd m R hR
  obtain ⟨C2, hC2_nn, hC2⟩ := hdx_bd m R hR
  obtain ⟨C3, hC3_nn, hC3⟩ := hΦ_bd m R hR
  refine ⟨C1 + C2 + 2 * C3, by positivity, fun k hk z hz2 => ?_⟩
  -- Product `iteratedFDeriv` norm ≤ max of component `iteratedFDeriv` norms!
  have hcomp_bound : ∀ (f₁ f₂ : ℝ × ℝ → ℝ) (B : ℝ), 0 ≤ B →
      ContDiff ℝ ∞ f₁ → ContDiff ℝ ∞ f₂ →
      ‖iteratedFDeriv ℝ k f₁ z‖ ≤ B → ‖iteratedFDeriv ℝ k f₂ z‖ ≤ B →
      ‖iteratedFDeriv ℝ k (fun w => (f₁ w, f₂ w)) z‖ ≤ B := fun f₁ f₂ B hB hf₁ hf₂ hb1 hb2 => by
    refine ContinuousMultilinearMap.opNorm_le_bound hB fun v => ?_
    have hcd_p : ContDiffAt ℝ k (fun w => (f₁ w, f₂ w)) z :=
      (hf₁.prodMk hf₂).contDiffAt.of_le (by simp)
    have h1 : (iteratedFDeriv ℝ k (fun w => (f₁ w, f₂ w)) z v).1 = iteratedFDeriv ℝ k f₁ z v := by
      have hc := (ContinuousLinearMap.fst ℝ ℝ ℝ).iteratedFDeriv_comp_left hcd_p le_rfl
      have := congrArg (fun M => M v) hc.symm
      exact this
    have h2 : (iteratedFDeriv ℝ k (fun w => (f₁ w, f₂ w)) z v).2 = iteratedFDeriv ℝ k f₂ z v := by
      have hc := (ContinuousLinearMap.snd ℝ ℝ ℝ).iteratedFDeriv_comp_left hcd_p le_rfl
      have := congrArg (fun M => M v) hc.symm
      exact this
    rw [Prod.norm_def, h1, h2]
    exact max_le ((ContinuousMultilinearMap.le_opNorm _ v).trans (mul_le_mul_of_nonneg_right hb1 (Finset.prod_nonneg fun _ _ => norm_nonneg _)))
      ((ContinuousMultilinearMap.le_opNorm _ v).trans (mul_le_mul_of_nonneg_right hb2 (Finset.prod_nonneg fun _ _ => norm_nonneg _)))
  have hΦ1_bd : ‖iteratedFDeriv ℝ k (fun w => (Φfar ϱ d₀ w).1) z‖ ≤ C3 := by
    let fst := ContinuousLinearMap.fst ℝ ℝ ℝ
    change ‖iteratedFDeriv ℝ k (fst ∘ Φfar ϱ d₀) z‖ ≤ C3
    rw [fst.iteratedFDeriv_comp_left (hΦ_cd.contDiffAt.of_le (by simp)) le_rfl]
    refine (fst.norm_compContinuousMultilinearMap_le _).trans ?_
    have hfn : ‖fst‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p => by
      rw [one_mul]; exact norm_fst_le p
    calc ‖fst‖ * ‖iteratedFDeriv ℝ k (Φfar ϱ d₀) z‖ ≤ 1 * C3 :=
          mul_le_mul hfn (hC3 k hk z hz2) (norm_nonneg _) zero_le_one
      _ = C3 := one_mul _
  have hΦ2_bd : ‖iteratedFDeriv ℝ k (fun w => (Φfar ϱ d₀ w).2) z‖ ≤ C3 := by
    let snd := ContinuousLinearMap.snd ℝ ℝ ℝ
    change ‖iteratedFDeriv ℝ k (snd ∘ Φfar ϱ d₀) z‖ ≤ C3
    rw [snd.iteratedFDeriv_comp_left (hΦ_cd.contDiffAt.of_le (by simp)) le_rfl]
    refine (snd.norm_compContinuousMultilinearMap_le _).trans ?_
    have hsn : ‖snd‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p => by
      rw [one_mul]; exact norm_snd_le p
    calc ‖snd‖ * ‖iteratedFDeriv ℝ k (Φfar ϱ d₀) z‖ ≤ 1 * C3 :=
          mul_le_mul hsn (hC3 k hk z hz2) (norm_nonneg _) zero_le_one
      _ = C3 := one_mul _
  refine hcomp_bound _ _ _ (by positivity) h1_cd h2_cd ?_ ?_
  · have hΦ1_cd : ContDiffAt ℝ k (fun w => (Φfar ϱ d₀ w).1) z :=
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).contDiff.comp hΦ_cd).contDiffAt.of_le (by simp)
    have hsub := iteratedFDeriv_sub_apply (hK_cd.contDiffAt.of_le (by simp)) hΦ1_cd (x := z)
    change ‖iteratedFDeriv ℝ k (ringPerSum d₁ (Kring ϱ d₀ d₁) - fun w => (Φfar ϱ d₀ w).1) z‖ ≤ _
    rw [hsub]
    exact (norm_sub_le _ _).trans (by linarith [hC1 k hk z hz2, hΦ1_bd])
  · have hΦ2_cd : ContDiffAt ℝ k (fun w => (Φfar ϱ d₀ w).2) z :=
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).contDiff.comp hΦ_cd).contDiffAt.of_le (by simp)
    have hsub := iteratedFDeriv_sub_apply (hdx_cd.neg.contDiffAt.of_le (by simp)) hΦ2_cd (x := z)
    change ‖iteratedFDeriv ℝ k ((fun x => -ringPerSum d₁ (dxΦring ϱ d₀ d₁) x) - fun w => (Φfar ϱ d₀ w).2) z‖ ≤ _
    rw [hsub]
    have hneg_eq : iteratedFDeriv ℝ k (fun x => -ringPerSum d₁ (dxΦring ϱ d₀ d₁) x) z =
        -iteratedFDeriv ℝ k (ringPerSum d₁ (dxΦring ϱ d₀ d₁)) z := iteratedFDeriv_neg_apply
    rw [hneg_eq]
    exact (norm_sub_le _ _).trans (by rw [norm_neg]; linarith [hC2 k hk z hz2, hΦ2_bd])

lemma Ψsmooth_even (ϱ : GevreyBump) {d₀ d₁ : ℝ} (hd₀ : 0 < d₀) (hd₀' : d₀ < 1 / 4)
    (h01 : d₀ ≤ d₁) (z : ℝ × ℝ) : Ψsmooth ϱ d₀ d₁ (-z) = Ψsmooth ϱ d₀ d₁ z := by
  have hd₁ : 0 < d₁ := lt_of_lt_of_le hd₀ h01
  have h2pi : (0 : ℝ) < 2 * π := Real.two_pi_pos
  have hper_even : ∀ (g : ℝ × ℝ → ℝ), (∀ w, d₁ < |w.1| → g w = 0) → (∀ w, g (-w) = g w) →
      ringPerSum d₁ g (-z) = ringPerSum d₁ g z := fun g hsupp hev => by
    let k₀ : ℤ := toIocDiv h2pi (-π) z.1
    have h0 : |z.1 - 2 * π * (k₀ : ℝ)| ≤ 2 * π := by
      have hu := toIocMod_mem_Ioc h2pi (-π) z.1
      rw [show -π + 2 * π = π by ring] at hu
      have heq := toIocMod_sub_self h2pi (-π) z.1
      rw [zsmul_eq_mul, Int.cast_neg] at heq
      have h1 : z.1 - 2 * π * (k₀ : ℝ) = toIocMod h2pi (-π) z.1 := by dsimp only [k₀]; linarith
      rw [h1]; exact (abs_le.2 ⟨hu.1.le, hu.2⟩).trans (by linarith [pi_pos])
    have h0_neg : |-z.1 - 2 * π * ((-k₀ : ℤ) : ℝ)| ≤ 2 * π := by
      have heq : -z.1 - 2 * π * ((-k₀ : ℤ) : ℝ) = -(z.1 - 2 * π * (k₀ : ℝ)) := by push_cast; ring
      rw [heq, abs_neg]; exact h0
    rw [ringPerSum_eq_shift_sum hd₁ hsupp (-k₀) h0_neg, ringPerSum_eq_shift_sum hd₁ hsupp k₀ h0]
    refine Finset.sum_bij (fun n _ => -n) ?_ ?_ ?_ ?_
    · intro n hn; simp only [Finset.mem_Icc] at hn ⊢; omega
    · intro n₁ _ n₂ _ h; omega
    · intro m hm; refine ⟨-m, ?_, by omega⟩; simp only [Finset.mem_Icc] at hm ⊢; omega
    · intro n _
      have hpt : ((-z).1 + 2 * π * (n : ℝ), (-z).2) = -(z.1 + 2 * π * ((-n : ℤ) : ℝ), z.2) := by
        ext
        · simp; ring
        · simp
      rw [hpt, hev]
  unfold Ψsmooth
  have h1 := hper_even (Kring ϱ d₀ d₁) (fun w hw => Kring_zero_far ϱ hd₀ h01 (Or.inl hw.le))
    (Kring_even ϱ d₀ d₁)
  have h2 := hper_even (dxΦring ϱ d₀ d₁) (fun w hw => dxΦring_zero_far_fst ϱ hd₀ h01 hw)
    (dxΦring_even ϱ hd₀ h01)
  have h3 := Φfar_even ϱ hd₀ hd₀' z
  rw [h1, h2, h3]

/-- Unified smooth velocity perturbation `uSmooth ϱ d₀ d₁ P Z q`:
`∫_{-π}^π ∫_{P.E} P.p y' • (Ψsmooth (q₁ - x', q₂ - y' + Z q - Z(x', y')) - Ψsmooth (q₁ - x', q₂ - y'))`. -/
def uSmooth (ϱ : GevreyBump) (d₀ d₁ : ℝ) (P : Profile) (Z : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ × ℝ :=
  ∫ x' in (-π)..π, ∫ y' in P.E,
    P.p y' • (Ψsmooth ϱ d₀ d₁ (q.1 - x', q.2 - y' + (Z q - Z (x', y'))) -
      Ψsmooth ϱ d₀ d₁ (q.1 - x', q.2 - y'))

lemma uSmooth_odd (ϱ : GevreyBump) {d₀ d₁ : ℝ} (hd₀ : 0 < d₀) (hd₀' : d₀ < 1 / 4)
    (h01 : d₀ ≤ d₁) {P : Profile} (hP : P.IsTorus) {Z : ℝ × ℝ → ℝ} (hodd : OddGraph Z)
    (q : ℝ × ℝ) : uSmooth ϱ d₀ d₁ P Z (-q) = -uSmooth ϱ d₀ d₁ P Z q := by
  unfold uSmooth
  have hflip_x := intervalIntegral.integral_comp_neg
    (fun x' => ∫ y' in P.E, P.p y' • (Ψsmooth ϱ d₀ d₁ ((-q).1 - x', (-q).2 - y' + (Z (-q) - Z (x', y'))) -
      Ψsmooth ϱ d₀ d₁ ((-q).1 - x', (-q).2 - y'))) (a := -π) (b := π)
  rw [neg_neg] at hflip_x
  rw [← hflip_x, ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun x' _ => ?_
  have hE_meas : MeasurableSet P.E := by
    have hE : P.E = abs ⁻¹' Icc P.lo P.hi := rfl
    rw [hE]; exact measurableSet_Icc.preimage measurable_abs
  have hE_neg : (fun y : ℝ => -y) ⁻¹' P.E = P.E := by
    ext y; simp [Profile.E]
  have hchg : ∀ (g : ℝ → ℝ × ℝ), (∫ y' in P.E, g y') = ∫ y' in P.E, g (-y') := fun g => by
    have h1 := MeasureTheory.integral_neg_eq_self (fun y' : ℝ => P.E.indicator g y') volume
    rw [MeasureTheory.integral_indicator hE_meas] at h1
    rw [← h1]
    have h2 : (fun y' : ℝ => P.E.indicator g (-y')) = P.E.indicator (fun y' => g (-y')) := by
      funext y'; by_cases hy : y' ∈ P.E
      · have hy' : -y' ∈ P.E := by simpa [Profile.E] using hy
        simp [hy, hy']
      · have hy' : -y' ∉ P.E := by simpa [Profile.E] using hy
        simp [hy, hy']
    rw [h2, MeasureTheory.integral_indicator hE_meas]
  rw [hchg (fun y' => P.p y' •
    (Ψsmooth ϱ d₀ d₁ ((-q).1 - -x', (-q).2 - y' + (Z (-q) - Z (-x', y'))) -
      Ψsmooth ϱ d₀ d₁ ((-q).1 - -x', (-q).2 - y'))), ← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun y' => ?_)
  dsimp only
  have hp : P.p (-y') = -P.p y' := by unfold Profile.p; rw [Real.sign_neg, hP.φ_even]; ring
  have hZq : Z (-q) = -Z q := hodd q
  have hZr : Z (-x', -y') = -Z (x', y') := by simpa only [Prod.neg_mk] using hodd (x', y')
  have harg1 : ((-q).1 - -x', (-q).2 - -y' + (Z (-q) - Z (-x', -y'))) =
      -(q.1 - x', q.2 - y' + (Z q - Z (x', y'))) := by
    ext
    · simp; ring
    · simp [hZq, hZr]; ring
  have harg2 : ((-q).1 - -x', (-q).2 - -y') = -(q.1 - x', q.2 - y') := by
    ext <;> simp <;> ring
  rw [hp, harg1, harg2, Ψsmooth_even ϱ hd₀ hd₀' h01, Ψsmooth_even ϱ hd₀ hd₀' h01, neg_smul]

/-! ### Section 3: Exact Torus Velocity `uT`, Smooth Initial Scalar, `C²` `Kd` Identity, and Decomposition -/

/-- Exact torus SQG velocity of `graphScalarT P Z` via near+far splitting at fixed `d₀`. -/
def uT (ϱ : GevreyBump) (d₀ : ℝ) (P : Profile) (Z : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  Kd ϱ d₀ (graphScalarT P Z) z + ∫ y in cell, graphScalarT P Z (z - y) • farKernel ϱ d₀ y

/-- For any `C¹` `PerX 1` small graph `Z`, `uT ϱ d₀ P Z` is the unique SQG velocity of `graphScalarT P Z`. -/
theorem uT_isSQGVelocity (ϱ : GevreyBump) {d₀ : ℝ} (hd₀ : 0 < d₀) (hd₀' : d₀ < 1 / 4)
    {P : Profile} (hP : P.IsTorus) {M0 M1 : ℝ} {Z : ℝ × ℝ → ℝ}
    (hSmall : WaveStripTaylor.SmallZ P 1 M0 M1 Z) (hper : PerX 1 Z) (hM0_hi : M0 ≤ (π - P.hi) / 2) :
    IsSQGVelocity (graphScalarT P Z) (uT ϱ d₀ P Z) := by
  obtain ⟨hcd1, hper2⟩ := graphScalarT_c1 hP hSmall hper hM0_hi
  exact exists_isSQGVelocity_c1 ϱ hd₀ hd₀' hcd1 hper2

/-- Helper: for globally `C¹` `Z` with `|Z| ≤ min(P.lo / 4, (π - P.hi) / 4)` and `‖fderiv Z‖ ≤ 1/2`,
`y ↦ y + Z(x, y)` is strictly monotone and `graphScalarT P Z (x, y + Z(x, y)) = P.b y` for all
`|y| ≤ P.hi + (π - P.hi) / 2`. -/
lemma graphScalarT_comp_add_eq_b {P : Profile} (hP : P.IsTorus) {Z : ℝ × ℝ → ℝ}
    (hZ_cd : ContDiff ℝ (1 : ℕ) Z)
    (hZ0 : ∀ q : ℝ × ℝ, |Z q| ≤ min (P.lo / 4) ((π - P.hi) / 4))
    (hZ1 : ∀ q : ℝ × ℝ, ‖fderiv ℝ Z q‖ ≤ 1 / 2)
    (x y : ℝ) (hy : |y| ≤ P.hi + 11 / 16 * (π - P.hi)) :
    graphScalarT P Z (x, y + Z (x, y)) = P.b y := by
  have hlo : 0 < P.lo := hP.lo_pos
  have hlt : P.lo < P.hi := hP.lo_lt_hi
  have hhi : P.hi < π := hP.hi_lt_pi
  have hM0_lo : ∀ q, |Z q| ≤ P.lo / 4 := fun q => (hZ0 q).trans (min_le_left _ _)
  have hM0_hi : ∀ q, |Z q| ≤ (π - P.hi) / 4 := fun q => (hZ0 q).trans (min_le_right _ _)
  have hZ_lip : ∀ x' y₁ y₂ : ℝ, |Z (x', y₁) - Z (x', y₂)| ≤ (1 / 2) * |y₁ - y₂| := fun x' y₁ y₂ => by
    have hfd : ∀ t : ℝ, HasDerivAt (fun s => Z (x', s)) (fderiv ℝ Z (x', t) (0, 1)) t := fun t =>
      ((hZ_cd.differentiable one_ne_zero (x', t)).hasFDerivAt).comp_hasDerivAt t
        ((hasDerivAt_const t x').prodMk (hasDerivAt_id t))
    have hbd : ∀ t : ℝ, ‖fderiv ℝ Z (x', t) (0, 1)‖ ≤ 1 / 2 := fun t =>
      ((fderiv ℝ Z (x', t)).le_opNorm (0, 1)).trans (by
        have h1 : ‖((0 : ℝ), (1 : ℝ))‖ = 1 := by simp [Prod.norm_def]
        rw [h1, mul_one]; exact hZ1 (x', t))
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun s => Z (x', s)) (f' := fun t => fderiv ℝ Z (x', t) (0, 1))
      (fun t _ => (hfd t).hasDerivWithinAt) (fun t _ => hbd t) convex_univ (mem_univ y₂) (mem_univ y₁)
    simpa only [Real.norm_eq_abs] using hmv
  have hmono : ∀ y₁ y₂ : ℝ, y₁ < y₂ → y₁ + Z (x, y₁) < y₂ + Z (x, y₂) := fun y₁ y₂ hlt' => by
    have h := hZ_lip x y₁ y₂
    rw [abs_of_neg (sub_neg.2 hlt')] at h
    have := (abs_le.1 h).2
    linarith
  have hY_lt_pi : |y + Z (x, y)| < π := by
    calc |y + Z (x, y)| ≤ |y| + |Z (x, y)| := abs_add_le _ _
      _ ≤ (P.hi + 11 / 16 * (π - P.hi)) + (π - P.hi) / 4 := add_le_add hy (hM0_hi _)
      _ < π := by linarith
  have hY_ioc : toIocMod Real.two_pi_pos (-π) (y + Z (x, y)) = y + Z (x, y) := by
    apply (toIocMod_eq_self Real.two_pi_pos).2
    have ⟨h1, h2⟩ := abs_lt.1 hY_lt_pi
    rw [show -π + 2 * π = π by ring]
    exact ⟨h1, h2.le⟩
  unfold graphScalarT
  rw [hY_ioc]
  unfold graphScalar
  dsimp only
  set S : Set ℝ := {t | t ∈ P.E ∧ t + Z (x, t) ≤ y + Z (x, y)}
  have hSbdd : BddAbove S := ⟨P.hi, fun t ht => (abs_le.1 ht.1.2).2⟩
  by_cases hyE : y ∈ P.E
  · have hne : ∃ t ∈ P.E, t + Z (x, t) ≤ y + Z (x, y) := ⟨y, hyE, le_rfl⟩
    simp only [hne, ↓reduceIte]
    have hsSup : sSup S = y := by
      refine le_antisymm (csSup_le ⟨y, hyE, le_rfl⟩ fun t ht => ?_) (le_csSup hSbdd ⟨hyE, le_rfl⟩)
      by_contra hgt; push Not at hgt
      have := hmono y t hgt; linarith [ht.2]
    exact congrArg P.b hsSup
  · by_cases hyl : |y| < P.lo
    · have hmlo_E : -P.lo ∈ P.E := ⟨by rw [abs_neg, abs_of_pos hlo], by rw [abs_neg, abs_of_pos hlo]; exact hlt.le⟩
      have hne : ∃ t ∈ P.E, t + Z (x, t) ≤ y + Z (x, y) :=
        ⟨-P.lo, hmlo_E, (hmono (-P.lo) y (abs_lt.1 hyl).1).le⟩
      simp only [hne, ↓reduceIte]
      have hsSup : sSup S = -P.lo := by
        refine le_antisymm (csSup_le ⟨-P.lo, hmlo_E, (hmono (-P.lo) y (abs_lt.1 hyl).1).le⟩ fun t ht => ?_)
          (le_csSup hSbdd ⟨hmlo_E, (hmono (-P.lo) y (abs_lt.1 hyl).1).le⟩)
        rcases le_total 0 t with h0 | h0
        · have ht_ge : P.lo ≤ t := by have := ht.1.1; rwa [abs_of_nonneg h0] at this
          have := hmono y t (lt_of_lt_of_le (abs_lt.1 hyl).2 ht_ge)
          linarith [ht.2]
        · have ht_le : t ≤ -P.lo := by have := ht.1.1; rw [abs_of_nonpos h0] at this; linarith
          exact ht_le
      change P.b (sSup S) = P.b y
      rw [hsSup, torus_b_even hP P.lo, torus_b_eq_zero_on_Icc hP ⟨hlo.le, le_rfl⟩]
      rcases le_total 0 y with h0 | h0
      · rw [abs_of_nonneg h0] at hyl; exact (torus_b_eq_zero_on_Icc hP ⟨h0, hyl.le⟩).symm
      · rw [abs_of_nonpos h0] at hyl; rw [← torus_b_even hP y]
        exact (torus_b_eq_zero_on_Icc hP ⟨by linarith, hyl.le⟩).symm
    · push Not at hyl
      have hyh : P.hi < |y| := by
        by_contra hle; push Not at hle; exact hyE ⟨hyl, hle⟩
      have hb_pi : P.b y = P.b π := by
        have hy_lt : |y| ≤ π := hy.trans (by linarith)
        rcases le_total 0 y with h0 | h0
        · rw [abs_of_nonneg h0] at hyh hy_lt; exact torus_b_eq_pi_on_Icc hP ⟨hyh.le, hy_lt⟩
        · rw [abs_of_nonpos h0] at hyh hy_lt; rw [← torus_b_even hP y]
          exact torus_b_eq_pi_on_Icc hP ⟨hyh.le, hy_lt⟩
      rw [hb_pi]
      rcases le_total 0 y with h0 | h0
      · rw [abs_of_nonneg h0] at hyh
        have hhi_E : P.hi ∈ P.E := ⟨by rw [abs_of_pos (hlo.trans hlt)]; exact hlt.le, by rw [abs_of_pos (hlo.trans hlt)]⟩
        have hne : ∃ t ∈ P.E, t + Z (x, t) ≤ y + Z (x, y) := ⟨P.hi, hhi_E, (hmono P.hi y hyh).le⟩
        simp only [hne, ↓reduceIte]
        have hsSup : sSup S = P.hi :=
          le_antisymm (csSup_le ⟨P.hi, hhi_E, (hmono P.hi y hyh).le⟩ fun t ht => (abs_le.1 ht.1.2).2)
            (le_csSup hSbdd ⟨hhi_E, (hmono P.hi y hyh).le⟩)
        change P.b (sSup S) = P.b π
        rw [hsSup, torus_b_eq_pi_on_Icc hP ⟨le_rfl, hhi.le⟩]
      · rw [abs_of_nonpos h0] at hyh
        have hnone : ¬ ∃ t ∈ P.E, t + Z (x, t) ≤ y + Z (x, y) := by
          rintro ⟨t, htE, htle⟩
          have ht_ge : -P.hi ≤ t := (abs_le.1 htE.2).1
          have := hmono y t (lt_of_lt_of_le (by linarith) ht_ge)
          linarith
        simp only [hnone, ↓reduceIte, torus_b_eq_pi_on_Icc hP ⟨le_rfl, hhi.le⟩]

/-- Near `Y = ±π`, `graphScalarT P Z (x, Y) = P.b π` (constant!). -/
lemma graphScalarT_eq_b_pi_of_near_pi {P : Profile} (hP : P.IsTorus) {Z : ℝ × ℝ → ℝ}
    (hZ0 : ∀ q : ℝ × ℝ, q.2 ∈ P.E → |Z q| ≤ (π - P.hi) / 4)
    (x Y : ℝ) (hY : P.hi + (π - P.hi) / 3 ≤ |Y| ∧ |Y| ≤ π) :
    graphScalarT P Z (x, Y) = P.b π := by
  have hlo : 0 < P.lo := hP.lo_pos
  have hlt : P.lo < P.hi := hP.lo_lt_hi
  have hhi : P.hi < π := hP.hi_lt_pi
  have hY_mod : toIocMod Real.two_pi_pos (-π) Y = if Y = -π then π else Y := by
    split_ifs with hneg
    · subst hneg
      have h1 : toIocMod Real.two_pi_pos (-π) (-π + 2 * π) = toIocMod Real.two_pi_pos (-π) (-π) :=
        toIocMod_add_right Real.two_pi_pos (-π) (-π)
      rw [← h1, show -π + 2 * π = π by ring]
      exact (toIocMod_eq_self Real.two_pi_pos).2 ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
    · apply (toIocMod_eq_self Real.two_pi_pos).2
      have ⟨a1, a2⟩ := abs_le.1 hY.2
      rw [show -π + 2 * π = π by ring]
      exact ⟨lt_of_le_of_ne a1 (Ne.symm hneg), a2⟩
  unfold graphScalarT
  rw [hY_mod]
  set Y' := if Y = -π then π else Y
  have hY'_ge : P.hi + (π - P.hi) / 3 ≤ |Y'| := by
    dsimp only [Y']; split_ifs
    · rw [abs_of_pos pi_pos]; linarith
    · exact hY.1
  unfold graphScalar
  dsimp only
  rcases le_total 0 Y' with h0 | h0
  · rw [abs_of_nonneg h0] at hY'_ge
    have hhi_mem : P.hi ∈ P.E := ⟨by rw [abs_of_pos (hlo.trans hlt)]; exact hlt.le,
      by rw [abs_of_pos (hlo.trans hlt)]⟩
    have hhi_le : P.hi + Z (x, P.hi) ≤ Y' := by
      have := (abs_le.1 (hZ0 (x, P.hi) hhi_mem)).2; linarith
    have hne : ∃ t ∈ P.E, t + Z (x, t) ≤ Y' := ⟨P.hi, hhi_mem, hhi_le⟩
    simp only [hne, ↓reduceIte]
    have hsSup : sSup {t | t ∈ P.E ∧ t + Z (x, t) ≤ Y'} = P.hi :=
      le_antisymm (csSup_le ⟨P.hi, hhi_mem, hhi_le⟩ fun t ht => (abs_le.1 ht.1.2).2)
        (le_csSup ⟨P.hi, fun t ht => (abs_le.1 ht.1.2).2⟩ ⟨hhi_mem, hhi_le⟩)
    rw [hsSup, torus_b_eq_pi_on_Icc hP ⟨le_rfl, hhi.le⟩]
  · rw [abs_of_nonpos h0] at hY'_ge
    have hnone : ¬ ∃ t ∈ P.E, t + Z (x, t) ≤ Y' := by
      rintro ⟨t, htE, htle⟩
      have ht_ge : -P.hi ≤ t := (abs_le.1 htE.2).1
      have hz_ge : -((π - P.hi) / 4) ≤ Z (x, t) := (abs_le.1 (hZ0 (x, t) htE)).1
      linarith
    simp only [hnone, ↓reduceIte, torus_b_eq_pi_on_Icc hP ⟨le_rfl, hhi.le⟩]

/-- Helper: shear linear equivalence `(v₁, v₂) ↦ (v₁, a₀ v₁ + b₀ v₂)` for `b₀ ≠ 0`. -/
private def shearCLE (a₀ b₀ : ℝ) (hb₀ : b₀ ≠ 0) : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) where
  toFun := fun v => (v.1, a₀ * v.1 + b₀ * v.2)
  map_add' := fun u v => Prod.ext (by simp) (by simp; ring)
  map_smul' := fun c v => Prod.ext (by simp) (by simp; ring)
  invFun := fun w => (w.1, (w.2 - a₀ * w.1) / b₀)
  left_inv := fun v => Prod.ext rfl (by dsimp only; field_simp [hb₀]; ring)
  right_inv := fun w => Prod.ext rfl (by dsimp only; field_simp [hb₀]; ring)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- Global `C^k` diffeomorphism `Φ_Z(x, y) = (x, y + Z(x, y))` gives `ContDiff ℝ k (graphScalarT P Z)`
and exact `fderiv` formula whenever `Z` is globally `C^k` (`k ≥ 1`) with `|Z| ≤ min(P.lo/4, (π - P.hi)/4)`
and `‖fderiv Z‖ ≤ 1/2`. -/
theorem graphScalarT_contDiff_of_global {P : Profile} (hP : P.IsTorus) {k : ℕ} (hk : 1 ≤ k)
    {Z : ℝ × ℝ → ℝ} (hZ_cd : ContDiff ℝ (k : ℕ) Z)
    (hZ0 : ∀ q : ℝ × ℝ, |Z q| ≤ min (P.lo / 4) ((π - P.hi) / 4))
    (hZ1 : ∀ q : ℝ × ℝ, ‖fderiv ℝ Z q‖ ≤ 1 / 2) :
    ContDiff ℝ (k : ℕ) (graphScalarT P Z) := by
  have hlo : 0 < P.lo := hP.lo_pos
  have hlt : P.lo < P.hi := hP.lo_lt_hi
  have hhi : P.hi < π := hP.hi_lt_pi
  have hk_ne : ((k : ℕ) : WithTop ℕ∞) ≠ 0 := by
    intro h0; exact absurd (Nat.cast_eq_zero.mp (by exact_mod_cast h0)) (by omega)
  have hZ_cd1 : ContDiff ℝ (1 : ℕ) Z := hZ_cd.of_le (by exact_mod_cast hk)
  have hM0_hi : ∀ q, |Z q| ≤ (π - P.hi) / 4 := fun q => (hZ0 q).trans (min_le_right _ _)
  have hper_y : ∀ x Y : ℝ, graphScalarT P Z (x, Y + 2 * π) = graphScalarT P Z (x, Y) := fun x Y => by
    unfold graphScalarT; rw [toIocMod_add_right]
  rw [contDiff_iff_contDiffAt]
  intro z₀
  set Y₀ := toIocMod Real.two_pi_pos (-π) z₀.2
  have hY₀_mem : Y₀ ∈ Ioc (-π) π := by
    have := toIocMod_mem_Ioc Real.two_pi_pos (-π) z₀.2
    rwa [show -π + 2 * π = π by ring] at this
  have hshift_eq : ∀ z : ℝ × ℝ, graphScalarT P Z z =
      graphScalarT P Z (z.1, z.2 - (toIocDiv Real.two_pi_pos (-π) z₀.2 : ℤ) * (2 * π)) := fun z => by
    have h1 := Function.Periodic.int_mul (f := fun Y => graphScalarT P Z (z.1, Y))
      (hper_y z.1) (toIocDiv Real.two_pi_pos (-π) z₀.2)
      (z.2 - (toIocDiv Real.two_pi_pos (-π) z₀.2 : ℤ) * (2 * π))
    simp only [sub_add_cancel] at h1
    simpa only [Prod.mk.eta] using h1
  have hY₀_eq : z₀.2 - (toIocDiv Real.two_pi_pos (-π) z₀.2 : ℤ) * (2 * π) = Y₀ := by
    have h := toIocMod_sub_self Real.two_pi_pos (-π) z₀.2
    rw [zsmul_eq_mul, Int.cast_neg] at h; dsimp only [Y₀]; linarith
  suffices hloc : ContDiffAt ℝ (k : ℕ) (graphScalarT P Z) (z₀.1, Y₀) by
    have hcomp : graphScalarT P Z =
        (graphScalarT P Z) ∘ (fun z : ℝ × ℝ => (z.1, z.2 - (toIocDiv Real.two_pi_pos (-π) z₀.2 : ℤ) * (2 * π))) :=
      funext hshift_eq
    rw [hcomp]
    have htr : ContDiffAt ℝ (k : ℕ)
        (fun z : ℝ × ℝ => (z.1, z.2 - (toIocDiv Real.two_pi_pos (-π) z₀.2 : ℤ) * (2 * π))) z₀ :=
      (contDiffAt_fst.prodMk (contDiffAt_snd.sub contDiffAt_const))
    have hloc' : ContDiffAt ℝ (k : ℕ) (graphScalarT P Z)
        (z₀.1, z₀.2 - (toIocDiv Real.two_pi_pos (-π) z₀.2 : ℤ) * (2 * π)) := by
      rwa [hY₀_eq]
    exact hloc'.comp z₀ htr
  by_cases hnear : P.hi + 3 / 8 * (π - P.hi) < |Y₀|
  · set ε : ℝ := (π - P.hi) / 24
    have hε : 0 < ε := by positivity
    have hev : graphScalarT P Z =ᶠ[𝓝 (z₀.1, Y₀)] fun _ => P.b π := by
      have hopen : IsOpen {z : ℝ × ℝ | |z.2 - Y₀| < ε} :=
        isOpen_lt (continuous_abs.comp (continuous_snd.sub continuous_const)) continuous_const
      filter_upwards [hopen.mem_nhds (by simp [hε])] with z hz
      by_cases hz_le : |z.2| ≤ π
      · exact graphScalarT_eq_b_pi_of_near_pi hP (fun q _ => hM0_hi q) z.1 z.2
          ⟨by have := abs_sub_abs_le_abs_sub Y₀ z.2; rw [abs_sub_comm] at this; dsimp only [ε] at hz; linarith, hz_le⟩
      · push Not at hz_le
        rcases le_total 0 z.2 with h0 | h0
        · rw [abs_of_nonneg h0] at hz_le
          have hsh_eq : graphScalarT P Z z = graphScalarT P Z (z.1, z.2 - 2 * π) := by
            have := hper_y z.1 (z.2 - 2 * π); simpa only [sub_add_cancel, Prod.mk.eta] using this
          rw [hsh_eq]
          have hz2_lt : z.2 < π + ε := by have := (abs_lt.1 hz).2; linarith [hY₀_mem.2]
          exact graphScalarT_eq_b_pi_of_near_pi hP (fun q _ => hM0_hi q) z.1 (z.2 - 2 * π)
            ⟨by rw [abs_of_nonpos (by dsimp only [ε] at hz2_lt; linarith [pi_pos])]; dsimp only [ε] at hz2_lt; linarith,
             by rw [abs_of_nonpos (by dsimp only [ε] at hz2_lt; linarith [pi_pos])]; linarith⟩
        · rw [abs_of_nonpos h0] at hz_le
          have hsh_eq : graphScalarT P Z z = graphScalarT P Z (z.1, z.2 + 2 * π) := by
            simpa only [Prod.mk.eta] using (hper_y z.1 z.2).symm
          rw [hsh_eq]
          have hz2_gt : -π - ε < z.2 := by have := (abs_lt.1 hz).1; linarith [hY₀_mem.1]
          exact graphScalarT_eq_b_pi_of_near_pi hP (fun q _ => hM0_hi q) z.1 (z.2 + 2 * π)
            ⟨by rw [abs_of_nonneg (by dsimp only [ε] at hz2_gt; linarith [pi_pos])]; dsimp only [ε] at hz2_gt; linarith,
             by rw [abs_of_nonneg (by dsimp only [ε] at hz2_gt; linarith [pi_pos])]; linarith⟩
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · push Not at hnear
    let g : ℝ → ℝ := fun y => y + Z (z₀.1, y)
    have hg_cont : Continuous g :=
      continuous_id.add (hZ_cd1.continuous.comp (continuous_const.prodMk continuous_id))
    have hlow : g (-π) ≤ Y₀ := by
      have := (abs_le.1 (hM0_hi (z₀.1, -π))).2
      have := (abs_le.1 hnear).1
      dsimp only [g]; linarith
    have hhigh : Y₀ ≤ g π := by
      have := (abs_le.1 (hM0_hi (z₀.1, π))).1
      have := (abs_le.1 hnear).2
      dsimp only [g]; linarith
    obtain ⟨y₀, _, hy₀_eq⟩ := intermediate_value_Icc (by linarith [pi_pos] : -π ≤ π)
      hg_cont.continuousOn ⟨hlow, hhigh⟩
    let Φ : ℝ × ℝ → ℝ × ℝ := fun q => (q.1, q.2 + Z q)
    have hΦ_cd : ContDiff ℝ (k : ℕ) Φ := contDiff_fst.prodMk (contDiff_snd.add hZ_cd)
    set a₀ : ℝ := fderiv ℝ Z (z₀.1, y₀) (1, 0)
    set b₀ : ℝ := 1 + fderiv ℝ Z (z₀.1, y₀) (0, 1)
    have hb₀_ge : 1 / 2 ≤ b₀ := by
      have h1 : |fderiv ℝ Z (z₀.1, y₀) (0, 1)| ≤ 1 / 2 := by
        have h2 := (fderiv ℝ Z (z₀.1, y₀)).le_opNorm (0, 1)
        have h3 : ‖((0 : ℝ), (1 : ℝ))‖ = 1 := by simp [Prod.norm_def]
        rw [h3, mul_one, Real.norm_eq_abs] at h2
        exact h2.trans (hZ1 (z₀.1, y₀))
      have := (abs_le.1 h1).1; dsimp only [b₀]; linarith
    have hb₀_pos : 0 < b₀ := by linarith
    let L := shearCLE a₀ b₀ hb₀_pos.ne'
    have hΦ_fd : HasFDerivAt Φ (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (z₀.1, y₀) := by
      have hfd_Z := (hZ_cd1.differentiable one_ne_zero (z₀.1, y₀)).hasFDerivAt
      have hfd_Φ : HasFDerivAt Φ ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
          (ContinuousLinearMap.snd ℝ ℝ ℝ + fderiv ℝ Z (z₀.1, y₀))) (z₀.1, y₀) :=
        (hasFDerivAt_fst (p := (z₀.1, y₀))).prodMk ((hasFDerivAt_snd (p := (z₀.1, y₀))).add hfd_Z)
      have hfeq : (ContinuousLinearMap.fst ℝ ℝ ℝ).prod
          (ContinuousLinearMap.snd ℝ ℝ ℝ + fderiv ℝ Z (z₀.1, y₀)) = (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) := by
        refine ContinuousLinearMap.ext fun v => Prod.ext rfl ?_
        change v.2 + fderiv ℝ Z (z₀.1, y₀) v = a₀ * v.1 + b₀ * v.2
        have hlin : fderiv ℝ Z (z₀.1, y₀) v = v.1 * a₀ + v.2 * fderiv ℝ Z (z₀.1, y₀) (0, 1) := by
          have hv : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
          conv_lhs => rw [hv]
          rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
        rw [hlin]; dsimp only [a₀, b₀]; ring
      rwa [← hfeq]
    have hcdAt : ContDiffAt ℝ (k : ℕ) Φ (z₀.1, y₀) := hΦ_cd.contDiffAt
    let Φinv := hcdAt.localInverse hΦ_fd hk_ne
    have hΦ_at : Φ (z₀.1, y₀) = (z₀.1, Y₀) := Prod.ext rfl hy₀_eq
    have hinv_cd : ContDiffAt ℝ (k : ℕ) Φinv (z₀.1, Y₀) := by
      rw [← hΦ_at]; exact hcdAt.to_localInverse hΦ_fd hk_ne
    have hΦ_sfd : HasStrictFDerivAt Φ (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (z₀.1, y₀) :=
      hcdAt.hasStrictFDerivAt hΦ_fd hk_ne
    have hinv_right : ∀ᶠ z in 𝓝 (z₀.1, Y₀), Φ (Φinv z) = z := by
      rw [← hΦ_at]; exact hΦ_sfd.eventually_right_inverse
    have hinv_at : Φinv (z₀.1, Y₀) = (z₀.1, y₀) := by
      rw [← hΦ_at]; exact hΦ_sfd.localInverse_apply_image
    have hy₀_lt : |y₀| < P.hi + 11 / 16 * (π - P.hi) := by
      have h1 : |y₀| ≤ |Y₀| + |Z (z₀.1, y₀)| := by
        have heq : y₀ = Y₀ - Z (z₀.1, y₀) := by dsimp only [g] at hy₀_eq; linarith
        calc |y₀| = |Y₀ - Z (z₀.1, y₀)| := congrArg abs heq
          _ ≤ |Y₀| + |Z (z₀.1, y₀)| := abs_sub _ _
      have h2 := hM0_hi (z₀.1, y₀)
      linarith
    have hev_y : ∀ᶠ z in 𝓝 (z₀.1, Y₀), |(Φinv z).2| < P.hi + 11 / 16 * (π - P.hi) := by
      have hopen : IsOpen {q : ℝ × ℝ | |q.2| < P.hi + 11 / 16 * (π - P.hi)} :=
        isOpen_lt (continuous_abs.comp continuous_snd) continuous_const
      exact hinv_cd.continuousAt.eventually (hopen.mem_nhds (by rwa [hinv_at]))
    have hev_eq : graphScalarT P Z =ᶠ[𝓝 (z₀.1, Y₀)] fun z => P.b (Φinv z).2 := by
      filter_upwards [hinv_right, hev_y] with z hz_ri hz_y
      conv_lhs => rw [← hz_ri]
      exact graphScalarT_comp_add_eq_b hP hZ_cd1 hZ0 hZ1 (Φinv z).1 (Φinv z).2 hz_y.le
    exact ((hP.b_smooth.of_le (by simp)).contDiffAt.comp (z₀.1, Y₀)
      (contDiffAt_snd.comp (z₀.1, Y₀) hinv_cd)).congr_of_eventuallyEq hev_eq

/-- For `SmoothBdd P Z` and `CmLe P 1 Z δ` with `δ` small enough,
`graphScalarT P Z` is `ContDiff ℝ ∞` on all of `ℝ²`! -/
theorem graphScalarT_smooth_of_smoothBdd {P : Profile} (hP : P.IsTorus)
    {Z : ℝ × ℝ → ℝ} (hZ_sm : SmoothBdd P Z)
    (hZ0 : ∀ q : ℝ × ℝ, q.2 ∈ P.E → |Z q| ≤ min (P.lo / 4) ((π - P.hi) / 4))
    (hZ1 : ∀ q : ℝ × ℝ, q.2 ∈ P.E → ‖fderivWithin ℝ Z (univ ×ˢ P.E) q‖ ≤ 1 / 4) :
    ContDiff ℝ ∞ (graphScalarT P Z) := by
  have hlo : 0 < P.lo := hP.lo_pos
  have hlt : P.lo < P.hi := hP.lo_lt_hi
  have hhi : P.hi < π := hP.hi_lt_pi
  rw [contDiff_infty]
  intro k
  suffices h : ContDiff ℝ ((max k 1 : ℕ) : ℕ) (graphScalarT P Z) from
    h.of_le (by exact_mod_cast le_max_left k 1)
  set k' : ℕ := max k 1
  have hk' : 1 ≤ k' := le_max_right k 1
  have hk'_ne : ((k' : ℕ) : WithTop ℕ∞) ≠ 0 := by
    intro h0
    have hk'0 : k' = 0 := Nat.cast_eq_zero.mp (by exact_mod_cast h0)
    omega
  obtain ⟨Ck, hZ_cm⟩ := hZ_sm k'
  obtain ⟨Cext, hCext_pos, hExt⟩ := StripExt.stripExtOp_contDiff_and_bound hlo hlt k'
  let Ze : ℝ × ℝ → ℝ := StripExt.stripExtOp P.lo P.hi hlo hlt k' Z
  have hE_eq : P.E = Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi := by
    ext y; simp only [Profile.E, mem_ofPred_eq, mem_union, mem_Icc]
    rcases le_total 0 y with h0 | h0
    · rw [abs_of_nonneg h0]; constructor
      · intro h; exact Or.inr h
      · rintro (⟨_, h2⟩ | h)
        · linarith
        · exact h
    · rw [abs_of_nonpos h0]; constructor
      · intro h; exact Or.inl ⟨by linarith, by linarith⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, _⟩)
        · exact ⟨by linarith, by linarith⟩
        · linarith
  have hCk_nn : 0 ≤ Ck := (norm_nonneg _).trans (hZ_cm.2 0 (Nat.zero_le _) (0, P.lo)
    ⟨trivial, by rw [Profile.E, mem_ofPred_eq, abs_of_pos hlo]; exact ⟨le_rfl, hlt.le⟩⟩)
  have hZe_props := hExt Z Ck hCk_nn (by simpa [hE_eq] using hZ_cm.1)
    (fun l hl q hq => by rw [← hE_eq] at hq ⊢; exact hZ_cm.2 l hl q hq)
  have hZe_cd : ContDiff ℝ (k' : ℕ) Ze := hZe_props.1
  have hZe_cd1 : ContDiff ℝ (1 : ℕ) Ze := hZe_cd.of_le (by exact_mod_cast hk')
  have hZe_eq : ∀ q : ℝ × ℝ, q.2 ∈ P.E → Ze q = Z q := fun q hq =>
    StripExt.stripExtOp_eq_of_mem hlo hlt k' Z (by rwa [← hE_eq])
  have hper_y : ∀ x Y : ℝ, graphScalarT P Z (x, Y + 2 * π) = graphScalarT P Z (x, Y) := fun x Y => by
    unfold graphScalarT; rw [toIocMod_add_right]
  rw [contDiff_iff_contDiffAt]
  intro z₀
  set Y₀ := toIocMod Real.two_pi_pos (-π) z₀.2
  have hY₀_mem : Y₀ ∈ Ioc (-π) π := by
    have := toIocMod_mem_Ioc Real.two_pi_pos (-π) z₀.2
    rwa [show -π + 2 * π = π by ring] at this
  have hshift_eq : ∀ z : ℝ × ℝ, graphScalarT P Z z =
      graphScalarT P Z (z.1, z.2 - (toIocDiv Real.two_pi_pos (-π) z₀.2 : ℤ) * (2 * π)) := fun z => by
    have h1 := Function.Periodic.int_mul (f := fun Y => graphScalarT P Z (z.1, Y))
      (hper_y z.1) (toIocDiv Real.two_pi_pos (-π) z₀.2)
      (z.2 - (toIocDiv Real.two_pi_pos (-π) z₀.2 : ℤ) * (2 * π))
    simp only [sub_add_cancel] at h1
    simpa only [Prod.mk.eta] using h1
  have hY₀_eq : z₀.2 - (toIocDiv Real.two_pi_pos (-π) z₀.2 : ℤ) * (2 * π) = Y₀ := by
    have h := toIocMod_sub_self Real.two_pi_pos (-π) z₀.2
    rw [zsmul_eq_mul, Int.cast_neg] at h; dsimp only [Y₀]; linarith
  suffices hloc : ContDiffAt ℝ (k' : ℕ) (graphScalarT P Z) (z₀.1, Y₀) by
    have hcomp : graphScalarT P Z =
        (graphScalarT P Z) ∘ (fun z : ℝ × ℝ => (z.1, z.2 - (toIocDiv Real.two_pi_pos (-π) z₀.2 : ℤ) * (2 * π))) :=
      funext hshift_eq
    rw [hcomp]
    have htr : ContDiffAt ℝ (k' : ℕ)
        (fun z : ℝ × ℝ => (z.1, z.2 - (toIocDiv Real.two_pi_pos (-π) z₀.2 : ℤ) * (2 * π))) z₀ :=
      (contDiffAt_fst.prodMk (contDiffAt_snd.sub contDiffAt_const))
    have hloc' : ContDiffAt ℝ (k' : ℕ) (graphScalarT P Z)
        (z₀.1, z₀.2 - (toIocDiv Real.two_pi_pos (-π) z₀.2 : ℤ) * (2 * π)) := by
      rwa [hY₀_eq]
    exact hloc'.comp z₀ htr
  have hU_D : UniqueDiffOn ℝ ((univ : Set ℝ) ×ˢ P.E) := by
    rw [hE_eq]
    exact uniqueDiffOn_univ.prod fun y hy => hy.elim
      (fun h => (uniqueDiffOn_Icc (show -P.hi < -P.lo by linarith) y h).mono subset_union_left)
      (fun h => (uniqueDiffOn_Icc hlt y h).mono subset_union_right)
  have hZ_lip_branch : ∀ x y₁ y₂ : ℝ, y₁ ∈ P.E → y₂ ∈ P.E → 0 < y₁ * y₂ →
      |Z (x, y₁) - Z (x, y₂)| ≤ (1 / 4) * |y₁ - y₂| := fun x y₁ y₂ hy₁ hy₂ hsign => by
    have hseg : ∀ t ∈ uIcc y₁ y₂, (x, t) ∈ (univ : Set ℝ) ×ˢ P.E := fun t ht => by
      refine ⟨trivial, ?_⟩
      rcases lt_or_gt_of_ne (show y₁ ≠ 0 from fun h => by simp [h] at hsign) with h1 | h1
      · have h2 : y₂ < 0 := by nlinarith
        have ha : -P.hi ≤ y₁ ∧ y₁ ≤ -P.lo := by have := abs_le.1 hy₁.2; have := hy₁.1; rw [abs_of_neg h1] at this; exact ⟨by linarith, by linarith⟩
        have hb : -P.hi ≤ y₂ ∧ y₂ ≤ -P.lo := by have := abs_le.1 hy₂.2; have := hy₂.1; rw [abs_of_neg h2] at this; exact ⟨by linarith, by linarith⟩
        have ht' : -P.hi ≤ t ∧ t ≤ -P.lo := by
          rcases le_total y₁ y₂ with hle | hle
          · rw [uIcc_of_le hle] at ht; exact ⟨ha.1.trans ht.1, ht.2.trans hb.2⟩
          · rw [uIcc_of_ge hle] at ht; exact ⟨hb.1.trans ht.1, ht.2.trans ha.2⟩
        rw [Profile.E, mem_ofPred_eq, abs_of_neg (by linarith)]; exact ⟨by linarith, by linarith⟩
      · have h2 : 0 < y₂ := by nlinarith
        have ha : P.lo ≤ y₁ ∧ y₁ ≤ P.hi := by rw [Profile.E, mem_ofPred_eq, abs_of_pos h1] at hy₁; exact hy₁
        have hb : P.lo ≤ y₂ ∧ y₂ ≤ P.hi := by rw [Profile.E, mem_ofPred_eq, abs_of_pos h2] at hy₂; exact hy₂
        have ht' : P.lo ≤ t ∧ t ≤ P.hi := by
          rcases le_total y₁ y₂ with hle | hle
          · rw [uIcc_of_le hle] at ht; exact ⟨ha.1.trans ht.1, ht.2.trans hb.2⟩
          · rw [uIcc_of_ge hle] at ht; exact ⟨hb.1.trans ht.1, ht.2.trans ha.2⟩
        rw [Profile.E, mem_ofPred_eq, abs_of_pos (by linarith)]; exact ht'
    have hfd_eq : ∀ t ∈ uIcc y₁ y₂, fderiv ℝ Ze (x, t) = fderivWithin ℝ Z (univ ×ˢ P.E) (x, t) := fun t ht => by
      have hmem := hseg t ht
      have h1 : HasFDerivWithinAt Ze (fderiv ℝ Ze (x, t)) (univ ×ˢ P.E) (x, t) :=
        (hZe_cd1.differentiable one_ne_zero (x, t)).hasFDerivAt.hasFDerivWithinAt
      have h2 : HasFDerivWithinAt Z (fderiv ℝ Ze (x, t)) (univ ×ˢ P.E) (x, t) :=
        h1.congr (fun q hq => (hZe_eq q hq.2).symm) (hZe_eq (x, t) hmem.2).symm
      exact (h2.fderivWithin (hU_D (x, t) hmem)).symm
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun s => Ze (x, s)) (f' := fun t => fderiv ℝ Ze (x, t) (0, 1))
      (fun t _ => ((hZe_cd1.differentiable one_ne_zero (x, t)).hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_const t x).prodMk (hasDerivAt_id t))).hasDerivWithinAt)
      (fun t ht => by
        rw [hfd_eq t ht]
        exact ((fderivWithin ℝ Z (univ ×ˢ P.E) (x, t)).le_opNorm (0, 1)).trans (by
          have h1 : ‖((0 : ℝ), (1 : ℝ))‖ = 1 := by simp [Prod.norm_def]
          rw [h1, mul_one]; exact hZ1 (x, t) (hseg t ht).2))
      (convex_uIcc y₁ y₂) right_mem_uIcc left_mem_uIcc
    rw [hZe_eq (x, y₁) hy₁, hZe_eq (x, y₂) hy₂, Real.norm_eq_abs, Real.norm_eq_abs] at hmv
    exact hmv
  have hZ_mono_E : ∀ x y₁ y₂ : ℝ, y₁ ∈ P.E → y₂ ∈ P.E → y₁ < y₂ → y₁ + Z (x, y₁) < y₂ + Z (x, y₂) := fun x y₁ y₂ hy₁ hy₂ hlt' => by
    by_cases hs : 0 < y₁ * y₂
    · have h := hZ_lip_branch x y₁ y₂ hy₁ hy₂ hs
      rw [abs_of_neg (sub_neg.2 hlt')] at h
      linarith [(abs_le.1 h).2]
    · have hy₁_neg : y₁ ≤ -P.lo := by
        rcases lt_or_gt_of_ne (show y₁ ≠ 0 from fun h => by have := hy₁.1; rw [h, abs_zero] at this; linarith) with h1 | h1
        · have := hy₁.1; rw [abs_of_neg h1] at this; linarith
        · have h2 : 0 < y₂ := lt_trans h1 hlt'
          exact absurd (mul_pos h1 h2) hs
      have hy₂_pos : P.lo ≤ y₂ := by
        rcases lt_or_gt_of_ne (show y₂ ≠ 0 from fun h => by have := hy₂.1; rw [h, abs_zero] at this; linarith) with h2 | h2
        · have h1 : y₁ < 0 := lt_trans hlt' h2
          exact absurd (mul_pos_of_neg_of_neg h1 h2) hs
        · have := hy₂.1; rw [abs_of_pos h2] at this; exact this
      have hz1 := (abs_le.1 ((hZ0 (x, y₁) hy₁).trans (min_le_left _ _))).2
      have hz2 := (abs_le.1 ((hZ0 (x, y₂) hy₂).trans (min_le_left _ _))).1
      linarith
  have hlo_mem : P.lo ∈ P.E := ⟨by rw [abs_of_pos hlo], by rw [abs_of_pos hlo]; exact hlt.le⟩
  have hhi_mem : P.hi ∈ P.E := ⟨by rw [abs_of_pos (hlo.trans hlt)]; exact hlt.le, by rw [abs_of_pos (hlo.trans hlt)]⟩
  have hmlo_mem : -P.lo ∈ P.E := by simpa [Profile.E] using hlo_mem
  have hmhi_mem : -P.hi ∈ P.E := by simpa [Profile.E] using hhi_mem
  by_cases hA : -P.lo + Z (z₀.1, -P.lo) < Y₀ ∧ Y₀ < P.lo + Z (z₀.1, P.lo)
  · have hopen : IsOpen {z : ℝ × ℝ | -P.lo + Ze (z.1, -P.lo) < z.2 ∧ z.2 < P.lo + Ze (z.1, P.lo) ∧ |z.2| < π} :=
      (isOpen_lt (continuous_const.add (hZe_cd1.continuous.comp (continuous_fst.prodMk continuous_const))) continuous_snd).inter
        ((isOpen_lt continuous_snd (continuous_const.add (hZe_cd1.continuous.comp (continuous_fst.prodMk continuous_const)))).inter
          (isOpen_lt (continuous_abs.comp continuous_snd) continuous_const))
    have hz₀_in : (z₀.1, Y₀) ∈ {z : ℝ × ℝ | -P.lo + Ze (z.1, -P.lo) < z.2 ∧ z.2 < P.lo + Ze (z.1, P.lo) ∧ |z.2| < π} := by
      simp only [mem_ofPred_eq, hZe_eq (z₀.1, -P.lo) hmlo_mem, hZe_eq (z₀.1, P.lo) hlo_mem]
      refine ⟨hA.1, hA.2, ?_⟩
      have h1 := (abs_le.1 ((hZ0 (z₀.1, -P.lo) hmlo_mem).trans (min_le_right _ _))).1
      have h2 := (abs_le.1 ((hZ0 (z₀.1, P.lo) hlo_mem).trans (min_le_right _ _))).2
      rw [abs_lt]; constructor <;> linarith [hA.1, hA.2, hlt, hhi]
    have hev : graphScalarT P Z =ᶠ[𝓝 (z₀.1, Y₀)] fun _ => P.b 0 := by
      filter_upwards [hopen.mem_nhds hz₀_in] with z hz
      simp only [hZe_eq (z.1, -P.lo) hmlo_mem, hZe_eq (z.1, P.lo) hlo_mem] at hz
      have hioc : toIocMod Real.two_pi_pos (-π) z.2 = z.2 :=
        (toIocMod_eq_self Real.two_pi_pos).2 (by
          rw [show -π + 2 * π = π by ring]
          have := abs_lt.1 hz.2.2; exact ⟨this.1, this.2.le⟩)
      unfold graphScalarT; rw [hioc]; unfold graphScalar; dsimp only
      have hne : ∃ t ∈ P.E, t + Z (z.1, t) ≤ z.2 := ⟨-P.lo, hmlo_mem, hz.1.le⟩
      simp only [hne, ↓reduceIte]
      have hsSup : sSup {t | t ∈ P.E ∧ t + Z (z.1, t) ≤ z.2} = -P.lo := by
        refine le_antisymm (csSup_le ⟨-P.lo, hmlo_mem, hz.1.le⟩ fun t ht => ?_)
          (le_csSup ⟨P.hi, fun t ht => (abs_le.1 ht.1.2).2⟩ ⟨hmlo_mem, hz.1.le⟩)
        rcases le_total 0 t with h0 | h0
        · have ht_ge : P.lo ≤ t := by have := ht.1.1; rwa [abs_of_nonneg h0] at this
          rcases eq_or_lt_of_le ht_ge with rfl | hgt
          · linarith [ht.2, hz.2.1]
          · have := hZ_mono_E z.1 P.lo t hlo_mem ht.1 hgt; linarith [ht.2, hz.2.1]
        · have := ht.1.1; rw [abs_of_nonpos h0] at this; linarith
      rw [hsSup, torus_b_even hP P.lo, torus_b_eq_zero_on_Icc hP ⟨hlo.le, le_rfl⟩]
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · by_cases hB : P.hi + Z (z₀.1, P.hi) < Y₀ ∨ Y₀ < -P.hi + Z (z₀.1, -P.hi)
    · have hopen_B : IsOpen {z : ℝ × ℝ | P.hi + Ze (z.1, P.hi) < z.2 ∨ z.2 < -P.hi + Ze (z.1, -P.hi)} :=
        (isOpen_lt (continuous_const.add (hZe_cd1.continuous.comp (continuous_fst.prodMk continuous_const))) continuous_snd).union
          (isOpen_lt continuous_snd (continuous_const.add (hZe_cd1.continuous.comp (continuous_fst.prodMk continuous_const))))
      have hz₀_B : (z₀.1, Y₀) ∈ {z : ℝ × ℝ | P.hi + Ze (z.1, P.hi) < z.2 ∨ z.2 < -P.hi + Ze (z.1, -P.hi)} := by
        simp only [mem_ofPred_eq, hZe_eq (z₀.1, P.hi) hhi_mem, hZe_eq (z₀.1, -P.hi) hmhi_mem]; exact hB
      have hopen_band : IsOpen {z : ℝ × ℝ | |z.2 - Y₀| < (π - P.hi) / 4} :=
        isOpen_lt (continuous_abs.comp (continuous_snd.sub continuous_const)) continuous_const
      have hev : graphScalarT P Z =ᶠ[𝓝 (z₀.1, Y₀)] fun _ => P.b π := by
        filter_upwards [(hopen_B.inter hopen_band).mem_nhds ⟨hz₀_B, by simp [show 0 < (π - P.hi) / 4 by positivity]⟩] with z ⟨hzB, hzD⟩
        dsimp only [mem_ofPred_eq] at hzB
        rw [hZe_eq (z.1, P.hi) hhi_mem, hZe_eq (z.1, -P.hi) hmhi_mem] at hzB
        have hzD' : |z.2 - Y₀| < (π - P.hi) / 4 := hzD
        by_cases hz_le : |z.2| ≤ π
        · have hmod_ge : P.hi + Z (z.1, P.hi) < toIocMod Real.two_pi_pos (-π) z.2 ∨
              toIocMod Real.two_pi_pos (-π) z.2 < -P.hi + Z (z.1, -P.hi) := by
            by_cases hneg : z.2 = -π
            · left
              have h1 : toIocMod Real.two_pi_pos (-π) (-π) = π := by
                have h2 := toIocMod_add_right Real.two_pi_pos (-π) (-π)
                rw [show -π + 2 * π = π by ring] at h2
                rw [← h2]; exact (toIocMod_eq_self Real.two_pi_pos).2 ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
              rw [hneg, h1]
              have := (abs_le.1 ((hZ0 (z.1, P.hi) hhi_mem).trans (min_le_right _ _))).2; linarith
            · have h1 : toIocMod Real.two_pi_pos (-π) z.2 = z.2 :=
                (toIocMod_eq_self Real.two_pi_pos).2 (by
                  have ⟨a1, a2⟩ := abs_le.1 hz_le; rw [show -π + 2 * π = π by ring]
                  exact ⟨lt_of_le_of_ne a1 (Ne.symm hneg), a2⟩)
              rwa [h1]
          unfold graphScalarT graphScalar; dsimp only
          set Y' := toIocMod Real.two_pi_pos (-π) z.2
          rcases hmod_ge with hgt | hlt'
          · have hne : ∃ t ∈ P.E, t + Z (z.1, t) ≤ Y' := ⟨P.hi, hhi_mem, hgt.le⟩
            simp only [hne, ↓reduceIte]
            have hsSup : sSup {t | t ∈ P.E ∧ t + Z (z.1, t) ≤ Y'} = P.hi :=
              le_antisymm (csSup_le ⟨P.hi, hhi_mem, hgt.le⟩ fun t ht => (abs_le.1 ht.1.2).2)
                (le_csSup ⟨P.hi, fun t ht => (abs_le.1 ht.1.2).2⟩ ⟨hhi_mem, hgt.le⟩)
            rw [hsSup, torus_b_eq_pi_on_Icc hP ⟨le_rfl, hhi.le⟩]
          · have hnone : ¬ ∃ t ∈ P.E, t + Z (z.1, t) ≤ Y' := by
              rintro ⟨t, htE, htle⟩
              have ht_ge : -P.hi ≤ t := (abs_le.1 htE.2).1
              rcases eq_or_lt_of_le ht_ge with rfl | hgt
              · linarith
              · have := hZ_mono_E z.1 (-P.hi) t hmhi_mem htE hgt; linarith
            simp only [hnone, ↓reduceIte, torus_b_eq_pi_on_Icc hP ⟨le_rfl, hhi.le⟩]
        · push Not at hz_le
          rcases le_total 0 z.2 with h0 | h0
          · rw [abs_of_nonneg h0] at hz_le
            have hsh : graphScalarT P Z z = graphScalarT P Z (z.1, z.2 - 2 * π) := by
              have := hper_y z.1 (z.2 - 2 * π); simpa only [sub_add_cancel, Prod.mk.eta] using this
            rw [hsh]
            have hz2_lt : z.2 < π + (π - P.hi) / 4 := by have := (abs_lt.1 hzD').2; linarith [hY₀_mem.2]
            exact graphScalarT_eq_b_pi_of_near_pi hP
              (fun q hq => (hZ0 q hq).trans (min_le_right _ _)) z.1 (z.2 - 2 * π)
              ⟨by rw [abs_of_nonpos (by linarith [pi_pos])]; linarith,
               by rw [abs_of_nonpos (by linarith [pi_pos])]; linarith⟩
          · rw [abs_of_nonpos h0] at hz_le
            have hsh : graphScalarT P Z z = graphScalarT P Z (z.1, z.2 + 2 * π) := by
              simpa only [Prod.mk.eta] using (hper_y z.1 z.2).symm
            rw [hsh]
            have hz2_gt : -π - (π - P.hi) / 4 < z.2 := by have := (abs_lt.1 hzD').1; linarith [hY₀_mem.1]
            exact graphScalarT_eq_b_pi_of_near_pi hP
              (fun q hq => (hZ0 q hq).trans (min_le_right _ _)) z.1 (z.2 + 2 * π)
              ⟨by rw [abs_of_nonneg (by linarith [pi_pos])]; linarith,
               by rw [abs_of_nonneg (by linarith [pi_pos])]; linarith⟩
      exact contDiffAt_const.congr_of_eventuallyEq hev
    · push Not at hA hB
      have hy₀_ex : ∃ y₀ ∈ P.E, y₀ + Ze (z₀.1, y₀) = Y₀ := by
        have hcont_g : Continuous (fun y => y + Ze (z₀.1, y)) :=
          continuous_id.add (hZe_cd1.continuous.comp (continuous_const.prodMk continuous_id))
        by_cases hlow : Y₀ ≤ -P.lo + Z (z₀.1, -P.lo)
        · have hmemI : Y₀ ∈ Icc (-P.hi + Ze (z₀.1, -P.hi)) (-P.lo + Ze (z₀.1, -P.lo)) :=
            ⟨by rw [hZe_eq (z₀.1, -P.hi) hmhi_mem]; exact hB.2,
             by rw [hZe_eq (z₀.1, -P.lo) hmlo_mem]; exact hlow⟩
          obtain ⟨y₀, hy₀I, hy₀_eq⟩ := intermediate_value_Icc (show -P.hi ≤ -P.lo by linarith)
            hcont_g.continuousOn hmemI
          exact ⟨y₀, by rw [hE_eq]; exact Or.inl hy₀I, hy₀_eq⟩
        · push Not at hlow
          have hhi' : P.lo + Z (z₀.1, P.lo) ≤ Y₀ := hA hlow
          have hmemI : Y₀ ∈ Icc (P.lo + Ze (z₀.1, P.lo)) (P.hi + Ze (z₀.1, P.hi)) :=
            ⟨by rw [hZe_eq (z₀.1, P.lo) hlo_mem]; exact hhi',
             by rw [hZe_eq (z₀.1, P.hi) hhi_mem]; exact hB.1⟩
          obtain ⟨y₀, hy₀I, hy₀_eq⟩ := intermediate_value_Icc hlt.le
            hcont_g.continuousOn hmemI
          exact ⟨y₀, by rw [hE_eq]; exact Or.inr hy₀I, hy₀_eq⟩
      obtain ⟨y₀, hy₀E, hy₀_eq⟩ := hy₀_ex
      have hfd_Ze_y₀ : fderiv ℝ Ze (z₀.1, y₀) = fderivWithin ℝ Z (univ ×ˢ P.E) (z₀.1, y₀) := by
        have h1 : HasFDerivWithinAt Ze (fderiv ℝ Ze (z₀.1, y₀)) (univ ×ˢ P.E) (z₀.1, y₀) :=
          (hZe_cd1.differentiable one_ne_zero (z₀.1, y₀)).hasFDerivAt.hasFDerivWithinAt
        have h2 : HasFDerivWithinAt Z (fderiv ℝ Ze (z₀.1, y₀)) (univ ×ˢ P.E) (z₀.1, y₀) :=
          h1.congr (fun q hq => (hZe_eq q hq.2).symm) (hZe_eq (z₀.1, y₀) hy₀E).symm
        exact (h2.fderivWithin (hU_D (z₀.1, y₀) ⟨trivial, hy₀E⟩)).symm
      let Φ : ℝ × ℝ → ℝ × ℝ := fun q => (q.1, q.2 + Ze q)
      have hΦ_cd : ContDiff ℝ (k' : ℕ) Φ := contDiff_fst.prodMk (contDiff_snd.add hZe_cd)
      set a₀ : ℝ := fderiv ℝ Ze (z₀.1, y₀) (1, 0)
      set b₀ : ℝ := 1 + fderiv ℝ Ze (z₀.1, y₀) (0, 1)
      have hb₀_ge : 3 / 4 ≤ b₀ := by
        have h1 : |fderiv ℝ Ze (z₀.1, y₀) (0, 1)| ≤ 1 / 4 := by
          rw [hfd_Ze_y₀]
          have h2 := (fderivWithin ℝ Z (univ ×ˢ P.E) (z₀.1, y₀)).le_opNorm (0, 1)
          have h3 : ‖((0 : ℝ), (1 : ℝ))‖ = 1 := by simp [Prod.norm_def]
          rw [h3, mul_one, Real.norm_eq_abs] at h2
          exact h2.trans (hZ1 (z₀.1, y₀) hy₀E)
        have := (abs_le.1 h1).1; dsimp only [b₀]; linarith
      have hb₀_pos : 0 < b₀ := by linarith
      let L := shearCLE a₀ b₀ hb₀_pos.ne'
      have hΦ_fd : HasFDerivAt Φ (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (z₀.1, y₀) := by
        have hfd_Z := (hZe_cd1.differentiable one_ne_zero (z₀.1, y₀)).hasFDerivAt
        have hfd_Φ : HasFDerivAt Φ ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
            (ContinuousLinearMap.snd ℝ ℝ ℝ + fderiv ℝ Ze (z₀.1, y₀))) (z₀.1, y₀) :=
          (hasFDerivAt_fst (p := (z₀.1, y₀))).prodMk ((hasFDerivAt_snd (p := (z₀.1, y₀))).add hfd_Z)
        have hfeq : (ContinuousLinearMap.fst ℝ ℝ ℝ).prod
            (ContinuousLinearMap.snd ℝ ℝ ℝ + fderiv ℝ Ze (z₀.1, y₀)) = (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) := by
          refine ContinuousLinearMap.ext fun v => Prod.ext rfl ?_
          change v.2 + fderiv ℝ Ze (z₀.1, y₀) v = a₀ * v.1 + b₀ * v.2
          have hlin : fderiv ℝ Ze (z₀.1, y₀) v = v.1 * a₀ + v.2 * fderiv ℝ Ze (z₀.1, y₀) (0, 1) := by
            have hv : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
            conv_lhs => rw [hv]
            rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
          rw [hlin]; dsimp only [a₀, b₀]; ring
        rwa [← hfeq]
      have hcdAt : ContDiffAt ℝ (k' : ℕ) Φ (z₀.1, y₀) := hΦ_cd.contDiffAt
      let Φinv := hcdAt.localInverse hΦ_fd hk'_ne
      have hΦ_at : Φ (z₀.1, y₀) = (z₀.1, Y₀) := Prod.ext rfl hy₀_eq
      have hinv_cd : ContDiffAt ℝ (k' : ℕ) Φinv (z₀.1, Y₀) := by
        rw [← hΦ_at]; exact hcdAt.to_localInverse hΦ_fd hk'_ne
      have hΦ_sfd : HasStrictFDerivAt Φ (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (z₀.1, y₀) :=
        hcdAt.hasStrictFDerivAt hΦ_fd hk'_ne
      have hinv_right : ∀ᶠ z in 𝓝 (z₀.1, Y₀), Φ (Φinv z) = z := by
        rw [← hΦ_at]; exact hΦ_sfd.eventually_right_inverse
      have hinv_at : Φinv (z₀.1, Y₀) = (z₀.1, y₀) := by
        rw [← hΦ_at]; exact hΦ_sfd.localInverse_apply_image
      have hδ_ex : ∃ δ > 0, δ < min (P.lo / 4) ((π - P.hi) / 4) ∧
          ∀ q : ℝ × ℝ, |q.1 - z₀.1| < δ → |q.2 - y₀| < δ →
            ‖fderiv ℝ Ze q‖ ≤ 1 / 2 ∧ |q.2 + Ze q| < π := by
        have hopen1 : IsOpen {q : ℝ × ℝ | ‖fderiv ℝ Ze q‖ < 1 / 2} :=
          isOpen_lt (hZe_cd1.continuous_fderiv one_ne_zero).norm continuous_const
        have hopen2 : IsOpen {q : ℝ × ℝ | |q.2 + Ze q| < π} :=
          isOpen_lt (continuous_abs.comp (continuous_snd.add hZe_cd1.continuous)) continuous_const
        have hmem1 : (z₀.1, y₀) ∈ {q : ℝ × ℝ | ‖fderiv ℝ Ze q‖ < 1 / 2} := by
          simp only [mem_ofPred_eq, hfd_Ze_y₀]
          exact lt_of_le_of_lt (hZ1 (z₀.1, y₀) hy₀E) (by norm_num)
        have hmem2 : (z₀.1, y₀) ∈ {q : ℝ × ℝ | |q.2 + Ze q| < π} := by
          simp only [mem_ofPred_eq, hZe_eq (z₀.1, y₀) hy₀E]
          calc |y₀ + Z (z₀.1, y₀)| ≤ |y₀| + |Z (z₀.1, y₀)| := abs_add_le _ _
            _ ≤ P.hi + (π - P.hi) / 4 := add_le_add hy₀E.2 ((hZ0 _ hy₀E).trans (min_le_right _ _))
            _ < π := by linarith
        obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.1 (hopen1.inter hopen2) (z₀.1, y₀) ⟨hmem1, hmem2⟩
        refine ⟨min (r / 2) (min (P.lo / 8) ((π - P.hi) / 8)), by positivity,
          lt_of_le_of_lt (min_le_right _ _) (by
            rcases le_total (P.lo / 4) ((π - P.hi) / 4) with h | h
            · rw [min_eq_left h]; exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
            · rw [min_eq_right h]; exact lt_of_le_of_lt (min_le_right _ _) (by linarith)),
          fun q hq1 hq2 => ?_⟩
        have hmem_ball : q ∈ Metric.ball (z₀.1, y₀) r := by
          rw [Metric.mem_ball, Prod.dist_eq]
          exact max_lt (lt_of_lt_of_le hq1 ((min_le_left _ _).trans (by linarith)))
            (lt_of_lt_of_le hq2 ((min_le_left _ _).trans (by linarith)))
        exact ⟨(hr_ball hmem_ball).1.le, (hr_ball hmem_ball).2⟩
      obtain ⟨δ, hδ_pos, hδ_small, hδ_prop⟩ := hδ_ex
      have hev_ball : ∀ᶠ z in 𝓝 (z₀.1, Y₀),
          |(Φinv z).1 - z₀.1| < δ ∧ |(Φinv z).2 - y₀| < δ := by
        have hopen : IsOpen {q : ℝ × ℝ | |q.1 - z₀.1| < δ ∧ |q.2 - y₀| < δ} :=
          (isOpen_lt (continuous_abs.comp (continuous_fst.sub continuous_const)) continuous_const).inter
            (isOpen_lt (continuous_abs.comp (continuous_snd.sub continuous_const)) continuous_const)
        exact hinv_cd.continuousAt.eventually (hopen.mem_nhds (by simp [hinv_at, hδ_pos]))
      have hev_eq : graphScalarT P Z =ᶠ[𝓝 (z₀.1, Y₀)] fun z => P.b (Φinv z).2 := by
        filter_upwards [hinv_right, hev_ball] with z hz_ri ⟨hb1, hb2⟩
        set x := (Φinv z).1
        set y := (Φinv z).2
        have hΦ_z : (x, y + Ze (x, y)) = z := hz_ri
        have hY_lt : |y + Ze (x, y)| < π := (hδ_prop (x, y) hb1 hb2).2
        have hloc_mono : ∀ t₁ t₂ : ℝ, |t₁ - y₀| < δ → |t₂ - y₀| < δ → t₁ < t₂ →
            t₁ + Ze (x, t₁) < t₂ + Ze (x, t₂) := fun t₁ t₂ ht1 ht2 hlt' => by
          have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
            (f := fun s => Ze (x, s)) (f' := fun t => fderiv ℝ Ze (x, t) (0, 1))
            (fun t _ => ((hZe_cd1.differentiable one_ne_zero (x, t)).hasFDerivAt.comp_hasDerivAt t
              ((hasDerivAt_const t x).prodMk (hasDerivAt_id t))).hasDerivWithinAt)
            (fun t ht => by
              have htd : |t - y₀| < δ := by
                have h1 : t₁ ≤ t ∧ t ≤ t₂ := by rwa [uIcc_of_le hlt'.le] at ht
                rw [abs_lt] at ht1 ht2 ⊢
                exact ⟨by linarith, by linarith⟩
              exact ((fderiv ℝ Ze (x, t)).le_opNorm (0, 1)).trans (by
                have h1 : ‖((0 : ℝ), (1 : ℝ))‖ = 1 := by simp [Prod.norm_def]
                rw [h1, mul_one]; exact (hδ_prop (x, t) hb1 htd).1))
            (convex_uIcc t₁ t₂) right_mem_uIcc left_mem_uIcc
          rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_neg (sub_neg.2 hlt')] at hmv
          linarith [(abs_le.1 hmv).2]
        rw [← hΦ_z]
        have hioc : toIocMod Real.two_pi_pos (-π) (y + Ze (x, y)) = y + Ze (x, y) :=
          (toIocMod_eq_self Real.two_pi_pos).2 (by
            rw [show -π + 2 * π = π by ring]
            have := abs_lt.1 hY_lt; exact ⟨this.1, this.2.le⟩)
        unfold graphScalarT; rw [hioc]; unfold graphScalar; dsimp only
        set S : Set ℝ := {t | t ∈ P.E ∧ t + Z (x, t) ≤ y + Ze (x, y)}
        have hSbdd : BddAbove S := ⟨P.hi, fun t ht => (abs_le.1 ht.1.2).2⟩
        by_cases hyE : y ∈ P.E
        · have hyZ : Ze (x, y) = Z (x, y) := hZe_eq (x, y) hyE
          have hne : ∃ t ∈ P.E, t + Z (x, t) ≤ y + Ze (x, y) := ⟨y, hyE, by rw [hyZ]⟩
          simp only [hne, ↓reduceIte]
          have hsSup : sSup S = y := by
            refine le_antisymm (csSup_le ⟨y, hyE, by rw [hyZ]⟩ fun t ht => ?_) (le_csSup hSbdd ⟨hyE, by rw [hyZ]⟩)
            by_contra hgt; push Not at hgt
            have := hZ_mono_E x y t hyE ht.1 hgt; linarith [ht.2, hyZ]
          exact congrArg P.b hsSup
        · by_cases hyl : |y| < P.lo
          · have hy_gt_mlo : -P.lo + Z (x, -P.lo) < y + Ze (x, y) := by
              by_cases hy₀_pos : 0 < y₀
              · have hy_pos : P.lo / 2 < y := by
                  have := hy₀E.1; rw [abs_of_pos hy₀_pos] at this
                  have := (abs_lt.1 hb2).1; have := hδ_small.trans_le (min_le_left _ _); linarith
                have hZe_y_le : |Ze (x, y)| ≤ P.lo / 2 := by
                  have hlo_d : |P.lo - y₀| < δ := by
                    have := hy₀E.1; rw [abs_of_pos hy₀_pos] at this
                    have h1 := (abs_lt.1 hb2).1; have h2 := (abs_lt.1 hyl).2
                    rw [abs_lt]; constructor <;> linarith
                  have hlt_lo : y < P.lo := (abs_lt.1 hyl).2
                  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
                    (f := fun s => Ze (x, s)) (f' := fun t => fderiv ℝ Ze (x, t) (0, 1))
                    (fun t _ => ((hZe_cd1.differentiable one_ne_zero (x, t)).hasFDerivAt.comp_hasDerivAt t
                      ((hasDerivAt_const t x).prodMk (hasDerivAt_id t))).hasDerivWithinAt)
                    (fun t ht => by
                      have htd : |t - y₀| < δ := by
                        rw [uIcc_of_le hlt_lo.le] at ht
                        rw [abs_lt] at hb2 hlo_d ⊢; constructor <;> linarith [ht.1, ht.2]
                      exact ((fderiv ℝ Ze (x, t)).le_opNorm (0, 1)).trans (by
                        have h1' : ‖((0 : ℝ), (1 : ℝ))‖ = 1 := by simp [Prod.norm_def]
                        rw [h1', mul_one]; exact (hδ_prop (x, t) hb1 htd).1))
                    (convex_uIcc y P.lo) right_mem_uIcc left_mem_uIcc
                  rw [Real.norm_eq_abs, Real.norm_eq_abs, hZe_eq (x, P.lo) hlo_mem] at hmv
                  have hdiff_y : |y - P.lo| < P.lo / 4 := by
                    have := hδ_small.trans_le (min_le_left _ _); rw [abs_of_neg (by linarith)]; linarith [(abs_lt.1 hb2).1, hy₀E.1, abs_of_pos hy₀_pos]
                  have hZlo := (hZ0 (x, P.lo) hlo_mem).trans (min_le_left _ _)
                  have := abs_sub_abs_le_abs_sub (Ze (x, y)) (Z (x, P.lo))
                  linarith
                have hzmlo := (abs_le.1 ((hZ0 (x, -P.lo) hmlo_mem).trans (min_le_left _ _))).2
                have hzy := (abs_le.1 hZe_y_le).1
                linarith
              · push Not at hy₀_pos
                have hy₀_neg : y₀ ≤ -P.lo := by have := hy₀E.1; rw [abs_of_nonpos hy₀_pos] at this; linarith
                have hmlo_d : |-P.lo - y₀| < δ := by
                  have h1 := (abs_lt.1 hb2).2; have h2 := (abs_lt.1 hyl).1
                  rw [abs_lt]; constructor <;> linarith
                have h1 := hloc_mono (-P.lo) y hmlo_d hb2 (abs_lt.1 hyl).1
                rwa [hZe_eq (x, -P.lo) hmlo_mem] at h1
            have hy_lt_lo : y + Ze (x, y) < P.lo + Z (x, P.lo) := by
              by_cases hy₀_pos : 0 < y₀
              · have hy₀_ge : P.lo ≤ y₀ := by have := hy₀E.1; rwa [abs_of_pos hy₀_pos] at this
                have hlo_d : |P.lo - y₀| < δ := by
                  have h1 := (abs_lt.1 hb2).1; have h2 := (abs_lt.1 hyl).2
                  rw [abs_lt]; constructor <;> linarith
                have h1 := hloc_mono y P.lo hb2 hlo_d (abs_lt.1 hyl).2
                rwa [hZe_eq (x, P.lo) hlo_mem] at h1
              · push Not at hy₀_pos
                have hy₀_neg : y₀ ≤ -P.lo := by have := hy₀E.1; rw [abs_of_nonpos hy₀_pos] at this; linarith
                have hmlo_d : |-P.lo - y₀| < δ := by
                  have h1 := (abs_lt.1 hb2).2; have h2 := (abs_lt.1 hyl).1
                  rw [abs_lt]; constructor <;> linarith
                have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
                  (f := fun s => Ze (x, s)) (f' := fun t => fderiv ℝ Ze (x, t) (0, 1))
                  (fun t _ => ((hZe_cd1.differentiable one_ne_zero (x, t)).hasFDerivAt.comp_hasDerivAt t
                    ((hasDerivAt_const t x).prodMk (hasDerivAt_id t))).hasDerivWithinAt)
                  (fun t ht => by
                    have htd : |t - y₀| < δ := by
                      rw [uIcc_of_le (abs_lt.1 hyl).1.le] at ht
                      rw [abs_lt] at hb2 hmlo_d ⊢; constructor <;> linarith [ht.1, ht.2]
                    exact ((fderiv ℝ Ze (x, t)).le_opNorm (0, 1)).trans (by
                      have h1' : ‖((0 : ℝ), (1 : ℝ))‖ = 1 := by simp [Prod.norm_def]
                      rw [h1', mul_one]; exact (hδ_prop (x, t) hb1 htd).1))
                  (convex_uIcc (-P.lo) y) left_mem_uIcc right_mem_uIcc
                rw [Real.norm_eq_abs, Real.norm_eq_abs, hZe_eq (x, -P.lo) hmlo_mem] at hmv
                have hdiff_y : |y - -P.lo| < P.lo / 4 := by
                  have := hδ_small.trans_le (min_le_left _ _); rw [abs_of_pos (by linarith [(abs_lt.1 hyl).1])]; linarith [(abs_lt.1 hb2).2]
                have hZmlo := (hZ0 (x, -P.lo) hmlo_mem).trans (min_le_left _ _)
                have hZlo := (abs_le.1 ((hZ0 (x, P.lo) hlo_mem).trans (min_le_left _ _))).1
                have hy_neg : y < -P.lo / 2 := by
                  have := hδ_small.trans_le (min_le_left _ _); linarith [(abs_lt.1 hb2).2]
                have hzy := (abs_le.1 (show |Ze (x, y)| ≤ P.lo / 2 by
                  have := abs_sub_abs_le_abs_sub (Ze (x, y)) (Z (x, -P.lo)); linarith)).2
                linarith
            have hne : ∃ t ∈ P.E, t + Z (x, t) ≤ y + Ze (x, y) := ⟨-P.lo, hmlo_mem, hy_gt_mlo.le⟩
            simp only [hne, ↓reduceIte]
            have hsSup : sSup S = -P.lo := by
              refine le_antisymm (csSup_le ⟨-P.lo, hmlo_mem, hy_gt_mlo.le⟩ fun t ht => ?_)
                (le_csSup hSbdd ⟨hmlo_mem, hy_gt_mlo.le⟩)
              rcases le_total 0 t with h0 | h0
              · have ht_ge : P.lo ≤ t := by have := ht.1.1; rwa [abs_of_nonneg h0] at this
                rcases eq_or_lt_of_le ht_ge with rfl | hgt
                · linarith [ht.2, hy_lt_lo]
                · have := hZ_mono_E x P.lo t hlo_mem ht.1 hgt; linarith [ht.2, hy_lt_lo]
              · have := ht.1.1; rw [abs_of_nonpos h0] at this; linarith
            change P.b (sSup S) = P.b y
            rw [hsSup, torus_b_even hP P.lo, torus_b_eq_zero_on_Icc hP ⟨hlo.le, le_rfl⟩]
            rcases le_total 0 y with h0 | h0
            · rw [abs_of_nonneg h0] at hyl; exact (torus_b_eq_zero_on_Icc hP ⟨h0, hyl.le⟩).symm
            · rw [abs_of_nonpos h0] at hyl; rw [← torus_b_even hP y]
              exact (torus_b_eq_zero_on_Icc hP ⟨by linarith, hyl.le⟩).symm
          · push Not at hyl
            have hyh : P.hi < |y| := by by_contra hle; push Not at hle; exact hyE ⟨hyl, hle⟩
            have hy_le_pi : |y| ≤ π := by
              have h1 := abs_sub_abs_le_abs_sub y y₀
              have h2 := hδ_small.trans_le (min_le_right _ _)
              linarith [hy₀E.2]
            have hb_pi : P.b y = P.b π := by
              rcases le_total 0 y with h0 | h0
              · rw [abs_of_nonneg h0] at hyh hy_le_pi; exact torus_b_eq_pi_on_Icc hP ⟨hyh.le, hy_le_pi⟩
              · rw [abs_of_nonpos h0] at hyh hy_le_pi; rw [← torus_b_even hP y]
                exact torus_b_eq_pi_on_Icc hP ⟨hyh.le, hy_le_pi⟩
            rw [hb_pi]
            rcases le_total 0 y with h0 | h0
            · rw [abs_of_nonneg h0] at hyh
              have hhi_d : |P.hi - y₀| < δ := by
                have h1 := (abs_lt.1 hb2).2; have h2 := (abs_le.1 hy₀E.2).2
                rw [abs_lt]; constructor <;> linarith
              have hgt := hloc_mono P.hi y hhi_d hb2 hyh
              rw [hZe_eq (x, P.hi) hhi_mem] at hgt
              have hne : ∃ t ∈ P.E, t + Z (x, t) ≤ y + Ze (x, y) := ⟨P.hi, hhi_mem, hgt.le⟩
              simp only [hne, ↓reduceIte]
              have hsSup : sSup S = P.hi :=
                le_antisymm (csSup_le ⟨P.hi, hhi_mem, hgt.le⟩ fun t ht => (abs_le.1 ht.1.2).2)
                  (le_csSup hSbdd ⟨hhi_mem, hgt.le⟩)
              change P.b (sSup S) = P.b π
              rw [hsSup, torus_b_eq_pi_on_Icc hP ⟨le_rfl, hhi.le⟩]
            · rw [abs_of_nonpos h0] at hyh
              have hmhi_d : |-P.hi - y₀| < δ := by
                have h1 := (abs_lt.1 hb2).1; have h2 := (abs_le.1 hy₀E.2).1
                rw [abs_lt]; constructor <;> linarith
              have hlt' := hloc_mono y (-P.hi) hb2 hmhi_d (by linarith)
              rw [hZe_eq (x, -P.hi) hmhi_mem] at hlt'
              have hnone : ¬ ∃ t ∈ P.E, t + Z (x, t) ≤ y + Ze (x, y) := by
                rintro ⟨t, htE, htle⟩
                have ht_ge : -P.hi ≤ t := (abs_le.1 htE.2).1
                rcases eq_or_lt_of_le ht_ge with rfl | hgt
                · linarith
                · have := hZ_mono_E x (-P.hi) t hmhi_mem htE hgt; linarith
              simp only [hnone, ↓reduceIte, torus_b_eq_pi_on_Icc hP ⟨le_rfl, hhi.le⟩]
      exact ((hP.b_smooth.of_le (by simp)).contDiffAt.comp (z₀.1, Y₀)
        (contDiffAt_snd.comp (z₀.1, Y₀) hinv_cd)).congr_of_eventuallyEq hev_eq

/-! ### Section 3b: `C¹` `Kd` Graph Identity and Exact Decomposition `uT = torusU + velCut + uSmooth` -/

private lemma periodic2_cont_bdd {E : Type*} [NormedAddCommGroup E] {f : ℝ × ℝ → E}
    (hf : Continuous f) (hper : Periodic2 f) : ∃ M ≥ 0, ∀ z : ℝ × ℝ, ‖f z‖ ≤ M := by
  obtain ⟨M, hM⟩ := isCompact_Q.exists_bound_of_continuousOn hf.continuousOn
  refine ⟨max M 0, le_max_right _ _, fun z => ?_⟩
  set x' := toIocMod Real.two_pi_pos 0 z.1
  set y' := toIocMod Real.two_pi_pos 0 z.2
  have hx' : x' ∈ Icc 0 (2 * π) := by
    have := toIocMod_mem_Ioc Real.two_pi_pos 0 z.1; rw [zero_add] at this; exact ⟨this.1.le, this.2⟩
  have hy' : y' ∈ Icc 0 (2 * π) := by
    have := toIocMod_mem_Ioc Real.two_pi_pos 0 z.2; rw [zero_add] at this; exact ⟨this.1.le, this.2⟩
  have heq : f z = f (x', y') := by
    have h1 := Function.Periodic.int_mul (f := fun x => f (x, z.2))
      (fun x => (hper x z.2).1) (toIocDiv Real.two_pi_pos 0 z.1) x'
    have hx_sub : x' + (toIocDiv Real.two_pi_pos 0 z.1 : ℤ) * (2 * π) = z.1 := by
      have h := toIocMod_sub_self Real.two_pi_pos 0 z.1
      rw [zsmul_eq_mul, Int.cast_neg] at h; dsimp only [x']; linarith
    rw [hx_sub] at h1
    have h2 := Function.Periodic.int_mul (f := fun y => f (x', y))
      (fun y => (hper x' y).2) (toIocDiv Real.two_pi_pos 0 z.2) y'
    have hy_sub : y' + (toIocDiv Real.two_pi_pos 0 z.2 : ℤ) * (2 * π) = z.2 := by
      have h := toIocMod_sub_self Real.two_pi_pos 0 z.2
      rw [zsmul_eq_mul, Int.cast_neg] at h; dsimp only [y']; linarith
    rw [hy_sub] at h2
    exact h1.trans h2
  rw [heq]; exact (hM (x', y') ⟨hx', hy'⟩).trans (le_max_left _ _)

private lemma integrableOn_Gcut_cell' (ϱ : GevreyBump) {d : ℝ} (hd : 0 < d) :
    IntegrableOn (Gcut ϱ d) cell := by
  have h1 : Integrable (fun w : ℝ × ℝ => d⁻¹ * Gcut ϱ 1 w) :=
    (SQG.CZ.integrable_Gcut_one ϱ).const_mul d⁻¹
  have h2 : Integrable (fun w : ℝ × ℝ => Gcut ϱ d (d • w)) := by
    refine h1.congr (Eventually.of_forall fun w => ?_)
    unfold Gcut
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_div_cancel_left₀ _ hd.ne', div_one]
    have hsq : √((d * w.1) ^ 2 + (d * w.2) ^ 2) = d * √(w.1 ^ 2 + w.2 ^ 2) := by
      rw [show (d * w.1) ^ 2 + (d * w.2) ^ 2 = d ^ 2 * (w.1 ^ 2 + w.2 ^ 2) by ring,
        Real.sqrt_mul (sq_nonneg d), Real.sqrt_sq hd.le]
    rw [hsq]; field_simp [hd.ne']
  have h3 : Integrable (Gcut ϱ d) volume :=
    (integrable_comp_smul_iff (μ := (volume : Measure (ℝ × ℝ))) (f := Gcut ϱ d) (R := d) hd.ne').mp h2
  exact h3.integrableOn

private lemma intervalIntegrable_abs_rpow_neg_half (a b : ℝ) :
    IntervalIntegrable (fun t : ℝ => |t| ^ (-(1 / 2 : ℝ))) volume a b := by
  set R : ℝ := max (|a|) (|b|) + 1
  have hR : 0 < R := by dsimp only [R]; positivity
  have h0R : IntervalIntegrable (fun t : ℝ => |t| ^ (-(1 / 2 : ℝ))) volume 0 R := by
    have h1 : IntervalIntegrable (fun t : ℝ => t ^ (-(1 / 2 : ℝ))) volume 0 R :=
      intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le] at h1 ⊢
    exact h1.congr_fun (fun t ht => by rw [abs_of_pos ht.1]) measurableSet_Ioc
  have hmR0 : IntervalIntegrable (fun t : ℝ => |t| ^ (-(1 / 2 : ℝ))) volume (-R) 0 := by
    have h1 := h0R.comp_sub_left (0 : ℝ)
    simpa only [zero_sub, neg_zero, abs_neg] using h1.symm
  have hmRR : IntervalIntegrable (fun t : ℝ => |t| ^ (-(1 / 2 : ℝ))) volume (-R) R := hmR0.trans h0R
  refine hmRR.mono_set (uIcc_subset_uIcc ?_ ?_)
  · rw [uIcc_of_le (by linarith : -R ≤ R)]
    have := abs_le.1 (show |a| ≤ R by dsimp only [R]; linarith [le_max_left (|a|) (|b|)])
    exact this
  · rw [uIcc_of_le (by linarith : -R ≤ R)]
    have := abs_le.1 (show |b| ≤ R by dsimp only [R]; linarith [le_max_right (|a|) (|b|)])
    exact this

private lemma Gcut_zero_of_not_mem_cell' (ϱ : GevreyBump) {d : ℝ} (hd : 0 < d) (hd' : d < 1 / 4)
    {y : ℝ × ℝ} (hy : y ∉ cell) : Gcut ϱ d y = 0 := by
  obtain ⟨r, hr, hzero⟩ := ϱ.support
  have hout : π < |y.1| ∨ π < |y.2| := by
    simp only [cell, mem_prod, mem_Icc, not_and_or, not_le] at hy
    rcases hy with (h | h) | (h | h)
    · left; rw [abs_of_neg (by linarith [pi_pos])]; linarith
    · left; rw [abs_of_pos (by linarith [pi_pos])]; exact h
    · right; rw [abs_of_neg (by linarith [pi_pos])]; linarith
    · right; rw [abs_of_pos (by linarith [pi_pos])]; exact h
  have hd_lt_pi : d < π := lt_trans hd' (by linarith [Real.pi_gt_three])
  unfold Gcut
  rcases hout with h1 | h2
  · have hr_le : r ≤ |y.1 / d| := le_trans hr.le (by rw [abs_div, abs_of_pos hd, le_div_iff₀ hd, one_mul]; linarith)
    rw [hzero _ hr_le, zero_mul, zero_div]
  · have hr_le : r ≤ |y.2 / d| := le_trans hr.le (by rw [abs_div, abs_of_pos hd, le_div_iff₀ hd, one_mul]; linarith)
    rw [hzero _ hr_le, mul_zero, zero_div]

/-- Exact `Kd` formula for `graphScalarT P Z` on the graph `(q.1, q.2 + Z q)` for ANY globally `C¹`
`2π`-periodic-in-`x` perturbation `Z` (without requiring `SmoothBdd P Z`!). -/
theorem Kd_graphScalarT_eq_Tcut_c1 (ϱ : GevreyBump) {d : ℝ} (hd : 0 < d) (hd' : d < 1 / 4)
    {P : Profile} (hP : P.IsTorus) (hd_hi : d ≤ (π - P.hi) / 4)
    {Z : ℝ × ℝ → ℝ} (hZ_cd : ContDiff ℝ (1 : ℕ) Z)
    (hZ0 : ∀ q : ℝ × ℝ, |Z q| ≤ min (d / 4) (min (P.lo / 4) ((π - P.hi) / 4)))
    (hZ1 : ∀ q : ℝ × ℝ, ‖fderiv ℝ Z q‖ ≤ 1 / 4)
    (hper : PerX 1 Z) {q : ℝ × ℝ} (hq : q.2 ∈ P.E) :
    Kd ϱ d (graphScalarT P Z) (q.1, q.2 + Z q) =
      (Tcut ϱ d 1 P Z (fun r => P.p r.2) q,
       Tcut ϱ d 1 P Z (fun r => P.p r.2 * deriv (fun x => Z (x, r.2)) r.1) q) := by
  have hlo : 0 < P.lo := hP.lo_pos
  have hlt : P.lo < P.hi := hP.lo_lt_hi
  have hhi : P.hi < π := hP.hi_lt_pi
  have hZ0_lo : ∀ w, |Z w| ≤ min (P.lo / 4) ((π - P.hi) / 4) := fun w => (hZ0 w).trans (min_le_right _ _)
  have hZ0_d : ∀ w, |Z w| ≤ d / 4 := fun w => (hZ0 w).trans (min_le_left _ _)
  have hZ0_hi : ∀ w, |Z w| ≤ (π - P.hi) / 4 := fun w => (hZ0_lo w).trans (min_le_right _ _)
  have hZ1_half : ∀ w, ‖fderiv ℝ Z w‖ ≤ 1 / 2 := fun w => (hZ1 w).trans (by norm_num)
  let θ : ℝ × ℝ → ℝ := graphScalarT P Z
  have hθ_cd : ContDiff ℝ (1 : ℕ) θ :=
    graphScalarT_contDiff_of_global hP le_rfl hZ_cd hZ0_lo hZ1_half
  have hθ_per : Periodic2 θ := fun x Y => by
    constructor
    · unfold θ graphScalarT graphScalar
      have h1 : ∀ t : ℝ, Z (x + 2 * π, t) = Z (x, t) := fun t => by
        have := hper (x, t); simpa only [mul_one] using this
      simp only [h1]
    · unfold θ graphScalarT; rw [toIocMod_add_right]
  set z₀ : ℝ × ℝ := (q.1, q.2 + Z q)
  obtain ⟨M1, _, hθ'bdd⟩ := periodic2_cont_bdd (hθ_cd.continuous_fderiv one_ne_zero)
    (periodic2_fderiv hθ_per)
  have hGint := integrableOn_Gcut_cell' ϱ hd
  have hE_meas : MeasurableSet P.E := measurableSet_Icc.preimage measurable_abs
  have hGsupp : ∀ y ∉ cell, Gcut ϱ d y = 0 := fun y hy => Gcut_zero_of_not_mem_cell' ϱ hd hd' hy
  have hKd_int : ∀ v : ℝ × ℝ, fderiv ℝ (nearPotential ϱ d θ) z₀ v =
      ∫ x' : ℝ, ∫ Y : ℝ, Gcut ϱ d (z₀.1 - x', z₀.2 - Y) * fderiv ℝ θ (x', Y) v := fun v => by
    have hfd := (hasFDerivAt_nearPotential_c1 ϱ hd hd' hθ_cd hθ_per z₀).fderiv
    have hint_fd : IntegrableOn (fun y => Gcut ϱ d y • fderiv ℝ θ (z₀ - y)) cell :=
      (hGint.norm.const_mul M1).mono'
        (hGint.aestronglyMeasurable.smul
          ((hθ_cd.continuous_fderiv one_ne_zero).comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
        (Eventually.of_forall fun y => by
          rw [norm_smul, mul_comm]; exact mul_le_mul_of_nonneg_right (hθ'bdd _) (norm_nonneg _))
    have happ := (ContinuousLinearMap.apply ℝ ℝ v).integral_comp_comm hint_fd
    simp only [ContinuousLinearMap.apply_apply, smul_apply, smul_eq_mul] at happ
    rw [hfd, ← happ]
    have hcell_eq : ∫ y in cell, Gcut ϱ d y * fderiv ℝ θ (z₀ - y) v =
        ∫ y : ℝ × ℝ, Gcut ϱ d y * fderiv ℝ θ (z₀ - y) v :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by rw [hGsupp y hy, zero_mul]
    rw [hcell_eq]
    have hch := MeasureTheory.integral_sub_left_eq_self
      (fun y => Gcut ϱ d y * fderiv ℝ θ (z₀ - y) v) volume z₀
    simp only [sub_sub_cancel] at hch
    rw [← hch]
    have hint_R2 : Integrable (fun w : ℝ × ℝ => Gcut ϱ d (z₀ - w) * fderiv ℝ θ w v) volume := by
      have hi1 : Integrable (fun y : ℝ × ℝ => Gcut ϱ d y * fderiv ℝ θ (z₀ - y) v) volume := by
        have hi_cell : IntegrableOn (fun y : ℝ × ℝ => Gcut ϱ d y * fderiv ℝ θ (z₀ - y) v) cell :=
          ((ContinuousLinearMap.apply ℝ ℝ v).integrable_comp hint_fd).congr
            (Eventually.of_forall fun y => by simp [smul_eq_mul])
        have hi_ind : Integrable (Set.indicator cell (fun y => Gcut ϱ d y * fderiv ℝ θ (z₀ - y) v)) volume :=
          (integrable_indicator_iff Repr.measurableSet_cell).mpr hi_cell
        refine hi_ind.congr (Eventually.of_forall fun y => ?_)
        by_cases hy : y ∈ cell
        · simp [Set.indicator_of_mem hy]
        · simp [Set.indicator_of_notMem hy, hGsupp y hy]
      simpa only [sub_sub_cancel] using hi1.comp_sub_left z₀
    rw [Measure.volume_eq_prod, MeasureTheory.integral_prod _ hint_R2]
    rfl
  -- Exact chain rule for `θ (x', y' + Z (x', y')) = P.b y'` on `|y'| < R`:
  set R : ℝ := P.hi + 11 / 16 * (π - P.hi)
  have hR_pos : 0 < R := by dsimp only [R]; linarith
  have hR_lt_pi : R < π := by dsimp only [R]; linarith
  have hchain : ∀ x' y' : ℝ, |y'| < R →
      (-(fderiv ℝ θ (x', y' + Z (x', y')) (0, 1))) * (1 + fderiv ℝ Z (x', y') (0, 1)) = P.p y' ∧
      (fderiv ℝ θ (x', y' + Z (x', y')) (1, 0)) * (1 + fderiv ℝ Z (x', y') (0, 1)) =
        P.p y' * deriv (fun x => Z (x, y')) x' := fun x' y' hy' => by
    have hopen : IsOpen {w : ℝ × ℝ | |w.2| < R} :=
      isOpen_lt (continuous_abs.comp continuous_snd) continuous_const
    have hev : (fun w : ℝ × ℝ => θ (w.1, w.2 + Z w)) =ᶠ[𝓝 (x', y')] fun w => P.b w.2 := by
      filter_upwards [hopen.mem_nhds hy'] with w hw
      exact graphScalarT_comp_add_eq_b hP hZ_cd hZ0_lo hZ1_half w.1 w.2 hw.le
    have hZ_fd := (hZ_cd.differentiable one_ne_zero (x', y')).hasFDerivAt
    have hΦ_fd : HasFDerivAt (fun w : ℝ × ℝ => (w.1, w.2 + Z w))
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
          (ContinuousLinearMap.snd ℝ ℝ ℝ + fderiv ℝ Z (x', y'))) (x', y') :=
      (hasFDerivAt_fst (p := (x', y'))).prodMk ((hasFDerivAt_snd (p := (x', y'))).add hZ_fd)
    have hθ_fd := (hθ_cd.differentiable one_ne_zero (x', y' + Z (x', y'))).hasFDerivAt
    have hL := hθ_fd.comp (x', y') hΦ_fd
    have hb_fd : HasFDerivAt (fun w : ℝ × ℝ => P.b w.2)
        ((deriv P.b y') • ContinuousLinearMap.snd ℝ ℝ ℝ) (x', y') := by
      have hb1 := (hP.b_smooth.differentiable (by simp) y').hasDerivAt.hasFDerivAt
      have hc := hb1.comp (x', y') (hasFDerivAt_snd (p := (x', y')))
      have hfeq : (ContinuousLinearMap.toSpanSingleton ℝ (deriv P.b y')).comp
          (ContinuousLinearMap.snd ℝ ℝ ℝ) = (deriv P.b y') • ContinuousLinearMap.snd ℝ ℝ ℝ := by
        refine ContinuousLinearMap.ext fun v => ?_
        simp [smul_eq_mul, mul_comm]
      rwa [hfeq] at hc
    have heq_fd : (fderiv ℝ θ (x', y' + Z (x', y'))).comp
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
          (ContinuousLinearMap.snd ℝ ℝ ℝ + fderiv ℝ Z (x', y'))) =
        (deriv P.b y') • ContinuousLinearMap.snd ℝ ℝ ℝ :=
      (hL.congr_of_eventuallyEq hev.symm).unique hb_fd
    have hderiv_b : deriv P.b y' = -P.p y' := by
      have h1 := WaveZ1.torusP_eq_neg_deriv_b hP y'
      have hy'_cc : y' ∈ Icc (-π) π := abs_le.1 (hy'.le.trans hR_lt_pi.le)
      rw [WaveZ1.torusP_eq_p_on_Icc hP hy'_cc] at h1; linarith
    have h01 := congrArg (fun M => M (0, 1)) heq_fd
    have h10 := congrArg (fun M => M (1, 0)) heq_fd
    simp [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, smul_eq_mul] at h01 h10
    have hv01 : (0, 1 + fderiv ℝ Z (x', y') (0, 1)) = (1 + fderiv ℝ Z (x', y') (0, 1)) • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    rw [hv01, map_smul, smul_eq_mul, hderiv_b] at h01
    have hZx : deriv (fun x => Z (x, y')) x' = fderiv ℝ Z (x', y') (1, 0) :=
      (hZ_fd.comp_hasDerivAt x' ((hasDerivAt_id x').prodMk (hasDerivAt_const x' y'))).deriv
    have hv10 : (1, fderiv ℝ Z (x', y') (1, 0)) =
        ((1 : ℝ), (0 : ℝ)) + (fderiv ℝ Z (x', y') (1, 0)) • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    rw [hv10, map_add, map_smul, smul_eq_mul] at h10
    have hy_eq : (-(fderiv ℝ θ (x', y' + Z (x', y')) (0, 1))) * (1 + fderiv ℝ Z (x', y') (0, 1)) = P.p y' := by
      linarith
    refine ⟨hy_eq, ?_⟩
    rw [hZx]
    have h10' : fderiv ℝ θ (x', y' + Z (x', y')) (1, 0) =
        -(fderiv ℝ Z (x', y') (1, 0) * fderiv ℝ θ (x', y' + Z (x', y')) (0, 1)) := by linarith
    calc fderiv ℝ θ (x', y' + Z (x', y')) (1, 0) * (1 + fderiv ℝ Z (x', y') (0, 1))
        = (-(fderiv ℝ θ (x', y' + Z (x', y')) (0, 1)) * (1 + fderiv ℝ Z (x', y') (0, 1))) *
            fderiv ℝ Z (x', y') (1, 0) := by rw [h10']; ring
      _ = P.p y' * fderiv ℝ Z (x', y') (1, 0) := by rw [hy_eq]
  -- 1D change of variables `Y = y' + Z (x', y')` for each fixed `x' : ℝ`!
  have h1d_subst : ∀ (x' : ℝ) (F : ℝ → ℝ) (G : ℝ → ℝ),
      (∀ y' ∈ Ioo (-R) R, F (y' + Z (x', y')) * (1 + fderiv ℝ Z (x', y') (0, 1)) = G y') →
      (∀ y' ∈ Ioo (-R) R, y' ∉ P.E → G y' = 0) →
      (∫ Y : ℝ, Gcut ϱ d (z₀.1 - x', z₀.2 - Y) * F Y) =
        ∫ y' in P.E, Gcut ϱ d (z₀.1 - x', z₀.2 - (y' + Z (x', y'))) * G y' := fun x' F G hFG hG0 => by
    let g : ℝ → ℝ := fun y => y + Z (x', y)
    let g' : ℝ → ℝ := fun y => 1 + fderiv ℝ Z (x', y) (0, 1)
    have hg_deriv : ∀ y : ℝ, HasDerivAt g (g' y) y := fun y => by
      have hZ_fd := (hZ_cd.differentiable one_ne_zero (x', y)).hasFDerivAt
      have h1 := hZ_fd.comp_hasDerivAt y ((hasDerivAt_const y x').prodMk (hasDerivAt_id y))
      exact (hasDerivAt_id y).add h1
    have hg'_pos : ∀ y : ℝ, 3 / 4 ≤ g' y := fun y => by
      have h1 : |fderiv ℝ Z (x', y) (0, 1)| ≤ 1 / 4 := by
        have h2 := (fderiv ℝ Z (x', y)).le_opNorm (0, 1)
        have h3 : ‖((0 : ℝ), (1 : ℝ))‖ = 1 := by simp [Prod.norm_def]
        rw [h3, mul_one, Real.norm_eq_abs] at h2
        exact h2.trans (hZ1 (x', y))
      have := (abs_le.1 h1).1; dsimp only [g']; linarith
    have hg_strict : StrictMono g := strictMono_of_deriv_pos fun y => by
      rw [(hg_deriv y).deriv]; linarith [hg'_pos y]
    have hg_img : g '' Ioo (-R) R = Ioo (g (-R)) (g R) := by
      ext Y; constructor
      · rintro ⟨y, ⟨h1, h2⟩, rfl⟩; exact ⟨hg_strict h1, hg_strict h2⟩
      · rintro ⟨h1, h2⟩
        have hcont : Continuous g := by fun_prop
        obtain ⟨y, hyI, hyEq⟩ := intermediate_value_Icc (show -R ≤ R by linarith)
          hcont.continuousOn ⟨h1.le, h2.le⟩
        refine ⟨y, ⟨?_, ?_⟩, hyEq⟩
        · by_contra hle; push Not at hle
          have : y = -R := le_antisymm hle hyI.1; subst this; linarith
        · by_contra hle; push Not at hle
          have : y = R := le_antisymm hyI.2 hle; subst this; linarith
    have hY_supp : ∀ Y : ℝ, Y ∉ g '' Ioo (-R) R → Gcut ϱ d (z₀.1 - x', z₀.2 - Y) * F Y = 0 := fun Y hY => by
      rw [hg_img] at hY
      have hY_big : d ≤ |z₀.2 - Y| := by
        have hq2 : |q.2| ≤ P.hi := hq.2
        have hz0_bd : |z₀.2| ≤ P.hi + d / 4 :=
          (abs_add_le q.2 (Z q)).trans (add_le_add hq2 (hZ0_d q))
        have hg_lo : g (-R) < -(P.hi + 3 / 8 * (π - P.hi)) := by
          have := (abs_le.1 (hZ0_hi (x', -R))).2; dsimp only [g, R]; linarith
        have hg_hi : P.hi + 3 / 8 * (π - P.hi) < g R := by
          have := (abs_le.1 (hZ0_hi (x', R))).1; dsimp only [g, R]; linarith
        simp only [mem_Ioo, not_and_or, not_lt] at hY
        rcases hY with hle | hge
        · have h1 : Y < -(P.hi + 3 / 8 * (π - P.hi)) := lt_of_le_of_lt hle hg_lo
          have := (abs_le.1 hz0_bd).1
          rw [abs_of_pos (by linarith [hd_hi])]; linarith [hd_hi]
        · have h1 : P.hi + 3 / 8 * (π - P.hi) < Y := lt_of_lt_of_le hg_hi hge
          have := (abs_le.1 hz0_bd).2
          rw [abs_of_neg (by linarith [hd_hi])]; linarith [hd_hi]
      obtain ⟨r, hr, hzero⟩ := ϱ.support
      have hr_le : r ≤ |(z₀.2 - Y) / d| :=
        le_trans hr.le (by rw [abs_div, abs_of_pos hd, le_div_iff₀ hd, one_mul]; exact hY_big)
      simp [Gcut, hzero _ hr_le]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hY_supp]
    rw [MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
      (fun y _ => (hg_deriv y).hasDerivWithinAt) hg_strict.injective.injOn]
    have hsub : P.E ⊆ Ioo (-R) R := fun y hy => by
      have ⟨h1, h2⟩ := abs_le.1 hy.2; dsimp only [R]; exact ⟨by linarith, by linarith⟩
    have hcongr : ∫ y' in Ioo (-R) R, |g' y'| • (Gcut ϱ d (z₀.1 - x', z₀.2 - g y') * F (g y')) =
        ∫ y' in Ioo (-R) R, Gcut ϱ d (z₀.1 - x', z₀.2 - (y' + Z (x', y'))) * G y' := by
      refine setIntegral_congr_fun measurableSet_Ioo fun y' hy' => ?_
      rw [smul_eq_mul, abs_of_pos (by linarith [hg'_pos y']), ← hFG y' hy']
      dsimp only [g, g']; ring
    rw [hcongr]
    exact MeasureTheory.setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Ioo.nullMeasurableSet
      hsub (Eventually.of_forall fun y' hy' => by rw [hG0 y' hy'.1 hy'.2, mul_zero])
  -- Assemble both components of `Kd`:
  unfold Kd
  ext
  · dsimp only
    rw [hKd_int (0, 1), ← MeasureTheory.integral_neg]
    unfold Tcut
    refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun x' => ?_)
    dsimp only
    rw [← MeasureTheory.integral_neg]
    have hneg : (fun Y => -(Gcut ϱ d (z₀.1 - x', z₀.2 - Y) * fderiv ℝ θ (x', Y) (0, 1))) =
        fun Y => Gcut ϱ d (z₀.1 - x', z₀.2 - Y) * (-(fderiv ℝ θ (x', Y) (0, 1))) := by
      funext Y; ring
    rw [hneg, h1d_subst x' (fun Y => -(fderiv ℝ θ (x', Y) (0, 1))) (fun y' => P.p y')
      (fun y' hy' => (hchain x' y' (abs_lt.2 hy')).1)
      (fun y' hy' hnot => by
        have hy'_not : |y'| ∉ Ioo P.lo P.hi := fun h => hnot ⟨h.1.le, h.2.le⟩
        have hy'_le : |y'| ≤ π := (abs_lt.2 hy').le.trans hR_lt_pi.le
        rw [← pStrip_eq_p_of_abs_le hy'_le]
        exact pStrip_zero_of_not_mem hP hy'_not)]
    refine setIntegral_congr_fun hE_meas fun y' _ => ?_
    simp only [z₀, div_one]
    congr 2; ext
    · rfl
    · dsimp only; ring
  · dsimp only
    rw [hKd_int (1, 0)]
    unfold Tcut
    refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun x' => ?_)
    dsimp only
    rw [h1d_subst x' (fun Y => fderiv ℝ θ (x', Y) (1, 0))
      (fun y' => P.p y' * deriv (fun x => Z (x, y')) x')
      (fun y' hy' => (hchain x' y' (abs_lt.2 hy')).2)
      (fun y' hy' hnot => by
        have hy'_not : |y'| ∉ Ioo P.lo P.hi := fun h => hnot ⟨h.1.le, h.2.le⟩
        have hy'_le : |y'| ≤ π := (abs_lt.2 hy').le.trans hR_lt_pi.le
        rw [← pStrip_eq_p_of_abs_le hy'_le, pStrip_zero_of_not_mem hP hy'_not, zero_mul])]
    refine setIntegral_congr_fun hE_meas fun y' _ => ?_
    simp only [z₀, div_one]
    congr 2; ext
    · rfl
    · dsimp only; ring

/-- Helper: splitting `Tcut ϱ d₀ - Tcut ϱ d₁` into the smooth ring integral `∫_{P.E} ∫_{ℝ} Kring * f`. -/
private lemma Tcut_sub_eq_Kring (ϱ : GevreyBump) {P : Profile} (hP : P.IsTorus)
    {d₀ d₁ δ : ℝ} (hd₀ : 0 < d₀) (h01 : d₀ ≤ d₁) (hδ0 : 0 ≤ δ)
    {f : ℝ × ℝ → ℝ} {Mf : ℝ} (hMf : 0 ≤ Mf) (hf_cont : Continuous f) (hf_bdd : ∀ w, |f w| ≤ Mf)
    {W : ℝ × ℝ → ℝ} (hW_cd : ContDiff ℝ (1 : ℕ) W) (hW0 : ∀ w, |W w| ≤ δ)
    (hW1 : ∀ w, ‖fderiv ℝ W w‖ ≤ 1 / 4) {q : ℝ × ℝ} (hq : q.2 ∈ P.E) :
    Tcut ϱ d₀ 1 P W f q - Tcut ϱ d₁ 1 P W f q =
      ∫ y' in P.E, ∫ x' : ℝ, Kring ϱ d₀ d₁ (q.1 - x', q.2 - y' + (W q - W (x', y'))) * f (x', y') := by
  have hlo : 0 < P.lo := hP.lo_pos
  have hlt : P.lo < P.hi := hP.lo_lt_hi
  have hd₁_pos : 0 < d₁ := lt_of_lt_of_le hd₀ h01
  have hE_eq : P.E = Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi := by
    ext y; simp only [Profile.E, mem_ofPred_eq, mem_union, mem_Icc]
    rcases le_total 0 y with h0 | h0
    · rw [abs_of_nonneg h0]; constructor
      · intro h; exact Or.inr h
      · rintro (⟨_, h2⟩ | h)
        · linarith
        · exact h
    · rw [abs_of_nonpos h0]; constructor
      · intro h; exact Or.inl ⟨by linarith, by linarith⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, _⟩)
        · exact ⟨by linarith, by linarith⟩
        · linarith
  have hE_meas : MeasurableSet P.E := measurableSet_Icc.preimage measurable_abs
  have hE_comp : IsCompact P.E := by rw [hE_eq]; exact isCompact_Icc.union isCompact_Icc
  have hK_cd := Kring_contDiff ϱ hd₀ h01
  have hK_supp : ∀ w, d₁ < |w.1| → Kring ϱ d₀ d₁ w = 0 := fun w hw => Kring_zero_far ϱ hd₀ h01 (Or.inl hw.le)
  have hint_Tcut : ∀ d : ℝ, 0 < d →
      Integrable (fun x' : ℝ => ∫ y' in P.E,
        Gcut ϱ d (q.1 - x', q.2 - y' + W q - W (x', y')) * f (x', y')) volume := by
    intro d hd
    obtain ⟨r, hr, hzero⟩ := ϱ.support
    obtain ⟨Mϱ, hMϱ⟩ := (isCompact_Icc (a := -1) (b := 1)).exists_bound_of_continuousOn
      ϱ.smooth.continuous.continuousOn
    have hϱ_le : ∀ t : ℝ, |ϱ.toFun t| ≤ max Mϱ 0 := fun t => by
      by_cases ht : |t| ≤ 1
      · exact (hMϱ t (abs_le.1 ht)).trans (le_max_left _ _)
      · push Not at ht
        rw [hzero t (hr.le.trans ht.le), abs_zero]; exact le_max_right _ _
    set Cϱ : ℝ := max Mϱ 0
    have hCϱ_nn : 0 ≤ Cϱ := le_max_right _ _
    set R₀ : ℝ := 2 * (P.hi + δ) + 1
    have hR₀_pos : 0 < R₀ := by dsimp only [R₀]; linarith
    set Cdom : ℝ := (Cϱ ^ 2 * Mf / (2 * π)) * ((4 / 3) * (4 * √R₀))
    have hCdom_nn : 0 ≤ Cdom := by positivity
    have hdom_int : Integrable (fun x' : ℝ =>
        (Icc (q.1 - d) (q.1 + d)).indicator (fun t => Cdom * |q.1 - t| ^ (-(1 / 2 : ℝ))) x') volume := by
      rw [integrable_indicator_iff measurableSet_Icc]
      have hi_sub : IntervalIntegrable (fun t : ℝ => |q.1 - t| ^ (-(1 / 2 : ℝ))) volume (q.1 - d) (q.1 + d) := by
        have := (intervalIntegrable_abs_rpow_neg_half (-d) d).comp_sub_left q.1
        simpa only [show q.1 - (-d) = q.1 + d by ring] using this.symm
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)] at hi_sub
      exact hi_sub.const_mul Cdom
    have haesm : AEStronglyMeasurable (fun x' : ℝ => ∫ y' in P.E,
        Gcut ϱ d (q.1 - x', q.2 - y' + W q - W (x', y')) * f (x', y')) volume := by
      have hcont_off : ContinuousOn (fun x' : ℝ => ∫ y' in P.E,
          Gcut ϱ d (q.1 - x', q.2 - y' + W q - W (x', y')) * f (x', y')) ({q.1}ᶜ) := by
        intro x₀ hx₀
        have hne : x₀ ≠ q.1 := by simpa using hx₀
        set ε : ℝ := |x₀ - q.1| / 2
        have hε : 0 < ε := by dsimp only [ε]; exact half_pos (abs_pos.2 (sub_ne_zero.2 hne))
        have hcont_at : ContinuousAt (fun x' : ℝ => ∫ y' in P.E,
            Gcut ϱ d (q.1 - x', q.2 - y' + W q - W (x', y')) * f (x', y')) x₀ := by
          refine continuousAt_of_dominated (bound := fun _ => Cϱ ^ 2 * Mf / (2 * π * ε)) ?_ ?_
            (integrableOn_const hE_comp.measure_lt_top.ne) ?_
          · filter_upwards [Metric.ball_mem_nhds x₀ hε] with x' hx'
            have hne' : x' ≠ q.1 := by
              intro heq; subst heq
              rw [Metric.mem_ball, Real.dist_eq, abs_sub_comm] at hx'
              have hε_eq : ε = |x₀ - q.1| / 2 := rfl
              linarith
            have hden : ∀ y' ∈ P.E, 2 * π * √((q.1 - x') ^ 2 + (q.2 - y' + W q - W (x', y')) ^ 2) ≠ 0 :=
              fun y' _ => by
                have hpos : 0 < (q.1 - x') ^ 2 + (q.2 - y' + W q - W (x', y')) ^ 2 :=
                  add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (sub_ne_zero.2 hne'.symm)) (sq_nonneg _)
                positivity
            have hc : ContinuousOn (fun y' : ℝ =>
                Gcut ϱ d (q.1 - x', q.2 - y' + W q - W (x', y')) * f (x', y')) P.E := by
              refine ContinuousOn.mul ?_ (hf_cont.comp (continuous_const.prodMk continuous_id)).continuousOn
              exact ContinuousOn.div
                ((ϱ.smooth.continuous.comp (continuous_const.div_const d)).mul
                  (ϱ.smooth.continuous.comp ((continuous_const.sub continuous_id |>.add continuous_const |>.sub
                    (hW_cd.continuous.comp (continuous_const.prodMk continuous_id))).div_const d))).continuousOn
                (continuous_const.mul (continuous_sqrt.comp (continuous_const.add
                  (((continuous_const.sub continuous_id).add continuous_const |>.sub
                    (hW_cd.continuous.comp (continuous_const.prodMk continuous_id))).pow 2)))).continuousOn
                hden
            exact hc.aestronglyMeasurable hE_meas
          · filter_upwards [Metric.ball_mem_nhds x₀ hε] with x' hx'
            refine Eventually.of_forall fun y' => ?_
            rw [Metric.mem_ball, Real.dist_eq] at hx'
            have hgap : ε ≤ |q.1 - x'| := by
              have := abs_sub_abs_le_abs_sub (x₀ - q.1) (x₀ - x')
              have heq : (x₀ - q.1) - (x₀ - x') = x' - q.1 := by ring
              rw [heq, abs_sub_comm x' q.1, abs_sub_comm x₀ x'] at this
              dsimp only [ε] at hx' ⊢; linarith
            have hrad : ε ≤ √((q.1 - x') ^ 2 + (q.2 - y' + W q - W (x', y')) ^ 2) :=
              hgap.trans (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _)))
            have hrad_pos : 0 < √((q.1 - x') ^ 2 + (q.2 - y' + W q - W (x', y')) ^ 2) := lt_of_lt_of_le hε hrad
            rw [Real.norm_eq_abs, abs_mul]
            unfold Gcut
            rw [abs_div, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π),
              abs_of_nonneg (Real.sqrt_nonneg _)]
            have hdiv : |ϱ.toFun ((q.1 - x') / d)| * |ϱ.toFun ((q.2 - y' + W q - W (x', y')) / d)| /
                (2 * π * √((q.1 - x') ^ 2 + (q.2 - y' + W q - W (x', y')) ^ 2)) ≤ Cϱ ^ 2 / (2 * π * ε) := by
              rw [div_le_div_iff₀ (by positivity) (by positivity)]
              calc |ϱ.toFun ((q.1 - x') / d)| * |ϱ.toFun ((q.2 - y' + W q - W (x', y')) / d)| * (2 * π * ε)
                  ≤ (Cϱ * Cϱ) * (2 * π * ε) :=
                    mul_le_mul_of_nonneg_right (mul_le_mul (hϱ_le _) (hϱ_le _) (abs_nonneg _) hCϱ_nn) (by positivity)
                _ = Cϱ ^ 2 * (2 * π * ε) := by ring
                _ ≤ Cϱ ^ 2 * (2 * π * √((q.1 - x') ^ 2 + (q.2 - y' + W q - W (x', y')) ^ 2)) :=
                    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrad (by positivity)) (by positivity)
            calc _ ≤ (Cϱ ^ 2 / (2 * π * ε)) * Mf := mul_le_mul hdiv (hf_bdd _) (abs_nonneg _) (by positivity)
              _ = Cϱ ^ 2 * Mf / (2 * π * ε) := by ring
          · refine Eventually.of_forall fun y' => ?_
            have hden : 2 * π * √((q.1 - x₀) ^ 2 + (q.2 - y' + W q - W (x₀, y')) ^ 2) ≠ 0 := by
              have hpos : 0 < (q.1 - x₀) ^ 2 + (q.2 - y' + W q - W (x₀, y')) ^ 2 :=
                add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (sub_ne_zero.2 hne.symm)) (sq_nonneg _)
              positivity
            refine ContinuousAt.mul ?_ (hf_cont.comp (continuous_id.prodMk continuous_const)).continuousAt
            exact ContinuousAt.div
              ((ϱ.smooth.continuous.comp ((continuous_const.sub continuous_id).div_const d)).continuousAt.mul
                (ϱ.smooth.continuous.comp ((continuous_const.sub (hW_cd.continuous.comp
                  (continuous_id.prodMk continuous_const))).div_const d)).continuousAt)
              (continuous_const.mul (continuous_sqrt.comp (((continuous_const.sub continuous_id).pow 2).add
                ((continuous_const.sub (hW_cd.continuous.comp
                  (continuous_id.prodMk continuous_const))).pow 2)))).continuousAt
              hden
        exact hcont_at.continuousWithinAt
      have hae_meas := hcont_off.aestronglyMeasurable (μ := volume) isOpen_compl_singleton.measurableSet
      have hrestrict : volume.restrict ({q.1}ᶜ : Set ℝ) = volume :=
        Measure.restrict_eq_self_of_ae_mem (by rw [ae_iff]; simp)
      rwa [hrestrict] at hae_meas
    refine hdom_int.mono' haesm ?_
    have hae_ne : ∀ᵐ x' : ℝ ∂volume, x' ≠ q.1 := by rw [ae_iff]; simp
    filter_upwards [hae_ne] with x' hne
    by_cases hx_in : x' ∈ Icc (q.1 - d) (q.1 + d)
    · rw [Set.indicator_of_mem hx_in]
      have hu_pos : 0 < |q.1 - x'| := abs_pos.2 (sub_ne_zero.2 hne.symm)
      let g : ℝ → ℝ := fun y' => y' + W (x', y')
      let g' : ℝ → ℝ := fun y' => 1 + fderiv ℝ W (x', y') (0, 1)
      have hg_deriv : ∀ y' : ℝ, HasDerivAt g (g' y') y' := fun y' =>
        (hasDerivAt_id y').add ((hW_cd.differentiable one_ne_zero (x', y')).hasFDerivAt.comp_hasDerivAt y'
          ((hasDerivAt_const y' x').prodMk (hasDerivAt_id y')))
      have hg'_ge : ∀ y' : ℝ, 3 / 4 ≤ g' y' := fun y' => by
        have h1 : |fderiv ℝ W (x', y') (0, 1)| ≤ 1 / 4 := by
          have h2 := (fderiv ℝ W (x', y')).le_opNorm (0, 1)
          have h3 : ‖((0 : ℝ), (1 : ℝ))‖ = 1 := by simp [Prod.norm_def]
          rw [h3, mul_one, Real.norm_eq_abs] at h2
          exact h2.trans (hW1 (x', y'))
        have := (abs_le.1 h1).1; dsimp only [g']; linarith
      have hg_strict : StrictMono g := strictMono_of_deriv_pos fun y' => by
        rw [(hg_deriv y').deriv]; linarith [hg'_ge y']
      set z2 : ℝ := q.2 + W q
      have hcont_y : ContinuousOn (fun y' : ℝ =>
          Gcut ϱ d (q.1 - x', q.2 - y' + W q - W (x', y')) * f (x', y')) P.E := by
        have hden_ne : ∀ y' ∈ P.E, 2 * π * √((q.1 - x') ^ 2 + (q.2 - y' + W q - W (x', y')) ^ 2) ≠ 0 :=
          fun y' _ => by
            have hpos : 0 < (q.1 - x') ^ 2 + (q.2 - y' + W q - W (x', y')) ^ 2 :=
              add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (sub_ne_zero.2 hne.symm)) (sq_nonneg _)
            positivity
        refine ContinuousOn.mul ?_ (hf_cont.comp (continuous_const.prodMk continuous_id)).continuousOn
        exact ContinuousOn.div
          ((ϱ.smooth.continuous.comp (continuous_const.div_const d)).mul
            (ϱ.smooth.continuous.comp ((continuous_const.sub continuous_id |>.add continuous_const |>.sub
              (hW_cd.continuous.comp (continuous_const.prodMk continuous_id))).div_const d))).continuousOn
          (continuous_const.mul (continuous_sqrt.comp (continuous_const.add
            (((continuous_const.sub continuous_id).add continuous_const |>.sub
              (hW_cd.continuous.comp (continuous_const.prodMk continuous_id))).pow 2)))).continuousOn
          hden_ne
      have hsub_R0 : ∀ y' ∈ P.E, |z2 - g y'| ≤ R₀ := fun y' hy' => by
        have h1 : |q.2 - y'| ≤ 2 * P.hi := (abs_sub q.2 y').trans (by linarith [hq.2, hy'.2])
        have h2 : |W q - W (x', y')| ≤ 2 * δ := (abs_sub _ _).trans (by linarith [hW0 q, hW0 (x', y')])
        have heq : z2 - g y' = (q.2 - y') + (W q - W (x', y')) := by dsimp only [z2, g]; ring
        rw [heq]; exact (abs_add_le _ _).trans (by dsimp only [R₀]; linarith)
      have h1d_rpow : ∫ t in (-R₀)..R₀, |t| ^ (-(1 / 2 : ℝ)) = 4 * √R₀ := by
        have hpos_int : ∫ t in (0 : ℝ)..R₀, t ^ (-(1 / 2 : ℝ)) = 2 * √R₀ := by
          rw [integral_rpow (Or.inl (by norm_num))]
          have h12 : (-(1 / 2 : ℝ)) + 1 = 1 / 2 := by norm_num
          rw [h12, Real.zero_rpow (by norm_num), sub_zero, ← Real.sqrt_eq_rpow]
          ring
        have hneg_int : ∫ t in (-R₀)..0, |t| ^ (-(1 / 2 : ℝ)) = 2 * √R₀ := by
          have h1 := intervalIntegral.integral_comp_neg (fun t => |t| ^ (-(1 / 2 : ℝ))) (a := -R₀) (b := 0)
          simp only [neg_zero, neg_neg, abs_neg] at h1
          rw [h1]
          have h2 : ∫ t in (0 : ℝ)..R₀, |t| ^ (-(1 / 2 : ℝ)) = ∫ t in (0 : ℝ)..R₀, t ^ (-(1 / 2 : ℝ)) :=
            intervalIntegral.integral_congr fun t ht => by
              rw [uIcc_of_le hR₀_pos.le] at ht; rw [abs_of_nonneg ht.1]
          rw [h2, hpos_int]
        have hi1 := intervalIntegrable_abs_rpow_neg_half (-R₀) 0
        have hi2 := intervalIntegrable_abs_rpow_neg_half 0 R₀
        rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2, hneg_int]
        have h2 : ∫ t in (0 : ℝ)..R₀, |t| ^ (-(1 / 2 : ℝ)) = 2 * √R₀ := by
          rw [← hpos_int]
          exact intervalIntegral.integral_congr fun t ht => by
            rw [uIcc_of_le hR₀_pos.le] at ht; rw [abs_of_nonneg ht.1]
        rw [h2]; ring
      have hint_abs_rpow : IntegrableOn (fun v : ℝ => |z2 - v| ^ (-(1 / 2 : ℝ))) (Icc (z2 - R₀) (z2 + R₀)) := by
        have hi_sub : IntervalIntegrable (fun v : ℝ => |z2 - v| ^ (-(1 / 2 : ℝ))) volume (z2 - R₀) (z2 + R₀) := by
          have := (intervalIntegrable_abs_rpow_neg_half (-R₀) R₀).comp_sub_left z2
          simpa only [show z2 - (-R₀) = z2 + R₀ by ring] using this.symm
        rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)] at hi_sub
        exact hi_sub
      have hval_rpow : ∫ v in Icc (z2 - R₀) (z2 + R₀), |z2 - v| ^ (-(1 / 2 : ℝ)) = 4 * √R₀ := by
        rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
          ← intervalIntegral.integral_of_le (by linarith : z2 - R₀ ≤ z2 + R₀)]
        rw [intervalIntegral.integral_comp_sub_left (fun t => |t| ^ (-(1 / 2 : ℝ))) z2]
        rw [show z2 - (z2 + R₀) = -R₀ by ring, show z2 - (z2 - R₀) = R₀ by ring]
        exact h1d_rpow
      have hsub_img : g '' P.E ⊆ Icc (z2 - R₀) (z2 + R₀) := by
        rintro v ⟨y', hy', rfl⟩
        have ⟨a1, a2⟩ := abs_le.1 (hsub_R0 y' hy')
        exact ⟨by linarith, by linarith⟩
      have hchg_bound : ∫ y' in P.E, |g' y'| * |z2 - g y'| ^ (-(1 / 2 : ℝ)) ≤ 4 * √R₀ := by
        have hchg := MeasureTheory.integral_image_eq_integral_abs_deriv_smul hE_meas
          (fun y' _ => (hg_deriv y').hasDerivWithinAt) hg_strict.injective.injOn
          (fun v => |z2 - v| ^ (-(1 / 2 : ℝ)))
        simp only [smul_eq_mul] at hchg
        rw [← hchg]
        calc ∫ v in g '' P.E, |z2 - v| ^ (-(1 / 2 : ℝ))
            ≤ ∫ v in Icc (z2 - R₀) (z2 + R₀), |z2 - v| ^ (-(1 / 2 : ℝ)) :=
              MeasureTheory.setIntegral_mono_set hint_abs_rpow
                (Eventually.of_forall fun v => Real.rpow_nonneg (abs_nonneg _) _)
                (MeasureTheory.ae_subset.2 (by rw [Set.sdiff_eq_empty.2 hsub_img, measure_empty]))
          _ = 4 * √R₀ := hval_rpow
      have hint_y_rhs : IntegrableOn (fun y' : ℝ => |g' y'| * |z2 - g y'| ^ (-(1 / 2 : ℝ))) P.E := by
        have hi_img : IntegrableOn (fun v : ℝ => |z2 - v| ^ (-(1 / 2 : ℝ))) (g '' P.E) :=
          hint_abs_rpow.mono_set hsub_img
        have h1 := (MeasureTheory.integrableOn_image_iff_integrableOn_abs_deriv_smul hE_meas
          (fun y' _ => (hg_deriv y').hasDerivWithinAt) hg_strict.injective.injOn
          (fun v => |z2 - v| ^ (-(1 / 2 : ℝ)))).1 hi_img
        simpa only [smul_eq_mul] using h1
      have hae_zv : ∀ᵐ y' : ℝ ∂(volume.restrict P.E), z2 - g y' ≠ 0 := by
        have hsub_sing : {y' : ℝ | z2 - g y' = 0}.Subsingleton := fun y₁ hy₁ y₂ hy₂ =>
          hg_strict.injective (by dsimp only [mem_ofPred_eq] at hy₁ hy₂; linarith)
        have hm0 : volume {y' : ℝ | z2 - g y' = 0} = 0 := hsub_sing.countable.measure_zero volume
        have hae_v : ∀ᵐ y' : ℝ ∂volume, z2 - g y' ≠ 0 := by
          rw [ae_iff]; simpa only [Classical.not_not] using hm0
        exact ae_restrict_of_ae hae_v
      have hpt_y : ∀ᵐ y' : ℝ ∂(volume.restrict P.E),
          ‖Gcut ϱ d (q.1 - x', q.2 - y' + W q - W (x', y')) * f (x', y')‖ ≤
            ((Cϱ ^ 2 * Mf / (2 * π)) * (4 / 3) * |q.1 - x'| ^ (-(1 / 2 : ℝ))) *
              (|g' y'| * |z2 - g y'| ^ (-(1 / 2 : ℝ))) := by
        filter_upwards [hae_zv] with y' hzv
        rw [Real.norm_eq_abs, abs_mul]
        have harg : q.2 - y' + W q - W (x', y') = z2 - g y' := by dsimp only [z2, g]; ring
        rw [harg]
        have hg'_pos : 3 / 4 ≤ |g' y'| := by rw [abs_of_pos (by linarith [hg'_ge y'])]; exact hg'_ge y'
        have hv_pos : 0 < |z2 - g y'| := abs_pos.2 hzv
        have hamgm : |q.1 - x'| ^ (1 / 2 : ℝ) * |z2 - g y'| ^ (1 / 2 : ℝ) ≤
            √((q.1 - x') ^ 2 + (z2 - g y') ^ 2) := by
          rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, ← Real.sqrt_mul (abs_nonneg _)]
          refine Real.sqrt_le_sqrt ?_
          have := sq_nonneg (|q.1 - x'| - |z2 - g y'|)
          nlinarith [sq_abs (q.1 - x'), sq_abs (z2 - g y')]
        have hinv_le : (√((q.1 - x') ^ 2 + (z2 - g y') ^ 2))⁻¹ ≤
            |q.1 - x'| ^ (-(1 / 2 : ℝ)) * |z2 - g y'| ^ (-(1 / 2 : ℝ)) := by
          rw [Real.rpow_neg (abs_nonneg _), Real.rpow_neg (abs_nonneg _), ← mul_inv]
          exact inv_anti₀ (mul_pos (Real.rpow_pos_of_pos hu_pos _) (Real.rpow_pos_of_pos hv_pos _)) hamgm
        have hG_bd : |Gcut ϱ d (q.1 - x', z2 - g y')| ≤
            (Cϱ ^ 2 / (2 * π)) * (|q.1 - x'| ^ (-(1 / 2 : ℝ)) * |z2 - g y'| ^ (-(1 / 2 : ℝ))) := by
          unfold Gcut
          rw [abs_div, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π),
            abs_of_nonneg (Real.sqrt_nonneg _), div_eq_mul_inv, mul_inv]
          calc |ϱ.toFun ((q.1 - x') / d)| * |ϱ.toFun ((z2 - g y') / d)| *
                ((2 * π)⁻¹ * (√((q.1 - x') ^ 2 + (z2 - g y') ^ 2))⁻¹)
              ≤ Cϱ * Cϱ * ((2 * π)⁻¹ * (|q.1 - x'| ^ (-(1 / 2 : ℝ)) * |z2 - g y'| ^ (-(1 / 2 : ℝ)))) := by
                refine mul_le_mul (mul_le_mul (hϱ_le _) (hϱ_le _) (abs_nonneg _) hCϱ_nn)
                  (mul_le_mul_of_nonneg_left hinv_le (by positivity))
                  (by positivity) (by positivity)
            _ = (Cϱ ^ 2 / (2 * π)) * (|q.1 - x'| ^ (-(1 / 2 : ℝ)) * |z2 - g y'| ^ (-(1 / 2 : ℝ))) := by ring
        have h1 := mul_le_mul hG_bd (hf_bdd (x', y')) (abs_nonneg _) (by positivity)
        have h2 : (1 : ℝ) ≤ (4 / 3) * |g' y'| := by linarith
        calc |Gcut ϱ d (q.1 - x', z2 - g y')| * |f (x', y')|
            ≤ (Cϱ ^ 2 / (2 * π)) * (|q.1 - x'| ^ (-(1 / 2 : ℝ)) * |z2 - g y'| ^ (-(1 / 2 : ℝ))) * Mf := h1
          _ = ((Cϱ ^ 2 * Mf / (2 * π)) * |q.1 - x'| ^ (-(1 / 2 : ℝ)) * |z2 - g y'| ^ (-(1 / 2 : ℝ))) * 1 := by ring
          _ ≤ ((Cϱ ^ 2 * Mf / (2 * π)) * |q.1 - x'| ^ (-(1 / 2 : ℝ)) * |z2 - g y'| ^ (-(1 / 2 : ℝ))) * ((4 / 3) * |g' y'|) :=
              mul_le_mul_of_nonneg_left h2 (by positivity)
          _ = ((Cϱ ^ 2 * Mf / (2 * π)) * (4 / 3) * |q.1 - x'| ^ (-(1 / 2 : ℝ))) *
                (|g' y'| * |z2 - g y'| ^ (-(1 / 2 : ℝ))) := by ring
      calc ‖∫ y' in P.E, Gcut ϱ d (q.1 - x', q.2 - y' + W q - W (x', y')) * f (x', y')‖
          ≤ ∫ y' in P.E, ‖Gcut ϱ d (q.1 - x', q.2 - y' + W q - W (x', y')) * f (x', y')‖ :=
            MeasureTheory.norm_integral_le_integral_norm _
        _ ≤ ∫ y' in P.E, ((Cϱ ^ 2 * Mf / (2 * π)) * (4 / 3) * |q.1 - x'| ^ (-(1 / 2 : ℝ))) *
              (|g' y'| * |z2 - g y'| ^ (-(1 / 2 : ℝ))) :=
            MeasureTheory.integral_mono_ae (hcont_y.integrableOn_compact hE_comp).norm
              (hint_y_rhs.const_mul _) hpt_y
        _ = ((Cϱ ^ 2 * Mf / (2 * π)) * (4 / 3) * |q.1 - x'| ^ (-(1 / 2 : ℝ))) *
              ∫ y' in P.E, |g' y'| * |z2 - g y'| ^ (-(1 / 2 : ℝ)) :=
            MeasureTheory.integral_const_mul _ _
        _ ≤ ((Cϱ ^ 2 * Mf / (2 * π)) * (4 / 3) * |q.1 - x'| ^ (-(1 / 2 : ℝ))) * (4 * √R₀) :=
            mul_le_mul_of_nonneg_left hchg_bound (by positivity)
        _ = Cdom * |q.1 - x'| ^ (-(1 / 2 : ℝ)) := by dsimp only [Cdom]; ring
    · rw [Set.indicator_of_notMem hx_in]
      have hbig : d < |q.1 - x'| := by
        simp only [mem_Icc, not_and_or, not_le] at hx_in
        rcases hx_in with h | h
        · rw [abs_of_pos (by linarith)]; linarith
        · rw [abs_of_neg (by linarith)]; linarith
      have h0 : ∀ y' : ℝ, Gcut ϱ d (q.1 - x', q.2 - y' + W q - W (x', y')) * f (x', y') = 0 := fun y' => by
        have hr_le : r ≤ |(q.1 - x') / d| :=
          le_trans hr.le (by rw [abs_div, abs_of_pos hd, le_div_iff₀ hd, one_mul]; exact hbig.le)
        simp [Gcut, hzero _ hr_le]
      simp [h0]
  unfold Tcut
  simp only [div_one]
  rw [← MeasureTheory.integral_sub (hint_Tcut d₀ hd₀) (hint_Tcut d₁ hd₁_pos)]
  have hae_sub : (fun x' : ℝ =>
      (∫ y' in P.E, Gcut ϱ d₀ (q.1 - x', q.2 - y' + W q - W (x', y')) * f (x', y')) -
      (∫ y' in P.E, Gcut ϱ d₁ (q.1 - x', q.2 - y' + W q - W (x', y')) * f (x', y'))) =ᵐ[volume]
    fun x' : ℝ => ∫ y' in P.E, Kring ϱ d₀ d₁ (q.1 - x', q.2 - y' + (W q - W (x', y'))) * f (x', y') := by
    have hae_ne : ∀ᵐ x' : ℝ ∂volume, x' ≠ q.1 := by rw [ae_iff]; simp
    filter_upwards [hae_ne] with x' hne
    have hi_y : ∀ d : ℝ, 0 < d → IntegrableOn (fun y' : ℝ =>
        Gcut ϱ d (q.1 - x', q.2 - y' + W q - W (x', y')) * f (x', y')) P.E := fun d _ => by
      have hden : ∀ y' ∈ P.E, 2 * π * √((q.1 - x') ^ 2 + (q.2 - y' + W q - W (x', y')) ^ 2) ≠ 0 :=
        fun y' _ => by
          have hpos : 0 < (q.1 - x') ^ 2 + (q.2 - y' + W q - W (x', y')) ^ 2 :=
            add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (sub_ne_zero.2 hne.symm)) (sq_nonneg _)
          positivity
      refine (ContinuousOn.mul ?_ (hf_cont.comp (continuous_const.prodMk continuous_id)).continuousOn).integrableOn_compact hE_comp
      simp only [Gcut]
      exact ContinuousOn.div
        ((ϱ.smooth.continuous.comp (continuous_const.div_const d)).mul
          (ϱ.smooth.continuous.comp ((continuous_const.sub continuous_id |>.add continuous_const |>.sub
            (hW_cd.continuous.comp (continuous_const.prodMk continuous_id))).div_const d))).continuousOn
        (continuous_const.mul (continuous_sqrt.comp (continuous_const.add
          (((continuous_const.sub continuous_id).add continuous_const |>.sub
            (hW_cd.continuous.comp (continuous_const.prodMk continuous_id))).pow 2)))).continuousOn
        hden
    rw [← MeasureTheory.integral_sub (hi_y d₀ hd₀) (hi_y d₁ hd₁_pos)]
    refine setIntegral_congr_fun hE_meas fun y' _ => ?_
    have harg : q.2 - y' + W q - W (x', y') = q.2 - y' + (W q - W (x', y')) := by ring
    rw [harg]; unfold Kring; ring
  rw [MeasureTheory.integral_congr_ae hae_sub]
  have hint_Kring : Integrable (fun p : ℝ × ℝ =>
      Kring ϱ d₀ d₁ (q.1 - p.1, q.2 - p.2 + (W q - W p)) * f p) (volume.prod (volume.restrict P.E)) := by
    have hcont_K : Continuous (fun p : ℝ × ℝ =>
        Kring ϱ d₀ d₁ (q.1 - p.1, q.2 - p.2 + (W q - W p)) * f p) :=
      (hK_cd.continuous.comp ((continuous_const.sub continuous_fst).prodMk
        ((continuous_const.sub continuous_snd).add (continuous_const.sub hW_cd.continuous)))).mul hf_cont
    have hcomp_prod : IsCompact (Icc (q.1 - d₁) (q.1 + d₁) ×ˢ P.E) := isCompact_Icc.prod hE_comp
    have hi_on : IntegrableOn (fun p : ℝ × ℝ =>
        Kring ϱ d₀ d₁ (q.1 - p.1, q.2 - p.2 + (W q - W p)) * f p)
        (Icc (q.1 - d₁) (q.1 + d₁) ×ˢ P.E) := hcont_K.continuousOn.integrableOn_compact hcomp_prod
    have hsupp : ∀ p : ℝ × ℝ, p.1 ∉ Icc (q.1 - d₁) (q.1 + d₁) →
        Kring ϱ d₀ d₁ (q.1 - p.1, q.2 - p.2 + (W q - W p)) * f p = 0 := fun p hp => by
      have hbig : d₁ < |q.1 - p.1| := by
        simp only [mem_Icc, not_and_or, not_le] at hp
        rcases hp with h | h
        · rw [abs_of_pos (by linarith)]; linarith
        · rw [abs_of_neg (by linarith)]; linarith
      rw [hK_supp _ hbig, zero_mul]
    have hi_ind : Integrable ((Icc (q.1 - d₁) (q.1 + d₁) ×ˢ (univ : Set ℝ)).indicator
        (fun p : ℝ × ℝ => Kring ϱ d₀ d₁ (q.1 - p.1, q.2 - p.2 + (W q - W p)) * f p))
        (volume.prod (volume.restrict P.E)) := by
      rw [integrable_indicator_iff (measurableSet_Icc.prod MeasurableSet.univ)]
      unfold IntegrableOn
      have heq_m : (volume.prod volume).restrict (Icc (q.1 - d₁) (q.1 + d₁) ×ˢ P.E) =
          (volume.prod (volume.restrict P.E)).restrict (Icc (q.1 - d₁) (q.1 + d₁) ×ˢ (univ : Set ℝ)) := by
        rw [← Measure.prod_restrict, ← Measure.prod_restrict, Measure.restrict_univ]
      rw [← heq_m]; exact hi_on
    refine hi_ind.congr (Eventually.of_forall fun p => ?_)
    by_cases hp : p.1 ∈ Icc (q.1 - d₁) (q.1 + d₁)
    · exact Set.indicator_of_mem (show p ∈ Icc (q.1 - d₁) (q.1 + d₁) ×ˢ (univ : Set ℝ) from ⟨hp, trivial⟩) _
    · rw [Set.indicator_of_notMem (s := Icc (q.1 - d₁) (q.1 + d₁) ×ˢ (univ : Set ℝ)) (fun h => hp h.1)]
      exact (hsupp p hp).symm
  rw [← MeasureTheory.integral_prod _ hint_Kring, MeasureTheory.integral_prod_symm _ hint_Kring]

set_option maxHeartbeats 400000 in
/-- Exact pointwise decomposition of the torus SQG graph velocity `uT ϱ d₀ P Z q`
into background shear `torusU`, `MultiVel` cut-off series `vel1Cut`/`vel2Cut` at scale `d₁`,
and the smooth `2π`-periodic ring+far perturbation `uSmooth ϱ d₀ d₁ P Z q`! -/
theorem uT_eq_velCut_add_uSmooth (ϱ : GevreyBump) {P : Profile} (hP : P.IsTorus)
    {d₀ d₁ : ℝ} (hd₀ : 0 < d₀) (hd₀' : d₀ < 1 / 4) (hd₀_hi : d₀ ≤ (π - P.hi) / 4)
    (hd₁ : 4 * (P.hi + 1) ≤ d₁) (h01 : d₀ ≤ d₁)
    {Z : ℝ × ℝ → ℝ} {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ : δ ≤ min (1 / 8) (min (d₀ / 4) (min (P.lo / 4) ((π - P.hi) / 4))))
    (hZ_cd : ContDiff ℝ (2 : ℕ) Z)
    (hZ_bd : ∀ i ≤ 2, ∀ w : ℝ × ℝ, ‖iteratedFDeriv ℝ i Z w‖ ≤ δ)
    (hper : PerX 1 Z) {q : ℝ × ℝ} (hq : q.2 ∈ P.E) :
    uT ϱ d₀ P Z (q.1, q.2 + Z q) =
      (torusU P q.2 + vel1Cut ϱ d₁ P.hi (pStrip P) Z q + (uSmooth ϱ d₀ d₁ P Z q).1,
       vel2Cut ϱ d₁ P.hi (pStrip P) Z q + (uSmooth ϱ d₀ d₁ P Z q).2) := by
  have hlo : 0 < P.lo := hP.lo_pos
  have hlt : P.lo < P.hi := hP.lo_lt_hi
  have hhi : P.hi < π := hP.hi_lt_pi
  have hd₁_pos : 0 < d₁ := lt_of_lt_of_le hd₀ h01
  have hpi_le : -π ≤ π := by linarith [pi_pos]
  have hE_eq : P.E = Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi := by
    ext y; simp only [Profile.E, mem_ofPred_eq, mem_union, mem_Icc]
    rcases le_total 0 y with h0 | h0
    · rw [abs_of_nonneg h0]; constructor
      · intro h; exact Or.inr h
      · rintro (⟨_, h2⟩ | h)
        · linarith
        · exact h
    · rw [abs_of_nonpos h0]; constructor
      · intro h; exact Or.inl ⟨by linarith, by linarith⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, _⟩)
        · exact ⟨by linarith, by linarith⟩
        · linarith
  have hE_meas : MeasurableSet P.E := measurableSet_Icc.preimage measurable_abs
  have hE_comp : IsCompact P.E := by rw [hE_eq]; exact isCompact_Icc.union isCompact_Icc
  have hδ_18 : δ ≤ 1 / 8 := hδ.trans (min_le_left _ _)
  have hδ_14 : δ ≤ 1 / 4 := by linarith
  have hδ_rest : δ ≤ min (d₀ / 4) (min (P.lo / 4) ((π - P.hi) / 4)) := hδ.trans (min_le_right _ _)
  have hZ_cd1 : ContDiff ℝ (1 : ℕ) Z := hZ_cd.of_le (by norm_num)
  have hZ0 : ∀ w : ℝ × ℝ, |Z w| ≤ δ := fun w => by
    have h := hZ_bd 0 (by omega) w
    rwa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h
  have hZ1 : ∀ w : ℝ × ℝ, ‖fderiv ℝ Z w‖ ≤ δ := fun w => by
    have h := hZ_bd 1 (by omega) w
    rwa [norm_iteratedFDeriv_one] at h
  -- Build `SmallZ P 1 δ δ Z` for `u_far_graphScalarT_eq`:
  have hU_D : UniqueDiffOn ℝ ((univ : Set ℝ) ×ˢ P.E) := by
    rw [hE_eq]
    exact uniqueDiffOn_univ.prod fun y hy => hy.elim
      (fun h => (uniqueDiffOn_Icc (show -P.hi < -P.lo by linarith) y h).mono subset_union_left)
      (fun h => (uniqueDiffOn_Icc hlt y h).mono subset_union_right)
  have hSmall : WaveStripTaylor.SmallZ P 1 δ δ Z := by
    refine ⟨hδ0, hδ0, fun w _ => hZ0 w, ⟨hZ_cd1.contDiffOn, fun l hl w hw => ?_⟩, ?_, ?_⟩
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hl with rfl | rfl
      · rw [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs]; exact hZ0 w
      · rw [norm_iteratedFDerivWithin_one (f := Z) (hU_D w hw),
          ((hZ_cd1.differentiable one_ne_zero w).hasFDerivAt.hasFDerivWithinAt.fderivWithin (hU_D w hw))]
        exact hZ1 w
    · have h1 := hδ_rest.trans (min_le_right _ _)
      have h2 := h1.trans (min_le_left _ _)
      linarith
    · linarith
  have hM0_hi : δ ≤ (π - P.hi) / 2 := by
    have := ((hδ_rest.trans (min_le_right _ _)).trans (min_le_right _ _)); linarith
  -- Apply `Kd_graphScalarT_eq_Tcut_c1`, `u_far_graphScalarT_eq`, and `torusU_eq_Tcut_add_u_far`:
  have hKd := Kd_graphScalarT_eq_Tcut_c1 ϱ hd₀ hd₀' hP hd₀_hi hZ_cd1
    (fun w => (hZ0 w).trans hδ_rest) (fun w => (hZ1 w).trans hδ_14) hper hq
  have hFar := u_far_graphScalarT_eq ϱ hd₀ hd₀' hP hSmall hM0_hi hper hq
  have hU0 := torusU_eq_Tcut_add_u_far ϱ hd₀ hd₀' hP hd₀_hi hq
  have hp_cd := pStrip_contDiff hP
  have hp_zero : ∀ y, |y| ∉ Ioo P.lo P.hi → pStrip P y = 0 := fun y hy => pStrip_zero_of_not_mem hP hy
  have hvel1 := SmoothVel.Tcut_p_sub_zero_eq_tsum ϱ hlo hlt hp_cd hp_zero hd₁ hδ0 hδ_14 hZ_cd hZ_bd hq.2
  have hvel2 := SmoothVel.Tcut_pZx_eq_tsum ϱ hlo hlt hp_cd hp_zero hd₁ hδ0 hδ_14 hZ_cd hZ_bd hq.2
  -- Smooth bounds for `Kring`, `dxΦring`, `Φfar`, `Ψsmooth` so all integrals are cleanly integrable:
  have hK_cd := Kring_contDiff ϱ hd₀ h01
  obtain ⟨CK, hCK_nn, hCK⟩ := Kring_bounds ϱ hd₀ h01 0
  obtain ⟨hdx_cd, hdx_bd⟩ := dxΦring_contDiff_and_bounds ϱ hd₀ h01
  obtain ⟨hΦ_cd, hΦ_bd⟩ := Φfar_contDiff_and_bound ϱ hd₀ hd₀'
  obtain ⟨hΨ_cd, hΨ_bd⟩ := Ψsmooth_contDiff_and_bounds ϱ hd₀ hd₀' h01
  have hK_supp : ∀ w, d₁ < |w.1| → Kring ϱ d₀ d₁ w = 0 := fun w hw => Kring_zero_far ϱ hd₀ h01 (Or.inl hw.le)
  have hdx_supp : ∀ w, d₁ < |w.1| → dxΦring ϱ d₀ d₁ w = 0 := fun w hw => dxΦring_zero_far_fst ϱ hd₀ h01 hw
  have hp_eq_E : ∀ y' ∈ P.E, pStrip P y' = P.p y' := fun y' hy' => pStrip_eq_p_of_mem_E hP hy'
  have hTcut_split : ∀ (f : ℝ × ℝ → ℝ) (Mf : ℝ), 0 ≤ Mf → Continuous f → (∀ w, |f w| ≤ Mf) →
      ∀ (W : ℝ × ℝ → ℝ), ContDiff ℝ (1 : ℕ) W → (∀ w, |W w| ≤ δ) → (∀ w, ‖fderiv ℝ W w‖ ≤ 1 / 4) →
      Tcut ϱ d₀ 1 P W f q - Tcut ϱ d₁ 1 P W f q =
        ∫ y' in P.E, ∫ x' : ℝ, Kring ϱ d₀ d₁ (q.1 - x', q.2 - y' + (W q - W (x', y'))) * f (x', y') :=
    fun _ _ hMf hf_c hf_b _ hW_c hW0 hW1 =>
      Tcut_sub_eq_Kring ϱ hP hd₀ h01 hδ0 hMf hf_c hf_b hW_c hW0 hW1 hq
  -- Helper: `pStrip P` boundedness on `ℝ`!
  obtain ⟨Mp, hMp⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hp_cd.continuous.continuousOn (s := Icc (-π) π))
  have hp_bdd : ∀ y : ℝ, |pStrip P y| ≤ max Mp 0 := fun y => by
    by_cases hy : |y| ≤ π
    · exact (hMp y (abs_le.1 hy)).trans (le_max_left _ _)
    · push Not at hy
      rw [hp_zero y (fun h => not_lt.2 (h.2.le.trans hhi.le) hy), abs_zero]; exact le_max_right _ _
  -- Helper: `P.p y' = pStrip P y'` inside `Tcut`!
  have hTcut_p_eq : ∀ (d : ℝ) (W : ℝ × ℝ → ℝ),
      Tcut ϱ d 1 P W (fun r => P.p r.2) q = Tcut ϱ d 1 P W (fun r => pStrip P r.2) q := fun d W => by
    unfold Tcut
    refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun x' =>
      setIntegral_congr_fun hE_meas fun y' hy' => by dsimp only; rw [hp_eq_E y' hy'])
  have hTcut_pZx_eq : ∀ (d : ℝ),
      Tcut ϱ d 1 P Z (fun r => P.p r.2 * deriv (fun x => Z (x, r.2)) r.1) q =
        Tcut ϱ d 1 P Z (fun r => pStrip P r.2 * deriv (fun x => Z (x, r.2)) r.1) q := fun d => by
    unfold Tcut
    refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun x' =>
      setIntegral_congr_fun hE_meas fun y' hy' => by dsimp only; rw [hp_eq_E y' hy'])
  -- Helper: `Zx` is continuous and bounded by `δ`!
  have hZx_eq : ∀ w : ℝ × ℝ, deriv (fun x => Z (x, w.2)) w.1 = fderiv ℝ Z w (1, 0) := fun w =>
    ((hZ_cd1.differentiable one_ne_zero w).hasFDerivAt.comp_hasDerivAt w.1
      ((hasDerivAt_id w.1).prodMk (hasDerivAt_const w.1 w.2))).deriv
  have hZx_cont : Continuous (fun w : ℝ × ℝ => deriv (fun x => Z (x, w.2)) w.1) := by
    have : (fun w : ℝ × ℝ => deriv (fun x => Z (x, w.2)) w.1) = fun w => fderiv ℝ Z w (1, 0) := funext hZx_eq
    rw [this]
    exact (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).continuous.comp (hZ_cd1.continuous_fderiv one_ne_zero)
  have hZx_bdd : ∀ w : ℝ × ℝ, |deriv (fun x => Z (x, w.2)) w.1| ≤ δ := fun w => by
    rw [hZx_eq w, ← Real.norm_eq_abs]
    have h10 : ‖((1 : ℝ), (0 : ℝ))‖ = 1 := by simp [Prod.norm_def]
    calc ‖fderiv ℝ Z w (1, 0)‖ ≤ ‖fderiv ℝ Z w‖ * ‖((1 : ℝ), (0 : ℝ))‖ := (fderiv ℝ Z w).le_opNorm _
      _ = ‖fderiv ℝ Z w‖ := by rw [h10, mul_one]
      _ ≤ δ := hZ1 w
  -- Helper: Fubini swap on `[-π, π] × P.E` for continuous integrands!
  have hfubini_piE : ∀ (G : ℝ × ℝ → ℝ), Continuous G →
      (∫ x' in (-π)..π, ∫ y' in P.E, G (x', y')) = ∫ y' in P.E, ∫ x' in (-π)..π, G (x', y') := fun G hG => by
    have hi : Integrable G ((volume.restrict (Ioc (-π) π)).prod (volume.restrict P.E)) := by
      have hi_c : IntegrableOn G (Icc (-π) π ×ˢ P.E) :=
        hG.continuousOn.integrableOn_compact (isCompact_Icc.prod hE_comp)
      have hi' := hi_c.mono_set (Set.prod_mono Ioc_subset_Icc_self Subset.rfl)
      unfold IntegrableOn at hi'
      rwa [Measure.volume_eq_prod, ← Measure.prod_restrict] at hi'
    simp_rw [intervalIntegral.integral_of_le hpi_le]
    rw [← MeasureTheory.integral_prod G hi, MeasureTheory.integral_prod_symm G hi]
  -- Extract components of `uT` and `uSmooth`:
  have hFar_comp : ∀ (i : Bool),
      (if i then (∫ y in cell, graphScalarT P Z ((q.1, q.2 + Z q) - y) • farKernel ϱ d₀ y).1
            else (∫ y in cell, graphScalarT P Z ((q.1, q.2 + Z q) - y) • farKernel ϱ d₀ y).2) =
      -(∫ x' in (-π)..π, ∫ y' in P.E, P.p y' *
        (if i then (Φfar ϱ d₀ (q.1 - x', q.2 - y' + (Z q - Z (x', y')))).1
              else (Φfar ϱ d₀ (q.1 - x', q.2 - y' + (Z q - Z (x', y')))).2)) := fun i => by
    have hproj : ∀ L : (ℝ × ℝ) →L[ℝ] ℝ,
        L (∫ x' in (-π)..π, ∫ y' in P.E, P.p y' • Φfar ϱ d₀ (q.1 - x', q.2 - y' + (Z q - Z (x', y')))) =
        ∫ x' in (-π)..π, ∫ y' in P.E, P.p y' * L (Φfar ϱ d₀ (q.1 - x', q.2 - y' + (Z q - Z (x', y')))) := fun L => by
      have hcont_f : Continuous (fun w : ℝ × ℝ =>
          pStrip P w.2 • Φfar ϱ d₀ (q.1 - w.1, q.2 - w.2 + (Z q - Z w))) :=
        (hp_cd.continuous.comp continuous_snd).smul (hΦ_cd.continuous.comp ((continuous_const.sub continuous_fst).prodMk
          ((continuous_const.sub continuous_snd).add (continuous_const.sub hZ_cd1.continuous))))
      have hinner_eq : ∀ x' : ℝ,
          ∫ y' in P.E, P.p y' • Φfar ϱ d₀ (q.1 - x', q.2 - y' + (Z q - Z (x', y'))) =
          ∫ y' in P.E, pStrip P y' • Φfar ϱ d₀ (q.1 - x', q.2 - y' + (Z q - Z (x', y'))) := fun x' =>
        setIntegral_congr_fun hE_meas fun y' hy' => by rw [hp_eq_E y' hy']
      simp_rw [hinner_eq]
      have hcont_outer : Continuous (fun x' : ℝ =>
          ∫ y' in P.E, pStrip P y' • Φfar ϱ d₀ (q.1 - x', q.2 - y' + (Z q - Z (x', y')))) := by
        obtain ⟨CΦ, _, hCΦ⟩ := hΦ_bd 0 (2 * P.hi + 2 * δ) (by linarith)
        refine continuous_of_dominated (bound := fun _ => max Mp 0 * CΦ) ?_ ?_
          (integrableOn_const hE_comp.measure_lt_top.ne) ?_
        · intro x'; exact (hcont_f.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
        · intro x'
          refine (ae_restrict_iff' hE_meas).2 (Eventually.of_forall fun y' hy' => ?_)
          rw [norm_smul, Real.norm_eq_abs]
          have hv_le : |q.2 - y' + (Z q - Z (x', y'))| ≤ 2 * P.hi + 2 * δ :=
            (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (by linarith [hq.2, hy'.2]))
              ((abs_sub _ _).trans (by linarith [hZ0 q, hZ0 (x', y')])))
          have hΦ_le := hCΦ 0 le_rfl (q.1 - x', q.2 - y' + (Z q - Z (x', y'))) hv_le
          rw [norm_iteratedFDeriv_zero] at hΦ_le
          exact mul_le_mul (hp_bdd y') hΦ_le (norm_nonneg _) (le_max_right _ _)
        · refine Eventually.of_forall fun y' => by
            have hΦc := hΦ_cd.continuous
            have hZc := hZ_cd1.continuous
            fun_prop
      rw [← L.intervalIntegral_comp_comm (hcont_outer.intervalIntegrable (-π) π)]
      refine intervalIntegral.integral_congr fun x' _ => ?_
      have hi_y : IntegrableOn (fun y' : ℝ => pStrip P y' • Φfar ϱ d₀ (q.1 - x', q.2 - y' + (Z q - Z (x', y')))) P.E :=
        ((by have hpc := hp_cd.continuous; have hΦc := hΦ_cd.continuous; have hZc := hZ_cd1.continuous; fun_prop :
          Continuous (fun y' : ℝ => pStrip P y' • Φfar ϱ d₀ (q.1 - x', q.2 - y' + (Z q - Z (x', y')))))).continuousOn.integrableOn_compact hE_comp
      rw [← L.integral_comp_comm hi_y]
      refine setIntegral_congr_fun hE_meas fun y' hy' => by rw [map_smul, smul_eq_mul, hp_eq_E y' hy']
    cases i
    · have := congrArg Prod.snd hFar
      rw [this, Prod.snd_neg]
      exact congrArg Neg.neg (hproj (ContinuousLinearMap.snd ℝ ℝ ℝ))
    · have := congrArg Prod.fst hFar
      rw [this, Prod.fst_neg]
      exact congrArg Neg.neg (hproj (ContinuousLinearMap.fst ℝ ℝ ℝ))
  have huSm_comp : ∀ (L : (ℝ × ℝ) →L[ℝ] ℝ),
      L (uSmooth ϱ d₀ d₁ P Z q) =
        ∫ x' in (-π)..π, ∫ y' in P.E, pStrip P y' *
          (L (Ψsmooth ϱ d₀ d₁ (q.1 - x', q.2 - y' + (Z q - Z (x', y')))) -
           L (Ψsmooth ϱ d₀ d₁ (q.1 - x', q.2 - y'))) := fun L => by
    unfold uSmooth
    have hcont_f : Continuous (fun w : ℝ × ℝ =>
        pStrip P w.2 • (Ψsmooth ϱ d₀ d₁ (q.1 - w.1, q.2 - w.2 + (Z q - Z w)) -
          Ψsmooth ϱ d₀ d₁ (q.1 - w.1, q.2 - w.2))) :=
      (hp_cd.continuous.comp continuous_snd).smul
        ((hΨ_cd.continuous.comp ((continuous_const.sub continuous_fst).prodMk
          ((continuous_const.sub continuous_snd).add (continuous_const.sub hZ_cd1.continuous)))).sub
        (hΨ_cd.continuous.comp ((continuous_const.sub continuous_fst).prodMk (continuous_const.sub continuous_snd))))
    have hinner_eq : ∀ x' : ℝ,
        ∫ y' in P.E, P.p y' • (Ψsmooth ϱ d₀ d₁ (q.1 - x', q.2 - y' + (Z q - Z (x', y'))) -
          Ψsmooth ϱ d₀ d₁ (q.1 - x', q.2 - y')) =
        ∫ y' in P.E, pStrip P y' • (Ψsmooth ϱ d₀ d₁ (q.1 - x', q.2 - y' + (Z q - Z (x', y'))) -
          Ψsmooth ϱ d₀ d₁ (q.1 - x', q.2 - y')) := fun x' =>
      setIntegral_congr_fun hE_meas fun y' hy' => by rw [hp_eq_E y' hy']
    simp_rw [hinner_eq]
    have hcont_outer : Continuous (fun x' : ℝ =>
        ∫ y' in P.E, pStrip P y' • (Ψsmooth ϱ d₀ d₁ (q.1 - x', q.2 - y' + (Z q - Z (x', y'))) -
          Ψsmooth ϱ d₀ d₁ (q.1 - x', q.2 - y'))) := by
      obtain ⟨CΨ, _, hCΨ⟩ := hΨ_bd 0 (2 * P.hi + 2 * δ) (by linarith)
      refine continuous_of_dominated (bound := fun _ => max Mp 0 * (2 * CΨ)) ?_ ?_
        (integrableOn_const hE_comp.measure_lt_top.ne) ?_
      · intro x'; exact (hcont_f.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      · intro x'
        refine (ae_restrict_iff' hE_meas).2 (Eventually.of_forall fun y' hy' => ?_)
        rw [norm_smul, Real.norm_eq_abs]
        have hv1 : |q.2 - y' + (Z q - Z (x', y'))| ≤ 2 * P.hi + 2 * δ :=
          (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (by linarith [hq.2, hy'.2]))
            ((abs_sub _ _).trans (by linarith [hZ0 q, hZ0 (x', y')])))
        have hv2 : |q.2 - y'| ≤ 2 * P.hi + 2 * δ := (abs_sub _ _).trans (by linarith [hq.2, hy'.2])
        have h1 := hCΨ 0 le_rfl (q.1 - x', q.2 - y' + (Z q - Z (x', y'))) hv1
        have h2 := hCΨ 0 le_rfl (q.1 - x', q.2 - y') hv2
        rw [norm_iteratedFDeriv_zero] at h1 h2
        exact mul_le_mul (hp_bdd y') ((norm_sub_le _ _).trans (by linarith)) (norm_nonneg _) (le_max_right _ _)
      · refine Eventually.of_forall fun y' => by
          have hΨc := hΨ_cd.continuous
          have hZc := hZ_cd1.continuous
          fun_prop
    rw [← L.intervalIntegral_comp_comm (hcont_outer.intervalIntegrable (-π) π)]
    refine intervalIntegral.integral_congr fun x' _ => ?_
    have hi_y : IntegrableOn (fun y' : ℝ => pStrip P y' • (Ψsmooth ϱ d₀ d₁ (q.1 - x', q.2 - y' + (Z q - Z (x', y'))) -
        Ψsmooth ϱ d₀ d₁ (q.1 - x', q.2 - y'))) P.E :=
      ((by have hpc := hp_cd.continuous; have hΨc := hΨ_cd.continuous; have hZc := hZ_cd1.continuous; fun_prop :
        Continuous (fun y' : ℝ => pStrip P y' • (Ψsmooth ϱ d₀ d₁ (q.1 - x', q.2 - y' + (Z q - Z (x', y'))) -
          Ψsmooth ϱ d₀ d₁ (q.1 - x', q.2 - y'))))).continuousOn.integrableOn_compact hE_comp
    rw [← L.integral_comp_comm hi_y]
    refine setIntegral_congr_fun hE_meas fun y' _ => by rw [map_smul, map_sub, smul_eq_mul]
  -- Shared linear combination & `pStrip` helpers for both components:
  have hlin_int : ∀ (G₁ G₂ : ℝ × ℝ → ℝ), Continuous G₁ → Continuous G₂ →
      (∫ x' in (-π)..π, ∫ y' in P.E, G₁ (x', y')) - (∫ x' in (-π)..π, ∫ y' in P.E, G₂ (x', y')) =
      ∫ x' in (-π)..π, ∫ y' in P.E, (G₁ (x', y') - G₂ (x', y')) := fun G₁ G₂ h1 h2 => by
    have hc : ∀ (G : ℝ × ℝ → ℝ), Continuous G → Continuous (fun x' : ℝ => ∫ y' in P.E, G (x', y')) := fun G hG => by
      rw [continuous_iff_continuousAt]
      intro x₀
      have hi : ∀ R : ℝ, ContinuousOn (fun x' : ℝ => ∫ y' in P.E, G (x', y')) (Icc (-R) R) := fun R => by
        obtain ⟨MG, hMG⟩ := (isCompact_Icc (a := -R) (b := R) |>.prod hE_comp).exists_bound_of_continuousOn hG.continuousOn
        intro x hx
        refine continuousWithinAt_of_dominated (bound := fun _ => max MG 0) ?_ ?_
          (integrableOn_const hE_comp.measure_lt_top.ne) ?_
        · exact Eventually.of_forall fun x' => (by fun_prop : Continuous fun y' => G (x', y')).aestronglyMeasurable
        · filter_upwards [self_mem_nhdsWithin] with x' hx'
          exact (ae_restrict_iff' hE_meas).2 (Eventually.of_forall fun y' hy' => (hMG (x', y') ⟨hx', hy'⟩).trans (le_max_left _ _))
        · exact Eventually.of_forall fun y' => (by fun_prop : Continuous fun x' => G (x', y')).continuousAt.continuousWithinAt
      exact ((hi (|x₀| + 2)).mono (fun x (hx : x ∈ Ioo (x₀ - 1) (x₀ + 1)) =>
        abs_le.1 (show |x| ≤ |x₀| + 2 by
          have h1 := abs_sub_abs_le_abs_sub x x₀
          have h2 : |x - x₀| < 1 := abs_lt.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
          linarith))).continuousAt
        ((isOpen_Ioo (a := x₀ - 1) (b := x₀ + 1)).mem_nhds ⟨by linarith, by linarith⟩)
    rw [← intervalIntegral.integral_sub ((hc G₁ h1).intervalIntegrable (-π) π) ((hc G₂ h2).intervalIntegrable (-π) π)]
    refine intervalIntegral.integral_congr fun x' _ => ?_
    have hi1 : IntegrableOn (fun y' => G₁ (x', y')) P.E :=
      (by fun_prop : Continuous fun y' => G₁ (x', y')).continuousOn.integrableOn_compact hE_comp
    have hi2 : IntegrableOn (fun y' => G₂ (x', y')) P.E :=
      (by fun_prop : Continuous fun y' => G₂ (x', y')).continuousOn.integrableOn_compact hE_comp
    rw [← MeasureTheory.integral_sub hi1 hi2]
  have hfar_p_eq : ∀ (G : ℝ × ℝ → ℝ),
      (∫ x' in (-π)..π, ∫ y' in P.E, P.p y' * G (x', y')) =
      ∫ x' in (-π)..π, ∫ y' in P.E, pStrip P y' * G (x', y') := fun G =>
    intervalIntegral.integral_congr fun x' _ => setIntegral_congr_fun hE_meas fun y' hy' => by rw [hp_eq_E y' hy']
  -- Now prove both components of `uT ϱ d₀ P Z (q.1, q.2 + Z q)`!
  unfold uT
  rw [hKd]
  ext
  · -- Component 1:
    simp only [Prod.fst_add]
    have hfar1 := hFar_comp true
    simp only [↓reduceIte] at hfar1
    rw [hfar1]
    have hsm1 := huSm_comp (ContinuousLinearMap.fst ℝ ℝ ℝ)
    simp only [ContinuousLinearMap.coe_fst', Ψsmooth] at hsm1
    have hsplitZ := hTcut_split (fun r => pStrip P r.2) (max Mp 0) (le_max_right _ _)
      (hp_cd.continuous.comp continuous_snd) (fun w => hp_bdd w.2) Z hZ_cd1 hZ0 (fun w => (hZ1 w).trans hδ_14)
    have hsplit0 := hTcut_split (fun r => pStrip P r.2) (max Mp 0) (le_max_right _ _)
      (hp_cd.continuous.comp continuous_snd) (fun w => hp_bdd w.2) (0 : ℝ × ℝ → ℝ) contDiff_const
      (fun _ => by simp [hδ0]) (fun _ => by simp)
    have hvel1_eq : Tcut ϱ d₁ 1 P Z (fun r => pStrip P r.2) q - Tcut ϱ d₁ 1 P 0 (fun r => pStrip P r.2) q =
        vel1Cut ϱ d₁ P.hi (pStrip P) Z q := by
      unfold vel1Cut Tcut
      simp only [div_one, Pi.zero_apply, add_zero, sub_zero, hE_eq]
      exact hvel1
    have hKper_cd := (ringPerSum_contDiff_and_bounds hd₁_pos hK_cd hK_supp (fun m _ _ => by
      obtain ⟨C, hC_nn, hC⟩ := Kring_bounds ϱ hd₀ h01 m
      exact ⟨C, hC_nn, fun k hk z _ => hC k hk z⟩)).1
    have hG_KZ : Continuous (fun w : ℝ × ℝ => pStrip P w.2 * ringPerSum d₁ (Kring ϱ d₀ d₁) (q.1 - w.1, q.2 - w.2 + (Z q - Z w))) := by
      have hpc := hp_cd.continuous; have hKc := hKper_cd.continuous; have hZc := hZ_cd1.continuous; fun_prop
    have hG_K0 : Continuous (fun w : ℝ × ℝ => pStrip P w.2 * ringPerSum d₁ (Kring ϱ d₀ d₁) (q.1 - w.1, q.2 - w.2)) := by
      have hpc := hp_cd.continuous; have hKc := hKper_cd.continuous; fun_prop
    have hG_FZ : Continuous (fun w : ℝ × ℝ => pStrip P w.2 * (Φfar ϱ d₀ (q.1 - w.1, q.2 - w.2 + (Z q - Z w))).1) := by
      have hpc := hp_cd.continuous; have hΦc := hΦ_cd.continuous; have hZc := hZ_cd1.continuous; fun_prop
    have hG_F0 : Continuous (fun w : ℝ × ℝ => pStrip P w.2 * (Φfar ϱ d₀ (q.1 - w.1, q.2 - w.2)).1) := by
      have hpc := hp_cd.continuous; have hΦc := hΦ_cd.continuous; fun_prop
    have hfoldZ : ∫ y' in P.E, ∫ x' : ℝ, Kring ϱ d₀ d₁ (q.1 - x', q.2 - y' + (Z q - Z (x', y'))) * pStrip P y' =
        ∫ x' in (-π)..π, ∫ y' in P.E, pStrip P y' * ringPerSum d₁ (Kring ϱ d₀ d₁) (q.1 - x', q.2 - y' + (Z q - Z (x', y'))) := by
      rw [hfubini_piE _ hG_KZ]
      refine setIntegral_congr_fun hE_meas fun y' _ => ?_
      dsimp only
      have hmul : (fun x' : ℝ => Kring ϱ d₀ d₁ (q.1 - x', q.2 - y' + (Z q - Z (x', y'))) * pStrip P y') =
          fun x' => pStrip P y' * Kring ϱ d₀ d₁ (q.1 - x', q.2 - y' + (Z q - Z (x', y'))) := funext fun _ => mul_comm _ _
      rw [hmul, MeasureTheory.integral_const_mul, intervalIntegral.integral_const_mul]
      congr 1
      have hper_F : Function.Periodic (fun x' => Z q - Z (x', y')) (2 * π) := fun x' => by
        dsimp only; have := hper (x', y'); simp only [mul_one] at this; rw [this]
      exact integral_real_eq_interval_ringPerSum hd₁_pos hK_cd.continuous hK_supp
        (by have hZc := hZ_cd1.continuous; fun_prop) hper_F q.1 (q.2 - y')
    have hfold0 : ∫ y' in P.E, ∫ x' : ℝ, Kring ϱ d₀ d₁ (q.1 - x', q.2 - y' + ((0 : ℝ × ℝ → ℝ) q - (0 : ℝ × ℝ → ℝ) (x', y'))) * pStrip P y' =
        ∫ x' in (-π)..π, ∫ y' in P.E, pStrip P y' * ringPerSum d₁ (Kring ϱ d₀ d₁) (q.1 - x', q.2 - y') := by
      rw [hfubini_piE _ hG_K0]
      refine setIntegral_congr_fun hE_meas fun y' _ => ?_
      simp only [Pi.zero_apply, sub_zero, add_zero]
      have hmul : (fun x' : ℝ => Kring ϱ d₀ d₁ (q.1 - x', q.2 - y') * pStrip P y') =
          fun x' => pStrip P y' * Kring ϱ d₀ d₁ (q.1 - x', q.2 - y') := funext fun _ => mul_comm _ _
      rw [hmul, MeasureTheory.integral_const_mul, intervalIntegral.integral_const_mul]
      congr 1
      have h1 := integral_real_eq_interval_ringPerSum hd₁_pos hK_cd.continuous hK_supp
        (continuous_const (y := (0 : ℝ))) (fun _ => rfl) q.1 (q.2 - y')
      simpa only [add_zero] using h1
    have hcomb : (∫ x' in (-π)..π, ∫ y' in P.E, pStrip P y' * ringPerSum d₁ (Kring ϱ d₀ d₁) (q.1 - x', q.2 - y' + (Z q - Z (x', y')))) -
        (∫ x' in (-π)..π, ∫ y' in P.E, pStrip P y' * ringPerSum d₁ (Kring ϱ d₀ d₁) (q.1 - x', q.2 - y')) -
        ((∫ x' in (-π)..π, ∫ y' in P.E, pStrip P y' * (Φfar ϱ d₀ (q.1 - x', q.2 - y' + (Z q - Z (x', y')))).1) -
         (∫ x' in (-π)..π, ∫ y' in P.E, pStrip P y' * (Φfar ϱ d₀ (q.1 - x', q.2 - y')).1)) =
        (uSmooth ϱ d₀ d₁ P Z q).1 := by
      have h1 := hlin_int _ _ hG_KZ hG_K0
      have h2 := hlin_int _ _ hG_FZ hG_F0
      have h3 := hlin_int _ _ (hG_KZ.sub hG_K0) (hG_FZ.sub hG_F0)
      simp only [Pi.sub_apply] at h3
      dsimp only at h1 h2 h3
      rw [h1, h2, h3, hsm1]
      refine intervalIntegral.integral_congr fun x' _ => setIntegral_congr_fun hE_meas fun y' _ => by ring
    rw [hTcut_p_eq d₀ Z, hfar_p_eq (fun w => (Φfar ϱ d₀ (q.1 - w.1, q.2 - w.2 + (Z q - Z w))).1)]
    have hU0_1 := hU0.1
    rw [hTcut_p_eq d₀ 0, hfar_p_eq (fun w => (Φfar ϱ d₀ (q.1 - w.1, q.2 - w.2)).1)] at hU0_1
    linarith [hsplitZ, hsplit0, hvel1_eq, hfoldZ, hfold0, hcomb, hU0_1]
  · -- Component 2:
    simp only [Prod.snd_add]
    have hfar2 := hFar_comp false
    simp only [Bool.false_eq_true, ↓reduceIte] at hfar2
    rw [hfar2]
    have hsm2 := huSm_comp (ContinuousLinearMap.snd ℝ ℝ ℝ)
    simp only [ContinuousLinearMap.coe_snd', Ψsmooth] at hsm2
    have hsplitZ2 := hTcut_split (fun r => pStrip P r.2 * deriv (fun x => Z (x, r.2)) r.1)
      (max Mp 0 * δ) (by positivity) ((hp_cd.continuous.comp continuous_snd).mul hZx_cont)
      (fun w => by rw [abs_mul]; exact mul_le_mul (hp_bdd w.2) (hZx_bdd w) (abs_nonneg _) (le_max_right _ _))
      Z hZ_cd1 hZ0 (fun w => (hZ1 w).trans hδ_14)
    have hvel2_eq : Tcut ϱ d₁ 1 P Z (fun r => pStrip P r.2 * deriv (fun x => Z (x, r.2)) r.1) q =
        vel2Cut ϱ d₁ P.hi (pStrip P) Z q := by
      unfold vel2Cut Tcut
      simp only [div_one, hE_eq]
      exact hvel2
    -- 1D `x'`-IBP on `∫ x' : ℝ, Kring (...) * Z_x (x', y') = - ∫ x' : ℝ, dxΦring (...)`:
    have hΦr_cd := (Φring_contDiff_and_bounds ϱ hd₀ h01).1
    have hibp : ∀ y' : ℝ,
        (∫ x' : ℝ, Kring ϱ d₀ d₁ (q.1 - x', q.2 - y' + (Z q - Z (x', y'))) * deriv (fun x => Z (x, y')) x') =
        -(∫ x' : ℝ, dxΦring ϱ d₀ d₁ (q.1 - x', q.2 - y' + (Z q - Z (x', y')))) := fun y' => by
      let H : ℝ → ℝ := fun x' => Φring ϱ d₀ d₁ (q.1 - x', q.2 - y' + (Z q - Z (x', y')))
      let H' : ℝ → ℝ := fun x' =>
        -(dxΦring ϱ d₀ d₁ (q.1 - x', q.2 - y' + (Z q - Z (x', y')))) -
          Kring ϱ d₀ d₁ (q.1 - x', q.2 - y' + (Z q - Z (x', y'))) * deriv (fun x => Z (x, y')) x'
      have hH_deriv : ∀ x' : ℝ, HasDerivAt H (H' x') x' := fun x' => by
        set u := q.1 - x'
        set v := q.2 - y' + (Z q - Z (x', y'))
        have hΦ_fd := (hΦr_cd.differentiable (by simp) (u, v)).hasFDerivAt
        have hZx_d : HasDerivAt (fun x => Z (x, y')) (deriv (fun x => Z (x, y')) x') x' := by
          have hd : HasDerivAt (fun x => Z (x, y')) (fderiv ℝ Z (x', y') (1, 0)) x' := by
            simpa only [Function.comp_def] using (hZ_cd1.differentiable one_ne_zero (x', y')).hasFDerivAt.comp_hasDerivAt x'
              ((hasDerivAt_id' x').prodMk (hasDerivAt_const x' y'))
          rwa [hd.deriv]
        have harg_d : HasDerivAt (fun x => (q.1 - x, q.2 - y' + (Z q - Z (x, y'))))
            ((-1 : ℝ), -(deriv (fun x => Z (x, y')) x')) x' := by
          have h1 : HasDerivAt (fun x => q.1 - x) (-1) x' :=
            ((hasDerivAt_const x' q.1).sub (hasDerivAt_id' x')).congr_deriv (by ring)
          have h2 : HasDerivAt (fun x => q.2 - y' + (Z q - Z (x, y'))) (-(deriv (fun x => Z (x, y')) x')) x' :=
            ((hasDerivAt_const x' (q.2 - y')).add ((hasDerivAt_const x' (Z q)).sub hZx_d)).congr_deriv (by ring)
          exact h1.prodMk h2
        have hcomp : HasDerivAt H (fderiv ℝ (Φring ϱ d₀ d₁) (u, v) ((-1 : ℝ), -(deriv (fun x => Z (x, y')) x'))) x' := by
          simpa only [Function.comp_def] using hΦ_fd.comp_hasDerivAt x' harg_d
        have hfd10 : fderiv ℝ (Φring ϱ d₀ d₁) (u, v) (1, 0) = dxΦring ϱ d₀ d₁ (u, v) :=
          (dxΦring_eq_fderiv ϱ hd₀ h01 (u, v)).symm
        have hfd01 : fderiv ℝ (Φring ϱ d₀ d₁) (u, v) (0, 1) = Kring ϱ d₀ d₁ (u, v) := by
          have hd2 := hasDerivAt_Φring_snd ϱ hd₀ h01 u v
          have hc2 : HasDerivAt (fun s => Φring ϱ d₀ d₁ (u, s)) (fderiv ℝ (Φring ϱ d₀ d₁) (u, v) (0, 1)) v := by
            simpa only [Function.comp_def] using hΦ_fd.comp_hasDerivAt v ((hasDerivAt_const v u).prodMk (hasDerivAt_id' v))
          exact hc2.unique hd2
        have hvec : ((-1 : ℝ), -(deriv (fun x => Z (x, y')) x')) =
            (-1 : ℝ) • ((1 : ℝ), (0 : ℝ)) + (-(deriv (fun x => Z (x, y')) x')) • ((0 : ℝ), (1 : ℝ)) := by
          ext <;> simp
        refine hcomp.congr_deriv ?_
        rw [hvec, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hfd10, hfd01]
        dsimp only [H', u, v]; ring
      set R : ℝ := |q.1| + d₁ + 1
      have hR_le : -R ≤ R := by dsimp only [R]; linarith [abs_nonneg q.1]
      have hH_zero : ∀ x' : ℝ, |q.1 - x'| > d₁ → H x' = 0 := fun x' hx =>
        Φring_zero_far_fst ϱ hd₀ h01 hx.le
      have hHR : H R = 0 := hH_zero R (by rw [abs_of_neg (by dsimp only [R]; linarith [le_abs_self q.1])]; dsimp only [R]; linarith [le_abs_self q.1])
      have hHmR : H (-R) = 0 := hH_zero (-R) (by rw [abs_of_pos (by dsimp only [R]; linarith [neg_le_abs q.1])]; dsimp only [R]; linarith [neg_le_abs q.1])
      have hH'_cont : Continuous H' := by
        have hdxc := hdx_cd.continuous; have hKc := hK_cd.continuous; have hZc := hZ_cd1.continuous
        have hZxc : Continuous (fun x' => deriv (fun x => Z (x, y')) x') :=
          hZx_cont.comp (continuous_id.prodMk continuous_const)
        fun_prop
      have hftc : ∫ x' in (-R)..R, H' x' = 0 := by
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x' _ => hH_deriv x') (hH'_cont.intervalIntegrable (-R) R),
          hHR, hHmR, sub_self]
      have hsupp_in : ∀ (G : ℝ → ℝ), (∀ x', d₁ < |q.1 - x'| → G x' = 0) →
          (∫ x' : ℝ, G x') = ∫ x' in (-R)..R, G x' := fun G hG => by
        rw [intervalIntegral.integral_of_le hR_le]
        exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun x' hx' => hG x' (by
          simp only [mem_Ioc, not_and_or, not_lt, not_le] at hx'
          rcases hx' with h | h
          · rw [abs_of_pos (by dsimp only [R] at h; linarith [neg_le_abs q.1])]
            dsimp only [R] at h; linarith [neg_le_abs q.1]
          · rw [abs_of_neg (by dsimp only [R] at h; linarith [le_abs_self q.1])]
            dsimp only [R] at h; linarith [le_abs_self q.1])).symm
      have h1 : (∫ x' : ℝ, Kring ϱ d₀ d₁ (q.1 - x', q.2 - y' + (Z q - Z (x', y'))) * deriv (fun x => Z (x, y')) x') =
          ∫ x' in (-R)..R, Kring ϱ d₀ d₁ (q.1 - x', q.2 - y' + (Z q - Z (x', y'))) * deriv (fun x => Z (x, y')) x' :=
        hsupp_in _ fun x' hx => by rw [hK_supp _ hx, zero_mul]
      have h2 : (∫ x' : ℝ, dxΦring ϱ d₀ d₁ (q.1 - x', q.2 - y' + (Z q - Z (x', y')))) =
          ∫ x' in (-R)..R, dxΦring ϱ d₀ d₁ (q.1 - x', q.2 - y' + (Z q - Z (x', y'))) :=
        hsupp_in _ fun x' hx => hdx_supp _ hx
      have hi_a : IntervalIntegrable (fun x' => -(dxΦring ϱ d₀ d₁ (q.1 - x', q.2 - y' + (Z q - Z (x', y'))))) volume (-R) R :=
        (by have hdxc := hdx_cd.continuous; have hZc := hZ_cd1.continuous; fun_prop :
          Continuous fun x' => -(dxΦring ϱ d₀ d₁ (q.1 - x', q.2 - y' + (Z q - Z (x', y'))))).intervalIntegrable (-R) R
      have hi_b : IntervalIntegrable (fun x' => Kring ϱ d₀ d₁ (q.1 - x', q.2 - y' + (Z q - Z (x', y'))) *
          deriv (fun x => Z (x, y')) x') volume (-R) R :=
        (by have hKc := hK_cd.continuous; have hZc := hZ_cd1.continuous
            have hZxc : Continuous (fun x' => deriv (fun x => Z (x, y')) x') :=
              hZx_cont.comp (continuous_id.prodMk continuous_const)
            fun_prop : Continuous fun x' => Kring ϱ d₀ d₁ (q.1 - x', q.2 - y' + (Z q - Z (x', y'))) *
              deriv (fun x => Z (x, y')) x').intervalIntegrable (-R) R
      have hsub := intervalIntegral.integral_sub hi_a hi_b
      rw [intervalIntegral.integral_neg] at hsub
      change ∫ x' in (-R)..R, H' x' = _ at hsub
      rw [h1, h2]; linarith
    have hdxper_cd := (ringPerSum_contDiff_and_bounds hd₁_pos hdx_cd hdx_supp hdx_bd).1
    have hG_dxZ : Continuous (fun w : ℝ × ℝ => pStrip P w.2 * (-(ringPerSum d₁ (dxΦring ϱ d₀ d₁) (q.1 - w.1, q.2 - w.2 + (Z q - Z w))))) := by
      have hpc := hp_cd.continuous; have hdxc := hdxper_cd.continuous; have hZc := hZ_cd1.continuous; fun_prop
    have hG_dx0 : Continuous (fun w : ℝ × ℝ => pStrip P w.2 * (-(ringPerSum d₁ (dxΦring ϱ d₀ d₁) (q.1 - w.1, q.2 - w.2)))) := by
      have hpc := hp_cd.continuous; have hdxc := hdxper_cd.continuous; fun_prop
    have hG_FZ2 : Continuous (fun w : ℝ × ℝ => pStrip P w.2 * (Φfar ϱ d₀ (q.1 - w.1, q.2 - w.2 + (Z q - Z w))).2) := by
      have hpc := hp_cd.continuous; have hΦc := hΦ_cd.continuous; have hZc := hZ_cd1.continuous; fun_prop
    have hG_F02 : Continuous (fun w : ℝ × ℝ => pStrip P w.2 * (Φfar ϱ d₀ (q.1 - w.1, q.2 - w.2)).2) := by
      have hpc := hp_cd.continuous; have hΦc := hΦ_cd.continuous; fun_prop
    have hfold_dxZ : ∫ y' in P.E, ∫ x' : ℝ,
        Kring ϱ d₀ d₁ (q.1 - x', q.2 - y' + (Z q - Z (x', y'))) * (pStrip P y' * deriv (fun x => Z (x, y')) x') =
      ∫ x' in (-π)..π, ∫ y' in P.E,
        pStrip P y' * (-(ringPerSum d₁ (dxΦring ϱ d₀ d₁) (q.1 - x', q.2 - y' + (Z q - Z (x', y'))))) := by
      rw [hfubini_piE _ hG_dxZ]
      refine setIntegral_congr_fun hE_meas fun y' _ => ?_
      dsimp only
      have hmul : (fun x' : ℝ => Kring ϱ d₀ d₁ (q.1 - x', q.2 - y' + (Z q - Z (x', y'))) *
            (pStrip P y' * deriv (fun x => Z (x, y')) x')) =
          fun x' => pStrip P y' * (Kring ϱ d₀ d₁ (q.1 - x', q.2 - y' + (Z q - Z (x', y'))) * deriv (fun x => Z (x, y')) x') :=
        funext fun _ => by ring
      rw [hmul, MeasureTheory.integral_const_mul, hibp y', intervalIntegral.integral_const_mul,
        intervalIntegral.integral_neg]
      have hper_F : Function.Periodic (fun x' => Z q - Z (x', y')) (2 * π) := fun x' => by
        dsimp only; have := hper (x', y'); simp only [mul_one] at this; rw [this]
      rw [integral_real_eq_interval_ringPerSum hd₁_pos hdx_cd.continuous hdx_supp
        (by have hZc := hZ_cd1.continuous; fun_prop) hper_F q.1 (q.2 - y')]
    have hdx0_zero : ∫ x' in (-π)..π, ∫ y' in P.E,
        pStrip P y' * (-(ringPerSum d₁ (dxΦring ϱ d₀ d₁) (q.1 - x', q.2 - y'))) = 0 := by
      rw [hfubini_piE _ hG_dx0]
      refine setIntegral_eq_zero_of_forall_eq_zero fun y' _ => ?_
      dsimp only
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_neg]
      have h1 := integral_real_eq_interval_ringPerSum hd₁_pos hdx_cd.continuous hdx_supp
        (continuous_const (y := (0 : ℝ))) (fun _ => rfl) q.1 (q.2 - y')
      simp only [add_zero] at h1
      rw [← h1]
      have h0 : ∫ x' : ℝ, dxΦring ϱ d₀ d₁ (q.1 - x', q.2 - y') = 0 := by
        rw [MeasureTheory.integral_sub_left_eq_self (fun u => dxΦring ϱ d₀ d₁ (u, q.2 - y')) volume q.1]
        have hneg := MeasureTheory.integral_neg_eq_self (fun u => dxΦring ϱ d₀ d₁ (u, q.2 - y')) volume
        have hodd : (fun u => dxΦring ϱ d₀ d₁ (-u, q.2 - y')) = fun u => -(dxΦring ϱ d₀ d₁ (u, q.2 - y')) :=
          funext fun u => dxΦring_odd_fst ϱ hd₀ h01 u (q.2 - y')
        rw [hodd, MeasureTheory.integral_neg] at hneg; linarith
      rw [h0, neg_zero, mul_zero]
    have hcomb2 : (∫ x' in (-π)..π, ∫ y' in P.E, pStrip P y' * (-(ringPerSum d₁ (dxΦring ϱ d₀ d₁) (q.1 - x', q.2 - y' + (Z q - Z (x', y')))))) -
        (∫ x' in (-π)..π, ∫ y' in P.E, pStrip P y' * (-(ringPerSum d₁ (dxΦring ϱ d₀ d₁) (q.1 - x', q.2 - y')))) -
        ((∫ x' in (-π)..π, ∫ y' in P.E, pStrip P y' * (Φfar ϱ d₀ (q.1 - x', q.2 - y' + (Z q - Z (x', y')))).2) -
         (∫ x' in (-π)..π, ∫ y' in P.E, pStrip P y' * (Φfar ϱ d₀ (q.1 - x', q.2 - y')).2)) =
        (uSmooth ϱ d₀ d₁ P Z q).2 := by
      have h1 := hlin_int _ _ hG_dxZ hG_dx0
      have h2 := hlin_int _ _ hG_FZ2 hG_F02
      have h3 := hlin_int _ _ (hG_dxZ.sub hG_dx0) (hG_FZ2.sub hG_F02)
      simp only [Pi.sub_apply] at h3
      dsimp only at h1 h2 h3
      rw [h1, h2, h3, hsm2]
      refine intervalIntegral.integral_congr fun x' _ => setIntegral_congr_fun hE_meas fun y' _ => by ring
    rw [hTcut_pZx_eq d₀, hfar_p_eq (fun w => (Φfar ϱ d₀ (q.1 - w.1, q.2 - w.2 + (Z q - Z w))).2)]
    have hU0_2 := hU0.2
    rw [hfar_p_eq (fun w => (Φfar ϱ d₀ (q.1 - w.1, q.2 - w.2)).2)] at hU0_2
    linarith [hsplitZ2, hvel2_eq, hfold_dxZ, hdx0_zero, hcomb2, hU0_2]

/-! ### Section 4: Flat Linearized Torus Operator `flatT0` / `flatLT` and 2D Fourier Triangular `L²` Bound -/

/-- Flat vertical SQG velocity operator on the torus strip:
`flatT0 ϱ d₀ P f a = Tcut ϱ d₀ 1 P 0 (p * ∂_x f) a - ∫_{-π}^π ∫_{P.E} p(y') (f(a) - f(x', y')) (Kfar(a - (x', y'))).2`. -/
def flatT0 (ϱ : GevreyBump) (d₀ : ℝ) (P : Profile) (f : ℝ × ℝ → ℝ) (a : ℝ × ℝ) : ℝ :=
  Tcut ϱ d₀ 1 P 0 (fun r => P.p r.2 * deriv (fun x => f (x, r.2)) r.1) a -
    ∫ x' in (-π)..π, ∫ y' in P.E,
      P.p y' * (f a - f (x', y')) * (Kfar ϱ d₀ (a.1 - x', a.2 - y')).2

/-- Flat linearized torus operator `flatLT ϱ d₀ P f a = flatT0 ϱ d₀ P f a - torusU P a.2 * ∂_x f a`. -/
def flatLT (ϱ : GevreyBump) (d₀ : ℝ) (P : Profile) (f : ℝ × ℝ → ℝ) (a : ℝ × ℝ) : ℝ :=
  flatT0 ϱ d₀ P f a - torusU P a.2 * deriv (fun x => f (x, a.2)) a.1

/-- On any `C¹` mode `k ≥ 1`, `flatLT ϱ d₀ P (modeFun k A B)` equals `torusModeOp P k A B`! -/
lemma flatLT_modeFun_eq_torusModeOp (ϱ : GevreyBump) {d₀ : ℝ} (hd₀ : 0 < d₀) (hd₀' : d₀ < 1 / 4)
    {P : Profile} (hP : P.IsTorus) (hd₀_hi : d₀ ≤ (π - P.hi) / 4)
    {k : ℕ} (hk : 1 ≤ k) {A B : ℝ → ℝ}
    (hA_odd : ∀ y ∈ P.E, A (-y) = -A y) (hB_even : ∀ y ∈ P.E, B (-y) = B y)
    (hA_cd : ContDiffOn ℝ 1 A P.E) (hB_cd : ContDiffOn ℝ 1 B P.E)
    {a : ℝ × ℝ} (ha : a.2 ∈ P.E) :
    flatLT ϱ d₀ P (WaveMode.modeFun k A B) a = torusModeOp P k A B a :=
  (torus_mode_vel ϱ hd₀ hd₀' hP hd₀_hi hk hA_odd hB_even hA_cd hB_cd ha).symm

/-- `2π`-biperiodic smooth scalar `gT P f (x, y) = pStrip P (toIocMod (2π) (-π) y) * f (x, toIocMod (2π) (-π) y)`. -/
def gT (P : Profile) (f : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  pStrip P (toIocMod Real.two_pi_pos (-π) z.2) * f (z.1, toIocMod Real.two_pi_pos (-π) z.2)

lemma gT_eq_on_strip {P : Profile} (_hP : P.IsTorus) (f : ℝ × ℝ → ℝ) {z : ℝ × ℝ}
    (hz : |z.2| < π) : gT P f z = pStrip P z.2 * f z := by
  unfold gT
  have hmod : toIocMod Real.two_pi_pos (-π) z.2 = z.2 :=
    (toIocMod_eq_self Real.two_pi_pos).2 (by
      rw [show -π + 2 * π = π by ring]
      have ⟨h1, h2⟩ := abs_lt.1 hz; exact ⟨h1, h2.le⟩)
  rw [hmod]

lemma gT_SP {P : Profile} (hP : P.IsTorus) {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hper : PerX 1 f) : SP (gT P f) := by
  have hlo : 0 < P.lo := hP.lo_pos
  have hlt : P.lo < P.hi := hP.lo_lt_hi
  have hhi : P.hi < π := hP.hi_lt_pi
  have hp_cd := pStrip_contDiff hP
  have hper_g : Periodic2 (gT P f) := fun x y => by
    constructor
    · unfold gT
      have h1 := hper (x, toIocMod Real.two_pi_pos (-π) y)
      simp only [mul_one] at h1; rw [h1]
    · unfold gT; rw [toIocMod_add_right]
  refine ⟨?_, hper_g⟩
  rw [contDiff_iff_contDiffAt]
  intro z₀
  set Y₀ := toIocMod Real.two_pi_pos (-π) z₀.2
  have hY₀_mem : Y₀ ∈ Ioc (-π) π := by
    have := toIocMod_mem_Ioc Real.two_pi_pos (-π) z₀.2
    rwa [show -π + 2 * π = π by ring] at this
  have hshift_eq : ∀ z : ℝ × ℝ, gT P f z =
      gT P f (z.1, z.2 - (toIocDiv Real.two_pi_pos (-π) z₀.2 : ℤ) * (2 * π)) := fun z => by
    have h1 := Function.Periodic.int_mul (f := fun Y => gT P f (z.1, Y))
      (fun Y => (hper_g z.1 Y).2) (toIocDiv Real.two_pi_pos (-π) z₀.2)
      (z.2 - (toIocDiv Real.two_pi_pos (-π) z₀.2 : ℤ) * (2 * π))
    simp only [sub_add_cancel] at h1
    simpa only [Prod.mk.eta] using h1
  have hY₀_eq : z₀.2 - (toIocDiv Real.two_pi_pos (-π) z₀.2 : ℤ) * (2 * π) = Y₀ := by
    have h := toIocMod_sub_self Real.two_pi_pos (-π) z₀.2
    rw [zsmul_eq_mul, Int.cast_neg] at h; dsimp only [Y₀]; linarith
  suffices hloc : ContDiffAt ℝ ∞ (gT P f) (z₀.1, Y₀) by
    rw [show gT P f = gT P f ∘ fun z : ℝ × ℝ => (z.1, z.2 - (toIocDiv Real.two_pi_pos (-π) z₀.2 : ℤ) * (2 * π)) from funext hshift_eq]
    exact (hY₀_eq ▸ hloc).comp z₀ (contDiffAt_fst.prodMk (contDiffAt_snd.sub contDiffAt_const))
  by_cases hnear : (P.hi + π) / 2 < |Y₀|
  · set ε : ℝ := (π - P.hi) / 4
    have hε : 0 < ε := by positivity
    have hev : gT P f =ᶠ[𝓝 (z₀.1, Y₀)] fun _ => (0 : ℝ) := by
      have hopen : IsOpen {z : ℝ × ℝ | |z.2 - Y₀| < ε} :=
        isOpen_lt (continuous_abs.comp (continuous_snd.sub continuous_const)) continuous_const
      filter_upwards [hopen.mem_nhds (by simp [hε])] with z hz
      unfold gT
      set Y := toIocMod Real.two_pi_pos (-π) z.2
      have hY_big : P.hi < |Y| := by
        have hY_mem : Y ∈ Ioc (-π) π := by
          have := toIocMod_mem_Ioc Real.two_pi_pos (-π) z.2
          rwa [show -π + 2 * π = π by ring] at this
        by_cases hz_le : |z.2| ≤ π
        · by_cases hneg : z.2 = -π
          · have hY_pi : Y = π := by
              dsimp only [Y]; rw [hneg]
              have h2 := toIocMod_add_right Real.two_pi_pos (-π) (-π)
              rw [show -π + 2 * π = π by ring] at h2
              rw [← h2]; exact (toIocMod_eq_self Real.two_pi_pos).2 ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
            rw [hY_pi, abs_of_pos pi_pos]; exact hhi
          · have hY_eq : Y = z.2 := (toIocMod_eq_self Real.two_pi_pos).2 (by
              have ⟨a1, a2⟩ := abs_le.1 hz_le; rw [show -π + 2 * π = π by ring]
              exact ⟨lt_of_le_of_ne a1 (Ne.symm hneg), a2⟩)
            rw [hY_eq]
            have := abs_sub_abs_le_abs_sub Y₀ z.2; rw [abs_sub_comm] at this
            dsimp only [ε] at hz; linarith
        · push Not at hz_le
          rcases le_total 0 z.2 with h0 | h0
          · rw [abs_of_nonneg h0] at hz_le
            have hz2_lt : z.2 < π + ε := by have := (abs_lt.1 hz).2; linarith [hY₀_mem.2]
            have hY_eq : Y = z.2 - 2 * π := by
              dsimp only [Y]
              have h1 := toIocMod_add_right Real.two_pi_pos (-π) (z.2 - 2 * π)
              rw [sub_add_cancel] at h1; rw [h1]
              exact (toIocMod_eq_self Real.two_pi_pos).2 (by
                rw [show -π + 2 * π = π by ring]; dsimp only [ε] at hz2_lt; exact ⟨by linarith, by linarith [pi_pos]⟩)
            rw [hY_eq, abs_of_nonpos (by dsimp only [ε] at hz2_lt; linarith [pi_pos])]
            dsimp only [ε] at hz2_lt; linarith
          · rw [abs_of_nonpos h0] at hz_le
            have hz2_gt : -π - ε < z.2 := by have := (abs_lt.1 hz).1; linarith [hY₀_mem.1]
            have hY_eq : Y = z.2 + 2 * π := by
              dsimp only [Y]
              rw [← toIocMod_add_right Real.two_pi_pos (-π) z.2]
              exact (toIocMod_eq_self Real.two_pi_pos).2 (by
                rw [show -π + 2 * π = π by ring]; dsimp only [ε] at hz2_gt; exact ⟨by linarith [pi_pos], by linarith⟩)
            rw [hY_eq, abs_of_nonneg (by dsimp only [ε] at hz2_gt; linarith [pi_pos])]
            dsimp only [ε] at hz2_gt; linarith
      rw [pStrip_zero_of_not_mem hP (fun h => not_lt.2 h.2.le hY_big), zero_mul]
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · push Not at hnear
    have hopen : IsOpen {z : ℝ × ℝ | |z.2| < π} := isOpen_lt (continuous_abs.comp continuous_snd) continuous_const
    have hev : gT P f =ᶠ[𝓝 (z₀.1, Y₀)] fun z => pStrip P z.2 * f z := by
      filter_upwards [hopen.mem_nhds (show |Y₀| < π by linarith)] with z hz
      exact gT_eq_on_strip hP f hz
    exact ((hp_cd.comp contDiff_snd).mul hf).contDiffAt.congr_of_eventuallyEq hev

/-- For any `ContDiff ℝ ∞ f` with `PerX 1 f`, the vertical SQG velocity `(u_g a).2` of `gT P f`
equals `flatT0 ϱ d₀ P f a` on the OPEN strip `|a.2| < π - d₀` (hence on an open neighborhood of `univ ×ˢ P.E`)! -/
theorem flatT0_eq_vel2_of_smooth (ϱ : GevreyBump) {d₀ : ℝ} (hd₀ : 0 < d₀) (hd₀' : d₀ < 1 / 4)
    {P : Profile} (hP : P.IsTorus) (hd₀_hi : d₀ ≤ (π - P.hi) / 4)
    {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hper : PerX 1 f) :
    ∃ u : ℝ × ℝ → ℝ × ℝ, IsSQGVelocity (gT P f) u ∧
      ∀ a : ℝ × ℝ, |a.2| < π - d₀ → (u a).2 = flatT0 ϱ d₀ P f a := by
  have hlo : 0 < P.lo := hP.lo_pos
  have hhi : P.hi < π := hP.hi_lt_pi
  have hpi_le : -π ≤ π := by linarith [pi_pos]
  have hE_meas : MeasurableSet P.E := measurableSet_Icc.preimage measurable_abs
  have hE_comp : IsCompact P.E := by
    rw [WaveCosine.profile_E_eq_union hlo]; exact isCompact_Icc.union isCompact_Icc
  have hgSP : SP (gT P f) := gT_SP hP hf hper
  have hg_c1 : ContDiff ℝ 1 (gT P f) := hgSP.smooth.of_le (by simp)
  have hp_cd := pStrip_contDiff hP
  let u : ℝ × ℝ → ℝ × ℝ := fun z =>
    Kd ϱ d₀ (gT P f) z + ∫ y in cell, gT P f (z - y) • farKernel ϱ d₀ y
  have hu_vel : IsSQGVelocity (gT P f) u :=
    exists_isSQGVelocity_c1 ϱ hd₀ hd₀' hg_c1 hgSP.per
  refine ⟨u, hu_vel, fun a ha_strip => ?_⟩
  -- 1. Near part: `(Kd ϱ d₀ (gT P f) a).2 = Tcut ϱ d₀ 1 P 0 (fun r => P.p r.2 * ∂_x f r) a`:
  have hKd2 : (Kd ϱ d₀ (gT P f) a).2 =
      Tcut ϱ d₀ 1 P 0 (fun r => P.p r.2 * deriv (fun x => f (x, r.2)) r.1) a := by
    have hfd := (hasFDerivAt_nearPotential_c1 ϱ hd₀ hd₀' hg_c1 hgSP.per a).fderiv
    change fderiv ℝ (nearPotential ϱ d₀ (gT P f)) a (1, 0) = _
    rw [hfd]
    have hGint : IntegrableOn (Gcut ϱ d₀) cell := integrableOn_Gcut_cell' ϱ hd₀
    obtain ⟨Mg', _, hMg'⟩ := periodic2_cont_bdd (hg_c1.continuous_fderiv one_ne_zero)
      (periodic2_fderiv hgSP.per)
    have hint_fd : IntegrableOn (fun y => Gcut ϱ d₀ y • fderiv ℝ (gT P f) (a - y)) cell :=
      (hGint.norm.const_mul Mg').mono'
        (hGint.aestronglyMeasurable.smul ((hg_c1.continuous_fderiv one_ne_zero).comp
          (continuous_const.sub continuous_id)).aestronglyMeasurable)
        (Eventually.of_forall fun y => by
          rw [norm_smul, mul_comm]; exact mul_le_mul_of_nonneg_right (hMg' _) (norm_nonneg _))
    have happ := (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).integral_comp_comm hint_fd
    simp only [ContinuousLinearMap.apply_apply, smul_apply, smul_eq_mul] at happ
    rw [← happ]
    have hGsupp : ∀ y ∉ cell, Gcut ϱ d₀ y = 0 := fun y hy => Gcut_zero_of_not_mem_cell' ϱ hd₀ hd₀' hy
    set F0 : ℝ × ℝ → ℝ := fun z => fderiv ℝ (gT P f) z (1, 0)
    have heq_univ : ∫ y in cell, Gcut ϱ d₀ y * F0 (a - y) = ∫ y : ℝ × ℝ, Gcut ϱ d₀ y * F0 (a - y) :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by rw [hGsupp y hy, zero_mul]
    rw [heq_univ]
    have hch := MeasureTheory.integral_sub_left_eq_self (fun y => Gcut ϱ d₀ y * F0 (a - y)) volume a
    simp only [sub_sub_cancel] at hch
    rw [← hch]
    have hint_R2 : Integrable (fun r : ℝ × ℝ => Gcut ϱ d₀ (a - r) * F0 r) volume := by
      have hi1 : Integrable (fun y : ℝ × ℝ => Gcut ϱ d₀ y * F0 (a - y)) volume := by
        have hi_cell : IntegrableOn (fun y : ℝ × ℝ => Gcut ϱ d₀ y * F0 (a - y)) cell :=
          ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).integrable_comp hint_fd).congr
            (Eventually.of_forall fun y => by simp [F0, smul_eq_mul])
        have hi_ind : Integrable (Set.indicator cell (fun y => Gcut ϱ d₀ y * F0 (a - y))) volume :=
          (integrable_indicator_iff Repr.measurableSet_cell).mpr hi_cell
        refine hi_ind.congr (Eventually.of_forall fun y => ?_)
        by_cases hy : y ∈ cell
        · simp [Set.indicator_of_mem hy]
        · simp [Set.indicator_of_notMem hy, hGsupp y hy]
      simpa only [sub_sub_cancel] using hi1.comp_sub_left a
    rw [Measure.volume_eq_prod, MeasureTheory.integral_prod _ hint_R2]
    unfold Tcut
    refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun x' => ?_)
    have hF0_strip : ∀ y' : ℝ, |y'| < π → F0 (x', y') = pStrip P y' * deriv (fun x => f (x, y')) x' := fun y' hy' => by
      have hfd1 : HasDerivAt (fun x => gT P f (x, y')) (fderiv ℝ (gT P f) (x', y') (1, 0)) x' := by
        simpa only [Function.comp_def] using (hg_c1.differentiable one_ne_zero (x', y')).hasFDerivAt.comp_hasDerivAt x'
          ((hasDerivAt_id' x').prodMk (hasDerivAt_const x' y'))
      have hdf : HasDerivAt (fun x => f (x, y')) (fderiv ℝ f (x', y') (1, 0)) x' := by
        simpa only [Function.comp_def] using (hf.differentiable (by simp) (x', y')).hasFDerivAt.comp_hasDerivAt x'
          ((hasDerivAt_id' x').prodMk (hasDerivAt_const x' y'))
      have hfd2 : HasDerivAt (fun x => pStrip P y' * f (x, y')) (pStrip P y' * deriv (fun x => f (x, y')) x') x' := by
        rw [hdf.deriv]; exact hdf.const_mul (pStrip P y')
      have hev_x : (fun x => gT P f (x, y')) =ᶠ[𝓝 x'] fun x => pStrip P y' * f (x, y') :=
        Eventually.of_forall fun x => gT_eq_on_strip hP f hy'
      exact (hfd1.congr_of_eventuallyEq hev_x.symm).unique hfd2
    have hsupp_y : ∀ y' ∉ P.E, Gcut ϱ d₀ (a - (x', y')) * F0 (x', y') = 0 := fun y' hy' => by
      obtain ⟨r, hr, hzero⟩ := ϱ.support
      by_cases hdy : d₀ ≤ |a.2 - y'|
      · have hgt : r ≤ |(a.2 - y') / d₀| := le_trans hr.le (by rw [abs_div, abs_of_pos hd₀, le_div_iff₀ hd₀, one_mul]; exact hdy)
        simp [Gcut, hzero _ hgt]
      · push Not at hdy
        have hy'_lt : |y'| < π := by
          have := abs_sub_abs_le_abs_sub y' a.2; rw [abs_sub_comm] at this; linarith
        rw [hF0_strip y' hy'_lt, pStrip_zero_of_not_mem hP (fun h => hy' ⟨h.1.le, h.2.le⟩), zero_mul, mul_zero]
    dsimp only
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp_y]
    refine setIntegral_congr_fun hE_meas fun y' hy' => ?_
    have hy'_lt : |y'| < π := lt_of_le_of_lt hy'.2 hhi
    simp only [Pi.zero_apply, add_zero, sub_zero, div_one]
    rw [hF0_strip y' hy'_lt, pStrip_eq_p_of_mem_E hP hy']
    rfl
  -- 2. Far part: `(∫ y in cell, gT P f (a - y) • farKernel ϱ d₀ y).2 = - ∫_{-π}^π ∫_{P.E} P.p y' * (f a - f (x', y')) * (Kfar(a - (x', y'))).2`:
  have hFar2 : (∫ y in cell, gT P f (a - y) • farKernel ϱ d₀ y).2 =
      -(∫ x' in (-π)..π, ∫ y' in P.E,
        P.p y' * (f a - f (x', y')) * (Kfar ϱ d₀ (a.1 - x', a.2 - y')).2) := by
    obtain ⟨hK_cd, _⟩ := Kfar_contDiff_and_bound ϱ hd₀ hd₀'
    have hi_cell : IntegrableOn (fun y => gT P f (a - y) • farKernel ϱ d₀ y) cell := by
      have hc1 : ContinuousOn (fun y => gT P f (a - y) • Kfar ϱ d₀ y) cell :=
        ((hgSP.continuous.comp (continuous_const.sub continuous_id)).smul hK_cd.continuous).continuousOn
      exact (hc1.congr fun y hy => by rw [Kfar_eq_farKernel_on_cell ϱ hd₀ hd₀' hy]).integrableOn_compact
        Repr.isCompact_cell
    have hsnd := (ContinuousLinearMap.snd ℝ ℝ ℝ).integral_comp_comm hi_cell
    simp only [ContinuousLinearMap.coe_snd', Prod.smul_snd, smul_eq_mul] at hsnd
    rw [← hsnd]
    have hK_eq : ∫ y in cell, gT P f (a - y) * (farKernel ϱ d₀ y).2 =
        ∫ y in cell, gT P f (a - y) * (Kfar ϱ d₀ y).2 :=
      setIntegral_congr_fun Repr.measurableSet_cell fun y hy => by rw [Kfar_eq_farKernel_on_cell ϱ hd₀ hd₀' hy]
    rw [hK_eq]
    have hcont : Continuous (fun y : ℝ × ℝ => gT P f (a - y) * (Kfar ϱ d₀ y).2) :=
      (hgSP.continuous.comp (continuous_const.sub continuous_id)).mul (continuous_snd.comp hK_cd.continuous)
    have hcell_eq : (∫ y in cell, gT P f (a - y) * (Kfar ϱ d₀ y).2) =
        ∫ u in (-π)..π, ∫ v in (-π)..π, gT P f (a.1 - u, a.2 - v) * (Kfar ϱ d₀ (u, v)).2 := by
      have hi : IntegrableOn (fun y : ℝ × ℝ => gT P f (a - y) * (Kfar ϱ d₀ y).2) cell :=
        hcont.continuousOn.integrableOn_compact Repr.isCompact_cell
      rw [show cell = Icc (-π) π ×ˢ Icc (-π) π from rfl, Measure.volume_eq_prod, ← Measure.prod_restrict,
        MeasureTheory.integral_prod _ (by rwa [Measure.prod_restrict])]
      simp_rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hpi_le]
      rfl
    rw [hcell_eq]
    let G : ℝ → ℝ → ℝ := fun x y => gT P f (x, y) * (Kfar ϱ d₀ (a.1 - x, a.2 - y)).2
    have hG_p1 : ∀ x y, G (x + 2 * π) y = G x y := fun x y => by
      dsimp only [G]; rw [(hgSP.per x y).1]
      have h1 : Kfar ϱ d₀ (a.1 - (x + 2 * π), a.2 - y) = Kfar ϱ d₀ (a.1 - x, a.2 - y) := by
        rw [show a.1 - (x + 2 * π) = (a.1 - x) - 2 * π by ring]
        have h := (Kfar_periodic2 ϱ d₀ ((a.1 - x) - 2 * π) (a.2 - y)).1
        rw [sub_add_cancel] at h; exact h.symm
      rw [h1]
    have hG_p2 : ∀ x y, G x (y + 2 * π) = G x y := fun x y => by
      dsimp only [G]; rw [(hgSP.per x y).2]
      have h1 : Kfar ϱ d₀ (a.1 - x, a.2 - (y + 2 * π)) = Kfar ϱ d₀ (a.1 - x, a.2 - y) := by
        rw [show a.2 - (y + 2 * π) = (a.2 - y) - 2 * π by ring]
        have h := (Kfar_periodic2 ϱ d₀ (a.1 - x) ((a.2 - y) - 2 * π)).2
        rw [sub_add_cancel] at h; exact h.symm
      rw [h1]
    have hinner : ∀ u : ℝ, ∫ v in (-π)..π, gT P f (a.1 - u, a.2 - v) * (Kfar ϱ d₀ (u, v)).2 =
        ∫ y' in (-π)..π, G (a.1 - u) y' := fun u => by
      have hrew : (fun v => gT P f (a.1 - u, a.2 - v) * (Kfar ϱ d₀ (u, v)).2) = fun v => G (a.1 - u) (a.2 - v) :=
        funext fun v => by simp only [G, sub_sub_cancel]
      rw [hrew, intervalIntegral.integral_comp_sub_left (G (a.1 - u)) a.2]
      have hsh := (show Function.Periodic (G (a.1 - u)) (2 * π) from hG_p2 (a.1 - u)).intervalIntegral_add_eq (a.2 - π) (-π)
      simpa only [show a.2 - π + 2 * π = a.2 - -π by ring, show -π + 2 * π = π by ring] using hsh
    simp_rw [hinner]
    rw [intervalIntegral.integral_comp_sub_left (fun x' => ∫ y' in (-π)..π, G x' y') a.1]
    have hshx := (show Function.Periodic (fun x' => ∫ y' in (-π)..π, G x' y') (2 * π) from fun x' =>
      intervalIntegral.integral_congr fun y' _ => hG_p1 x' y').intervalIntegral_add_eq (a.1 - π) (-π)
    rw [show a.1 - π + 2 * π = a.1 - -π by ring, show -π + 2 * π = π by ring] at hshx
    rw [hshx]
    have hinner_E : ∀ x' : ℝ, ∫ y' in (-π)..π, G x' y' =
        ∫ y' in P.E, P.p y' * f (x', y') * (Kfar ϱ d₀ (a.1 - x', a.2 - y')).2 := fun x' => by
      rw [intervalIntegral.integral_of_le hpi_le]
      have hsub : P.E ⊆ Ioc (-π) π := fun y' hy' =>
        ⟨by linarith [(abs_le.mp hy'.2).1, hhi], by linarith [(abs_le.mp hy'.2).2, hhi]⟩
      have h1 : ∫ y' in Ioc (-π) π, G x' y' = ∫ y' in P.E, G x' y' := by
        refine MeasureTheory.setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
          (f := G x') measurableSet_Ioc.nullMeasurableSet hsub ?_
        refine Eventually.of_forall fun y' hy' => ?_
        dsimp only [G]; unfold gT
        have hmod : toIocMod Real.two_pi_pos (-π) y' = y' :=
          (toIocMod_eq_self Real.two_pi_pos).2 (by rw [show -π + 2 * π = π by ring]; exact hy'.1)
        rw [hmod, pStrip_zero_of_not_mem hP (fun h => hy'.2 ⟨h.1.le, h.2.le⟩), zero_mul, zero_mul]
      rw [h1]
      refine setIntegral_congr_fun hE_meas fun y' hy' => ?_
      dsimp only [G]
      rw [gT_eq_on_strip hP f (lt_of_le_of_lt hy'.2 hhi), pStrip_eq_p_of_mem_E hP hy']
    simp_rw [hinner_E]
    -- Subtract the zero term `∫ x' in (-π)..π, ∫ y' in P.E, P.p y' * f a * (Kfar (a.1 - x', a.2 - y')).2 = 0`!
    have hzero_const : ∫ x' in (-π)..π, ∫ y' in P.E,
        P.p y' * f a * (Kfar ϱ d₀ (a.1 - x', a.2 - y')).2 = 0 := by
      have hcongr_p : (∫ x' in (-π)..π, ∫ y' in P.E, P.p y' * f a * (Kfar ϱ d₀ (a.1 - x', a.2 - y')).2) =
          ∫ x' in (-π)..π, ∫ y' in P.E, pStrip P y' * f a * (Kfar ϱ d₀ (a.1 - x', a.2 - y')).2 :=
        intervalIntegral.integral_congr fun x' _ => setIntegral_congr_fun hE_meas fun y' hy' => by rw [pStrip_eq_p_of_mem_E hP hy']
      rw [hcongr_p, intervalIntegral.integral_of_le hpi_le]
      have hcont_c : Continuous (fun w : ℝ × ℝ => pStrip P w.2 * f a * (Kfar ϱ d₀ (a.1 - w.1, a.2 - w.2)).2) :=
        ((hp_cd.continuous.comp continuous_snd).mul continuous_const).mul
          ((continuous_snd.comp hK_cd.continuous).comp ((continuous_const.sub continuous_fst).prodMk (continuous_const.sub continuous_snd)))
      have hi : Integrable (fun w : ℝ × ℝ => pStrip P w.2 * f a * (Kfar ϱ d₀ (a.1 - w.1, a.2 - w.2)).2)
          ((volume.restrict (Ioc (-π) π)).prod (volume.restrict P.E)) := by
        have hi_c : IntegrableOn (fun w : ℝ × ℝ => pStrip P w.2 * f a * (Kfar ϱ d₀ (a.1 - w.1, a.2 - w.2)).2)
            (Icc (-π) π ×ˢ P.E) volume :=
          hcont_c.continuousOn.integrableOn_compact ((isCompact_Icc (a := -π) (b := π)).prod hE_comp)
        have hi' := hi_c.mono_set (Set.prod_mono Ioc_subset_Icc_self Subset.rfl)
        unfold IntegrableOn at hi'
        rwa [Measure.volume_eq_prod, ← Measure.prod_restrict] at hi'
      rw [← MeasureTheory.integral_prod _ hi, MeasureTheory.integral_prod_symm _ hi]
      refine setIntegral_eq_zero_of_forall_eq_zero fun y' _ => ?_
      dsimp only
      rw [← intervalIntegral.integral_of_le hpi_le, intervalIntegral.integral_const_mul]
      have hKx0 : ∫ x' in (-π)..π, (Kfar ϱ d₀ (a.1 - x', a.2 - y')).2 = 0 := by
        rw [intervalIntegral.integral_comp_sub_left (fun u => (Kfar ϱ d₀ (u, a.2 - y')).2) a.1]
        have hsh := (show Function.Periodic (fun u => (Kfar ϱ d₀ (u, a.2 - y')).2) (2 * π) from fun u =>
          congrArg Prod.snd (Kfar_periodic2 ϱ d₀ u (a.2 - y')).1).intervalIntegral_add_eq (a.1 - π) (-π)
        rw [show a.1 - π + 2 * π = a.1 - -π by ring, show -π + 2 * π = π by ring] at hsh
        rw [hsh]
        have hneg := intervalIntegral.integral_comp_neg (fun u => (Kfar ϱ d₀ (u, a.2 - y')).2) (a := -π) (b := π)
        simp only [neg_neg] at hneg
        have hodd : ∀ u : ℝ, (Kfar ϱ d₀ (-u, a.2 - y')).2 = -(Kfar ϱ d₀ (u, a.2 - y')).2 := fun u =>
          congrArg Prod.snd (Kfar_refl_fst ϱ hd₀ hd₀' u (a.2 - y'))
        simp_rw [hodd, intervalIntegral.integral_neg] at hneg
        linarith
      rw [hKx0, mul_zero]
    have hc_outer : ∀ (H : ℝ × ℝ → ℝ), Continuous H →
        IntervalIntegrable (fun x' => ∫ y' in P.E, H (x', y')) volume (-π) π := fun H hH => by
      obtain ⟨MH, hMH⟩ := (isCompact_Icc (a := -π) (b := π) |>.prod hE_comp).exists_bound_of_continuousOn hH.continuousOn
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hpi_le]
      intro x hx
      refine continuousWithinAt_of_dominated (bound := fun _ => max MH 0) ?_ ?_
        (integrableOn_const hE_comp.measure_lt_top.ne) ?_
      · exact Eventually.of_forall fun x' => (hH.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      · filter_upwards [self_mem_nhdsWithin] with x' hx'
        exact (ae_restrict_iff' hE_meas).2 (Eventually.of_forall fun y' hy' => (hMH (x', y') ⟨hx', hy'⟩).trans (le_max_left _ _))
      · exact Eventually.of_forall fun y' => (hH.comp (continuous_id.prodMk continuous_const)).continuousAt.continuousWithinAt
    have h1_eq : (∫ x' in (-π)..π, ∫ y' in P.E, P.p y' * f (x', y') * (Kfar ϱ d₀ (a.1 - x', a.2 - y')).2) =
        ∫ x' in (-π)..π, ∫ y' in P.E, pStrip P y' * f (x', y') * (Kfar ϱ d₀ (a.1 - x', a.2 - y')).2 :=
      intervalIntegral.integral_congr fun x' _ => setIntegral_congr_fun hE_meas fun y' hy' => by rw [pStrip_eq_p_of_mem_E hP hy']
    have h2_eq : (∫ x' in (-π)..π, ∫ y' in P.E, P.p y' * f a * (Kfar ϱ d₀ (a.1 - x', a.2 - y')).2) =
        ∫ x' in (-π)..π, ∫ y' in P.E, pStrip P y' * f a * (Kfar ϱ d₀ (a.1 - x', a.2 - y')).2 :=
      intervalIntegral.integral_congr fun x' _ => setIntegral_congr_fun hE_meas fun y' hy' => by rw [pStrip_eq_p_of_mem_E hP hy']
    have hH1 : Continuous (fun w : ℝ × ℝ => pStrip P w.2 * f w * (Kfar ϱ d₀ (a.1 - w.1, a.2 - w.2)).2) :=
      ((hp_cd.continuous.comp continuous_snd).mul hf.continuous).mul
        ((continuous_snd.comp hK_cd.continuous).comp ((continuous_const.sub continuous_fst).prodMk (continuous_const.sub continuous_snd)))
    have hH2 : Continuous (fun w : ℝ × ℝ => pStrip P w.2 * f a * (Kfar ϱ d₀ (a.1 - w.1, a.2 - w.2)).2) :=
      ((hp_cd.continuous.comp continuous_snd).mul continuous_const).mul
        ((continuous_snd.comp hK_cd.continuous).comp ((continuous_const.sub continuous_fst).prodMk (continuous_const.sub continuous_snd)))
    have hsub : (∫ x' in (-π)..π, ∫ y' in P.E, pStrip P y' * f a * (Kfar ϱ d₀ (a.1 - x', a.2 - y')).2) -
        (∫ x' in (-π)..π, ∫ y' in P.E, pStrip P y' * f (x', y') * (Kfar ϱ d₀ (a.1 - x', a.2 - y')).2) =
        ∫ x' in (-π)..π, ∫ y' in P.E, P.p y' * (f a - f (x', y')) * (Kfar ϱ d₀ (a.1 - x', a.2 - y')).2 := by
      rw [← intervalIntegral.integral_sub (hc_outer _ hH2) (hc_outer _ hH1)]
      refine intervalIntegral.integral_congr fun x' _ => ?_
      have hi2 : IntegrableOn (fun y' => pStrip P y' * f a * (Kfar ϱ d₀ (a.1 - x', a.2 - y')).2) P.E :=
        (hH2.comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact hE_comp
      have hi1 : IntegrableOn (fun y' => pStrip P y' * f (x', y') * (Kfar ϱ d₀ (a.1 - x', a.2 - y')).2) P.E :=
        (hH1.comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact hE_comp
      rw [← MeasureTheory.integral_sub hi2 hi1]
      refine setIntegral_congr_fun hE_meas fun y' hy' => by rw [pStrip_eq_p_of_mem_E hP hy']; ring
    rw [h2_eq] at hzero_const
    rw [h1_eq]; linarith [hzero_const, hsub]
  dsimp only [u]
  rw [Prod.snd_add, hKd2, hFar2]
  unfold flatT0; ring

/-- Helper: `N2 h = ∫ x in (-π)..π, ∫ y in (-π)..π, h (x, y) ^ 2` for any `SP h`. -/
private lemma N2_eq_interval_pi {h : ℝ × ℝ → ℝ} (hh : SP h) :
    N2 h = ∫ x in (-π)..π, ∫ y in (-π)..π, h (x, y) ^ 2 := by
  have hpi_le : -π ≤ π := by linarith [pi_pos]
  have h2pi_le : (0 : ℝ) ≤ 2 * π := by linarith [pi_pos]
  unfold N2
  have hi : IntegrableOn (fun z : ℝ × ℝ => h z ^ 2) Q :=
    (hh.continuous.pow 2).continuousOn.integrableOn_compact isCompact_Q
  rw [show Q = Icc 0 (2 * π) ×ˢ Icc 0 (2 * π) from rfl, Measure.volume_eq_prod, ← Measure.prod_restrict,
    MeasureTheory.integral_prod _ (by rwa [Measure.prod_restrict])]
  simp_rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le h2pi_le]
  have hinner : ∀ x : ℝ, ∫ y in (0 : ℝ)..2 * π, h (x, y) ^ 2 = ∫ y in (-π)..π, h (x, y) ^ 2 := fun x => by
    have hper_y : Function.Periodic (fun y => h (x, y) ^ 2) (2 * π) := fun y => by
      dsimp only; rw [(hh.per x y).2]
    have h1 := hper_y.intervalIntegral_add_eq 0 (-π)
    simpa only [zero_add, show -π + 2 * π = π by ring] using h1
  simp_rw [hinner]
  have hper_x : Function.Periodic (fun x => ∫ y in (-π)..π, h (x, y) ^ 2) (2 * π) := fun x =>
    intervalIntegral.integral_congr fun y _ => by rw [(hh.per x y).1]
  have h2 := hper_x.intervalIntegral_add_eq 0 (-π)
  simpa only [zero_add, show -π + 2 * π = π by ring] using h2

/-- Helper: norm of Fourier multiplier `kw (replicate i true ++ replicate j false) k`. -/
private lemma norm_kw_replicate (i j : ℕ) (k : ℤ × ℤ) :
    ‖kw (List.replicate i true ++ List.replicate j false) k‖ =
      |(k.1 : ℝ)| ^ i * |(k.2 : ℝ)| ^ j := by
  unfold kw
  rw [List.map_append, List.prod_append, norm_mul]
  have hrep : ∀ (n : ℕ) (b : Bool),
      ‖(List.map (fun b' => Complex.I * (kd b' k : ℂ)) (List.replicate n b)).prod‖ =
        |(kd b k : ℝ)| ^ n := fun n b => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.replicate_succ, List.map_cons, List.prod_cons, norm_mul, ih,
        norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast, pow_succ']
  rw [hrep i true, hrep j false]; rfl

/-- Helper: `pdw w` agrees pointwise on an open set where two smooth functions agree. -/
private lemma pdw_eq_on_isOpen {U : Set (ℝ × ℝ)} (hU : IsOpen U) {f g : ℝ × ℝ → ℝ}
    (heq : ∀ z ∈ U, f z = g z) : ∀ (w : List Bool) (z : ℝ × ℝ), z ∈ U → pdw w f z = pdw w g z
  | [], z, hz => heq z hz
  | b :: w, z, hz => by
    rw [pdw_cons, pdw_cons]
    have hev : pdw w f =ᶠ[𝓝 z] pdw w g := by
      filter_upwards [hU.mem_nhds hz] with q hq; exact pdw_eq_on_isOpen hU heq w q hq
    unfold pd
    rw [hev.fderiv_eq]

/-- **Exact 2D Fourier triangular `L²` bound for `flatT0` (`sqg.tex` §11 vertical recovery)**:
For any `ContDiff ℝ ∞ f` with `PerX 1 f` and any `i, j : ℕ`:
- If `1 ≤ j`:
  `∫_{-π}^π ∫_{P.E} (∂_x^i ∂_y^j (flatT0 f))² ≤ ∫_{-π}^π ∫_{P.E} (∂_x^{i+1} ∂_y^{j-1} (pStrip P * f))²`
- If `j = 0`:
  `∫_{-π}^π ∫_{P.E} (∂_x^i (flatT0 f))² ≤ ∫_{-π}^π ∫_{P.E} (∂_x^i (pStrip P * f))²`
with **EXACT CONSTANT `1`** (completely uniform in `P` and `μ`)! -/
theorem flatT0_triangular_L2 (ϱ : GevreyBump) {d₀ : ℝ} (hd₀ : 0 < d₀) (hd₀' : d₀ < 1 / 4)
    {P : Profile} (hP : P.IsTorus) (hd₀_hi : d₀ ≤ (π - P.hi) / 4)
    {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hper : PerX 1 f) (i j : ℕ) :
    (1 ≤ j →
      ∫ x in (-π)..π, ∫ y in P.E,
        (pdw (List.replicate i true ++ List.replicate j false) (flatT0 ϱ d₀ P f) (x, y)) ^ 2 ≤
      ∫ x in (-π)..π, ∫ y in P.E,
        (pdw (List.replicate (i + 1) true ++ List.replicate (j - 1) false)
          (fun q => pStrip P q.2 * f q) (x, y)) ^ 2) ∧
    (j = 0 →
      ∫ x in (-π)..π, ∫ y in P.E,
        (pdw (List.replicate i true) (flatT0 ϱ d₀ P f) (x, y)) ^ 2 ≤
      ∫ x in (-π)..π, ∫ y in P.E,
        (pdw (List.replicate i true) (fun q => pStrip P q.2 * f q) (x, y)) ^ 2) := by
  have hlo : 0 < P.lo := hP.lo_pos
  have hhi : P.hi < π := hP.hi_lt_pi
  have hpi_le : -π ≤ π := by linarith [pi_pos]
  have hE_meas : MeasurableSet P.E := measurableSet_Icc.preimage measurable_abs
  have hgSP : SP (gT P f) := gT_SP hP hf hper
  obtain ⟨u, hu_vel, hu_eq⟩ := flatT0_eq_vel2_of_smooth ϱ hd₀ hd₀' hP hd₀_hi hf hper
  have hu2_SP : SP (fun z => (u z).2) :=
    ⟨contDiff_snd.comp (hu_vel.contDiff hgSP), hu_vel.2.1.comp Prod.snd⟩
  let U : Set (ℝ × ℝ) := {z : ℝ × ℝ | |z.2| < π - d₀}
  have hU_open : IsOpen U := isOpen_lt (continuous_abs.comp continuous_snd) continuous_const
  have hE_in_U : ∀ x y : ℝ, y ∈ P.E → (x, y) ∈ U := fun _ y hy => by
    change |y| < π - d₀; linarith [hy.2, hd₀_hi, hhi]
  have hE_sub : P.E ⊆ Ioc (-π) π := fun y hy =>
    ⟨by linarith [(abs_le.1 hy.2).1, hhi], by linarith [(abs_le.1 hy.2).2, hhi]⟩
  -- For any word `w`, `∫_{-π}^π ∫_{P.E} (pdw w (flatT0 f))² ≤ N2 (pdw w u.2)`:
  have hLHS_le : ∀ w : List Bool,
      ∫ x in (-π)..π, ∫ y in P.E, (pdw w (flatT0 ϱ d₀ P f) (x, y)) ^ 2 ≤
        N2 (pdw w (fun z => (u z).2)) := fun w => by
    rw [N2_eq_interval_pi (hu2_SP.pdw w)]
    refine intervalIntegral.integral_mono_on hpi_le ?_ ?_ fun x _ => ?_
    · have hc : Continuous (fun q : ℝ × ℝ => (pdw w (fun z => (u z).2) q) ^ 2) :=
        ((hu2_SP.pdw w).continuous).pow 2
      have heq_f : ∀ x : ℝ, (∫ y in P.E, (pdw w (flatT0 ϱ d₀ P f) (x, y)) ^ 2) =
          ∫ y in P.E, (pdw w (fun z => (u z).2) (x, y)) ^ 2 := fun x =>
        setIntegral_congr_fun hE_meas fun y hy => by
          rw [pdw_eq_on_isOpen hU_open (fun z hz => (hu_eq z hz).symm) w (x, y) (hE_in_U x y hy)]
      simp_rw [heq_f]
      have hE_comp : IsCompact P.E := by rw [WaveCosine.profile_E_eq_union hlo]; exact isCompact_Icc.union isCompact_Icc
      obtain ⟨M, hM⟩ := (isCompact_Icc (a := -π) (b := π) |>.prod hE_comp).exists_bound_of_continuousOn hc.continuousOn
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hpi_le]
      intro x hx
      refine continuousWithinAt_of_dominated (bound := fun _ => max M 0) ?_ ?_
        (integrableOn_const hE_comp.measure_lt_top.ne) ?_
      · exact Eventually.of_forall fun x' => (hc.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      · filter_upwards [self_mem_nhdsWithin] with x' hx'
        exact (ae_restrict_iff' hE_meas).2 (Eventually.of_forall fun y' hy' => (hM (x', y') ⟨hx', hy'⟩).trans (le_max_left _ _))
      · exact Eventually.of_forall fun y' => (hc.comp (continuous_id.prodMk continuous_const)).continuousAt.continuousWithinAt
    · have hc : Continuous (fun q : ℝ × ℝ => (pdw w (fun z => (u z).2) q) ^ 2) :=
        ((hu2_SP.pdw w).continuous).pow 2
      obtain ⟨M, hM⟩ := (isCompact_Icc (a := -π) (b := π) |>.prod (isCompact_Icc (a := -π) (b := π))).exists_bound_of_continuousOn hc.continuousOn
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hpi_le]
      intro x hx
      have hrew : ∀ x' : ℝ, (∫ y in (-π)..π, (pdw w (fun z => (u z).2) (x', y)) ^ 2) =
          ∫ y in Ioc (-π) π, (pdw w (fun z => (u z).2) (x', y)) ^ 2 := fun x' => intervalIntegral.integral_of_le hpi_le
      simp_rw [hrew]
      refine continuousWithinAt_of_dominated (bound := fun _ => max M 0) ?_ ?_
        (integrableOn_const measure_Ioc_lt_top.ne) ?_
      · exact Eventually.of_forall fun x' => (hc.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      · filter_upwards [self_mem_nhdsWithin] with x' hx'
        exact (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun y' hy' =>
          (hM (x', y') ⟨hx', Ioc_subset_Icc_self hy'⟩).trans (le_max_left _ _))
      · exact Eventually.of_forall fun y' => (hc.comp (continuous_id.prodMk continuous_const)).continuousAt.continuousWithinAt
    · have heq_y : ∫ y in P.E, (pdw w (flatT0 ϱ d₀ P f) (x, y)) ^ 2 =
          ∫ y in P.E, (pdw w (fun z => (u z).2) (x, y)) ^ 2 :=
        setIntegral_congr_fun hE_meas fun y hy => by
          rw [pdw_eq_on_isOpen hU_open (fun z hz => (hu_eq z hz).symm) w (x, y) (hE_in_U x y hy)]
      rw [heq_y, intervalIntegral.integral_of_le hpi_le]
      exact MeasureTheory.setIntegral_mono_set
        ((((hu2_SP.pdw w).continuous.pow 2).comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact
          isCompact_Icc |>.mono_set Ioc_subset_Icc_self)
        (Eventually.of_forall fun _ => sq_nonneg _)
        (MeasureTheory.ae_subset.2 (by rw [Set.sdiff_eq_empty.2 hE_sub, measure_empty]))
  -- For any word `w`, `N2 (pdw w (gT P f)) = ∫_{-π}^π ∫_{P.E} (pdw w (pStrip P * f))²`:
  have hRHS_eq : ∀ w : List Bool,
      N2 (pdw w (gT P f)) =
        ∫ x in (-π)..π, ∫ y in P.E, (pdw w (fun q => pStrip P q.2 * f q) (x, y)) ^ 2 := fun w => by
    rw [N2_eq_interval_pi (hgSP.pdw w)]
    refine intervalIntegral.integral_congr fun x _ => ?_
    rw [intervalIntegral.integral_of_le hpi_le]
    have hV_open : IsOpen {z : ℝ × ℝ | |z.2| < π} := isOpen_lt (continuous_abs.comp continuous_snd) continuous_const
    have hzero_out : ∀ y ∈ Ioc (-π) π \ P.E, pdw w (gT P f) (x, y) = 0 := fun y ⟨hy1, hy2⟩ => by
      have hopen_out : IsOpen {z : ℝ × ℝ | |z.2| < P.lo ∨ (P.hi < |z.2| ∧ |z.2| < π)} :=
        (isOpen_lt (continuous_abs.comp continuous_snd) continuous_const).union
          ((isOpen_lt continuous_const (continuous_abs.comp continuous_snd)).inter
            (isOpen_lt (continuous_abs.comp continuous_snd) continuous_const))
      by_cases hy_pi : y = π
      · -- Near `y = π`, `gT P f = 0` on `{z | |z.2 - π| < (π - P.hi)/2}`!
        have hopen_pi : IsOpen {z : ℝ × ℝ | |z.2 - π| < (π - P.hi) / 2} :=
          isOpen_lt (continuous_abs.comp (continuous_snd.sub continuous_const)) continuous_const
        have hzero_pi : ∀ z ∈ {z : ℝ × ℝ | |z.2 - π| < (π - P.hi) / 2}, gT P f z = (fun _ => 0) z := fun z hz => by
          unfold gT
          set Y := toIocMod Real.two_pi_pos (-π) z.2
          have hY_big : P.hi < |Y| := by
            have hz' : |z.2 - π| < (π - P.hi) / 2 := hz
            have ⟨a1, a2⟩ := abs_lt.1 hz'
            by_cases hz_le : z.2 ≤ π
            · have hY_eq : Y = z.2 := (toIocMod_eq_self Real.two_pi_pos).2 (by
                rw [show -π + 2 * π = π by ring]; exact ⟨by linarith [hlo, hP.lo_lt_hi, hhi, pi_pos], hz_le⟩)
              rw [hY_eq, abs_of_pos (by linarith [hlo, hP.lo_lt_hi])]; linarith
            · push Not at hz_le
              have hY_eq : Y = z.2 - 2 * π := by
                dsimp only [Y]
                have h1 := toIocMod_add_right Real.two_pi_pos (-π) (z.2 - 2 * π)
                rw [sub_add_cancel] at h1; rw [h1]
                exact (toIocMod_eq_self Real.two_pi_pos).2 (by
                  rw [show -π + 2 * π = π by ring]; exact ⟨by linarith [hlo, hP.lo_lt_hi, hhi, pi_pos], by linarith [hlo, hP.lo_lt_hi, hhi, pi_pos]⟩)
              rw [hY_eq, abs_of_nonpos (by linarith [hlo, hP.lo_lt_hi, hhi, pi_pos])]; linarith
          rw [pStrip_zero_of_not_mem hP (fun h => not_lt.2 h.2.le hY_big), zero_mul]
        have h1 := pdw_eq_on_isOpen hopen_pi hzero_pi w (x, y) (by simp [hy_pi, show 0 < (π - P.hi) / 2 by linarith])
        rw [h1]
        have hpdw0 : ∀ v : List Bool, ∀ z : ℝ × ℝ, pdw v (fun _ => (0 : ℝ)) z = 0 := fun v => by
          induction v with
          | nil => intro _; rfl
          | cons b v ih => intro z; rw [pdw_cons]; simp [pd, show pdw v (fun _ => 0) = fun _ => 0 from funext ih]
        exact hpdw0 w (x, y)
      · have hy_abs : |y| < π := abs_lt.2 ⟨hy1.1, lt_of_le_of_ne hy1.2 hy_pi⟩
        have hy_out : |y| < P.lo ∨ (P.hi < |y| ∧ |y| < π) := by
          simp only [Profile.E, mem_ofPred_eq, not_and_or, not_le] at hy2
          exact hy2.imp id fun h => ⟨h, hy_abs⟩
        have hzero_on : ∀ z ∈ {z : ℝ × ℝ | |z.2| < P.lo ∨ (P.hi < |z.2| ∧ |z.2| < π)},
            gT P f z = (fun _ => 0) z := fun z hz => by
          have hz_lt : |z.2| < π := hz.elim (fun h => h.trans (hP.lo_lt_hi.trans hhi)) (fun h => h.2)
          rw [gT_eq_on_strip hP f hz_lt, pStrip_zero_of_not_mem hP (fun h => hz.elim (fun h1 => not_lt.2 h.1.le h1)
            (fun h2 => not_lt.2 h.2.le h2.1)), zero_mul]
        have h1 := pdw_eq_on_isOpen hopen_out hzero_on w (x, y) hy_out
        rw [h1]
        have hpdw0 : ∀ v : List Bool, ∀ z : ℝ × ℝ, pdw v (fun _ => (0 : ℝ)) z = 0 := fun v => by
          induction v with
          | nil => intro _; rfl
          | cons b v ih => intro z; rw [pdw_cons]; simp [pd, show pdw v (fun _ => 0) = fun _ => 0 from funext ih]
        exact hpdw0 w (x, y)
    have h1 := MeasureTheory.setIntegral_eq_of_subset_of_ae_sdiff_eq_zero (μ := volume)
      (f := fun y => (pdw w (gT P f) (x, y)) ^ 2) measurableSet_Ioc.nullMeasurableSet hE_sub
      (Eventually.of_forall fun y hy => by rw [hzero_out y hy, zero_pow two_ne_zero])
    rw [h1]
    exact setIntegral_congr_fun hE_meas fun y hy => by
      rw [pdw_eq_on_isOpen hV_open (fun z hz => gT_eq_on_strip hP f hz) w (x, y) (lt_of_le_of_lt hy.2 hhi)]
  constructor
  · intro hj
    let w₁ : List Bool := List.replicate i true ++ List.replicate j false
    let w₂ : List Bool := List.replicate (i + 1) true ++ List.replicate (j - 1) false
    refine (hLHS_le w₁).trans ((N2_le_of_fourierCoeff_le (hu2_SP.pdw w₁) (hgSP.pdw w₂) fun k => ?_).trans (hRHS_eq w₂).le)
    rw [fourierCoeff_pdw hu2_SP w₁ k, fourierCoeff_pdw hgSP w₂ k, norm_mul, norm_mul,
      norm_kw_replicate i j k, norm_kw_replicate (i + 1) (j - 1) k]
    by_cases hk : k = 0
    · subst hk; rw [hu_vel.2.2.2.1, norm_zero, mul_zero]; positivity
    · rw [(hu_vel.2.2.2.2 k hk).2, norm_mul, norm_div, norm_mul, Complex.norm_I, one_mul,
        Complex.norm_intCast, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      have hrat : |(k.2 : ℝ)| / √((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) ≤ 1 :=
        div_le_one_of_le₀ (Real.abs_le_sqrt (by nlinarith [sq_nonneg (k.1 : ℝ)])) (Real.sqrt_nonneg _)
      have hpow : |(k.1 : ℝ)| ^ i * |(k.2 : ℝ)| ^ j * (|(k.1 : ℝ)| / √((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2)) =
          (|(k.1 : ℝ)| ^ (i + 1) * |(k.2 : ℝ)| ^ (j - 1)) * (|(k.2 : ℝ)| / √((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2)) := by
        obtain ⟨j', rfl⟩ := Nat.exists_eq_add_of_le' hj
        simp only [Nat.add_sub_cancel, pow_succ]; ring
      rw [← mul_assoc, hpow]
      calc (|(k.1 : ℝ)| ^ (i + 1) * |(k.2 : ℝ)| ^ (j - 1)) * (|(k.2 : ℝ)| / √((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2)) *
            ‖fourierCoeff (fun z => (gT P f z : ℂ)) k‖
          ≤ (|(k.1 : ℝ)| ^ (i + 1) * |(k.2 : ℝ)| ^ (j - 1)) * 1 *
            ‖fourierCoeff (fun z => (gT P f z : ℂ)) k‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrat (by positivity)) (norm_nonneg _)
        _ = |(k.1 : ℝ)| ^ (i + 1) * |(k.2 : ℝ)| ^ (j - 1) * ‖fourierCoeff (fun z => (gT P f z : ℂ)) k‖ := by ring
  · rintro rfl
    let w : List Bool := List.replicate i true
    refine (hLHS_le w).trans ((N2_le_of_fourierCoeff_le (hu2_SP.pdw w) (hgSP.pdw w) fun k => ?_).trans (hRHS_eq w).le)
    rw [fourierCoeff_pdw hu2_SP w k, fourierCoeff_pdw hgSP w k, norm_mul, norm_mul]
    exact mul_le_mul_of_nonneg_left (hu_vel.norm_fourierCoeff_snd_le k) (norm_nonneg _)

end SQG.NonlinClose2
