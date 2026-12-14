/-
Operator layer for Proposition `p:earlylow` (`sqg.tex` §§9.1–9.3, lines 1631–1690):
1. Boxcar `C¹` mollification `exists_smooth_B_approx` for Lipschitz monotone `B` satisfying
   `-B_s ≍ η B` in integrated form (`Coeffs.OK.B_decr`), allowing every smooth energy/ODE
   theorem in `Crossing`/`AdiabaticODE`/`WeightAlign`/`SpectralDeriv` to apply directly
   before transferring back to general Lipschitz `B` via `CompactGluing`.
2. Concrete Hilbert space `L2Eplus lo hi := Lp ℝ 2 ((2 : ENNReal) • volume.restrict (Icc lo hi))`
   whose inner product is definitionally `S.ip e f = 2 * ∫ y in lo..hi, e y * f y`, together
   with bounded self-adjoint CLMs `opDCLM`, `opKCLM`, `opMultY`, `opGevDerivK`, `opGodDerivK`,
   their exact operator derivatives in `(κ, B)`, and `(e:decreasing)` (`sqg.tex` l.1631–1636).
3. Strict positivity of `opGevDerivK` via `GkerPos` Gaussian factorization + Stone–Weierstrass
   on exponentials, and the full `(e:transverse)` bounds (`sqg.tex` l.1639–1648): `κ ≤ K₀`,
   `𝔟 ≍ ℓ_κ`, `𝒦 / 𝔟 ≍ id`, and uniform `-Δ_s ≥ c_tr * η` on `|Δ| ≤ δ₀`.
-/
import Sqg.Strip.Passage.GkerTriangular
import Sqg.Strip.Passage.GkerReg
import Sqg.Strip.Passage.LowFreqFourier
import Sqg.Strip.Passage.SpectralDeriv
import Sqg.Strip.Passage.Crossing
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.MeasureTheory.Function.ContinuousMapDense

open Real Set MeasureTheory Filter
open scoped ContDiff Topology RealInnerProductSpace ENNReal

noncomputable section

namespace SQG.PassageAux

/-! ### Part 1: Boxcar `C¹` mollification for Lipschitz monotone `B` -/

/-- Given continuous positive `B, eta` on `[s0, 0]` (`s0 < 0`) satisfying the integrated
monotonicity `cr * ∫_{s₁}^{s₂} eta * B ≤ B(s₁) - B(s₂) ≤ Cr * ∫_{s₁}^{s₂} eta * B`
and `cr * b_lo(s) ≤ B(s) ≤ Cr * b_lo(s)`, for every `δ > 0` there exists a `C¹` approximation
`B_s` on `[s0, 0]` within uniform distance `δ` of `B` whose exact derivative `B_s'` is
continuous and satisfies `(cr / 2) * eta * B_s ≤ -B_s' ≤ (2 * Cr) * eta * B_s`. -/
theorem exists_smooth_B_approx {s0 cr Cr : ℝ} (hs0 : s0 < 0) (hcr : 0 < cr) (hcrCr : cr ≤ Cr)
    {B eta : ℝ → ℝ} (hB_cont : ContinuousOn B (Icc s0 0))
    (heta_cont : ContinuousOn eta (Icc s0 0))
    (hB_pos : ∀ s ∈ Icc s0 0, 0 < B s) (heta_pos : ∀ s ∈ Icc s0 0, 0 < eta s)
    (hB_decr : ∀ s₁ s₂, s0 ≤ s₁ → s₁ ≤ s₂ → s₂ ≤ 0 →
      cr * (∫ s in s₁..s₂, eta s * B s) ≤ B s₁ - B s₂ ∧
      B s₁ - B s₂ ≤ Cr * (∫ s in s₁..s₂, eta s * B s))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (B_s B_s' : ℝ → ℝ),
      ContinuousOn B_s' (Icc s0 0) ∧
      (∀ s ∈ Icc s0 0, HasDerivAt B_s (B_s' s) s) ∧
      (∀ s ∈ Icc s0 0, |B_s s - B s| ≤ δ) ∧
      (∀ s ∈ Icc s0 0, (1 / 2 : ℝ) * B s ≤ B_s s ∧ B_s s ≤ 2 * B s) ∧
      (∀ s ∈ Icc s0 0, (cr / 2) * eta s * B_s s ≤ -B_s' s ∧
        -B_s' s ≤ (2 * Cr) * eta s * B_s s) := by
  have hCr : 0 < Cr := lt_of_lt_of_le hcr hcrCr
  -- Positive lower bounds for `B` and `eta * B` on compact `[s0, 0]`
  have hne : (Icc s0 0).Nonempty := ⟨0, hs0.le, le_rfl⟩
  obtain ⟨sB, hsB_mem, hsB_min⟩ := isCompact_Icc.exists_isMinOn hne hB_cont
  set mB : ℝ := B sB
  have hmB : 0 < mB := hB_pos sB hsB_mem
  have hB_ge_mB : ∀ s ∈ Icc s0 0, mB ≤ B s := fun s hs => hsB_min hs
  have hP_cont : ContinuousOn (fun s => eta s * B s) (Icc s0 0) := heta_cont.mul hB_cont
  obtain ⟨sP, hsP_mem, hsP_min⟩ := isCompact_Icc.exists_isMinOn hne hP_cont
  set mP : ℝ := eta sP * B sP
  have hmP : 0 < mP := mul_pos (heta_pos sP hsP_mem) (hB_pos sP hsP_mem)
  have hP_ge_mP : ∀ s ∈ Icc s0 0, mP ≤ eta s * B s := fun s hs => hsP_min hs
  -- Continuous clamping `cl : ℝ → ℝ` onto `[s0, 0]`
  let cl : ℝ → ℝ := fun s => max s0 (min 0 s)
  have hcl_mem : ∀ s : ℝ, cl s ∈ Icc s0 0 := fun s =>
    ⟨le_max_left _ _, max_le hs0.le (min_le_left _ _)⟩
  have hcl_eq : ∀ s ∈ Icc s0 0, cl s = s := fun s hs => by
    dsimp [cl]; rw [min_eq_right hs.2, max_eq_right hs.1]
  have hcl_cont : Continuous cl := continuous_const.max (continuous_const.min continuous_id)
  -- Define `P_ext(s) = eta(cl s) * B(cl s)` and `B_ext(s)` by linear extrapolation outside `[s0, 0]`
  let P_ext : ℝ → ℝ := fun s => eta (cl s) * B (cl s)
  let mL : ℝ := cr * (eta s0 * B s0)
  let mR : ℝ := cr * (eta 0 * B 0)
  let B_ext : ℝ → ℝ := fun s =>
    if s < s0 then B s0 - mL * (s - s0)
    else if 0 < s then B 0 - mR * s
    else B s
  have hB_ext_eq : ∀ s ∈ Icc s0 0, B_ext s = B s := fun s hs => by
    dsimp [B_ext]
    rw [ite_eq_right_iff.2 fun h => (not_lt.2 hs.1 h).elim,
      ite_eq_right_iff.2 fun h => (not_lt.2 hs.2 h).elim]
  have hB_ext_cont : Continuous B_ext := by
    have h1 : ContinuousOn B_ext (Iic s0) := by
      have hc : ContinuousOn (fun s => B s0 - mL * (s - s0)) (Iic s0) := (by fun_prop : Continuous _).continuousOn
      refine hc.congr fun s hs => ?_
      rcases lt_or_eq_of_le (mem_Iic.1 hs) with hlt | hEq
      · dsimp [B_ext]; rw [ite_eq_left_iff.2 fun h => (h hlt).elim]
      · rw [hEq, hB_ext_eq s0 ⟨le_rfl, hs0.le⟩]; ring
    have h2 : ContinuousOn B_ext (Icc s0 0) := hB_cont.congr fun s hs => hB_ext_eq s hs
    have h3 : ContinuousOn B_ext (Ici 0) := by
      have hc : ContinuousOn (fun s => B 0 - mR * s) (Ici 0) := (by fun_prop : Continuous _).continuousOn
      refine hc.congr fun s hs => ?_
      rcases lt_or_eq_of_le (mem_Ici.1 hs) with hgt | rfl
      · dsimp [B_ext]
        rw [ite_eq_right_iff.2 fun h => by linarith, ite_eq_left_iff.2 fun h => (h hgt).elim]
      · rw [hB_ext_eq 0 ⟨hs0.le, le_rfl⟩]; ring
    have h12 : ContinuousOn B_ext (Iic 0) := by
      have hun : (Iic (0 : ℝ) : Set ℝ) = Iic s0 ∪ Icc s0 0 := by
        ext s; simp only [mem_Iic, mem_union, mem_Icc]
        constructor
        · intro h
          rcases le_or_gt s s0 with h1 | h1
          · exact Or.inl h1
          · exact Or.inr ⟨h1.le, h⟩
        · rintro (h | ⟨_, h⟩)
          · exact h.trans hs0.le
          · exact h
      rw [hun]; exact h1.union_of_isClosed h2 isClosed_Iic isClosed_Icc
    have hun2 : (univ : Set ℝ) = Iic 0 ∪ Ici 0 := by
      ext s; simp only [mem_univ, mem_union, mem_Iic, mem_Ici, true_iff]; exact le_total s 0
    rw [← continuousOn_univ, hun2]
    exact h12.union_of_isClosed h3 isClosed_Iic isClosed_Ici
  have hP_ext_cont : Continuous P_ext :=
    hP_cont.comp_continuous hcl_cont hcl_mem
  -- Integrated increment bound holds on ALL of `ℝ` for `B_ext` and `P_ext`!
  have hB_ext_decr : ∀ a b : ℝ, a ≤ b →
      cr * (∫ t in a..b, P_ext t) ≤ B_ext a - B_ext b ∧
      B_ext a - B_ext b ≤ Cr * (∫ t in a..b, P_ext t) := by
    have hL : ∀ a b : ℝ, a ≤ b → b ≤ s0 →
        cr * (∫ t in a..b, P_ext t) ≤ B_ext a - B_ext b ∧
        B_ext a - B_ext b ≤ Cr * (∫ t in a..b, P_ext t) := by
      intro a b hab hbs
      have hPa : ∀ t ∈ uIcc a b, P_ext t = eta s0 * B s0 := fun t ht => by
        rw [uIcc_of_le hab] at ht
        have hts : t ≤ s0 := ht.2.trans hbs
        have hclt : cl t = s0 := by dsimp [cl]; rw [min_eq_right (hts.trans hs0.le), max_eq_left hts]
        simp [P_ext, hclt]
      have hint : (∫ t in a..b, P_ext t) = (b - a) * (eta s0 * B s0) := by
        rw [intervalIntegral.integral_congr hPa, intervalIntegral.integral_const, smul_eq_mul]
      have hdiff : B_ext a - B_ext b = mL * (b - a) := by
        have hval : ∀ x : ℝ, x ≤ s0 → B_ext x = B s0 - mL * (x - s0) := fun x hx => by
          rcases lt_or_eq_of_le hx with hlt | hEq
          · dsimp [B_ext]; rw [ite_eq_left_iff.2 fun h => (h hlt).elim]
          · rw [hEq, hB_ext_eq s0 ⟨le_rfl, hs0.le⟩]; ring
        rw [hval a (hab.trans hbs), hval b hbs]; ring
      rw [hint, hdiff]
      have hnn : 0 ≤ (b - a) * (eta s0 * B s0) :=
        mul_nonneg (sub_nonneg.2 hab) (mul_pos (heta_pos s0 ⟨le_rfl, hs0.le⟩) (hB_pos s0 ⟨le_rfl, hs0.le⟩)).le
      dsimp [mL]; constructor <;> nlinarith
    have hR : ∀ a b : ℝ, 0 ≤ a → a ≤ b →
        cr * (∫ t in a..b, P_ext t) ≤ B_ext a - B_ext b ∧
        B_ext a - B_ext b ≤ Cr * (∫ t in a..b, P_ext t) := by
      intro a b ha hab
      have hPa : ∀ t ∈ uIcc a b, P_ext t = eta 0 * B 0 := fun t ht => by
        rw [uIcc_of_le hab] at ht
        have ht0 : 0 ≤ t := ha.trans ht.1
        have hclt : cl t = 0 := by dsimp [cl]; rw [min_eq_left ht0, max_eq_right hs0.le]
        simp [P_ext, hclt]
      have hint : (∫ t in a..b, P_ext t) = (b - a) * (eta 0 * B 0) := by
        rw [intervalIntegral.integral_congr hPa, intervalIntegral.integral_const, smul_eq_mul]
      have hdiff : B_ext a - B_ext b = mR * (b - a) := by
        have hval : ∀ x : ℝ, 0 ≤ x → B_ext x = B 0 - mR * x := fun x hx => by
          rcases lt_or_eq_of_le hx with hgt | rfl
          · dsimp [B_ext]; rw [ite_eq_right_iff.2 fun h => by linarith, ite_eq_left_iff.2 fun h => (h hgt).elim]
          · rw [hB_ext_eq 0 ⟨hs0.le, le_rfl⟩]; ring
        rw [hval a ha, hval b (ha.trans hab)]; ring
      rw [hint, hdiff]
      have hnn : 0 ≤ (b - a) * (eta 0 * B 0) :=
        mul_nonneg (sub_nonneg.2 hab) (mul_pos (heta_pos 0 ⟨hs0.le, le_rfl⟩) (hB_pos 0 ⟨hs0.le, le_rfl⟩)).le
      dsimp [mR]; constructor <;> nlinarith
    have hM : ∀ a b : ℝ, s0 ≤ a → a ≤ b → b ≤ 0 →
        cr * (∫ t in a..b, P_ext t) ≤ B_ext a - B_ext b ∧
        B_ext a - B_ext b ≤ Cr * (∫ t in a..b, P_ext t) := by
      intro a b ha hab hb
      have hint : (∫ t in a..b, P_ext t) = ∫ t in a..b, eta t * B t :=
        intervalIntegral.integral_congr fun t ht => by
          rw [uIcc_of_le hab] at ht; simp [P_ext, hcl_eq t ⟨ha.trans ht.1, ht.2.trans hb⟩]
      rw [hint, hB_ext_eq a ⟨ha, hab.trans hb⟩, hB_ext_eq b ⟨ha.trans hab, hb⟩]
      exact hB_decr a b ha hab hb
    -- Combine by splitting `[a, b]` at `s0` and `0` using additivity of `∫` and `B_ext`
    have hadd : ∀ a c b : ℝ,
        (cr * (∫ t in a..c, P_ext t) ≤ B_ext a - B_ext c ∧ B_ext a - B_ext c ≤ Cr * (∫ t in a..c, P_ext t)) →
        (cr * (∫ t in c..b, P_ext t) ≤ B_ext c - B_ext b ∧ B_ext c - B_ext b ≤ Cr * (∫ t in c..b, P_ext t)) →
        cr * (∫ t in a..b, P_ext t) ≤ B_ext a - B_ext b ∧ B_ext a - B_ext b ≤ Cr * (∫ t in a..b, P_ext t) := by
      intro a c b h1 h2
      rw [← intervalIntegral.integral_add_adjacent_intervals (hP_ext_cont.intervalIntegrable a c)
        (hP_ext_cont.intervalIntegrable c b)]
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    intro a b hab
    rcases le_or_gt b s0 with hbs | hbs
    · exact hL a b hab hbs
    · rcases le_or_gt a s0 with has | has
      · rcases le_or_gt b 0 with hb0 | hb0
        · exact hadd a s0 b (hL a s0 has le_rfl) (hM s0 b le_rfl hbs.le hb0)
        · exact hadd a s0 b (hL a s0 has le_rfl)
            (hadd s0 0 b (hM s0 0 le_rfl hs0.le le_rfl) (hR 0 b le_rfl hb0.le))
      · rcases le_or_gt b 0 with hb0 | hb0
        · exact hM a b has.le hab hb0
        · rcases le_or_gt a 0 with ha0 | ha0
          · exact hadd a 0 b (hM a 0 has.le ha0 le_rfl) (hR 0 b le_rfl hb0.le)
          · exact hR a b ha0.le hab
  -- Uniform continuity of `B_ext` and `P_ext` on `[s0 - 1, 1]` gives `ε ∈ (0, 1]`
  have hB_uc := isCompact_Icc.uniformContinuousOn_of_continuous (s := Icc (s0 - 1) 1) hB_ext_cont.continuousOn
  have hP_uc := isCompact_Icc.uniformContinuousOn_of_continuous (s := Icc (s0 - 1) 1) hP_ext_cont.continuousOn
  rw [Metric.uniformContinuousOn_iff] at hB_uc hP_uc
  obtain ⟨ε₁, hε₁, hB_eps⟩ := hB_uc (min δ (mB / 3)) (lt_min hδ (by positivity))
  obtain ⟨ε₂, hε₂, hP_eps⟩ := hP_uc (mP / 5) (by positivity)
  set ε : ℝ := min 1 (min (ε₁ / 2) (ε₂ / 2))
  have hε_pos : 0 < ε := lt_min zero_lt_one (lt_min (half_pos hε₁) (half_pos hε₂))
  have hε_le1 : ε ≤ 1 := min_le_left _ _
  have hε_lt1 : ε < ε₁ := lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (half_lt_self hε₁)
  have hε_lt2 : ε < ε₂ := lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _)) (half_lt_self hε₂)
  -- Define boxcar average `B_s(s) := (2ε)⁻¹ ∫_{s-ε}^{s+ε} B_ext(t) dt` and `B_s'(s) := (B_ext(s+ε) - B_ext(s-ε)) / (2ε)`
  let B_s : ℝ → ℝ := fun s => (2 * ε)⁻¹ * ∫ t in (s - ε)..(s + ε), B_ext t
  let B_s' : ℝ → ℝ := fun s => (2 * ε)⁻¹ * (B_ext (s + ε) - B_ext (s - ε))
  refine ⟨B_s, B_s', ?_, ?_, ?_, ?_, ?_⟩
  · exact (continuous_const.mul ((hB_ext_cont.comp (continuous_id.add continuous_const)).sub
      (hB_ext_cont.comp (continuous_id.sub continuous_const)))).continuousOn
  · intro s _
    -- Split `∫_{s-ε}^{s+ε} = ∫_0^{s+ε} - ∫_0^{s-ε}` and differentiate via 1D FTC
    have hsplit : ∀ x : ℝ, (∫ t in (x - ε)..(x + ε), B_ext t) =
        (∫ t in (0 : ℝ)..(x + ε), B_ext t) - ∫ t in (0 : ℝ)..(x - ε), B_ext t := fun x => by
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        (hB_ext_cont.intervalIntegrable (μ := volume) (0 : ℝ) (x - ε))
        (hB_ext_cont.intervalIntegrable (μ := volume) (x - ε) (x + ε))
      exact eq_sub_of_add_eq' hadd
    have hd_prim : ∀ a : ℝ, HasDerivAt (fun u => ∫ t in (0 : ℝ)..u, B_ext t) (B_ext a) a := fun a =>
      intervalIntegral.integral_hasDerivAt_right (hB_ext_cont.intervalIntegrable 0 a)
        (hB_ext_cont.stronglyMeasurableAtFilter _ _) hB_ext_cont.continuousAt
    have hd1 : HasDerivAt (fun x => ∫ t in (0 : ℝ)..(x + ε), B_ext t) (B_ext (s + ε)) s := by
      have h := (hd_prim (s + ε)).comp s ((hasDerivAt_id s).add_const ε)
      simpa [Function.comp_def, mul_one] using h
    have hd2 : HasDerivAt (fun x => ∫ t in (0 : ℝ)..(x - ε), B_ext t) (B_ext (s - ε)) s := by
      have h := (hd_prim (s - ε)).comp s ((hasDerivAt_id s).sub_const ε)
      simpa [Function.comp_def, mul_one] using h
    have hfun : B_s = fun x => (2 * ε)⁻¹ * ((∫ t in (0 : ℝ)..(x + ε), B_ext t) - ∫ t in (0 : ℝ)..(x - ε), B_ext t) := by
      ext x; dsimp [B_s]; rw [hsplit x]
    rw [hfun]
    exact (hd1.sub hd2).const_mul (2 * ε)⁻¹
  · -- `|B_s s - B s| ≤ δ`
    intro s hs
    have hdiff : B_s s - B s = (2 * ε)⁻¹ * ∫ t in (s - ε)..(s + ε), (B_ext t - B s) := by
      dsimp [B_s]
      rw [intervalIntegral.integral_sub (hB_ext_cont.intervalIntegrable _ _) intervalIntegrable_const,
        intervalIntegral.integral_const, smul_eq_mul]
      field_simp [hε_pos.ne']; ring
    rw [hdiff, abs_mul, abs_of_pos (inv_pos.2 (by positivity : 0 < 2 * ε))]
    have hbd : ∀ t ∈ uIoc (s - ε) (s + ε), ‖B_ext t - B s‖ ≤ min δ (mB / 3) := fun t ht => by
      rw [uIoc_of_le (by linarith)] at ht
      rw [← hB_ext_eq s hs]
      have ht_mem : t ∈ Icc (s0 - 1) 1 := ⟨by linarith [hs.1, ht.1], by linarith [hs.2, ht.2]⟩
      have hs_mem : s ∈ Icc (s0 - 1) 1 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have hdist : dist t s < ε₁ := by
        rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2, hε_lt1]
      exact (show dist (B_ext t) (B_ext s) < min δ (mB / 3) from hB_eps t ht_mem s hs_mem hdist).le
    have hint_bd := intervalIntegral.norm_integral_le_of_norm_le_const hbd
    rw [Real.norm_eq_abs, show s + ε - (s - ε) = 2 * ε by ring, abs_of_pos (by positivity : 0 < 2 * ε)] at hint_bd
    have h1 : (2 * ε)⁻¹ * |∫ t in (s - ε)..(s + ε), (B_ext t - B s)| ≤ min δ (mB / 3) := by
      calc (2 * ε)⁻¹ * |∫ t in (s - ε)..(s + ε), (B_ext t - B s)|
          ≤ (2 * ε)⁻¹ * (min δ (mB / 3) * (2 * ε)) := mul_le_mul_of_nonneg_left hint_bd (by positivity)
        _ = min δ (mB / 3) := by field_simp [hε_pos.ne']
    exact h1.trans (min_le_left _ _)
  · -- `(1/2) B s ≤ B_s s ≤ 2 B s`
    intro s hs
    have hdiff : B_s s - B s = (2 * ε)⁻¹ * ∫ t in (s - ε)..(s + ε), (B_ext t - B s) := by
      dsimp [B_s]
      rw [intervalIntegral.integral_sub (hB_ext_cont.intervalIntegrable _ _) intervalIntegrable_const,
        intervalIntegral.integral_const, smul_eq_mul]
      field_simp [hε_pos.ne']; ring
    have hbd : ∀ t ∈ uIoc (s - ε) (s + ε), ‖B_ext t - B s‖ ≤ mB / 3 := fun t ht => by
      rw [uIoc_of_le (by linarith)] at ht
      rw [← hB_ext_eq s hs]
      have ht_mem : t ∈ Icc (s0 - 1) 1 := ⟨by linarith [hs.1, ht.1], by linarith [hs.2, ht.2]⟩
      have hs_mem : s ∈ Icc (s0 - 1) 1 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have hdist : dist t s < ε₁ := by
        rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2, hε_lt1]
      exact (le_of_lt (hB_eps t ht_mem s hs_mem hdist)).trans (min_le_right _ _)
    have hint_bd := intervalIntegral.norm_integral_le_of_norm_le_const hbd
    rw [Real.norm_eq_abs, show s + ε - (s - ε) = 2 * ε by ring, abs_of_pos (by positivity : 0 < 2 * ε)] at hint_bd
    have hclose : |B_s s - B s| ≤ mB / 3 := by
      rw [hdiff, abs_mul, abs_of_pos (inv_pos.2 (by positivity : 0 < 2 * ε))]
      calc (2 * ε)⁻¹ * |∫ t in (s - ε)..(s + ε), (B_ext t - B s)|
          ≤ (2 * ε)⁻¹ * (mB / 3 * (2 * ε)) := mul_le_mul_of_nonneg_left hint_bd (by positivity)
        _ = mB / 3 := by field_simp [hε_pos.ne']
    have hle := abs_le.1 hclose
    have hBge := hB_ge_mB s hs
    constructor <;> linarith
  · -- `(cr / 2) * eta s * B_s s ≤ -B_s' s ≤ (2 * Cr) * eta s * B_s s`
    intro s hs
    -- Bound `B_s s` within `[2/3 B s, 4/3 B s]` and `P_ext t` within `[4/5 P s, 6/5 P s]` on `[s - ε, s + ε]`
    have hB_ratio : (2 / 3 : ℝ) * B s ≤ B_s s ∧ B_s s ≤ (4 / 3 : ℝ) * B s := by
      have hdiff : B_s s - B s = (2 * ε)⁻¹ * ∫ t in (s - ε)..(s + ε), (B_ext t - B s) := by
        dsimp [B_s]
        rw [intervalIntegral.integral_sub (hB_ext_cont.intervalIntegrable _ _) intervalIntegrable_const,
          intervalIntegral.integral_const, smul_eq_mul]
        field_simp [hε_pos.ne']; ring
      have hbd : ∀ t ∈ uIoc (s - ε) (s + ε), ‖B_ext t - B s‖ ≤ mB / 3 := fun t ht => by
        rw [uIoc_of_le (by linarith)] at ht
        rw [← hB_ext_eq s hs]
        have ht_mem : t ∈ Icc (s0 - 1) 1 := ⟨by linarith [hs.1, ht.1], by linarith [hs.2, ht.2]⟩
        have hs_mem : s ∈ Icc (s0 - 1) 1 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
        have hdist : dist t s < ε₁ := by
          rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2, hε_lt1]
        exact (le_of_lt (hB_eps t ht_mem s hs_mem hdist)).trans (min_le_right _ _)
      have hint_bd := intervalIntegral.norm_integral_le_of_norm_le_const hbd
      rw [Real.norm_eq_abs, show s + ε - (s - ε) = 2 * ε by ring, abs_of_pos (by positivity : 0 < 2 * ε)] at hint_bd
      have hclose : |B_s s - B s| ≤ mB / 3 := by
        rw [hdiff, abs_mul, abs_of_pos (inv_pos.2 (by positivity : 0 < 2 * ε))]
        calc (2 * ε)⁻¹ * |∫ t in (s - ε)..(s + ε), (B_ext t - B s)|
            ≤ (2 * ε)⁻¹ * (mB / 3 * (2 * ε)) := mul_le_mul_of_nonneg_left hint_bd (by positivity)
          _ = mB / 3 := by field_simp [hε_pos.ne']
      have hle := abs_le.1 hclose
      have hBge := hB_ge_mB s hs
      constructor <;> linarith
    have hP_ratio : ∀ t ∈ Icc (s - ε) (s + ε),
        (4 / 5 : ℝ) * (eta s * B s) ≤ P_ext t ∧ P_ext t ≤ (6 / 5 : ℝ) * (eta s * B s) := by
      intro t ht
      have ht_mem : t ∈ Icc (s0 - 1) 1 := ⟨by linarith [hs.1, ht.1], by linarith [hs.2, ht.2]⟩
      have hs_mem : s ∈ Icc (s0 - 1) 1 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have hdist : dist t s < ε₂ := by
        rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2, hε_lt2]
      have hclose : |P_ext t - P_ext s| ≤ mP / 5 := (le_of_lt (hP_eps t ht_mem s hs_mem hdist))
      have hPs : P_ext s = eta s * B s := by simp [P_ext, hcl_eq s hs]
      rw [hPs, abs_le] at hclose
      have hPge := hP_ge_mP s hs
      constructor <;> linarith
    have havg_lo : (4 / 5 : ℝ) * (eta s * B s) ≤ (2 * ε)⁻¹ * ∫ t in (s - ε)..(s + ε), P_ext t := by
      have hmono := intervalIntegral.integral_mono_on (by linarith : s - ε ≤ s + ε)
        (intervalIntegrable_const (μ := volume)) (hP_ext_cont.intervalIntegrable (μ := volume) _ _)
        (fun t ht => (hP_ratio t ht).1)
      rw [intervalIntegral.integral_const, smul_eq_mul, show s + ε - (s - ε) = 2 * ε by ring] at hmono
      calc (4 / 5 : ℝ) * (eta s * B s) = (2 * ε)⁻¹ * (2 * ε * ((4 / 5 : ℝ) * (eta s * B s))) := by field_simp [hε_pos.ne']
        _ ≤ (2 * ε)⁻¹ * ∫ t in (s - ε)..(s + ε), P_ext t := mul_le_mul_of_nonneg_left hmono (by positivity)
    have havg_hi : (2 * ε)⁻¹ * ∫ t in (s - ε)..(s + ε), P_ext t ≤ (6 / 5 : ℝ) * (eta s * B s) := by
      have hmono := intervalIntegral.integral_mono_on (by linarith : s - ε ≤ s + ε)
        (hP_ext_cont.intervalIntegrable (μ := volume) _ _) (intervalIntegrable_const (μ := volume))
        (fun t ht => (hP_ratio t ht).2)
      rw [intervalIntegral.integral_const, smul_eq_mul, show s + ε - (s - ε) = 2 * ε by ring] at hmono
      calc (2 * ε)⁻¹ * ∫ t in (s - ε)..(s + ε), P_ext t
          ≤ (2 * ε)⁻¹ * (2 * ε * ((6 / 5 : ℝ) * (eta s * B s))) := mul_le_mul_of_nonneg_left hmono (by positivity)
        _ = (6 / 5 : ℝ) * (eta s * B s) := by field_simp [hε_pos.ne']
    have hdecr := hB_ext_decr (s - ε) (s + ε) (by linarith)
    have hneg_eq : -B_s' s = (2 * ε)⁻¹ * (B_ext (s - ε) - B_ext (s + ε)) := by dsimp [B_s']; ring
    rw [hneg_eq]
    have hη_pos : 0 < eta s := heta_pos s hs
    have hBs_pos : 0 < B s := hB_pos s hs
    constructor
    · calc (cr / 2) * eta s * B_s s
          ≤ (cr / 2) * eta s * ((4 / 3 : ℝ) * B s) := mul_le_mul_of_nonneg_left hB_ratio.2 (by positivity)
        _ ≤ cr * ((4 / 5 : ℝ) * (eta s * B s)) := by nlinarith [mul_pos hη_pos hBs_pos]
        _ ≤ cr * ((2 * ε)⁻¹ * ∫ t in (s - ε)..(s + ε), P_ext t) := mul_le_mul_of_nonneg_left havg_lo hcr.le
        _ = (2 * ε)⁻¹ * (cr * ∫ t in (s - ε)..(s + ε), P_ext t) := by ring
        _ ≤ (2 * ε)⁻¹ * (B_ext (s - ε) - B_ext (s + ε)) := mul_le_mul_of_nonneg_left hdecr.1 (by positivity)
    · calc (2 * ε)⁻¹ * (B_ext (s - ε) - B_ext (s + ε))
          ≤ (2 * ε)⁻¹ * (Cr * ∫ t in (s - ε)..(s + ε), P_ext t) := mul_le_mul_of_nonneg_left hdecr.2 (by positivity)
        _ = Cr * ((2 * ε)⁻¹ * ∫ t in (s - ε)..(s + ε), P_ext t) := by ring
        _ ≤ Cr * ((6 / 5 : ℝ) * (eta s * B s)) := mul_le_mul_of_nonneg_left havg_hi hCr.le
        _ ≤ (2 * Cr) * eta s * ((2 / 3 : ℝ) * B s) := by nlinarith [mul_pos hη_pos hBs_pos]
        _ ≤ (2 * Cr) * eta s * B_s s := mul_le_mul_of_nonneg_left hB_ratio.1 (by positivity)

/-! ### Part 2: Hilbert space `L2Eplus` and bounded self-adjoint operators `opDCLM`, `opKCLM` -/

/-- The weighted measure `2 • volume.restrict (Icc lo hi)` on `E₊ = [lo, hi]` whose `L²` inner
product is `S.ip e f = 2 * ∫ y in lo..hi, e y * f y`. -/
abbrev μEplus (lo hi : ℝ) : Measure ℝ := (2 : ENNReal) • volume.restrict (Icc lo hi)

/-- The concrete real Hilbert space of even `L²(E)` functions represented on `E₊ = [lo, hi]`. -/
abbrev L2Eplus (lo hi : ℝ) := Lp ℝ 2 (μEplus lo hi)

lemma isFiniteMeasure_μEplus (lo hi : ℝ) : IsFiniteMeasure (μEplus lo hi) := by
  refine ⟨?_⟩
  rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
  exact ENNReal.mul_lt_top (by simp) isCompact_Icc.measure_lt_top

lemma memLp_μEplus_iff {lo hi : ℝ} {f : ℝ → ℝ} :
    MemLp f 2 (μEplus lo hi) ↔ MemLp f 2 (volume.restrict (Icc lo hi)) := by
  constructor
  · intro hf
    exact hf.mono_measure (Measure.le_iff.2 fun s _ => by
      rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
      exact le_mul_of_one_le_left zero_le (by norm_num))
  · intro hf
    exact hf.smul_measure (by simp)

lemma ae_μEplus_iff {lo hi : ℝ} {p : ℝ → Prop} :
    (∀ᵐ y ∂(μEplus lo hi), p y) ↔ ∀ᵐ y ∂(volume.restrict (Icc lo hi)), p y := by
  simp only [ae_iff, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, mul_eq_zero,
    show (2 : ENNReal) ≠ 0 by norm_num, false_or]

lemma L2Eplus.ext {lo hi : ℝ} {e f : L2Eplus lo hi}
    (h : (e : ℝ → ℝ) =ᵐ[volume.restrict (Icc lo hi)] (f : ℝ → ℝ)) : e = f :=
  Lp.ext (ae_μEplus_iff.2 h)

lemma L2Eplus_inner_eq {lo hi : ℝ} (hle : lo ≤ hi) (e f : L2Eplus lo hi) :
    ⟪e, f⟫ = 2 * ∫ y in lo..hi, (e : ℝ → ℝ) y * (f : ℝ → ℝ) y := by
  rw [L2.inner_def, integral_smul_measure]
  simp only [ENNReal.toReal_ofNat, smul_eq_mul, RCLike.inner_apply, conj_trivial]
  rw [intervalIntegral.integral_of_le hle, MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← MeasureTheory.integral_Icc_eq_integral_Ioo]
  congr 1
  refine setIntegral_congr_fun measurableSet_Icc fun y _ => mul_comm _ _

lemma L2Eplus_norm_sq_eq {lo hi : ℝ} (hle : lo ≤ hi) (e : L2Eplus lo hi) :
    ‖e‖ ^ 2 = 2 * ∫ y in lo..hi, (e : ℝ → ℝ) y ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2Eplus_inner_eq hle]
  congr 1; refine intervalIntegral.integral_congr fun y _ => by ring

/-- Exact `ip` equality for `L2Eplus S.P.lo S.P.hi`. -/
lemma L2Eplus_inner_eq_ip {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    (e f : L2Eplus S.P.lo S.P.hi) :
    ⟪e, f⟫ = S.ip (e : ℝ → ℝ) (f : ℝ → ℝ) :=
  L2Eplus_inner_eq hS.strip.lo_lt_hi.le e f

/-- Coercion from `L2Eplus` satisfies `S.L2`. -/
lemma L2Eplus_is_L2 {S : Shear} (e : L2Eplus S.P.lo S.P.hi) : S.L2 (e : ℝ → ℝ) :=
  memLp_μEplus_iff.1 (Lp.memLp e)

/-- Lift an `S.L2` function to `L2Eplus S.P.lo S.P.hi`. -/
def L2Eplus.ofL2 {S : Shear} {e : ℝ → ℝ} (he : S.L2 e) : L2Eplus S.P.lo S.P.hi :=
  (memLp_μEplus_iff.2 he).toLp e

lemma L2Eplus.coeFn_ofL2 {S : Shear} {e : ℝ → ℝ} (he : S.L2 e) :
    ((L2Eplus.ofL2 he : L2Eplus S.P.lo S.P.hi) : ℝ → ℝ) =ᵐ[volume.restrict S.P.Eplus] e :=
  ae_μEplus_iff.1 (memLp_μEplus_iff.2 he).coeFn_toLp

/-- Helper: general bounded symmetric integral operator on `L2Eplus lo hi` with continuous
symmetric kernel `K : ℝ × ℝ → ℝ` on `[lo, hi] × [lo, hi]`, acting by
`(T_K e)(y) = ∫ y' in lo..hi, K (y, y') * e y'`. -/
def symmIntOpCLM {lo hi : ℝ} (hle : lo ≤ hi) (K : ℝ × ℝ → ℝ)
    (hK_cont : ContinuousOn K (Icc lo hi ×ˢ Icc lo hi)) :
    L2Eplus lo hi →L[ℝ] L2Eplus lo hi :=
  have hB : ∃ M : ℝ, 0 ≤ M ∧ ∀ p ∈ Icc lo hi ×ˢ Icc lo hi, |K p| ≤ M := by
    obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hK_cont
    exact ⟨max M 0, le_max_right _ _, fun p hp =>
      (show |K p| ≤ M by simpa [Real.norm_eq_abs] using hM p hp).trans (le_max_left _ _)⟩
  let M : ℝ := hB.choose
  have hM_nn : 0 ≤ M := hB.choose_spec.1
  have hM : ∀ p ∈ Icc lo hi ×ˢ Icc lo hi, |K p| ≤ M := hB.choose_spec.2
  have hmem : ∀ e : L2Eplus lo hi,
      MemLp (fun y => ∫ y' in lo..hi, K (y, y') * (e : ℝ → ℝ) y') 2 (μEplus lo hi) := by
    intro e
    have he_L2 : MemLp (e : ℝ → ℝ) 2 (volume.restrict (Icc lo hi)) := memLp_μEplus_iff.1 (Lp.memLp e)
    have he_int : IntegrableOn (e : ℝ → ℝ) (Icc lo hi) volume := he_L2.integrable one_le_two
    have hcont_out : ContinuousOn (fun y => ∫ y' in lo..hi, K (y, y') * (e : ℝ → ℝ) y') (Icc lo hi) := by
      have heq_Icc : ∀ y, (∫ y' in lo..hi, K (y, y') * (e : ℝ → ℝ) y') =
          ∫ y' in Icc lo hi, K (y, y') * (e : ℝ → ℝ) y' := fun y => by
        rw [intervalIntegral.integral_of_le hle, MeasureTheory.integral_Ioc_eq_integral_Ioo,
          ← MeasureTheory.integral_Icc_eq_integral_Ioo]
      simp_rw [heq_Icc]
      refine continuousOn_of_dominated (bound := fun y' => M * |(e : ℝ → ℝ) y'|) ?_ ?_
        (he_int.norm.const_mul M) ?_
      · intro y hy
        exact ((hK_cont.comp (continuous_const.prodMk continuous_id).continuousOn
          (fun y' hy' => ⟨hy, hy'⟩)).aestronglyMeasurable measurableSet_Icc).mul he_L2.aestronglyMeasurable
      · intro y hy
        filter_upwards [ae_restrict_mem measurableSet_Icc] with y' hy'
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right (hM (y, y') ⟨hy, hy'⟩) (abs_nonneg _)
      · filter_upwards [ae_restrict_mem measurableSet_Icc] with y' hy'
        exact (hK_cont.comp (continuous_id.prodMk continuous_const).continuousOn
          (fun y hy => ⟨hy, hy'⟩)).mul continuousOn_const
    have hpt : ∀ y ∈ Icc lo hi, ‖∫ y' in lo..hi, K (y, y') * (e : ℝ → ℝ) y'‖ ≤
        M * √(hi - lo) * √(∫ y' in lo..hi, (e : ℝ → ℝ) y' ^ 2) := by
      intro y hy
      rw [Real.norm_eq_abs, intervalIntegral.integral_of_le hle,
        MeasureTheory.integral_Ioc_eq_integral_Ioo, ← MeasureTheory.integral_Icc_eq_integral_Ioo]
      have h1 : |∫ y' in Icc lo hi, K (y, y') * (e : ℝ → ℝ) y'| ≤ ∫ y' in Icc lo hi, M * |(e : ℝ → ℝ) y'| := by
        calc |∫ y' in Icc lo hi, K (y, y') * (e : ℝ → ℝ) y'|
            ≤ ∫ y' in Icc lo hi, |K (y, y') * (e : ℝ → ℝ) y'| := abs_integral_le_integral_abs
          _ ≤ ∫ y' in Icc lo hi, M * |(e : ℝ → ℝ) y'| := by
            refine setIntegral_mono_on ?_ (he_int.norm.const_mul M) measurableSet_Icc fun y' hy' => ?_
            · refine (he_int.norm.const_mul M).mono'
                (((hK_cont.comp (continuous_const.prodMk continuous_id).continuousOn
                  (fun y' hy' => ⟨hy, hy'⟩)).aestronglyMeasurable measurableSet_Icc).mul he_L2.aestronglyMeasurable).norm ?_
              filter_upwards [ae_restrict_mem measurableSet_Icc] with y' hy'
              rw [Real.norm_eq_abs, abs_abs, abs_mul]
              exact mul_le_mul_of_nonneg_right (hM (y, y') ⟨hy, hy'⟩) (abs_nonneg _)
            · rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hM (y, y') ⟨hy, hy'⟩) (abs_nonneg _)
      rw [integral_const_mul] at h1
      -- Cauchy-Schwarz: `∫_{lo}^{hi} |e| ≤ √(hi - lo) * √(∫_{lo}^{hi} e²)`
      have hcs : (∫ y' in Icc lo hi, |(e : ℝ → ℝ) y'|) ≤ √(hi - lo) * √(∫ y' in lo..hi, (e : ℝ → ℝ) y' ^ 2) := by
        have h1_Lp : MemLp (fun _ : ℝ => (1 : ℝ)) 2 (volume.restrict (Icc lo hi)) :=
          memLp_const 1
        have he_abs : MemLp (fun y' => |(e : ℝ → ℝ) y'|) 2 (volume.restrict (Icc lo hi)) := he_L2.norm
        have hcs0 := abs_real_inner_le_norm (h1_Lp.toLp _) (he_abs.toLp _)
        have hin : ⟪h1_Lp.toLp _, he_abs.toLp _⟫ = ∫ y' in Icc lo hi, |(e : ℝ → ℝ) y'| := by
          rw [L2.inner_def]
          refine integral_congr_ae ?_
          filter_upwards [h1_Lp.coeFn_toLp, he_abs.coeFn_toLp] with y' h1' h2'
          rw [h1', h2']; simp only [RCLike.inner_apply, conj_trivial, mul_one]
        have hn1 : ‖h1_Lp.toLp _‖ = √(hi - lo) := by
          have hsq : ‖h1_Lp.toLp _‖ ^ 2 = hi - lo := by
            rw [← real_inner_self_eq_norm_sq, L2.inner_def]
            have hc : (fun y' => ⟪h1_Lp.toLp _ y', h1_Lp.toLp _ y'⟫) =ᵐ[volume.restrict (Icc lo hi)] fun _ => (1 : ℝ) := by
              filter_upwards [h1_Lp.coeFn_toLp] with y' hy'; rw [hy']; simp
            rw [integral_congr_ae hc, setIntegral_const, smul_eq_mul, mul_one, Measure.real,
              Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.2 hle)]
          rw [← sqrt_sq (norm_nonneg _), hsq]
        have hn2 : ‖he_abs.toLp _‖ = √(∫ y' in lo..hi, (e : ℝ → ℝ) y' ^ 2) := by
          have hsq : ‖he_abs.toLp _‖ ^ 2 = ∫ y' in lo..hi, (e : ℝ → ℝ) y' ^ 2 := by
            rw [← real_inner_self_eq_norm_sq, L2.inner_def]
            have hc : (fun y' => ⟪he_abs.toLp _ y', he_abs.toLp _ y'⟫) =ᵐ[volume.restrict (Icc lo hi)]
                fun y' => (e : ℝ → ℝ) y' ^ 2 := by
              filter_upwards [he_abs.coeFn_toLp] with y' hy'
              rw [hy']; simp only [RCLike.inner_apply, conj_trivial, ← sq, sq_abs]
            rw [integral_congr_ae hc, intervalIntegral.integral_of_le hle,
              MeasureTheory.integral_Ioc_eq_integral_Ioo, ← MeasureTheory.integral_Icc_eq_integral_Ioo]
          rw [← sqrt_sq (norm_nonneg _), hsq]
        rw [hin, abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _), hn1, hn2] at hcs0
        exact hcs0
      calc |∫ y' in Icc lo hi, K (y, y') * (e : ℝ → ℝ) y'|
          ≤ M * ∫ y' in Icc lo hi, |(e : ℝ → ℝ) y'| := h1
        _ ≤ M * (√(hi - lo) * √(∫ y' in lo..hi, (e : ℝ → ℝ) y' ^ 2)) := mul_le_mul_of_nonneg_left hcs hM_nn
        _ = M * √(hi - lo) * √(∫ y' in lo..hi, (e : ℝ → ℝ) y' ^ 2) := by ring
    rw [memLp_μEplus_iff]
    refine MemLp.of_bound (hcont_out.aestronglyMeasurable measurableSet_Icc)
      (M * √(hi - lo) * √(∫ y' in lo..hi, (e : ℝ → ℝ) y' ^ 2)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
    exact hpt y hy
  LinearMap.mkContinuous
    { toFun := fun e => (hmem e).toLp (fun y => ∫ y' in lo..hi, K (y, y') * (e : ℝ → ℝ) y')
      map_add' := fun e₁ e₂ => by
        refine L2Eplus.ext ?_
        filter_upwards [ae_μEplus_iff.1 (hmem (e₁ + e₂)).coeFn_toLp,
          ae_μEplus_iff.1 (Lp.coeFn_add ((hmem e₁).toLp _) ((hmem e₂).toLp _)),
          ae_μEplus_iff.1 (hmem e₁).coeFn_toLp, ae_μEplus_iff.1 (hmem e₂).coeFn_toLp,
          ae_restrict_mem measurableSet_Icc] with y hy1 hy2 hy3 hy4 hy
        rw [hy1, hy2, Pi.add_apply, hy3, hy4]
        have hi : ∀ e : L2Eplus lo hi, IntervalIntegrable (fun y' => K (y, y') * (e : ℝ → ℝ) y') volume lo hi := by
          intro e
          have he_int : IntegrableOn (e : ℝ → ℝ) (Icc lo hi) volume :=
            (memLp_μEplus_iff.1 (Lp.memLp e)).integrable one_le_two
          rw [intervalIntegrable_iff_integrableOn_Icc_of_le hle]
          refine (he_int.norm.const_mul M).mono'
            (((hK_cont.comp (continuous_const.prodMk continuous_id).continuousOn
              (fun y' hy' => ⟨hy, hy'⟩)).aestronglyMeasurable measurableSet_Icc).mul
              (memLp_μEplus_iff.1 (Lp.memLp e)).aestronglyMeasurable) ?_
          filter_upwards [ae_restrict_mem measurableSet_Icc] with y' hy'
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_right (hM (y, y') ⟨hy, hy'⟩) (abs_nonneg _)
        rw [← intervalIntegral.integral_add (hi e₁) (hi e₂),
          intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle,
          MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo,
          ← MeasureTheory.integral_Icc_eq_integral_Ioo, ← MeasureTheory.integral_Icc_eq_integral_Ioo]
        refine integral_congr_ae ?_
        filter_upwards [ae_μEplus_iff.1 (Lp.coeFn_add e₁ e₂)] with y' hy'
        rw [hy', Pi.add_apply]; ring
      map_smul' := fun r e => by
        refine L2Eplus.ext ?_
        filter_upwards [ae_μEplus_iff.1 (hmem (r • e)).coeFn_toLp,
          ae_μEplus_iff.1 (Lp.coeFn_smul r ((hmem e).toLp _)),
          ae_μEplus_iff.1 (hmem e).coeFn_toLp] with y hy1 hy2 hy3
        rw [RingHom.id_apply, hy1, hy2, Pi.smul_apply, smul_eq_mul, hy3, ← intervalIntegral.integral_const_mul,
          intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle,
          MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo,
          ← MeasureTheory.integral_Icc_eq_integral_Ioo, ← MeasureTheory.integral_Icc_eq_integral_Ioo]
        refine integral_congr_ae ?_
        filter_upwards [ae_μEplus_iff.1 (Lp.coeFn_smul r e)] with y' hy'
        rw [hy', Pi.smul_apply, smul_eq_mul]; ring }
    (M * (hi - lo))
    (fun e => by
      have hsq_e := L2Eplus_norm_sq_eq hle e
      have hsq_out : ‖(hmem e).toLp (fun y => ∫ y' in lo..hi, K (y, y') * (e : ℝ → ℝ) y')‖ ^ 2 ≤
          (M * (hi - lo) * ‖e‖) ^ 2 := by
        rw [L2Eplus_norm_sq_eq hle]
        have hae : (fun y => ((hmem e).toLp (fun y => ∫ y' in lo..hi, K (y, y') * (e : ℝ → ℝ) y') : ℝ → ℝ) y ^ 2)
            =ᵐ[volume.restrict (Icc lo hi)] fun y => (∫ y' in lo..hi, K (y, y') * (e : ℝ → ℝ) y') ^ 2 := by
          filter_upwards [ae_μEplus_iff.1 (hmem e).coeFn_toLp] with y hy; rw [hy]
        rw [intervalIntegral.integral_of_le hle, MeasureTheory.integral_Ioc_eq_integral_Ioo,
          ← MeasureTheory.integral_Icc_eq_integral_Ioo, integral_congr_ae hae]
        -- Pointwise `|(T_K e)(y)|² ≤ M² * (hi - lo) * ∫_{lo}^{hi} e²`
        have hpt2 : ∀ y ∈ Icc lo hi, (∫ y' in lo..hi, K (y, y') * (e : ℝ → ℝ) y') ^ 2 ≤
            M ^ 2 * (hi - lo) * ∫ y' in lo..hi, (e : ℝ → ℝ) y' ^ 2 := by
          intro y hy
          have he_L2 : MemLp (e : ℝ → ℝ) 2 (volume.restrict (Icc lo hi)) := memLp_μEplus_iff.1 (Lp.memLp e)
          have he_int : IntegrableOn (e : ℝ → ℝ) (Icc lo hi) volume := he_L2.integrable one_le_two
          have h1 : |∫ y' in lo..hi, K (y, y') * (e : ℝ → ℝ) y'| ≤ M * ∫ y' in Icc lo hi, |(e : ℝ → ℝ) y'| := by
            rw [intervalIntegral.integral_of_le hle, MeasureTheory.integral_Ioc_eq_integral_Ioo,
              ← MeasureTheory.integral_Icc_eq_integral_Ioo, ← integral_const_mul]
            calc |∫ y' in Icc lo hi, K (y, y') * (e : ℝ → ℝ) y'|
                ≤ ∫ y' in Icc lo hi, |K (y, y') * (e : ℝ → ℝ) y'| := abs_integral_le_integral_abs
              _ ≤ ∫ y' in Icc lo hi, M * |(e : ℝ → ℝ) y'| := by
                refine setIntegral_mono_on ?_ (he_int.norm.const_mul M) measurableSet_Icc fun y' hy' => ?_
                · refine (he_int.norm.const_mul M).mono'
                    (((hK_cont.comp (continuous_const.prodMk continuous_id).continuousOn
                      (fun y' hy' => ⟨hy, hy'⟩)).aestronglyMeasurable measurableSet_Icc).mul he_L2.aestronglyMeasurable).norm ?_
                  filter_upwards [ae_restrict_mem measurableSet_Icc] with y' hy'
                  rw [Real.norm_eq_abs, abs_abs, abs_mul]
                  exact mul_le_mul_of_nonneg_right (hM (y, y') ⟨hy, hy'⟩) (abs_nonneg _)
                · rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hM (y, y') ⟨hy, hy'⟩) (abs_nonneg _)
          have hcs : (∫ y' in Icc lo hi, |(e : ℝ → ℝ) y'|) ^ 2 ≤ (hi - lo) * ∫ y' in lo..hi, (e : ℝ → ℝ) y' ^ 2 := by
            have h1_Lp : MemLp (fun _ : ℝ => (1 : ℝ)) 2 (volume.restrict (Icc lo hi)) := memLp_const 1
            have he_abs : MemLp (fun y' => |(e : ℝ → ℝ) y'|) 2 (volume.restrict (Icc lo hi)) := he_L2.norm
            have hcs0 := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm (h1_Lp.toLp _) (he_abs.toLp _)) 2
            rw [sq_abs, mul_pow] at hcs0
            have hin : ⟪h1_Lp.toLp _, he_abs.toLp _⟫ = ∫ y' in Icc lo hi, |(e : ℝ → ℝ) y'| := by
              rw [L2.inner_def]; refine integral_congr_ae ?_
              filter_upwards [h1_Lp.coeFn_toLp, he_abs.coeFn_toLp] with y' h1' h2'
              rw [h1', h2']; simp only [RCLike.inner_apply, conj_trivial, mul_one]
            have hn1 : ‖h1_Lp.toLp _‖ ^ 2 = hi - lo := by
              rw [← real_inner_self_eq_norm_sq, L2.inner_def]
              have hc : (fun y' => ⟪h1_Lp.toLp _ y', h1_Lp.toLp _ y'⟫) =ᵐ[volume.restrict (Icc lo hi)] fun _ => (1 : ℝ) := by
                filter_upwards [h1_Lp.coeFn_toLp] with y' hy'; rw [hy']; simp
              rw [integral_congr_ae hc, setIntegral_const, smul_eq_mul, mul_one, Measure.real,
                Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.2 hle)]
            have hn2 : ‖he_abs.toLp _‖ ^ 2 = ∫ y' in lo..hi, (e : ℝ → ℝ) y' ^ 2 := by
              rw [← real_inner_self_eq_norm_sq, L2.inner_def]
              have hc : (fun y' => ⟪he_abs.toLp _ y', he_abs.toLp _ y'⟫) =ᵐ[volume.restrict (Icc lo hi)]
                  fun y' => (e : ℝ → ℝ) y' ^ 2 := by
                filter_upwards [he_abs.coeFn_toLp] with y' hy'
                rw [hy']; simp only [RCLike.inner_apply, conj_trivial, ← sq, sq_abs]
              rw [integral_congr_ae hc, intervalIntegral.integral_of_le hle,
                MeasureTheory.integral_Ioc_eq_integral_Ioo, ← MeasureTheory.integral_Icc_eq_integral_Ioo]
            rwa [hin, hn1, hn2] at hcs0
          have hsq1 := pow_le_pow_left₀ (abs_nonneg _) h1 2
          rw [sq_abs, mul_pow] at hsq1
          exact hsq1.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hcs (sq_nonneg M))
        have hint_sq : IntegrableOn (fun y => (∫ y' in lo..hi, K (y, y') * (e : ℝ → ℝ) y') ^ 2) (Icc lo hi) volume :=
          (memLp_μEplus_iff.1 (hmem e)).integrable_sq
        have hmono := setIntegral_mono_on hint_sq (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne))
          measurableSet_Icc hpt2
        rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc,
          ENNReal.toReal_ofReal (sub_nonneg.2 hle)] at hmono
        calc 2 * ∫ y in Icc lo hi, (∫ y' in lo..hi, K (y, y') * (e : ℝ → ℝ) y') ^ 2
            ≤ 2 * ((hi - lo) * (M ^ 2 * (hi - lo) * ∫ y' in lo..hi, (e : ℝ → ℝ) y' ^ 2)) :=
              mul_le_mul_of_nonneg_left hmono (by norm_num)
          _ = (M * (hi - lo)) ^ 2 * (2 * ∫ y' in lo..hi, (e : ℝ → ℝ) y' ^ 2) := by ring
          _ = (M * (hi - lo) * ‖e‖) ^ 2 := by rw [← hsq_e]; ring
      exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (mul_nonneg hM_nn (sub_nonneg.2 hle)) (norm_nonneg _))).1 hsq_out)

lemma symmIntOpCLM_coeFn {lo hi : ℝ} (hle : lo ≤ hi) (K : ℝ × ℝ → ℝ)
    (hK_cont : ContinuousOn K (Icc lo hi ×ˢ Icc lo hi)) (e : L2Eplus lo hi) :
    ((symmIntOpCLM hle K hK_cont e : L2Eplus lo hi) : ℝ → ℝ) =ᵐ[volume.restrict (Icc lo hi)]
      fun y => ∫ y' in lo..hi, K (y, y') * (e : ℝ → ℝ) y' := by
  dsimp only [symmIntOpCLM, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  exact ae_μEplus_iff.1 (MemLp.coeFn_toLp _)

lemma symmIntOpCLM_opNorm_le {lo hi : ℝ} (hle : lo ≤ hi) (K : ℝ × ℝ → ℝ)
    (hK_cont : ContinuousOn K (Icc lo hi ×ˢ Icc lo hi)) {M : ℝ} (hM_nn : 0 ≤ M)
    (hM : ∀ p ∈ Icc lo hi ×ˢ Icc lo hi, |K p| ≤ M) :
    ‖symmIntOpCLM hle K hK_cont‖ ≤ M * (hi - lo) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hM_nn (sub_nonneg.2 hle)) fun e => ?_
  have hsq_e := L2Eplus_norm_sq_eq hle e
  have hsq_out : ‖symmIntOpCLM hle K hK_cont e‖ ^ 2 ≤ (M * (hi - lo) * ‖e‖) ^ 2 := by
    rw [L2Eplus_norm_sq_eq hle]
    have hae : (fun y => (symmIntOpCLM hle K hK_cont e : ℝ → ℝ) y ^ 2) =ᵐ[volume.restrict (Icc lo hi)]
        fun y => (∫ y' in lo..hi, K (y, y') * (e : ℝ → ℝ) y') ^ 2 := by
      filter_upwards [symmIntOpCLM_coeFn hle K hK_cont e] with y hy; rw [hy]
    rw [intervalIntegral.integral_of_le hle, MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← MeasureTheory.integral_Icc_eq_integral_Ioo, integral_congr_ae hae]
    have he_L2 : MemLp (e : ℝ → ℝ) 2 (volume.restrict (Icc lo hi)) := memLp_μEplus_iff.1 (Lp.memLp e)
    have he_int : IntegrableOn (e : ℝ → ℝ) (Icc lo hi) volume := he_L2.integrable one_le_two
    have hpt2 : ∀ y ∈ Icc lo hi, (∫ y' in lo..hi, K (y, y') * (e : ℝ → ℝ) y') ^ 2 ≤
        M ^ 2 * (hi - lo) * ∫ y' in lo..hi, (e : ℝ → ℝ) y' ^ 2 := by
      intro y hy
      have h1 : |∫ y' in lo..hi, K (y, y') * (e : ℝ → ℝ) y'| ≤ M * ∫ y' in Icc lo hi, |(e : ℝ → ℝ) y'| := by
        rw [intervalIntegral.integral_of_le hle, MeasureTheory.integral_Ioc_eq_integral_Ioo,
          ← MeasureTheory.integral_Icc_eq_integral_Ioo, ← integral_const_mul]
        calc |∫ y' in Icc lo hi, K (y, y') * (e : ℝ → ℝ) y'|
            ≤ ∫ y' in Icc lo hi, |K (y, y') * (e : ℝ → ℝ) y'| := abs_integral_le_integral_abs
          _ ≤ ∫ y' in Icc lo hi, M * |(e : ℝ → ℝ) y'| := by
            refine setIntegral_mono_on ?_ (he_int.norm.const_mul M) measurableSet_Icc fun y' hy' => ?_
            · refine (he_int.norm.const_mul M).mono'
                (((hK_cont.comp (continuous_const.prodMk continuous_id).continuousOn
                  (fun y' hy' => ⟨hy, hy'⟩)).aestronglyMeasurable measurableSet_Icc).mul he_L2.aestronglyMeasurable).norm ?_
              filter_upwards [ae_restrict_mem measurableSet_Icc] with y' hy'
              rw [Real.norm_eq_abs, abs_abs, abs_mul]
              exact mul_le_mul_of_nonneg_right (hM (y, y') ⟨hy, hy'⟩) (abs_nonneg _)
            · rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hM (y, y') ⟨hy, hy'⟩) (abs_nonneg _)
      have hcs : (∫ y' in Icc lo hi, |(e : ℝ → ℝ) y'|) ^ 2 ≤ (hi - lo) * ∫ y' in lo..hi, (e : ℝ → ℝ) y' ^ 2 := by
        have h1_Lp : MemLp (fun _ : ℝ => (1 : ℝ)) 2 (volume.restrict (Icc lo hi)) := memLp_const 1
        have he_abs : MemLp (fun y' => |(e : ℝ → ℝ) y'|) 2 (volume.restrict (Icc lo hi)) := he_L2.norm
        have hcs0 := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm (h1_Lp.toLp _) (he_abs.toLp _)) 2
        rw [sq_abs, mul_pow] at hcs0
        have hin : ⟪h1_Lp.toLp _, he_abs.toLp _⟫ = ∫ y' in Icc lo hi, |(e : ℝ → ℝ) y'| := by
          rw [L2.inner_def]; refine integral_congr_ae ?_
          filter_upwards [h1_Lp.coeFn_toLp, he_abs.coeFn_toLp] with y' h1' h2'
          rw [h1', h2']; simp only [RCLike.inner_apply, conj_trivial, mul_one]
        have hn1 : ‖h1_Lp.toLp _‖ ^ 2 = hi - lo := by
          rw [← real_inner_self_eq_norm_sq, L2.inner_def]
          have hc : (fun y' => ⟪h1_Lp.toLp _ y', h1_Lp.toLp _ y'⟫) =ᵐ[volume.restrict (Icc lo hi)] fun _ => (1 : ℝ) := by
            filter_upwards [h1_Lp.coeFn_toLp] with y' hy'; rw [hy']; simp
          rw [integral_congr_ae hc, setIntegral_const, smul_eq_mul, mul_one, Measure.real,
            Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.2 hle)]
        have hn2 : ‖he_abs.toLp _‖ ^ 2 = ∫ y' in lo..hi, (e : ℝ → ℝ) y' ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, L2.inner_def]
          have hc : (fun y' => ⟪he_abs.toLp _ y', he_abs.toLp _ y'⟫) =ᵐ[volume.restrict (Icc lo hi)]
              fun y' => (e : ℝ → ℝ) y' ^ 2 := by
            filter_upwards [he_abs.coeFn_toLp] with y' hy'
            rw [hy']; simp only [RCLike.inner_apply, conj_trivial, ← sq, sq_abs]
          rw [integral_congr_ae hc, intervalIntegral.integral_of_le hle,
            MeasureTheory.integral_Ioc_eq_integral_Ioo, ← MeasureTheory.integral_Icc_eq_integral_Ioo]
        rwa [hin, hn1, hn2] at hcs0
      have hsq1 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      rw [sq_abs, mul_pow] at hsq1
      exact hsq1.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hcs (sq_nonneg M))
    have hint_sq : IntegrableOn (fun y => (∫ y' in lo..hi, K (y, y') * (e : ℝ → ℝ) y') ^ 2) (Icc lo hi) volume :=
      ((memLp_μEplus_iff.1 (Lp.memLp (symmIntOpCLM hle K hK_cont e))).integrable_sq).congr hae
    have hmono := setIntegral_mono_on hint_sq (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne))
      measurableSet_Icc hpt2
    rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc,
      ENNReal.toReal_ofReal (sub_nonneg.2 hle)] at hmono
    calc 2 * ∫ y in Icc lo hi, (∫ y' in lo..hi, K (y, y') * (e : ℝ → ℝ) y') ^ 2
        ≤ 2 * ((hi - lo) * (M ^ 2 * (hi - lo) * ∫ y' in lo..hi, (e : ℝ → ℝ) y' ^ 2)) :=
          mul_le_mul_of_nonneg_left hmono (by norm_num)
      _ = (M * (hi - lo)) ^ 2 * (2 * ∫ y' in lo..hi, (e : ℝ → ℝ) y' ^ 2) := by ring
      _ = (M * (hi - lo) * ‖e‖) ^ 2 := by rw [← hsq_e]; ring
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (mul_nonneg hM_nn (sub_nonneg.2 hle)) (norm_nonneg _))).1 hsq_out

lemma symmIntOpCLM_inner {lo hi : ℝ} (hle : lo ≤ hi) (K : ℝ × ℝ → ℝ)
    (hK_cont : ContinuousOn K (Icc lo hi ×ˢ Icc lo hi)) (e f : L2Eplus lo hi) :
    ⟪e, symmIntOpCLM hle K hK_cont f⟫ =
      2 * ∫ y in Icc lo hi, ∫ y' in Icc lo hi, K (y, y') * ((e : ℝ → ℝ) y * (f : ℝ → ℝ) y') := by
  rw [L2Eplus_inner_eq hle, intervalIntegral.integral_of_le hle,
    MeasureTheory.integral_Ioc_eq_integral_Ioo, ← MeasureTheory.integral_Icc_eq_integral_Ioo]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [symmIntOpCLM_coeFn hle K hK_cont f] with y hy
  rw [hy, intervalIntegral.integral_of_le hle, MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← MeasureTheory.integral_Icc_eq_integral_Ioo, ← integral_const_mul]
  congr 1; ext y'; ring

lemma symmIntOpCLM_isSymmetric {lo hi : ℝ} (hle : lo ≤ hi) (K : ℝ × ℝ → ℝ)
    (hK_cont : ContinuousOn K (Icc lo hi ×ˢ Icc lo hi))
    (hK_symm : ∀ y y', y ∈ Icc lo hi → y' ∈ Icc lo hi → K (y, y') = K (y', y)) :
    (symmIntOpCLM hle K hK_cont : L2Eplus lo hi →ₗ[ℝ] L2Eplus lo hi).IsSymmetric := by
  intro e f
  simp only [ContinuousLinearMap.coe_coe]
  rw [real_inner_comm, symmIntOpCLM_inner, symmIntOpCLM_inner]
  congr 1
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hK_cont
  have he_int : IntegrableOn (e : ℝ → ℝ) (Icc lo hi) volume := (memLp_μEplus_iff.1 (Lp.memLp e)).integrable one_le_two
  have hf_int : IntegrableOn (f : ℝ → ℝ) (Icc lo hi) volume := (memLp_μEplus_iff.1 (Lp.memLp f)).integrable one_le_two
  let μ := volume.restrict (Icc lo hi)
  have hprod_int : Integrable (fun p : ℝ × ℝ => K p * ((f : ℝ → ℝ) p.1 * (e : ℝ → ℝ) p.2)) (μ.prod μ) := by
    have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ => K p * ((f : ℝ → ℝ) p.1 * (e : ℝ → ℝ) p.2)) (μ.prod μ) := by
      have hKm : AEStronglyMeasurable K (μ.prod μ) := by
        have h := hK_cont.aestronglyMeasurable (μ := volume) (measurableSet_Icc.prod measurableSet_Icc)
        rwa [Measure.volume_eq_prod, ← Measure.prod_restrict] at h
      exact hKm.mul (hf_int.aestronglyMeasurable.comp_fst.mul he_int.aestronglyMeasurable.comp_snd)
    refine ((hf_int.norm.mul_prod he_int.norm).const_mul (max M 0)).mono' hmeas ?_
    have hmem : ∀ᵐ p : ℝ × ℝ ∂(μ.prod μ), p.1 ∈ Icc lo hi ∧ p.2 ∈ Icc lo hi := by
      rw [Measure.ae_prod_iff_ae_ae (measurableSet_Icc.prod measurableSet_Icc)]
      filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
      filter_upwards [ae_restrict_mem measurableSet_Icc] with y' hy'
      exact ⟨hy, hy'⟩
    filter_upwards [hmem] with p hp
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    have hKp : |K p| ≤ max M 0 :=
      (show |K p| ≤ M by simpa [Real.norm_eq_abs] using hM p hp).trans (le_max_left _ _)
    exact mul_le_mul_of_nonneg_right hKp (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  rw [MeasureTheory.integral_integral_swap (f := fun y y' => K (y, y') * ((f : ℝ → ℝ) y * (e : ℝ → ℝ) y')) hprod_int]
  refine setIntegral_congr_fun measurableSet_Icc fun y hy => ?_
  refine setIntegral_congr_fun measurableSet_Icc fun y' hy' => ?_
  rw [hK_symm y' y hy' hy]; ring

/-- Bounded symmetric multiplication CLM on `L2Eplus lo hi` by a continuous function `m`. -/
def multCLM {lo hi : ℝ} (hle : lo ≤ hi) (m : ℝ → ℝ) (hm : ContinuousOn m (Icc lo hi)) :
    L2Eplus lo hi →L[ℝ] L2Eplus lo hi :=
  have hB : ∃ M : ℝ, 0 ≤ M ∧ ∀ y ∈ Icc lo hi, |m y| ≤ M := by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hm
    exact ⟨max M 0, le_max_right _ _, fun y hy =>
      (show |m y| ≤ M by simpa [Real.norm_eq_abs] using hM y hy).trans (le_max_left _ _)⟩
  let M : ℝ := hB.choose
  have hM_nn : 0 ≤ M := hB.choose_spec.1
  have hM : ∀ y ∈ Icc lo hi, |m y| ≤ M := hB.choose_spec.2
  have hmem : ∀ e : L2Eplus lo hi, MemLp (fun y => m y * (e : ℝ → ℝ) y) 2 (μEplus lo hi) := fun e => by
    rw [memLp_μEplus_iff]
    refine ((memLp_μEplus_iff.1 (Lp.memLp e)).norm.const_mul M).mono'
      ((hm.aestronglyMeasurable measurableSet_Icc).mul (memLp_μEplus_iff.1 (Lp.memLp e)).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (hM y hy) (abs_nonneg _)
  LinearMap.mkContinuous
    { toFun := fun e => (hmem e).toLp (fun y => m y * (e : ℝ → ℝ) y)
      map_add' := fun e₁ e₂ => by
        refine L2Eplus.ext ?_
        filter_upwards [ae_μEplus_iff.1 (hmem (e₁ + e₂)).coeFn_toLp,
          ae_μEplus_iff.1 (Lp.coeFn_add ((hmem e₁).toLp _) ((hmem e₂).toLp _)),
          ae_μEplus_iff.1 (hmem e₁).coeFn_toLp, ae_μEplus_iff.1 (hmem e₂).coeFn_toLp,
          ae_μEplus_iff.1 (Lp.coeFn_add e₁ e₂)] with y h1 h2 h3 h4 h5
        rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply]; ring
      map_smul' := fun r e => by
        refine L2Eplus.ext ?_
        filter_upwards [ae_μEplus_iff.1 (hmem (r • e)).coeFn_toLp,
          ae_μEplus_iff.1 (Lp.coeFn_smul r ((hmem e).toLp _)),
          ae_μEplus_iff.1 (hmem e).coeFn_toLp, ae_μEplus_iff.1 (Lp.coeFn_smul r e)] with y h1 h2 h3 h4
        rw [RingHom.id_apply, h1, h2, Pi.smul_apply, smul_eq_mul, h3, h4, Pi.smul_apply, smul_eq_mul]; ring }
    M
    (fun e => by
      have hsq : ‖(hmem e).toLp (fun y => m y * (e : ℝ → ℝ) y)‖ ^ 2 ≤ (M * ‖e‖) ^ 2 := by
        rw [L2Eplus_norm_sq_eq hle, mul_pow, L2Eplus_norm_sq_eq hle,
          intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle,
          MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo,
          ← MeasureTheory.integral_Icc_eq_integral_Ioo, ← MeasureTheory.integral_Icc_eq_integral_Ioo]
        have hae : (fun y => ((hmem e).toLp (fun y => m y * (e : ℝ → ℝ) y) : ℝ → ℝ) y ^ 2) =ᵐ[volume.restrict (Icc lo hi)]
            fun y => (m y * (e : ℝ → ℝ) y) ^ 2 := by
          filter_upwards [ae_μEplus_iff.1 (hmem e).coeFn_toLp] with y hy; rw [hy]
        rw [integral_congr_ae hae,
          show M ^ 2 * (2 * ∫ y in Icc lo hi, (e : ℝ → ℝ) y ^ 2) =
            2 * (M ^ 2 * ∫ y in Icc lo hi, (e : ℝ → ℝ) y ^ 2) by ring]
        conv_rhs => rw [← integral_const_mul]
        refine mul_le_mul_of_nonneg_left (setIntegral_mono_on
          ((memLp_μEplus_iff.1 (hmem e)).integrable_sq)
          ((memLp_μEplus_iff.1 (Lp.memLp e)).integrable_sq.const_mul (M ^ 2))
          measurableSet_Icc fun y hy => by
            rw [mul_pow]
            have hm2 : m y ^ 2 ≤ M ^ 2 := by
              have := pow_le_pow_left₀ (abs_nonneg _) (hM y hy) 2; rwa [sq_abs] at this
            exact mul_le_mul_of_nonneg_right hm2 (sq_nonneg _)) (by norm_num : (0 : ℝ) ≤ 2)
      exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hM_nn (norm_nonneg _))).1 hsq)

lemma multCLM_coeFn {lo hi : ℝ} (hle : lo ≤ hi) (m : ℝ → ℝ) (hm : ContinuousOn m (Icc lo hi))
    (e : L2Eplus lo hi) :
    ((multCLM hle m hm e : L2Eplus lo hi) : ℝ → ℝ) =ᵐ[volume.restrict (Icc lo hi)]
      fun y => m y * (e : ℝ → ℝ) y := by
  dsimp only [multCLM, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  exact ae_μEplus_iff.1 (MemLp.coeFn_toLp _)

lemma multCLM_inner {lo hi : ℝ} (hle : lo ≤ hi) (m : ℝ → ℝ) (hm : ContinuousOn m (Icc lo hi))
    (e f : L2Eplus lo hi) :
    ⟪e, multCLM hle m hm f⟫ = 2 * ∫ y in Icc lo hi, m y * ((e : ℝ → ℝ) y * (f : ℝ → ℝ) y) := by
  rw [L2Eplus_inner_eq hle, intervalIntegral.integral_of_le hle,
    MeasureTheory.integral_Ioc_eq_integral_Ioo, ← MeasureTheory.integral_Icc_eq_integral_Ioo]
  congr 1; refine integral_congr_ae ?_
  filter_upwards [multCLM_coeFn hle m hm f] with y hy; rw [hy]; ring

lemma multCLM_isSymmetric {lo hi : ℝ} (hle : lo ≤ hi) (m : ℝ → ℝ) (hm : ContinuousOn m (Icc lo hi)) :
    (multCLM hle m hm : L2Eplus lo hi →ₗ[ℝ] L2Eplus lo hi).IsSymmetric := fun e f => by
  simp only [ContinuousLinearMap.coe_coe]
  rw [real_inner_comm, multCLM_inner, multCLM_inner]
  congr 1; refine setIntegral_congr_fun measurableSet_Icc fun y _ => by ring

/-- Multiplication by `y` on `E₊ = [lo, hi]`. -/
def opMultY {S : Shear} {c C : ℝ} (hS : GoodShear S c C) :
    L2Eplus S.P.lo S.P.hi →L[ℝ] L2Eplus S.P.lo S.P.hi :=
  multCLM hS.strip.lo_lt_hi.le id continuousOn_id

lemma opMultY_isSymmetric {S : Shear} {c C : ℝ} (hS : GoodShear S c C) :
    (opMultY hS : L2Eplus S.P.lo S.P.hi →ₗ[ℝ] L2Eplus S.P.lo S.P.hi).IsSymmetric :=
  multCLM_isSymmetric hS.strip.lo_lt_hi.le id continuousOn_id

lemma opMultY_form_bounds {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    (e : L2Eplus S.P.lo S.P.hi) :
    S.P.lo * ‖e‖ ^ 2 ≤ ⟪e, opMultY hS e⟫ ∧ ⟪e, opMultY hS e⟫ ≤ S.P.hi * ‖e‖ ^ 2 := by
  have hle := hS.strip.lo_lt_hi.le
  rw [opMultY, multCLM_inner, L2Eplus_norm_sq_eq hle, intervalIntegral.integral_of_le hle,
    MeasureTheory.integral_Ioc_eq_integral_Ioo, ← MeasureTheory.integral_Icc_eq_integral_Ioo]
  have he2 : IntegrableOn (fun y => (e : ℝ → ℝ) y ^ 2) (Icc S.P.lo S.P.hi) volume :=
    (memLp_μEplus_iff.1 (Lp.memLp e)).integrable_sq
  have hid : IntegrableOn (fun y => y * ((e : ℝ → ℝ) y * (e : ℝ → ℝ) y)) (Icc S.P.lo S.P.hi) volume := by
    refine (he2.const_mul S.P.hi).mono'
      (continuous_id.aestronglyMeasurable.mul (he2.aestronglyMeasurable.congr (Eventually.of_forall fun y => sq _))) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (lt_of_lt_of_le hS.strip.lo_pos hy.1),
      ← sq, abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_right hy.2 (sq_nonneg _)
  constructor
  · calc S.P.lo * (2 * ∫ y in Icc S.P.lo S.P.hi, (e : ℝ → ℝ) y ^ 2)
        = 2 * ∫ y in Icc S.P.lo S.P.hi, S.P.lo * (e : ℝ → ℝ) y ^ 2 := by rw [integral_const_mul]; ring
      _ ≤ 2 * ∫ y in Icc S.P.lo S.P.hi, id y * ((e : ℝ → ℝ) y * (e : ℝ → ℝ) y) :=
        mul_le_mul_of_nonneg_left (setIntegral_mono_on (he2.const_mul _) hid measurableSet_Icc fun y hy => by
          dsimp; rw [← sq]; exact mul_le_mul_of_nonneg_right hy.1 (sq_nonneg _)) (by norm_num)
  · calc 2 * ∫ y in Icc S.P.lo S.P.hi, id y * ((e : ℝ → ℝ) y * (e : ℝ → ℝ) y)
        ≤ 2 * ∫ y in Icc S.P.lo S.P.hi, S.P.hi * (e : ℝ → ℝ) y ^ 2 :=
          mul_le_mul_of_nonneg_left (setIntegral_mono_on hid (he2.const_mul _) measurableSet_Icc fun y hy => by
            dsimp; rw [← sq]; exact mul_le_mul_of_nonneg_right hy.2 (sq_nonneg _)) (by norm_num)
      _ = S.P.hi * (2 * ∫ y in Icc S.P.lo S.P.hi, (e : ℝ → ℝ) y ^ 2) := by rw [integral_const_mul]; ring

/-- Joint continuity of `(y, y') ↦ gkerDerivK κ (y ± y')` on `ℝ × ℝ`. -/
lemma continuous_gkerDerivK_pair (κ : ℝ) (s : ℝ) :
    Continuous (fun p : ℝ × ℝ => gkerDerivK κ (p.1 - p.2) + s * gkerDerivK κ (p.1 + p.2)) := by
  have h1 : Continuous (fun v : ℝ => gkerDerivK κ v) := by
    unfold gkerDerivK
    refine continuous_const.mul (continuous_of_dominated (bound := fun u => exp (-u)) ?_ ?_
      (by simpa [IntegrableOn] using integrableOn_exp_mul_Ioi (a := -1) (by norm_num) 0) ?_)
    · intro v
      refine ContinuousOn.aestronglyMeasurable (fun u hu => ?_) measurableSet_Ioi
      have hu0 : u ≠ 0 := ne_of_gt hu
      exact (by fun_prop (disch := positivity) : ContinuousAt (fun x => exp (-x - κ ^ 2 * v ^ 2 / (4 * x))) u).continuousWithinAt
    · intro v
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hu_pos : 0 < u := hu
      rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
      exact exp_le_exp.2 (sub_le_self (-u) (by positivity))
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hu0 : u ≠ 0 := ne_of_gt hu
      exact by fun_prop (disch := positivity)
  exact (h1.comp (continuous_fst.sub continuous_snd)).add
    (continuous_const.mul (h1.comp (continuous_fst.add continuous_snd)))

/-- The operator `φ * (-κ ∂_κ G_κ^{ev}) * φ` on `L2Eplus S.P.lo S.P.hi` (nonnegative, bounded). -/
def opGevDerivK {S : Shear} {c C : ℝ} (hS : GoodShear S c C) (κ : ℝ) :
    L2Eplus S.P.lo S.P.hi →L[ℝ] L2Eplus S.P.lo S.P.hi :=
  symmIntOpCLM hS.strip.lo_lt_hi.le
    (fun p => S.P.φ p.1 * (gkerDerivK κ (p.1 - p.2) + gkerDerivK κ (p.1 + p.2)) * S.P.φ p.2)
    (((hS.strip.φ_smooth.continuous.comp continuous_fst).mul
      (by simpa using continuous_gkerDerivK_pair κ 1)).mul
      (hS.strip.φ_smooth.continuous.comp continuous_snd)).continuousOn

/-- The operator `φ * (-κ ∂_κ G_κ^{od}) * φ` on `L2Eplus S.P.lo S.P.hi` (nonnegative, bounded by
`O(min 1 (κ² ℓ_κ))`). -/
def opGodDerivK {S : Shear} {c C : ℝ} (hS : GoodShear S c C) (κ : ℝ) :
    L2Eplus S.P.lo S.P.hi →L[ℝ] L2Eplus S.P.lo S.P.hi :=
  symmIntOpCLM hS.strip.lo_lt_hi.le
    (fun p => S.P.φ p.1 * (gkerDerivK κ (p.1 - p.2) - gkerDerivK κ (p.1 + p.2)) * S.P.φ p.2)
    (((hS.strip.φ_smooth.continuous.comp continuous_fst).mul
      (by simpa [sub_eq_add_neg] using continuous_gkerDerivK_pair κ (-1))).mul
      (hS.strip.φ_smooth.continuous.comp continuous_snd)).continuousOn

lemma continuous_comp_triple_sub {F : ℝ × ℝ → ℝ} (hF : Continuous F) :
    Continuous (fun q : ℝ × (ℝ × ℝ) => F (q.1, q.2.1 - q.2.2)) :=
  hF.comp (by fun_prop : Continuous fun q : ℝ × (ℝ × ℝ) => (q.1, q.2.1 - q.2.2))

lemma continuous_comp_triple_add {F : ℝ × ℝ → ℝ} (hF : Continuous F) :
    Continuous (fun q : ℝ × (ℝ × ℝ) => F (q.1, q.2.1 + q.2.2)) :=
  hF.comp (by fun_prop : Continuous fun q : ℝ × (ℝ × ℝ) => (q.1, q.2.1 + q.2.2))

lemma continuous_gkerDerivK_joint : Continuous (fun q : ℝ × ℝ => gkerDerivK q.1 q.2) := by
  unfold gkerDerivK
  refine continuous_const.mul (continuous_of_dominated (bound := fun u => exp (-u)) ?_ ?_
    (by simpa [IntegrableOn] using integrableOn_exp_mul_Ioi (a := -1) (by norm_num) 0) ?_)
  · intro q
    refine ContinuousOn.aestronglyMeasurable (fun u hu => ?_) measurableSet_Ioi
    have hu0 : u ≠ 0 := ne_of_gt hu
    exact (by fun_prop (disch := positivity) : ContinuousAt (fun x => exp (-x - q.1 ^ 2 * q.2 ^ 2 / (4 * x))) u).continuousWithinAt
  · intro q
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu_pos : 0 < u := hu
    rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
    exact exp_le_exp.2 (sub_le_self (-u) (by positivity))
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu0 : u ≠ 0 := ne_of_gt hu
    exact by fun_prop (disch := positivity)

lemma opGevDerivK_isSymmetric {S : Shear} {c C : ℝ} (hS : GoodShear S c C) (κ : ℝ) :
    (opGevDerivK hS κ : L2Eplus S.P.lo S.P.hi →ₗ[ℝ] L2Eplus S.P.lo S.P.hi).IsSymmetric := by
  refine symmIntOpCLM_isSymmetric _ _ _ fun y y' _ _ => ?_
  rw [show y - y' = -(y' - y) by ring, gkerDerivK_neg, add_comm y y']; ring

lemma opGodDerivK_isSymmetric {S : Shear} {c C : ℝ} (hS : GoodShear S c C) (κ : ℝ) :
    (opGodDerivK hS κ : L2Eplus S.P.lo S.P.hi →ₗ[ℝ] L2Eplus S.P.lo S.P.hi).IsSymmetric := by
  refine symmIntOpCLM_isSymmetric _ _ _ fun y y' _ _ => ?_
  rw [show y - y' = -(y' - y) by ring, gkerDerivK_neg, add_comm y y']; ring

/-- Positive-semidefiniteness of `opGevDerivK` (`s = 1`) and `opGodDerivK` (`s = -1`) from
`gaussian_sym_quad_nonneg` (`GkerPos.lean`). -/
lemma gkerDerivK_sym_quad_nonneg {lo hi κ : ℝ} (hκ : 0 < κ) (s : ℝ) (hs : s = 1 ∨ s = -1)
    {F : ℝ → ℝ} (hF : IntegrableOn F (Icc lo hi) volume) :
    0 ≤ ∫ y in Icc lo hi, ∫ y' in Icc lo hi,
      (gkerDerivK κ (y - y') + s * gkerDerivK κ (y + y')) * (F y * F y') := by
  let μ := volume.restrict (Icc lo hi)
  let μI := volume.restrict (Ioi (0 : ℝ))
  let Φ : (ℝ × ℝ) × ℝ → ℝ := fun q =>
    (exp (-q.2 - κ ^ 2 * (q.1.1 - q.1.2) ^ 2 / (4 * q.2)) +
      s * exp (-q.2 - κ ^ 2 * (q.1.1 + q.1.2) ^ 2 / (4 * q.2))) * (F q.1.1 * F q.1.2)
  have hΦ_meas : AEStronglyMeasurable Φ ((μ.prod μ).prod μI) := by
    have hcont : ContinuousOn (fun q : (ℝ × ℝ) × ℝ =>
        exp (-q.2 - κ ^ 2 * (q.1.1 - q.1.2) ^ 2 / (4 * q.2)) +
        s * exp (-q.2 - κ ^ 2 * (q.1.1 + q.1.2) ^ 2 / (4 * q.2))) (univ ×ˢ Ioi (0 : ℝ)) := by
      intro q hq
      have hq0 : q.2 ≠ 0 := ne_of_gt hq.2
      exact (by fun_prop (disch := positivity) : ContinuousAt _ q).continuousWithinAt
    have hsm : AEStronglyMeasurable (fun q : (ℝ × ℝ) × ℝ =>
        exp (-q.2 - κ ^ 2 * (q.1.1 - q.1.2) ^ 2 / (4 * q.2)) +
        s * exp (-q.2 - κ ^ 2 * (q.1.1 + q.1.2) ^ 2 / (4 * q.2))) ((μ.prod μ).prod μI) := by
      have h1 := hcont.aestronglyMeasurable (μ := (μ.prod μ).prod volume) (MeasurableSet.univ.prod measurableSet_Ioi)
      rwa [← Measure.prod_restrict, Measure.restrict_univ] at h1
    exact hsm.mul ((hF.aestronglyMeasurable.comp_fst.comp_fst).mul (hF.aestronglyMeasurable.comp_snd.comp_fst))
  have hs_abs : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hΦ_int : Integrable Φ ((μ.prod μ).prod μI) := by
    have hdom : Integrable (fun q : (ℝ × ℝ) × ℝ => (2 * (|F q.1.1| * |F q.1.2|)) * exp (-q.2)) ((μ.prod μ).prod μI) :=
      ((hF.norm.mul_prod hF.norm).const_mul 2).mul_prod
        (by simpa [IntegrableOn] using integrableOn_exp_mul_Ioi (a := -1) (by norm_num) 0)
    refine hdom.mono' hΦ_meas ?_
    have hmem : ∀ᵐ q : (ℝ × ℝ) × ℝ ∂((μ.prod μ).prod μI), q.1 ∈ (univ : Set (ℝ × ℝ)) ∧ q.2 ∈ Ioi (0 : ℝ) := by
      rw [Measure.ae_prod_iff_ae_ae (MeasurableSet.univ.prod measurableSet_Ioi)]
      filter_upwards with _
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu; exact ⟨trivial, hu⟩
    filter_upwards [hmem] with q hq
    have hq_pos : 0 < q.2 := hq.2
    dsimp [Φ]
    rw [abs_mul, abs_mul]
    have h1 : exp (-q.2 - κ ^ 2 * (q.1.1 - q.1.2) ^ 2 / (4 * q.2)) ≤ exp (-q.2) :=
      exp_le_exp.2 (sub_le_self (-q.2) (by positivity))
    have h2 : exp (-q.2 - κ ^ 2 * (q.1.1 + q.1.2) ^ 2 / (4 * q.2)) ≤ exp (-q.2) :=
      exp_le_exp.2 (sub_le_self (-q.2) (by positivity))
    have htri : |exp (-q.2 - κ ^ 2 * (q.1.1 - q.1.2) ^ 2 / (4 * q.2)) +
        s * exp (-q.2 - κ ^ 2 * (q.1.1 + q.1.2) ^ 2 / (4 * q.2))| ≤ 2 * exp (-q.2) := by
      calc |exp _ + s * exp _| ≤ |exp _| + |s * exp _| := abs_add_le _ _
        _ = exp _ + exp _ := by rw [abs_mul, hs_abs, one_mul, abs_of_pos (exp_pos _), abs_of_pos (exp_pos _)]
        _ ≤ 2 * exp (-q.2) := by linarith
    calc |exp _ + s * exp _| * (|F q.1.1| * |F q.1.2|)
        ≤ (2 * exp (-q.2)) * (|F q.1.1| * |F q.1.2|) :=
          mul_le_mul_of_nonneg_right htri (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      _ = 2 * (|F q.1.1| * |F q.1.2|) * exp (-q.2) := by ring
  have hinner : ∀ p : ℝ × ℝ,
      π⁻¹ * (∫ u in Ioi (0 : ℝ), Φ (p, u)) =
      (gkerDerivK κ (p.1 - p.2) + s * gkerDerivK κ (p.1 + p.2)) * (F p.1 * F p.2) := by
    intro p
    dsimp [Φ, gkerDerivK]
    rw [integral_mul_const, integral_add (gkerDerivK_integrand_integrable κ (p.1 - p.2))
      ((gkerDerivK_integrand_integrable κ (p.1 + p.2)).const_mul s), integral_const_mul]
    ring
  have heq : (∫ y in Icc lo hi, ∫ y' in Icc lo hi,
      (gkerDerivK κ (y - y') + s * gkerDerivK κ (y + y')) * (F y * F y')) =
      π⁻¹ * ∫ u in Ioi (0 : ℝ), ∫ p : ℝ × ℝ, Φ (p, u) ∂(μ.prod μ) := by
    have hswap := MeasureTheory.integral_integral_swap (f := fun p u => Φ (p, u)) hΦ_int
    rw [← hswap, ← integral_const_mul]
    have hprod_eq : (∫ p : ℝ × ℝ, π⁻¹ * (∫ u in Ioi (0 : ℝ), Φ (p, u)) ∂(μ.prod μ)) =
        ∫ y in Icc lo hi, ∫ y' in Icc lo hi,
          (gkerDerivK κ (y - y') + s * gkerDerivK κ (y + y')) * (F y * F y') := by
      simp_rw [hinner]
      have hint_p : Integrable (fun p : ℝ × ℝ => (gkerDerivK κ (p.1 - p.2) + s * gkerDerivK κ (p.1 + p.2)) * (F p.1 * F p.2))
          (μ.prod μ) := (hΦ_int.integral_prod_left.const_mul π⁻¹).congr (Eventually.of_forall hinner)
      exact MeasureTheory.integral_prod _ hint_p
    rw [← hprod_eq]
  rw [heq]
  refine mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioi fun u hu => ?_)
  have hu_pos : 0 < u := hu
  have hΦ_u : Integrable (fun p : ℝ × ℝ => Φ (p, u)) (μ.prod μ) := by
    have hdom : Integrable (fun p : ℝ × ℝ => (2 * exp (-u)) * (|F p.1| * |F p.2|)) (μ.prod μ) :=
      (hF.norm.mul_prod hF.norm).const_mul (2 * exp (-u))
    refine hdom.mono' ?_ ?_
    · have hc : Continuous (fun p : ℝ × ℝ =>
          exp (-u - κ ^ 2 * (p.1 - p.2) ^ 2 / (4 * u)) + s * exp (-u - κ ^ 2 * (p.1 + p.2) ^ 2 / (4 * u))) := by
        have hu0 : u ≠ 0 := hu_pos.ne'
        fun_prop (disch := positivity)
      exact hc.aestronglyMeasurable.mul (hF.aestronglyMeasurable.comp_fst.mul hF.aestronglyMeasurable.comp_snd)
    · filter_upwards with p
      dsimp [Φ]
      rw [abs_mul, abs_mul]
      have h1 : exp (-u - κ ^ 2 * (p.1 - p.2) ^ 2 / (4 * u)) ≤ exp (-u) :=
        exp_le_exp.2 (sub_le_self (-u) (by positivity))
      have h2 : exp (-u - κ ^ 2 * (p.1 + p.2) ^ 2 / (4 * u)) ≤ exp (-u) :=
        exp_le_exp.2 (sub_le_self (-u) (by positivity))
      have htri : |exp (-u - κ ^ 2 * (p.1 - p.2) ^ 2 / (4 * u)) +
          s * exp (-u - κ ^ 2 * (p.1 + p.2) ^ 2 / (4 * u))| ≤ 2 * exp (-u) := by
        calc |exp _ + s * exp _| ≤ |exp _| + |s * exp _| := abs_add_le _ _
          _ = exp _ + exp _ := by rw [abs_mul, hs_abs, one_mul, abs_of_pos (exp_pos _), abs_of_pos (exp_pos _)]
          _ ≤ 2 * exp (-u) := by linarith
      exact mul_le_mul_of_nonneg_right htri (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  rw [MeasureTheory.integral_prod _ hΦ_u]
  have hfac : (∫ y in Icc lo hi, ∫ y' in Icc lo hi, Φ ((y, y'), u)) =
      exp (-u) * ∫ y in Icc lo hi, ∫ y' in Icc lo hi,
        (exp (-((y - y') ^ 2 / (4 * u / κ ^ 2))) + s * exp (-((y + y') ^ 2 / (4 * u / κ ^ 2)))) * (F y * F y') := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Icc fun y _ => ?_
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Icc fun y' _ => ?_
    dsimp [Φ]
    have h1 : -u - κ ^ 2 * (y - y') ^ 2 / (4 * u) = -u + -((y - y') ^ 2 / (4 * u / κ ^ 2)) := by
      field_simp [hκ.ne', hu_pos.ne']; ring
    have h2 : -u - κ ^ 2 * (y + y') ^ 2 / (4 * u) = -u + -((y + y') ^ 2 / (4 * u / κ ^ 2)) := by
      field_simp [hκ.ne', hu_pos.ne']; ring
    rw [h1, h2, exp_add, exp_add]; ring
  rw [hfac]
  exact mul_nonneg (exp_pos _).le (gaussian_sym_quad_nonneg (by positivity : 0 < 4 * u / κ ^ 2) s hs hF)

lemma opGevDerivK_nonneg {S : Shear} {c C : ℝ} (hS : GoodShear S c C) {κ : ℝ} (hκ : 0 < κ)
    (e : L2Eplus S.P.lo S.P.hi) :
    0 ≤ ⟪e, opGevDerivK hS κ e⟫ := by
  rw [opGevDerivK, symmIntOpCLM_inner]
  have hF : IntegrableOn (fun y => S.P.φ y * (e : ℝ → ℝ) y) (Icc S.P.lo S.P.hi) volume := by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc S.P.lo S.P.hi)
      hS.strip.φ_smooth.continuous.continuousOn
    refine (((memLp_μEplus_iff.1 (Lp.memLp e)).integrable one_le_two).norm.const_mul (max M 0)).mono'
      (hS.strip.φ_smooth.continuous.aestronglyMeasurable.mul (memLp_μEplus_iff.1 (Lp.memLp e)).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right
      ((show |S.P.φ y| ≤ M by simpa [Real.norm_eq_abs] using hM y hy).trans (le_max_left _ _)) (abs_nonneg _)
  have hnn := gkerDerivK_sym_quad_nonneg hκ 1 (Or.inl rfl) hF
  refine mul_nonneg (by norm_num) ?_
  refine le_trans hnn (le_of_eq ?_)
  refine setIntegral_congr_fun measurableSet_Icc fun y _ => ?_
  refine setIntegral_congr_fun measurableSet_Icc fun y' _ => by ring

lemma opGodDerivK_nonneg {S : Shear} {c C : ℝ} (hS : GoodShear S c C) {κ : ℝ} (hκ : 0 < κ)
    (e : L2Eplus S.P.lo S.P.hi) :
    0 ≤ ⟪e, opGodDerivK hS κ e⟫ := by
  rw [opGodDerivK, symmIntOpCLM_inner]
  have hF : IntegrableOn (fun y => S.P.φ y * (e : ℝ → ℝ) y) (Icc S.P.lo S.P.hi) volume := by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc S.P.lo S.P.hi)
      hS.strip.φ_smooth.continuous.continuousOn
    refine (((memLp_μEplus_iff.1 (Lp.memLp e)).integrable one_le_two).norm.const_mul (max M 0)).mono'
      (hS.strip.φ_smooth.continuous.aestronglyMeasurable.mul (memLp_μEplus_iff.1 (Lp.memLp e)).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right
      ((show |S.P.φ y| ≤ M by simpa [Real.norm_eq_abs] using hM y hy).trans (le_max_left _ _)) (abs_nonneg _)
  have hnn := gkerDerivK_sym_quad_nonneg hκ (-1) (Or.inr rfl) hF
  refine mul_nonneg (by norm_num) ?_
  refine le_trans hnn (le_of_eq ?_)
  refine setIntegral_congr_fun measurableSet_Icc fun y _ => ?_
  refine setIntegral_congr_fun measurableSet_Icc fun y' _ => by ring

/-- Uniform operator norm bounds on `opGevDerivK` (`≤ C`) and `opGodDerivK` (`≤ C * min 1 (κ² ℓ_κ)`),
giving `(e:decreasing)` (`sqg.tex` l.1631–1636). -/
theorem opGevDerivK_opNorm_le {S : Shear} {c C : ℝ} (hS : GoodShear S c C) :
    ∃ M_ev : ℝ, 0 ≤ M_ev ∧ ∀ κ : ℝ, ‖opGevDerivK hS κ‖ ≤ M_ev := by
  obtain ⟨Mφ, hMφ⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc S.P.lo S.P.hi)
    hS.strip.φ_smooth.continuous.continuousOn
  set M0 : ℝ := max Mφ 0
  refine ⟨M0 ^ 2 * (2 * π⁻¹) * (S.P.hi - S.P.lo), by have := hS.strip.lo_lt_hi; positivity, fun κ => ?_⟩
  refine symmIntOpCLM_opNorm_le hS.strip.lo_lt_hi.le _ _ (by positivity) fun p hp => ?_
  have h1 : |S.P.φ p.1| ≤ M0 := (show |S.P.φ p.1| ≤ Mφ by simpa [Real.norm_eq_abs] using hMφ p.1 hp.1).trans (le_max_left _ _)
  have h2 : |S.P.φ p.2| ≤ M0 := (show |S.P.φ p.2| ≤ Mφ by simpa [Real.norm_eq_abs] using hMφ p.2 hp.2).trans (le_max_left _ _)
  have h3 : |gkerDerivK κ (p.1 - p.2) + gkerDerivK κ (p.1 + p.2)| ≤ 2 * π⁻¹ := by
    rw [abs_of_nonneg (add_nonneg (gkerDerivK_nonneg _ _) (gkerDerivK_nonneg _ _))]
    linarith [gkerDerivK_le κ (p.1 - p.2), gkerDerivK_le κ (p.1 + p.2)]
  rw [abs_mul, abs_mul]
  calc |S.P.φ p.1| * |gkerDerivK κ (p.1 - p.2) + gkerDerivK κ (p.1 + p.2)| * |S.P.φ p.2|
      ≤ M0 * (2 * π⁻¹) * M0 := mul_le_mul (mul_le_mul h1 h3 (abs_nonneg _) (le_max_right _ _)) h2 (abs_nonneg _) (by positivity)
    _ = M0 ^ 2 * (2 * π⁻¹) := by ring

theorem opGodDerivK_opNorm_le {S : Shear} {c C : ℝ} (hS : GoodShear S c C) :
    ∃ M_od : ℝ, 0 ≤ M_od ∧ ∀ {κ : ℝ}, 0 < κ →
      ‖opGodDerivK hS κ‖ ≤ M_od * min 1 (κ ^ 2 * ellRaw κ) := by
  obtain ⟨Mφ, hMφ⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc S.P.lo S.P.hi)
    hS.strip.φ_smooth.continuous.continuousOn
  set M0 : ℝ := max Mφ 0
  have h2hi : 0 < 2 * S.P.hi := by linarith [hS.strip.lo_pos, hS.strip.lo_lt_hi]
  obtain ⟨C_R, hCR_nn, hCR⟩ := gkerDerivK_sub_inv_pi_uniform h2hi
  set M_od : ℝ := M0 ^ 2 * max π⁻¹ (2 * C_R) * (S.P.hi - S.P.lo)
  refine ⟨M_od, by have := hS.strip.lo_lt_hi; positivity, fun {κ} hκ => ?_⟩
  have hmin_nn : 0 ≤ min 1 (κ ^ 2 * ellRaw κ) := le_min zero_le_one (mul_nonneg (sq_nonneg _) (ellRaw_pos κ).le)
  have hbd : ∀ p ∈ Icc S.P.lo S.P.hi ×ˢ Icc S.P.lo S.P.hi,
      |S.P.φ p.1 * (gkerDerivK κ (p.1 - p.2) - gkerDerivK κ (p.1 + p.2)) * S.P.φ p.2| ≤
        M0 ^ 2 * max π⁻¹ (2 * C_R) * min 1 (κ ^ 2 * ellRaw κ) := by
    intro p hp
    have h1 : |S.P.φ p.1| ≤ M0 := (show |S.P.φ p.1| ≤ Mφ by simpa [Real.norm_eq_abs] using hMφ p.1 hp.1).trans (le_max_left _ _)
    have h2 : |S.P.φ p.2| ≤ M0 := (show |S.P.φ p.2| ≤ Mφ by simpa [Real.norm_eq_abs] using hMφ p.2 hp.2).trans (le_max_left _ _)
    have hsub_le1 : |gkerDerivK κ (p.1 - p.2) - gkerDerivK κ (p.1 + p.2)| ≤ π⁻¹ := by
      rw [abs_le]; constructor <;>
        linarith [gkerDerivK_nonneg κ (p.1 - p.2), gkerDerivK_le κ (p.1 - p.2),
          gkerDerivK_nonneg κ (p.1 + p.2), gkerDerivK_le κ (p.1 + p.2)]
    have hsub_le2 : |gkerDerivK κ (p.1 - p.2) - gkerDerivK κ (p.1 + p.2)| ≤ 2 * C_R * (κ ^ 2 * ellRaw κ) := by
      have hv1 : |p.1 - p.2| ≤ 2 * S.P.hi := by
        rw [abs_le]; constructor <;> linarith [hp.1.1, hp.1.2, hp.2.1, hp.2.2, hS.strip.lo_pos]
      have hv2 : |p.1 + p.2| ≤ 2 * S.P.hi := by
        rw [abs_le]; constructor <;> linarith [hp.1.1, hp.1.2, hp.2.1, hp.2.2, hS.strip.lo_pos]
      have hb1 := hCR hκ hv1
      have hb2 := hCR hκ hv2
      have hnn1 : 0 ≤ π⁻¹ - gkerDerivK κ (p.1 - p.2) := sub_nonneg.2 (gkerDerivK_le _ _)
      have hnn2 : 0 ≤ π⁻¹ - gkerDerivK κ (p.1 + p.2) := sub_nonneg.2 (gkerDerivK_le _ _)
      have hrew : gkerDerivK κ (p.1 - p.2) - gkerDerivK κ (p.1 + p.2) =
          (π⁻¹ - gkerDerivK κ (p.1 + p.2)) - (π⁻¹ - gkerDerivK κ (p.1 - p.2)) := by ring
      rw [hrew, abs_le]
      unfold ellRaw; constructor <;> linarith
    have hsub_min : |gkerDerivK κ (p.1 - p.2) - gkerDerivK κ (p.1 + p.2)| ≤
        max π⁻¹ (2 * C_R) * min 1 (κ ^ 2 * ellRaw κ) := by
      rcases le_or_gt 1 (κ ^ 2 * ellRaw κ) with hle | hlt
      · rw [min_eq_left hle, mul_one]; exact hsub_le1.trans (le_max_left _ _)
      · rw [min_eq_right hlt.le]
        exact hsub_le2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (mul_nonneg (sq_nonneg _) (ellRaw_pos κ).le))
    rw [abs_mul, abs_mul]
    calc |S.P.φ p.1| * |gkerDerivK κ (p.1 - p.2) - gkerDerivK κ (p.1 + p.2)| * |S.P.φ p.2|
        ≤ M0 * (max π⁻¹ (2 * C_R) * min 1 (κ ^ 2 * ellRaw κ)) * M0 :=
          mul_le_mul (mul_le_mul h1 hsub_min (abs_nonneg _) (le_max_right _ _)) h2 (abs_nonneg _) (by positivity)
      _ = M0 ^ 2 * max π⁻¹ (2 * C_R) * min 1 (κ ^ 2 * ellRaw κ) := by ring
  have hnorm : ‖opGodDerivK hS κ‖ ≤
      M0 ^ 2 * max π⁻¹ (2 * C_R) * min 1 (κ ^ 2 * ellRaw κ) * (S.P.hi - S.P.lo) :=
    symmIntOpCLM_opNorm_le hS.strip.lo_lt_hi.le _ _ (by positivity) hbd
  calc ‖opGodDerivK hS κ‖ ≤ M0 ^ 2 * max π⁻¹ (2 * C_R) * min 1 (κ ^ 2 * ellRaw κ) * (S.P.hi - S.P.lo) := hnorm
    _ = M_od * min 1 (κ ^ 2 * ellRaw κ) := by dsimp [M_od]; ring

lemma stripU_contDiff {P : Profile} (hP : P.IsStrip) : ContDiff ℝ ∞ (stripU P) := by
  have hp_cd : ContDiff ℝ ∞ P.p := by
    have heq : P.p = fun y => -(deriv P.b y) := by ext y; linarith [hP.b_deriv y]
    rw [heq]
    have hd : ContDiff ℝ ∞ (deriv P.b) :=
      contDiff_infty.2 fun n =>
        (contDiff_succ_iff_deriv.1 (hP.b_smooth.of_le (by exact_mod_cast le_top))).2.2
    exact hd.neg
  have hp_supp : ∀ z, z ∉ Icc (-P.hi) P.hi → P.p z = 0 := by
    intro z hz
    unfold Profile.p
    have hφ0 : P.φ z = 0 := by
      rcases le_or_gt 0 z with h0 | h0
      · exact hP.φ_zero z h0 fun hm => hz ⟨by linarith [hP.lo_pos, hP.lo_lt_hi, hm.1], hm.2.le⟩
      · rw [← hP.φ_even]; exact hP.φ_zero (-z) (by linarith) fun hm => hz ⟨by linarith [hm.2], by linarith [hP.lo_pos, hP.lo_lt_hi, hm.1]⟩
    simp [hφ0]
  exact logConv_contDiff (lt_trans hP.lo_pos hP.lo_lt_hi) hp_cd hp_supp

/-- Normalization of `S.u = S.P.φ / √S.P.normSqφ`: `S.L2 S.u` and `S.ip S.u S.u = 1`. -/
lemma shear_u_L2 {S : Shear} {c C : ℝ} (hS : GoodShear S c C) : S.L2 S.u := by
  unfold Shear.L2 Profile.Eplus Shear.u
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc S.P.lo S.P.hi)
    hS.strip.φ_smooth.continuous.continuousOn
  have hφ_L2 : MemLp S.P.φ 2 (volume.restrict (Icc S.P.lo S.P.hi)) :=
    MemLp.of_bound (hS.strip.φ_smooth.continuous.continuousOn.aestronglyMeasurable measurableSet_Icc)
      (max M 0) (by
        filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
        exact (show |S.P.φ y| ≤ M by simpa [Real.norm_eq_abs] using hM y hy).trans (le_max_left _ _))
  simpa [div_eq_mul_inv] using hφ_L2.mul_const (√S.P.normSqφ)⁻¹

lemma shear_normSqφ_pos {S : Shear} {c C : ℝ} (hS : GoodShear S c C) : 0 < S.P.normSqφ := by
  have hle := hS.strip.lo_lt_hi.le
  unfold Profile.normSqφ
  have hpos : 0 < ∫ y in S.P.lo..S.P.hi, S.P.φ y ^ 2 := by
    rw [intervalIntegral.integral_of_le hle]
    have hc : ContinuousOn (fun y => S.P.φ y ^ 2) (Icc S.P.lo S.P.hi) :=
      (hS.strip.φ_smooth.continuous.pow 2).continuousOn
    have hmid_mem : (S.P.lo + S.P.hi) / 2 ∈ Ioo S.P.lo S.P.hi :=
      ⟨by linarith [hS.strip.lo_lt_hi], by linarith [hS.strip.lo_lt_hi]⟩
    have hmid_pos : 0 < S.P.φ ((S.P.lo + S.P.hi) / 2) ^ 2 :=
      sq_pos_of_pos (hS.strip.φ_pos _ hmid_mem)
    rw [MeasureTheory.integral_Ioc_eq_integral_Ioo (μ := volume)]
    exact (MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae
      (Eventually.of_forall fun _ => sq_nonneg _)
      (hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self)).2 (by
        have hopen : IsOpen (Function.support (fun y => S.P.φ y ^ 2) ∩ Ioo S.P.lo S.P.hi) :=
          (isOpen_ne_fun (hS.strip.φ_smooth.continuous.pow 2) continuous_const).inter isOpen_Ioo
        exact hopen.measure_pos volume ⟨(S.P.lo + S.P.hi) / 2, hmid_pos.ne', hmid_mem⟩)
  linarith

lemma shear_u_ip {S : Shear} {c C : ℝ} (hS : GoodShear S c C) : S.ip S.u S.u = 1 := by
  have hns := shear_normSqφ_pos hS
  unfold Shear.ip Shear.u
  have h1 : (fun y => S.P.φ y / √S.P.normSqφ * (S.P.φ y / √S.P.normSqφ)) =
      fun y => (S.P.normSqφ)⁻¹ * (S.P.φ y ^ 2) := by
    ext y; rw [div_mul_div_comm, mul_self_sqrt hns.le, sq]; ring
  rw [h1, intervalIntegral.integral_const_mul]
  unfold Profile.normSqφ at hns ⊢
  have hpos_i : 0 < ∫ y in S.P.lo..S.P.hi, S.P.φ y ^ 2 := by linarith
  field_simp [hpos_i.ne']

/-- Bounded self-adjoint operator `𝒟(κ, B)` on `L2Eplus S.P.lo S.P.hi`, built directly from
`S.BlocksAt` (Lemma `l:blocks`) so no singular-kernel duplication is needed. -/
def opDCLM {S : Shear} {c C : ℝ} (hS : GoodShear S c C) {κ B : ℝ} (hκ : 0 < κ) (hB : 0 ≤ B) :
    L2Eplus S.P.lo S.P.hi →L[ℝ] L2Eplus S.P.lo S.P.hi :=
  have hblk := hS.blocks κ B hκ hB
  have hle := hS.strip.lo_lt_hi.le
  have hu_L2 : S.L2 S.u := shear_u_L2 hS
  have hu_ip : S.ip S.u S.u = 1 := shear_u_ip hS
  let M_D : ℝ := (1 + B) * (max C 0 + max (S.mstar κ B) 0)
  have hMD_nn : 0 ≤ M_D := by positivity
  have hmem : ∀ e : L2Eplus S.P.lo S.P.hi, MemLp (S.opD κ B (e : ℝ → ℝ)) 2 (μEplus S.P.lo S.P.hi) :=
    fun e => memLp_μEplus_iff.2 (hblk.D_L2 _ (L2Eplus_is_L2 e))
  have hnorm_bd : ∀ e : L2Eplus S.P.lo S.P.hi, ‖(hmem e).toLp (S.opD κ B (e : ℝ → ℝ))‖ ≤ M_D * ‖e‖ := by
    intro e
    set De := (hmem e).toLp (S.opD κ B (e : ℝ → ℝ))
    by_cases hDe : ‖De‖ = 0
    · rw [hDe]; exact mul_nonneg hMD_nn (norm_nonneg _)
    · have hDe_pos : 0 < ‖De‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hDe)
      have hip_eq : S.ip (De : ℝ → ℝ) (S.opD κ B (e : ℝ → ℝ)) = ‖De‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, L2Eplus_inner_eq_ip hS]
        unfold Shear.ip; congr 1
        rw [intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle,
          MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo,
          ← MeasureTheory.integral_Icc_eq_integral_Ioo, ← MeasureTheory.integral_Icc_eq_integral_Ioo]
        refine integral_congr_ae ?_
        filter_upwards [ae_μEplus_iff.1 (hmem e).coeFn_toLp] with y hy; rw [hy]
      have hAb := hblk.A_bound (e : ℝ → ℝ) (De : ℝ → ℝ) (L2Eplus_is_L2 e) (L2Eplus_is_L2 De)
      have he_ip : S.ip (e : ℝ → ℝ) (e : ℝ → ℝ) = ‖e‖ ^ 2 := by
        rw [← L2Eplus_inner_eq_ip hS, real_inner_self_eq_norm_sq]
      have hDe_ip : S.ip (De : ℝ → ℝ) (De : ℝ → ℝ) = ‖De‖ ^ 2 := by
        rw [← L2Eplus_inner_eq_ip hS, real_inner_self_eq_norm_sq]
      rw [hip_eq, he_ip, hDe_ip, sqrt_sq (norm_nonneg _), sqrt_sq (norm_nonneg _)] at hAb
      have hcs_e : |S.ip S.u (e : ℝ → ℝ)| ≤ ‖e‖ := by
        have h1 := abs_real_inner_le_norm (L2Eplus.ofL2 hu_L2) e
        have hu_n : ‖L2Eplus.ofL2 hu_L2‖ = 1 := by
          have hsq : ‖L2Eplus.ofL2 hu_L2‖ ^ 2 = 1 := by
            rw [← real_inner_self_eq_norm_sq, L2Eplus_inner_eq_ip hS]
            have hc : S.ip (L2Eplus.ofL2 hu_L2 : ℝ → ℝ) (L2Eplus.ofL2 hu_L2 : ℝ → ℝ) = S.ip S.u S.u := by
              unfold Shear.ip; congr 1
              rw [intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle,
                MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo,
                ← MeasureTheory.integral_Icc_eq_integral_Ioo, ← MeasureTheory.integral_Icc_eq_integral_Ioo]
              refine integral_congr_ae ?_
              filter_upwards [L2Eplus.coeFn_ofL2 hu_L2] with y hy; rw [hy]
            rw [hc, hu_ip]
          nlinarith [norm_nonneg (L2Eplus.ofL2 hu_L2)]
        have hin : ⟪L2Eplus.ofL2 hu_L2, e⟫ = S.ip S.u (e : ℝ → ℝ) := by
          rw [L2Eplus_inner_eq_ip hS]; unfold Shear.ip; congr 1
          rw [intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle,
            MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo,
            ← MeasureTheory.integral_Icc_eq_integral_Ioo, ← MeasureTheory.integral_Icc_eq_integral_Ioo]
          refine integral_congr_ae ?_
          filter_upwards [L2Eplus.coeFn_ofL2 hu_L2] with y hy; rw [hy]
        rwa [hin, hu_n, one_mul] at h1
      have hcs_De : |S.ip (De : ℝ → ℝ) S.u| ≤ ‖De‖ := by
        have h1 := abs_real_inner_le_norm De (L2Eplus.ofL2 hu_L2)
        have hu_n : ‖L2Eplus.ofL2 hu_L2‖ = 1 := by
          have hsq : ‖L2Eplus.ofL2 hu_L2‖ ^ 2 = 1 := by
            rw [← real_inner_self_eq_norm_sq, L2Eplus_inner_eq_ip hS]
            have hc : S.ip (L2Eplus.ofL2 hu_L2 : ℝ → ℝ) (L2Eplus.ofL2 hu_L2 : ℝ → ℝ) = S.ip S.u S.u := by
              unfold Shear.ip; congr 1
              rw [intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle,
                MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo,
                ← MeasureTheory.integral_Icc_eq_integral_Ioo, ← MeasureTheory.integral_Icc_eq_integral_Ioo]
              refine integral_congr_ae ?_
              filter_upwards [L2Eplus.coeFn_ofL2 hu_L2] with y hy; rw [hy]
            rw [hc, hu_ip]
          nlinarith [norm_nonneg (L2Eplus.ofL2 hu_L2)]
        have hin : ⟪De, L2Eplus.ofL2 hu_L2⟫ = S.ip (De : ℝ → ℝ) S.u := by
          rw [L2Eplus_inner_eq_ip hS]; unfold Shear.ip; congr 1
          rw [intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle,
            MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo,
            ← MeasureTheory.integral_Icc_eq_integral_Ioo, ← MeasureTheory.integral_Icc_eq_integral_Ioo]
          refine integral_congr_ae ?_
          filter_upwards [L2Eplus.coeFn_ofL2 hu_L2] with y hy; rw [hy]
        rwa [hin, hu_n, mul_one] at h1
      have hm_nn : 0 ≤ S.mstar κ B := by
        unfold Shear.mstar Profile.normSqφ
        have h1 : 0 ≤ ∫ y in S.P.lo..S.P.hi, S.P.φ y ^ 2 :=
          intervalIntegral.integral_nonneg hle fun y _ => sq_nonneg _
        have h2 : 0 ≤ max (log (1 / κ)) 0 := le_max_right _ _
        positivity
      have htri : ‖De‖ ^ 2 / (1 + B) ≤ (max C 0 + max (S.mstar κ B) 0) * ‖e‖ * ‖De‖ := by
        have h1 : ‖De‖ ^ 2 / (1 + B) ≤
            |‖De‖ ^ 2 / (1 + B) + S.mstar κ B * S.ip (De : ℝ → ℝ) S.u * S.ip S.u (e : ℝ → ℝ)| +
            |S.mstar κ B * S.ip (De : ℝ → ℝ) S.u * S.ip S.u (e : ℝ → ℝ)| := by
          set X := ‖De‖ ^ 2 / (1 + B)
          set Y := S.mstar κ B * S.ip (De : ℝ → ℝ) S.u * S.ip S.u (e : ℝ → ℝ)
          have hadd := abs_add_le (X + Y) (-Y)
          rw [add_neg_cancel_right, abs_neg] at hadd
          exact (le_abs_self X).trans hadd
        have h2 : |S.mstar κ B * S.ip (De : ℝ → ℝ) S.u * S.ip S.u (e : ℝ → ℝ)| ≤
            max (S.mstar κ B) 0 * ‖e‖ * ‖De‖ := by
          rw [abs_mul, abs_mul, abs_of_nonneg hm_nn]
          calc S.mstar κ B * |S.ip (De : ℝ → ℝ) S.u| * |S.ip S.u (e : ℝ → ℝ)|
              ≤ max (S.mstar κ B) 0 * ‖De‖ * ‖e‖ :=
                mul_le_mul (mul_le_mul (le_max_left _ _) hcs_De (abs_nonneg _) (le_max_right _ _))
                  hcs_e (abs_nonneg _) (mul_nonneg (le_max_right _ _) (norm_nonneg _))
            _ = max (S.mstar κ B) 0 * ‖e‖ * ‖De‖ := by ring
        have h3 : C * ‖e‖ * ‖De‖ ≤ max C 0 * ‖e‖ * ‖De‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left C 0) (norm_nonneg _)) (norm_nonneg _)
        linarith
      have hdiv : ‖De‖ ^ 2 ≤ M_D * ‖e‖ * ‖De‖ := by
        rw [div_le_iff₀ (by linarith : 0 < 1 + B)] at htri
        dsimp [M_D]; nlinarith
      nlinarith
  LinearMap.mkContinuous
    { toFun := fun e => (hmem e).toLp (S.opD κ B (e : ℝ → ℝ))
      map_add' := fun e₁ e₂ => by
        refine L2Eplus.ext ?_
        have hL1 := (gkerRaw_L1_integral hκ).1
        have hF_L2 : ∀ e : L2Eplus S.P.lo S.P.hi,
            MemLp (fun y' => S.P.φ y' * (e : ℝ → ℝ) y') 2 (volume.restrict (Icc S.P.lo S.P.hi)) := by
          intro e
          obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc S.P.lo S.P.hi)
            hS.strip.φ_smooth.continuous.continuousOn
          refine ((memLp_μEplus_iff.1 (Lp.memLp e)).norm.const_mul (max M 0)).mono'
            (hS.strip.φ_smooth.continuous.aestronglyMeasurable.mul (memLp_μEplus_iff.1 (Lp.memLp e)).aestronglyMeasurable) ?_
          filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_right
            ((show |S.P.φ y| ≤ M by simpa [Real.norm_eq_abs] using hM y hy).trans (le_max_left _ _)) (abs_nonneg _)
        have hint_ev : ∀ e : L2Eplus S.P.lo S.P.hi, ∀ᵐ y ∂(volume.restrict (Icc S.P.lo S.P.hi)),
            IntervalIntegrable (fun y' => (gkerRaw κ (y - y') + gkerRaw κ (y + y')) * (S.P.φ y' * (e : ℝ → ℝ) y'))
              volume S.P.lo S.P.hi := by
          intro e
          have h1 := ae_restrict_of_ae (s := Icc S.P.lo S.P.hi)
            (l2_conv_bound measurableSet_Icc hL1 (hF_L2 e)).1
          have h2 : ∀ᵐ y ∂(volume.restrict (Icc S.P.lo S.P.hi)),
              IntegrableOn (fun y' => gkerRaw κ (y + y') * (S.P.φ y' * (e : ℝ → ℝ) y')) (Icc S.P.lo S.P.hi) volume := by
            have hneg := (l2_conv_bound measurableSet_Icc hL1 (hF_L2 e)).1
            have hneg2 : ∀ᵐ y : ℝ ∂volume, IntegrableOn (fun y' => gkerRaw κ (-y - y') * (S.P.φ y' * (e : ℝ → ℝ) y'))
                (Icc S.P.lo S.P.hi) volume := (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae hneg
            filter_upwards [ae_restrict_of_ae hneg2] with y hy
            refine hy.congr_fun (fun y' _ => ?_) measurableSet_Icc
            dsimp only
            rw [show -y - y' = -(y + y') by ring, gkerRaw_neg]
          filter_upwards [h1, h2] with y hy1 hy2
          rw [intervalIntegrable_iff_integrableOn_Icc_of_le hle]
          refine (hy1.add hy2).congr_fun (fun y' _ => by simp only [Pi.add_apply]; ring) measurableSet_Icc
        filter_upwards [ae_μEplus_iff.1 (hmem (e₁ + e₂)).coeFn_toLp,
          ae_μEplus_iff.1 (Lp.coeFn_add ((hmem e₁).toLp _) ((hmem e₂).toLp _)),
          ae_μEplus_iff.1 (hmem e₁).coeFn_toLp, ae_μEplus_iff.1 (hmem e₂).coeFn_toLp,
          ae_μEplus_iff.1 (Lp.coeFn_add e₁ e₂), hint_ev e₁, hint_ev e₂] with y h1 h2 h3 h4 h5 hi1 hi2
        rw [h1, h2, Pi.add_apply, h3, h4]
        unfold Shear.opD Shear.Gev
        have hg_eq : ∀ v, S.g κ v = gkerRaw κ v := fun v => by rw [hS.hg]; rfl
        simp_rw [hg_eq]
        have hint_eq : (∫ y' in S.P.lo..S.P.hi, (gkerRaw κ (y - y') + gkerRaw κ (y + y')) * (S.P.φ y' * ((e₁ + e₂ : L2Eplus S.P.lo S.P.hi) : ℝ → ℝ) y')) =
            (∫ y' in S.P.lo..S.P.hi, (gkerRaw κ (y - y') + gkerRaw κ (y + y')) * (S.P.φ y' * (e₁ : ℝ → ℝ) y')) +
            (∫ y' in S.P.lo..S.P.hi, (gkerRaw κ (y - y') + gkerRaw κ (y + y')) * (S.P.φ y' * (e₂ : ℝ → ℝ) y')) := by
          rw [← intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_of_le hle,
            intervalIntegral.integral_of_le hle, MeasureTheory.integral_Ioc_eq_integral_Ioo,
            MeasureTheory.integral_Ioc_eq_integral_Ioo, ← MeasureTheory.integral_Icc_eq_integral_Ioo,
            ← MeasureTheory.integral_Icc_eq_integral_Ioo]
          refine integral_congr_ae ?_
          filter_upwards [ae_μEplus_iff.1 (Lp.coeFn_add e₁ e₂)] with y' hy'
          rw [hy', Pi.add_apply]; ring
        rw [h5, Pi.add_apply, hint_eq]; ring
      map_smul' := fun r e => by
        refine L2Eplus.ext ?_
        filter_upwards [ae_μEplus_iff.1 (hmem (r • e)).coeFn_toLp,
          ae_μEplus_iff.1 (Lp.coeFn_smul r ((hmem e).toLp _)),
          ae_μEplus_iff.1 (hmem e).coeFn_toLp, ae_μEplus_iff.1 (Lp.coeFn_smul r e)] with y h1 h2 h3 h4
        rw [RingHom.id_apply, h1, h2, Pi.smul_apply, smul_eq_mul, h3]
        unfold Shear.opD Shear.Gev
        have hint_eq : (∫ y' in S.P.lo..S.P.hi, (S.g κ (y - y') + S.g κ (y + y')) * (S.P.φ y' * ((r • e : L2Eplus S.P.lo S.P.hi) : ℝ → ℝ) y')) =
            r * ∫ y' in S.P.lo..S.P.hi, (S.g κ (y - y') + S.g κ (y + y')) * (S.P.φ y' * (e : ℝ → ℝ) y') := by
          rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hle,
            intervalIntegral.integral_of_le hle, MeasureTheory.integral_Ioc_eq_integral_Ioo,
            MeasureTheory.integral_Ioc_eq_integral_Ioo, ← MeasureTheory.integral_Icc_eq_integral_Ioo,
            ← MeasureTheory.integral_Icc_eq_integral_Ioo]
          refine integral_congr_ae ?_
          filter_upwards [ae_μEplus_iff.1 (Lp.coeFn_smul r e)] with y' hy'
          rw [hy', Pi.smul_apply, smul_eq_mul]; ring
        have h4' : ((r • e : L2Eplus S.P.lo S.P.hi) : ℝ → ℝ) y = r * (e : ℝ → ℝ) y := by
          simpa [Pi.smul_apply, smul_eq_mul] using h4
        rw [h4', hint_eq]; ring }
    M_D hnorm_bd

/-- Helpers avoiding `Function.comp` unfolding during `isDefEq` on `gkerRaw`. -/
private lemma memLp_comp_neg {f : ℝ → ℝ} (hf : MemLp f 2 volume) :
    MemLp (fun y => f (-y)) 2 volume :=
  hf.comp_measurePreserving (Measure.measurePreserving_neg volume)

private lemma aeSM_comp_add_left {f : ℝ → ℝ} (hf : Integrable f volume) (y : ℝ) :
    AEStronglyMeasurable (fun y' => f (y + 1 * y')) volume :=
  (hf.comp_add_left y).aestronglyMeasurable.congr (Eventually.of_forall fun y' => by simp)

private lemma aeSM_comp_sub_left {f : ℝ → ℝ} (hf : Integrable f volume) (y : ℝ) :
    AEStronglyMeasurable (fun y' => f (y + -1 * y')) volume :=
  (hf.comp_sub_left y).aestronglyMeasurable.congr (Eventually.of_forall fun y' => by
    dsimp only; rw [show y + -1 * y' = y - y' by ring])

/-- Standalone Fubini symmetry for `∫ φ e · (gkerRaw κ (y ± y') * φ f)` on `E₊ = [lo, hi]`. -/
private lemma gkerRaw_pair_symm {S : Shear} {c C : ℝ} (hS : GoodShear S c C) {κ : ℝ} (hκ : 0 < κ)
    (sgn : ℝ) (hsgn : sgn = 1 ∨ sgn = -1) (e f : L2Eplus S.P.lo S.P.hi) :
    (∫ y in Icc S.P.lo S.P.hi, (S.P.φ y * (e : ℝ → ℝ) y) *
      ∫ y' in Icc S.P.lo S.P.hi, gkerRaw κ (y + sgn * y') * (S.P.φ y' * (f : ℝ → ℝ) y')) =
    ∫ y in Icc S.P.lo S.P.hi, (S.P.φ y * (f : ℝ → ℝ) y) *
      ∫ y' in Icc S.P.lo S.P.hi, gkerRaw κ (y + sgn * y') * (S.P.φ y' * (e : ℝ → ℝ) y') := by
  have hL1 := (gkerRaw_L1_integral hκ).1
  have hF : ∀ g : L2Eplus S.P.lo S.P.hi, MemLp (fun y => S.P.φ y * (g : ℝ → ℝ) y) 2 (volume.restrict (Icc S.P.lo S.P.hi)) := by
    intro g
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc S.P.lo S.P.hi)
      hS.strip.φ_smooth.continuous.continuousOn
    refine ((memLp_μEplus_iff.1 (Lp.memLp g)).norm.const_mul (max M 0)).mono'
      (hS.strip.φ_smooth.continuous.aestronglyMeasurable.mul (memLp_μEplus_iff.1 (Lp.memLp g)).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right
      ((show |S.P.φ y| ≤ M by simpa [Real.norm_eq_abs] using hM y hy).trans (le_max_left _ _)) (abs_nonneg _)
  let Fe : ℝ → ℝ := fun y => S.P.φ y * (e : ℝ → ℝ) y
  let Ff : ℝ → ℝ := fun y => S.P.φ y * (f : ℝ → ℝ) y
  have hFe := hF e; have hFf := hF f
  let μ := volume.restrict (Icc S.P.lo S.P.hi)
  have hb := l2_conv_bound measurableSet_Icc hL1 hFf.norm
  have hG_int : Integrable (fun p : ℝ × ℝ => gkerRaw κ (p.1 + sgn * p.2) * (Fe p.1 * Ff p.2)) (μ.prod μ) := by
    have hK_meas : AEStronglyMeasurable (fun p : ℝ × ℝ => gkerRaw κ (p.1 + sgn * p.2)) (μ.prod μ) := by
      let K' := hL1.aestronglyMeasurable.mk (gkerRaw κ)
      refine ⟨fun p => K' (p.1 + sgn * p.2),
        hL1.aestronglyMeasurable.stronglyMeasurable_mk.comp_measurable
          (measurable_fst.add (measurable_const.mul measurable_snd)), ?_⟩
      set N := toMeasurable volume {v : ℝ | gkerRaw κ v ≠ K' v}
      have hN_meas : MeasurableSet N := measurableSet_toMeasurable _ _
      have hN_null : volume N = 0 := by rw [measure_toMeasurable, ae_iff.1 hL1.aestronglyMeasurable.ae_eq_mk]
      have hae : ∀ᵐ p : ℝ × ℝ ∂(μ.prod μ), p.1 + sgn * p.2 ∉ N := by
        have hswap_ae : ∀ᵐ p : ℝ × ℝ ∂(μ.prod μ), p.2 + sgn * p.1 ∉ N := by
          have hS_meas : MeasurableSet {p : ℝ × ℝ | p.2 + sgn * p.1 ∉ N} :=
            (measurable_snd.add (measurable_const.mul measurable_fst)) hN_meas.compl
          exact (Measure.ae_prod_iff_ae_ae (μ := μ) (ν := μ) hS_meas).2 (by
            filter_upwards with y'
            have h2 : volume ((fun y => y + sgn * y') ⁻¹' N) = 0 := by
              rw [(MeasureTheory.measurePreserving_add_right volume (sgn * y')).measure_preimage hN_meas.nullMeasurableSet, hN_null]
            exact ae_restrict_of_ae (by rw [ae_iff]; show volume {y : ℝ | ¬ y + sgn * y' ∉ N} = 0; simpa [Set.preimage] using h2))
        exact (Measure.measurePreserving_swap (μ := μ) (ν := μ)).quasiMeasurePreserving.ae hswap_ae
      filter_upwards [hae] with p hp
      by_contra hne; exact hp (subset_toMeasurable _ _ hne)
    have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ => gkerRaw κ (p.1 + sgn * p.2) * (Fe p.1 * Ff p.2)) (μ.prod μ) :=
      hK_meas.mul (hFe.aestronglyMeasurable.comp_fst.mul hFf.aestronglyMeasurable.comp_snd)
    refine (integrable_prod_iff hmeas).2 ?_
    have hslice : ∀ᵐ y ∂μ, IntegrableOn (fun y' => gkerRaw κ (y + sgn * y') * |Ff y'|) (Icc S.P.lo S.P.hi) volume := by
      rcases hsgn with rfl | rfl
      · have h1 : ∀ᵐ y ∂volume, IntegrableOn (fun y' => gkerRaw κ (-y - y') * |Ff y'|) (Icc S.P.lo S.P.hi) volume :=
          (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae hb.1
        filter_upwards [ae_restrict_of_ae h1] with y hy
        exact hy.congr_fun (fun y' _ => by dsimp only; rw [show -y - y' = -(y + 1 * y') by ring, gkerRaw_neg]) measurableSet_Icc
      · filter_upwards [ae_restrict_of_ae hb.1] with y hy
        exact hy.congr_fun (fun y' _ => by dsimp only; congr 2; ring) measurableSet_Icc
    have hG2 : MemLp (fun y => ∫ y' in Icc S.P.lo S.P.hi, gkerRaw κ (y + sgn * y') * |Ff y'|) 2 μ := by
      rcases hsgn with rfl | rfl
      · have h2 : MemLp (fun y => ∫ y' in Icc S.P.lo S.P.hi, gkerRaw κ (-y - y') * |Ff y'|) 2 μ :=
          (memLp_comp_neg hb.2.1).mono_measure Measure.restrict_le_self
        refine h2.ae_eq (Eventually.of_forall fun y => setIntegral_congr_fun measurableSet_Icc fun y' _ => ?_)
        rw [show -y - y' = -(y + 1 * y') by ring, gkerRaw_neg]
      · have h2 : MemLp (fun y => ∫ y' in Icc S.P.lo S.P.hi, gkerRaw κ (y - y') * |Ff y'|) 2 μ :=
          hb.2.1.mono_measure Measure.restrict_le_self
        refine h2.ae_eq (Eventually.of_forall fun y => setIntegral_congr_fun measurableSet_Icc fun y' _ => ?_)
        congr 2; ring
    refine ⟨?_, ?_⟩
    · filter_upwards [hslice] with y hy
      refine (hy.const_mul |Fe y|).mono' ?_ ?_
      · have hm_y : AEStronglyMeasurable (fun y' => gkerRaw κ (y + sgn * y')) μ := by
          rcases hsgn with rfl | rfl
          · exact (aeSM_comp_add_left hL1 y).mono_measure Measure.restrict_le_self
          · exact (aeSM_comp_sub_left hL1 y).mono_measure Measure.restrict_le_self
        exact hm_y.mul (aestronglyMeasurable_const.mul hFf.aestronglyMeasurable)
      · filter_upwards with y'
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (gkerRaw_nonneg _ _)]; ring_nf; exact le_rfl
    · refine (hFe.norm.integrable_mul hG2).congr ?_
      filter_upwards with y
      rw [Pi.mul_apply, ← integral_const_mul]
      congr 1; ext y'
      dsimp [Fe, Ff]
      simp only [abs_mul, abs_of_nonneg (gkerRaw_nonneg _ _)]; ring
  have hswap := MeasureTheory.integral_integral_swap
    (f := fun y y' => gkerRaw κ (y + sgn * y') * (Fe y * Ff y')) hG_int
  have hL : (∫ y in Icc S.P.lo S.P.hi, Fe y * ∫ y' in Icc S.P.lo S.P.hi, gkerRaw κ (y + sgn * y') * Ff y') =
      ∫ y in Icc S.P.lo S.P.hi, ∫ y' in Icc S.P.lo S.P.hi, gkerRaw κ (y + sgn * y') * (Fe y * Ff y') := by
    refine setIntegral_congr_fun measurableSet_Icc fun y _ => ?_
    rw [← integral_const_mul]; congr 1; ext y'; ring
  have hR : (∫ y in Icc S.P.lo S.P.hi, Ff y * ∫ y' in Icc S.P.lo S.P.hi, gkerRaw κ (y + sgn * y') * Fe y') =
      ∫ y' in Icc S.P.lo S.P.hi, ∫ y in Icc S.P.lo S.P.hi, gkerRaw κ (y + sgn * y') * (Fe y * Ff y') := by
    refine setIntegral_congr_fun measurableSet_Icc fun y' _ => ?_
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Icc fun y _ => ?_
    have hsym : gkerRaw κ (y' + sgn * y) = gkerRaw κ (y + sgn * y') := by
      rcases hsgn with rfl | rfl
      · congr 1; ring
      · rw [show y' + -1 * y = -(y + -1 * y') by ring, gkerRaw_neg]
    rw [hsym]; ring
  rw [hL, hswap, ← hR]

/-- Standalone symmetry of `S.ip e (S.opK κ B f)`. -/
private lemma opK_ip_symm {S : Shear} {c C : ℝ} (hS : GoodShear S c C) {κ B : ℝ} (hκ : 0 < κ) (_hB : 0 ≤ B)
    (e f : L2Eplus S.P.lo S.P.hi) :
    S.ip (e : ℝ → ℝ) (S.opK κ B (f : ℝ → ℝ)) = S.ip (f : ℝ → ℝ) (S.opK κ B (e : ℝ → ℝ)) := by
  have hle := hS.strip.lo_lt_hi.le
  have hL1 := (gkerRaw_L1_integral hκ).1
  have hF : ∀ g : L2Eplus S.P.lo S.P.hi, MemLp (fun y => S.P.φ y * (g : ℝ → ℝ) y) 2 (volume.restrict (Icc S.P.lo S.P.hi)) := by
    intro g
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc S.P.lo S.P.hi)
      hS.strip.φ_smooth.continuous.continuousOn
    refine ((memLp_μEplus_iff.1 (Lp.memLp g)).norm.const_mul (max M 0)).mono'
      (hS.strip.φ_smooth.continuous.aestronglyMeasurable.mul (memLp_μEplus_iff.1 (Lp.memLp g)).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right
      ((show |S.P.φ y| ≤ M by simpa [Real.norm_eq_abs] using hM y hy).trans (le_max_left _ _)) (abs_nonneg _)
  have hU_cont : ContinuousOn (fun y => |S.UB B y|) (Icc S.P.lo S.P.hi) := by
    have hU_c : ContinuousOn S.U (Icc S.P.lo S.P.hi) := by
      rw [hS.hU]; exact (stripU_contDiff hS.strip).continuous.continuousOn
    exact (hU_c.add (continuousOn_const.mul continuousOn_id)).abs
  unfold Shear.ip Shear.opK Shear.God
  have hg_eq : ∀ v, S.g κ v = gkerRaw κ v := fun v => by rw [hS.hg]; rfl
  simp_rw [hg_eq]
  congr 1
  rw [intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle,
    MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← MeasureTheory.integral_Icc_eq_integral_Ioo, ← MeasureTheory.integral_Icc_eq_integral_Ioo]
  have hG_eq : ∀ g₁ g₂ : L2Eplus S.P.lo S.P.hi,
      (∫ y in Icc S.P.lo S.P.hi, (g₁ : ℝ → ℝ) y * (|S.UB B y| * (g₂ : ℝ → ℝ) y -
        S.P.φ y * ∫ y' in S.P.lo..S.P.hi, (gkerRaw κ (y - y') - gkerRaw κ (y + y')) * (S.P.φ y' * (g₂ : ℝ → ℝ) y'))) =
      (∫ y in Icc S.P.lo S.P.hi, |S.UB B y| * ((g₁ : ℝ → ℝ) y * (g₂ : ℝ → ℝ) y)) -
      ((∫ y in Icc S.P.lo S.P.hi, (S.P.φ y * (g₁ : ℝ → ℝ) y) * ∫ y' in Icc S.P.lo S.P.hi, gkerRaw κ (y + -1 * y') * (S.P.φ y' * (g₂ : ℝ → ℝ) y')) -
       (∫ y in Icc S.P.lo S.P.hi, (S.P.φ y * (g₁ : ℝ → ℝ) y) * ∫ y' in Icc S.P.lo S.P.hi, gkerRaw κ (y + 1 * y') * (S.P.φ y' * (g₂ : ℝ → ℝ) y'))) := by
    intro g₁ g₂
    have hg1 := hF g₁; have hg2 := hF g₂
    have hb1 := l2_conv_bound measurableSet_Icc hL1 hg2
    have hneg1 : ∀ᵐ y ∂volume, IntegrableOn (fun y' => gkerRaw κ (-y - y') * (S.P.φ y' * (g₂ : ℝ → ℝ) y')) (Icc S.P.lo S.P.hi) volume :=
      (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae hb1.1
    have hI1 : IntegrableOn (fun y => (S.P.φ y * (g₁ : ℝ → ℝ) y) * ∫ y' in Icc S.P.lo S.P.hi, gkerRaw κ (y + -1 * y') * (S.P.φ y' * (g₂ : ℝ → ℝ) y'))
        (Icc S.P.lo S.P.hi) volume :=
      hg1.integrable_mul ((hb1.2.1.mono_measure Measure.restrict_le_self).ae_eq (Eventually.of_forall fun y =>
        setIntegral_congr_fun measurableSet_Icc fun y' _ => by congr 2; ring))
    have hI2 : IntegrableOn (fun y => (S.P.φ y * (g₁ : ℝ → ℝ) y) * ∫ y' in Icc S.P.lo S.P.hi, gkerRaw κ (y + 1 * y') * (S.P.φ y' * (g₂ : ℝ → ℝ) y'))
        (Icc S.P.lo S.P.hi) volume :=
      hg1.integrable_mul (((memLp_comp_neg hb1.2.1).mono_measure Measure.restrict_le_self).ae_eq
        (Eventually.of_forall fun y => setIntegral_congr_fun measurableSet_Icc fun y' _ => by
          rw [show -y - y' = -(y + 1 * y') by ring, gkerRaw_neg]))
    have hU12 : IntegrableOn (fun y => |S.UB B y| * ((g₁ : ℝ → ℝ) y * (g₂ : ℝ → ℝ) y)) (Icc S.P.lo S.P.hi) volume := by
      obtain ⟨MU, hMU⟩ := isCompact_Icc.exists_bound_of_continuousOn hU_cont
      have hg12 := (L2Eplus_is_L2 g₁).integrable_mul (L2Eplus_is_L2 g₂)
      refine (hg12.norm.const_mul (max MU 0)).mono'
        ((hU_cont.aestronglyMeasurable measurableSet_Icc).mul hg12.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right
        ((show |(|S.UB B y|)| ≤ MU by simpa [Real.norm_eq_abs] using hMU y hy).trans (le_max_left _ _)) (abs_nonneg _)
    have hI12 : IntegrableOn (fun y =>
        ((S.P.φ y * (g₁ : ℝ → ℝ) y) * ∫ y' in Icc S.P.lo S.P.hi, gkerRaw κ (y + -1 * y') * (S.P.φ y' * (g₂ : ℝ → ℝ) y')) -
        ((S.P.φ y * (g₁ : ℝ → ℝ) y) * ∫ y' in Icc S.P.lo S.P.hi, gkerRaw κ (y + 1 * y') * (S.P.φ y' * (g₂ : ℝ → ℝ) y')))
        (Icc S.P.lo S.P.hi) volume := hI1.sub hI2
    rw [← integral_sub hI1 hI2, ← integral_sub hU12 hI12]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae hb1.1, ae_restrict_of_ae hneg1] with y hy1 hy2
    have hy2' : IntegrableOn (fun y' => gkerRaw κ (y + 1 * y') * (S.P.φ y' * (g₂ : ℝ → ℝ) y')) (Icc S.P.lo S.P.hi) volume :=
      hy2.congr_fun (fun y' _ => by dsimp only; rw [show -y - y' = -(y + 1 * y') by ring, gkerRaw_neg]) measurableSet_Icc
    have hy1' : IntegrableOn (fun y' => gkerRaw κ (y + -1 * y') * (S.P.φ y' * (g₂ : ℝ → ℝ) y')) (Icc S.P.lo S.P.hi) volume :=
      hy1.congr_fun (fun y' _ => by dsimp only; congr 2; ring) measurableSet_Icc
    rw [intervalIntegral.integral_of_le hle, MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← MeasureTheory.integral_Icc_eq_integral_Ioo]
    have hsub : (∫ y' in Icc S.P.lo S.P.hi, (gkerRaw κ (y - y') - gkerRaw κ (y + y')) * (S.P.φ y' * (g₂ : ℝ → ℝ) y')) =
        (∫ y' in Icc S.P.lo S.P.hi, gkerRaw κ (y + -1 * y') * (S.P.φ y' * (g₂ : ℝ → ℝ) y')) -
        (∫ y' in Icc S.P.lo S.P.hi, gkerRaw κ (y + 1 * y') * (S.P.φ y' * (g₂ : ℝ → ℝ) y')) := by
      rw [← integral_sub hy1' hy2']
      refine setIntegral_congr_fun measurableSet_Icc fun y' _ => by
        rw [show y + -1 * y' = y - y' by ring, show y + 1 * y' = y + y' by ring]; ring
    rw [hsub]; ring
  rw [hG_eq e f, hG_eq f e, gkerRaw_pair_symm hS hκ (-1) (Or.inr rfl) e f,
    gkerRaw_pair_symm hS hκ 1 (Or.inl rfl) e f]
  congr 1; refine setIntegral_congr_fun measurableSet_Icc fun y _ => by ring

/-- Bounded self-adjoint operator `𝒦(κ, B)` on `L2Eplus S.P.lo S.P.hi`. -/
def opKCLM {S : Shear} {c C : ℝ} (hS : GoodShear S c C) {κ B : ℝ} (hκ : 0 < κ) (hB : 0 ≤ B) :
    L2Eplus S.P.lo S.P.hi →L[ℝ] L2Eplus S.P.lo S.P.hi :=
  have hblk := hS.blocks κ B hκ hB
  have hle := hS.strip.lo_lt_hi.le
  let M_K : ℝ := (1 + B) * max C 0
  have hMK_nn : 0 ≤ M_K := by positivity
  have hmem : ∀ e : L2Eplus S.P.lo S.P.hi, MemLp (S.opK κ B (e : ℝ → ℝ)) 2 (μEplus S.P.lo S.P.hi) :=
    fun e => memLp_μEplus_iff.2 (hblk.K_L2 _ (L2Eplus_is_L2 e))
  have hsymm_raw : ∀ e f : L2Eplus S.P.lo S.P.hi,
      S.ip (e : ℝ → ℝ) (S.opK κ B (f : ℝ → ℝ)) = S.ip (f : ℝ → ℝ) (S.opK κ B (e : ℝ → ℝ)) :=
    opK_ip_symm hS hκ hB
  -- Positive-definite symmetric operator norm = sup of quadratic form (via polarization / Cauchy-Schwarz!)
  have hnorm_bd : ∀ e : L2Eplus S.P.lo S.P.hi, ‖(hmem e).toLp (S.opK κ B (e : ℝ → ℝ))‖ ≤ M_K * ‖e‖ := by
    intro e
    -- `0 ≤ ⟪g, K g⟫ ≤ M_K ‖g‖²` for all `g` (from `BlocksAt.K_lower`/`K_upper`)
    have hquad_bounds : ∀ g : L2Eplus S.P.lo S.P.hi,
        0 ≤ S.ip (g : ℝ → ℝ) (S.opK κ B (g : ℝ → ℝ)) ∧
        S.ip (g : ℝ → ℝ) (S.opK κ B (g : ℝ → ℝ)) ≤ M_K * ‖g‖ ^ 2 := by
      intro g
      have hKl := hblk.K_lower (g : ℝ → ℝ) (L2Eplus_is_L2 g)
      have hKu := hblk.K_upper (g : ℝ → ℝ) (L2Eplus_is_L2 g)
      have hvt_nn : 0 ≤ vartheta κ B := le_min zero_le_one (by unfold ell; positivity)
      have hvt_le1 : vartheta κ B ≤ 1 := min_le_left _ _
      have hg_ip : S.ip (g : ℝ → ℝ) (g : ℝ → ℝ) = ‖g‖ ^ 2 := by
        rw [← L2Eplus_inner_eq_ip hS, real_inner_self_eq_norm_sq]
      have hu_L2 : S.L2 S.u := shear_u_L2 hS
      have hu_ip : S.ip S.u S.u = 1 := shear_u_ip hS
      have hcs_g : S.ip S.u (g : ℝ → ℝ) ^ 2 ≤ S.ip (g : ℝ → ℝ) (g : ℝ → ℝ) := by
        have h1 := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm (L2Eplus.ofL2 hu_L2) g) 2
        rw [sq_abs, mul_pow] at h1
        have hu_n : ‖L2Eplus.ofL2 hu_L2‖ ^ 2 = 1 := by
          rw [← real_inner_self_eq_norm_sq, L2Eplus_inner_eq_ip hS]
          have hc : S.ip (L2Eplus.ofL2 hu_L2 : ℝ → ℝ) (L2Eplus.ofL2 hu_L2 : ℝ → ℝ) = S.ip S.u S.u := by
            unfold Shear.ip; congr 1
            rw [intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle,
              MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo,
              ← MeasureTheory.integral_Icc_eq_integral_Ioo, ← MeasureTheory.integral_Icc_eq_integral_Ioo]
            refine integral_congr_ae ?_
            filter_upwards [L2Eplus.coeFn_ofL2 hu_L2] with y hy; rw [hy]
          rw [hc, hu_ip]
        have hin : ⟪L2Eplus.ofL2 hu_L2, g⟫ = S.ip S.u (g : ℝ → ℝ) := by
          rw [L2Eplus_inner_eq_ip hS]; unfold Shear.ip; congr 1
          rw [intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle,
            MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo,
            ← MeasureTheory.integral_Icc_eq_integral_Ioo, ← MeasureTheory.integral_Icc_eq_integral_Ioo]
          refine integral_congr_ae ?_
          filter_upwards [L2Eplus.coeFn_ofL2 hu_L2] with y hy; rw [hy]
        rwa [hin, hu_n, one_mul, ← hg_ip] at h1
      have h1B : 0 < 1 + B := by linarith
      constructor
      · have hpos : 0 ≤ c * (vartheta κ B * S.ip S.u (g : ℝ → ℝ) ^ 2 + (S.ip (g : ℝ → ℝ) (g : ℝ → ℝ) - S.ip S.u (g : ℝ → ℝ) ^ 2)) :=
          mul_nonneg hS.c_pos.le (add_nonneg (mul_nonneg hvt_nn (sq_nonneg _)) (sub_nonneg.2 hcs_g))
        exact (div_nonneg_iff.1 (hpos.trans hKl)).resolve_right (fun h => by linarith) |>.1
      · have hle_g : vartheta κ B * S.ip S.u (g : ℝ → ℝ) ^ 2 + (S.ip (g : ℝ → ℝ) (g : ℝ → ℝ) - S.ip S.u (g : ℝ → ℝ) ^ 2) ≤ ‖g‖ ^ 2 := by
          rw [hg_ip]; nlinarith [sq_nonneg (S.ip S.u (g : ℝ → ℝ))]
        rw [div_le_iff₀ h1B] at hKu
        have hC_le : C * (vartheta κ B * S.ip S.u (g : ℝ → ℝ) ^ 2 + (S.ip (g : ℝ → ℝ) (g : ℝ → ℝ) - S.ip S.u (g : ℝ → ℝ) ^ 2)) ≤ max C 0 * ‖g‖ ^ 2 := by
          have hnn : 0 ≤ vartheta κ B * S.ip S.u (g : ℝ → ℝ) ^ 2 + (S.ip (g : ℝ → ℝ) (g : ℝ → ℝ) - S.ip S.u (g : ℝ → ℝ) ^ 2) :=
            add_nonneg (mul_nonneg hvt_nn (sq_nonneg _)) (sub_nonneg.2 hcs_g)
          exact (mul_le_mul_of_nonneg_right (le_max_left C 0) hnn).trans (mul_le_mul_of_nonneg_left hle_g (le_max_right C 0))
        dsimp [M_K]; nlinarith
    -- Cauchy-Schwarz for positive semidefinite symmetric form `B(x, y) := S.ip x (S.opK κ B y)`:
    -- `‖Ke‖^4 = B(Ke, e)^2 ≤ B(Ke, Ke) * B(e, e) ≤ (M_K ‖Ke‖^2) * (M_K ‖e‖^2)`!
    set Ke := (hmem e).toLp (S.opK κ B (e : ℝ → ℝ))
    have hB_add : ∀ x y : L2Eplus S.P.lo S.P.hi, ∀ t : ℝ,
        S.ip ((x + t • y : L2Eplus S.P.lo S.P.hi) : ℝ → ℝ) (S.opK κ B ((x + t • y : L2Eplus S.P.lo S.P.hi) : ℝ → ℝ)) =
        S.ip (x : ℝ → ℝ) (S.opK κ B (x : ℝ → ℝ)) + 2 * t * S.ip (x : ℝ → ℝ) (S.opK κ B (y : ℝ → ℝ)) +
        t ^ 2 * S.ip (y : ℝ → ℝ) (S.opK κ B (y : ℝ → ℝ)) := by
      intro x y t
      have hlin : ∀ u : L2Eplus S.P.lo S.P.hi,
          S.ip (u : ℝ → ℝ) (S.opK κ B ((x + t • y : L2Eplus S.P.lo S.P.hi) : ℝ → ℝ)) =
          S.ip (u : ℝ → ℝ) (S.opK κ B (x : ℝ → ℝ)) + t * S.ip (u : ℝ → ℝ) (S.opK κ B (y : ℝ → ℝ)) := by
        intro u
        have h1 := hsymm_raw u (x + t • y)
        rw [h1, hsymm_raw u x, hsymm_raw u y]
        have hIx : IntervalIntegrable (fun z => (x : ℝ → ℝ) z * S.opK κ B (u : ℝ → ℝ) z) volume S.P.lo S.P.hi :=
          (intervalIntegrable_iff_integrableOn_Icc_of_le hle).2 ((L2Eplus_is_L2 x).integrable_mul (hblk.K_L2 _ (L2Eplus_is_L2 u)))
        have hIy : IntervalIntegrable (fun z => (y : ℝ → ℝ) z * S.opK κ B (u : ℝ → ℝ) z) volume S.P.lo S.P.hi :=
          (intervalIntegrable_iff_integrableOn_Icc_of_le hle).2 ((L2Eplus_is_L2 y).integrable_mul (hblk.K_L2 _ (L2Eplus_is_L2 u)))
        unfold Shear.ip
        rw [show 2 * (∫ z in S.P.lo..S.P.hi, (x : ℝ → ℝ) z * S.opK κ B (u : ℝ → ℝ) z) +
              t * (2 * ∫ z in S.P.lo..S.P.hi, (y : ℝ → ℝ) z * S.opK κ B (u : ℝ → ℝ) z) =
            2 * ((∫ z in S.P.lo..S.P.hi, (x : ℝ → ℝ) z * S.opK κ B (u : ℝ → ℝ) z) +
              t * ∫ z in S.P.lo..S.P.hi, (y : ℝ → ℝ) z * S.opK κ B (u : ℝ → ℝ) z) by ring]
        conv_rhs => rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add hIx (hIy.const_mul t)]
        congr 1
        rw [intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle,
          MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo,
          ← MeasureTheory.integral_Icc_eq_integral_Ioo, ← MeasureTheory.integral_Icc_eq_integral_Ioo]
        refine integral_congr_ae ?_
        filter_upwards [ae_μEplus_iff.1 (Lp.coeFn_add x (t • y)), ae_μEplus_iff.1 (Lp.coeFn_smul t y)] with z hz1 hz2
        rw [hz1, Pi.add_apply, hz2, Pi.smul_apply, smul_eq_mul]; ring
      rw [hlin (x + t • y), hsymm_raw (x + t • y) x, hsymm_raw (x + t • y) y, hlin x, hlin y, hsymm_raw y x]
      ring
    have hdisc : S.ip (Ke : ℝ → ℝ) (S.opK κ B (e : ℝ → ℝ)) ^ 2 ≤
        S.ip (Ke : ℝ → ℝ) (S.opK κ B (Ke : ℝ → ℝ)) * S.ip (e : ℝ → ℝ) (S.opK κ B (e : ℝ → ℝ)) := by
      have hpoly : ∀ t : ℝ, 0 ≤ S.ip (Ke : ℝ → ℝ) (S.opK κ B (Ke : ℝ → ℝ)) +
          2 * t * S.ip (Ke : ℝ → ℝ) (S.opK κ B (e : ℝ → ℝ)) +
          t ^ 2 * S.ip (e : ℝ → ℝ) (S.opK κ B (e : ℝ → ℝ)) := fun t => by
        rw [← hB_add Ke e t]; exact (hquad_bounds (Ke + t • e)).1
      set a := S.ip (e : ℝ → ℝ) (S.opK κ B (e : ℝ → ℝ))
      set b := S.ip (Ke : ℝ → ℝ) (S.opK κ B (e : ℝ → ℝ))
      set d := S.ip (Ke : ℝ → ℝ) (S.opK κ B (Ke : ℝ → ℝ))
      rcases eq_or_lt_of_le (hquad_bounds e).1 with ha0 | ha_pos
      · have ha0' : a = 0 := ha0.symm
        have hb0 : b = 0 := by
          by_contra hne
          have h1 := hpoly (-(d + 1) / (2 * b))
          have h2 : d + 2 * (-(d + 1) / (2 * b)) * b + (-(d + 1) / (2 * b)) ^ 2 * a = -1 := by
            rw [ha0']; field_simp [hne]; ring
          linarith
        change b ^ 2 ≤ d * a; rw [hb0, ha0']; norm_num
      · have ha_pos' : 0 < a := ha_pos
        have h1 := hpoly (-b / a)
        have hmul := mul_nonneg h1 ha_pos'.le
        have hsimp : (d + 2 * (-b / a) * b + (-b / a) ^ 2 * a) * a = d * a - b ^ 2 := by
          field_simp [ha_pos'.ne']; ring
        rw [hsimp] at hmul; linarith
    have hip_eq : S.ip (Ke : ℝ → ℝ) (S.opK κ B (e : ℝ → ℝ)) = ‖Ke‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2Eplus_inner_eq_ip hS]
      unfold Shear.ip; congr 1
      rw [intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle,
        MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← MeasureTheory.integral_Icc_eq_integral_Ioo, ← MeasureTheory.integral_Icc_eq_integral_Ioo]
      refine integral_congr_ae ?_
      filter_upwards [ae_μEplus_iff.1 (hmem e).coeFn_toLp] with y hy; rw [hy]
    rw [hip_eq] at hdisc
    have hupper := mul_le_mul (hquad_bounds Ke).2 (hquad_bounds e).2 (hquad_bounds e).1 (by positivity)
    have h4 : (‖Ke‖ ^ 2) ^ 2 ≤ (M_K * ‖Ke‖ ^ 2) * (M_K * ‖e‖ ^ 2) := hdisc.trans hupper
    by_cases hKe : ‖Ke‖ = 0
    · rw [hKe]; exact mul_nonneg hMK_nn (norm_nonneg _)
    · have hKe2 : 0 < ‖Ke‖ ^ 2 := sq_pos_of_ne_zero hKe
      have hsq : ‖Ke‖ ^ 2 ≤ (M_K * ‖e‖) ^ 2 := by nlinarith
      exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hMK_nn (norm_nonneg _))).1 hsq
  LinearMap.mkContinuous
    { toFun := fun e => (hmem e).toLp (S.opK κ B (e : ℝ → ℝ))
      map_add' := fun e₁ e₂ => by
        refine L2Eplus.ext ?_
        have hL1 := (gkerRaw_L1_integral hκ).1
        have hF_L2 : ∀ e : L2Eplus S.P.lo S.P.hi,
            MemLp (fun y' => S.P.φ y' * (e : ℝ → ℝ) y') 2 (volume.restrict (Icc S.P.lo S.P.hi)) := by
          intro e
          obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc S.P.lo S.P.hi)
            hS.strip.φ_smooth.continuous.continuousOn
          refine ((memLp_μEplus_iff.1 (Lp.memLp e)).norm.const_mul (max M 0)).mono'
            (hS.strip.φ_smooth.continuous.aestronglyMeasurable.mul (memLp_μEplus_iff.1 (Lp.memLp e)).aestronglyMeasurable) ?_
          filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_right
            ((show |S.P.φ y| ≤ M by simpa [Real.norm_eq_abs] using hM y hy).trans (le_max_left _ _)) (abs_nonneg _)
        have hint_od : ∀ e : L2Eplus S.P.lo S.P.hi, ∀ᵐ y ∂(volume.restrict (Icc S.P.lo S.P.hi)),
            IntervalIntegrable (fun y' => (gkerRaw κ (y - y') - gkerRaw κ (y + y')) * (S.P.φ y' * (e : ℝ → ℝ) y'))
              volume S.P.lo S.P.hi := by
          intro e
          have h1 := ae_restrict_of_ae (s := Icc S.P.lo S.P.hi)
            (l2_conv_bound measurableSet_Icc hL1 (hF_L2 e)).1
          have h2 : ∀ᵐ y ∂(volume.restrict (Icc S.P.lo S.P.hi)),
              IntegrableOn (fun y' => gkerRaw κ (y + y') * (S.P.φ y' * (e : ℝ → ℝ) y')) (Icc S.P.lo S.P.hi) volume := by
            have hneg := (l2_conv_bound measurableSet_Icc hL1 (hF_L2 e)).1
            have hneg2 : ∀ᵐ y : ℝ ∂volume, IntegrableOn (fun y' => gkerRaw κ (-y - y') * (S.P.φ y' * (e : ℝ → ℝ) y'))
                (Icc S.P.lo S.P.hi) volume := (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae hneg
            filter_upwards [ae_restrict_of_ae hneg2] with y hy
            refine hy.congr_fun (fun y' _ => ?_) measurableSet_Icc
            dsimp only
            rw [show -y - y' = -(y + y') by ring, gkerRaw_neg]
          filter_upwards [h1, h2] with y hy1 hy2
          rw [intervalIntegrable_iff_integrableOn_Icc_of_le hle]
          refine (hy1.sub hy2).congr_fun (fun y' _ => by simp only [Pi.sub_apply]; ring) measurableSet_Icc
        filter_upwards [ae_μEplus_iff.1 (hmem (e₁ + e₂)).coeFn_toLp,
          ae_μEplus_iff.1 (Lp.coeFn_add ((hmem e₁).toLp _) ((hmem e₂).toLp _)),
          ae_μEplus_iff.1 (hmem e₁).coeFn_toLp, ae_μEplus_iff.1 (hmem e₂).coeFn_toLp,
          ae_μEplus_iff.1 (Lp.coeFn_add e₁ e₂), hint_od e₁, hint_od e₂] with y h1 h2 h3 h4 h5 hi1 hi2
        rw [h1, h2, Pi.add_apply, h3, h4]
        unfold Shear.opK Shear.God
        have hg_eq : ∀ v, S.g κ v = gkerRaw κ v := fun v => by rw [hS.hg]; rfl
        simp_rw [hg_eq]
        have hint_eq : (∫ y' in S.P.lo..S.P.hi, (gkerRaw κ (y - y') - gkerRaw κ (y + y')) * (S.P.φ y' * ((e₁ + e₂ : L2Eplus S.P.lo S.P.hi) : ℝ → ℝ) y')) =
            (∫ y' in S.P.lo..S.P.hi, (gkerRaw κ (y - y') - gkerRaw κ (y + y')) * (S.P.φ y' * (e₁ : ℝ → ℝ) y')) +
            (∫ y' in S.P.lo..S.P.hi, (gkerRaw κ (y - y') - gkerRaw κ (y + y')) * (S.P.φ y' * (e₂ : ℝ → ℝ) y')) := by
          rw [← intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_of_le hle,
            intervalIntegral.integral_of_le hle, MeasureTheory.integral_Ioc_eq_integral_Ioo,
            MeasureTheory.integral_Ioc_eq_integral_Ioo, ← MeasureTheory.integral_Icc_eq_integral_Ioo,
            ← MeasureTheory.integral_Icc_eq_integral_Ioo]
          refine integral_congr_ae ?_
          filter_upwards [ae_μEplus_iff.1 (Lp.coeFn_add e₁ e₂)] with y' hy'
          rw [hy', Pi.add_apply]; ring
        rw [h5, Pi.add_apply, hint_eq]; ring
      map_smul' := fun r e => by
        refine L2Eplus.ext ?_
        filter_upwards [ae_μEplus_iff.1 (hmem (r • e)).coeFn_toLp,
          ae_μEplus_iff.1 (Lp.coeFn_smul r ((hmem e).toLp _)),
          ae_μEplus_iff.1 (hmem e).coeFn_toLp, ae_μEplus_iff.1 (Lp.coeFn_smul r e)] with y h1 h2 h3 h4
        rw [RingHom.id_apply, h1, h2, Pi.smul_apply, smul_eq_mul, h3]
        unfold Shear.opK Shear.God
        have hint_eq : (∫ y' in S.P.lo..S.P.hi, (S.g κ (y - y') - S.g κ (y + y')) * (S.P.φ y' * ((r • e : L2Eplus S.P.lo S.P.hi) : ℝ → ℝ) y')) =
            r * ∫ y' in S.P.lo..S.P.hi, (S.g κ (y - y') - S.g κ (y + y')) * (S.P.φ y' * (e : ℝ → ℝ) y') := by
          rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hle,
            intervalIntegral.integral_of_le hle, MeasureTheory.integral_Ioc_eq_integral_Ioo,
            MeasureTheory.integral_Ioc_eq_integral_Ioo, ← MeasureTheory.integral_Icc_eq_integral_Ioo,
            ← MeasureTheory.integral_Icc_eq_integral_Ioo]
          refine integral_congr_ae ?_
          filter_upwards [ae_μEplus_iff.1 (Lp.coeFn_smul r e)] with y' hy'
          rw [hy', Pi.smul_apply, smul_eq_mul]; ring
        have h4' : ((r • e : L2Eplus S.P.lo S.P.hi) : ℝ → ℝ) y = r * (e : ℝ → ℝ) y := by
          simpa [Pi.smul_apply, smul_eq_mul] using h4
        rw [h4', hint_eq]; ring }
    M_K hnorm_bd

lemma opDCLM_coeFn {S : Shear} {c C : ℝ} (hS : GoodShear S c C) {κ B : ℝ} (hκ : 0 < κ) (hB : 0 ≤ B)
    (e : L2Eplus S.P.lo S.P.hi) :
    ((opDCLM hS hκ hB e : L2Eplus S.P.lo S.P.hi) : ℝ → ℝ) =ᵐ[volume.restrict S.P.Eplus]
      S.opD κ B (e : ℝ → ℝ) := by
  unfold opDCLM
  exact ae_μEplus_iff.1 (MemLp.coeFn_toLp (memLp_μEplus_iff.2 ((hS.blocks κ B hκ hB).D_L2 _ (L2Eplus_is_L2 e))))

lemma opKCLM_coeFn {S : Shear} {c C : ℝ} (hS : GoodShear S c C) {κ B : ℝ} (hκ : 0 < κ) (hB : 0 ≤ B)
    (e : L2Eplus S.P.lo S.P.hi) :
    ((opKCLM hS hκ hB e : L2Eplus S.P.lo S.P.hi) : ℝ → ℝ) =ᵐ[volume.restrict S.P.Eplus]
      S.opK κ B (e : ℝ → ℝ) := by
  unfold opKCLM
  exact ae_μEplus_iff.1 (MemLp.coeFn_toLp (memLp_μEplus_iff.2 ((hS.blocks κ B hκ hB).K_L2 _ (L2Eplus_is_L2 e))))

lemma opDCLM_inner {S : Shear} {c C : ℝ} (hS : GoodShear S c C) {κ B : ℝ} (hκ : 0 < κ) (hB : 0 ≤ B)
    (e f : L2Eplus S.P.lo S.P.hi) :
    ⟪e, opDCLM hS hκ hB f⟫ = S.ip (e : ℝ → ℝ) (S.opD κ B (f : ℝ → ℝ)) := by
  have hle := hS.strip.lo_lt_hi.le
  rw [L2Eplus_inner_eq_ip hS]; unfold Shear.ip; congr 1
  rw [intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle,
    MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← MeasureTheory.integral_Icc_eq_integral_Ioo, ← MeasureTheory.integral_Icc_eq_integral_Ioo]
  refine integral_congr_ae ?_
  filter_upwards [opDCLM_coeFn hS hκ hB f] with y hy; rw [hy]

lemma opKCLM_inner {S : Shear} {c C : ℝ} (hS : GoodShear S c C) {κ B : ℝ} (hκ : 0 < κ) (hB : 0 ≤ B)
    (e f : L2Eplus S.P.lo S.P.hi) :
    ⟪e, opKCLM hS hκ hB f⟫ = S.ip (e : ℝ → ℝ) (S.opK κ B (f : ℝ → ℝ)) := by
  have hle := hS.strip.lo_lt_hi.le
  rw [L2Eplus_inner_eq_ip hS]; unfold Shear.ip; congr 1
  rw [intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle,
    MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← MeasureTheory.integral_Icc_eq_integral_Ioo, ← MeasureTheory.integral_Icc_eq_integral_Ioo]
  refine integral_congr_ae ?_
  filter_upwards [opKCLM_coeFn hS hκ hB f] with y hy; rw [hy]

/-- Exact difference of `opDCLM` in `(κ, B)`:
`opDCLM κ B - opDCLM κ' B' = (B - B') • opMultY + symmIntOpCLM (φ (G_{κ'}^{ev} - G_κ^{ev}) φ)`. -/
lemma opDCLM_sub_eq {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    {κ' κ B' B : ℝ} (hκ' : 0 < κ') (hκ : 0 < κ) (hB' : 0 ≤ B') (hB : 0 ≤ B) :
    opDCLM hS hκ hB - opDCLM hS hκ' hB' =
      (B - B') • opMultY hS +
      symmIntOpCLM hS.strip.lo_lt_hi.le
        (fun p => S.P.φ p.1 * ((∫ r in κ'..κ, r⁻¹ * (gkerDerivK r (p.1 - p.2) + gkerDerivK r (p.1 + p.2)))) * S.P.φ p.2)
        (by
          have hcont_K : ContinuousOn (fun p : ℝ × ℝ =>
              ∫ r in κ'..κ, r⁻¹ * (gkerDerivK r (p.1 - p.2) + gkerDerivK r (p.1 + p.2)))
              (Icc S.P.lo S.P.hi ×ˢ Icc S.P.lo S.P.hi) := by
            have hmin_pos : 0 < min κ' κ := lt_min hκ' hκ
            have hbdd : ContinuousOn (fun p : ℝ × ℝ =>
                ∫ r in uIoc κ' κ, r⁻¹ * (gkerDerivK r (p.1 - p.2) + gkerDerivK r (p.1 + p.2)))
                (Icc S.P.lo S.P.hi ×ˢ Icc S.P.lo S.P.hi) := by
              refine continuousOn_of_dominated (bound := fun _ => (min κ' κ)⁻¹ * (2 * π⁻¹)) ?_ ?_
                (integrableOn_const (hs := measure_Ioc_lt_top.ne)) ?_
              · intro p _
                refine ContinuousOn.aestronglyMeasurable (fun r hr => ?_) measurableSet_Ioc
                have hr_pos : 0 < r := lt_of_lt_of_le hmin_pos hr.1.le
                exact ((continuousOn_inv₀.continuousAt (isOpen_ne.mem_nhds hr_pos.ne')).mul
                  ((continuous_gkerDerivK _).add (continuous_gkerDerivK _)).continuousAt).continuousWithinAt
              · intro p _
                filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
                have hr_pos : 0 < r := lt_of_lt_of_le hmin_pos hr.1.le
                rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.2 hr_pos),
                  abs_of_nonneg (add_nonneg (gkerDerivK_nonneg _ _) (gkerDerivK_nonneg _ _))]
                exact mul_le_mul (inv_anti₀ hmin_pos hr.1.le)
                  (by linarith [gkerDerivK_le r (p.1 - p.2), gkerDerivK_le r (p.1 + p.2)])
                  (add_nonneg (gkerDerivK_nonneg _ _) (gkerDerivK_nonneg _ _)) (by positivity)
              · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r _
                have hp := continuous_gkerDerivK_pair r 1
                simp only [one_mul] at hp
                exact (continuous_const.mul hp).continuousOn
            rcases le_or_gt κ' κ with hle | hlt
            · refine hbdd.congr fun p _ => ?_
              rw [intervalIntegral.integral_of_le hle, uIoc_of_le hle]
            · refine hbdd.neg.congr fun p _ => ?_
              simp only [Pi.neg_apply, intervalIntegral.integral_of_ge hlt.le, uIoc_of_ge hlt.le]
          exact (((hS.strip.φ_smooth.continuous.comp continuous_fst).continuousOn.mul hcont_K).mul
            (hS.strip.φ_smooth.continuous.comp continuous_snd).continuousOn)) := by
  have hle := hS.strip.lo_lt_hi.le
  ext e : 1
  refine L2Eplus.ext ?_
  have hL1 := (gkerRaw_L1_integral hκ).1
  have hL1' := (gkerRaw_L1_integral hκ').1
  have hF_L2 : MemLp (fun y' => S.P.φ y' * (e : ℝ → ℝ) y') 2 (volume.restrict (Icc S.P.lo S.P.hi)) := by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc S.P.lo S.P.hi)
      hS.strip.φ_smooth.continuous.continuousOn
    refine ((memLp_μEplus_iff.1 (Lp.memLp e)).norm.const_mul (max M 0)).mono'
      (hS.strip.φ_smooth.continuous.aestronglyMeasurable.mul (memLp_μEplus_iff.1 (Lp.memLp e)).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right
      ((show |S.P.φ y| ≤ M by simpa [Real.norm_eq_abs] using hM y hy).trans (le_max_left _ _)) (abs_nonneg _)
  have hint_ev : ∀ {r : ℝ}, 0 < r → ∀ᵐ y ∂(volume.restrict (Icc S.P.lo S.P.hi)),
      IntervalIntegrable (fun y' => (gkerRaw r (y - y') + gkerRaw r (y + y')) * (S.P.φ y' * (e : ℝ → ℝ) y'))
        volume S.P.lo S.P.hi := by
    intro r hr
    have h1 := ae_restrict_of_ae (s := Icc S.P.lo S.P.hi)
      (l2_conv_bound measurableSet_Icc (gkerRaw_L1_integral hr).1 hF_L2).1
    have h2 : ∀ᵐ y ∂(volume.restrict (Icc S.P.lo S.P.hi)),
        IntegrableOn (fun y' => gkerRaw r (y + y') * (S.P.φ y' * (e : ℝ → ℝ) y')) (Icc S.P.lo S.P.hi) volume := by
      have hneg := (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae
        (l2_conv_bound measurableSet_Icc (gkerRaw_L1_integral hr).1 hF_L2).1
      filter_upwards [ae_restrict_of_ae hneg] with y hy
      exact hy.congr_fun (fun y' _ => by
        dsimp only
        rw [show -y - y' = -(y + y') by ring, gkerRaw_neg]) measurableSet_Icc
    filter_upwards [h1, h2] with y hy1 hy2
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hle]
    exact (hy1.add hy2).congr_fun (fun y' _ => by simp only [Pi.add_apply]; ring) measurableSet_Icc
  filter_upwards [ae_μEplus_iff.1 (Lp.coeFn_sub (opDCLM hS hκ hB e) (opDCLM hS hκ' hB' e)),
    ae_μEplus_iff.1 (Lp.coeFn_add ((B - B') • opMultY hS e) _),
    ae_μEplus_iff.1 (Lp.coeFn_smul (B - B') (opMultY hS e)),
    opDCLM_coeFn hS hκ hB e, opDCLM_coeFn hS hκ' hB' e,
    multCLM_coeFn hle id continuousOn_id e, symmIntOpCLM_coeFn hle _ _ e,
    hint_ev hκ, hint_ev hκ', ae_restrict_mem measurableSet_Icc] with y hs ha hsm hD hD' hM hI hi hi' hy
  have hsub_app : ((opDCLM hS hκ hB - opDCLM hS hκ' hB') e : L2Eplus S.P.lo S.P.hi) =
      opDCLM hS hκ hB e - opDCLM hS hκ' hB' e := rfl
  have hadd_app : ∀ (A B : L2Eplus S.P.lo S.P.hi →L[ℝ] L2Eplus S.P.lo S.P.hi),
      ((A + B) e : L2Eplus S.P.lo S.P.hi) = A e + B e := fun _ _ => rfl
  have hsmul_app : (((B - B') • opMultY hS) e : L2Eplus S.P.lo S.P.hi) = (B - B') • opMultY hS e := rfl
  rw [hsub_app, hadd_app, hsmul_app, hs, Pi.sub_apply, hD, hD', ha, Pi.add_apply, hsm, Pi.smul_apply,
    smul_eq_mul, show opMultY hS e = multCLM hle id continuousOn_id e from rfl, hM, hI]
  unfold Shear.opD Shear.Gev
  rw [hS.hg]
  have hUB1 : |S.UB B y| = S.U y + B * y := abs_of_pos (by
    have := hS.U_lower y hy; have := hS.strip.lo_pos; unfold Shear.UB; nlinarith [hy.1, hS.c_pos])
  have hUB2 : |S.UB B' y| = S.U y + B' * y := abs_of_pos (by
    have := hS.U_lower y hy; have := hS.strip.lo_pos; unfold Shear.UB; nlinarith [hy.1, hS.c_pos])
  rw [hUB1, hUB2]
  have hsub_int :
      (∫ y' in S.P.lo..S.P.hi, (gkerRaw κ' (y - y') + gkerRaw κ' (y + y')) * (S.P.φ y' * (e : ℝ → ℝ) y')) -
      (∫ y' in S.P.lo..S.P.hi, (gkerRaw κ (y - y') + gkerRaw κ (y + y')) * (S.P.φ y' * (e : ℝ → ℝ) y')) =
      ∫ y' in S.P.lo..S.P.hi,
        (∫ r in κ'..κ, r⁻¹ * (gkerDerivK r (y - y') + gkerDerivK r (y + y'))) * (S.P.φ y' * (e : ℝ → ℝ) y') := by
    rw [← intervalIntegral.integral_sub hi' hi, intervalIntegral.integral_of_le hle,
      intervalIntegral.integral_of_le hle, MeasureTheory.integral_Ioc_eq_integral_Ioo,
      MeasureTheory.integral_Ioc_eq_integral_Ioo, ← MeasureTheory.integral_Icc_eq_integral_Ioo,
      ← MeasureTheory.integral_Icc_eq_integral_Ioo]
    have hne : ∀ᵐ y' ∂(volume.restrict (Icc S.P.lo S.P.hi)), y' ≠ y :=
      ae_restrict_of_ae (by
        rw [ae_iff]
        have hset : {y' : ℝ | ¬ y' ≠ y} = {y} := by ext; simp
        rw [hset]; simp)
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc, hne] with y' hy' hne_y
    have hsub1 : gkerRaw κ' (y - y') - gkerRaw κ (y - y') = ∫ r in κ'..κ, r⁻¹ * gkerDerivK r (y - y') := by
      have hv : y - y' ≠ 0 := sub_ne_zero.2 hne_y.symm
      rcases le_or_gt κ' κ with h | h
      · exact gkerRaw_sub_eq_integral hκ' h hv
      · rw [intervalIntegral.integral_symm κ κ', ← gkerRaw_sub_eq_integral hκ h.le hv]; ring
    have hsub2 : gkerRaw κ' (y + y') - gkerRaw κ (y + y') = ∫ r in κ'..κ, r⁻¹ * gkerDerivK r (y + y') := by
      have hv : y + y' ≠ 0 := by linarith [hy.1, hy'.1, hS.strip.lo_pos]
      rcases le_or_gt κ' κ with h | h
      · exact gkerRaw_sub_eq_integral hκ' h hv
      · rw [intervalIntegral.integral_symm κ κ', ← gkerRaw_sub_eq_integral hκ h.le hv]; ring
    have hint_r : ∀ v : ℝ, IntervalIntegrable (fun r => r⁻¹ * gkerDerivK r v) volume κ' κ := fun v => by
      have hmin : 0 < min κ' κ := lt_min hκ' hκ
      have hc : ContinuousOn (fun r => r⁻¹ * gkerDerivK r v) (uIcc κ' κ) :=
        (continuousOn_inv₀.mono (t := uIcc κ' κ) fun r hr => ne_of_gt (lt_of_lt_of_le hmin hr.1)).mul
          (continuous_gkerDerivK v).continuousOn
      exact hc.intervalIntegrable
    have hcomb : (∫ r in κ'..κ, r⁻¹ * (gkerDerivK r (y - y') + gkerDerivK r (y + y'))) =
        (∫ r in κ'..κ, r⁻¹ * gkerDerivK r (y - y')) + ∫ r in κ'..κ, r⁻¹ * gkerDerivK r (y + y') := by
      rw [← intervalIntegral.integral_add (hint_r _) (hint_r _)]
      exact intervalIntegral.integral_congr fun r _ => by ring
    rw [hcomb, ← hsub1, ← hsub2]; ring
  have hpull : (∫ y' in S.P.lo..S.P.hi,
      S.P.φ y * (∫ r in κ'..κ, r⁻¹ * (gkerDerivK r (y - y') + gkerDerivK r (y + y'))) * S.P.φ y' * (e : ℝ → ℝ) y') =
      S.P.φ y * ∫ y' in S.P.lo..S.P.hi,
        (∫ r in κ'..κ, r⁻¹ * (gkerDerivK r (y - y') + gkerDerivK r (y + y'))) * (S.P.φ y' * (e : ℝ → ℝ) y') := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun y' _ => by ring
  have hgker_eq : ∀ r v, gker r v = gkerRaw r v := fun _ _ => rfl
  simp_rw [hgker_eq]
  rw [hpull, ← hsub_int]; dsimp [id]; ring

/-- Exact difference of `opKCLM` in `(κ, B)`:
`opKCLM κ B - opKCLM κ' B' = (B - B') • opMultY + symmIntOpCLM (φ (G_{κ'}^{od} - G_κ^{od}) φ)`. -/
lemma opKCLM_sub_eq {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    {κ' κ B' B : ℝ} (hκ' : 0 < κ') (hκ : 0 < κ) (hB' : 0 ≤ B') (hB : 0 ≤ B) :
    opKCLM hS hκ hB - opKCLM hS hκ' hB' =
      (B - B') • opMultY hS +
      symmIntOpCLM hS.strip.lo_lt_hi.le
        (fun p => S.P.φ p.1 * ((∫ r in κ'..κ, r⁻¹ * (gkerDerivK r (p.1 - p.2) - gkerDerivK r (p.1 + p.2)))) * S.P.φ p.2)
        (by
          have hcont_K : ContinuousOn (fun p : ℝ × ℝ =>
              ∫ r in κ'..κ, r⁻¹ * (gkerDerivK r (p.1 - p.2) - gkerDerivK r (p.1 + p.2)))
              (Icc S.P.lo S.P.hi ×ˢ Icc S.P.lo S.P.hi) := by
            have hmin_pos : 0 < min κ' κ := lt_min hκ' hκ
            have hbdd : ContinuousOn (fun p : ℝ × ℝ =>
                ∫ r in uIoc κ' κ, r⁻¹ * (gkerDerivK r (p.1 - p.2) - gkerDerivK r (p.1 + p.2)))
                (Icc S.P.lo S.P.hi ×ˢ Icc S.P.lo S.P.hi) := by
              refine continuousOn_of_dominated (bound := fun _ => (min κ' κ)⁻¹ * π⁻¹) ?_ ?_
                (integrableOn_const (hs := measure_Ioc_lt_top.ne)) ?_
              · intro p _
                refine ContinuousOn.aestronglyMeasurable (fun r hr => ?_) measurableSet_Ioc
                have hr_pos : 0 < r := lt_of_lt_of_le hmin_pos hr.1.le
                exact ((continuousOn_inv₀.continuousAt (isOpen_ne.mem_nhds hr_pos.ne')).mul
                  ((continuous_gkerDerivK _).sub (continuous_gkerDerivK _)).continuousAt).continuousWithinAt
              · intro p _
                filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
                have hr_pos : 0 < r := lt_of_lt_of_le hmin_pos hr.1.le
                rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.2 hr_pos)]
                have hdiff_le : |gkerDerivK r (p.1 - p.2) - gkerDerivK r (p.1 + p.2)| ≤ π⁻¹ := by
                  rw [abs_le]; constructor <;> linarith [gkerDerivK_nonneg r (p.1 - p.2), gkerDerivK_le r (p.1 - p.2),
                    gkerDerivK_nonneg r (p.1 + p.2), gkerDerivK_le r (p.1 + p.2)]
                exact mul_le_mul (inv_anti₀ hmin_pos hr.1.le) hdiff_le (abs_nonneg _) (by positivity)
              · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r _
                have hp := continuous_gkerDerivK_pair r (-1)
                simp only [neg_one_mul, ← sub_eq_add_neg] at hp
                exact (continuous_const.mul hp).continuousOn
            rcases le_or_gt κ' κ with hle | hlt
            · refine hbdd.congr fun p _ => ?_
              rw [intervalIntegral.integral_of_le hle, uIoc_of_le hle]
            · refine hbdd.neg.congr fun p _ => ?_
              simp only [Pi.neg_apply, intervalIntegral.integral_of_ge hlt.le, uIoc_of_ge hlt.le]
          exact (((hS.strip.φ_smooth.continuous.comp continuous_fst).continuousOn.mul hcont_K).mul
            (hS.strip.φ_smooth.continuous.comp continuous_snd).continuousOn)) := by
  have hle := hS.strip.lo_lt_hi.le
  ext e : 1
  refine L2Eplus.ext ?_
  have hF_L2 : MemLp (fun y' => S.P.φ y' * (e : ℝ → ℝ) y') 2 (volume.restrict (Icc S.P.lo S.P.hi)) := by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc S.P.lo S.P.hi)
      hS.strip.φ_smooth.continuous.continuousOn
    refine ((memLp_μEplus_iff.1 (Lp.memLp e)).norm.const_mul (max M 0)).mono'
      (hS.strip.φ_smooth.continuous.aestronglyMeasurable.mul (memLp_μEplus_iff.1 (Lp.memLp e)).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right
      ((show |S.P.φ y| ≤ M by simpa [Real.norm_eq_abs] using hM y hy).trans (le_max_left _ _)) (abs_nonneg _)
  have hint_od : ∀ {r : ℝ}, 0 < r → ∀ᵐ y ∂(volume.restrict (Icc S.P.lo S.P.hi)),
      IntervalIntegrable (fun y' => (gkerRaw r (y - y') - gkerRaw r (y + y')) * (S.P.φ y' * (e : ℝ → ℝ) y'))
        volume S.P.lo S.P.hi := by
    intro r hr
    have h1 := ae_restrict_of_ae (s := Icc S.P.lo S.P.hi)
      (l2_conv_bound measurableSet_Icc (gkerRaw_L1_integral hr).1 hF_L2).1
    have h2 : ∀ᵐ y ∂(volume.restrict (Icc S.P.lo S.P.hi)),
        IntegrableOn (fun y' => gkerRaw r (y + y') * (S.P.φ y' * (e : ℝ → ℝ) y')) (Icc S.P.lo S.P.hi) volume := by
      have hneg := (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae
        (l2_conv_bound measurableSet_Icc (gkerRaw_L1_integral hr).1 hF_L2).1
      filter_upwards [ae_restrict_of_ae hneg] with y hy
      exact hy.congr_fun (fun y' _ => by
        dsimp only
        rw [show -y - y' = -(y + y') by ring, gkerRaw_neg]) measurableSet_Icc
    filter_upwards [h1, h2] with y hy1 hy2
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hle]
    exact (hy1.sub hy2).congr_fun (fun y' _ => by simp only [Pi.sub_apply]; ring) measurableSet_Icc
  filter_upwards [ae_μEplus_iff.1 (Lp.coeFn_sub (opKCLM hS hκ hB e) (opKCLM hS hκ' hB' e)),
    ae_μEplus_iff.1 (Lp.coeFn_add ((B - B') • opMultY hS e) _),
    ae_μEplus_iff.1 (Lp.coeFn_smul (B - B') (opMultY hS e)),
    opKCLM_coeFn hS hκ hB e, opKCLM_coeFn hS hκ' hB' e,
    multCLM_coeFn hle id continuousOn_id e, symmIntOpCLM_coeFn hle _ _ e,
    hint_od hκ, hint_od hκ', ae_restrict_mem measurableSet_Icc] with y hs ha hsm hK hK' hM hI hi hi' hy
  have hsub_app : ((opKCLM hS hκ hB - opKCLM hS hκ' hB') e : L2Eplus S.P.lo S.P.hi) =
      opKCLM hS hκ hB e - opKCLM hS hκ' hB' e := rfl
  have hadd_app : ∀ (A B : L2Eplus S.P.lo S.P.hi →L[ℝ] L2Eplus S.P.lo S.P.hi),
      ((A + B) e : L2Eplus S.P.lo S.P.hi) = A e + B e := fun _ _ => rfl
  have hsmul_app : (((B - B') • opMultY hS) e : L2Eplus S.P.lo S.P.hi) = (B - B') • opMultY hS e := rfl
  rw [hsub_app, hadd_app, hsmul_app, hs, Pi.sub_apply, hK, hK', ha, Pi.add_apply, hsm, Pi.smul_apply,
    smul_eq_mul, show opMultY hS e = multCLM hle id continuousOn_id e from rfl, hM, hI]
  unfold Shear.opK Shear.God
  rw [hS.hg]
  have hUB1 : |S.UB B y| = S.U y + B * y := abs_of_pos (by
    have := hS.U_lower y hy; have := hS.strip.lo_pos; unfold Shear.UB; nlinarith [hy.1, hS.c_pos])
  have hUB2 : |S.UB B' y| = S.U y + B' * y := abs_of_pos (by
    have := hS.U_lower y hy; have := hS.strip.lo_pos; unfold Shear.UB; nlinarith [hy.1, hS.c_pos])
  rw [hUB1, hUB2]
  have hsub_int :
      (∫ y' in S.P.lo..S.P.hi, (gkerRaw κ' (y - y') - gkerRaw κ' (y + y')) * (S.P.φ y' * (e : ℝ → ℝ) y')) -
      (∫ y' in S.P.lo..S.P.hi, (gkerRaw κ (y - y') - gkerRaw κ (y + y')) * (S.P.φ y' * (e : ℝ → ℝ) y')) =
      ∫ y' in S.P.lo..S.P.hi,
        (∫ r in κ'..κ, r⁻¹ * (gkerDerivK r (y - y') - gkerDerivK r (y + y'))) * (S.P.φ y' * (e : ℝ → ℝ) y') := by
    rw [← intervalIntegral.integral_sub hi' hi, intervalIntegral.integral_of_le hle,
      intervalIntegral.integral_of_le hle, MeasureTheory.integral_Ioc_eq_integral_Ioo,
      MeasureTheory.integral_Ioc_eq_integral_Ioo, ← MeasureTheory.integral_Icc_eq_integral_Ioo,
      ← MeasureTheory.integral_Icc_eq_integral_Ioo]
    have hne : ∀ᵐ y' ∂(volume.restrict (Icc S.P.lo S.P.hi)), y' ≠ y :=
      ae_restrict_of_ae (by
        rw [ae_iff]
        have hset : {y' : ℝ | ¬ y' ≠ y} = {y} := by ext; simp
        rw [hset]; simp)
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc, hne] with y' hy' hne_y
    have hsub1 : gkerRaw κ' (y - y') - gkerRaw κ (y - y') = ∫ r in κ'..κ, r⁻¹ * gkerDerivK r (y - y') := by
      have hv : y - y' ≠ 0 := sub_ne_zero.2 hne_y.symm
      rcases le_or_gt κ' κ with h | h
      · exact gkerRaw_sub_eq_integral hκ' h hv
      · rw [intervalIntegral.integral_symm κ κ', ← gkerRaw_sub_eq_integral hκ h.le hv]; ring
    have hsub2 : gkerRaw κ' (y + y') - gkerRaw κ (y + y') = ∫ r in κ'..κ, r⁻¹ * gkerDerivK r (y + y') := by
      have hv : y + y' ≠ 0 := by linarith [hy.1, hy'.1, hS.strip.lo_pos]
      rcases le_or_gt κ' κ with h | h
      · exact gkerRaw_sub_eq_integral hκ' h hv
      · rw [intervalIntegral.integral_symm κ κ', ← gkerRaw_sub_eq_integral hκ h.le hv]; ring
    have hint_r : ∀ v : ℝ, IntervalIntegrable (fun r => r⁻¹ * gkerDerivK r v) volume κ' κ := fun v => by
      have hmin : 0 < min κ' κ := lt_min hκ' hκ
      have hc : ContinuousOn (fun r => r⁻¹ * gkerDerivK r v) (uIcc κ' κ) :=
        (continuousOn_inv₀.mono (t := uIcc κ' κ) fun r hr => ne_of_gt (lt_of_lt_of_le hmin hr.1)).mul
          (continuous_gkerDerivK v).continuousOn
      exact hc.intervalIntegrable
    have hcomb : (∫ r in κ'..κ, r⁻¹ * (gkerDerivK r (y - y') - gkerDerivK r (y + y'))) =
        (∫ r in κ'..κ, r⁻¹ * gkerDerivK r (y - y')) - ∫ r in κ'..κ, r⁻¹ * gkerDerivK r (y + y') := by
      rw [← intervalIntegral.integral_sub (hint_r _) (hint_r _)]
      exact intervalIntegral.integral_congr fun r _ => by ring
    rw [hcomb, ← hsub1, ← hsub2]; ring
  have hpull : (∫ y' in S.P.lo..S.P.hi,
      S.P.φ y * (∫ r in κ'..κ, r⁻¹ * (gkerDerivK r (y - y') - gkerDerivK r (y + y'))) * S.P.φ y' * (e : ℝ → ℝ) y') =
      S.P.φ y * ∫ y' in S.P.lo..S.P.hi,
        (∫ r in κ'..κ, r⁻¹ * (gkerDerivK r (y - y') - gkerDerivK r (y + y'))) * (S.P.φ y' * (e : ℝ → ℝ) y') := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun y' _ => by ring
  have hgker_eq : ∀ r v, gker r v = gkerRaw r v := fun _ _ => rfl
  simp_rw [hgker_eq]
  rw [hpull, ← hsub_int]; dsimp [id]; ring

private lemma continuousOn_gkerDerivK_rem_ev {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    {κ₀ κ₁ : ℝ} (hκ₀ : 0 < κ₀) (hκ₁ : 0 < κ₁) :
    ContinuousOn
      (fun p : ℝ × ℝ => S.P.φ p.1 * ((∫ r in κ₀..κ₁,
        (r⁻¹ * (gkerDerivK r (p.1 - p.2) + gkerDerivK r (p.1 + p.2)) -
         κ₀⁻¹ * (gkerDerivK κ₀ (p.1 - p.2) + gkerDerivK κ₀ (p.1 + p.2))))) * S.P.φ p.2)
      (Icc S.P.lo S.P.hi ×ˢ Icc S.P.lo S.P.hi) := by
  have hmin : 0 < min κ₀ κ₁ := lt_min hκ₀ hκ₁
  have hcont_sub : ContinuousOn (fun p : ℝ × ℝ =>
      ∫ r in κ₀..κ₁,
        (r⁻¹ * (gkerDerivK r (p.1 - p.2) + gkerDerivK r (p.1 + p.2)) -
         κ₀⁻¹ * (gkerDerivK κ₀ (p.1 - p.2) + gkerDerivK κ₀ (p.1 + p.2))))
      (Icc S.P.lo S.P.hi ×ˢ Icc S.P.lo S.P.hi) := by
    have h1 : ContinuousOn (fun p : ℝ × ℝ =>
        ∫ r in κ₀..κ₁, r⁻¹ * (gkerDerivK r (p.1 - p.2) + gkerDerivK r (p.1 + p.2)))
        (Icc S.P.lo S.P.hi ×ˢ Icc S.P.lo S.P.hi) := by
      have hbdd : ContinuousOn (fun p : ℝ × ℝ =>
          ∫ r in uIoc κ₀ κ₁, r⁻¹ * (gkerDerivK r (p.1 - p.2) + gkerDerivK r (p.1 + p.2)))
          (Icc S.P.lo S.P.hi ×ˢ Icc S.P.lo S.P.hi) := by
        refine continuousOn_of_dominated (bound := fun _ => (min κ₀ κ₁)⁻¹ * (2 * π⁻¹)) ?_ ?_
          (integrableOn_const (hs := measure_Ioc_lt_top.ne)) ?_
        · intro p _
          refine ContinuousOn.aestronglyMeasurable (fun r hr => ?_) measurableSet_Ioc
          have hr_pos : 0 < r := lt_of_lt_of_le hmin hr.1.le
          exact ((continuousOn_inv₀.continuousAt (isOpen_ne.mem_nhds hr_pos.ne')).mul
            ((continuous_gkerDerivK _).add (continuous_gkerDerivK _)).continuousAt).continuousWithinAt
        · intro p _
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
          have hr_pos : 0 < r := lt_of_lt_of_le hmin hr.1.le
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.2 hr_pos),
            abs_of_nonneg (add_nonneg (gkerDerivK_nonneg _ _) (gkerDerivK_nonneg _ _))]
          exact mul_le_mul (inv_anti₀ hmin hr.1.le)
            (by linarith [gkerDerivK_le r (p.1 - p.2), gkerDerivK_le r (p.1 + p.2)])
            (add_nonneg (gkerDerivK_nonneg _ _) (gkerDerivK_nonneg _ _)) (by positivity)
        · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r _
          have hp := continuous_gkerDerivK_pair r 1
          simp only [one_mul] at hp
          exact (continuous_const.mul hp).continuousOn
      rcases le_or_gt κ₀ κ₁ with hle' | hlt'
      · exact hbdd.congr fun p _ => by rw [intervalIntegral.integral_of_le hle', uIoc_of_le hle']
      · exact hbdd.neg.congr fun p _ => by
          simp only [Pi.neg_apply, intervalIntegral.integral_of_ge hlt'.le, uIoc_of_ge hlt'.le]
    have h2 : ContinuousOn (fun p : ℝ × ℝ =>
        (κ₁ - κ₀) * (κ₀⁻¹ * (gkerDerivK κ₀ (p.1 - p.2) + gkerDerivK κ₀ (p.1 + p.2))))
        (Icc S.P.lo S.P.hi ×ˢ Icc S.P.lo S.P.hi) := by
      have hp := continuous_gkerDerivK_pair κ₀ 1
      simp only [one_mul] at hp
      exact (continuous_const.mul (continuous_const.mul hp)).continuousOn
    refine (h1.sub h2).congr fun p _ => ?_
    have hint1 : IntervalIntegrable (fun r => r⁻¹ * (gkerDerivK r (p.1 - p.2) + gkerDerivK r (p.1 + p.2)))
        volume κ₀ κ₁ := by
      have hc : ContinuousOn (fun r => r⁻¹ * (gkerDerivK r (p.1 - p.2) + gkerDerivK r (p.1 + p.2)))
          (uIcc κ₀ κ₁) :=
        (continuousOn_inv₀.mono (t := uIcc κ₀ κ₁) fun r hr => ne_of_gt (lt_of_lt_of_le hmin hr.1)).mul
          ((continuous_gkerDerivK _).add (continuous_gkerDerivK _)).continuousOn
      exact hc.intervalIntegrable
    rw [Pi.sub_apply, intervalIntegral.integral_sub hint1 intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul]
  exact (((hS.strip.φ_smooth.continuous.comp continuous_fst).continuousOn.mul hcont_sub).mul
    (hS.strip.φ_smooth.continuous.comp continuous_snd).continuousOn)

private lemma opDCLM_deriv_split {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    {κ₀ κ₁ : ℝ} (hκ₀ : 0 < κ₀) (hκ₁ : 0 < κ₁)
    (hKc : ContinuousOn
      (fun p : ℝ × ℝ => S.P.φ p.1 * (∫ r in κ₀..κ₁, r⁻¹ * (gkerDerivK r (p.1 - p.2) + gkerDerivK r (p.1 + p.2))) * S.P.φ p.2)
      (Icc S.P.lo S.P.hi ×ˢ Icc S.P.lo S.P.hi)) :
    symmIntOpCLM hS.strip.lo_lt_hi.le
      (fun p => S.P.φ p.1 * (∫ r in κ₀..κ₁, r⁻¹ * (gkerDerivK r (p.1 - p.2) + gkerDerivK r (p.1 + p.2))) * S.P.φ p.2) hKc =
    ((κ₁ - κ₀) * κ₀⁻¹) • opGevDerivK hS κ₀ +
      symmIntOpCLM hS.strip.lo_lt_hi.le _ (continuousOn_gkerDerivK_rem_ev hS hκ₀ hκ₁) := by
  have hle := hS.strip.lo_lt_hi.le
  have hK_R_cont := continuousOn_gkerDerivK_rem_ev hS hκ₀ hκ₁
  have hK_ev_cont : ContinuousOn
      (fun p : ℝ × ℝ => S.P.φ p.1 * (gkerDerivK κ₀ (p.1 - p.2) + gkerDerivK κ₀ (p.1 + p.2)) * S.P.φ p.2)
      (Icc S.P.lo S.P.hi ×ˢ Icc S.P.lo S.P.hi) := by
    have hp := continuous_gkerDerivK_pair κ₀ 1
    simp only [one_mul] at hp
    exact (((hS.strip.φ_smooth.continuous.comp continuous_fst).mul hp).mul
      (hS.strip.φ_smooth.continuous.comp continuous_snd)).continuousOn
  ext e : 1; refine L2Eplus.ext ?_
  filter_upwards [symmIntOpCLM_coeFn hle _ hKc e,
    ae_μEplus_iff.1 (Lp.coeFn_add (((κ₁ - κ₀) * κ₀⁻¹) • opGevDerivK hS κ₀ e) (symmIntOpCLM hle _ hK_R_cont e)),
    ae_μEplus_iff.1 (Lp.coeFn_smul ((κ₁ - κ₀) * κ₀⁻¹) (opGevDerivK hS κ₀ e)),
    symmIntOpCLM_coeFn hle _ hK_ev_cont e, symmIntOpCLM_coeFn hle _ hK_R_cont e,
    ae_restrict_mem measurableSet_Icc] with y h1 h2 h3 h4 h5 hy
  rw [h1, show ((((κ₁ - κ₀) * κ₀⁻¹) • opGevDerivK hS κ₀ + symmIntOpCLM hle _ hK_R_cont) e : L2Eplus S.P.lo S.P.hi) =
    ((κ₁ - κ₀) * κ₀⁻¹) • opGevDerivK hS κ₀ e + symmIntOpCLM hle _ hK_R_cont e from rfl,
    h2, Pi.add_apply, h3, Pi.smul_apply, smul_eq_mul]
  change _ = ((κ₁ - κ₀) * κ₀⁻¹) * ((symmIntOpCLM hle _ hK_ev_cont e : ℝ → ℝ) y) +
    ((symmIntOpCLM hle _ hK_R_cont e : ℝ → ℝ) y)
  rw [h4, h5]
  have hmin : 0 < min κ₀ κ₁ := lt_min hκ₀ hκ₁
  have hint_e : ∀ (K : ℝ × ℝ → ℝ), ContinuousOn K (Icc S.P.lo S.P.hi ×ˢ Icc S.P.lo S.P.hi) →
      IntervalIntegrable (fun y' => K (y, y') * (e : ℝ → ℝ) y') volume S.P.lo S.P.hi := fun K hKc' => by
    obtain ⟨MK, hMK⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hKc'
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hle]
    refine (((memLp_μEplus_iff.1 (Lp.memLp e)).integrable one_le_two).norm.const_mul (max MK 0)).mono'
      (((hKc'.comp (continuous_const.prodMk continuous_id).continuousOn fun y' hy' => ⟨hy, hy'⟩).aestronglyMeasurable
        measurableSet_Icc).mul (memLp_μEplus_iff.1 (Lp.memLp e)).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with y' hy'
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right
      ((show |K (y, y')| ≤ MK by simpa [Real.norm_eq_abs] using hMK (y, y') ⟨hy, hy'⟩).trans (le_max_left _ _)) (abs_nonneg _)
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add
    ((hint_e _ hK_ev_cont).const_mul _) (hint_e _ hK_R_cont)]
  refine intervalIntegral.integral_congr fun y' _ => ?_
  dsimp only
  have hint1 : IntervalIntegrable (fun r => r⁻¹ * (gkerDerivK r (y - y') + gkerDerivK r (y + y')))
      volume κ₀ κ₁ := by
    have hc : ContinuousOn (fun r => r⁻¹ * (gkerDerivK r (y - y') + gkerDerivK r (y + y')))
        (uIcc κ₀ κ₁) :=
      (continuousOn_inv₀.mono (t := uIcc κ₀ κ₁) fun r hr => ne_of_gt (lt_of_lt_of_le hmin hr.1)).mul
        ((continuous_gkerDerivK _).add (continuous_gkerDerivK _)).continuousOn
    exact hc.intervalIntegrable
  rw [intervalIntegral.integral_sub hint1 intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul]
  ring

private lemma continuousOn_gkerDerivK_rem_od {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    {κ₀ κ₁ : ℝ} (hκ₀ : 0 < κ₀) (hκ₁ : 0 < κ₁) :
    ContinuousOn
      (fun p : ℝ × ℝ => S.P.φ p.1 * ((∫ r in κ₀..κ₁,
        (r⁻¹ * (gkerDerivK r (p.1 - p.2) - gkerDerivK r (p.1 + p.2)) -
         κ₀⁻¹ * (gkerDerivK κ₀ (p.1 - p.2) - gkerDerivK κ₀ (p.1 + p.2))))) * S.P.φ p.2)
      (Icc S.P.lo S.P.hi ×ˢ Icc S.P.lo S.P.hi) := by
  have hmin : 0 < min κ₀ κ₁ := lt_min hκ₀ hκ₁
  have hcont_sub : ContinuousOn (fun p : ℝ × ℝ =>
      ∫ r in κ₀..κ₁,
        (r⁻¹ * (gkerDerivK r (p.1 - p.2) - gkerDerivK r (p.1 + p.2)) -
         κ₀⁻¹ * (gkerDerivK κ₀ (p.1 - p.2) - gkerDerivK κ₀ (p.1 + p.2))))
      (Icc S.P.lo S.P.hi ×ˢ Icc S.P.lo S.P.hi) := by
    have h1 : ContinuousOn (fun p : ℝ × ℝ =>
        ∫ r in κ₀..κ₁, r⁻¹ * (gkerDerivK r (p.1 - p.2) - gkerDerivK r (p.1 + p.2)))
        (Icc S.P.lo S.P.hi ×ˢ Icc S.P.lo S.P.hi) := by
      have hbdd : ContinuousOn (fun p : ℝ × ℝ =>
          ∫ r in uIoc κ₀ κ₁, r⁻¹ * (gkerDerivK r (p.1 - p.2) - gkerDerivK r (p.1 + p.2)))
          (Icc S.P.lo S.P.hi ×ˢ Icc S.P.lo S.P.hi) := by
        refine continuousOn_of_dominated (bound := fun _ => (min κ₀ κ₁)⁻¹ * π⁻¹) ?_ ?_
          (integrableOn_const (hs := measure_Ioc_lt_top.ne)) ?_
        · intro p _
          refine ContinuousOn.aestronglyMeasurable (fun r hr => ?_) measurableSet_Ioc
          have hr_pos : 0 < r := lt_of_lt_of_le hmin hr.1.le
          exact ((continuousOn_inv₀.continuousAt (isOpen_ne.mem_nhds hr_pos.ne')).mul
            ((continuous_gkerDerivK _).sub (continuous_gkerDerivK _)).continuousAt).continuousWithinAt
        · intro p _
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
          have hr_pos : 0 < r := lt_of_lt_of_le hmin hr.1.le
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.2 hr_pos)]
          have hdiff_le : |gkerDerivK r (p.1 - p.2) - gkerDerivK r (p.1 + p.2)| ≤ π⁻¹ := by
            rw [abs_le]; constructor <;> linarith [gkerDerivK_nonneg r (p.1 - p.2), gkerDerivK_le r (p.1 - p.2),
              gkerDerivK_nonneg r (p.1 + p.2), gkerDerivK_le r (p.1 + p.2)]
          exact mul_le_mul (inv_anti₀ hmin hr.1.le) hdiff_le (abs_nonneg _) (by positivity)
        · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r _
          have hp := continuous_gkerDerivK_pair r (-1)
          simp only [neg_one_mul, ← sub_eq_add_neg] at hp
          exact (continuous_const.mul hp).continuousOn
      rcases le_or_gt κ₀ κ₁ with hle' | hlt'
      · exact hbdd.congr fun p _ => by rw [intervalIntegral.integral_of_le hle', uIoc_of_le hle']
      · exact hbdd.neg.congr fun p _ => by
          simp only [Pi.neg_apply, intervalIntegral.integral_of_ge hlt'.le, uIoc_of_ge hlt'.le]
    have h2 : ContinuousOn (fun p : ℝ × ℝ =>
        (κ₁ - κ₀) * (κ₀⁻¹ * (gkerDerivK κ₀ (p.1 - p.2) - gkerDerivK κ₀ (p.1 + p.2))))
        (Icc S.P.lo S.P.hi ×ˢ Icc S.P.lo S.P.hi) := by
      have hp := continuous_gkerDerivK_pair κ₀ (-1)
      simp only [neg_one_mul, ← sub_eq_add_neg] at hp
      exact (continuous_const.mul (continuous_const.mul hp)).continuousOn
    refine (h1.sub h2).congr fun p _ => ?_
    have hint1 : IntervalIntegrable (fun r => r⁻¹ * (gkerDerivK r (p.1 - p.2) - gkerDerivK r (p.1 + p.2)))
        volume κ₀ κ₁ := by
      have hc : ContinuousOn (fun r => r⁻¹ * (gkerDerivK r (p.1 - p.2) - gkerDerivK r (p.1 + p.2)))
          (uIcc κ₀ κ₁) :=
        (continuousOn_inv₀.mono (t := uIcc κ₀ κ₁) fun r hr => ne_of_gt (lt_of_lt_of_le hmin hr.1)).mul
          ((continuous_gkerDerivK _).sub (continuous_gkerDerivK _)).continuousOn
      exact hc.intervalIntegrable
    rw [Pi.sub_apply, intervalIntegral.integral_sub hint1 intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul]
  exact (((hS.strip.φ_smooth.continuous.comp continuous_fst).continuousOn.mul hcont_sub).mul
    (hS.strip.φ_smooth.continuous.comp continuous_snd).continuousOn)

private lemma opKCLM_deriv_split {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    {κ₀ κ₁ : ℝ} (hκ₀ : 0 < κ₀) (hκ₁ : 0 < κ₁)
    (hKc : ContinuousOn
      (fun p : ℝ × ℝ => S.P.φ p.1 * (∫ r in κ₀..κ₁, r⁻¹ * (gkerDerivK r (p.1 - p.2) - gkerDerivK r (p.1 + p.2))) * S.P.φ p.2)
      (Icc S.P.lo S.P.hi ×ˢ Icc S.P.lo S.P.hi)) :
    symmIntOpCLM hS.strip.lo_lt_hi.le
      (fun p => S.P.φ p.1 * (∫ r in κ₀..κ₁, r⁻¹ * (gkerDerivK r (p.1 - p.2) - gkerDerivK r (p.1 + p.2))) * S.P.φ p.2) hKc =
    ((κ₁ - κ₀) * κ₀⁻¹) • opGodDerivK hS κ₀ +
      symmIntOpCLM hS.strip.lo_lt_hi.le _ (continuousOn_gkerDerivK_rem_od hS hκ₀ hκ₁) := by
  have hle := hS.strip.lo_lt_hi.le
  have hK_R_cont := continuousOn_gkerDerivK_rem_od hS hκ₀ hκ₁
  have hK_od_cont : ContinuousOn
      (fun p : ℝ × ℝ => S.P.φ p.1 * (gkerDerivK κ₀ (p.1 - p.2) - gkerDerivK κ₀ (p.1 + p.2)) * S.P.φ p.2)
      (Icc S.P.lo S.P.hi ×ˢ Icc S.P.lo S.P.hi) := by
    have hp := continuous_gkerDerivK_pair κ₀ (-1)
    simp only [neg_one_mul, ← sub_eq_add_neg] at hp
    exact (((hS.strip.φ_smooth.continuous.comp continuous_fst).mul hp).mul
      (hS.strip.φ_smooth.continuous.comp continuous_snd)).continuousOn
  ext e : 1; refine L2Eplus.ext ?_
  filter_upwards [symmIntOpCLM_coeFn hle _ hKc e,
    ae_μEplus_iff.1 (Lp.coeFn_add (((κ₁ - κ₀) * κ₀⁻¹) • opGodDerivK hS κ₀ e) (symmIntOpCLM hle _ hK_R_cont e)),
    ae_μEplus_iff.1 (Lp.coeFn_smul ((κ₁ - κ₀) * κ₀⁻¹) (opGodDerivK hS κ₀ e)),
    symmIntOpCLM_coeFn hle _ hK_od_cont e, symmIntOpCLM_coeFn hle _ hK_R_cont e,
    ae_restrict_mem measurableSet_Icc] with y h1 h2 h3 h4 h5 hy
  rw [h1, show ((((κ₁ - κ₀) * κ₀⁻¹) • opGodDerivK hS κ₀ + symmIntOpCLM hle _ hK_R_cont) e : L2Eplus S.P.lo S.P.hi) =
    ((κ₁ - κ₀) * κ₀⁻¹) • opGodDerivK hS κ₀ e + symmIntOpCLM hle _ hK_R_cont e from rfl,
    h2, Pi.add_apply, h3, Pi.smul_apply, smul_eq_mul]
  change _ = ((κ₁ - κ₀) * κ₀⁻¹) * ((symmIntOpCLM hle _ hK_od_cont e : ℝ → ℝ) y) +
    ((symmIntOpCLM hle _ hK_R_cont e : ℝ → ℝ) y)
  rw [h4, h5]
  have hmin : 0 < min κ₀ κ₁ := lt_min hκ₀ hκ₁
  have hint_e : ∀ (K : ℝ × ℝ → ℝ), ContinuousOn K (Icc S.P.lo S.P.hi ×ˢ Icc S.P.lo S.P.hi) →
      IntervalIntegrable (fun y' => K (y, y') * (e : ℝ → ℝ) y') volume S.P.lo S.P.hi := fun K hKc' => by
    obtain ⟨MK, hMK⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hKc'
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hle]
    refine (((memLp_μEplus_iff.1 (Lp.memLp e)).integrable one_le_two).norm.const_mul (max MK 0)).mono'
      (((hKc'.comp (continuous_const.prodMk continuous_id).continuousOn fun y' hy' => ⟨hy, hy'⟩).aestronglyMeasurable
        measurableSet_Icc).mul (memLp_μEplus_iff.1 (Lp.memLp e)).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with y' hy'
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right
      ((show |K (y, y')| ≤ MK by simpa [Real.norm_eq_abs] using hMK (y, y') ⟨hy, hy'⟩).trans (le_max_left _ _)) (abs_nonneg _)
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add
    ((hint_e _ hK_od_cont).const_mul _) (hint_e _ hK_R_cont)]
  refine intervalIntegral.integral_congr fun y' _ => ?_
  dsimp only
  have hint1 : IntervalIntegrable (fun r => r⁻¹ * (gkerDerivK r (y - y') - gkerDerivK r (y + y')))
      volume κ₀ κ₁ := by
    have hc : ContinuousOn (fun r => r⁻¹ * (gkerDerivK r (y - y') - gkerDerivK r (y + y')))
        (uIcc κ₀ κ₁) :=
      (continuousOn_inv₀.mono (t := uIcc κ₀ κ₁) fun r hr => ne_of_gt (lt_of_lt_of_le hmin hr.1)).mul
        ((continuous_gkerDerivK _).sub (continuous_gkerDerivK _)).continuousOn
    exact hc.intervalIntegrable
  rw [intervalIntegral.integral_sub hint1 intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul]
  ring

private lemma clm_deriv_rearr {V : Type*} [AddCommGroup V] [Module ℝ V]
    (b₁ b₀ b' k₁ k₀ k' h : ℝ) (X Y Z : V) :
    (b₁ - b₀) • X + (((k₁ - k₀) * k₀⁻¹) • Y + Z) - h • (b' • X + (k' / k₀) • Y) =
      (b₁ - b₀ - h * b') • X + ((k₁ - k₀ - h * k') * k₀⁻¹) • Y + Z := by
  rw [div_eq_mul_inv]; module

/-- Operator-norm continuity and exact time derivative of `s ↦ opDCLM(κ(s), B(s))` and `opKCLM(κ(s), B(s))`
along any `C¹` trajectory `s ↦ (κ(s), B(s))` with `κ(s) > 0, B(s) ≥ 0`. -/
theorem hasDerivAt_opDCLM_path {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    {κ B : ℝ → ℝ} {s₀ κ' B' : ℝ}
    (hκ : ∀ᶠ s in 𝓝 s₀, 0 < κ s) (hB : ∀ᶠ s in 𝓝 s₀, 0 ≤ B s)
    (hdκ : HasDerivAt κ κ' s₀) (hdB : HasDerivAt B B' s₀)
    (hκ0 : 0 < κ s₀) (hB0 : 0 ≤ B s₀) :
    HasDerivAt
      (fun s => if h : 0 < κ s ∧ 0 ≤ B s then opDCLM hS h.1 h.2 else 0)
      (B' • opMultY hS + (κ' / κ s₀) • opGevDerivK hS (κ s₀)) s₀ := by
  have hle := hS.strip.lo_lt_hi.le
  obtain ⟨Mφ, hMφ⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc S.P.lo S.P.hi)
    hS.strip.φ_smooth.continuous.continuousOn
  set M0 : ℝ := max Mφ 0
  -- Joint continuity of `(r, y, y') ↦ r⁻¹ * (gkerDerivK r (y - y') + gkerDerivK r (y + y'))` on `[κ0/2, 2κ0] × E₊ × E₊`
  have hK_uc : UniformContinuousOn
      (fun q : ℝ × (ℝ × ℝ) => q.1⁻¹ * (gkerDerivK q.1 (q.2.1 - q.2.2) + gkerDerivK q.1 (q.2.1 + q.2.2)))
      (Icc (κ s₀ / 2) (2 * κ s₀) ×ˢ (Icc S.P.lo S.P.hi ×ˢ Icc S.P.lo S.P.hi)) := by
    refine (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).uniformContinuousOn_of_continuous ?_
    have hinv : ContinuousOn (fun q : ℝ × (ℝ × ℝ) => q.1⁻¹)
        (Icc (κ s₀ / 2) (2 * κ s₀) ×ˢ (Icc S.P.lo S.P.hi ×ˢ Icc S.P.lo S.P.hi)) :=
      continuousOn_inv₀.comp continuous_fst.continuousOn (fun q hq => ne_of_gt (by linarith [hq.1.1]))
    have hc1 : Continuous (fun q : ℝ × (ℝ × ℝ) => gkerDerivK q.1 (q.2.1 - q.2.2)) :=
      continuous_comp_triple_sub continuous_gkerDerivK_joint
    have hc2 : Continuous (fun q : ℝ × (ℝ × ℝ) => gkerDerivK q.1 (q.2.1 + q.2.2)) :=
      continuous_comp_triple_add continuous_gkerDerivK_joint
    exact hinv.mul (hc1.add hc2).continuousOn
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  -- Bound the remainder of `B`, `κ`, and the integral kernel separately!
  have hB_o := (hasDerivAt_iff_isLittleO_nhds_zero.1 hdB).bound (c := ε / (3 * (‖opMultY hS‖ + 1))) (by positivity)
  have hκ_o := (hasDerivAt_iff_isLittleO_nhds_zero.1 hdκ).bound
    (c := ε / (3 * ((κ s₀)⁻¹ * ‖opGevDerivK hS (κ s₀)‖ + 1))) (by positivity)
  rw [Metric.uniformContinuousOn_iff] at hK_uc
  set Cscale : ℝ := M0 ^ 2 * (S.P.hi - S.P.lo) * (|κ'| + 1) + 1
  obtain ⟨δK, hδK, hK_close⟩ := hK_uc (ε / (3 * Cscale)) (by positivity)
  have hshift : Tendsto (fun h : ℝ => s₀ + h) (𝓝 0) (𝓝 s₀) := by
    simpa using (continuous_const_add s₀).tendsto 0
  have hκ_near : ∀ᶠ h in 𝓝 (0 : ℝ), |κ (s₀ + h) - κ s₀| < min (κ s₀ / 2) δK := by
    have h1 := (hdκ.continuousAt.tendsto.comp hshift).eventually
      (Metric.ball_mem_nhds (κ s₀) (lt_min (half_pos hκ0) hδK))
    simpa [Metric.mem_ball, Real.dist_eq] using h1
  have hκ_lip : ∀ᶠ h in 𝓝 (0 : ℝ), |κ (s₀ + h) - κ s₀| ≤ (|κ'| + 1) * |h| := by
    have h1 := (hasDerivAt_iff_isLittleO_nhds_zero.1 hdκ).bound (c := 1) zero_lt_one
    filter_upwards [h1] with h hh
    simp only [Real.norm_eq_abs, one_mul, smul_eq_mul] at hh
    have := abs_sub_abs_le_abs_sub (κ (s₀ + h) - κ s₀) (h * κ')
    rw [abs_mul] at this; linarith
  have hdom : ∀ᶠ h in 𝓝 (0 : ℝ), 0 < κ (s₀ + h) ∧ 0 ≤ B (s₀ + h) :=
    (hshift.eventually hκ).and (hshift.eventually hB)
  filter_upwards [hdom, hB_o, hκ_o, hκ_near, hκ_lip] with h hdom_h hBo hκo hκn hκl
  have h0_pair : 0 < κ s₀ ∧ 0 ≤ B s₀ := ⟨hκ0, hB0⟩
  change ‖(if h' : 0 < κ (s₀ + h) ∧ 0 ≤ B (s₀ + h) then opDCLM hS h'.1 h'.2 else 0) -
      (if h' : 0 < κ s₀ ∧ 0 ≤ B s₀ then opDCLM hS h'.1 h'.2 else 0) -
      h • (B' • opMultY hS + (κ' / κ s₀) • opGevDerivK hS (κ s₀))‖ ≤ ε * ‖h‖
  simp only [hdom_h, h0_pair, and_self, ↓reduceDIte]
  rw [opDCLM_sub_eq hS hκ0 hdom_h.1 hB0 hdom_h.2]
  let R_int : L2Eplus S.P.lo S.P.hi →L[ℝ] L2Eplus S.P.lo S.P.hi :=
    symmIntOpCLM hle _ (continuousOn_gkerDerivK_rem_ev hS hκ0 hdom_h.1)
  rw [opDCLM_deriv_split hS hκ0 hdom_h.1 _,
    clm_deriv_rearr (B (s₀ + h)) (B s₀) B' (κ (s₀ + h)) (κ s₀) κ' h (opMultY hS) (opGevDerivK hS (κ s₀)) R_int]
  -- Bound each of the 3 terms by `(ε / 3) * |h|`!
  have hT1 : ‖(B (s₀ + h) - B s₀ - h * B') • opMultY hS‖ ≤ (ε / 3) * ‖h‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    simp only [Real.norm_eq_abs, smul_eq_mul] at hBo
    calc |B (s₀ + h) - B s₀ - h * B'| * ‖opMultY hS‖
        ≤ (ε / (3 * (‖opMultY hS‖ + 1)) * |h|) * ‖opMultY hS‖ :=
          mul_le_mul_of_nonneg_right hBo (norm_nonneg _)
      _ ≤ (ε / (3 * (‖opMultY hS‖ + 1)) * |h|) * (‖opMultY hS‖ + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = (ε / 3) * |h| := by field_simp [show (‖opMultY hS‖ + 1) ≠ 0 by positivity]
      _ = (ε / 3) * ‖h‖ := by rw [Real.norm_eq_abs]
  have hT2 : ‖((κ (s₀ + h) - κ s₀ - h * κ') * (κ s₀)⁻¹) • opGevDerivK hS (κ s₀)‖ ≤ (ε / 3) * ‖h‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.2 hκ0)]
    simp only [Real.norm_eq_abs, smul_eq_mul] at hκo
    calc |κ (s₀ + h) - κ s₀ - h * κ'| * (κ s₀)⁻¹ * ‖opGevDerivK hS (κ s₀)‖
        ≤ (ε / (3 * ((κ s₀)⁻¹ * ‖opGevDerivK hS (κ s₀)‖ + 1)) * |h|) * ((κ s₀)⁻¹ * ‖opGevDerivK hS (κ s₀)‖) := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_right hκo (by positivity)
      _ ≤ (ε / (3 * ((κ s₀)⁻¹ * ‖opGevDerivK hS (κ s₀)‖ + 1)) * |h|) * ((κ s₀)⁻¹ * ‖opGevDerivK hS (κ s₀)‖ + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = (ε / 3) * |h| := by
          have hne : (κ s₀)⁻¹ * ‖opGevDerivK hS (κ s₀)‖ + 1 ≠ 0 := by positivity
          field_simp [hne]
      _ = (ε / 3) * ‖h‖ := by rw [Real.norm_eq_abs]
  have hT3 : ‖R_int‖ ≤ (ε / 3) * ‖h‖ := by
    have hbd_R : ∀ p ∈ Icc S.P.lo S.P.hi ×ˢ Icc S.P.lo S.P.hi,
        |S.P.φ p.1 * (∫ r in (κ s₀)..(κ (s₀ + h)),
          (r⁻¹ * (gkerDerivK r (p.1 - p.2) + gkerDerivK r (p.1 + p.2)) -
           (κ s₀)⁻¹ * (gkerDerivK (κ s₀) (p.1 - p.2) + gkerDerivK (κ s₀) (p.1 + p.2)))) * S.P.φ p.2| ≤
        M0 ^ 2 * (ε / (3 * Cscale)) * ((|κ'| + 1) * |h|) := by
      intro p hp
      have h1 : |S.P.φ p.1| ≤ M0 := (show |S.P.φ p.1| ≤ Mφ by simpa [Real.norm_eq_abs] using hMφ p.1 hp.1).trans (le_max_left _ _)
      have h2 : |S.P.φ p.2| ≤ M0 := (show |S.P.φ p.2| ≤ Mφ by simpa [Real.norm_eq_abs] using hMφ p.2 hp.2).trans (le_max_left _ _)
      have hint_bd : |∫ r in (κ s₀)..(κ (s₀ + h)),
          (r⁻¹ * (gkerDerivK r (p.1 - p.2) + gkerDerivK r (p.1 + p.2)) -
           (κ s₀)⁻¹ * (gkerDerivK (κ s₀) (p.1 - p.2) + gkerDerivK (κ s₀) (p.1 + p.2)))| ≤
          (ε / (3 * Cscale)) * |κ (s₀ + h) - κ s₀| := by
        have hb := intervalIntegral.norm_integral_le_of_norm_le_const
          (f := fun r => r⁻¹ * (gkerDerivK r (p.1 - p.2) + gkerDerivK r (p.1 + p.2)) -
            (κ s₀)⁻¹ * (gkerDerivK (κ s₀) (p.1 - p.2) + gkerDerivK (κ s₀) (p.1 + p.2)))
          (C := ε / (3 * Cscale)) (a := κ s₀) (b := κ (s₀ + h)) (fun r hr => by
            have hr_in : r ∈ Icc (κ s₀ / 2) (2 * κ s₀) := by
              have hr_c : r ∈ uIcc (κ s₀) (κ (s₀ + h)) := uIoc_subset_uIcc hr
              have hlt1 : |κ (s₀ + h) - κ s₀| < κ s₀ / 2 := lt_of_lt_of_le hκn (min_le_left _ _)
              rw [abs_lt] at hlt1
              rcases le_or_gt (κ s₀) (κ (s₀ + h)) with hle' | hlt'
              · rw [uIcc_of_le hle'] at hr_c; constructor <;> linarith [hr_c.1, hr_c.2]
              · rw [uIcc_of_ge hlt'.le] at hr_c; constructor <;> linarith [hr_c.1, hr_c.2]
            have hdist_r : dist (r, p) (κ s₀, p) < δK := by
              rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq]
              have hr_c : r ∈ uIcc (κ s₀) (κ (s₀ + h)) := uIoc_subset_uIcc hr
              have hlt2 : |κ (s₀ + h) - κ s₀| < δK := lt_of_lt_of_le hκn (min_le_right _ _)
              rcases le_or_gt (κ s₀) (κ (s₀ + h)) with hle' | hlt'
              · rw [uIcc_of_le hle'] at hr_c
                rw [abs_of_nonneg (sub_nonneg.2 hr_c.1)]
                rw [abs_of_nonneg (sub_nonneg.2 hle')] at hlt2; linarith [hr_c.2]
              · rw [uIcc_of_ge hlt'.le] at hr_c
                rw [abs_of_nonpos (sub_nonpos.2 hr_c.2)]
                rw [abs_of_nonpos (sub_nonpos.2 hlt'.le)] at hlt2; linarith [hr_c.1]
            have h0_in : (κ s₀, p) ∈ Icc (κ s₀ / 2) (2 * κ s₀) ×ˢ (Icc S.P.lo S.P.hi ×ˢ Icc S.P.lo S.P.hi) :=
              ⟨⟨by linarith, by linarith⟩, hp⟩
            have hcl := hK_close (r, p) ⟨hr_in, hp⟩ (κ s₀, p) h0_in hdist_r
            rw [dist_eq_norm] at hcl
            exact le_of_lt hcl)
        simpa [Real.norm_eq_abs] using hb
      have hint_bd2 : |∫ r in (κ s₀)..(κ (s₀ + h)),
          (r⁻¹ * (gkerDerivK r (p.1 - p.2) + gkerDerivK r (p.1 + p.2)) -
           (κ s₀)⁻¹ * (gkerDerivK (κ s₀) (p.1 - p.2) + gkerDerivK (κ s₀) (p.1 + p.2)))| ≤
          (ε / (3 * Cscale)) * ((|κ'| + 1) * |h|) :=
        hint_bd.trans (mul_le_mul_of_nonneg_left hκl (by positivity))
      rw [abs_mul, abs_mul]
      calc |S.P.φ p.1| * |∫ r in (κ s₀)..(κ (s₀ + h)), _| * |S.P.φ p.2|
          ≤ M0 * ((ε / (3 * Cscale)) * ((|κ'| + 1) * |h|)) * M0 :=
            mul_le_mul (mul_le_mul h1 hint_bd2 (abs_nonneg _) (le_max_right _ _)) h2 (abs_nonneg _) (by positivity)
        _ = M0 ^ 2 * (ε / (3 * Cscale)) * ((|κ'| + 1) * |h|) := by ring
    have hCs_pos : 0 < Cscale := by dsimp [Cscale]; positivity
    refine (symmIntOpCLM_opNorm_le hle _ _ (by positivity) hbd_R).trans ?_
    calc M0 ^ 2 * (ε / (3 * Cscale)) * ((|κ'| + 1) * |h|) * (S.P.hi - S.P.lo)
        = (ε / 3) * ((M0 ^ 2 * (S.P.hi - S.P.lo) * (|κ'| + 1)) / Cscale) * |h| := by ring
      _ ≤ (ε / 3) * 1 * |h| := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) (abs_nonneg _)
          rw [div_le_one hCs_pos]; dsimp [Cscale]; linarith
      _ = (ε / 3) * ‖h‖ := by rw [mul_one, Real.norm_eq_abs]
  calc ‖(B (s₀ + h) - B s₀ - h * B') • opMultY hS +
          ((κ (s₀ + h) - κ s₀ - h * κ') * (κ s₀)⁻¹) • opGevDerivK hS (κ s₀) + R_int‖
      ≤ ‖(B (s₀ + h) - B s₀ - h * B') • opMultY hS‖ +
          ‖((κ (s₀ + h) - κ s₀ - h * κ') * (κ s₀)⁻¹) • opGevDerivK hS (κ s₀)‖ + ‖R_int‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ (ε / 3) * ‖h‖ + (ε / 3) * ‖h‖ + (ε / 3) * ‖h‖ := add_le_add (add_le_add hT1 hT2) hT3
    _ = ε * ‖h‖ := by ring

/-- Exact time derivative of `s ↦ opKCLM(κ(s), B(s))` along any `C¹` trajectory. -/
theorem hasDerivAt_opKCLM_path {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    {κ B : ℝ → ℝ} {s₀ κ' B' : ℝ}
    (hκ : ∀ᶠ s in 𝓝 s₀, 0 < κ s) (hB : ∀ᶠ s in 𝓝 s₀, 0 ≤ B s)
    (hdκ : HasDerivAt κ κ' s₀) (hdB : HasDerivAt B B' s₀)
    (hκ0 : 0 < κ s₀) (hB0 : 0 ≤ B s₀) :
    HasDerivAt
      (fun s => if h : 0 < κ s ∧ 0 ≤ B s then opKCLM hS h.1 h.2 else 0)
      (B' • opMultY hS + (κ' / κ s₀) • opGodDerivK hS (κ s₀)) s₀ := by
  have hle := hS.strip.lo_lt_hi.le
  obtain ⟨Mφ, hMφ⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc S.P.lo S.P.hi)
    hS.strip.φ_smooth.continuous.continuousOn
  set M0 : ℝ := max Mφ 0
  have hK_uc : UniformContinuousOn
      (fun q : ℝ × (ℝ × ℝ) => q.1⁻¹ * (gkerDerivK q.1 (q.2.1 - q.2.2) - gkerDerivK q.1 (q.2.1 + q.2.2)))
      (Icc (κ s₀ / 2) (2 * κ s₀) ×ˢ (Icc S.P.lo S.P.hi ×ˢ Icc S.P.lo S.P.hi)) := by
    refine (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).uniformContinuousOn_of_continuous ?_
    have hinv : ContinuousOn (fun q : ℝ × (ℝ × ℝ) => q.1⁻¹)
        (Icc (κ s₀ / 2) (2 * κ s₀) ×ˢ (Icc S.P.lo S.P.hi ×ˢ Icc S.P.lo S.P.hi)) :=
      continuousOn_inv₀.comp continuous_fst.continuousOn (fun q hq => ne_of_gt (by linarith [hq.1.1]))
    have hc1 : Continuous (fun q : ℝ × (ℝ × ℝ) => gkerDerivK q.1 (q.2.1 - q.2.2)) :=
      continuous_comp_triple_sub continuous_gkerDerivK_joint
    have hc2 : Continuous (fun q : ℝ × (ℝ × ℝ) => gkerDerivK q.1 (q.2.1 + q.2.2)) :=
      continuous_comp_triple_add continuous_gkerDerivK_joint
    exact hinv.mul (hc1.sub hc2).continuousOn
  rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  have hB_o := (hasDerivAt_iff_isLittleO_nhds_zero.1 hdB).bound (c := ε / (3 * (‖opMultY hS‖ + 1))) (by positivity)
  have hκ_o := (hasDerivAt_iff_isLittleO_nhds_zero.1 hdκ).bound
    (c := ε / (3 * ((κ s₀)⁻¹ * ‖opGodDerivK hS (κ s₀)‖ + 1))) (by positivity)
  rw [Metric.uniformContinuousOn_iff] at hK_uc
  set Cscale : ℝ := M0 ^ 2 * (S.P.hi - S.P.lo) * (|κ'| + 1) + 1
  obtain ⟨δK, hδK, hK_close⟩ := hK_uc (ε / (3 * Cscale)) (by positivity)
  have hshift : Tendsto (fun h : ℝ => s₀ + h) (𝓝 0) (𝓝 s₀) := by
    simpa using (continuous_const_add s₀).tendsto 0
  have hκ_near : ∀ᶠ h in 𝓝 (0 : ℝ), |κ (s₀ + h) - κ s₀| < min (κ s₀ / 2) δK := by
    have h1 := (hdκ.continuousAt.tendsto.comp hshift).eventually
      (Metric.ball_mem_nhds (κ s₀) (lt_min (half_pos hκ0) hδK))
    simpa [Metric.mem_ball, Real.dist_eq] using h1
  have hκ_lip : ∀ᶠ h in 𝓝 (0 : ℝ), |κ (s₀ + h) - κ s₀| ≤ (|κ'| + 1) * |h| := by
    have h1 := (hasDerivAt_iff_isLittleO_nhds_zero.1 hdκ).bound (c := 1) zero_lt_one
    filter_upwards [h1] with h hh
    simp only [Real.norm_eq_abs, one_mul, smul_eq_mul] at hh
    have := abs_sub_abs_le_abs_sub (κ (s₀ + h) - κ s₀) (h * κ')
    rw [abs_mul] at this; linarith
  have hdom : ∀ᶠ h in 𝓝 (0 : ℝ), 0 < κ (s₀ + h) ∧ 0 ≤ B (s₀ + h) :=
    (hshift.eventually hκ).and (hshift.eventually hB)
  filter_upwards [hdom, hB_o, hκ_o, hκ_near, hκ_lip] with h hdom_h hBo hκo hκn hκl
  have h0_pair : 0 < κ s₀ ∧ 0 ≤ B s₀ := ⟨hκ0, hB0⟩
  change ‖(if h' : 0 < κ (s₀ + h) ∧ 0 ≤ B (s₀ + h) then opKCLM hS h'.1 h'.2 else 0) -
      (if h' : 0 < κ s₀ ∧ 0 ≤ B s₀ then opKCLM hS h'.1 h'.2 else 0) -
      h • (B' • opMultY hS + (κ' / κ s₀) • opGodDerivK hS (κ s₀))‖ ≤ ε * ‖h‖
  simp only [hdom_h, h0_pair, and_self, ↓reduceDIte]
  rw [opKCLM_sub_eq hS hκ0 hdom_h.1 hB0 hdom_h.2]
  let R_int : L2Eplus S.P.lo S.P.hi →L[ℝ] L2Eplus S.P.lo S.P.hi :=
    symmIntOpCLM hle _ (continuousOn_gkerDerivK_rem_od hS hκ0 hdom_h.1)
  rw [opKCLM_deriv_split hS hκ0 hdom_h.1 _,
    clm_deriv_rearr (B (s₀ + h)) (B s₀) B' (κ (s₀ + h)) (κ s₀) κ' h (opMultY hS) (opGodDerivK hS (κ s₀)) R_int]
  have hT1 : ‖(B (s₀ + h) - B s₀ - h * B') • opMultY hS‖ ≤ (ε / 3) * ‖h‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    simp only [Real.norm_eq_abs, smul_eq_mul] at hBo
    calc |B (s₀ + h) - B s₀ - h * B'| * ‖opMultY hS‖
        ≤ (ε / (3 * (‖opMultY hS‖ + 1)) * |h|) * ‖opMultY hS‖ :=
          mul_le_mul_of_nonneg_right hBo (norm_nonneg _)
      _ ≤ (ε / (3 * (‖opMultY hS‖ + 1)) * |h|) * (‖opMultY hS‖ + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = (ε / 3) * |h| := by field_simp [show (‖opMultY hS‖ + 1) ≠ 0 by positivity]
      _ = (ε / 3) * ‖h‖ := by rw [Real.norm_eq_abs]
  have hT2 : ‖((κ (s₀ + h) - κ s₀ - h * κ') * (κ s₀)⁻¹) • opGodDerivK hS (κ s₀)‖ ≤ (ε / 3) * ‖h‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.2 hκ0)]
    simp only [Real.norm_eq_abs, smul_eq_mul] at hκo
    calc |κ (s₀ + h) - κ s₀ - h * κ'| * (κ s₀)⁻¹ * ‖opGodDerivK hS (κ s₀)‖
        ≤ (ε / (3 * ((κ s₀)⁻¹ * ‖opGodDerivK hS (κ s₀)‖ + 1)) * |h|) * ((κ s₀)⁻¹ * ‖opGodDerivK hS (κ s₀)‖) := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_right hκo (by positivity)
      _ ≤ (ε / (3 * ((κ s₀)⁻¹ * ‖opGodDerivK hS (κ s₀)‖ + 1)) * |h|) * ((κ s₀)⁻¹ * ‖opGodDerivK hS (κ s₀)‖ + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = (ε / 3) * |h| := by
          have hne : (κ s₀)⁻¹ * ‖opGodDerivK hS (κ s₀)‖ + 1 ≠ 0 := by positivity
          field_simp [hne]
      _ = (ε / 3) * ‖h‖ := by rw [Real.norm_eq_abs]
  have hT3 : ‖R_int‖ ≤ (ε / 3) * ‖h‖ := by
    have hbd_R : ∀ p ∈ Icc S.P.lo S.P.hi ×ˢ Icc S.P.lo S.P.hi,
        |S.P.φ p.1 * (∫ r in (κ s₀)..(κ (s₀ + h)),
          (r⁻¹ * (gkerDerivK r (p.1 - p.2) - gkerDerivK r (p.1 + p.2)) -
           (κ s₀)⁻¹ * (gkerDerivK (κ s₀) (p.1 - p.2) - gkerDerivK (κ s₀) (p.1 + p.2)))) * S.P.φ p.2| ≤
        M0 ^ 2 * (ε / (3 * Cscale)) * ((|κ'| + 1) * |h|) := by
      intro p hp
      have h1 : |S.P.φ p.1| ≤ M0 := (show |S.P.φ p.1| ≤ Mφ by simpa [Real.norm_eq_abs] using hMφ p.1 hp.1).trans (le_max_left _ _)
      have h2 : |S.P.φ p.2| ≤ M0 := (show |S.P.φ p.2| ≤ Mφ by simpa [Real.norm_eq_abs] using hMφ p.2 hp.2).trans (le_max_left _ _)
      have hint_bd : |∫ r in (κ s₀)..(κ (s₀ + h)),
          (r⁻¹ * (gkerDerivK r (p.1 - p.2) - gkerDerivK r (p.1 + p.2)) -
           (κ s₀)⁻¹ * (gkerDerivK (κ s₀) (p.1 - p.2) - gkerDerivK (κ s₀) (p.1 + p.2)))| ≤
          (ε / (3 * Cscale)) * |κ (s₀ + h) - κ s₀| := by
        have hb := intervalIntegral.norm_integral_le_of_norm_le_const
          (f := fun r => r⁻¹ * (gkerDerivK r (p.1 - p.2) - gkerDerivK r (p.1 + p.2)) -
            (κ s₀)⁻¹ * (gkerDerivK (κ s₀) (p.1 - p.2) - gkerDerivK (κ s₀) (p.1 + p.2)))
          (C := ε / (3 * Cscale)) (a := κ s₀) (b := κ (s₀ + h)) (fun r hr => by
            have hr_in : r ∈ Icc (κ s₀ / 2) (2 * κ s₀) := by
              have hr_c : r ∈ uIcc (κ s₀) (κ (s₀ + h)) := uIoc_subset_uIcc hr
              have hlt1 : |κ (s₀ + h) - κ s₀| < κ s₀ / 2 := lt_of_lt_of_le hκn (min_le_left _ _)
              rw [abs_lt] at hlt1
              rcases le_or_gt (κ s₀) (κ (s₀ + h)) with hle' | hlt'
              · rw [uIcc_of_le hle'] at hr_c; constructor <;> linarith [hr_c.1, hr_c.2]
              · rw [uIcc_of_ge hlt'.le] at hr_c; constructor <;> linarith [hr_c.1, hr_c.2]
            have hdist_r : dist (r, p) (κ s₀, p) < δK := by
              rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq]
              have hr_c : r ∈ uIcc (κ s₀) (κ (s₀ + h)) := uIoc_subset_uIcc hr
              have hlt2 : |κ (s₀ + h) - κ s₀| < δK := lt_of_lt_of_le hκn (min_le_right _ _)
              rcases le_or_gt (κ s₀) (κ (s₀ + h)) with hle' | hlt'
              · rw [uIcc_of_le hle'] at hr_c
                rw [abs_of_nonneg (sub_nonneg.2 hr_c.1)]
                rw [abs_of_nonneg (sub_nonneg.2 hle')] at hlt2; linarith [hr_c.2]
              · rw [uIcc_of_ge hlt'.le] at hr_c
                rw [abs_of_nonpos (sub_nonpos.2 hr_c.2)]
                rw [abs_of_nonpos (sub_nonpos.2 hlt'.le)] at hlt2; linarith [hr_c.1]
            have h0_in : (κ s₀, p) ∈ Icc (κ s₀ / 2) (2 * κ s₀) ×ˢ (Icc S.P.lo S.P.hi ×ˢ Icc S.P.lo S.P.hi) :=
              ⟨⟨by linarith, by linarith⟩, hp⟩
            have hcl := hK_close (r, p) ⟨hr_in, hp⟩ (κ s₀, p) h0_in hdist_r
            rw [dist_eq_norm] at hcl
            exact le_of_lt hcl)
        simpa [Real.norm_eq_abs] using hb
      have hint_bd2 : |∫ r in (κ s₀)..(κ (s₀ + h)),
          (r⁻¹ * (gkerDerivK r (p.1 - p.2) - gkerDerivK r (p.1 + p.2)) -
           (κ s₀)⁻¹ * (gkerDerivK (κ s₀) (p.1 - p.2) - gkerDerivK (κ s₀) (p.1 + p.2)))| ≤
          (ε / (3 * Cscale)) * ((|κ'| + 1) * |h|) :=
        hint_bd.trans (mul_le_mul_of_nonneg_left hκl (by positivity))
      rw [abs_mul, abs_mul]
      calc |S.P.φ p.1| * |∫ r in (κ s₀)..(κ (s₀ + h)), _| * |S.P.φ p.2|
          ≤ M0 * ((ε / (3 * Cscale)) * ((|κ'| + 1) * |h|)) * M0 :=
            mul_le_mul (mul_le_mul h1 hint_bd2 (abs_nonneg _) (le_max_right _ _)) h2 (abs_nonneg _) (by positivity)
        _ = M0 ^ 2 * (ε / (3 * Cscale)) * ((|κ'| + 1) * |h|) := by ring
    have hCs_pos : 0 < Cscale := by dsimp [Cscale]; positivity
    refine (symmIntOpCLM_opNorm_le hle _ _ (by positivity) hbd_R).trans ?_
    calc M0 ^ 2 * (ε / (3 * Cscale)) * ((|κ'| + 1) * |h|) * (S.P.hi - S.P.lo)
        = (ε / 3) * ((M0 ^ 2 * (S.P.hi - S.P.lo) * (|κ'| + 1)) / Cscale) * |h| := by ring
      _ ≤ (ε / 3) * 1 * |h| := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) (abs_nonneg _)
          rw [div_le_one hCs_pos]; dsimp [Cscale]; linarith
      _ = (ε / 3) * ‖h‖ := by rw [mul_one, Real.norm_eq_abs]
  calc ‖(B (s₀ + h) - B s₀ - h * B') • opMultY hS +
          ((κ (s₀ + h) - κ s₀ - h * κ') * (κ s₀)⁻¹) • opGodDerivK hS (κ s₀) + R_int‖
      ≤ ‖(B (s₀ + h) - B s₀ - h * B') • opMultY hS‖ +
          ‖((κ (s₀ + h) - κ s₀ - h * κ') * (κ s₀)⁻¹) • opGodDerivK hS (κ s₀)‖ + ‖R_int‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ (ε / 3) * ‖h‖ + (ε / 3) * ‖h‖ + (ε / 3) * ‖h‖ := add_le_add (add_le_add hT1 hT2) hT3
    _ = ε * ‖h‖ := by ring

/-! ### Part 3: Strict positivity of `opGevDerivK` and `(e:transverse)` (`sqg.tex` l.1639–1648) -/

/-- Strict positivity of the even Gaussian quadratic form on `[lo, hi]` (`0 < lo < hi`):
if `F ∈ L¹([lo, hi])` has `∫∫ (exp(-((y-y')^2/u)) + exp(-((y+y')^2/u))) F(y) F(y') = 0`,
then `F = 0` a.e. on `[lo, hi]` (via `GkerPos` Gaussian factorization + Stone–Weierstrass on
the exponential subalgebra `span {y ↦ exp (t y)}`). -/
lemma gaussian_ev_quad_pos_of_ne_zero {lo hi u : ℝ} (hlo : 0 < lo) (hlt : lo < hi) (hu : 0 < u)
    {F : ℝ → ℝ} (hF : MemLp F 2 (volume.restrict (Icc lo hi)))
    (hF_nz : 0 < ∫ y in Icc lo hi, F y ^ 2) :
    0 < ∫ y in Icc lo hi, ∫ y' in Icc lo hi,
      (exp (-((y - y') ^ 2 / u)) + exp (-((y + y') ^ 2 / u))) * (F y * F y') := by
  have hF_int : IntegrableOn F (Icc lo hi) volume := hF.integrable one_le_two
  have hnn := gaussian_sym_quad_nonneg hu 1 (Or.inl rfl) hF_int
  rcases eq_or_lt_of_le (by simpa using hnn) with hzero | hpos
  · exfalso
    -- Express the double integral as `(√(π u))⁻¹ * ∫ z, (Iplus z + Iminus z)^2`
    let Iplus : ℝ → ℝ := fun z => ∫ y in Icc lo hi, exp (-2 * (y - z) ^ 2 / u) * F y
    let Iminus : ℝ → ℝ := fun z => ∫ y in Icc lo hi, exp (-2 * (-y - z) ^ 2 / u) * F y
    have hI_cont : Continuous (fun z => Iplus z + Iminus z) := by
      have h1 : Continuous Iplus :=
        continuous_of_dominated (bound := fun y => |F y|)
          (fun z => (by fun_prop : Continuous fun y => exp (-2 * (y - z) ^ 2 / u)).aestronglyMeasurable.mul
            hF_int.aestronglyMeasurable)
          (fun z => Eventually.of_forall fun y => by
            rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
            have hexp : exp (-2 * (y - z) ^ 2 / u) ≤ 1 := by
              rw [← exp_zero]; exact exp_le_exp.2 (by rw [neg_mul, neg_div]; exact neg_nonpos.2 (by positivity))
            exact mul_le_of_le_one_left (abs_nonneg _) hexp)
          hF_int.norm
          (Eventually.of_forall fun y => by fun_prop)
      have h2 : Continuous Iminus :=
        continuous_of_dominated (bound := fun y => |F y|)
          (fun z => (by fun_prop : Continuous fun y => exp (-2 * (-y - z) ^ 2 / u)).aestronglyMeasurable.mul
            hF_int.aestronglyMeasurable)
          (fun z => Eventually.of_forall fun y => by
            rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
            have hexp : exp (-2 * (-y - z) ^ 2 / u) ≤ 1 := by
              rw [← exp_zero]; exact exp_le_exp.2 (by rw [neg_mul, neg_div]; exact neg_nonpos.2 (by positivity))
            exact mul_le_of_le_one_left (abs_nonneg _) hexp)
          hF_int.norm
          (Eventually.of_forall fun y => by fun_prop)
      exact h1.add h2
    -- Prove `∫ z, (Iplus z + Iminus z)^2 = √(π u) * double_integral = 0`
    let μ := volume.restrict (Icc lo hi)
    have hpair : ∀ (a b : ℝ), (a = 1 ∨ a = -1) → (b = 1 ∨ b = -1) →
        Integrable (fun z => (∫ y in Icc lo hi, exp (-2 * (a * y - z) ^ 2 / u) * F y) *
          (∫ y' in Icc lo hi, exp (-2 * (b * y' - z) ^ 2 / u) * F y')) volume ∧
        (∫ z : ℝ, (∫ y in Icc lo hi, exp (-2 * (a * y - z) ^ 2 / u) * F y) *
          (∫ y' in Icc lo hi, exp (-2 * (b * y' - z) ^ 2 / u) * F y')) =
        (√(π * u) / 2) * ∫ y in Icc lo hi, ∫ y' in Icc lo hi,
          exp (-((a * y - b * y') ^ 2 / u)) * (F y * F y') := by
      intro a b _ _
      let G : (ℝ × ℝ) × ℝ → ℝ := fun q =>
        exp (-2 * (a * q.1.1 - q.2) ^ 2 / u) * exp (-2 * (b * q.1.2 - q.2) ^ 2 / u) * (F q.1.1 * F q.1.2)
      have hG_meas : AEStronglyMeasurable G ((μ.prod μ).prod volume) := by
        have hc : Continuous (fun q : (ℝ × ℝ) × ℝ =>
            exp (-2 * (a * q.1.1 - q.2) ^ 2 / u) * exp (-2 * (b * q.1.2 - q.2) ^ 2 / u)) := by fun_prop
        exact hc.aestronglyMeasurable.mul ((hF_int.aestronglyMeasurable.comp_fst.comp_fst).mul
          (hF_int.aestronglyMeasurable.comp_snd.comp_fst))
      have hG_int : Integrable G ((μ.prod μ).prod volume) := by
        rw [integrable_prod_iff hG_meas]
        refine ⟨?_, ?_⟩
        · filter_upwards with p
          have h1 : ∀ z, G (p, z) = (F p.1 * F p.2 * exp (-((a * p.1 - b * p.2) ^ 2 / u))) *
              exp (-(4 / u) * (z - (a * p.1 + b * p.2) / 2) ^ 2) := fun z => by
            dsimp [G]
            have hexp : exp (-2 * (a * p.1 - z) ^ 2 / u) * exp (-2 * (b * p.2 - z) ^ 2 / u) =
                exp (-((a * p.1 - b * p.2) ^ 2 / u)) * exp (-(4 / u) * (z - (a * p.1 + b * p.2) / 2) ^ 2) := by
              rw [← exp_add, ← exp_add]; congr 1; field_simp [hu.ne']; ring
            rw [hexp]; ring
          simp_rw [h1]
          exact ((integrable_exp_neg_mul_sq (by positivity : 0 < 4 / u)).comp_sub_right _).const_mul _
        · have hnorm : ∀ p : ℝ × ℝ, (∫ z : ℝ, ‖G (p, z)‖) =
              (√(π * u) / 2) * exp (-((a * p.1 - b * p.2) ^ 2 / u)) * (|F p.1| * |F p.2|) := fun p => by
            have h2 : ∀ z, ‖G (p, z)‖ = (|F p.1| * |F p.2|) *
                (exp (-2 * (a * p.1 - z) ^ 2 / u) * exp (-2 * (b * p.2 - z) ^ 2 / u)) := fun z => by
              dsimp [G]; simp only [abs_mul, abs_of_pos (exp_pos _)]; ring
            simp_rw [h2]; rw [integral_const_mul, gaussian_conv_id hu (a * p.1) (b * p.2)]; ring
          simp_rw [hnorm]
          refine ((hF_int.norm.mul_prod hF_int.norm).const_mul (√(π * u) / 2)).mono'
            ((by fun_prop : Continuous fun p : ℝ × ℝ => (√(π * u) / 2) * exp (-((a * p.1 - b * p.2) ^ 2 / u))).aestronglyMeasurable.mul
              (hF_int.norm.aestronglyMeasurable.comp_fst.mul hF_int.norm.aestronglyMeasurable.comp_snd)) ?_
          filter_upwards with p
          rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          have hexp : exp (-((a * p.1 - b * p.2) ^ 2 / u)) ≤ 1 := by
            rw [← exp_zero]; exact exp_le_exp.2 (neg_nonpos.2 (by positivity))
          have h1 : (√(π * u) / 2) * exp (-((a * p.1 - b * p.2) ^ 2 / u)) ≤ √(π * u) / 2 :=
            mul_le_of_le_one_right (by positivity) hexp
          exact mul_le_mul_of_nonneg_right h1 (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      have hswap := MeasureTheory.integral_integral_swap (f := fun p z => G (p, z)) hG_int
      have hL : ∀ z : ℝ, (∫ p : ℝ × ℝ, G (p, z) ∂(μ.prod μ)) =
          (∫ y in Icc lo hi, exp (-2 * (a * y - z) ^ 2 / u) * F y) *
          (∫ y' in Icc lo hi, exp (-2 * (b * y' - z) ^ 2 / u) * F y') := fun z => by
        rw [← MeasureTheory.integral_prod_mul]
        refine integral_congr_ae (Eventually.of_forall fun p => by dsimp [G]; ring)
      have hR : ∀ p : ℝ × ℝ, (∫ z : ℝ, G (p, z)) =
          (√(π * u) / 2) * (exp (-((a * p.1 - b * p.2) ^ 2 / u)) * (F p.1 * F p.2)) := fun p => by
        dsimp [G]; rw [integral_mul_const, gaussian_conv_id hu (a * p.1) (b * p.2)]; ring
      have hint_z : Integrable (fun z => (∫ y in Icc lo hi, exp (-2 * (a * y - z) ^ 2 / u) * F y) *
          (∫ y' in Icc lo hi, exp (-2 * (b * y' - z) ^ 2 / u) * F y')) volume :=
        hG_int.integral_prod_right.congr (Eventually.of_forall hL)
      refine ⟨hint_z, ?_⟩
      simp_rw [← hL, ← hswap, hR]
      rw [integral_const_mul, MeasureTheory.integral_prod _ (by
        have h1 := hG_int.integral_prod_left
        have h2 : Integrable (fun p : ℝ × ℝ => (√(π * u) / 2) * (exp (-((a * p.1 - b * p.2) ^ 2 / u)) * (F p.1 * F p.2))) (μ.prod μ) :=
          h1.congr (Eventually.of_forall hR)
        exact (h2.const_mul (√(π * u) / 2)⁻¹).congr (Eventually.of_forall fun p => by
          have hne : √(π * u) / 2 ≠ 0 := by positivity
          field_simp [hne]))]
    have hpp := hpair 1 1 (Or.inl rfl) (Or.inl rfl)
    have hpm := hpair 1 (-1) (Or.inl rfl) (Or.inr rfl)
    have hmp := hpair (-1) 1 (Or.inr rfl) (Or.inl rfl)
    have hmm := hpair (-1) (-1) (Or.inr rfl) (Or.inr rfl)
    have hsq_int : Integrable (fun z => (Iplus z + Iminus z) ^ 2) volume := by
      have heq : (fun z => (Iplus z + Iminus z) ^ 2) = fun z =>
          Iplus z * Iplus z + Iplus z * Iminus z + Iminus z * Iplus z + Iminus z * Iminus z := by ext z; ring
      rw [heq]
      have h1 : Integrable (fun z => Iplus z * Iplus z) volume := by simpa [Iplus] using hpp.1
      have h2 : Integrable (fun z => Iplus z * Iminus z) volume := by simpa [Iplus, Iminus] using hpm.1
      have h3 : Integrable (fun z => Iminus z * Iplus z) volume := by simpa [Iplus, Iminus] using hmp.1
      have h4 : Integrable (fun z => Iminus z * Iminus z) volume := by simpa [Iminus] using hmm.1
      exact ((h1.add h2).add h3).add h4
    have hsq_zero : (∫ z : ℝ, (Iplus z + Iminus z) ^ 2) = 0 := by
      have heq : (∫ z : ℝ, (Iplus z + Iminus z) ^ 2) = ∫ z : ℝ,
          (Iplus z * Iplus z + Iplus z * Iminus z + Iminus z * Iplus z + Iminus z * Iminus z) :=
        integral_congr_ae (Eventually.of_forall fun z => by ring)
      rw [heq]
      have h1 : Integrable (fun z => Iplus z * Iplus z) volume := by simpa only [one_mul] using hpp.1
      have h2 : Integrable (fun z => Iplus z * Iminus z) volume := by simpa only [one_mul, neg_one_mul] using hpm.1
      have h3 : Integrable (fun z => Iminus z * Iplus z) volume := by simpa only [one_mul, neg_one_mul] using hmp.1
      have h4 : Integrable (fun z => Iminus z * Iminus z) volume := by simpa only [neg_one_mul] using hmm.1
      have h12 : Integrable (fun z => Iplus z * Iplus z + Iplus z * Iminus z) volume := h1.add h2
      have h123 : Integrable (fun z => Iplus z * Iplus z + Iplus z * Iminus z + Iminus z * Iplus z) volume := h12.add h3
      rw [integral_add h123 h4, integral_add h12 h3, integral_add h1 h2]
      have e1 : (∫ z, Iplus z * Iplus z) = (√(π * u) / 2) * ∫ y in Icc lo hi, ∫ y' in Icc lo hi, exp (-((y - y') ^ 2 / u)) * (F y * F y') := by
        simpa only [one_mul] using hpp.2
      have e2 : (∫ z, Iplus z * Iminus z) = (√(π * u) / 2) * ∫ y in Icc lo hi, ∫ y' in Icc lo hi, exp (-((y + y') ^ 2 / u)) * (F y * F y') := by
        have h := hpm.2; simp only [one_mul, neg_one_mul, sub_neg_eq_add] at h; exact h
      have e3 : (∫ z, Iminus z * Iplus z) = (√(π * u) / 2) * ∫ y in Icc lo hi, ∫ y' in Icc lo hi, exp (-((y + y') ^ 2 / u)) * (F y * F y') := by
        have h := hmp.2; simp only [neg_one_mul, one_mul] at h
        refine h.trans (congrArg ((√(π * u) / 2) * ·)
          (setIntegral_congr_fun measurableSet_Icc fun y _ =>
            setIntegral_congr_fun measurableSet_Icc fun y' _ => by
              rw [show (-y - y') ^ 2 = (y + y') ^ 2 by ring]))
      have e4 : (∫ z, Iminus z * Iminus z) = (√(π * u) / 2) * ∫ y in Icc lo hi, ∫ y' in Icc lo hi, exp (-((y - y') ^ 2 / u)) * (F y * F y') := by
        have h := hmm.2; simp only [neg_one_mul] at h
        refine h.trans (congrArg ((√(π * u) / 2) * ·)
          (setIntegral_congr_fun measurableSet_Icc fun y _ =>
            setIntegral_congr_fun measurableSet_Icc fun y' _ => by
              rw [show (-y - -y') ^ 2 = (y - y') ^ 2 by ring]))
      rw [e1, e2, e3, e4]
      have hsum_int :
          (∫ y in Icc lo hi, ∫ y' in Icc lo hi, exp (-((y - y') ^ 2 / u)) * (F y * F y')) +
          (∫ y in Icc lo hi, ∫ y' in Icc lo hi, exp (-((y + y') ^ 2 / u)) * (F y * F y')) =
          ∫ y in Icc lo hi, ∫ y' in Icc lo hi, (exp (-((y - y') ^ 2 / u)) + exp (-((y + y') ^ 2 / u))) * (F y * F y') := by
        have hi_e : ∀ sgn : ℝ, IntegrableOn (fun y => ∫ y' in Icc lo hi, exp (-((y + sgn * y') ^ 2 / u)) * (F y * F y')) (Icc lo hi) volume := fun sgn => by
          have h1 : IntegrableOn (fun y => |F y| * ∫ y' in Icc lo hi, |F y'|) (Icc lo hi) volume :=
            hF_int.norm.mul_const _
          refine h1.mono' ?_ ?_
          · have hcont_g : Continuous (fun y => ∫ y' in Icc lo hi, exp (-((y + sgn * y') ^ 2 / u)) * F y') :=
              continuous_of_dominated (bound := fun y' => |F y'|)
                (fun y => (by fun_prop : Continuous fun y' => exp (-((y + sgn * y') ^ 2 / u))).aestronglyMeasurable.mul hF_int.aestronglyMeasurable)
                (fun y => Eventually.of_forall fun y' => by
                  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
                  exact mul_le_of_le_one_left (abs_nonneg _) (by rw [← exp_zero]; exact exp_le_exp.2 (neg_nonpos.2 (by positivity))))
                hF_int.norm (Eventually.of_forall fun y' => by fun_prop)
            refine (hF_int.aestronglyMeasurable.mul hcont_g.aestronglyMeasurable).congr (Eventually.of_forall fun y => ?_)
            rw [Pi.mul_apply, ← integral_const_mul]; congr 1; ext y'; ring
          · filter_upwards with y
            rw [Real.norm_eq_abs]
            have h2 : (∫ y' in Icc lo hi, exp (-((y + sgn * y') ^ 2 / u)) * (F y * F y')) =
                F y * ∫ y' in Icc lo hi, exp (-((y + sgn * y') ^ 2 / u)) * F y' := by
              rw [← integral_const_mul]; congr 1; ext y'; ring
            rw [h2, abs_mul]
            refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            calc |∫ y' in Icc lo hi, exp (-((y + sgn * y') ^ 2 / u)) * F y'|
                ≤ ∫ y' in Icc lo hi, |exp (-((y + sgn * y') ^ 2 / u)) * F y'| := abs_integral_le_integral_abs
              _ ≤ ∫ y' in Icc lo hi, |F y'| := setIntegral_mono_on
                  (hF_int.norm.mono' ((by fun_prop : Continuous fun y' => exp (-((y + sgn * y') ^ 2 / u))).aestronglyMeasurable.mul
                    hF_int.aestronglyMeasurable).norm (Eventually.of_forall fun y' => by
                      rw [Real.norm_eq_abs, abs_abs, abs_mul, abs_of_pos (exp_pos _)]
                      exact mul_le_of_le_one_left (abs_nonneg _) (by rw [← exp_zero]; exact exp_le_exp.2 (neg_nonpos.2 (by positivity)))))
                  hF_int.norm measurableSet_Icc fun y' _ => by
                    rw [abs_mul, abs_of_pos (exp_pos _)]
                    exact mul_le_of_le_one_left (abs_nonneg _) (by rw [← exp_zero]; exact exp_le_exp.2 (neg_nonpos.2 (by positivity)))
        have hi_em : IntegrableOn (fun y => ∫ y' in Icc lo hi, exp (-((y - y') ^ 2 / u)) * (F y * F y')) (Icc lo hi) volume := by
          simpa only [neg_one_mul, ← sub_eq_add_neg] using hi_e (-1)
        have hi_ep : IntegrableOn (fun y => ∫ y' in Icc lo hi, exp (-((y + y') ^ 2 / u)) * (F y * F y')) (Icc lo hi) volume := by
          simpa only [one_mul] using hi_e 1
        rw [← integral_add hi_em hi_ep]
        refine setIntegral_congr_fun measurableSet_Icc fun y _ => ?_
        have hi_in : ∀ sgn : ℝ, IntegrableOn (fun y' => exp (-((y + sgn * y') ^ 2 / u)) * (F y * F y')) (Icc lo hi) volume := fun sgn =>
          (hF_int.norm.const_mul |F y|).mono'
            ((by fun_prop : Continuous fun y' => exp (-((y + sgn * y') ^ 2 / u))).aestronglyMeasurable.mul
              (aestronglyMeasurable_const.mul hF_int.aestronglyMeasurable))
            (Eventually.of_forall fun y' => by
              rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (exp_pos _)]
              have hexp : exp (-((y + sgn * y') ^ 2 / u)) ≤ 1 := by
                rw [← exp_zero]; exact exp_le_exp.2 (neg_nonpos.2 (by positivity))
              calc exp _ * (|F y| * |F y'|) ≤ 1 * (|F y| * |F y'|) :=
                    mul_le_mul_of_nonneg_right hexp (mul_nonneg (abs_nonneg _) (abs_nonneg _))
                _ = |F y| * |F y'| := one_mul _)
        have hi_inm : IntegrableOn (fun y' => exp (-((y - y') ^ 2 / u)) * (F y * F y')) (Icc lo hi) volume := by
          simpa only [neg_one_mul, ← sub_eq_add_neg] using hi_in (-1)
        have hi_inp : IntegrableOn (fun y' => exp (-((y + y') ^ 2 / u)) * (F y * F y')) (Icc lo hi) volume := by
          simpa only [one_mul] using hi_in 1
        rw [← integral_add hi_inm hi_inp]
        refine setIntegral_congr_fun measurableSet_Icc fun y' _ => by ring
      have h0 : (∫ y in Icc lo hi, ∫ y' in Icc lo hi, (exp (-((y - y') ^ 2 / u)) + exp (-((y + y') ^ 2 / u))) * (F y * F y')) = 0 := hzero.symm
      calc (((√(π * u) / 2 * ∫ y in Icc lo hi, ∫ y' in Icc lo hi, exp (-((y - y') ^ 2 / u)) * (F y * F y')) +
              √(π * u) / 2 * ∫ y in Icc lo hi, ∫ y' in Icc lo hi, exp (-((y + y') ^ 2 / u)) * (F y * F y')) +
            √(π * u) / 2 * ∫ y in Icc lo hi, ∫ y' in Icc lo hi, exp (-((y + y') ^ 2 / u)) * (F y * F y')) +
          √(π * u) / 2 * ∫ y in Icc lo hi, ∫ y' in Icc lo hi, exp (-((y - y') ^ 2 / u)) * (F y * F y')
          = √(π * u) * ((∫ y in Icc lo hi, ∫ y' in Icc lo hi, exp (-((y - y') ^ 2 / u)) * (F y * F y')) +
              ∫ y in Icc lo hi, ∫ y' in Icc lo hi, exp (-((y + y') ^ 2 / u)) * (F y * F y')) := by ring
        _ = √(π * u) * 0 := by rw [hsum_int, h0]
        _ = 0 := mul_zero _
    -- Since `(Iplus + Iminus)^2 ≥ 0` is continuous and has integral 0, `Iplus z + Iminus z = 0` for ALL `z : ℝ`!
    have hI_zero : ∀ z : ℝ, Iplus z + Iminus z = 0 := by
      have hae : (fun z => (Iplus z + Iminus z) ^ 2) =ᵐ[volume] 0 :=
        (integral_eq_zero_iff_of_nonneg (fun z => sq_nonneg _) hsq_int).1 hsq_zero
      have hcont_eq : (fun z => (Iplus z + Iminus z) ^ 2) = 0 :=
        Continuous.ae_eq_iff_eq volume (hI_cont.pow 2) continuous_const |>.1 hae
      intro z
      have hz : (Iplus z + Iminus z) ^ 2 = 0 := congrFun hcont_eq z
      exact sq_eq_zero_iff.1 hz
    -- Divide out `exp(-2 z^2 / u)` to get `∫_{lo}^{hi} cosh(t y) * (exp(-2 y^2 / u) * F y) = 0` for ALL `t : ℝ`!
    let w : ℝ → ℝ := fun y => exp (-2 * y ^ 2 / u) * F y
    have hw_int : IntegrableOn w (Icc lo hi) volume :=
      hF_int.norm.mono' ((by fun_prop : Continuous fun y => exp (-2 * y ^ 2 / u)).aestronglyMeasurable.mul
        hF_int.aestronglyMeasurable) (Eventually.of_forall fun y => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
          exact mul_le_of_le_one_left (abs_nonneg _) (by
            rw [← exp_zero]; exact exp_le_exp.2 (by rw [neg_mul, neg_div]; exact neg_nonpos.2 (by positivity))))
    have hcosh_zero : ∀ t : ℝ, (∫ y in Icc lo hi, cosh (t * y) * w y) = 0 := by
      intro t
      set z : ℝ := t * u / 4
      have hz := hI_zero z
      have hsum : Iplus z + Iminus z = 2 * exp (-2 * z ^ 2 / u) * ∫ y in Icc lo hi, cosh (t * y) * w y := by
        dsimp [Iplus, Iminus]
        have hi1 : IntegrableOn (fun y => exp (-2 * (y - z) ^ 2 / u) * F y) (Icc lo hi) volume :=
          hF_int.norm.mono' ((by fun_prop : Continuous fun y => exp (-2 * (y - z) ^ 2 / u)).aestronglyMeasurable.mul
            hF_int.aestronglyMeasurable) (Eventually.of_forall fun y => by
              rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
              exact mul_le_of_le_one_left (abs_nonneg _) (by
                rw [← exp_zero]; exact exp_le_exp.2 (by rw [neg_mul, neg_div]; exact neg_nonpos.2 (by positivity))))
        have hi2 : IntegrableOn (fun y => exp (-2 * (-y - z) ^ 2 / u) * F y) (Icc lo hi) volume :=
          hF_int.norm.mono' ((by fun_prop : Continuous fun y => exp (-2 * (-y - z) ^ 2 / u)).aestronglyMeasurable.mul
            hF_int.aestronglyMeasurable) (Eventually.of_forall fun y => by
              rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
              exact mul_le_of_le_one_left (abs_nonneg _) (by
                rw [← exp_zero]; exact exp_le_exp.2 (by rw [neg_mul, neg_div]; exact neg_nonpos.2 (by positivity))))
        rw [← integral_add hi1 hi2, ← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Icc fun y _ => ?_
        dsimp [w, z]; rw [Real.cosh_eq]
        have he1 : -2 * (y - t * u / 4) ^ 2 / u = (-2 * (t * u / 4) ^ 2 / u) + (t * y + (-2 * y ^ 2 / u)) := by
          field_simp [hu.ne']; ring
        have he2 : -2 * (-y - t * u / 4) ^ 2 / u = (-2 * (t * u / 4) ^ 2 / u) + (-(t * y) + (-2 * y ^ 2 / u)) := by
          field_simp [hu.ne']; ring
        rw [he1, he2, exp_add, exp_add, exp_add, exp_add]; ring
      rw [hsum] at hz
      have hne : 2 * exp (-2 * z ^ 2 / u) ≠ 0 := by positivity
      exact (mul_eq_zero.1 hz).resolve_left hne
    -- Stone–Weierstrass: the subalgebra of `C(Icc lo hi, ℝ)` generated by `{y ↦ cosh (t * y)}` is dense!
    let cFun : ℝ → C(Icc lo hi, ℝ) := fun t => ⟨fun y : Icc lo hi => cosh (t * y.1), by fun_prop⟩
    let S_cosh : Submodule ℝ C(Icc lo hi, ℝ) := Submodule.span ℝ (Set.range cFun)
    have hS_one : (1 : C(Icc lo hi, ℝ)) ∈ S_cosh := by
      have h0 : (1 : C(Icc lo hi, ℝ)) = cFun 0 := by ext y; simp [cFun]
      rw [h0]; exact Submodule.subset_span ⟨0, rfl⟩
    have hS_mul : ∀ f ∈ S_cosh, ∀ g ∈ S_cosh, f * g ∈ S_cosh := by
      intro f hf
      refine Submodule.span_induction (p := fun f _ => ∀ g ∈ S_cosh, f * g ∈ S_cosh) ?_ ?_ ?_ ?_ hf
      · rintro _ ⟨t, rfl⟩ g hg
        refine Submodule.span_induction (p := fun g _ => cFun t * g ∈ S_cosh) ?_ ?_ ?_ ?_ hg
        · rintro _ ⟨s, rfl⟩
          have hprod : cFun t * cFun s = ((1 / 2 : ℝ) • cFun (t + s)) + ((1 / 2 : ℝ) • cFun (t - s)) := by
            ext y
            simp only [mul_apply, add_apply, smul_apply, smul_eq_mul, cFun, ContinuousMap.coe_mk]
            rw [Real.cosh_eq, Real.cosh_eq, Real.cosh_eq, Real.cosh_eq]
            simp only [add_mul, sub_mul, neg_add, neg_sub, exp_add, exp_sub, exp_neg]
            field_simp [exp_ne_zero]; ring
          rw [hprod]
          exact S_cosh.add_mem (S_cosh.smul_mem _ (Submodule.subset_span ⟨t + s, rfl⟩))
            (S_cosh.smul_mem _ (Submodule.subset_span ⟨t - s, rfl⟩))
        · simp [S_cosh.zero_mem]
        · intro g₁ g₂ _ _ ih1 ih2; rw [mul_add]; exact S_cosh.add_mem ih1 ih2
        · intro r g₁ _ ih; rw [mul_smul_comm]; exact S_cosh.smul_mem r ih
      · intro g _; simp [S_cosh.zero_mem]
      · intro f₁ f₂ _ _ ih1 ih2 g hg; rw [add_mul]; exact S_cosh.add_mem (ih1 g hg) (ih2 g hg)
      · intro r f₁ _ ih g hg; rw [smul_mul_assoc]; exact S_cosh.smul_mem r (ih g hg)
    let A : Subalgebra ℝ C(Icc lo hi, ℝ) :=
      { carrier := (S_cosh : Set C(Icc lo hi, ℝ))
        mul_mem' := fun hf hg => hS_mul _ hf _ hg
        one_mem' := hS_one
        add_mem' := fun hf hg => S_cosh.add_mem hf hg
        zero_mem' := S_cosh.zero_mem
        algebraMap_mem' := fun r => by
          have hr : algebraMap ℝ C(Icc lo hi, ℝ) r = r • (1 : C(Icc lo hi, ℝ)) := by
            rw [Algebra.algebraMap_eq_smul_one]
          rw [hr]; exact S_cosh.smul_mem r hS_one }
    have hA_top : A.topologicalClosure = ⊤ := by
      refine ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints A fun y₁ y₂ hne => ?_
      refine ⟨(cFun 1 : Icc lo hi → ℝ), ⟨cFun 1, Submodule.subset_span ⟨1, rfl⟩, rfl⟩, ?_⟩
      intro heq
      apply hne
      apply Subtype.ext
      have h1 : cosh y₁.1 = cosh y₂.1 := by simpa [cFun] using heq
      have hmono : StrictMonoOn cosh (Ici (0 : ℝ)) :=
        strictMonoOn_of_deriv_pos (convex_Ici 0) Real.continuous_cosh.continuousOn fun x hx => by
          rw [Real.deriv_cosh]; exact Real.sinh_pos_iff.2 (by simpa [interior_Ici] using hx)
      exact hmono.injOn (hlo.le.trans y₁.2.1) (hlo.le.trans y₂.2.1) h1
    -- Extend `g : C(Icc lo hi, ℝ)` to `ℝ` by zero outside `Icc lo hi`
    let extC : C(Icc lo hi, ℝ) → ℝ → ℝ := fun g y => if h : y ∈ Icc lo hi then g ⟨y, h⟩ else 0
    have hext_eq : ∀ (g : C(Icc lo hi, ℝ)) (y : ℝ) (hy : y ∈ Icc lo hi), extC g y = g ⟨y, hy⟩ := fun g y hy => by
      simp only [extC, hy, ↓reduceDIte]
    have hext_cont : ∀ g : C(Icc lo hi, ℝ), ContinuousOn (extC g) (Icc lo hi) := fun g =>
      Metric.continuousOn_iff.2 fun y hy ε hε => by
        obtain ⟨δ, hδ, hgδ⟩ := Metric.continuous_iff.1 g.continuous ⟨y, hy⟩ ε hε
        refine ⟨δ, hδ, fun y' hy' hdist => ?_⟩
        rw [hext_eq g y' hy', hext_eq g y hy]
        exact hgδ ⟨y', hy'⟩ hdist
    have hext_int : ∀ g : C(Icc lo hi, ℝ), IntegrableOn (fun y => extC g y * w y) (Icc lo hi) volume := fun g =>
      (hw_int.norm.const_mul ‖g‖).mono'
        (((hext_cont g).aestronglyMeasurable measurableSet_Icc).mul hw_int.aestronglyMeasurable)
        (by
          filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
          rw [Real.norm_eq_abs, abs_mul]
          have hg_le : |extC g y| ≤ ‖g‖ := by
            rw [hext_eq g y hy]
            simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm g ⟨y, hy⟩
          exact mul_le_mul_of_nonneg_right hg_le (abs_nonneg _))
    -- Every `g ∈ A` (= `S_cosh`) has `∫_{lo}^{hi} extC g y * w y = 0`
    have hA_zero : ∀ g ∈ A, (∫ y in Icc lo hi, extC g y * w y) = 0 := by
      intro g hg
      refine Submodule.span_induction (p := fun g _ => (∫ y in Icc lo hi, extC g y * w y) = 0) ?_ ?_ ?_ ?_ hg
      · rintro _ ⟨t, rfl⟩
        have heq_f : Set.EqOn (fun y => extC (cFun t) y * w y) (fun y => cosh (t * y) * w y) (Icc lo hi) :=
          fun y hy => by dsimp only; rw [hext_eq (cFun t) y hy]; rfl
        rw [setIntegral_congr_fun measurableSet_Icc heq_f]
        exact hcosh_zero t
      · simp [extC]
      · intro g₁ g₂ _ _ ih1 ih2
        have hadd : Set.EqOn (fun y => extC (g₁ + g₂) y * w y)
            (fun y => extC g₁ y * w y + extC g₂ y * w y) (Icc lo hi) := fun y hy => by
          dsimp only; rw [hext_eq (g₁ + g₂) y hy, hext_eq g₁ y hy, hext_eq g₂ y hy, FunLike.coe_add, Pi.add_apply, add_mul]
        rw [setIntegral_congr_fun measurableSet_Icc hadd, integral_add (hext_int g₁) (hext_int g₂), ih1, ih2, add_zero]
      · intro r g₁ _ ih
        have hsmul : Set.EqOn (fun y => extC (r • g₁) y * w y)
            (fun y => r * (extC g₁ y * w y)) (Icc lo hi) := fun y hy => by
          dsimp only; rw [hext_eq (r • g₁) y hy, hext_eq g₁ y hy, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, mul_assoc]
        rw [setIntegral_congr_fun measurableSet_Icc hsmul, integral_const_mul, ih, mul_zero]
    -- Extend by continuity of `g ↦ ∫_{lo}^{hi} extC g * w` from dense `A` to ALL `g : C(Icc lo hi, ℝ)`
    have hL_cont : Continuous (fun g : C(Icc lo hi, ℝ) => ∫ y in Icc lo hi, extC g y * w y) := by
      refine Metric.continuous_iff.2 fun g ε hε => ?_
      set W1 : ℝ := ∫ y in Icc lo hi, |w y|
      have hW1_nn : 0 ≤ W1 := integral_nonneg fun _ => abs_nonneg _
      refine ⟨ε / (W1 + 1), by positivity, fun g' hg' => ?_⟩
      rw [Real.dist_eq, ← integral_sub (hext_int g') (hext_int g)]
      have hle1 : |∫ y in Icc lo hi, (extC g' y * w y - extC g y * w y)| ≤ ‖g' - g‖ * W1 := by
        calc |∫ y in Icc lo hi, (extC g' y * w y - extC g y * w y)|
            ≤ ∫ y in Icc lo hi, |extC g' y * w y - extC g y * w y| := abs_integral_le_integral_abs
          _ ≤ ∫ y in Icc lo hi, ‖g' - g‖ * |w y| :=
              setIntegral_mono_on ((hext_int g').sub (hext_int g)).norm (hw_int.norm.const_mul ‖g' - g‖)
                measurableSet_Icc fun y hy => by
                  rw [← sub_mul, abs_mul]
                  have hd : |extC g' y - extC g y| ≤ ‖g' - g‖ := by
                    rw [hext_eq g' y hy, hext_eq g y hy]
                    simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm (g' - g) ⟨y, hy⟩
                  exact mul_le_mul_of_nonneg_right hd (abs_nonneg _)
          _ = ‖g' - g‖ * W1 := integral_const_mul _ _
      have hlt' : ‖g' - g‖ < ε / (W1 + 1) := by rwa [← dist_eq_norm]
      calc |∫ y in Icc lo hi, (extC g' y * w y - extC g y * w y)|
          ≤ ‖g' - g‖ * W1 := hle1
        _ ≤ ‖g' - g‖ * (W1 + 1) := mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
        _ < (ε / (W1 + 1)) * (W1 + 1) := mul_lt_mul_of_pos_right hlt' (by linarith)
        _ = ε := by field_simp [show W1 + 1 ≠ 0 by linarith]
    have hall_zero : ∀ g : C(Icc lo hi, ℝ), (∫ y in Icc lo hi, extC g y * w y) = 0 := by
      intro g
      have hg_cl : g ∈ closure (A : Set C(Icc lo hi, ℝ)) := by
        have hmem : g ∈ A.topologicalClosure := by rw [hA_top]; trivial
        exact hmem
      have hclosed : IsClosed {f : C(Icc lo hi, ℝ) | (∫ y in Icc lo hi, extC f y * w y) = 0} :=
        isClosed_eq hL_cont continuous_const
      exact closure_minimal (fun f hf => hA_zero f hf) hclosed hg_cl
    -- Approximate `(Icc lo hi).indicator w` in `L²(volume)` by continuous `g : ℝ → ℝ` to force `∫ w^2 = 0`!
    have hw_L2 : MemLp w 2 (volume.restrict (Icc lo hi)) :=
      hF.norm.mono' ((by fun_prop : Continuous fun y => exp (-2 * y ^ 2 / u)).aestronglyMeasurable.mul
        hF.aestronglyMeasurable) (Eventually.of_forall fun y => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
          exact mul_le_of_le_one_left (abs_nonneg _) (by
            rw [← exp_zero]; exact exp_le_exp.2 (by rw [neg_mul, neg_div]; exact neg_nonpos.2 (by positivity))))
    have hw_ind_L2 : MemLp ((Icc lo hi).indicator w) 2 volume :=
      (memLp_indicator_iff_restrict measurableSet_Icc.nullMeasurableSet).2 hw_L2
    have hw_sq_zero : (∫ y in Icc lo hi, w y ^ 2) = 0 := by
      have hnn_w : 0 ≤ ∫ y in Icc lo hi, w y ^ 2 := integral_nonneg fun _ => sq_nonneg _
      have hle_eps : ∀ ε > 0, (∫ y in Icc lo hi, w y ^ 2) ≤ ε * (√(∫ y in Icc lo hi, w y ^ 2) + 1) := by
        intro ε hε
        obtain ⟨g, _, hg_eLp, hg_cont, _⟩ :=
          hw_ind_L2.exists_hasCompactSupport_eLpNorm_sub_le (by norm_num : (2 : ENNReal) ≠ ⊤)
            (ENNReal.ofReal_pos.2 hε).ne'
        let gC : C(Icc lo hi, ℝ) := ⟨fun y : Icc lo hi => g y.1, hg_cont.comp continuous_subtypeVal⟩
        have hgw0 : (∫ y in Icc lo hi, g y * w y) = 0 := by
          have heq : Set.EqOn (fun y => extC gC y * w y) (fun y => g y * w y) (Icc lo hi) :=
            fun y hy => by dsimp only; rw [hext_eq gC y hy]; rfl
          rw [← setIntegral_congr_fun measurableSet_Icc heq]; exact hall_zero gC
        have hg_L2 : MemLp g 2 (volume.restrict (Icc lo hi)) := by
          obtain ⟨Mg, hMg⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc lo hi) hg_cont.continuousOn
          refine MemLp.of_bound hg_cont.aestronglyMeasurable (max Mg 0) ?_
          filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
          exact (show |g y| ≤ Mg by simpa [Real.norm_eq_abs] using hMg y hy).trans (le_max_left _ _)
        have hsub_int : (∫ y in Icc lo hi, (w y - g y) * w y) = ∫ y in Icc lo hi, w y ^ 2 := by
          have h1 : (∫ y in Icc lo hi, (w y - g y) * w y) = ∫ y in Icc lo hi, (w y * w y - g y * w y) :=
            setIntegral_congr_fun measurableSet_Icc fun y _ => by ring
          have hww : IntegrableOn (fun y => w y * w y) (Icc lo hi) volume := hw_L2.integrable_mul hw_L2
          have hgw : IntegrableOn (fun y => g y * w y) (Icc lo hi) volume := hg_L2.integrable_mul hw_L2
          rw [h1, integral_sub hww hgw, hgw0, sub_zero]
          exact setIntegral_congr_fun measurableSet_Icc fun y _ => by ring
        have hcs := abs_real_inner_le_norm ((hw_L2.sub hg_L2).toLp (w - g)) (hw_L2.toLp w)
        have hinner : ⟪(hw_L2.sub hg_L2).toLp (w - g), hw_L2.toLp w⟫ = ∫ y in Icc lo hi, (w y - g y) * w y := by
          rw [L2.inner_def]
          refine integral_congr_ae ?_
          filter_upwards [(hw_L2.sub hg_L2).coeFn_toLp, hw_L2.coeFn_toLp] with y hy1 hy2
          simp only [RCLike.inner_apply, conj_trivial, hy1, hy2, Pi.sub_apply]; ring
        have hnw : ‖hw_L2.toLp w‖ = √(∫ y in Icc lo hi, w y ^ 2) := by
          have hsq : ‖hw_L2.toLp w‖ ^ 2 = ∫ y in Icc lo hi, w y ^ 2 := by
            rw [← real_inner_self_eq_norm_sq, L2.inner_def]
            refine integral_congr_ae ?_
            filter_upwards [hw_L2.coeFn_toLp] with y hy
            simp only [RCLike.inner_apply, conj_trivial, hy]; ring
          rw [← sqrt_sq (norm_nonneg _), hsq]
        have hndiff : ‖(hw_L2.sub hg_L2).toLp (w - g)‖ ≤ ε := by
          rw [Lp.norm_toLp]
          have hle_e : eLpNorm (w - g) 2 (volume.restrict (Icc lo hi)) ≤ eLpNorm ((Icc lo hi).indicator w - g) 2 volume := by
            calc eLpNorm (w - g) 2 (volume.restrict (Icc lo hi))
                = eLpNorm ((Icc lo hi).indicator w - g) 2 (volume.restrict (Icc lo hi)) := by
                  refine eLpNorm_congr_ae ?_
                  filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
                  simp [Pi.sub_apply, indicator_of_mem hy]
              _ ≤ eLpNorm ((Icc lo hi).indicator w - g) 2 volume := eLpNorm_mono_measure _ Measure.restrict_le_self
          have hle_of : eLpNorm (w - g) 2 (volume.restrict (Icc lo hi)) ≤ ENNReal.ofReal ε := hle_e.trans hg_eLp
          have htoReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_of
          rwa [ENNReal.toReal_ofReal hε.le] at htoReal
        rw [hinner, hsub_int, abs_of_nonneg hnn_w, hnw] at hcs
        calc ∫ y in Icc lo hi, w y ^ 2
            ≤ ‖(hw_L2.sub hg_L2).toLp (w - g)‖ * √(∫ y in Icc lo hi, w y ^ 2) := hcs
          _ ≤ ε * √(∫ y in Icc lo hi, w y ^ 2) := mul_le_mul_of_nonneg_right hndiff (sqrt_nonneg _)
          _ ≤ ε * (√(∫ y in Icc lo hi, w y ^ 2) + 1) := mul_le_mul_of_nonneg_left (by linarith) hε.le
      by_contra hne
      have hpos_w : 0 < ∫ y in Icc lo hi, w y ^ 2 := lt_of_le_of_ne hnn_w (Ne.symm hne)
      set D : ℝ := √(∫ y in Icc lo hi, w y ^ 2) + 1
      have hD : 0 < D := by positivity
      have hcontra := hle_eps ((∫ y in Icc lo hi, w y ^ 2) / (2 * D)) (by positivity)
      have hsimp : (∫ y in Icc lo hi, w y ^ 2) / (2 * D) * D = (∫ y in Icc lo hi, w y ^ 2) / 2 := by
        field_simp [hD.ne']
      linarith
    -- Contradict `0 < ∫ F^2` via `exp(-4 hi^2 / u) * F(y)^2 ≤ w(y)^2` on `Icc lo hi`
    have hlow : exp (-4 * hi ^ 2 / u) * (∫ y in Icc lo hi, F y ^ 2) ≤ ∫ y in Icc lo hi, w y ^ 2 := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on (hF.integrable_sq.const_mul _) hw_L2.integrable_sq measurableSet_Icc fun y hy => ?_
      dsimp [w]; rw [mul_pow, ← exp_natCast_mul]
      refine mul_le_mul_of_nonneg_right (exp_le_exp.2 ?_) (sq_nonneg _)
      have hy2 : y ^ 2 ≤ hi ^ 2 := by
        have h1 : 0 ≤ y := hlo.le.trans hy.1
        nlinarith [hy.2]
      have hdiv : (4 * y ^ 2) / u ≤ (4 * hi ^ 2) / u := div_le_div_of_nonneg_right (by linarith) hu.le
      have hrew1 : (2 : ℕ) * (-2 * y ^ 2 / u) = -(4 * y ^ 2 / u) := by push_cast; ring
      have hrew2 : -4 * hi ^ 2 / u = -(4 * hi ^ 2 / u) := by ring
      linarith
    have hpos_low : 0 < exp (-4 * hi ^ 2 / u) * (∫ y in Icc lo hi, F y ^ 2) := mul_pos (exp_pos _) hF_nz
    linarith
  · exact hpos

/-- Strict positivity of `opGevDerivK hS κ`: whenever `φ * e ≠ 0` in `L²(E₊)`,
`0 < ⟪e, opGevDerivK hS κ e⟫` (`sqg.tex` l.1648). -/
theorem opGevDerivK_strict_pos {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    {κ : ℝ} (hκ : 0 < κ) (e : L2Eplus S.P.lo S.P.hi)
    (hne : 0 < ∫ y in Icc S.P.lo S.P.hi, (S.P.φ y * (e : ℝ → ℝ) y) ^ 2) :
    0 < ⟪e, opGevDerivK hS κ e⟫ := by
  let F : ℝ → ℝ := fun y => S.P.φ y * (e : ℝ → ℝ) y
  have hF_L2 : MemLp F 2 (volume.restrict (Icc S.P.lo S.P.hi)) := by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc S.P.lo S.P.hi)
      hS.strip.φ_smooth.continuous.continuousOn
    refine ((memLp_μEplus_iff.1 (Lp.memLp e)).norm.const_mul (max M 0)).mono'
      (hS.strip.φ_smooth.continuous.aestronglyMeasurable.mul (memLp_μEplus_iff.1 (Lp.memLp e)).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right
      ((show |S.P.φ y| ≤ M by simpa [Real.norm_eq_abs] using hM y hy).trans (le_max_left _ _)) (abs_nonneg _)
  have hF : IntegrableOn F (Icc S.P.lo S.P.hi) volume := hF_L2.integrable one_le_two
  rw [opGevDerivK, symmIntOpCLM_inner]
  have hrew : (∫ y in Icc S.P.lo S.P.hi, ∫ y' in Icc S.P.lo S.P.hi,
      S.P.φ y * (gkerDerivK κ (y - y') + gkerDerivK κ (y + y')) * S.P.φ y' * ((e : ℝ → ℝ) y * (e : ℝ → ℝ) y')) =
      ∫ y in Icc S.P.lo S.P.hi, ∫ y' in Icc S.P.lo S.P.hi,
        (gkerDerivK κ (y - y') + gkerDerivK κ (y + y')) * (F y * F y') :=
    setIntegral_congr_fun measurableSet_Icc fun y _ =>
      setIntegral_congr_fun measurableSet_Icc fun y' _ => by dsimp [F]; ring
  rw [hrew]
  -- Fubini rewrite into `π⁻¹ * ∫ u > 0, exp(-u) * Q(u)` where `Q(u) > 0` for EVERY `u > 0`
  let μ := volume.restrict (Icc S.P.lo S.P.hi)
  let μI := volume.restrict (Ioi (0 : ℝ))
  let Φ : (ℝ × ℝ) × ℝ → ℝ := fun q =>
    (exp (-q.2 - κ ^ 2 * (q.1.1 - q.1.2) ^ 2 / (4 * q.2)) +
      exp (-q.2 - κ ^ 2 * (q.1.1 + q.1.2) ^ 2 / (4 * q.2))) * (F q.1.1 * F q.1.2)
  have hΦ_meas : AEStronglyMeasurable Φ ((μ.prod μ).prod μI) := by
    have hcont : ContinuousOn (fun q : (ℝ × ℝ) × ℝ =>
        exp (-q.2 - κ ^ 2 * (q.1.1 - q.1.2) ^ 2 / (4 * q.2)) +
        exp (-q.2 - κ ^ 2 * (q.1.1 + q.1.2) ^ 2 / (4 * q.2))) (univ ×ˢ Ioi (0 : ℝ)) := by
      intro q hq
      have hq0 : q.2 ≠ 0 := ne_of_gt hq.2
      exact (by fun_prop (disch := positivity) : ContinuousAt _ q).continuousWithinAt
    have hsm : AEStronglyMeasurable (fun q : (ℝ × ℝ) × ℝ =>
        exp (-q.2 - κ ^ 2 * (q.1.1 - q.1.2) ^ 2 / (4 * q.2)) +
        exp (-q.2 - κ ^ 2 * (q.1.1 + q.1.2) ^ 2 / (4 * q.2))) ((μ.prod μ).prod μI) := by
      have h1 := hcont.aestronglyMeasurable (μ := (μ.prod μ).prod volume) (MeasurableSet.univ.prod measurableSet_Ioi)
      rwa [← Measure.prod_restrict, Measure.restrict_univ] at h1
    exact hsm.mul ((hF.aestronglyMeasurable.comp_fst.comp_fst).mul (hF.aestronglyMeasurable.comp_snd.comp_fst))
  have hΦ_int : Integrable Φ ((μ.prod μ).prod μI) := by
    have hdom : Integrable (fun q : (ℝ × ℝ) × ℝ => (2 * (|F q.1.1| * |F q.1.2|)) * exp (-q.2)) ((μ.prod μ).prod μI) :=
      ((hF.norm.mul_prod hF.norm).const_mul 2).mul_prod
        (by simpa [IntegrableOn] using integrableOn_exp_mul_Ioi (a := -1) (by norm_num) 0)
    refine hdom.mono' hΦ_meas ?_
    have hmem : ∀ᵐ q : (ℝ × ℝ) × ℝ ∂((μ.prod μ).prod μI), q.1 ∈ (univ : Set (ℝ × ℝ)) ∧ q.2 ∈ Ioi (0 : ℝ) := by
      rw [Measure.ae_prod_iff_ae_ae (MeasurableSet.univ.prod measurableSet_Ioi)]
      filter_upwards with _
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu; exact ⟨trivial, hu⟩
    filter_upwards [hmem] with q hq
    have hq_pos : 0 < q.2 := hq.2
    dsimp [Φ]; rw [abs_mul, abs_mul, abs_of_pos (add_pos (exp_pos _) (exp_pos _))]
    have h1 : exp (-q.2 - κ ^ 2 * (q.1.1 - q.1.2) ^ 2 / (4 * q.2)) ≤ exp (-q.2) :=
      exp_le_exp.2 (sub_le_self (-q.2) (by positivity))
    have h2 : exp (-q.2 - κ ^ 2 * (q.1.1 + q.1.2) ^ 2 / (4 * q.2)) ≤ exp (-q.2) :=
      exp_le_exp.2 (sub_le_self (-q.2) (by positivity))
    have h3 : exp (-q.2 - κ ^ 2 * (q.1.1 - q.1.2) ^ 2 / (4 * q.2)) +
        exp (-q.2 - κ ^ 2 * (q.1.1 + q.1.2) ^ 2 / (4 * q.2)) ≤ 2 * exp (-q.2) := by linarith
    calc _ ≤ (2 * exp (-q.2)) * (|F q.1.1| * |F q.1.2|) :=
          mul_le_mul_of_nonneg_right h3 (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      _ = 2 * (|F q.1.1| * |F q.1.2|) * exp (-q.2) := by ring
  have hinner : ∀ p : ℝ × ℝ,
      π⁻¹ * (∫ u in Ioi (0 : ℝ), Φ (p, u)) =
      (gkerDerivK κ (p.1 - p.2) + gkerDerivK κ (p.1 + p.2)) * (F p.1 * F p.2) := fun p => by
    dsimp [Φ, gkerDerivK]
    rw [integral_mul_const, integral_add (gkerDerivK_integrand_integrable κ (p.1 - p.2))
      (gkerDerivK_integrand_integrable κ (p.1 + p.2))]; ring
  have heq : (∫ y in Icc S.P.lo S.P.hi, ∫ y' in Icc S.P.lo S.P.hi,
      (gkerDerivK κ (y - y') + gkerDerivK κ (y + y')) * (F y * F y')) =
      π⁻¹ * ∫ u in Ioi (0 : ℝ), ∫ p : ℝ × ℝ, Φ (p, u) ∂(μ.prod μ) := by
    have hswap := MeasureTheory.integral_integral_swap (f := fun p u => Φ (p, u)) hΦ_int
    rw [← hswap, ← integral_const_mul]
    have hprod_eq : (∫ p : ℝ × ℝ, π⁻¹ * (∫ u in Ioi (0 : ℝ), Φ (p, u)) ∂(μ.prod μ)) =
        ∫ y in Icc S.P.lo S.P.hi, ∫ y' in Icc S.P.lo S.P.hi,
          (gkerDerivK κ (y - y') + gkerDerivK κ (y + y')) * (F y * F y') := by
      simp_rw [hinner]
      have hint_p : Integrable (fun p : ℝ × ℝ => (gkerDerivK κ (p.1 - p.2) + gkerDerivK κ (p.1 + p.2)) * (F p.1 * F p.2))
          (μ.prod μ) := (hΦ_int.integral_prod_left.const_mul π⁻¹).congr (Eventually.of_forall hinner)
      exact MeasureTheory.integral_prod _ hint_p
    rw [← hprod_eq]
  rw [heq]
  have hslice_pos : ∀ u ∈ Ioi (0 : ℝ), 0 < ∫ p : ℝ × ℝ, Φ (p, u) ∂(μ.prod μ) := by
    intro u hu
    have hu_pos : 0 < u := hu
    have hΦ_u : Integrable (fun p : ℝ × ℝ => Φ (p, u)) (μ.prod μ) := by
      have hdom : Integrable (fun p : ℝ × ℝ => (2 * exp (-u)) * (|F p.1| * |F p.2|)) (μ.prod μ) :=
        (hF.norm.mul_prod hF.norm).const_mul (2 * exp (-u))
      refine hdom.mono' ?_ ?_
      · have hc : Continuous (fun p : ℝ × ℝ =>
            exp (-u - κ ^ 2 * (p.1 - p.2) ^ 2 / (4 * u)) + exp (-u - κ ^ 2 * (p.1 + p.2) ^ 2 / (4 * u))) := by
          have hu0 : u ≠ 0 := hu_pos.ne'
          fun_prop (disch := positivity)
        exact hc.aestronglyMeasurable.mul (hF.aestronglyMeasurable.comp_fst.mul hF.aestronglyMeasurable.comp_snd)
      · filter_upwards with p
        dsimp [Φ]; rw [abs_mul, abs_mul, abs_of_pos (add_pos (exp_pos _) (exp_pos _))]
        have h1 : exp (-u - κ ^ 2 * (p.1 - p.2) ^ 2 / (4 * u)) ≤ exp (-u) :=
          exp_le_exp.2 (sub_le_self (-u) (by positivity))
        have h2 : exp (-u - κ ^ 2 * (p.1 + p.2) ^ 2 / (4 * u)) ≤ exp (-u) :=
          exp_le_exp.2 (sub_le_self (-u) (by positivity))
        exact mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    rw [MeasureTheory.integral_prod _ hΦ_u]
    have hfac : (∫ y in Icc S.P.lo S.P.hi, ∫ y' in Icc S.P.lo S.P.hi, Φ ((y, y'), u)) =
        exp (-u) * ∫ y in Icc S.P.lo S.P.hi, ∫ y' in Icc S.P.lo S.P.hi,
          (exp (-((y - y') ^ 2 / (4 * u / κ ^ 2))) + exp (-((y + y') ^ 2 / (4 * u / κ ^ 2)))) * (F y * F y') := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Icc fun y _ => ?_
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Icc fun y' _ => ?_
      dsimp [Φ]
      have h1 : -u - κ ^ 2 * (y - y') ^ 2 / (4 * u) = -u + -((y - y') ^ 2 / (4 * u / κ ^ 2)) := by
        field_simp [hκ.ne', hu_pos.ne']; ring
      have h2 : -u - κ ^ 2 * (y + y') ^ 2 / (4 * u) = -u + -((y + y') ^ 2 / (4 * u / κ ^ 2)) := by
        field_simp [hκ.ne', hu_pos.ne']; ring
      rw [h1, h2, exp_add, exp_add]; ring
    rw [hfac]
    exact mul_pos (exp_pos _)
      (gaussian_ev_quad_pos_of_ne_zero hS.strip.lo_pos hS.strip.lo_lt_hi (by positivity) hF_L2 hne)
  have hint_pos : 0 < ∫ u in Ioi (0 : ℝ), ∫ p : ℝ × ℝ, Φ (p, u) ∂(μ.prod μ) := by
    refine (MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae ?_ hΦ_int.integral_prod_right).2 ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      exact (hslice_pos u hu).le
    · have hsub : Ioi (0 : ℝ) ⊆ Function.support (fun u => ∫ p : ℝ × ℝ, Φ (p, u) ∂(μ.prod μ)) ∩ Ioi (0 : ℝ) :=
        fun u hu => ⟨(hslice_pos u hu).ne', hu⟩
      exact lt_of_lt_of_le (by simp : (0 : ENNReal) < volume (Ioi (0 : ℝ))) (measure_mono hsub)
  positivity

/-! ### Part 4: Hilbert-space `BlocksAt`, `(e:decreasing)`, and `(e:transverse)` (`sqg.tex` l.1631–1648) -/

/-- The unit vector `u = φ / ‖φ‖₂` in `L2Eplus S.P.lo S.P.hi`. -/
def uVec {S : Shear} {c C : ℝ} (hS : GoodShear S c C) : L2Eplus S.P.lo S.P.hi :=
  L2Eplus.ofL2 (shear_u_L2 hS)

lemma uVec_inner_eq {S : Shear} {c C : ℝ} (hS : GoodShear S c C) (e : L2Eplus S.P.lo S.P.hi) :
    ⟪uVec hS, e⟫ = S.ip S.u (e : ℝ → ℝ) := by
  have hle := hS.strip.lo_lt_hi.le
  rw [L2Eplus_inner_eq_ip hS]; unfold Shear.ip; congr 1
  rw [intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle,
    MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← MeasureTheory.integral_Icc_eq_integral_Ioo, ← MeasureTheory.integral_Icc_eq_integral_Ioo]
  refine integral_congr_ae ?_
  have hae : ((uVec hS : L2Eplus S.P.lo S.P.hi) : ℝ → ℝ) =ᵐ[volume.restrict (Icc S.P.lo S.P.hi)] S.u :=
    L2Eplus.coeFn_ofL2 (shear_u_L2 hS)
  filter_upwards [hae] with y hy; rw [hy]

lemma uVec_norm {S : Shear} {c C : ℝ} (hS : GoodShear S c C) : ‖uVec hS‖ = 1 := by
  have hsq : ‖uVec hS‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, uVec_inner_eq]
    have hle := hS.strip.lo_lt_hi.le
    have heq : S.ip S.u (uVec hS : ℝ → ℝ) = S.ip S.u S.u := by
      unfold Shear.ip; congr 1
      rw [intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle,
        MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← MeasureTheory.integral_Icc_eq_integral_Ioo, ← MeasureTheory.integral_Icc_eq_integral_Ioo]
      refine integral_congr_ae ?_
      have hae : ((uVec hS : L2Eplus S.P.lo S.P.hi) : ℝ → ℝ) =ᵐ[volume.restrict (Icc S.P.lo S.P.hi)] S.u :=
        L2Eplus.coeFn_ofL2 (shear_u_L2 hS)
      filter_upwards [hae] with y hy; rw [hy]
    rw [heq, shear_u_ip hS]
  nlinarith [norm_nonneg (uVec hS)]

lemma opKCLM_isSymmetric {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    {κ B : ℝ} (hκ : 0 < κ) (hB : 0 ≤ B) :
    (opKCLM hS hκ hB : L2Eplus S.P.lo S.P.hi →ₗ[ℝ] L2Eplus S.P.lo S.P.hi).IsSymmetric := fun e f => by
  simp only [ContinuousLinearMap.coe_coe]
  rw [real_inner_comm, opKCLM_inner, opKCLM_inner, opK_ip_symm hS hκ hB]

lemma opDCLM_isSymmetric {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    {κ B : ℝ} (hκ : 0 < κ) (hB : 0 ≤ B) :
    (opDCLM hS hκ hB : L2Eplus S.P.lo S.P.hi →ₗ[ℝ] L2Eplus S.P.lo S.P.hi).IsSymmetric := by
  intro e f
  simp only [ContinuousLinearMap.coe_coe]
  rw [real_inner_comm, opDCLM_inner, opDCLM_inner]
  have hle := hS.strip.lo_lt_hi.le
  have hL1 := (gkerRaw_L1_integral hκ).1
  have hF : ∀ g : L2Eplus S.P.lo S.P.hi, MemLp (fun y => S.P.φ y * (g : ℝ → ℝ) y) 2 (volume.restrict (Icc S.P.lo S.P.hi)) := by
    intro g
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc S.P.lo S.P.hi)
      hS.strip.φ_smooth.continuous.continuousOn
    refine ((memLp_μEplus_iff.1 (Lp.memLp g)).norm.const_mul (max M 0)).mono'
      (hS.strip.φ_smooth.continuous.aestronglyMeasurable.mul (memLp_μEplus_iff.1 (Lp.memLp g)).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right
      ((show |S.P.φ y| ≤ M by simpa [Real.norm_eq_abs] using hM y hy).trans (le_max_left _ _)) (abs_nonneg _)
  have hU_cont : ContinuousOn (fun y => |S.UB B y|) (Icc S.P.lo S.P.hi) := by
    have hU_c : ContinuousOn S.U (Icc S.P.lo S.P.hi) := by
      rw [hS.hU]; exact (stripU_contDiff hS.strip).continuous.continuousOn
    exact (hU_c.add (continuousOn_const.mul continuousOn_id)).abs
  unfold Shear.ip Shear.opD Shear.Gev
  have hg_eq : ∀ v, S.g κ v = gkerRaw κ v := fun v => by rw [hS.hg]; rfl
  simp_rw [hg_eq]
  congr 1
  rw [intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle,
    MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← MeasureTheory.integral_Icc_eq_integral_Ioo, ← MeasureTheory.integral_Icc_eq_integral_Ioo]
  have hG_eq : ∀ g₁ g₂ : L2Eplus S.P.lo S.P.hi,
      (∫ y in Icc S.P.lo S.P.hi, (g₁ : ℝ → ℝ) y * (|S.UB B y| * (g₂ : ℝ → ℝ) y -
        S.P.φ y * ∫ y' in S.P.lo..S.P.hi, (gkerRaw κ (y - y') + gkerRaw κ (y + y')) * (S.P.φ y' * (g₂ : ℝ → ℝ) y'))) =
      (∫ y in Icc S.P.lo S.P.hi, |S.UB B y| * ((g₁ : ℝ → ℝ) y * (g₂ : ℝ → ℝ) y)) -
      ((∫ y in Icc S.P.lo S.P.hi, (S.P.φ y * (g₁ : ℝ → ℝ) y) * ∫ y' in Icc S.P.lo S.P.hi, gkerRaw κ (y + -1 * y') * (S.P.φ y' * (g₂ : ℝ → ℝ) y')) +
       (∫ y in Icc S.P.lo S.P.hi, (S.P.φ y * (g₁ : ℝ → ℝ) y) * ∫ y' in Icc S.P.lo S.P.hi, gkerRaw κ (y + 1 * y') * (S.P.φ y' * (g₂ : ℝ → ℝ) y'))) := by
    intro g₁ g₂
    have hg1 := hF g₁; have hg2 := hF g₂
    have hb1 := l2_conv_bound measurableSet_Icc hL1 hg2
    have hneg1 : ∀ᵐ y ∂volume, IntegrableOn (fun y' => gkerRaw κ (-y - y') * (S.P.φ y' * (g₂ : ℝ → ℝ) y')) (Icc S.P.lo S.P.hi) volume :=
      (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae hb1.1
    have hI1 : IntegrableOn (fun y => (S.P.φ y * (g₁ : ℝ → ℝ) y) * ∫ y' in Icc S.P.lo S.P.hi, gkerRaw κ (y + -1 * y') * (S.P.φ y' * (g₂ : ℝ → ℝ) y'))
        (Icc S.P.lo S.P.hi) volume :=
      hg1.integrable_mul ((hb1.2.1.mono_measure Measure.restrict_le_self).ae_eq (Eventually.of_forall fun y =>
        setIntegral_congr_fun measurableSet_Icc fun y' _ => by congr 2; ring))
    have hI2 : IntegrableOn (fun y => (S.P.φ y * (g₁ : ℝ → ℝ) y) * ∫ y' in Icc S.P.lo S.P.hi, gkerRaw κ (y + 1 * y') * (S.P.φ y' * (g₂ : ℝ → ℝ) y'))
        (Icc S.P.lo S.P.hi) volume :=
      hg1.integrable_mul (((memLp_comp_neg hb1.2.1).mono_measure Measure.restrict_le_self).ae_eq
        (Eventually.of_forall fun y => setIntegral_congr_fun measurableSet_Icc fun y' _ => by
          rw [show -y - y' = -(y + 1 * y') by ring, gkerRaw_neg]))
    have hU12 : IntegrableOn (fun y => |S.UB B y| * ((g₁ : ℝ → ℝ) y * (g₂ : ℝ → ℝ) y)) (Icc S.P.lo S.P.hi) volume := by
      obtain ⟨MU, hMU⟩ := isCompact_Icc.exists_bound_of_continuousOn hU_cont
      have hg12 := (L2Eplus_is_L2 g₁).integrable_mul (L2Eplus_is_L2 g₂)
      refine (hg12.norm.const_mul (max MU 0)).mono'
        ((hU_cont.aestronglyMeasurable measurableSet_Icc).mul hg12.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right
        ((show |(|S.UB B y|)| ≤ MU by simpa [Real.norm_eq_abs] using hMU y hy).trans (le_max_left _ _)) (abs_nonneg _)
    have hI12 : IntegrableOn (fun y =>
        ((S.P.φ y * (g₁ : ℝ → ℝ) y) * ∫ y' in Icc S.P.lo S.P.hi, gkerRaw κ (y + -1 * y') * (S.P.φ y' * (g₂ : ℝ → ℝ) y')) +
        ((S.P.φ y * (g₁ : ℝ → ℝ) y) * ∫ y' in Icc S.P.lo S.P.hi, gkerRaw κ (y + 1 * y') * (S.P.φ y' * (g₂ : ℝ → ℝ) y')))
        (Icc S.P.lo S.P.hi) volume := hI1.add hI2
    rw [← integral_add hI1 hI2, ← integral_sub hU12 hI12]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae hb1.1, ae_restrict_of_ae hneg1] with y hy1 hy2
    have hy2' : IntegrableOn (fun y' => gkerRaw κ (y + 1 * y') * (S.P.φ y' * (g₂ : ℝ → ℝ) y')) (Icc S.P.lo S.P.hi) volume :=
      hy2.congr_fun (fun y' _ => by dsimp only; rw [show -y - y' = -(y + 1 * y') by ring, gkerRaw_neg]) measurableSet_Icc
    have hy1' : IntegrableOn (fun y' => gkerRaw κ (y + -1 * y') * (S.P.φ y' * (g₂ : ℝ → ℝ) y')) (Icc S.P.lo S.P.hi) volume :=
      hy1.congr_fun (fun y' _ => by dsimp only; congr 2; ring) measurableSet_Icc
    rw [intervalIntegral.integral_of_le hle, MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← MeasureTheory.integral_Icc_eq_integral_Ioo]
    have hadd : (∫ y' in Icc S.P.lo S.P.hi, (gkerRaw κ (y - y') + gkerRaw κ (y + y')) * (S.P.φ y' * (g₂ : ℝ → ℝ) y')) =
        (∫ y' in Icc S.P.lo S.P.hi, gkerRaw κ (y + -1 * y') * (S.P.φ y' * (g₂ : ℝ → ℝ) y')) +
        (∫ y' in Icc S.P.lo S.P.hi, gkerRaw κ (y + 1 * y') * (S.P.φ y' * (g₂ : ℝ → ℝ) y')) := by
      rw [← integral_add hy1' hy2']
      refine setIntegral_congr_fun measurableSet_Icc fun y' _ => by
        rw [show y + -1 * y' = y - y' by ring, show y + 1 * y' = y + y' by ring]; ring
    rw [hadd]; ring
  rw [hG_eq f e, hG_eq e f, gkerRaw_pair_symm hS hκ (-1) (Or.inr rfl) f e,
    gkerRaw_pair_symm hS hκ 1 (Or.inl rfl) f e]
  congr 1; refine setIntegral_congr_fun measurableSet_Icc fun y _ => by ring

/-- Hilbert-space version of `BlocksAt` for `opDCLM` and `opKCLM` on `L2Eplus S.P.lo S.P.hi`. -/
lemma opDCLM_blocks_hilbert {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    {κ B : ℝ} (hκ : 0 < κ) (hB : 0 ≤ B) :
    (∀ e f : L2Eplus S.P.lo S.P.hi,
      |⟪f, opDCLM hS hκ hB e⟫ / (1 + B) + S.mstar κ B * ⟪f, uVec hS⟫ * ⟪uVec hS, e⟫| ≤ C * ‖e‖ * ‖f‖) ∧
    (∀ e : L2Eplus S.P.lo S.P.hi, ⟪uVec hS, e⟫ = 0 →
      c * ‖e‖ ^ 2 ≤ ⟪e, opDCLM hS hκ hB e⟫ / (1 + B)) := by
  have hblk := hS.blocks κ B hκ hB
  constructor
  · intro e f
    have h := hblk.A_bound (e : ℝ → ℝ) (f : ℝ → ℝ) (L2Eplus_is_L2 e) (L2Eplus_is_L2 f)
    have he : S.ip (e : ℝ → ℝ) (e : ℝ → ℝ) = ‖e‖ ^ 2 := by rw [← L2Eplus_inner_eq_ip hS, real_inner_self_eq_norm_sq]
    have hf : S.ip (f : ℝ → ℝ) (f : ℝ → ℝ) = ‖f‖ ^ 2 := by rw [← L2Eplus_inner_eq_ip hS, real_inner_self_eq_norm_sq]
    have hfu : S.ip (f : ℝ → ℝ) S.u = ⟪f, uVec hS⟫ := by
      rw [real_inner_comm, uVec_inner_eq]; unfold Shear.ip; congr 1
      exact intervalIntegral.integral_congr fun y _ => mul_comm _ _
    rw [he, hf, sqrt_sq (norm_nonneg _), sqrt_sq (norm_nonneg _), ← opDCLM_inner hS hκ hB f e,
      hfu, ← uVec_inner_eq hS e] at h
    exact h
  · intro e he0
    have h := hblk.A_lower (e : ℝ → ℝ) (L2Eplus_is_L2 e) (by rwa [← uVec_inner_eq])
    have he : S.ip (e : ℝ → ℝ) (e : ℝ → ℝ) = ‖e‖ ^ 2 := by rw [← L2Eplus_inner_eq_ip hS, real_inner_self_eq_norm_sq]
    rw [opDCLM_inner, ← he]
    exact h

lemma opKCLM_blocks_hilbert {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    {κ B : ℝ} (hκ : 0 < κ) (hB : 0 ≤ B) (e : L2Eplus S.P.lo S.P.hi) :
    c * (vartheta κ B * ⟪uVec hS, e⟫ ^ 2 + (‖e‖ ^ 2 - ⟪uVec hS, e⟫ ^ 2)) ≤
      ⟪e, opKCLM hS hκ hB e⟫ / (1 + B) ∧
    ⟪e, opKCLM hS hκ hB e⟫ / (1 + B) ≤
      C * (vartheta κ B * ⟪uVec hS, e⟫ ^ 2 + (‖e‖ ^ 2 - ⟪uVec hS, e⟫ ^ 2)) := by
  have hblk := hS.blocks κ B hκ hB
  have he : S.ip (e : ℝ → ℝ) (e : ℝ → ℝ) = ‖e‖ ^ 2 := by rw [← L2Eplus_inner_eq_ip hS, real_inner_self_eq_norm_sq]
  rw [opKCLM_inner, uVec_inner_eq, ← he]
  exact ⟨hblk.K_lower _ (L2Eplus_is_L2 e), hblk.K_upper _ (L2Eplus_is_L2 e)⟩

/-- `(e:decreasing)` (`sqg.tex` l.1631–1636): for `-κ'/κ = η ≥ 0` and `0 ≤ -B' ≤ C_B * η * B`,
`0 ≤ -𝒟_s ≤ C_D * η * (1 + B) * id` and `0 ≤ -𝒦_s ≤ C_K * η * 𝒦`. -/
theorem opDK_decreasing_bounds {S : Shear} {c C : ℝ} (hS : GoodShear S c C) {C_B : ℝ} (hCB : 0 ≤ C_B) :
    ∃ C_D C_K : ℝ, 0 ≤ C_D ∧ 0 ≤ C_K ∧
      ∀ {κ B η dB : ℝ} (hκ : 0 < κ) (hB : 0 ≤ B),
        0 ≤ η → 0 ≤ dB → dB ≤ C_B * η * B →
        ∀ e : L2Eplus S.P.lo S.P.hi,
          (0 ≤ ⟪e, (dB • opMultY hS + η • opGevDerivK hS κ) e⟫ ∧
           ⟪e, (dB • opMultY hS + η • opGevDerivK hS κ) e⟫ ≤ C_D * η * (1 + B) * ‖e‖ ^ 2) ∧
          (0 ≤ ⟪e, (dB • opMultY hS + η • opGodDerivK hS κ) e⟫ ∧
           ⟪e, (dB • opMultY hS + η • opGodDerivK hS κ) e⟫ ≤ C_K * η * ⟪e, opKCLM hS hκ hB e⟫) := by
  obtain ⟨M_ev, hMev_nn, hMev⟩ := opGevDerivK_opNorm_le hS
  obtain ⟨M_od, hMod_nn, hMod⟩ := opGodDerivK_opNorm_le hS
  have hhi_pos : 0 < S.P.hi := lt_trans hS.strip.lo_pos hS.strip.lo_lt_hi
  refine ⟨C_B * S.P.hi + M_ev, (C_B * S.P.hi + M_od) / c, by positivity, by have := hS.c_pos; positivity,
    fun {κ B η dB} hκ hB hη hdB hdB_le e => ?_⟩
  have hY := opMultY_form_bounds hS e
  have hY_nn : 0 ≤ ⟪e, opMultY hS e⟫ := le_trans (mul_nonneg hS.strip.lo_pos.le (sq_nonneg _)) hY.1
  have hD_exp : ⟪e, (dB • opMultY hS + η • opGevDerivK hS κ) e⟫ =
      dB * ⟪e, opMultY hS e⟫ + η * ⟪e, opGevDerivK hS κ e⟫ := by
    change ⟪e, dB • opMultY hS e + η • opGevDerivK hS κ e⟫ = _
    rw [inner_add_right, inner_smul_right, inner_smul_right]
  have hK_exp : ⟪e, (dB • opMultY hS + η • opGodDerivK hS κ) e⟫ =
      dB * ⟪e, opMultY hS e⟫ + η * ⟪e, opGodDerivK hS κ e⟫ := by
    change ⟪e, dB • opMultY hS e + η • opGodDerivK hS κ e⟫ = _
    rw [inner_add_right, inner_smul_right, inner_smul_right]
  have h1B : 0 < 1 + B := by linarith
  have hvt_le1 : vartheta κ B ≤ 1 := min_le_left _ _
  have hB_le_vt : B ≤ (1 + B) * vartheta κ B := by
    have h1 : min 1 B ≤ vartheta κ B := by
      have hell_nn : 0 ≤ ell κ := (ellRaw_pos κ).le
      unfold vartheta; exact min_le_min le_rfl (by linarith [mul_nonneg (sq_nonneg κ) hell_nn])
    have h2 : B ≤ (1 + B) * min 1 B := by
      rcases le_or_gt 1 B with h | h
      · rw [min_eq_left h, mul_one]; linarith
      · rw [min_eq_right h.le]; nlinarith
    exact h2.trans (mul_le_mul_of_nonneg_left h1 h1B.le)
  have hmin_le_vt : min 1 (κ ^ 2 * ellRaw κ) ≤ vartheta κ B := by
    unfold vartheta ell ellRaw; exact min_le_min le_rfl (by linarith)
  have hK_lo : c * (1 + B) * vartheta κ B * ‖e‖ ^ 2 ≤ ⟪e, opKCLM hS hκ hB e⟫ := by
    have hblk := (opKCLM_blocks_hilbert hS hκ hB e).1
    rw [le_div_iff₀ h1B] at hblk
    have hcs : ⟪uVec hS, e⟫ ^ 2 ≤ ‖e‖ ^ 2 := by
      have h1 := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm (uVec hS) e) 2
      rwa [sq_abs, mul_pow, uVec_norm hS, one_pow, one_mul] at h1
    have hmono : vartheta κ B * ‖e‖ ^ 2 ≤ vartheta κ B * ⟪uVec hS, e⟫ ^ 2 + (‖e‖ ^ 2 - ⟪uVec hS, e⟫ ^ 2) := by
      nlinarith
    have h1 := mul_le_mul_of_nonneg_left hmono hS.c_pos.le
    have h2 := mul_le_mul_of_nonneg_right h1 h1B.le
    nlinarith
  constructor
  · rw [hD_exp]
    refine ⟨add_nonneg (mul_nonneg hdB hY_nn) (mul_nonneg hη (opGevDerivK_nonneg hS hκ e)), ?_⟩
    have hG_bd : ⟪e, opGevDerivK hS κ e⟫ ≤ M_ev * ‖e‖ ^ 2 := by
      calc ⟪e, opGevDerivK hS κ e⟫ ≤ |⟪e, opGevDerivK hS κ e⟫| := le_abs_self _
        _ ≤ ‖e‖ * ‖opGevDerivK hS κ e‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖e‖ * (‖opGevDerivK hS κ‖ * ‖e‖) := mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
        _ ≤ ‖e‖ * (M_ev * ‖e‖) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hMev κ) (norm_nonneg _)) (norm_nonneg _)
        _ = M_ev * ‖e‖ ^ 2 := by ring
    have h1 : dB * ⟪e, opMultY hS e⟫ ≤ C_B * η * B * (S.P.hi * ‖e‖ ^ 2) :=
      mul_le_mul hdB_le hY.2 hY_nn (by positivity)
    have h2 : η * ⟪e, opGevDerivK hS κ e⟫ ≤ η * (M_ev * ‖e‖ ^ 2) := mul_le_mul_of_nonneg_left hG_bd hη
    have h1' : C_B * η * B * (S.P.hi * ‖e‖ ^ 2) ≤ (C_B * S.P.hi) * η * (1 + B) * ‖e‖ ^ 2 := by
      have : 0 ≤ C_B * S.P.hi * η * ‖e‖ ^ 2 := by positivity
      nlinarith
    have h2' : η * (M_ev * ‖e‖ ^ 2) ≤ M_ev * η * (1 + B) * ‖e‖ ^ 2 := by
      have : 0 ≤ M_ev * η * ‖e‖ ^ 2 := by positivity
      nlinarith
    linarith
  · rw [hK_exp]
    refine ⟨add_nonneg (mul_nonneg hdB hY_nn) (mul_nonneg hη (opGodDerivK_nonneg hS hκ e)), ?_⟩
    have hG_bd : ⟪e, opGodDerivK hS κ e⟫ ≤ M_od * min 1 (κ ^ 2 * ellRaw κ) * ‖e‖ ^ 2 := by
      calc ⟪e, opGodDerivK hS κ e⟫ ≤ |⟪e, opGodDerivK hS κ e⟫| := le_abs_self _
        _ ≤ ‖e‖ * ‖opGodDerivK hS κ e‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖e‖ * (‖opGodDerivK hS κ‖ * ‖e‖) := mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
        _ ≤ ‖e‖ * ((M_od * min 1 (κ ^ 2 * ellRaw κ)) * ‖e‖) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hMod hκ) (norm_nonneg _)) (norm_nonneg _)
        _ = M_od * min 1 (κ ^ 2 * ellRaw κ) * ‖e‖ ^ 2 := by ring
    have h1 : dB * ⟪e, opMultY hS e⟫ ≤ (C_B * S.P.hi) * η * (1 + B) * vartheta κ B * ‖e‖ ^ 2 := by
      have ha : dB * ⟪e, opMultY hS e⟫ ≤ (C_B * η * B) * (S.P.hi * ‖e‖ ^ 2) :=
        mul_le_mul hdB_le hY.2 hY_nn (by positivity)
      have hb : (C_B * η * B) * (S.P.hi * ‖e‖ ^ 2) = (C_B * S.P.hi * η * ‖e‖ ^ 2) * B := by ring
      rw [hb] at ha
      calc dB * ⟪e, opMultY hS e⟫ ≤ (C_B * S.P.hi * η * ‖e‖ ^ 2) * ((1 + B) * vartheta κ B) :=
            ha.trans (mul_le_mul_of_nonneg_left hB_le_vt (by positivity))
        _ = (C_B * S.P.hi) * η * (1 + B) * vartheta κ B * ‖e‖ ^ 2 := by ring
    have h2 : η * ⟪e, opGodDerivK hS κ e⟫ ≤ M_od * η * (1 + B) * vartheta κ B * ‖e‖ ^ 2 := by
      calc η * ⟪e, opGodDerivK hS κ e⟫ ≤ η * (M_od * min 1 (κ ^ 2 * ellRaw κ) * ‖e‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hG_bd hη
        _ ≤ η * (M_od * vartheta κ B * ‖e‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmin_le_vt hMod_nn) (sq_nonneg _)) hη
        _ ≤ η * (M_od * vartheta κ B * ‖e‖ ^ 2) * (1 + B) :=
            le_mul_of_one_le_right (by have : 0 ≤ vartheta κ B := le_min zero_le_one (by unfold ell; positivity); positivity) (by linarith)
        _ = M_od * η * (1 + B) * vartheta κ B * ‖e‖ ^ 2 := by ring
    have hsum : dB * ⟪e, opMultY hS e⟫ + η * ⟪e, opGodDerivK hS κ e⟫ ≤
        ((C_B * S.P.hi + M_od) / c) * η * (c * (1 + B) * vartheta κ B * ‖e‖ ^ 2) := by
      have hsimp : ((C_B * S.P.hi + M_od) / c) * η * (c * (1 + B) * vartheta κ B * ‖e‖ ^ 2) =
          (C_B * S.P.hi + M_od) * η * (1 + B) * vartheta κ B * ‖e‖ ^ 2 := by
        field_simp [hS.c_pos.ne']
      rw [hsimp]; linarith
    exact hsum.trans (mul_le_mul_of_nonneg_left hK_lo (by have := hS.c_pos; positivity))

/-- Local `L¹` bound for `gkerRaw κ` on `[-R, R]`: `∫_{-R}^{R} gkerRaw κ v dv ≤ max 1 (2 R / π) * ellRaw κ`. -/
lemma gkerRaw_L1_Icc_le {R κ : ℝ} (hR : 0 < R) (hκ : 0 < κ) :
    (∫ v in Icc (-R) R, gkerRaw κ v) ≤ max 1 (2 * R / π) * ellRaw κ := by
  have hL1 := (gkerRaw_L1_integral hκ).1
  have hL1_val := (gkerRaw_L1_integral hκ).2
  rcases le_or_gt 1 κ with hge1 | hlt1
  · have h1 : (∫ v in Icc (-R) R, gkerRaw κ v) ≤ ∫ v : ℝ, gkerRaw κ v :=
      setIntegral_le_integral hL1 (Eventually.of_forall fun v => gkerRaw_nonneg κ v)
    have h2 : κ⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hge1
    calc (∫ v in Icc (-R) R, gkerRaw κ v) ≤ 1 := h1.trans (hL1_val.le.trans h2)
      _ ≤ max 1 (2 * R / π) * ellRaw κ :=
        one_le_mul_of_one_le_of_one_le (le_max_left _ _) (ellRaw_ge_one κ)
  · have hL1_1 := (gkerRaw_L1_integral zero_lt_one).1
    have hL1_1_val := (gkerRaw_L1_integral zero_lt_one).2
    have hae : ∀ᵐ v ∂(volume.restrict (Icc (-R) R)), gkerRaw κ v ≤ gkerRaw 1 v + π⁻¹ * log (1 / κ) := by
      have hne0 : ∀ᵐ v ∂(volume.restrict (Icc (-R) R)), v ≠ 0 := by
        rw [ae_iff]; exact measure_mono_null (t := {0}) (fun x hx => by simpa using hx) (by simp)
      filter_upwards [hne0] with v hv
      have hsub := (gkerRaw_sub_le_inv_pi_log hκ hlt1.le hv).2
      linarith
    have hI1 : IntegrableOn (fun v => gkerRaw 1 v) (Icc (-R) R) volume := hL1_1.integrableOn
    have hIc : IntegrableOn (fun _ => π⁻¹ * log (1 / κ)) (Icc (-R) R) volume :=
      integrableOn_const (hs := measure_Icc_lt_top.ne)
    have hIadd : IntegrableOn (fun v => gkerRaw 1 v + π⁻¹ * log (1 / κ)) (Icc (-R) R) volume := hI1.add hIc
    have hmono := integral_mono_ae hL1.integrableOn hIadd hae
    rw [integral_add hI1 hIc, setIntegral_const, smul_eq_mul] at hmono
    simp only [Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith : 0 ≤ R - -R)] at hmono
    have h1 : (∫ v in Icc (-R) R, gkerRaw 1 v) ≤ 1 :=
      (setIntegral_le_integral hL1_1 (Eventually.of_forall fun v => gkerRaw_nonneg 1 v)).trans (by simpa using hL1_1_val.le)
    have hlog_nn : 0 ≤ log (1 / κ) := log_nonneg ((one_le_div hκ).2 hlt1.le)
    have hell : ellRaw κ = 1 + log (1 / κ) := by unfold ellRaw; rw [max_eq_left hlog_nn]
    rw [hell]
    have h2 : (R - -R) * (π⁻¹ * log (1 / κ)) = (2 * R / π) * log (1 / κ) := by ring
    have hM1 : 1 ≤ max 1 (2 * R / π) := le_max_left _ _
    have hM2 : 2 * R / π ≤ max 1 (2 * R / π) := le_max_right _ _
    nlinarith

/-- Quadratic-form upper bound for `G_κ^{ev}` on `L2Eplus`: both `≤ C_G * κ⁻¹ * ‖e‖²` and
`≤ C_G' * ellRaw κ * ‖e‖²`. -/
lemma opGev_quad_upper {S : Shear} {c C : ℝ} (hS : GoodShear S c C) :
    ∃ C_G : ℝ, 0 ≤ C_G ∧ ∀ {κ : ℝ}, 0 < κ → ∀ (e : L2Eplus S.P.lo S.P.hi),
      (2 * ∫ y in S.P.lo..S.P.hi, (e : ℝ → ℝ) y * (S.P.φ y * S.Gev κ (fun y' => S.P.φ y' * (e : ℝ → ℝ) y') y)) ≤
        C_G * min κ⁻¹ (ellRaw κ) * ‖e‖ ^ 2 := by
  obtain ⟨Mφ, hMφ⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc S.P.lo S.P.hi)
    hS.strip.φ_smooth.continuous.continuousOn
  set M0 : ℝ := max Mφ 0
  have h2hi : 0 < 2 * S.P.hi := by linarith [hS.strip.lo_pos, hS.strip.lo_lt_hi]
  set C_loc : ℝ := max 1 (2 * (2 * S.P.hi) / π)
  refine ⟨2 * M0 ^ 2 * C_loc, by positivity, fun {κ} hκ e => ?_⟩
  have hle := hS.strip.lo_lt_hi.le
  let F : ℝ → ℝ := fun y => S.P.φ y * (e : ℝ → ℝ) y
  have hF_L2 : MemLp F 2 (volume.restrict (Icc S.P.lo S.P.hi)) := by
    refine ((memLp_μEplus_iff.1 (Lp.memLp e)).norm.const_mul M0).mono'
      (hS.strip.φ_smooth.continuous.aestronglyMeasurable.mul (memLp_μEplus_iff.1 (Lp.memLp e)).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right
      ((show |S.P.φ y| ≤ Mφ by simpa [Real.norm_eq_abs] using hMφ y hy).trans (le_max_left _ _)) (abs_nonneg _)
  let K : ℝ → ℝ := (Icc (-(2 * S.P.hi)) (2 * S.P.hi)).indicator (gkerRaw κ)
  have hK_int : Integrable K volume :=
    (integrable_indicator_iff measurableSet_Icc).2 (gkerRaw_L1_integral hκ).1.integrableOn
  have hK_L1 : (∫ v : ℝ, |K v|) ≤ C_loc * min κ⁻¹ (ellRaw κ) := by
    have heq : (∫ v : ℝ, |K v|) = ∫ v in Icc (-(2 * S.P.hi)) (2 * S.P.hi), gkerRaw κ v := by
      have h1 : (fun v => |K v|) = K := by
        ext v; dsimp [K]; by_cases hv : v ∈ Icc (-(2 * S.P.hi)) (2 * S.P.hi)
        · rw [indicator_of_mem hv, abs_of_nonneg (gkerRaw_nonneg _ _)]
        · rw [indicator_of_notMem hv, abs_zero]
      rw [h1, integral_indicator measurableSet_Icc]
    rw [heq, mul_min_of_nonneg _ _ (show 0 ≤ C_loc by positivity)]
    refine le_min ?_ ?_
    · calc (∫ v in Icc (-(2 * S.P.hi)) (2 * S.P.hi), gkerRaw κ v)
          ≤ ∫ v : ℝ, gkerRaw κ v := setIntegral_le_integral (gkerRaw_L1_integral hκ).1 (Eventually.of_forall fun v => gkerRaw_nonneg κ v)
        _ = κ⁻¹ := (gkerRaw_L1_integral hκ).2
        _ ≤ C_loc * κ⁻¹ := le_mul_of_one_le_left (by positivity) (show 1 ≤ C_loc from le_max_left _ _)
    · exact gkerRaw_L1_Icc_le h2hi hκ
  have hb := l2_conv_bound measurableSet_Icc hK_int hF_L2
  have hF_sq : (∫ y in Icc S.P.lo S.P.hi, F y ^ 2) ≤ (M0 ^ 2 / 2) * ‖e‖ ^ 2 := by
    rw [L2Eplus_norm_sq_eq hle, intervalIntegral.integral_of_le hle,
      MeasureTheory.integral_Ioc_eq_integral_Ioo, ← MeasureTheory.integral_Icc_eq_integral_Ioo,
      show (M0 ^ 2 / 2) * (2 * ∫ y in Icc S.P.lo S.P.hi, (e : ℝ → ℝ) y ^ 2) =
        M0 ^ 2 * ∫ y in Icc S.P.lo S.P.hi, (e : ℝ → ℝ) y ^ 2 by ring, ← integral_const_mul]
    refine setIntegral_mono_on hF_L2.integrable_sq ((L2Eplus_is_L2 e).integrable_sq.const_mul _)
      measurableSet_Icc fun y hy => ?_
    dsimp [F]; rw [mul_pow]
    have h1 : S.P.φ y ^ 2 ≤ M0 ^ 2 := by
      have := pow_le_pow_left₀ (abs_nonneg _)
        ((show |S.P.φ y| ≤ Mφ by simpa [Real.norm_eq_abs] using hMφ y hy).trans (le_max_left Mφ 0)) 2
      rwa [sq_abs] at this
    exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
  -- Rewrite `Gev` via `K` convolution (exact a.e. in `y` since `y ± y' ∈ [-2 hi, 2 hi]`) and apply Cauchy–Schwarz
  have hneg_slice : ∀ᵐ y ∂volume, IntegrableOn (fun y' => K (-y - y') * F y') (Icc S.P.lo S.P.hi) volume :=
    (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae hb.1
  have hGe_ae : ∀ᵐ y ∂(volume.restrict (Icc S.P.lo S.P.hi)),
      S.Gev κ F y = (∫ y' in Icc S.P.lo S.P.hi, K (y - y') * F y') +
        (∫ y' in Icc S.P.lo S.P.hi, K (-y - y') * F y') := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae hb.1, ae_restrict_of_ae hneg_slice] with y hy hy1 hy2
    unfold Shear.Gev
    have hg_eq : ∀ v, S.g κ v = gkerRaw κ v := fun v => by rw [hS.hg]; rfl
    simp_rw [hg_eq]
    rw [intervalIntegral.integral_of_le hle, MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← MeasureTheory.integral_Icc_eq_integral_Ioo, ← integral_add hy1 hy2]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with y' hy'
    have hm1 : y - y' ∈ Icc (-(2 * S.P.hi)) (2 * S.P.hi) :=
      ⟨by linarith [hy.1, hy'.2, hS.strip.lo_pos], by linarith [hy.2, hy'.1, hS.strip.lo_pos]⟩
    have hm2 : -y - y' ∈ Icc (-(2 * S.P.hi)) (2 * S.P.hi) :=
      ⟨by linarith [hy.2, hy'.2, hS.strip.lo_pos], by linarith [hy.1, hy'.1, hS.strip.lo_pos]⟩
    have hk1 : K (y - y') = gkerRaw κ (y - y') := indicator_of_mem hm1 _
    have hk2 : K (-y - y') = gkerRaw κ (y + y') := by
      rw [show K (-y - y') = gkerRaw κ (-y - y') from indicator_of_mem hm2 _,
        show -y - y' = -(y + y') by ring, gkerRaw_neg]
    rw [hk1, hk2]; ring
  let G1 : ℝ → ℝ := fun y => ∫ y' in Icc S.P.lo S.P.hi, K (y - y') * F y'
  let G2 : ℝ → ℝ := fun y => ∫ y' in Icc S.P.lo S.P.hi, K (-y - y') * F y'
  have hG1_L2 : MemLp G1 2 (volume.restrict (Icc S.P.lo S.P.hi)) :=
    hb.2.1.mono_measure Measure.restrict_le_self
  have hG2_L2 : MemLp G2 2 (volume.restrict (Icc S.P.lo S.P.hi)) :=
    (memLp_comp_neg hb.2.1).mono_measure Measure.restrict_le_self
  have hG1_sq : (∫ y in Icc S.P.lo S.P.hi, G1 y ^ 2) ≤ (∫ v : ℝ, |K v|) ^ 2 * ∫ y in Icc S.P.lo S.P.hi, F y ^ 2 :=
    (setIntegral_le_integral hb.2.1.integrable_sq (Eventually.of_forall fun _ => sq_nonneg _)).trans hb.2.2
  have hG2_sq : (∫ y in Icc S.P.lo S.P.hi, G2 y ^ 2) ≤ (∫ v : ℝ, |K v|) ^ 2 * ∫ y in Icc S.P.lo S.P.hi, F y ^ 2 := by
    have heq_neg : (∫ y : ℝ, G2 y ^ 2) = ∫ y : ℝ, G1 y ^ 2 :=
      MeasureTheory.integral_neg_eq_self (fun y => G1 y ^ 2) volume
    exact ((setIntegral_le_integral (memLp_comp_neg hb.2.1).integrable_sq
      (Eventually.of_forall fun _ => sq_nonneg _)).trans heq_neg.le).trans hb.2.2
  have houter : (2 * ∫ y in S.P.lo..S.P.hi, (e : ℝ → ℝ) y * (S.P.φ y * S.Gev κ F y)) =
      2 * (∫ y in Icc S.P.lo S.P.hi, F y * G1 y) + 2 * (∫ y in Icc S.P.lo S.P.hi, F y * G2 y) := by
    have hFG1 : IntegrableOn (fun y => F y * G1 y) (Icc S.P.lo S.P.hi) volume := hF_L2.integrable_mul hG1_L2
    have hFG2 : IntegrableOn (fun y => F y * G2 y) (Icc S.P.lo S.P.hi) volume := hF_L2.integrable_mul hG2_L2
    rw [intervalIntegral.integral_of_le hle, MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← MeasureTheory.integral_Icc_eq_integral_Ioo, ← mul_add, ← integral_add hFG1 hFG2]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [hGe_ae] with y hy
    dsimp [F, G1, G2]; rw [hy]; ring
  have hcs_bound : ∀ {G : ℝ → ℝ}, MemLp G 2 (volume.restrict (Icc S.P.lo S.P.hi)) →
      (∫ y in Icc S.P.lo S.P.hi, G y ^ 2) ≤ (∫ v : ℝ, |K v|) ^ 2 * (∫ y in Icc S.P.lo S.P.hi, F y ^ 2) →
      (∫ y in Icc S.P.lo S.P.hi, F y * G y) ≤ (∫ v : ℝ, |K v|) * (∫ y in Icc S.P.lo S.P.hi, F y ^ 2) := by
    intro G hG hGsq
    have hcs := abs_real_inner_le_norm (hF_L2.toLp F) (hG.toLp G)
    have hin : ⟪hF_L2.toLp F, hG.toLp G⟫ = ∫ y in Icc S.P.lo S.P.hi, F y * G y := by
      rw [L2.inner_def]; refine integral_congr_ae ?_
      filter_upwards [hF_L2.coeFn_toLp, hG.coeFn_toLp] with y h1 h2
      simp only [RCLike.inner_apply, conj_trivial, h1, h2]; ring
    have hnF : ‖hF_L2.toLp F‖ = √(∫ y in Icc S.P.lo S.P.hi, F y ^ 2) := by
      have hsq : ‖hF_L2.toLp F‖ ^ 2 = ∫ y in Icc S.P.lo S.P.hi, F y ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]; refine integral_congr_ae ?_
        filter_upwards [hF_L2.coeFn_toLp] with y h1; simp only [RCLike.inner_apply, conj_trivial, h1]; ring
      rw [← sqrt_sq (norm_nonneg _), hsq]
    have hnG : ‖hG.toLp G‖ ≤ (∫ v : ℝ, |K v|) * √(∫ y in Icc S.P.lo S.P.hi, F y ^ 2) := by
      have hsq : ‖hG.toLp G‖ ^ 2 = ∫ y in Icc S.P.lo S.P.hi, G y ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]; refine integral_congr_ae ?_
        filter_upwards [hG.coeFn_toLp] with y h1; simp only [RCLike.inner_apply, conj_trivial, h1]; ring
      have hK_nn : 0 ≤ ∫ v : ℝ, |K v| := integral_nonneg fun _ => abs_nonneg _
      have hsq_le : ‖hG.toLp G‖ ^ 2 ≤ ((∫ v : ℝ, |K v|) * √(∫ y in Icc S.P.lo S.P.hi, F y ^ 2)) ^ 2 := by
        rw [hsq, mul_pow, sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]; exact hGsq
      exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hK_nn (sqrt_nonneg _))).1 hsq_le
    rw [hin, hnF] at hcs
    calc ∫ y in Icc S.P.lo S.P.hi, F y * G y ≤ |∫ y in Icc S.P.lo S.P.hi, F y * G y| := le_abs_self _
      _ ≤ √(∫ y in Icc S.P.lo S.P.hi, F y ^ 2) * ‖hG.toLp G‖ := hcs
      _ ≤ √(∫ y in Icc S.P.lo S.P.hi, F y ^ 2) * ((∫ v : ℝ, |K v|) * √(∫ y in Icc S.P.lo S.P.hi, F y ^ 2)) :=
          mul_le_mul_of_nonneg_left hnG (sqrt_nonneg _)
      _ = (∫ v : ℝ, |K v|) * (√(∫ y in Icc S.P.lo S.P.hi, F y ^ 2) * √(∫ y in Icc S.P.lo S.P.hi, F y ^ 2)) := by ring
      _ = (∫ v : ℝ, |K v|) * ∫ y in Icc S.P.lo S.P.hi, F y ^ 2 := by
          rw [mul_self_sqrt (integral_nonneg fun _ => sq_nonneg _)]
  have hb1 := hcs_bound hG1_L2 hG1_sq
  have hb2 := hcs_bound hG2_L2 hG2_sq
  have hK_nn : 0 ≤ ∫ v : ℝ, |K v| := integral_nonneg fun _ => abs_nonneg _
  rw [houter]
  calc 2 * (∫ y in Icc S.P.lo S.P.hi, F y * G1 y) + 2 * (∫ y in Icc S.P.lo S.P.hi, F y * G2 y)
      ≤ 4 * ((∫ v : ℝ, |K v|) * (∫ y in Icc S.P.lo S.P.hi, F y ^ 2)) := by linarith
    _ ≤ 4 * ((C_loc * min κ⁻¹ (ellRaw κ)) * ((M0 ^ 2 / 2) * ‖e‖ ^ 2)) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul hK_L1 hF_sq (integral_nonneg fun _ => sq_nonneg _)
          (mul_nonneg (by positivity) (le_min (by positivity) (ellRaw_pos κ).le))) (by norm_num)
    _ = 2 * M0 ^ 2 * C_loc * min κ⁻¹ (ellRaw κ) * ‖e‖ ^ 2 := by ring

/-- Quantitative operator-norm difference bound for `opDCLM` in `(κ, B)`:
`‖opDCLM κ B - opDCLM κ' B'‖ ≤ |B - B'| * ‖opMultY‖ + C_op * |κ - κ'| / min κ κ'`. -/
lemma opDCLM_sub_opNorm_le {S : Shear} {c C : ℝ} (hS : GoodShear S c C) :
    ∃ C_op : ℝ, 0 ≤ C_op ∧ ∀ {κ' κ B' B : ℝ} (hκ' : 0 < κ') (hκ : 0 < κ) (hB' : 0 ≤ B') (hB : 0 ≤ B),
      ‖opDCLM hS hκ hB - opDCLM hS hκ' hB'‖ ≤
        |B - B'| * ‖opMultY hS‖ + C_op * |κ - κ'| / min κ' κ := by
  obtain ⟨Mφ, hMφ⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc S.P.lo S.P.hi)
    hS.strip.φ_smooth.continuous.continuousOn
  set M0 : ℝ := max Mφ 0
  have hle := hS.strip.lo_lt_hi.le
  refine ⟨M0 ^ 2 * (2 * π⁻¹) * (S.P.hi - S.P.lo), by positivity, fun {κ' κ B' B} hκ' hκ hB' hB => ?_⟩
  rw [opDCLM_sub_eq hS hκ' hκ hB' hB]
  have hmin : 0 < min κ' κ := lt_min hκ' hκ
  have h1 : ‖(B - B') • opMultY hS‖ = |B - B'| * ‖opMultY hS‖ := by rw [norm_smul, Real.norm_eq_abs]
  have hbd : ∀ p ∈ Icc S.P.lo S.P.hi ×ˢ Icc S.P.lo S.P.hi,
      |S.P.φ p.1 * (∫ r in κ'..κ, r⁻¹ * (gkerDerivK r (p.1 - p.2) + gkerDerivK r (p.1 + p.2))) * S.P.φ p.2| ≤
        M0 ^ 2 * (2 * π⁻¹) * |κ - κ'| / min κ' κ := by
    intro p hp
    have hφ1 : |S.P.φ p.1| ≤ M0 := (show |S.P.φ p.1| ≤ Mφ by simpa [Real.norm_eq_abs] using hMφ p.1 hp.1).trans (le_max_left _ _)
    have hφ2 : |S.P.φ p.2| ≤ M0 := (show |S.P.φ p.2| ≤ Mφ by simpa [Real.norm_eq_abs] using hMφ p.2 hp.2).trans (le_max_left _ _)
    have hint : |∫ r in κ'..κ, r⁻¹ * (gkerDerivK r (p.1 - p.2) + gkerDerivK r (p.1 + p.2))| ≤
        ((min κ' κ)⁻¹ * (2 * π⁻¹)) * |κ - κ'| := by
      have hint0 := intervalIntegral.norm_integral_le_of_norm_le_const
        (f := fun r => r⁻¹ * (gkerDerivK r (p.1 - p.2) + gkerDerivK r (p.1 + p.2)))
        (C := (min κ' κ)⁻¹ * (2 * π⁻¹)) (a := κ') (b := κ) fun r hr => by
          have hr_pos : 0 < r := lt_of_lt_of_le hmin hr.1.le
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.2 hr_pos),
            abs_of_nonneg (add_nonneg (gkerDerivK_nonneg r (p.1 - p.2)) (gkerDerivK_nonneg r (p.1 + p.2)))]
          exact mul_le_mul (inv_anti₀ hmin hr.1.le)
            (by linarith [gkerDerivK_le r (p.1 - p.2), gkerDerivK_le r (p.1 + p.2)])
            (add_nonneg (gkerDerivK_nonneg _ _) (gkerDerivK_nonneg _ _)) (by positivity)
      simpa [Real.norm_eq_abs] using hint0
    calc |S.P.φ p.1 * (∫ r in κ'..κ, r⁻¹ * (gkerDerivK r (p.1 - p.2) + gkerDerivK r (p.1 + p.2))) * S.P.φ p.2|
        = |S.P.φ p.1| * |∫ r in κ'..κ, r⁻¹ * (gkerDerivK r (p.1 - p.2) + gkerDerivK r (p.1 + p.2))| * |S.P.φ p.2| := by
          rw [abs_mul, abs_mul]
      _ ≤ M0 * (((min κ' κ)⁻¹ * (2 * π⁻¹)) * |κ - κ'|) * M0 :=
          mul_le_mul (mul_le_mul hφ1 hint (abs_nonneg _) (le_max_right _ _)) hφ2 (abs_nonneg _) (by positivity)
      _ = M0 ^ 2 * (2 * π⁻¹) * |κ - κ'| / min κ' κ := by rw [div_eq_mul_inv]; ring
  refine (norm_add_le _ _).trans ?_
  rw [h1]
  refine add_le_add le_rfl ?_
  refine (symmIntOpCLM_opNorm_le hle _ _ (by positivity) hbd).trans_eq ?_
  ring

/-- Fixed crossing threshold `δ₀ = min (c / 4) (S.P.lo / 4) > 0` for `(e:transverse)`. -/
def deltaThresh (S : Shear) (c : ℝ) : ℝ := min (c / 4) (S.P.lo / 4)

lemma deltaThresh_pos {S : Shear} {c C : ℝ} (hS : GoodShear S c C) : 0 < deltaThresh S c :=
  lt_min (by linarith [hS.c_pos]) (by linarith [hS.strip.lo_pos])

/-- `(e:transverse)` parameter & `𝒦` bounds (`sqg.tex` l.1639–1644): when `|S.Delta κ B| ≤ δ₀`,
we have `κ ≤ K₀`, `c₁ * ellRaw κ ≤ 1 + B ≤ C₁ * ellRaw κ`, and `c₂ * (1 + B) * id ≤ 𝒦 ≤ C₂ * (1 + B) * id`. -/
theorem transverse_param_bounds {S : Shear} {c C : ℝ} (hS : GoodShear S c C) :
    ∃ K₀ c₁ C₁ c₂ C₂ : ℝ, 0 < K₀ ∧ 0 < c₁ ∧ 0 < C₁ ∧ 0 < c₂ ∧ 0 < C₂ ∧
      ∀ {κ B : ℝ} (hκ : 0 < κ) (hB : 0 ≤ B), |S.Delta κ B| ≤ deltaThresh S c →
        κ ≤ K₀ ∧
        (c₁ * ellRaw κ ≤ 1 + B ∧ 1 + B ≤ C₁ * ellRaw κ) ∧
        (∀ e : L2Eplus S.P.lo S.P.hi,
          c₂ * (1 + B) * ‖e‖ ^ 2 ≤ ⟪e, opKCLM hS hκ hB e⟫ ∧
          ⟪e, opKCLM hS hκ hB e⟫ ≤ C₂ * (1 + B) * ‖e‖ ^ 2) := by
  set δ₀ := deltaThresh S c
  have hδ₀ : 0 < δ₀ := deltaThresh_pos hS
  set c_min := min c S.P.lo
  have hc_min : 0 < c_min := lt_min hS.c_pos hS.strip.lo_pos
  have hδ₀_le : δ₀ ≤ c_min / 4 := by
    dsimp [δ₀, deltaThresh, c_min]; rcases le_total c S.P.lo with h | h
    · rw [min_eq_left h]; exact min_le_left _ _
    · rw [min_eq_right h]; exact min_le_right _ _
  obtain ⟨C_G, hCG_nn, hCG⟩ := opGev_quad_upper hS
  have hns_pos := shear_normSqφ_pos hS
  set C_low : ℝ := 1 + (max C 0 + δ₀) * π / S.P.normSqφ
  have hClow_pos : 0 < C_low := by positivity
  set c₁ : ℝ := C_low⁻¹
  have hc₁_pos : 0 < c₁ := inv_pos.2 hClow_pos
  set K₀ : ℝ := max 1 (2 * C_G / c_min)
  set C₁ : ℝ := max 1 (2 * C_G / c_min)
  set c_vt : ℝ := min 1 (exp (-4 / c₁))
  have hcvt_pos : 0 < c_vt := lt_min zero_lt_one (exp_pos _)
  set c₂ : ℝ := c * c_vt
  set C₂ : ℝ := max C 1
  have hC₂_pos : 0 < C₂ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨K₀, c₁, C₁, c₂, C₂, by positivity, hc₁_pos, by positivity, mul_pos hS.c_pos hcvt_pos, hC₂_pos,
    fun {κ B} hκ hB hDel => ?_⟩
  have h1B : 0 < 1 + B := by linarith
  have hblk := hS.blocks κ B hκ hB
  -- BddBelow & Nonempty for the Rayleigh set defining `S.Delta κ B`
  let Rset : Set ℝ := {a | ∃ e, S.L2 e ∧ S.ip e e = 1 ∧ a = S.ip e (S.opD κ B e) / (1 + B)}
  have hR_ne : Rset.Nonempty := ⟨S.ip S.u (S.opD κ B S.u) / (1 + B), S.u, shear_u_L2 hS, shear_u_ip hS, rfl⟩
  have hR_bdd : BddBelow Rset := by
    refine ⟨-(max C 0 + max (S.mstar κ B) 0), ?_⟩
    rintro _ ⟨e, heL2, he1, rfl⟩
    have hAb := hblk.A_bound e e heL2 heL2
    rw [he1, sqrt_one, mul_one, mul_one, abs_le] at hAb
    set hev := L2Eplus.ofL2 heL2
    have hev_ae : ((hev : L2Eplus S.P.lo S.P.hi) : ℝ → ℝ) =ᵐ[volume.restrict (Icc S.P.lo S.P.hi)] e :=
      L2Eplus.coeFn_ofL2 heL2
    have hev_n : ‖hev‖ = 1 := by
      have hsq : ‖hev‖ ^ 2 = 1 := by
        rw [← real_inner_self_eq_norm_sq, L2Eplus_inner_eq_ip hS]
        have hle := hS.strip.lo_lt_hi.le
        have hc : S.ip (hev : ℝ → ℝ) (hev : ℝ → ℝ) = S.ip e e := by
          unfold Shear.ip; congr 1
          rw [intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle,
            MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo,
            ← MeasureTheory.integral_Icc_eq_integral_Ioo, ← MeasureTheory.integral_Icc_eq_integral_Ioo]
          refine integral_congr_ae ?_; filter_upwards [hev_ae] with y hy; rw [hy]
        rw [hc, he1]
      nlinarith [norm_nonneg hev]
    have hcs : |S.ip e S.u| ≤ 1 := by
      have h1 : S.ip e S.u = ⟪uVec hS, hev⟫ := by
        rw [uVec_inner_eq]; unfold Shear.ip; congr 1
        have hle := hS.strip.lo_lt_hi.le
        rw [intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle,
          MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo,
          ← MeasureTheory.integral_Icc_eq_integral_Ioo, ← MeasureTheory.integral_Icc_eq_integral_Ioo]
        refine integral_congr_ae ?_; filter_upwards [hev_ae] with y hy; rw [hy]; ring
      rw [h1]
      calc |⟪uVec hS, hev⟫| ≤ ‖uVec hS‖ * ‖hev‖ := abs_real_inner_le_norm _ _
        _ = 1 := by rw [uVec_norm hS, hev_n, mul_one]
    have hsu_comm : S.ip e S.u = S.ip S.u e := by
      unfold Shear.ip; congr 1; exact intervalIntegral.integral_congr fun y _ => mul_comm _ _
    have hprod_le : S.mstar κ B * S.ip e S.u * S.ip S.u e ≤ max (S.mstar κ B) 0 := by
      rw [← hsu_comm, mul_assoc, ← sq]
      have hsq1 : S.ip e S.u ^ 2 ≤ 1 := by nlinarith [abs_le.1 hcs]
      have hm_nn : 0 ≤ S.mstar κ B := by
        unfold Shear.mstar; have := hns_pos; have : 0 ≤ max (log (1 / κ)) 0 := le_max_right _ _; positivity
      nlinarith [le_max_left (S.mstar κ B) 0]
    linarith [hAb.1, le_max_left C 0]
  -- 1. Lower bound `c₁ * ellRaw κ ≤ 1 + B` by testing `S.u`
  have h1B_lo : c₁ * ellRaw κ ≤ 1 + B := by
    have hDel_le_u : S.Delta κ B ≤ S.ip S.u (S.opD κ B S.u) / (1 + B) :=
      csInf_le hR_bdd ⟨S.u, shear_u_L2 hS, shear_u_ip hS, rfl⟩
    have hAu := hblk.A_bound S.u S.u (shear_u_L2 hS) (shear_u_L2 hS)
    rw [shear_u_ip hS, sqrt_one, mul_one, mul_one, mul_one, mul_one, abs_le] at hAu
    have hm_le : S.mstar κ B ≤ max C 0 + δ₀ := by linarith [(abs_le.1 hDel).1, le_max_left C 0]
    unfold Shear.mstar at hm_le
    have hlog_le : max (log (1 / κ)) 0 ≤ ((max C 0 + δ₀) * π / S.P.normSqφ) * (1 + B) := by
      have hpos_fac : 0 < S.P.normSqφ / (π * (1 + B)) := by positivity
      have hmul := mul_le_mul_of_nonneg_left hm_le (show 0 ≤ π * (1 + B) / S.P.normSqφ by positivity)
      have hL : (π * (1 + B) / S.P.normSqφ) * (S.P.normSqφ / (π * (1 + B)) * max (log (1 / κ)) 0) =
          max (log (1 / κ)) 0 := by field_simp [hns_pos.ne', pi_ne_zero, h1B.ne']
      rw [hL] at hmul
      calc max (log (1 / κ)) 0 ≤ π * (1 + B) / S.P.normSqφ * (max C 0 + δ₀) := hmul
        _ = (max C 0 + δ₀) * π / S.P.normSqφ * (1 + B) := by ring
    have hell_le : ellRaw κ ≤ C_low * (1 + B) := by
      unfold ellRaw; dsimp [C_low]; nlinarith
    calc c₁ * ellRaw κ ≤ C_low⁻¹ * (C_low * (1 + B)) := mul_le_mul_of_nonneg_left hell_le hc₁_pos.le
      _ = 1 + B := by field_simp [hClow_pos.ne']
  -- 2. Upper bounds `κ ≤ K₀` and `1 + B ≤ C₁ * ellRaw κ` via near-minimizer + `opGev_quad_upper`
  have h_min_ineq : (c_min / 2) * (1 + B) ≤ C_G * min κ⁻¹ (ellRaw κ) := by
    have hlt_inf : S.Delta κ B < c_min / 2 := by linarith [(abs_le.1 hDel).2, hδ₀_le]
    obtain ⟨a, ⟨e, heL2, he1, rfl⟩, ha_lt⟩ := exists_lt_of_csInf_lt hR_ne hlt_inf
    set ev := L2Eplus.ofL2 heL2
    have hev_ae : ((ev : L2Eplus S.P.lo S.P.hi) : ℝ → ℝ) =ᵐ[volume.restrict (Icc S.P.lo S.P.hi)] e :=
      L2Eplus.coeFn_ofL2 heL2
    have hev_n : ‖ev‖ = 1 := by
      have hsq : ‖ev‖ ^ 2 = 1 := by
        rw [← real_inner_self_eq_norm_sq, L2Eplus_inner_eq_ip hS]
        have hle := hS.strip.lo_lt_hi.le
        have hc : S.ip (ev : ℝ → ℝ) (ev : ℝ → ℝ) = S.ip e e := by
          unfold Shear.ip; congr 1
          rw [intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle,
            MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo,
            ← MeasureTheory.integral_Icc_eq_integral_Ioo, ← MeasureTheory.integral_Icc_eq_integral_Ioo]
          refine integral_congr_ae ?_; filter_upwards [hev_ae] with y hy; rw [hy]
        rw [hc, he1]
      nlinarith [norm_nonneg ev]
    have hD_lt : ⟪ev, opDCLM hS hκ hB ev⟫ < (c_min / 2) * (1 + B) := by
      have heq_ev : ⟪ev, opDCLM hS hκ hB ev⟫ = S.ip e (S.opD κ B e) := by
        rw [opDCLM_inner]
        have hle := hS.strip.lo_lt_hi.le
        unfold Shear.ip; congr 1
        rw [intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle,
          MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo,
          ← MeasureTheory.integral_Icc_eq_integral_Ioo, ← MeasureTheory.integral_Icc_eq_integral_Ioo]
        refine integral_congr_ae ?_
        filter_upwards [hev_ae] with y hy
        have hG : S.Gev κ (fun y' => S.P.φ y' * (ev : ℝ → ℝ) y') y = S.Gev κ (fun y' => S.P.φ y' * e y') y := by
          unfold Shear.Gev
          rw [intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle,
            MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo,
            ← MeasureTheory.integral_Icc_eq_integral_Ioo, ← MeasureTheory.integral_Icc_eq_integral_Ioo]
          refine integral_congr_ae ?_; filter_upwards [hev_ae] with y' hy'; rw [hy']
        unfold Shear.opD; rw [hy, hG]
      rw [heq_ev]; exact (div_lt_iff₀ h1B).1 ha_lt
    -- Split `⟪ev, opDCLM ev⟫ = (multiplication ≥ c_min (1+B)) - (Gev ≤ C_G min κ⁻¹ ellRaw)`
    have hle := hS.strip.lo_lt_hi.le
    have hU_cont : ContinuousOn (fun y => |S.UB B y|) (Icc S.P.lo S.P.hi) := by
      have hU_c : ContinuousOn S.U (Icc S.P.lo S.P.hi) := by
        rw [hS.hU]; exact (stripU_contDiff hS.strip).continuous.continuousOn
      exact (hU_c.add (continuousOn_const.mul continuousOn_id)).abs
    have hU_int : IntegrableOn (fun y => |S.UB B y| * (ev : ℝ → ℝ) y ^ 2) (Icc S.P.lo S.P.hi) volume := by
      obtain ⟨MU, hMU⟩ := isCompact_Icc.exists_bound_of_continuousOn hU_cont
      refine ((L2Eplus_is_L2 ev).integrable_sq.const_mul (max MU 0)).mono'
        ((hU_cont.aestronglyMeasurable measurableSet_Icc).mul (L2Eplus_is_L2 ev).integrable_sq.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ((ev : ℝ → ℝ) y))]
      exact mul_le_mul_of_nonneg_right
        ((show |(|S.UB B y|)| ≤ MU by simpa [Real.norm_eq_abs] using hMU y hy).trans (le_max_left _ _)) (sq_nonneg _)
    have hD_int : IntegrableOn (fun y => (ev : ℝ → ℝ) y * S.opD κ B (ev : ℝ → ℝ) y) (Icc S.P.lo S.P.hi) volume :=
      (L2Eplus_is_L2 ev).integrable_mul (hblk.D_L2 _ (L2Eplus_is_L2 ev))
    have hG_int : IntegrableOn (fun y => (ev : ℝ → ℝ) y * (S.P.φ y * S.Gev κ (fun y' => S.P.φ y' * (ev : ℝ → ℝ) y') y))
        (Icc S.P.lo S.P.hi) volume := by
      have heq : (fun y => (ev : ℝ → ℝ) y * (S.P.φ y * S.Gev κ (fun y' => S.P.φ y' * (ev : ℝ → ℝ) y') y)) =
          fun y => |S.UB B y| * (ev : ℝ → ℝ) y ^ 2 - (ev : ℝ → ℝ) y * S.opD κ B (ev : ℝ → ℝ) y := by
        ext y; unfold Shear.opD; ring
      rw [heq]; exact hU_int.sub hD_int
    have hsplit : ⟪ev, opDCLM hS hκ hB ev⟫ =
        (2 * ∫ y in Icc S.P.lo S.P.hi, |S.UB B y| * (ev : ℝ → ℝ) y ^ 2) -
        (2 * ∫ y in S.P.lo..S.P.hi, (ev : ℝ → ℝ) y * (S.P.φ y * S.Gev κ (fun y' => S.P.φ y' * (ev : ℝ → ℝ) y') y)) := by
      rw [opDCLM_inner]; unfold Shear.ip
      rw [intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle,
        MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← MeasureTheory.integral_Icc_eq_integral_Ioo, ← MeasureTheory.integral_Icc_eq_integral_Ioo,
        ← mul_sub, ← integral_sub hU_int hG_int]
      congr 1; refine setIntegral_congr_fun measurableSet_Icc fun y _ => by unfold Shear.opD; ring
    have hmul_lo : c_min * (1 + B) ≤ 2 * ∫ y in Icc S.P.lo S.P.hi, |S.UB B y| * (ev : ℝ → ℝ) y ^ 2 := by
      have hn1 : 2 * ∫ y in Icc S.P.lo S.P.hi, (ev : ℝ → ℝ) y ^ 2 = 1 := by
        have h := L2Eplus_norm_sq_eq hle ev
        rw [hev_n, one_pow, intervalIntegral.integral_of_le hle, MeasureTheory.integral_Ioc_eq_integral_Ioo,
          ← MeasureTheory.integral_Icc_eq_integral_Ioo] at h; exact h.symm
      calc c_min * (1 + B) = 2 * ∫ y in Icc S.P.lo S.P.hi, (c_min * (1 + B)) * (ev : ℝ → ℝ) y ^ 2 := by
            rw [integral_const_mul, ← mul_assoc, mul_comm (2 : ℝ), mul_assoc, hn1, mul_one]
        _ ≤ 2 * ∫ y in Icc S.P.lo S.P.hi, |S.UB B y| * (ev : ℝ → ℝ) y ^ 2 :=
            mul_le_mul_of_nonneg_left (setIntegral_mono_on ((L2Eplus_is_L2 ev).integrable_sq.const_mul _) hU_int
              measurableSet_Icc fun y hy => by
                refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
                have hUB_ge : c_min * (1 + B) ≤ S.UB B y := by
                  unfold Shear.UB
                  have hU := hS.U_lower y hy
                  have h1 : c_min ≤ S.U y := (min_le_left _ _).trans hU
                  have h2 : c_min ≤ y := (min_le_right _ _).trans hy.1
                  nlinarith
                exact hUB_ge.trans (le_abs_self _)) (by norm_num : (0 : ℝ) ≤ 2)
    have hG_up := hCG hκ ev
    rw [hev_n, one_pow, mul_one] at hG_up
    linarith
  have hκ_le : κ ≤ K₀ := by
    have h1 : c_min / 2 ≤ C_G * κ⁻¹ := by
      calc c_min / 2 ≤ (c_min / 2) * (1 + B) := le_mul_of_one_le_right (by positivity) (by linarith)
        _ ≤ C_G * min κ⁻¹ (ellRaw κ) := h_min_ineq
        _ ≤ C_G * κ⁻¹ := mul_le_mul_of_nonneg_left (min_le_left _ _) hCG_nn
    have h2 : κ * (c_min / 2) ≤ C_G := by
      have := mul_le_mul_of_nonneg_left h1 hκ.le
      rwa [show κ * (C_G * κ⁻¹) = C_G by field_simp [hκ.ne']] at this
    have h3 : κ ≤ 2 * C_G / c_min := by rw [le_div_iff₀ hc_min]; linarith
    exact h3.trans (le_max_right _ _)
  have h1B_up : 1 + B ≤ C₁ * ellRaw κ := by
    have h1 : (c_min / 2) * (1 + B) ≤ C_G * ellRaw κ :=
      h_min_ineq.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hCG_nn)
    have h2 : 1 + B ≤ (2 * C_G / c_min) * ellRaw κ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hc_min]; linarith
    exact h2.trans (mul_le_mul_of_nonneg_right (show 2 * C_G / c_min ≤ C₁ from le_max_right _ _) (ellRaw_pos κ).le)
  -- 3. `𝒦 / 𝔟 ≍ id` from `c_vt ≤ vartheta κ B ≤ 1`
  have hvt_lo : c_vt ≤ vartheta κ B := by
    rcases le_or_gt 1 B with hB1 | hB1
    · have hell_nn : 0 ≤ ell κ := (ellRaw_pos κ).le
      have : 1 ≤ B + κ ^ 2 * ell κ := by linarith [mul_nonneg (sq_nonneg κ) hell_nn]
      unfold vartheta; rw [min_eq_left this]; exact min_le_left _ _
    · have hell_le : ellRaw κ ≤ 2 / c₁ := by
        rw [le_div_iff₀ hc₁_pos]; linarith [h1B_lo]
      have hlog_le : log (1 / κ) ≤ 2 / c₁ := by
        have h1 : 1 + log (1 / κ) ≤ ellRaw κ := by unfold ellRaw; linarith [le_max_left (log (1 / κ)) 0]
        linarith
      have hκ_ge : exp (-2 / c₁) ≤ κ := by
        have h1 : 1 / κ ≤ exp (2 / c₁) := by
          rw [← exp_log (by positivity : 0 < 1 / κ)]; exact exp_le_exp.2 hlog_le
        have h2 : (exp (2 / c₁))⁻¹ ≤ κ := by
          have := inv_anti₀ (by positivity : 0 < 1 / κ) h1; simpa using this
        rwa [← exp_neg, show -(2 / c₁) = -2 / c₁ by ring] at h2
      have hκ2_ge : exp (-4 / c₁) ≤ κ ^ 2 * ell κ := by
        have hsq : exp (-4 / c₁) ≤ κ ^ 2 := by
          have h1 := pow_le_pow_left₀ (exp_pos _).le hκ_ge 2
          rwa [← exp_natCast_mul, show ((2 : ℕ) : ℝ) * (-2 / c₁) = -4 / c₁ by push_cast; ring] at h1
        have he1 : 1 ≤ ell κ := ellRaw_ge_one κ
        calc exp (-4 / c₁) ≤ κ ^ 2 := hsq
          _ ≤ κ ^ 2 * ell κ := le_mul_of_one_le_right (sq_nonneg _) he1
      unfold vartheta; exact min_le_min le_rfl (by linarith)
  refine ⟨hκ_le, ⟨h1B_lo, h1B_up⟩, fun e => ?_⟩
  have hK := opKCLM_blocks_hilbert hS hκ hB e
  have hcs : ⟪uVec hS, e⟫ ^ 2 ≤ ‖e‖ ^ 2 := by
    have h1 := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm (uVec hS) e) 2
    rwa [sq_abs, mul_pow, uVec_norm hS, one_pow, one_mul] at h1
  have hvt_le1 : vartheta κ B ≤ 1 := min_le_left _ _
  have hmid_lo : c_vt * ‖e‖ ^ 2 ≤ vartheta κ B * ⟪uVec hS, e⟫ ^ 2 + (‖e‖ ^ 2 - ⟪uVec hS, e⟫ ^ 2) := by
    have h1 : vartheta κ B * ‖e‖ ^ 2 ≤ vartheta κ B * ⟪uVec hS, e⟫ ^ 2 + (‖e‖ ^ 2 - ⟪uVec hS, e⟫ ^ 2) := by nlinarith
    exact (mul_le_mul_of_nonneg_right hvt_lo (sq_nonneg _)).trans h1
  have hmid_hi : vartheta κ B * ⟪uVec hS, e⟫ ^ 2 + (‖e‖ ^ 2 - ⟪uVec hS, e⟫ ^ 2) ≤ ‖e‖ ^ 2 := by nlinarith
  have hKl := (le_div_iff₀ h1B).1 hK.1
  have hKu := (div_le_iff₀ h1B).1 hK.2
  constructor
  · calc c₂ * (1 + B) * ‖e‖ ^ 2 = c * (c_vt * ‖e‖ ^ 2) * (1 + B) := by dsimp [c₂]; ring
      _ ≤ c * (vartheta κ B * ⟪uVec hS, e⟫ ^ 2 + (‖e‖ ^ 2 - ⟪uVec hS, e⟫ ^ 2)) * (1 + B) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmid_lo hS.c_pos.le) h1B.le
      _ ≤ ⟪e, opKCLM hS hκ hB e⟫ := hKl
  · have hnn : 0 ≤ vartheta κ B * ⟪uVec hS, e⟫ ^ 2 + (‖e‖ ^ 2 - ⟪uVec hS, e⟫ ^ 2) :=
      le_trans (mul_nonneg hcvt_pos.le (sq_nonneg _)) hmid_lo
    calc ⟪e, opKCLM hS hκ hB e⟫
        ≤ C * (vartheta κ B * ⟪uVec hS, e⟫ ^ 2 + (‖e‖ ^ 2 - ⟪uVec hS, e⟫ ^ 2)) * (1 + B) := hKu
      _ ≤ C₂ * (vartheta κ B * ⟪uVec hS, e⟫ ^ 2 + (‖e‖ ^ 2 - ⟪uVec hS, e⟫ ^ 2)) * (1 + B) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left C 1) hnn) h1B.le
      _ ≤ C₂ * ‖e‖ ^ 2 * (1 + B) := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmid_hi hC₂_pos.le) h1B.le
      _ = C₂ * (1 + B) * ‖e‖ ^ 2 := by ring

/-- Elementary operator-vector convergence `Tn k (xn k) → T x` from `Tn → T` and `xn → x`. -/
private lemma tendsto_clm_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Tn : ℕ → (E →L[ℝ] F)} {T : E →L[ℝ] F} {xn : ℕ → E} {x : E}
    (hT : Tendsto Tn atTop (𝓝 T)) (hx : Tendsto xn atTop (𝓝 x)) :
    Tendsto (fun k => Tn k (xn k)) atTop (𝓝 (T x)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N1, hN1⟩ := Metric.tendsto_atTop.1 hx 1 zero_lt_one
  obtain ⟨N2, hN2⟩ := Metric.tendsto_atTop.1 hT (ε / (2 * (‖x‖ + 1))) (by positivity)
  obtain ⟨N3, hN3⟩ := Metric.tendsto_atTop.1 hx (ε / (2 * (‖T‖ + 1))) (by positivity)
  refine ⟨max N1 (max N2 N3), fun k hk => ?_⟩
  have hk1 : N1 ≤ k := le_trans (le_max_left _ _) hk
  have hk2 : N2 ≤ k := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hk
  have hk3 : N3 ≤ k := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hk
  have hxn_bd : ‖xn k‖ ≤ ‖x‖ + 1 := by
    have := norm_sub_norm_le (xn k) x
    have hlt : ‖xn k - x‖ < 1 := by simpa [dist_eq_norm] using hN1 k hk1
    linarith
  have hT_lt : ‖Tn k - T‖ < ε / (2 * (‖x‖ + 1)) := by simpa [dist_eq_norm] using hN2 k hk2
  have hx_lt : ‖xn k - x‖ < ε / (2 * (‖T‖ + 1)) := by simpa [dist_eq_norm] using hN3 k hk3
  rw [dist_eq_norm, show Tn k (xn k) - T x = (Tn k - T) (xn k) + T (xn k - x) by
    simp [map_sub]]
  have h1 : ‖(Tn k - T) (xn k)‖ < ε / 2 := by
    calc ‖(Tn k - T) (xn k)‖ ≤ ‖Tn k - T‖ * ‖xn k‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖Tn k - T‖ * (‖x‖ + 1) := mul_le_mul_of_nonneg_left hxn_bd (norm_nonneg _)
      _ < (ε / (2 * (‖x‖ + 1))) * (‖x‖ + 1) := mul_lt_mul_of_pos_right hT_lt (by positivity)
      _ = ε / 2 := by field_simp [show ‖x‖ + 1 ≠ 0 by positivity]
  have h2 : ‖T (xn k - x)‖ < ε / 2 := by
    calc ‖T (xn k - x)‖ ≤ ‖T‖ * ‖xn k - x‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (‖T‖ + 1) * ‖xn k - x‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < (‖T‖ + 1) * (ε / (2 * (‖T‖ + 1))) := mul_lt_mul_of_pos_left hx_lt (by positivity)
      _ = ε / 2 := by field_simp [show ‖T‖ + 1 ≠ 0 by positivity]
  exact (norm_add_le _ _).trans_lt (by linarith)

/-- `(e:transverse)` transversality (`sqg.tex` l.1645–1648): uniform lower bound `-Δ_s ≥ c_tr * η`
on `|S.Delta κ B| ≤ deltaThresh S c`, proved directly by `B ≥ 1` positivity and compact-range
`SchurSpectral.schurMode` norm convergence + `opGevDerivK_strict_pos` for `0 ≤ B ≤ 1`. -/
theorem transverse_deriv_lower {S : Shear} {c C : ℝ} (hS : GoodShear S c C) {cr : ℝ} (hcr : 0 < cr) :
    ∃ c_tr : ℝ, 0 < c_tr ∧
      ∀ {κ B η dB : ℝ} (hκ : 0 < κ) (hB : 0 ≤ B),
        |S.Delta κ B| ≤ deltaThresh S c →
        0 ≤ η → 0 ≤ dB → cr * η * B ≤ dB →
        ∀ v₀ : L2Eplus S.P.lo S.P.hi,
          ‖v₀‖ = 1 → ((1 + B)⁻¹ • opDCLM hS hκ hB) v₀ = (S.Delta κ B) • v₀ →
          c_tr * η ≤ (dB / (1 + B)) * (⟪v₀, opMultY hS v₀⟫ - S.Delta κ B) +
            (η / (1 + B)) * ⟪v₀, opGevDerivK hS κ v₀⟫ := by
  set δ₀ := deltaThresh S c
  have hδ₀ : 0 < δ₀ := deltaThresh_pos hS
  obtain ⟨K₀, c₁, C₁, _, _, hK₀, hc₁, _, _, _, htrans⟩ := transverse_param_bounds hS
  obtain ⟨C_op, hCop_nn, hCop⟩ := opDCLM_sub_opNorm_le hS
  set κ_min : ℝ := exp (-2 / c₁)
  have hκmin_pos : 0 < κ_min := exp_pos _
  -- Compact-regime positive lower bound for `⟪v₀, opGevDerivK hS κ v₀⟫` on `B ∈ [0, 1]`, `κ ∈ [κ_min, K₀]`, `|Δ| ≤ δ₀`
  have hcomp_min : ∃ c_comp : ℝ, 0 < c_comp ∧
      ∀ {κ B Δ : ℝ} (hκ : 0 < κ) (hB : 0 ≤ B),
        κ ∈ Icc κ_min K₀ → B ∈ Icc 0 1 → Δ ∈ Icc (-δ₀) δ₀ →
        ∀ v₀ : L2Eplus S.P.lo S.P.hi,
          ‖v₀‖ = 1 → ((1 + B)⁻¹ • opDCLM hS hκ hB) v₀ = Δ • v₀ →
          c_comp ≤ ⟪v₀, opGevDerivK hS κ v₀⟫ := by
    by_contra hno
    push Not at hno
    have hex : ∀ n : ℕ, ∃ (κ B Δ : ℝ) (hκ : 0 < κ) (hB : 0 ≤ B) (v₀ : L2Eplus S.P.lo S.P.hi),
        κ ∈ Icc κ_min K₀ ∧ B ∈ Icc 0 1 ∧ Δ ∈ Icc (-δ₀) δ₀ ∧
        ‖v₀‖ = 1 ∧ ((1 + B)⁻¹ • opDCLM hS hκ hB) v₀ = Δ • v₀ ∧
        ⟪v₀, opGevDerivK hS κ v₀⟫ < 1 / ((n : ℝ) + 1) := by
      intro n
      obtain ⟨κ, B, Δ, hκ, hB, hκm, hBm, hΔm, v₀, hv1, heig, hlt⟩ := hno (1 / ((n : ℝ) + 1)) (by positivity)
      exact ⟨κ, B, Δ, hκ, hB, v₀, hκm, hBm, hΔm, hv1, heig, hlt⟩
    choose κn Bn Δn hκn hBn vn hκnm hBnm hΔnm hvn1 heign hltn using hex
    have hcomp_set : IsCompact (Icc κ_min K₀ ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (-δ₀) δ₀)) :=
      isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
    obtain ⟨⟨κs, Bs, Δs⟩, ⟨hκs_m, hBs_m, hΔs_m⟩, φ, hφ_mono, hφ_lim⟩ :=
      hcomp_set.tendsto_subseq (x := fun n => (κn n, Bn n, Δn n)) fun n => ⟨hκnm n, hBnm n, hΔnm n⟩
    have hκs : 0 < κs := lt_of_lt_of_le hκmin_pos hκs_m.1
    have hBs : 0 ≤ Bs := hBs_m.1
    have hlim_κ : Tendsto (fun k => κn (φ k)) atTop (𝓝 κs) := (continuous_fst.tendsto _).comp hφ_lim
    have hlim_B : Tendsto (fun k => Bn (φ k)) atTop (𝓝 Bs) :=
      ((continuous_fst.comp continuous_snd).tendsto _).comp hφ_lim
    have hlim_Δ : Tendsto (fun k => Δn (φ k)) atTop (𝓝 Δs) :=
      ((continuous_snd.comp continuous_snd).tendsto _).comp hφ_lim
    -- Define `M_k = (1 + B_k)⁻¹ • opDCLM - Δ_k • id` and `M_s = (1 + B_s)⁻¹ • opDCLM - Δ_s • id`
    let Mk : ℕ → (L2Eplus S.P.lo S.P.hi →L[ℝ] L2Eplus S.P.lo S.P.hi) := fun k =>
      (1 + Bn (φ k))⁻¹ • opDCLM hS (hκn (φ k)) (hBn (φ k)) -
        Δn (φ k) • ContinuousLinearMap.id ℝ (L2Eplus S.P.lo S.P.hi)
    let Ms : L2Eplus S.P.lo S.P.hi →L[ℝ] L2Eplus S.P.lo S.P.hi :=
      (1 + Bs)⁻¹ • opDCLM hS hκs hBs - Δs • ContinuousLinearMap.id ℝ (L2Eplus S.P.lo S.P.hi)
    -- Operator-norm convergence `Mk → Ms`
    have hlim_D : Tendsto (fun k => opDCLM hS (hκn (φ k)) (hBn (φ k))) atTop (𝓝 (opDCLM hS hκs hBs)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      have hbd_κ := (Metric.tendsto_atTop.1 hlim_κ) (ε * κ_min / (2 * (C_op + 1))) (by positivity)
      have hbd_B := (Metric.tendsto_atTop.1 hlim_B) (ε / (2 * (‖opMultY hS‖ + 1))) (by positivity)
      obtain ⟨N1, hN1⟩ := hbd_κ; obtain ⟨N2, hN2⟩ := hbd_B
      refine ⟨max N1 N2, fun k hk => ?_⟩
      rw [dist_eq_norm]
      have hsub := hCop hκs (hκn (φ k)) hBs (hBn (φ k))
      have hmin_ge : κ_min ≤ min κs (κn (φ k)) := le_min hκs_m.1 (hκnm (φ k)).1
      have hdk : |κn (φ k) - κs| < ε * κ_min / (2 * (C_op + 1)) := by
        simpa [Real.dist_eq] using hN1 k (le_trans (le_max_left _ _) hk)
      have hdB : |Bn (φ k) - Bs| < ε / (2 * (‖opMultY hS‖ + 1)) := by
        simpa [Real.dist_eq] using hN2 k (le_trans (le_max_right _ _) hk)
      have hT1 : |Bn (φ k) - Bs| * ‖opMultY hS‖ < ε / 2 := by
        calc |Bn (φ k) - Bs| * ‖opMultY hS‖ ≤ |Bn (φ k) - Bs| * (‖opMultY hS‖ + 1) :=
              mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
          _ < (ε / (2 * (‖opMultY hS‖ + 1))) * (‖opMultY hS‖ + 1) := mul_lt_mul_of_pos_right hdB (by positivity)
          _ = ε / 2 := by field_simp [show ‖opMultY hS‖ + 1 ≠ 0 by positivity]
      have hT2 : C_op * |κn (φ k) - κs| / min κs (κn (φ k)) < ε / 2 := by
        calc C_op * |κn (φ k) - κs| / min κs (κn (φ k))
            ≤ (C_op + 1) * |κn (φ k) - κs| / κ_min := by
              refine div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)) hκmin_pos hmin_ge
          _ < (C_op + 1) * (ε * κ_min / (2 * (C_op + 1))) / κ_min :=
              div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hdk (by positivity)) hκmin_pos
          _ = ε / 2 := by field_simp [hκmin_pos.ne', show C_op + 1 ≠ 0 by positivity]
      linarith
    have hlim_M : Tendsto Mk atTop (𝓝 Ms) := by
      have hinv : Tendsto (fun k => (1 + Bn (φ k))⁻¹) atTop (𝓝 (1 + Bs)⁻¹) :=
        (tendsto_const_nhds.add hlim_B).inv₀ (by linarith)
      exact (hinv.smul hlim_D).sub (hlim_Δ.smul tendsto_const_nhds)
    -- Uniform `(c / 2)` coercivity of `Mk` and `Ms` on `(uVec hS)^⊥`
    have hcoerc : ∀ {κ B Δ : ℝ} (hκ : 0 < κ) (hB : 0 ≤ B), Δ ≤ δ₀ →
        ∀ x : L2Eplus S.P.lo S.P.hi, ⟪uVec hS, x⟫ = 0 →
          (c / 2) * ‖x‖ ^ 2 ≤ ⟪x, ((1 + B)⁻¹ • opDCLM hS hκ hB - Δ • ContinuousLinearMap.id ℝ (L2Eplus S.P.lo S.P.hi)) x⟫ := by
      intro κ B Δ hκ hB hΔ x hx0
      have hA := (opDCLM_blocks_hilbert hS hκ hB).2 x hx0
      change _ ≤ ⟪x, (1 + B)⁻¹ • opDCLM hS hκ hB x - Δ • x⟫
      rw [inner_sub_right, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq]
      rw [div_eq_inv_mul] at hA
      have hδc : δ₀ ≤ c / 4 := min_le_left _ _
      nlinarith [sq_nonneg ‖x‖]
    have hMk_coerc : ∀ k, ∀ y : SchurSpectral.Uperp (uVec hS),
        (c / 2) * ‖y‖ ^ 2 ≤ ⟪y, SchurSpectral.block11 (uVec hS) (Mk k) y⟫ := fun k =>
      SchurSpectral.block11_coercive (hcoerc (hκn (φ k)) (hBn (φ k)) (hΔnm (φ k)).2)
    have hMs_coerc : ∀ y : SchurSpectral.Uperp (uVec hS),
        (c / 2) * ‖y‖ ^ 2 ≤ ⟪y, SchurSpectral.block11 (uVec hS) Ms y⟫ :=
      SchurSpectral.block11_coercive (hcoerc hκs hBs hΔs_m.2)
    -- Norm convergence of `schurMode (uVec hS) (Mk k) → schurMode (uVec hS) Ms` via `coercive_inverse_sub`
    have hlim_b11 : Tendsto (fun k => SchurSpectral.block11 (uVec hS) (Mk k)) atTop
        (𝓝 (SchurSpectral.block11 (uVec hS) Ms)) :=
      (SchurSpectral.block11 (uVec hS)).continuous.tendsto _ |>.comp hlim_M
    have hlim_b10 : Tendsto (fun k => SchurSpectral.block10 (uVec hS) (Mk k)) atTop
        (𝓝 (SchurSpectral.block10 (uVec hS) Ms)) :=
      (SchurSpectral.block10 (uVec hS)).continuous.tendsto _ |>.comp hlim_M
    have hlim_inv : Tendsto (fun k => (SchurSpectral.block11 (uVec hS) (Mk k)).inverse) atTop
        (𝓝 (SchurSpectral.block11 (uVec hS) Ms).inverse) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      have h2c_pos : 0 < 2 / c := by have := hS.c_pos; positivity
      have hC_inv : 0 < (2 / c) ^ 2 := sq_pos_of_pos h2c_pos
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 hlim_b11) (ε / (2 / c) ^ 2) (by positivity)
      refine ⟨N, fun k hk => ?_⟩
      rw [dist_eq_norm, coercive_inverse_sub (half_pos hS.c_pos) (half_pos hS.c_pos) hMs_coerc (hMk_coerc k), norm_neg]
      have h1 : ‖(SchurSpectral.block11 (uVec hS) (Mk k)).inverse‖ ≤ 2 / c := by
        simpa [one_div_div] using coercive_inverse_opNorm_le (half_pos hS.c_pos) (hMk_coerc k)
      have h2 : ‖(SchurSpectral.block11 (uVec hS) Ms).inverse‖ ≤ 2 / c := by
        simpa [one_div_div] using coercive_inverse_opNorm_le (half_pos hS.c_pos) hMs_coerc
      have h3 : ‖SchurSpectral.block11 (uVec hS) (Mk k) - SchurSpectral.block11 (uVec hS) Ms‖ < ε / (2 / c) ^ 2 := by
        simpa [dist_eq_norm] using hN k hk
      calc ‖(SchurSpectral.block11 (uVec hS) (Mk k)).inverse.comp
              ((SchurSpectral.block11 (uVec hS) (Mk k) - SchurSpectral.block11 (uVec hS) Ms).comp
                (SchurSpectral.block11 (uVec hS) Ms).inverse)‖
          ≤ ‖(SchurSpectral.block11 (uVec hS) (Mk k)).inverse‖ *
              (‖SchurSpectral.block11 (uVec hS) (Mk k) - SchurSpectral.block11 (uVec hS) Ms‖ *
                ‖(SchurSpectral.block11 (uVec hS) Ms).inverse‖) :=
            (ContinuousLinearMap.opNorm_comp_le _ _).trans
              (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
        _ ≤ (2 / c) * (‖SchurSpectral.block11 (uVec hS) (Mk k) - SchurSpectral.block11 (uVec hS) Ms‖ * (2 / c)) :=
            mul_le_mul h1 (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
              (mul_nonneg (norm_nonneg _) (norm_nonneg _)) h2c_pos.le
        _ = (2 / c) ^ 2 * ‖SchurSpectral.block11 (uVec hS) (Mk k) - SchurSpectral.block11 (uVec hS) Ms‖ := by ring
        _ < (2 / c) ^ 2 * (ε / (2 / c) ^ 2) := mul_lt_mul_of_pos_left h3 hC_inv
        _ = ε := mul_div_cancel₀ ε hC_inv.ne'
    let wk : ℕ → L2Eplus S.P.lo S.P.hi := fun k => SchurSpectral.schurMode (uVec hS) (Mk k)
    let ws : L2Eplus S.P.lo S.P.hi := SchurSpectral.schurMode (uVec hS) Ms
    have hlim_w : Tendsto wk atTop (𝓝 ws) := by
      have hvec : Tendsto (fun k => SchurSpectral.schurVec (uVec hS) (Mk k)) atTop
          (𝓝 (SchurSpectral.schurVec (uVec hS) Ms)) :=
        tendsto_clm_apply hlim_inv hlim_b10
      exact tendsto_const_nhds.sub (((SchurSpectral.Uperp (uVec hS)).subtypeL.continuous.tendsto _).comp hvec)
    have hws_ge1 : 1 ≤ ‖ws‖ := by
      have h1 := abs_real_inner_le_norm (uVec hS) ws
      rw [SchurSpectral.inner_u_schurMode (uVec_norm hS), abs_one, uVec_norm hS, one_mul] at h1; exact h1
    have hwk_ge1 : ∀ k, 1 ≤ ‖wk k‖ := fun k => by
      have h1 := abs_real_inner_le_norm (uVec hS) (wk k)
      rw [SchurSpectral.inner_u_schurMode (uVec_norm hS), abs_one, uVec_norm hS, one_mul] at h1; exact h1
    let vtk : ℕ → L2Eplus S.P.lo S.P.hi := fun k => ‖wk k‖⁻¹ • wk k
    let vs : L2Eplus S.P.lo S.P.hi := ‖ws‖⁻¹ • ws
    have hlim_vt : Tendsto vtk atTop (𝓝 vs) :=
      (hlim_w.norm.inv₀ (by linarith)).smul hlim_w
    have hvs_n : ‖vs‖ = 1 := by
      dsimp [vs]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 (by linarith)), inv_mul_cancel₀ (by linarith)]
    -- Each `vn (φ k)` is `± vtk k` (by `eq_schurMode_of_ker`), so `Mk k (vtk k) = 0` and quadratic forms match!
    have hvn_ker : ∀ k, Mk k (vn (φ k)) = 0 := fun k => by
      change ((1 + Bn (φ k))⁻¹ • opDCLM hS (hκn (φ k)) (hBn (φ k))) (vn (φ k)) - Δn (φ k) • vn (φ k) = 0
      rw [heign (φ k), sub_self]
    have hMk_sym : ∀ k (x y : L2Eplus S.P.lo S.P.hi), ⟪x, Mk k y⟫ = ⟪Mk k x, y⟫ := fun k x y => by
      have hDs := opDCLM_isSymmetric hS (hκn (φ k)) (hBn (φ k)) x y
      simp only [ContinuousLinearMap.coe_coe] at hDs
      change ⟪x, (1 + Bn (φ k))⁻¹ • opDCLM hS (hκn (φ k)) (hBn (φ k)) y - Δn (φ k) • y⟫ =
          ⟪(1 + Bn (φ k))⁻¹ • opDCLM hS (hκn (φ k)) (hBn (φ k)) x - Δn (φ k) • x, y⟫
      rw [inner_sub_right, inner_sub_left, inner_smul_right, inner_smul_right, inner_smul_left, inner_smul_left,
        conj_trivial, conj_trivial, hDs]
    have hvn_eq : ∀ k, vn (φ k) = ⟪uVec hS, vn (φ k)⟫ • wk k := by
      intro k
      have hsc_ne : ⟪uVec hS, vn (φ k)⟫ ≠ 0 := by
        intro h0
        have hco := hcoerc (hκn (φ k)) (hBn (φ k)) (hΔnm (φ k)).2 (vn (φ k)) h0
        have hMk0 : ⟪vn (φ k), Mk k (vn (φ k))⟫ = 0 := by rw [hvn_ker k, inner_zero_right]
        rw [hvn1 (φ k), one_pow, mul_one] at hco
        change (c / 2) ≤ ⟪vn (φ k), Mk k (vn (φ k))⟫ at hco
        linarith [hS.c_pos]
      have hq0 : ⟪uVec hS, vn (φ k)⟫⁻¹ • vn (φ k) = wk k :=
        (eq_schurMode_of_ker (uVec_norm hS) (half_pos hS.c_pos) (hMk_sym k)
          (hcoerc (hκn (φ k)) (hBn (φ k)) (hΔnm (φ k)).2)
          (by rw [map_smul, hvn_ker k, smul_zero])
          (by rw [inner_smul_right, inv_mul_cancel₀ hsc_ne])).1
      calc vn (φ k) = ⟪uVec hS, vn (φ k)⟫ • (⟪uVec hS, vn (φ k)⟫⁻¹ • vn (φ k)) := by
            rw [smul_smul, mul_inv_cancel₀ hsc_ne, one_smul]
        _ = ⟪uVec hS, vn (φ k)⟫ • wk k := by rw [hq0]
    have hvt_ker : ∀ k, Mk k (vtk k) = 0 := fun k => by
      have hsc_ne : ⟪uVec hS, vn (φ k)⟫ ≠ 0 := by
        intro h0; have h := hvn_eq k; rw [h0, zero_smul] at h
        have := hvn1 (φ k); rw [h, norm_zero] at this; norm_num at this
      have hw0 : Mk k (wk k) = 0 := by
        have h := hvn_ker k; rw [hvn_eq k, map_smul, smul_eq_zero] at h
        exact h.resolve_left hsc_ne
      dsimp [vtk]; rw [map_smul, hw0, smul_zero]
    have hMs_vs : Ms vs = 0 := by
      have hlim_Mv : Tendsto (fun k => Mk k (vtk k)) atTop (𝓝 (Ms vs)) :=
        tendsto_clm_apply hlim_M hlim_vt
      have h0 : Tendsto (fun k => Mk k (vtk k)) atTop (𝓝 0) := by
        simp only [hvt_ker]; exact tendsto_const_nhds
      exact tendsto_nhds_unique hlim_Mv h0
    -- Norm convergence `opGevDerivK hS (κn (φ k)) → opGevDerivK hS κs`
    have hlim_Gev : Tendsto (fun k => opGevDerivK hS (κn (φ k))) atTop (𝓝 (opGevDerivK hS κs)) := by
      obtain ⟨Mφ, hMφ⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc S.P.lo S.P.hi)
        hS.strip.φ_smooth.continuous.continuousOn
      set M0 := max Mφ 0
      have huc : UniformContinuousOn
          (fun q : ℝ × (ℝ × ℝ) => gkerDerivK q.1 (q.2.1 - q.2.2) + gkerDerivK q.1 (q.2.1 + q.2.2))
          (Icc κ_min K₀ ×ˢ (Icc S.P.lo S.P.hi ×ˢ Icc S.P.lo S.P.hi)) :=
        (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).uniformContinuousOn_of_continuous
          ((continuous_comp_triple_sub continuous_gkerDerivK_joint).add
            (continuous_comp_triple_add continuous_gkerDerivK_joint)).continuousOn
      rw [Metric.tendsto_atTop]
      intro ε hε
      set Csc := M0 ^ 2 * (S.P.hi - S.P.lo) + 1
      have hCsc : 0 < Csc := by have := hS.strip.lo_lt_hi; positivity
      obtain ⟨δ, hδ, hclose⟩ := Metric.uniformContinuousOn_iff.1 huc (ε / (2 * Csc)) (by positivity)
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hlim_κ δ hδ
      refine ⟨N, fun k hk => ?_⟩
      rw [dist_eq_norm]
      have hcont_k : Continuous (fun p : ℝ × ℝ => gkerDerivK (κn (φ k)) (p.1 - p.2) + gkerDerivK (κn (φ k)) (p.1 + p.2)) := by
        simpa using continuous_gkerDerivK_pair (κn (φ k)) 1
      have hcont_s : Continuous (fun p : ℝ × ℝ => gkerDerivK κs (p.1 - p.2) + gkerDerivK κs (p.1 + p.2)) := by
        simpa using continuous_gkerDerivK_pair κs 1
      let Kdiff : ℝ × ℝ → ℝ := fun p => S.P.φ p.1 * ((gkerDerivK (κn (φ k)) (p.1 - p.2) + gkerDerivK (κn (φ k)) (p.1 + p.2)) -
        (gkerDerivK κs (p.1 - p.2) + gkerDerivK κs (p.1 + p.2))) * S.P.φ p.2
      have hKdiff_cont : ContinuousOn Kdiff (Icc S.P.lo S.P.hi ×ˢ Icc S.P.lo S.P.hi) :=
        (((hS.strip.φ_smooth.continuous.comp continuous_fst).mul (hcont_k.sub hcont_s)).mul
          (hS.strip.φ_smooth.continuous.comp continuous_snd)).continuousOn
      have hdiff_op : opGevDerivK hS (κn (φ k)) - opGevDerivK hS κs =
          symmIntOpCLM hS.strip.lo_lt_hi.le Kdiff hKdiff_cont := by
        ext e : 1; refine L2Eplus.ext ?_
        filter_upwards [ae_μEplus_iff.1 (Lp.coeFn_sub (opGevDerivK hS (κn (φ k)) e) (opGevDerivK hS κs e)),
          symmIntOpCLM_coeFn hS.strip.lo_lt_hi.le _ _ e,
          symmIntOpCLM_coeFn hS.strip.lo_lt_hi.le _ _ e,
          symmIntOpCLM_coeFn hS.strip.lo_lt_hi.le Kdiff hKdiff_cont e,
          ae_restrict_mem measurableSet_Icc] with y hs h1 h2 h3 hy
        change ((opGevDerivK hS (κn (φ k)) e - opGevDerivK hS κs e : L2Eplus S.P.lo S.P.hi) : ℝ → ℝ) y = _
        rw [hs, Pi.sub_apply]
        unfold opGevDerivK
        rw [h1, h2, h3]
        have hint_ev : ∀ r : ℝ, IntervalIntegrable
            (fun y' => S.P.φ y * (gkerDerivK r (y - y') + gkerDerivK r (y + y')) * S.P.φ y' * (e : ℝ → ℝ) y')
            volume S.P.lo S.P.hi := fun r => by
          rw [intervalIntegrable_iff_integrableOn_Icc_of_le hS.strip.lo_lt_hi.le]
          have hcr : Continuous (fun y' : ℝ => S.P.φ y * (gkerDerivK r (y - y') + gkerDerivK r (y + y')) * S.P.φ y') := by
            have hp : Continuous (fun p : ℝ × ℝ => gkerDerivK r (p.1 - p.2) + gkerDerivK r (p.1 + p.2)) := by
              simpa using continuous_gkerDerivK_pair r 1
            exact (continuous_const.mul (hp.comp (continuous_const.prodMk continuous_id))).mul hS.strip.φ_smooth.continuous
          have he_L2 : MemLp (e : ℝ → ℝ) 2 (volume.restrict (Icc S.P.lo S.P.hi)) := memLp_μEplus_iff.1 (Lp.memLp e)
          refine ((he_L2.integrable one_le_two).norm.const_mul (M0 ^ 2 * (2 * π⁻¹))).mono'
            (hcr.aestronglyMeasurable.mul he_L2.aestronglyMeasurable) ?_
          filter_upwards [ae_restrict_mem measurableSet_Icc] with y' hy'
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
          have hφ1 : |S.P.φ y| ≤ M0 := (show |S.P.φ y| ≤ Mφ by simpa [Real.norm_eq_abs] using hMφ y hy).trans (le_max_left _ _)
          have hφ2 : |S.P.φ y'| ≤ M0 := (show |S.P.φ y'| ≤ Mφ by simpa [Real.norm_eq_abs] using hMφ y' hy').trans (le_max_left _ _)
          have hg : |gkerDerivK r (y - y') + gkerDerivK r (y + y')| ≤ 2 * π⁻¹ := by
            rw [abs_of_nonneg (add_nonneg (gkerDerivK_nonneg _ _) (gkerDerivK_nonneg _ _))]
            linarith [gkerDerivK_le r (y - y'), gkerDerivK_le r (y + y')]
          calc |S.P.φ y| * |gkerDerivK r (y - y') + gkerDerivK r (y + y')| * |S.P.φ y'| * |(e : ℝ → ℝ) y'|
              ≤ M0 * (2 * π⁻¹) * M0 * |(e : ℝ → ℝ) y'| :=
                mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul hφ1 hg (abs_nonneg _) (le_max_right _ _))
                  hφ2 (abs_nonneg _) (by positivity)) (abs_nonneg _)
            _ = M0 ^ 2 * (2 * π⁻¹) * |(e : ℝ → ℝ) y'| := by ring
        rw [← intervalIntegral.integral_sub (hint_ev _) (hint_ev _)]
        refine intervalIntegral.integral_congr fun y' _ => by dsimp [Kdiff]; ring
      rw [hdiff_op]
      have hbd : ‖symmIntOpCLM hS.strip.lo_lt_hi.le Kdiff hKdiff_cont‖ ≤
          M0 ^ 2 * (ε / (2 * Csc)) * (S.P.hi - S.P.lo) :=
        symmIntOpCLM_opNorm_le hS.strip.lo_lt_hi.le Kdiff hKdiff_cont (by positivity) fun p hp => by
          have hφ1 : |S.P.φ p.1| ≤ M0 := (show |S.P.φ p.1| ≤ Mφ by simpa [Real.norm_eq_abs] using hMφ p.1 hp.1).trans (le_max_left _ _)
          have hφ2 : |S.P.φ p.2| ≤ M0 := (show |S.P.φ p.2| ≤ Mφ by simpa [Real.norm_eq_abs] using hMφ p.2 hp.2).trans (le_max_left _ _)
          have hdist : dist (κn (φ k), p) (κs, p) < δ := by
            rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]; exact hN k hk
          have hcl : |(gkerDerivK (κn (φ k)) (p.1 - p.2) + gkerDerivK (κn (φ k)) (p.1 + p.2)) -
              (gkerDerivK κs (p.1 - p.2) + gkerDerivK κs (p.1 + p.2))| ≤ ε / (2 * Csc) :=
            le_of_lt (by simpa [Real.dist_eq] using hclose (κn (φ k), p) ⟨hκnm (φ k), hp⟩ (κs, p) ⟨hκs_m, hp⟩ hdist)
          dsimp [Kdiff]
          calc |S.P.φ p.1 * ((gkerDerivK (κn (φ k)) (p.1 - p.2) + gkerDerivK (κn (φ k)) (p.1 + p.2)) -
                (gkerDerivK κs (p.1 - p.2) + gkerDerivK κs (p.1 + p.2))) * S.P.φ p.2|
              = |S.P.φ p.1| * |(gkerDerivK (κn (φ k)) (p.1 - p.2) + gkerDerivK (κn (φ k)) (p.1 + p.2)) -
                (gkerDerivK κs (p.1 - p.2) + gkerDerivK κs (p.1 + p.2))| * |S.P.φ p.2| := by rw [abs_mul, abs_mul]
            _ ≤ M0 * (ε / (2 * Csc)) * M0 :=
                mul_le_mul (mul_le_mul hφ1 hcl (abs_nonneg _) (le_max_right _ _)) hφ2 (abs_nonneg _) (by positivity)
            _ = M0 ^ 2 * (ε / (2 * Csc)) := by ring
      calc ‖symmIntOpCLM hS.strip.lo_lt_hi.le Kdiff hKdiff_cont‖ ≤ M0 ^ 2 * (ε / (2 * Csc)) * (S.P.hi - S.P.lo) := hbd
        _ = (ε / 2) * (M0 ^ 2 * (S.P.hi - S.P.lo) / Csc) := by ring
        _ ≤ (ε / 2) * 1 := mul_le_mul_of_nonneg_left ((div_le_one hCsc).2 (by dsimp [Csc]; linarith)) (by positivity)
        _ < ε := by linarith
    -- Pass to the limit in `⟪vtk k, opGevDerivK hS (κn (φ k)) (vtk k)⟫ < 1 / (φ k + 1)`
    have hform_lt : ∀ k, ⟪vtk k, opGevDerivK hS (κn (φ k)) (vtk k)⟫ < 1 / ((k : ℝ) + 1) := by
      intro k
      have hsc_sq : ⟪uVec hS, vn (φ k)⟫ ^ 2 = (‖wk k‖⁻¹) ^ 2 := by
        have h1 := congrArg norm (hvn_eq k)
        rw [hvn1 (φ k), norm_smul, Real.norm_eq_abs] at h1
        have hw0 : ‖wk k‖ ≠ 0 := by linarith [hwk_ge1 k]
        have h2 : |⟪uVec hS, vn (φ k)⟫| = ‖wk k‖⁻¹ := eq_inv_of_mul_eq_one_left h1.symm
        rw [← sq_abs, h2]
      have heq_f : ⟪vtk k, opGevDerivK hS (κn (φ k)) (vtk k)⟫ =
          ⟪vn (φ k), opGevDerivK hS (κn (φ k)) (vn (φ k))⟫ := by
        rw [hvn_eq k]; dsimp [vtk]
        simp only [map_smul, inner_smul_left, inner_smul_right, conj_trivial]
        have h1 : ‖wk k‖⁻¹ * (‖wk k‖⁻¹ * ⟪wk k, opGevDerivK hS (κn (φ k)) (wk k)⟫) =
            (‖wk k‖⁻¹) ^ 2 * ⟪wk k, opGevDerivK hS (κn (φ k)) (wk k)⟫ := by ring
        have h2 : ⟪uVec hS, vn (φ k)⟫ * (⟪uVec hS, vn (φ k)⟫ * ⟪wk k, opGevDerivK hS (κn (φ k)) (wk k)⟫) =
            ⟪uVec hS, vn (φ k)⟫ ^ 2 * ⟪wk k, opGevDerivK hS (κn (φ k)) (wk k)⟫ := by ring
        rw [h1, h2, hsc_sq]
      rw [heq_f]
      have hle_k : (k : ℝ) ≤ (φ k : ℝ) := Nat.cast_le.2 (hφ_mono.id_le k)
      exact lt_of_lt_of_le (hltn (φ k)) (one_div_le_one_div_of_le (by positivity) (by linarith))
    have hlim_form : Tendsto (fun k => ⟪vtk k, opGevDerivK hS (κn (φ k)) (vtk k)⟫) atTop
        (𝓝 ⟪vs, opGevDerivK hS κs vs⟫) :=
      hlim_vt.inner (tendsto_clm_apply hlim_Gev hlim_vt)
    have hlim_zero : ⟪vs, opGevDerivK hS κs vs⟫ ≤ 0 :=
      le_of_tendsto_of_tendsto hlim_form tendsto_one_div_add_atTop_nhds_zero_nat
        (Eventually.of_forall fun k => (hform_lt k).le)
    -- Contradiction via `opGevDerivK_strict_pos` + `Ms vs = 0`!
    have hφvs0 : (∫ y in Icc S.P.lo S.P.hi, (S.P.φ y * (vs : ℝ → ℝ) y) ^ 2) = 0 := by
      have hnn : 0 ≤ ∫ y in Icc S.P.lo S.P.hi, (S.P.φ y * (vs : ℝ → ℝ) y) ^ 2 :=
        integral_nonneg fun _ => sq_nonneg _
      by_contra hne
      have hpos := opGevDerivK_strict_pos hS hκs vs (lt_of_le_of_ne hnn (Ne.symm hne))
      linarith
    have hφvs_ae : (fun y => S.P.φ y * (vs : ℝ → ℝ) y) =ᵐ[volume.restrict (Icc S.P.lo S.P.hi)] 0 := by
      have hsq_int : IntegrableOn (fun y => (S.P.φ y * (vs : ℝ → ℝ) y) ^ 2) (Icc S.P.lo S.P.hi) volume := by
        obtain ⟨Mφ, hMφ⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc S.P.lo S.P.hi)
          hS.strip.φ_smooth.continuous.continuousOn
        refine (((L2Eplus_is_L2 vs).norm.const_mul (max Mφ 0)).mono'
          (hS.strip.φ_smooth.continuous.aestronglyMeasurable.mul (L2Eplus_is_L2 vs).aestronglyMeasurable) (by
            filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
            rw [Real.norm_eq_abs, Pi.mul_apply, abs_mul]
            exact mul_le_mul_of_nonneg_right
              ((show |S.P.φ y| ≤ Mφ by simpa [Real.norm_eq_abs] using hMφ y hy).trans (le_max_left _ _)) (abs_nonneg _))).integrable_sq
      have h0 := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hsq_int).1 hφvs0
      filter_upwards [h0] with y hy
      exact sq_eq_zero_iff.1 hy
    have hD_eq : ⟪vs, opDCLM hS hκs hBs vs⟫ = 2 * ∫ y in Icc S.P.lo S.P.hi, |S.UB Bs y| * (vs : ℝ → ℝ) y ^ 2 := by
      rw [opDCLM_inner]; unfold Shear.ip
      have hle := hS.strip.lo_lt_hi.le
      rw [intervalIntegral.integral_of_le hle, MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← MeasureTheory.integral_Icc_eq_integral_Ioo]
      congr 1; refine integral_congr_ae ?_
      filter_upwards [hφvs_ae] with y hy
      have hG0 : S.Gev κs (fun y' => S.P.φ y' * (vs : ℝ → ℝ) y') y = 0 := by
        unfold Shear.Gev
        rw [intervalIntegral.integral_of_le hle, MeasureTheory.integral_Ioc_eq_integral_Ioo,
          ← MeasureTheory.integral_Icc_eq_integral_Ioo]
        have h0 : (fun y' => (S.g κs (y - y') + S.g κs (y + y')) * (S.P.φ y' * (vs : ℝ → ℝ) y')) =ᵐ[volume.restrict (Icc S.P.lo S.P.hi)]
            fun _ => (0 : ℝ) := by
          filter_upwards [hφvs_ae] with y' hy'; simp [hy']
        rw [integral_congr_ae h0, integral_zero]
      unfold Shear.opD; rw [hG0, mul_zero, sub_zero]; ring
    have hU_cont : ContinuousOn (fun y => |S.UB Bs y|) (Icc S.P.lo S.P.hi) := by
      have hU_c : ContinuousOn S.U (Icc S.P.lo S.P.hi) := by
        rw [hS.hU]; exact (stripU_contDiff hS.strip).continuous.continuousOn
      exact (hU_c.add (continuousOn_const.mul continuousOn_id)).abs
    have hU_int : IntegrableOn (fun y => |S.UB Bs y| * (vs : ℝ → ℝ) y ^ 2) (Icc S.P.lo S.P.hi) volume := by
      obtain ⟨MU, hMU⟩ := isCompact_Icc.exists_bound_of_continuousOn hU_cont
      refine ((L2Eplus_is_L2 vs).integrable_sq.const_mul (max MU 0)).mono'
        ((hU_cont.aestronglyMeasurable measurableSet_Icc).mul (L2Eplus_is_L2 vs).integrable_sq.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ((vs : ℝ → ℝ) y))]
      exact mul_le_mul_of_nonneg_right
        ((show |(|S.UB Bs y|)| ≤ MU by simpa [Real.norm_eq_abs] using hMU y hy).trans (le_max_left _ _)) (sq_nonneg _)
    set c_min := min c S.P.lo
    have hD_lo : c_min * (1 + Bs) ≤ ⟪vs, opDCLM hS hκs hBs vs⟫ := by
      rw [hD_eq]
      have hn1 : 2 * ∫ y in Icc S.P.lo S.P.hi, (vs : ℝ → ℝ) y ^ 2 = 1 := by
        have h := L2Eplus_norm_sq_eq hS.strip.lo_lt_hi.le vs
        rw [hvs_n, one_pow, intervalIntegral.integral_of_le hS.strip.lo_lt_hi.le,
          MeasureTheory.integral_Ioc_eq_integral_Ioo, ← MeasureTheory.integral_Icc_eq_integral_Ioo] at h; exact h.symm
      calc c_min * (1 + Bs) = 2 * ∫ y in Icc S.P.lo S.P.hi, (c_min * (1 + Bs)) * (vs : ℝ → ℝ) y ^ 2 := by
            rw [integral_const_mul, ← mul_assoc, mul_comm (2 : ℝ), mul_assoc, hn1, mul_one]
        _ ≤ 2 * ∫ y in Icc S.P.lo S.P.hi, |S.UB Bs y| * (vs : ℝ → ℝ) y ^ 2 :=
            mul_le_mul_of_nonneg_left (setIntegral_mono_on ((L2Eplus_is_L2 vs).integrable_sq.const_mul _) hU_int
              measurableSet_Icc fun y hy => by
                refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
                have hUB_ge : c_min * (1 + Bs) ≤ S.UB Bs y := by
                  unfold Shear.UB
                  have h1 : c_min ≤ S.U y := (min_le_left _ _).trans (hS.U_lower y hy)
                  have h2 : c_min ≤ y := (min_le_right _ _).trans hy.1
                  nlinarith
                exact hUB_ge.trans (le_abs_self _)) (by norm_num : (0 : ℝ) ≤ 2)
    have hD_eq_Δ : ⟪vs, opDCLM hS hκs hBs vs⟫ = (1 + Bs) * Δs := by
      have h0 : ⟪vs, Ms vs⟫ = 0 := by rw [hMs_vs, inner_zero_right]
      change ⟪vs, (1 + Bs)⁻¹ • opDCLM hS hκs hBs vs - Δs • vs⟫ = 0 at h0
      rw [inner_sub_right, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq, hvs_n, one_pow, mul_one] at h0
      have h1Bs : 0 < 1 + Bs := by linarith
      have h2 : (1 + Bs)⁻¹ * ⟪vs, opDCLM hS hκs hBs vs⟫ = Δs := by linarith
      calc ⟪vs, opDCLM hS hκs hBs vs⟫ = (1 + Bs) * ((1 + Bs)⁻¹ * ⟪vs, opDCLM hS hκs hBs vs⟫) := by
            field_simp [h1Bs.ne']
        _ = (1 + Bs) * Δs := by rw [h2]
    have hδ₀_lt : δ₀ < c_min := by
      have hc_min : 0 < c_min := lt_min hS.c_pos hS.strip.lo_pos
      have hδ₀_le : δ₀ ≤ c_min / 4 := by
        dsimp [δ₀, deltaThresh, c_min]; rcases le_total c S.P.lo with h | h
        · rw [min_eq_left h]; exact min_le_left _ _
        · rw [min_eq_right h]; exact min_le_right _ _
      linarith
    have h1Bs : 0 < 1 + Bs := by linarith
    nlinarith [hΔs_m.2]
  obtain ⟨c_comp, hc_comp, hcomp_bd⟩ := hcomp_min
  refine ⟨min (3 * cr * S.P.lo / 8) (c_comp / 2), lt_min (by have := hS.strip.lo_pos; positivity) (by positivity),
    fun {κ B η dB} hκ hB hDel hη hdB hdB_lo v₀ hv1 heig => ?_⟩
  have h1B : 0 < 1 + B := by linarith
  have hY_lo : S.P.lo ≤ ⟪v₀, opMultY hS v₀⟫ := by
    have := (opMultY_form_bounds hS v₀).1; rwa [hv1, one_pow, mul_one] at this
  have hDel_le : S.Delta κ B ≤ S.P.lo / 4 := (abs_le.1 hDel).2.trans (min_le_right _ _)
  have hdiff_lo : (3 / 4 : ℝ) * S.P.lo ≤ ⟪v₀, opMultY hS v₀⟫ - S.Delta κ B := by linarith
  have hterm1_nn : 0 ≤ (dB / (1 + B)) * (⟪v₀, opMultY hS v₀⟫ - S.Delta κ B) :=
    mul_nonneg (div_nonneg hdB h1B.le) (by linarith [hS.strip.lo_pos])
  have hterm2_nn : 0 ≤ (η / (1 + B)) * ⟪v₀, opGevDerivK hS κ v₀⟫ :=
    mul_nonneg (div_nonneg hη h1B.le) (opGevDerivK_nonneg hS hκ v₀)
  rcases le_or_gt 1 B with hB1 | hB1
  · have hB_ratio : (1 / 2 : ℝ) ≤ B / (1 + B) := by rw [le_div_iff₀ h1B]; linarith
    have hdB_div : (cr / 2) * η ≤ dB / (1 + B) := by
      calc (cr / 2) * η = cr * η * (1 / 2) := by ring
        _ ≤ cr * η * (B / (1 + B)) := mul_le_mul_of_nonneg_left hB_ratio (by positivity)
        _ = (cr * η * B) / (1 + B) := by ring
        _ ≤ dB / (1 + B) := div_le_div_of_nonneg_right hdB_lo h1B.le
    calc min (3 * cr * S.P.lo / 8) (c_comp / 2) * η
        ≤ (3 * cr * S.P.lo / 8) * η := mul_le_mul_of_nonneg_right (min_le_left _ _) hη
      _ = ((cr / 2) * η) * ((3 / 4 : ℝ) * S.P.lo) := by ring
      _ ≤ (dB / (1 + B)) * (⟪v₀, opMultY hS v₀⟫ - S.Delta κ B) :=
          mul_le_mul hdB_div hdiff_lo (by linarith [hS.strip.lo_pos]) (div_nonneg hdB h1B.le)
      _ ≤ (dB / (1 + B)) * (⟪v₀, opMultY hS v₀⟫ - S.Delta κ B) + (η / (1 + B)) * ⟪v₀, opGevDerivK hS κ v₀⟫ := by linarith
  · have ⟨hκ_le, ⟨h1B_lo, _⟩, _⟩ := htrans hκ hB hDel
    have hell_le : ellRaw κ ≤ 2 / c₁ := by rw [le_div_iff₀ hc₁]; linarith
    have hlog_le : log (1 / κ) ≤ 2 / c₁ := by
      have : 1 + log (1 / κ) ≤ ellRaw κ := by unfold ellRaw; linarith [le_max_left (log (1 / κ)) 0]
      linarith
    have hκ_ge : κ_min ≤ κ := by
      have h1 : 1 / κ ≤ exp (2 / c₁) := by rw [← exp_log (by positivity : 0 < 1 / κ)]; exact exp_le_exp.2 hlog_le
      have h2 : (exp (2 / c₁))⁻¹ ≤ κ := by
        have := inv_anti₀ (by positivity : 0 < 1 / κ) h1; simpa using this
      dsimp [κ_min]; rwa [← exp_neg, show -(2 / c₁) = -2 / c₁ by ring] at h2
    have hG_ge := hcomp_bd hκ hB ⟨hκ_ge, hκ_le⟩ ⟨hB, hB1.le⟩ (abs_le.1 hDel) v₀ hv1 heig
    have hinv_ge : (1 / 2 : ℝ) ≤ (1 + B)⁻¹ := by
      rw [one_div]; exact inv_anti₀ h1B (by linarith)
    calc min (3 * cr * S.P.lo / 8) (c_comp / 2) * η
        ≤ (c_comp / 2) * η := mul_le_mul_of_nonneg_right (min_le_right _ _) hη
      _ = ((1 / 2 : ℝ) * η) * c_comp := by ring
      _ ≤ (η / (1 + B)) * ⟪v₀, opGevDerivK hS κ v₀⟫ := by
          rw [div_eq_mul_inv]
          exact mul_le_mul (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hinv_ge hη)
            hG_ge hc_comp.le (mul_nonneg hη (inv_nonneg.2 h1B.le))
      _ ≤ (dB / (1 + B)) * (⟪v₀, opMultY hS v₀⟫ - S.Delta κ B) + (η / (1 + B)) * ⟪v₀, opGevDerivK hS κ v₀⟫ := by linarith

end SQG.PassageAux
