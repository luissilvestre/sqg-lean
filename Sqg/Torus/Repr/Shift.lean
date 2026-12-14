/-
Integrals of periodic functions over period squares, and the integrability of `1/|z|` on
the period square.
-/
import Sqg.Torus.Repr.Defs

open Real Set MeasureTheory

noncomputable section

namespace SQG.Repr

lemma measurableSet_cell : MeasurableSet cell := measurableSet_Icc.prod measurableSet_Icc

/-- The integral over the period square `cell` as an iterated interval integral. -/
lemma setIntegral_cell_eq_iterated {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ × ℝ → E} (h : IntegrableOn F cell) :
    ∫ z in cell, F z = ∫ x in (-π)..π, ∫ y in (-π)..π, F (x, y) := by
  have hπ : -π ≤ π := by linarith [pi_pos]
  simp_rw [intervalIntegral.integral_of_le hπ, ← integral_Icc_eq_integral_Ioc]
  rw [cell, Measure.volume_eq_prod, setIntegral_prod]
  exact h

/-- The integral of a periodic function over a period does not depend on the period. -/
lemma intervalIntegral_shift_period {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → E} (hg : Function.Periodic g (2 * π)) (d : ℝ) :
    ∫ x in (-π)..π, g (d + x) = ∫ x in (-π)..π, g x := by
  rw [intervalIntegral.integral_comp_add_left]
  have := hg.intervalIntegral_add_eq (d + -π) (-π)
  rw [show d + -π + 2 * π = d + π by ring, show -π + 2 * π = π by ring] at this
  exact this

lemma intervalIntegral_centered_period {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → E} (hg : Function.Periodic g (2 * π)) :
    ∫ x in (-π)..π, g x = ∫ x in (0 : ℝ)..(2 * π), g x := by
  have := hg.intervalIntegral_add_eq (-π) 0
  rw [show -π + 2 * π = π by ring, zero_add] at this
  exact this

/-- Iterated integrals over a period of a periodic function are translation invariant. -/
lemma iterated_cell_shift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ × ℝ → E} (hF : Periodic2 F) (a : ℝ × ℝ) :
    ∫ x in (-π)..π, ∫ y in (-π)..π, F (a.1 + x, a.2 + y) =
      ∫ x in (-π)..π, ∫ y in (-π)..π, F (x, y) := by
  have h1 : ∀ x, ∫ y in (-π)..π, F (a.1 + x, a.2 + y) = ∫ y in (-π)..π, F (a.1 + x, y) :=
    fun x => intervalIntegral_shift_period (g := fun y => F (a.1 + x, y))
      (fun y => (hF _ y).2) a.2
  simp_rw [h1]
  exact intervalIntegral_shift_period (g := fun x => ∫ y in (-π)..π, F (x, y))
    (fun x => by simp only [(hF x _).1]) a.1

/-- For a continuous periodic function, the integrals over the period squares `cell` and `Q`
coincide. -/
theorem setIntegral_cell_eq_Q {h : ℝ × ℝ → ℂ} (hc : Continuous h) (hp : Periodic2 h) :
    ∫ z in cell, h z = ∫ z in Q, h z := by
  have hcell : IsCompact cell := isCompact_Icc.prod isCompact_Icc
  rw [setIntegral_cell_eq_iterated (hc.continuousOn.integrableOn_compact hcell),
    ← iterated_eq_setIntegral hc]
  have h1 : ∀ x, ∫ y in (-π)..π, h (x, y) = ∫ y in (0 : ℝ)..(2 * π), h (x, y) :=
    fun x => intervalIntegral_centered_period (g := fun y => h (x, y)) (fun y => (hp x y).2)
  simp_rw [h1]
  exact intervalIntegral_centered_period (g := fun x => ∫ y in (0 : ℝ)..(2 * π), h (x, y))
    (fun x => by simp only [(hp x _).1])

/-- A periodic function is invariant under the translations of the lattice of periods. -/
lemma periodic2_add_latticePt {E : Type*} {F : ℝ × ℝ → E} (hF : Periodic2 F) (y : ℝ × ℝ)
    (m : ℤ × ℤ) : F (y + latticePt m) = F y := by
  have h1 : Function.Periodic (fun s => F (s, y.2 + 2 * π * m.2)) (2 * π) := fun s => (hF s _).1
  have h2 : Function.Periodic (fun s => F (y.1, s)) (2 * π) := fun s => (hF _ s).2
  have e1 : F (y.1 + m.1 * (2 * π), y.2 + 2 * π * m.2) = F (y.1, y.2 + 2 * π * m.2) :=
    (h1.int_mul m.1) y.1
  have e2 : F (y.1, y.2 + m.2 * (2 * π)) = F (y.1, y.2) := (h2.int_mul m.2) y.2
  have e : y + latticePt m = (y.1 + m.1 * (2 * π), y.2 + 2 * π * m.2) := by
    ext
    · simp [latticePt]; ring
    · simp [latticePt]
  rw [e, e1, show y.2 + 2 * π * (m.2 : ℝ) = y.2 + m.2 * (2 * π) by ring, e2]

/-- The integral of a periodic function over a translate of the period square: if
`z ↦ F (a + z)` is integrable on `cell`, then so is `F`, with the same integral. -/
theorem integral_cell_shift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ × ℝ → E} (hF : Periodic2 F) (a : ℝ × ℝ)
    (h : IntegrableOn (fun z => F (a + z)) cell) :
    IntegrableOn F cell ∧ ∫ y in cell, F y = ∫ z in cell, F (a + z) := by
  -- integrability on the translates of the cell
  have hS : ∀ m : ℤ × ℤ, IntegrableOn F {y | -a + (y + latticePt m) ∈ cell} := by
    intro m
    have hmeas : MeasurableSet {y : ℝ × ℝ | -a + (y + latticePt m) ∈ cell} :=
      measurableSet_cell.preimage (by fun_prop)
    rw [← integrable_indicator_iff hmeas]
    have h0 := (((integrable_indicator_iff measurableSet_cell).mpr h).comp_add_left
      (-a)).comp_add_right (latticePt m)
    refine h0.congr (Filter.Eventually.of_forall fun y => ?_)
    beta_reduce
    by_cases hy : -a + (y + latticePt m) ∈ cell
    · have hy' : y ∈ {y : ℝ × ℝ | -a + (y + latticePt m) ∈ cell} := hy
      rw [indicator_of_mem hy, indicator_of_mem hy', add_neg_cancel_left, periodic2_add_latticePt hF]
    · have hy' : y ∉ {y : ℝ × ℝ | -a + (y + latticePt m) ∈ cell} := hy
      rw [indicator_of_notMem hy, indicator_of_notMem hy']
  -- the cell is covered by finitely many translates
  obtain ⟨M, hM⟩ : ∃ M : ℤ, ∀ r : ℝ, (|r| ≤ |a.1| / (2 * π) + 1 ∨ |r| ≤ |a.2| / (2 * π) + 1) →
      |r| ≤ M := by
    refine ⟨⌈|a.1| / (2 * π) + 1⌉ + ⌈|a.2| / (2 * π) + 1⌉, fun r hr => ?_⟩
    have h1 := Int.le_ceil (|a.1| / (2 * π) + 1)
    have h2 := Int.le_ceil (|a.2| / (2 * π) + 1)
    have p1 : (0 : ℝ) ≤ |a.1| / (2 * π) + 1 := by positivity
    have p2 : (0 : ℝ) ≤ |a.2| / (2 * π) + 1 := by positivity
    push_cast
    rcases hr with hr | hr <;> linarith
  have hround : ∀ c s : ℝ, |s| ≤ π →
      |((round ((c - s) / (2 * π)) : ℤ) : ℝ)| ≤ |c| / (2 * π) + 1 ∧
        -c + (s + 2 * π * (round ((c - s) / (2 * π)) : ℤ)) ∈ Icc (-π) π := by
    intro c s hs
    set r := (c - s) / (2 * π) with hr
    have h1 := abs_sub_round r
    have hpos : (0 : ℝ) < 2 * π := by positivity
    have h2 : c - s = 2 * π * r := by rw [hr]; field_simp
    have h3 := abs_le.mp h1
    constructor
    · have h4 : |r| ≤ |c| / (2 * π) + 1 / 2 := by
        rw [hr, abs_div, abs_of_pos hpos, div_add' _ _ _ hpos.ne', div_le_div_iff_of_pos_right hpos]
        have := abs_sub c s
        linarith
      have h5 : |((round r : ℤ) : ℝ)| ≤ |r| + 1 / 2 := by
        have := abs_sub_abs_le_abs_sub ((round r : ℤ) : ℝ) r
        rw [abs_sub_comm] at this
        linarith
      linarith
    · constructor <;> nlinarith [h3.1, h3.2]
  have hcover : cell ⊆ ⋃ m ∈ (Finset.Icc (-M) M ×ˢ Finset.Icc (-M) M : Finset (ℤ × ℤ)),
      {y | -a + (y + latticePt m) ∈ cell} := by
    intro y hy
    obtain ⟨hy1, hy2⟩ := hy
    obtain ⟨b1, c1⟩ := hround a.1 y.1 (abs_le.mpr hy1)
    obtain ⟨b2, c2⟩ := hround a.2 y.2 (abs_le.mpr hy2)
    have d1 := hM _ (Or.inl b1)
    have d2 := hM _ (Or.inr b2)
    refine mem_iUnion₂.mpr ⟨(round ((a.1 - y.1) / (2 * π)), round ((a.2 - y.2) / (2 * π))),
      ?_, ?_⟩
    · rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
      have e1 := abs_le.mp d1
      have e2 := abs_le.mp d2
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
      · exact_mod_cast e1.1
      · exact_mod_cast e1.2
      · exact_mod_cast e2.1
      · exact_mod_cast e2.2
    · exact ⟨by simpa [latticePt] using c1, by simpa [latticePt] using c2⟩
  have hint : IntegrableOn F cell :=
    (integrableOn_finset_iUnion.mpr fun m _ => hS m).mono_set hcover
  refine ⟨hint, ?_⟩
  rw [setIntegral_cell_eq_iterated hint, setIntegral_cell_eq_iterated h]
  exact (iterated_cell_shift hF a).symm

/-- `|s|^{-1/2}` is integrable on `[-π, π]`. -/
lemma integrableOn_abs_rpow_neg_half :
    IntegrableOn (fun s : ℝ => |s| ^ (-(1 / 2) : ℝ)) (Icc (-π) π) := by
  have hπ : (0 : ℝ) ≤ π := pi_pos.le
  have h0 : IntervalIntegrable (fun x : ℝ => x ^ (-(1 / 2) : ℝ)) volume 0 π :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have h1 : IntervalIntegrable (fun s : ℝ => |s| ^ (-(1 / 2) : ℝ)) volume 0 π := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hπ] at h0 ⊢
    exact h0.congr_fun (fun s hs => by simp only [abs_of_pos hs.1]) measurableSet_Ioc
  have h2 : IntervalIntegrable (fun s : ℝ => |s| ^ (-(1 / 2) : ℝ)) volume (-π) 0 := by
    have := (IntervalIntegrable.iff_comp_neg (f := fun s : ℝ => |s| ^ (-(1 / 2) : ℝ))
      (a := 0) (b := π)).mp h1
    simp only [abs_neg, neg_zero] at this
    exact this.symm
  have h3 := h2.trans h1
  exact (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).mp h3

/-- `1/|z|` is integrable on the period square (`‖z‖` is the maximum norm of `ℝ × ℝ`). -/
theorem integrableOn_inv_norm_cell : IntegrableOn (fun z : ℝ × ℝ => ‖z‖⁻¹) cell := by
  have hprod : Integrable (fun z : ℝ × ℝ => |z.1| ^ (-(1 / 2) : ℝ) * |z.2| ^ (-(1 / 2) : ℝ))
      (volume.restrict cell) := by
    have := Integrable.mul_prod integrableOn_abs_rpow_neg_half integrableOn_abs_rpow_neg_half
    rwa [Measure.prod_restrict] at this
  have hnull1 : ∀ᵐ z : ℝ × ℝ, z.1 ≠ 0 := by
    have h := (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure ℝ))
      (ν := (volume : Measure ℝ))).preimage_null (measure_singleton (0 : ℝ))
    exact measure_eq_zero_iff_ae_notMem.mp h
  have hnull2 : ∀ᵐ z : ℝ × ℝ, z.2 ≠ 0 := by
    have h := (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure ℝ))
      (ν := (volume : Measure ℝ))).preimage_null (measure_singleton (0 : ℝ))
    exact measure_eq_zero_iff_ae_notMem.mp h
  refine hprod.mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_of_ae hnull1, ae_restrict_of_ae hnull2] with z hz1 hz2
  have p1 : 0 < |z.1| := abs_pos.mpr hz1
  have p2 : 0 < |z.2| := abs_pos.mpr hz2
  have hn : 0 < ‖z‖ := lt_of_lt_of_le p1 (norm_fst_le z)
  rw [norm_inv, norm_norm]
  have e : ‖z‖⁻¹ = ‖z‖ ^ (-(1 / 2) : ℝ) * ‖z‖ ^ (-(1 / 2) : ℝ) := by
    rw [← rpow_add hn, show (-(1 / 2) : ℝ) + -(1 / 2) = -1 by norm_num, rpow_neg_one]
  rw [e]
  exact mul_le_mul
    (rpow_le_rpow_of_nonpos p1 (norm_fst_le z) (by norm_num))
    (rpow_le_rpow_of_nonpos p2 (norm_snd_le z) (by norm_num))
    (by positivity) (by positivity)

end SQG.Repr
