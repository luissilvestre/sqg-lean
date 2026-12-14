/-
Bounds for the time integrals of the grouped terms of the periodization of `J∇g_t`, on the
period square: `∫_0^∞ (π t)^{-1/2} |J∇g_t(z + 2πn) + J∇g_t(z - 2πn)|/2 dt ≤ 25 |n|^{-3}`.
-/
import Sqg.Torus.Repr.Heat

open Real Set MeasureTheory

noncomputable section

namespace SQG.Repr

lemma abs_inv_cube_sub_le {m p q : ℝ} (hm : 0 < m) (hp : m ≤ p) (hq : m ≤ q) :
    |1 / p ^ 3 - 1 / q ^ 3| ≤ 3 * |q - p| / m ^ 4 := by
  have hp0 : 0 < p := lt_of_lt_of_le hm hp
  have hq0 : 0 < q := lt_of_lt_of_le hm hq
  have e : 1 / p ^ 3 - 1 / q ^ 3 =
      (q - p) * (1 / (p ^ 3 * q) + 1 / (p ^ 2 * q ^ 2) + 1 / (p * q ^ 3)) := by
    field_simp
    ring
  have h1 : 1 / (p ^ 3 * q) ≤ 1 / m ^ 4 :=
    one_div_le_one_div_of_le (by positivity) (by
      calc m ^ 4 = m ^ 3 * m := by ring
        _ ≤ p ^ 3 * q := by gcongr)
  have h2 : 1 / (p ^ 2 * q ^ 2) ≤ 1 / m ^ 4 :=
    one_div_le_one_div_of_le (by positivity) (by
      calc m ^ 4 = m ^ 2 * m ^ 2 := by ring
        _ ≤ p ^ 2 * q ^ 2 := by gcongr)
  have h3 : 1 / (p * q ^ 3) ≤ 1 / m ^ 4 :=
    one_div_le_one_div_of_le (by positivity) (by
      calc m ^ 4 = m * m ^ 3 := by ring
        _ ≤ p * q ^ 3 := by gcongr)
  rw [e, abs_mul, abs_of_nonneg (by positivity :
    (0 : ℝ) ≤ 1 / (p ^ 3 * q) + 1 / (p ^ 2 * q ^ 2) + 1 / (p * q ^ 3))]
  calc |q - p| * (1 / (p ^ 3 * q) + 1 / (p ^ 2 * q ^ 2) + 1 / (p * q ^ 3))
      ≤ |q - p| * (3 * (1 / m ^ 4)) := by
        gcongr
        linarith
    _ = 3 * |q - p| / m ^ 4 := by ring

lemma latticePt_neg (n : ℤ × ℤ) : latticePt (-n) = -latticePt n := by
  ext <;> simp [latticePt]

lemma norm_latticePt (n : ℤ × ℤ) : ‖latticePt n‖ = 2 * π * ‖n‖ := by
  have h2 : (0 : ℝ) ≤ 2 * π := by positivity
  simp only [latticePt, Prod.norm_def, norm_mul, Real.norm_of_nonneg h2, Int.norm_eq_abs,
    Real.norm_eq_abs]
  rw [mul_max_of_nonneg _ _ h2]

lemma one_le_norm_int_prod {n : ℤ × ℤ} (hn : n ≠ 0) : 1 ≤ ‖n‖ := by
  have h : n.1 ≠ 0 ∨ n.2 ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hn (Prod.ext hcon.1 hcon.2)
  rw [Prod.norm_def]
  rcases h with h | h
  · refine le_trans ?_ (le_max_left _ _)
    rw [Int.norm_eq_abs]
    exact_mod_cast Int.one_le_abs h
  · refine le_trans ?_ (le_max_right _ _)
    rw [Int.norm_eq_abs]
    exact_mod_cast Int.one_le_abs h

lemma norm_le_pi_of_mem_cell {z : ℝ × ℝ} (hz : z ∈ cell) : ‖z‖ ≤ π := by
  rw [Prod.norm_def]
  exact max_le (abs_le.mpr ⟨hz.1.1, hz.1.2⟩) (abs_le.mpr ⟨hz.2.1, hz.2.2⟩)

lemma neg_mem_cell {z : ℝ × ℝ} (hz : z ∈ cell) : -z ∈ cell := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hz
  exact ⟨⟨by simpa using neg_le_neg h2, by simpa using neg_le_neg h1⟩,
    ⟨by simpa using neg_le_neg h4, by simpa using neg_le_neg h3⟩⟩

lemma pi_mul_norm_le_sqrt_esq {z : ℝ × ℝ} (hz : z ∈ cell) {n : ℤ × ℤ} (hn : n ≠ 0) :
    π * ‖n‖ ≤ √(esq (z + latticePt n)) := by
  have hz1 : |z.1| ≤ π := abs_le.mpr ⟨hz.1.1, hz.1.2⟩
  have hz2 : |z.2| ≤ π := abs_le.mpr ⟨hz.2.1, hz.2.2⟩
  have hN1 : 1 ≤ ‖n‖ := one_le_norm_int_prod hn
  have key : ∀ (s : ℝ) (k : ℤ), |s| ≤ π → 1 ≤ |(k : ℝ)| → π * |(k : ℝ)| ≤ |s + 2 * π * k| := by
    intro s k hs hk
    have h1 : |2 * π * (k : ℝ)| ≤ |s + 2 * π * k| + |s| := by
      have := abs_sub (s + 2 * π * k) s
      simpa using this
    have h2 : |2 * π * (k : ℝ)| = 2 * π * |(k : ℝ)| := by
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * π)]
    nlinarith [pi_pos]
  rw [Prod.norm_def] at hN1 ⊢
  simp only [Int.norm_eq_abs] at hN1 ⊢
  rcases le_total |(n.1 : ℝ)| |(n.2 : ℝ)| with h | h
  · rw [max_eq_right h] at hN1 ⊢
    refine (key z.2 n.2 hz2 hN1).trans (Real.abs_le_sqrt ?_)
    simp only [esq, latticePt, Prod.fst_add, Prod.snd_add]
    nlinarith [sq_nonneg (z.1 + 2 * π * (n.1 : ℝ))]
  · rw [max_eq_left h] at hN1 ⊢
    refine (key z.1 n.1 hz1 hN1).trans (Real.abs_le_sqrt ?_)
    simp only [esq, latticePt, Prod.fst_add, Prod.snd_add]
    nlinarith [sq_nonneg (z.2 + 2 * π * (n.2 : ℝ))]

/-- The bound for the time integral of a grouped term, on the period square. -/
lemma heatTerm_bound {z : ℝ × ℝ} (hz : z ∈ cell) {n : ℤ × ℤ} (hn : n ≠ 0) :
    0 < esq (z + latticePt n) ∧ 0 < esq (z - latticePt n) ∧
    ‖z‖ * (Iprof (esq (z + latticePt n)) + Iprof (esq (z - latticePt n))) +
      ‖latticePt n‖ * |Iprof (esq (z + latticePt n)) - Iprof (esq (z - latticePt n))| ≤
        25 / ‖n‖ ^ 3 := by
  have hN1 : 1 ≤ ‖n‖ := one_le_norm_int_prod hn
  have hp : π * ‖n‖ ≤ √(esq (z + latticePt n)) := pi_mul_norm_le_sqrt_esq hz hn
  have hq : π * ‖n‖ ≤ √(esq (z - latticePt n)) := by
    have := pi_mul_norm_le_sqrt_esq hz (neg_ne_zero.mpr hn)
    rwa [norm_neg, latticePt_neg, ← sub_eq_add_neg] at this
  have hM : 0 < π * ‖n‖ := by positivity
  have ha : 0 < esq (z + latticePt n) := Real.sqrt_pos.mp (lt_of_lt_of_le hM hp)
  have hb : 0 < esq (z - latticePt n) := Real.sqrt_pos.mp (lt_of_lt_of_le hM hq)
  refine ⟨ha, hb, ?_⟩
  have hp2 : √(esq (z + latticePt n)) ^ 2 = esq (z + latticePt n) := Real.sq_sqrt ha.le
  have hq2 : √(esq (z - latticePt n)) ^ 2 = esq (z - latticePt n) := Real.sq_sqrt hb.le
  have hba : esq (z - latticePt n) - esq (z + latticePt n) =
      -(8 * π) * (z.1 * n.1 + z.2 * n.2) := by
    simp only [esq, latticePt, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub]
    ring
  have hz1 : |z.1| ≤ π := abs_le.mpr ⟨hz.1.1, hz.1.2⟩
  have hz2 : |z.2| ≤ π := abs_le.mpr ⟨hz.2.1, hz.2.2⟩
  have hn1 : |(n.1 : ℝ)| ≤ ‖n‖ := by
    rw [← Int.norm_eq_abs]; exact norm_fst_le n
  have hn2 : |(n.2 : ℝ)| ≤ ‖n‖ := by
    rw [← Int.norm_eq_abs]; exact norm_snd_le n
  have hdot : |z.1 * n.1 + z.2 * n.2| ≤ 2 * π * ‖n‖ := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have h1 : |z.1| * |(n.1 : ℝ)| ≤ π * ‖n‖ := mul_le_mul hz1 hn1 (abs_nonneg _) pi_pos.le
    have h2 : |z.2| * |(n.2 : ℝ)| ≤ π * ‖n‖ := mul_le_mul hz2 hn2 (abs_nonneg _) pi_pos.le
    linarith
  set p := √(esq (z + latticePt n)) with hpdef
  set q := √(esq (z - latticePt n)) with hqdef
  have hqp : |q - p| ≤ 8 * π := by
    have h1 : (q - p) * (q + p) = -(8 * π) * (z.1 * n.1 + z.2 * n.2) := by
      rw [← hba, ← hp2, ← hq2]; ring
    have h2 : |q - p| * (q + p) ≤ 8 * π * (2 * π * ‖n‖) := by
      have h3 : |q - p| * (q + p) = |(q - p) * (q + p)| := by
        rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ q + p)]
      rw [h3, h1, abs_mul, abs_neg, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 8 * π)]
      gcongr
    have h4 : |q - p| * (2 * π * ‖n‖) ≤ |q - p| * (q + p) :=
      mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
    exact le_of_mul_le_mul_right (h4.trans h2) (by positivity)
  have hp0 : 0 < p := lt_of_lt_of_le hM hp
  have hq0 : 0 < q := lt_of_lt_of_le hM hq
  have hIa : Iprof (esq (z + latticePt n)) ≤ 1 / (2 * π * (π * ‖n‖) ^ 3) := by
    unfold Iprof
    exact one_div_le_one_div_of_le (by positivity) (by gcongr)
  have hIb : Iprof (esq (z - latticePt n)) ≤ 1 / (2 * π * (π * ‖n‖) ^ 3) := by
    unfold Iprof
    exact one_div_le_one_div_of_le (by positivity) (by gcongr)
  have hdiff : |Iprof (esq (z + latticePt n)) - Iprof (esq (z - latticePt n))| ≤
      12 / (π * ‖n‖) ^ 4 := by
    have e : Iprof (esq (z + latticePt n)) - Iprof (esq (z - latticePt n)) =
        1 / (2 * π) * (1 / p ^ 3 - 1 / q ^ 3) := by
      unfold Iprof
      rw [← hpdef, ← hqdef]
      field_simp
    rw [e, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (2 * π))]
    calc 1 / (2 * π) * |1 / p ^ 3 - 1 / q ^ 3|
        ≤ 1 / (2 * π) * (3 * (8 * π) / (π * ‖n‖) ^ 4) := by
          gcongr
          exact (abs_inv_cube_sub_le hM hp hq).trans (by gcongr)
      _ = 12 / (π * ‖n‖) ^ 4 := by
          field_simp
          ring
  have hzn : ‖z‖ ≤ π := norm_le_pi_of_mem_cell hz
  rw [norm_latticePt]
  have hN0 : 0 < ‖n‖ := by linarith
  calc ‖z‖ * (Iprof (esq (z + latticePt n)) + Iprof (esq (z - latticePt n))) +
        2 * π * ‖n‖ * |Iprof (esq (z + latticePt n)) - Iprof (esq (z - latticePt n))|
      ≤ π * (1 / (2 * π * (π * ‖n‖) ^ 3) + 1 / (2 * π * (π * ‖n‖) ^ 3)) +
        2 * π * ‖n‖ * (12 / (π * ‖n‖) ^ 4) := by
        have h0 : 0 ≤ Iprof (esq (z + latticePt n)) + Iprof (esq (z - latticePt n)) := by
          unfold Iprof; positivity
        gcongr
    _ = 25 / (π * ‖n‖) ^ 3 := by
        field_simp
        ring
    _ ≤ 25 / ‖n‖ ^ 3 := by
        apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
        have : ‖n‖ ≤ π * ‖n‖ := by nlinarith [pi_gt_three]
        gcongr

/-- `|n|^{-3}` is summable over `ℤ²`. -/
lemma summable_inv_norm_cube : Summable fun n : ℤ × ℤ => 25 / ‖n‖ ^ 3 := by
  have h := EisensteinSeries.summable_one_div_norm_rpow (k := 3) (by norm_num)
  rw [← (finTwoArrowEquiv ℤ).symm.summable_iff] at h
  refine (h.mul_left 25).congr fun n => ?_
  have e : ‖(finTwoArrowEquiv ℤ).symm n‖ = ‖n‖ := by
    rw [EisensteinSeries.norm_eq_max_natAbs, Prod.norm_def]
    simp [Int.norm_eq_abs, Nat.cast_natAbs]
  simp only [Function.comp_apply, e]
  rw [Real.rpow_neg (norm_nonneg _), div_eq_mul_inv]
  norm_cast

end SQG.Repr
