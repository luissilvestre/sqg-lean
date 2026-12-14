/-
Change of variables for `Level.chart`, lower bound for `Level.Bstar`, Cauchy–Schwarz on
bounded measurable sets, and the proof of `mass_step` (`sqg.tex` lines 970–975).
-/
import Sqg.Choice.ParamsFrame

open Real Set Filter Topology MeasureTheory
open scoped ContDiff

noncomputable section

namespace SQG

namespace ChoiceAux

/-! ### Orthogonal frame and `chart` linear map -/

lemma mulP_linear (A : Mat2) :
    ∃ L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ), ∀ p, L p = mulP A p := by
  let f : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
    { toFun := mulP A
      map_add' := fun p q => by ext <;> simp [mulP] <;> ring
      map_smul' := fun c p => by ext <;> simp [mulP] <;> ring }
  exact ⟨f.toContinuousLinearMap, fun _ => rfl⟩

/-- The chart `p ↦ δ O p` as a continuous linear map on `ℝ × ℝ`. -/
def chartCLM (lv : Level) (F : ℝ → Mat2) (t : ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  let L : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
    { toFun := lv.chart F t
      map_add' := fun p q => by ext <;> simp [Level.chart, mulP] <;> ring
      map_smul' := fun c p => by ext <;> simp [Level.chart, mulP] <;> ring }
  L.toContinuousLinearMap

lemma chartCLM_apply (lv : Level) (F : ℝ → Mat2) (t : ℝ) (p : ℝ × ℝ) :
    chartCLM lv F t p = lv.chart F t p := rfl

lemma elen_mulP_O {F : ℝ → Mat2} {t : ℝ} (hpos : 0 < F t 0 0 ^ 2 + F t 1 0 ^ 2) (p : ℝ × ℝ) :
    elen (mulP (Frame.O F t) p) = elen p := by
  have he := Frame.e_sq hpos
  unfold elen mulP Frame.O
  congr 1
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  linear_combination (p.1 ^ 2 + p.2 ^ 2) * he

lemma elen_chart {lv : Level} {F : ℝ → Mat2} {t : ℝ} (hpos : 0 < F t 0 0 ^ 2 + F t 1 0 ^ 2)
    (hδ : 0 ≤ lv.delta F t) (p : ℝ × ℝ) :
    elen (lv.chart F t p) = lv.delta F t * elen p := by
  have h1 : elen (lv.chart F t p) = lv.delta F t * elen (mulP (Frame.O F t) p) := by
    unfold Level.chart elen
    rw [show (lv.delta F t • mulP (Frame.O F t) p).1 ^ 2 + (lv.delta F t • mulP (Frame.O F t) p).2 ^ 2 =
        lv.delta F t ^ 2 * (mulP (Frame.O F t) p).1 ^ 2 + lv.delta F t ^ 2 * (mulP (Frame.O F t) p).2 ^ 2
        by simp [mul_pow],
      ← mul_add, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hδ]
  rw [h1, elen_mulP_O hpos]

lemma chart_chartInv {lv : Level} {F : ℝ → Mat2} {t : ℝ} (hpos : 0 < F t 0 0 ^ 2 + F t 1 0 ^ 2)
    (hδ : lv.delta F t ≠ 0) (z : ℝ × ℝ) :
    lv.chart F t (lv.chartInv F t z) = z := by
  have he := Frame.e_sq hpos
  ext
  · simp only [Level.chart, Level.chartInv, mulP, Frame.O, Matrix.transpose_apply,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have h1 : lv.delta F t * ((lv.delta F t)⁻¹ * z.1) = z.1 := by field_simp
    have h2 : lv.delta F t * ((lv.delta F t)⁻¹ * z.2) = z.2 := by field_simp
    calc lv.delta F t * (Frame.e F t 0 * ((lv.delta F t)⁻¹ * (Frame.e F t 0 * z.1 + Frame.e F t 1 * z.2)) +
          -Frame.e F t 1 * ((lv.delta F t)⁻¹ * (-Frame.e F t 1 * z.1 + Frame.e F t 0 * z.2)))
        = (Frame.e F t 0 ^ 2 + Frame.e F t 1 ^ 2) * (lv.delta F t * ((lv.delta F t)⁻¹ * z.1)) := by ring
      _ = z.1 := by rw [he, h1, one_mul]
  · simp only [Level.chart, Level.chartInv, mulP, Frame.O, Matrix.transpose_apply,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have h2 : lv.delta F t * ((lv.delta F t)⁻¹ * z.2) = z.2 := by field_simp
    calc lv.delta F t * (Frame.e F t 1 * ((lv.delta F t)⁻¹ * (Frame.e F t 0 * z.1 + Frame.e F t 1 * z.2)) +
          Frame.e F t 0 * ((lv.delta F t)⁻¹ * (-Frame.e F t 1 * z.1 + Frame.e F t 0 * z.2)))
        = (Frame.e F t 0 ^ 2 + Frame.e F t 1 ^ 2) * (lv.delta F t * ((lv.delta F t)⁻¹ * z.2)) := by ring
      _ = z.2 := by rw [he, h2, one_mul]

lemma chartInv_chart {lv : Level} {F : ℝ → Mat2} {t : ℝ} (hpos : 0 < F t 0 0 ^ 2 + F t 1 0 ^ 2)
    (hδ : lv.delta F t ≠ 0) (p : ℝ × ℝ) :
    lv.chartInv F t (lv.chart F t p) = p := by
  have he := Frame.e_sq hpos
  ext
  · simp only [Level.chart, Level.chartInv, mulP, Frame.O, Matrix.transpose_apply,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have h1 : (lv.delta F t)⁻¹ * (lv.delta F t * p.1) = p.1 := by field_simp
    calc (lv.delta F t)⁻¹ * (Frame.e F t 0 * (lv.delta F t * (Frame.e F t 0 * p.1 + -Frame.e F t 1 * p.2)) +
          Frame.e F t 1 * (lv.delta F t * (Frame.e F t 1 * p.1 + Frame.e F t 0 * p.2)))
        = (Frame.e F t 0 ^ 2 + Frame.e F t 1 ^ 2) * ((lv.delta F t)⁻¹ * (lv.delta F t * p.1)) := by ring
      _ = p.1 := by rw [he, h1, one_mul]
  · simp only [Level.chart, Level.chartInv, mulP, Frame.O, Matrix.transpose_apply,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have h2 : (lv.delta F t)⁻¹ * (lv.delta F t * p.2) = p.2 := by field_simp
    calc (lv.delta F t)⁻¹ * (-Frame.e F t 1 * (lv.delta F t * (Frame.e F t 0 * p.1 + -Frame.e F t 1 * p.2)) +
          Frame.e F t 0 * (lv.delta F t * (Frame.e F t 1 * p.1 + Frame.e F t 0 * p.2)))
        = (Frame.e F t 0 ^ 2 + Frame.e F t 1 ^ 2) * ((lv.delta F t)⁻¹ * (lv.delta F t * p.2)) := by ring
      _ = p.2 := by rw [he, h2, one_mul]

lemma chart_injective {lv : Level} {F : ℝ → Mat2} {t : ℝ} (hpos : 0 < F t 0 0 ^ 2 + F t 1 0 ^ 2)
    (hδ : lv.delta F t ≠ 0) : Function.Injective (lv.chart F t) :=
  Function.LeftInverse.injective (chartInv_chart hpos hδ)

lemma det_chartCLM {lv : Level} {F : ℝ → Mat2} {t : ℝ} (hpos : 0 < F t 0 0 ^ 2 + F t 1 0 ^ 2) :
    (chartCLM lv F t).det = lv.delta F t ^ 2 := by
  have he := Frame.e_sq hpos
  let b : Module.Basis (Fin 2) ℝ (ℝ × ℝ) :=
    (Module.Basis.ofEquivFun (LinearEquiv.finTwoArrow ℝ ℝ).symm)
  -- Easier: use `LinearMap.det_eq_det_toMatrix_of_finset` via `b = Basis.prod (Basis.singleton Unit ℝ) ...`
  let e : (ℝ × ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ) := (LinearEquiv.finTwoArrow ℝ ℝ).symm
  let b' : Module.Basis (Fin 2) ℝ (ℝ × ℝ) := Module.Basis.ofEquivFun e
  have hb0 : b' 0 = (1, 0) := by
    apply e.injective
    ext i; fin_cases i <;> simp [b', e]
  have hb1 : b' 1 = (0, 1) := by
    apply e.injective
    ext i; fin_cases i <;> simp [b', e]
  change LinearMap.det (chartCLM lv F t).toLinearMap = _
  rw [← LinearMap.det_toMatrix b', Matrix.det_fin_two]
  have hrep : ∀ i j : Fin 2, LinearMap.toMatrix b' b' (chartCLM lv F t).toLinearMap i j =
      b'.repr (lv.chart F t (b' j)) i := fun i j => LinearMap.toMatrix_apply b' b' _ i j
  simp only [hrep, hb0, hb1]
  have hrepr : ∀ z : ℝ × ℝ, b'.repr z 0 = z.1 ∧ b'.repr z 1 = z.2 := fun z => ⟨rfl, rfl⟩
  rw [(hrepr _).1, (hrepr _).2, (hrepr _).1, (hrepr _).2]
  simp only [Level.chart, mulP, Frame.O, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  linear_combination (lv.delta F t ^ 2) * he

lemma integral_chart_image {lv : Level} {F : ℝ → Mat2} {t : ℝ}
    (hpos : 0 < F t 0 0 ^ 2 + F t 1 0 ^ 2) (hδ : 0 < lv.delta F t)
    {s : Set (ℝ × ℝ)} (hs : MeasurableSet s) (g : ℝ × ℝ → ℝ) :
    ∫ z in lv.chart F t '' s, g z = lv.delta F t ^ 2 * ∫ p in s, g (lv.chart F t p) := by
  have h := MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul (μ := volume) hs
    (f := lv.chart F t) (f' := fun _ => chartCLM lv F t)
    (fun p _ => (chartCLM lv F t).hasFDerivAt.hasFDerivWithinAt)
    (chart_injective hpos hδ.ne').injOn g
  rw [h, det_chartCLM hpos, abs_of_nonneg (sq_nonneg _)]
  simp only [smul_eq_mul, integral_const_mul]

lemma disk_eq_chart_image {lv : Level} {F : ℝ → Mat2} {t : ℝ}
    (hpos : 0 < F t 0 0 ^ 2 + F t 1 0 ^ 2) (hδ : 0 < lv.delta F t) (r : ℝ) :
    disk (r * lv.delta F t) = lv.chart F t '' disk r := by
  ext z
  constructor
  · intro hz
    refine ⟨lv.chartInv F t z, ?_, chart_chartInv hpos hδ.ne' z⟩
    change elen (lv.chartInv F t z) < r
    have h1 : lv.delta F t * elen (lv.chartInv F t z) = elen z := by
      rw [← elen_chart hpos hδ.le, chart_chartInv hpos hδ.ne' z]
    have hz' : elen z < r * lv.delta F t := hz
    nlinarith
  · rintro ⟨p, hp, rfl⟩
    change elen (lv.chart F t p) < r * lv.delta F t
    rw [elen_chart hpos hδ.le]
    have hp' : elen p < r := hp
    nlinarith

lemma measurableSet_disk (r : ℝ) : MeasurableSet (disk r) :=
  (isOpen_lt continuous_elen continuous_const).measurableSet

/-! ### Lower bound for `Level.Bstar` -/

lemma g_ratio_of_bound {M F : ℝ → Mat2} {T B : ℝ} (_hB : 0 ≤ B)
    (hF : IsLinearFlow M T F) (htr : ∀ t ∈ Icc 0 T, (M t).trace = 0)
    (hMb : ∀ t ∈ Icc 0 T, frob (M t) ≤ B) {t u : ℝ} (ht : t ∈ Icc 0 T) (hu : u ∈ Icc 0 T)
    (htu : t ≤ u) :
    exp (-B * (u - t)) ≤ Frame.g F t / Frame.g F u := by
  have hgpos : ∀ s ∈ Icc 0 T, 0 < Frame.g F s := fun s hs => hF.g_pos htr hs
  have hlog_der : ∀ s ∈ Icc 0 T,
      HasDerivWithinAt (fun r => log (Frame.g F r) - B * r) (Frame.chi M F s - B) (Icc 0 T) s := by
    intro s hs
    have h1 := (hF.g_hasDeriv htr hs).log (hgpos s hs).ne'
    have h2 : Frame.chi M F s * Frame.g F s / Frame.g F s = Frame.chi M F s :=
      mul_div_cancel_right₀ _ (hgpos s hs).ne'
    rw [h2] at h1
    have h3 : HasDerivWithinAt (fun r => B * r) B (Icc 0 T) s := by
      simpa using (hasDerivWithinAt_id s (Icc 0 T)).const_mul B
    exact h1.sub h3
  have hanti : AntitoneOn (fun r => log (Frame.g F r) - B * r) (Icc 0 T) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 T) ?_ ?_ ?_
    · exact fun s hs => (hlog_der s hs).continuousWithinAt
    · intro s hs
      have hs' : s ∈ Icc 0 T := interior_subset hs
      exact ((hlog_der s hs').hasDerivAt
        (mem_nhds_iff.2 ⟨interior (Icc 0 T), interior_subset, isOpen_interior, hs⟩)).differentiableAt.differentiableWithinAt
    · intro s hs
      have hs' : s ∈ Icc 0 T := interior_subset hs
      have hd := (hlog_der s hs').hasDerivAt
        (mem_nhds_iff.2 ⟨interior (Icc 0 T), interior_subset, isOpen_interior, hs⟩)
      rw [hd.deriv]
      have hchi := (Frame.abs_chi_le M (hF.pos htr hs')).trans (hMb s hs')
      linarith [(abs_le.1 hchi).2]
  have hle : log (Frame.g F u) - B * u ≤ log (Frame.g F t) - B * t := hanti ht hu htu
  have hlog_rat : -B * (u - t) ≤ log (Frame.g F t / Frame.g F u) := by
    rw [log_div (hgpos t ht).ne' (hgpos u hu).ne']
    linarith
  exact (exp_le_exp.2 hlog_rat).trans_eq (exp_log (div_pos (hgpos t ht) (hgpos u hu)))

lemma Bstar_ge_quarter (K : OldConsts) (τ : ℝ) :
    ∃ L₀ : ℝ, ∀ L1 ≥ L₀, ∀ j ≥ 2, ∀ (M F : ℝ → Mat2) (b0 : ℝ → ℝ),
      OldHyp K τ (level L1 j) M F b0 →
      ∀ t ∈ Icc 0 (Params.T L1), (1 / 4 : ℝ) ≤ (level L1 j).Bstar F t := by
  have hKCpos : 0 < K.C := lt_of_lt_of_le K.c_pos K.c_le_C
  -- Need `Q^{97} ≥ 4 * K.C` (i.e. `Q ≥ max 1 (4 * K.C)`)
  refine ⟨max 2 (exp (√(max (log (4 * K.C)) 0) + 1)), fun L1 hL1 j hj M F b0 ho t ht => ?_⟩
  have h2 : 2 ≤ L1 := le_trans (le_max_left _ _) hL1
  have h1 : 1 ≤ L1 := by linarith
  have hTpos : 0 < Params.T L1 := by unfold Params.T; positivity
  have hTmem : Params.T L1 ∈ Icc 0 (Params.T L1) := right_mem_Icc.2 hTpos.le
  set lv := level L1 j
  have hHppos : 0 < lv.Hp := ParamsAux.H_pos L1 (j - 1)
  have hBpos : 0 < K.C * lv.Hp := mul_pos hKCpos hHppos
  have hQ1 : 1 ≤ lv.Q := Params.one_le_Q L1 j
  have hQge : 4 * K.C ≤ lv.Q := by
    have hL : exp (√(max (log (4 * K.C)) 0) + 1) ≤ lv.L :=
      (le_max_right _ _).trans (hL1.trans (Params.L1_le_L L1 j h1 (by omega)))
    have hlog : √(max (log (4 * K.C)) 0) + 1 ≤ log lv.L := by
      rw [← log_exp (√(max (log (4 * K.C)) 0) + 1)]
      exact log_le_log (exp_pos _) hL
    have hsq : log (4 * K.C) ≤ log lv.L ^ 2 := by
      have h0 : 0 ≤ √(max (log (4 * K.C)) 0) := sqrt_nonneg _
      have h1' : max (log (4 * K.C)) 0 ≤ log lv.L ^ 2 := by
        have hsq' : √(max (log (4 * K.C)) 0) ^ 2 = max (log (4 * K.C)) 0 :=
          Real.sq_sqrt (le_max_right _ _)
        nlinarith
      exact (le_max_left _ _).trans h1'
    calc 4 * K.C = exp (log (4 * K.C)) := (exp_log (by positivity)).symm
      _ ≤ exp (log lv.L ^ 2) := exp_le_exp.2 hsq
      _ = lv.Q := rfl
  have hHp_le : lv.Hp ≤ lv.Q ^ 3 := by
    have h1' : Params.H L1 (j - 1) ≤ Params.Q L1 (j - 1) ^ 3 :=
      ParamsAux.H_le_Q_cube' L1 (j - 1) h1 (by omega)
    have hQmono : Params.Q L1 (j - 1) ≤ lv.Q := by
      unfold lv level Params.Q
      apply exp_le_exp.2
      have hLm : Params.L L1 (j - 1) ≤ Params.L L1 j := L_mono h1 (Nat.sub_le j 1)
      have hlogm := log_le_log (Params.L_pos L1 (j - 1) h1) hLm
      have hlog0 : 0 ≤ log (Params.L L1 (j - 1)) := log_nonneg (Params.one_le_L L1 (j - 1) h1)
      nlinarith
    exact h1'.trans (pow_le_pow_left₀ (Params.Q_pos _ _).le hQmono 3)
  have hQ4_ge : 4 * K.C * lv.Hp ≤ lv.Q ^ 4 := by
    calc 4 * K.C * lv.Hp ≤ lv.Q * lv.Q ^ 3 :=
          mul_le_mul hQge hHp_le hHppos.le (Params.Q_pos _ _).le
      _ = lv.Q ^ 4 := by ring
  have hQ100_ge : 4 * K.C * lv.Hp ≤ lv.Q ^ 100 :=
    hQ4_ge.trans (pow_le_pow_right₀ hQ1 (by norm_num))
  have hcont_int : ContinuousOn (fun u => Frame.g F t ^ 2 / Frame.g F u ^ 2 * (2 + 2 * lv.Q ^ 100))
      (Icc 0 lv.T) := by
    have hgc := frame_g_continuousOn ho.flow
    have hne : ∀ u ∈ Icc 0 lv.T, Frame.g F u ^ 2 ≠ 0 :=
      fun u hu => pow_ne_zero 2 (ho.flow.g_pos ho.trace hu).ne'
    exact (continuousOn_const.div (hgc.pow 2) hne).mul continuousOn_const
  have hint_nonneg : 0 ≤ ∫ u in t..lv.T, Frame.g F t ^ 2 / Frame.g F u ^ 2 * (2 + 2 * lv.Q ^ 100) :=
    intervalIntegral.integral_nonneg ht.2 fun u _ => by positivity
  have hexp_ge : (1 / 4 : ℝ) ≤ exp (-1) := by
    have h1' : (1 : ℝ) + 1 ≤ exp 1 := by linarith [add_one_le_exp (1 : ℝ)]
    have h2' : exp 1 ≤ 4 := by
      have := Real.exp_one_lt_d9
      linarith
    rw [exp_neg]
    calc (1 / 4 : ℝ) = 4⁻¹ := by norm_num
      _ ≤ (exp 1)⁻¹ := inv_anti₀ (exp_pos 1) h2'
  by_cases hclose : lv.T - t ≤ 1 / (2 * K.C * lv.Hp)
  · -- Near `T`: the first term `g(t)² / R² ≥ e⁻¹ ≥ 1/4`
    have hrat := g_ratio_of_bound hBpos.le ho.flow ho.trace ho.bound ht hTmem ht.2
    have hpow : exp (-1) ≤ (Frame.g F t / lv.R F) ^ 2 := by
      have harg : (-1 : ℝ) ≤ 2 * (-(K.C * lv.Hp) * (lv.T - t)) := by
        have hmul : (lv.T - t) * (2 * K.C * lv.Hp) ≤ 1 := (le_div_iff₀ (by positivity)).1 hclose
        linarith
      calc exp (-1) ≤ exp (2 * (-(K.C * lv.Hp) * (lv.T - t))) := exp_le_exp.2 harg
        _ = (exp (-(K.C * lv.Hp) * (lv.T - t))) ^ 2 := by rw [← exp_natCast_mul]; push_cast; rfl
        _ ≤ (Frame.g F t / lv.R F) ^ 2 := pow_le_pow_left₀ (exp_pos _).le hrat 2
    rw [div_pow] at hpow
    unfold Level.Bstar
    linarith
  · -- Far from `T`: integrate on `[t, t + 1 / (2 * K.C * lv.Hp)] ⊆ [t, T]`
    push Not at hclose
    set hstep := 1 / (2 * K.C * lv.Hp)
    have hhpos : 0 < hstep := by positivity
    have hth : t + hstep ≤ lv.T := by linarith
    have hint_all : IntervalIntegrable
        (fun u => Frame.g F t ^ 2 / Frame.g F u ^ 2 * (2 + 2 * lv.Q ^ 100)) volume t lv.T :=
      (hcont_int.mono (Icc_subset_Icc ht.1 le_rfl)).intervalIntegrable_of_Icc ht.2
    have hint1 : IntervalIntegrable
        (fun u => Frame.g F t ^ 2 / Frame.g F u ^ 2 * (2 + 2 * lv.Q ^ 100)) volume t (t + hstep) :=
      (hcont_int.mono (Icc_subset_Icc ht.1 hth)).intervalIntegrable_of_Icc (by linarith)
    have hint2 : IntervalIntegrable
        (fun u => Frame.g F t ^ 2 / Frame.g F u ^ 2 * (2 + 2 * lv.Q ^ 100)) volume (t + hstep) lv.T :=
      (hcont_int.mono (Icc_subset_Icc (by linarith [ht.1]) le_rfl)).intervalIntegrable_of_Icc hth
    have hsplit := (intervalIntegral.integral_add_adjacent_intervals hint1 hint2).symm
    have h2_nn : 0 ≤ ∫ u in (t + hstep)..lv.T,
        Frame.g F t ^ 2 / Frame.g F u ^ 2 * (2 + 2 * lv.Q ^ 100) :=
      intervalIntegral.integral_nonneg hth fun u _ => by positivity
    have hlow : ∀ u ∈ Icc t (t + hstep),
        exp (-1) * (2 * lv.Q ^ 100) ≤
          Frame.g F t ^ 2 / Frame.g F u ^ 2 * (2 + 2 * lv.Q ^ 100) := by
      intro u hu
      have huT : u ∈ Icc 0 lv.T := ⟨ht.1.trans hu.1, hu.2.trans hth⟩
      have hrat := g_ratio_of_bound hBpos.le ho.flow ho.trace ho.bound ht huT hu.1
      have hpow : exp (-1) ≤ Frame.g F t ^ 2 / Frame.g F u ^ 2 := by
        rw [← div_pow]
        have harg : (-1 : ℝ) ≤ 2 * (-(K.C * lv.Hp) * (u - t)) := by
          have hut : u - t ≤ hstep := by linarith [hu.2]
          have hmul : hstep * (2 * K.C * lv.Hp) = 1 := by unfold hstep; field_simp
          have hmul2 : (u - t) * (2 * K.C * lv.Hp) ≤ 1 :=
            (mul_le_mul_of_nonneg_right hut (by positivity)).trans hmul.le
          linarith
        calc exp (-1) ≤ exp (2 * (-(K.C * lv.Hp) * (u - t))) := exp_le_exp.2 harg
          _ = (exp (-(K.C * lv.Hp) * (u - t))) ^ 2 := by rw [← exp_natCast_mul]; push_cast; rfl
          _ ≤ (Frame.g F t / Frame.g F u) ^ 2 := pow_le_pow_left₀ (exp_pos _).le hrat 2
      have h2Q : 2 * lv.Q ^ 100 ≤ 2 + 2 * lv.Q ^ 100 := by linarith
      exact mul_le_mul hpow h2Q (by positivity) (div_nonneg (sq_nonneg _) (sq_nonneg _))
    have h1_ge : hstep * (exp (-1) * (2 * lv.Q ^ 100)) ≤
        ∫ u in t..(t + hstep), Frame.g F t ^ 2 / Frame.g F u ^ 2 * (2 + 2 * lv.Q ^ 100) := by
      have hmono := intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const hint1 hlow
      rw [intervalIntegral.integral_const, add_sub_cancel_left, smul_eq_mul] at hmono
      exact hmono
    have hprod_ge : (1 / 4 : ℝ) ≤ hstep * (exp (-1) * (2 * lv.Q ^ 100)) := by
      have hcancel : hstep * (2 * lv.Q ^ 100) = lv.Q ^ 100 / (K.C * lv.Hp) := by
        unfold hstep; field_simp
      have hdiv : (4 : ℝ) ≤ lv.Q ^ 100 / (K.C * lv.Hp) := by
        rw [le_div_iff₀ hBpos]; linarith
      calc (1 / 4 : ℝ) ≤ exp (-1) * 1 := by linarith
        _ ≤ exp (-1) * (lv.Q ^ 100 / (K.C * lv.Hp)) :=
            mul_le_mul_of_nonneg_left (by linarith) (exp_pos _).le
        _ = hstep * (exp (-1) * (2 * lv.Q ^ 100)) := by rw [← hcancel]; ring
    unfold Level.Bstar
    have hfirst_nn : 0 ≤ Frame.g F t ^ 2 / lv.R F ^ 2 := by positivity
    linarith

/-! ### Cauchy–Schwarz `L¹ ≤ √(area) · L²` on bounded measurable sets -/

lemma volume_disk_le (r : ℝ) (hr : 0 ≤ r) : volume.real (disk r) ≤ 4 * r ^ 2 := by
  have hsub : disk r ⊆ Icc (-r) r ×ˢ Icc (-r) r := fun z hz => by
    have hz' : elen z < r := hz
    have h1 : |z.1| ≤ r := (Real.abs_le_sqrt (by nlinarith [sq_nonneg z.2])).trans hz'.le
    have h2 : |z.2| ≤ r := (Real.abs_le_sqrt (by nlinarith [sq_nonneg z.1])).trans hz'.le
    exact ⟨abs_le.1 h1, abs_le.1 h2⟩
  have hfin : volume (Icc (-r) r ×ˢ Icc (-r) r) ≠ ⊤ := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  refine (measureReal_mono hsub hfin).trans ?_
  rw [Measure.real_def, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc,
    ← ENNReal.ofReal_mul (by linarith), ENNReal.toReal_ofReal (by nlinarith)]
  ring_nf; exact le_rfl

lemma cauchy_schwarz_setIntegral {s : Set (ℝ × ℝ)} (_hs : MeasurableSet s)
    (hfin : volume s ≠ ⊤) {f : ℝ × ℝ → ℝ} (hf2 : IntegrableOn (fun p => f p ^ 2) s)
    (hf1 : IntegrableOn (fun p => |f p|) s) :
    ∫ p in s, |f p| ≤ √(volume.real s) * √(∫ p in s, f p ^ 2) := by
  -- Use `0 ≤ ∫ (t * |f| - 1)² = t² ∫ f² - 2 t ∫ |f| + vol(s)` for all `t`!
  set I1 := ∫ p in s, |f p|
  set I2 := ∫ p in s, f p ^ 2
  set V := volume.real s
  have hI1 : 0 ≤ I1 := integral_nonneg fun _ => abs_nonneg _
  have hI2 : 0 ≤ I2 := integral_nonneg fun _ => sq_nonneg _
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * I2 - 2 * t * I1 + V := by
    intro t
    have h1 : IntegrableOn (fun _ : ℝ × ℝ => (1 : ℝ)) s :=
      integrableOn_const (hs := hfin)
    have hint : IntegrableOn (fun p => t ^ 2 * f p ^ 2 - 2 * t * |f p| + 1) s :=
      ((hf2.const_mul (t ^ 2)).sub (hf1.const_mul (2 * t))).add h1
    have hnn : 0 ≤ ∫ p in s, (t ^ 2 * f p ^ 2 - 2 * t * |f p| + 1) := by
      refine integral_nonneg fun p => ?_
      change 0 ≤ t ^ 2 * f p ^ 2 - 2 * t * |f p| + 1
      have hsq : |f p| ^ 2 = f p ^ 2 := sq_abs (f p)
      nlinarith [sq_nonneg (t * |f p| - 1)]
    have hsub : IntegrableOn (fun p => t ^ 2 * f p ^ 2 - 2 * t * |f p|) s :=
      (hf2.const_mul (t ^ 2)).sub (hf1.const_mul (2 * t))
    have hsplit : ∫ p in s, (t ^ 2 * f p ^ 2 - 2 * t * |f p| + 1) =
        t ^ 2 * I2 - 2 * t * I1 + V := by
      rw [integral_add hsub h1,
        integral_sub (hf2.const_mul (t ^ 2)) (hf1.const_mul (2 * t)),
        integral_const_mul, integral_const_mul, setIntegral_const, smul_eq_mul, mul_one]
    linarith
  have hsq : I1 ^ 2 ≤ V * I2 := by
    by_cases hI20 : I2 = 0
    · rw [hI20, mul_zero]
      have hle : I1 ≤ 0 := by
        by_contra hpos
        push Not at hpos
        have := hquad ((V + 1) / (2 * I1))
        rw [hI20, mul_zero, zero_sub] at this
        have hcancel : 2 * ((V + 1) / (2 * I1)) * I1 = V + 1 := by field_simp
        linarith
      have : I1 = 0 := le_antisymm hle hI1
      simp [this]
    · have hI2pos : 0 < I2 := lt_of_le_of_ne hI2 (Ne.symm hI20)
      have := hquad (I1 / I2)
      have hmul := mul_nonneg this hI2pos.le
      have hident : ((I1 / I2) ^ 2 * I2 - 2 * (I1 / I2) * I1 + V) * I2 = V * I2 - I1 ^ 2 := by
        field_simp; ring
      linarith
  rw [← Real.sqrt_mul hV]
  exact Real.le_sqrt_of_sq_le hsq

/-! ### Auxiliary lemmas for `OmegaXY`, `calM`, and `Pold` -/

lemma measurableSet_OmegaXY (lv : Level) (F : ℝ → Mat2) (ξ t : ℝ) :
    MeasurableSet (lv.OmegaXY F ξ t) := by
  unfold Level.OmegaXY
  have h1 : IsOpen {p : ℝ × ℝ | |p.1| < ξ * lv.Bstar F t} :=
    isOpen_lt (continuous_abs.comp continuous_fst) continuous_const
  have h2 : IsOpen {p : ℝ × ℝ | |p.2| < ξ} :=
    isOpen_lt (continuous_abs.comp continuous_snd) continuous_const
  exact (h1.inter h2).measurableSet

lemma volume_OmegaXY_ne_top (lv : Level) (F : ℝ → Mat2) (ξ t : ℝ) :
    volume (lv.OmegaXY F ξ t) ≠ ⊤ := by
  set A := max (ξ * lv.Bstar F t) 0
  set B := max ξ 0
  have hsub : lv.OmegaXY F ξ t ⊆ Icc (-A) A ×ˢ Icc (-B) B := by
    intro p hp
    have h1 : |p.1| ≤ A := hp.1.le.trans (le_max_left _ _)
    have h2 : |p.2| ≤ B := hp.2.le.trans (le_max_left _ _)
    exact ⟨abs_le.1 h1, abs_le.1 h2⟩
  refine ne_of_lt ((measure_mono hsub).trans_lt ?_)
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

lemma volume_disk_ne_top (r : ℝ) : volume (disk r) ≠ ⊤ := by
  set R := max r 0
  have hsub : disk r ⊆ Icc (-R) R ×ˢ Icc (-R) R := by
    intro p hp
    have hp' : elen p < r := hp
    have h1 : |p.1| ≤ R := ((Real.abs_le_sqrt (by nlinarith [sq_nonneg p.2])).trans hp'.le).trans (le_max_left _ _)
    have h2 : |p.2| ≤ R := ((Real.abs_le_sqrt (by nlinarith [sq_nonneg p.1])).trans hp'.le).trans (le_max_left _ _)
    exact ⟨abs_le.1 h1, abs_le.1 h2⟩
  refine ne_of_lt ((measure_mono hsub).trans_lt ?_)
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

lemma calM_ge_1000 {L1 : ℝ} (hL1 : exp 1 ≤ L1) (j : ℕ) (hj : 1 ≤ j) :
    (1000 : ℝ) ≤ (level L1 j).calM := by
  have h1 : 1 ≤ L1 := le_trans (one_le_exp zero_le_one) hL1
  have hL : exp 1 ≤ Params.L L1 j := hL1.trans (Params.L1_le_L L1 j h1 hj)
  have hlog : 1 ≤ log (Params.L L1 j) := by
    rw [← log_exp 1]; exact log_le_log (exp_pos 1) hL
  have hQ : exp 1 ≤ Params.Q L1 j := by
    unfold Params.Q; exact exp_le_exp.2 (by nlinarith)
  have hQ2 : (2 : ℝ) ≤ Params.Q L1 j := by linarith [add_one_le_exp (1 : ℝ)]
  have hQ1 : 1 ≤ Params.Q L1 j := Params.one_le_Q L1 j
  have h10 : (1000 : ℝ) ≤ Params.Q L1 j ^ 10 := by
    calc (1000 : ℝ) ≤ 2 ^ 10 := by norm_num
      _ ≤ Params.Q L1 j ^ 10 := pow_le_pow_left₀ (by norm_num) hQ2 10
  have h10000 : Params.Q L1 j ^ 10 ≤ Params.Q L1 j ^ 10000 :=
    pow_le_pow_right₀ hQ1 (by norm_num)
  exact h10.trans h10000

lemma exp_calM_step {M : ℝ} (hM : 1000 ≤ M) :
    exp (-M ^ 2) + exp (-M / 16) ≤ exp (-M / 30) := by
  have h1 : exp (-M ^ 2) ≤ exp (-M / 16) := exp_le_exp.2 (by nlinarith)
  have h2 : (2 : ℝ) ≤ exp 1 := by linarith [add_one_le_exp (1 : ℝ)]
  calc exp (-M ^ 2) + exp (-M / 16)
      ≤ 2 * exp (-M / 16) := by linarith
    _ ≤ exp 1 * exp (-M / 16) := mul_le_mul_of_nonneg_right h2 (exp_pos _).le
    _ = exp (1 + -M / 16) := (exp_add _ _).symm
    _ ≤ exp (-M / 30) := exp_le_exp.2 (by linarith)

lemma one_le_D (lv : Level) : 1 ≤ lv.D := one_le_exp (by positivity)

lemma D_le_Dstar (lv : Level) : lv.D ≤ lv.Dstar := by
  have hD1 : 1 ≤ lv.D := one_le_D lv
  have hpow : lv.D ^ 1 ≤ lv.D ^ 100 := pow_le_pow_right₀ hD1 (by norm_num)
  simpa [Level.Dstar] using hpow

lemma integrableOn_of_continuous_of_bounded_measure {s : Set (ℝ × ℝ)}
    (_hs : MeasurableSet s) (_hfin : volume s ≠ ⊤) {f : ℝ × ℝ → ℝ}
    (hf : Continuous f) {R : ℝ} (hsub : s ⊆ Icc (-R) R ×ˢ Icc (-R) R) :
    IntegrableOn f s := by
  have hcomp : IsCompact (Icc (-R) R ×ˢ Icc (-R) R) := isCompact_Icc.prod isCompact_Icc
  exact (hf.continuousOn.integrableOn_compact hcomp).mono_set hsub

end ChoiceAux

end SQG
