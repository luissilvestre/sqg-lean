/-
`L²` and Sobolev norms of smooth periodic functions on `ℝ × ℝ`:

* `N2 f = ∫_Q f²`, `Hs s f = ∑_{|w| ≤ s} N2 (∂^w f)` (the sum over all words of length `≤ s`);
* `SP.parseval`: Parseval's identity for smooth periodic real functions;
* `N2_le_of_fourierCoeff_le`: monotonicity of the `L²` norm in the Fourier coefficients;
* `sobolev`, `sobolev_Hs`: the Sobolev embedding `sup |∂^w f|² ≤ sobC · Hs (|w| + 2) f`.

Everything in this file is proved (no `sorry`).
-/
import Sqg.WellPosed.Calc

set_option maxSynthPendingDepth 3

open Real Set MeasureTheory
open scoped ContDiff ComplexConjugate

noncomputable section

namespace SQG

variable {f g : ℝ × ℝ → ℝ}

/-! ### The `L²` norm -/

/-- The squared `L²` norm over the period square. -/
def N2 (f : ℝ × ℝ → ℝ) : ℝ := ∫ z in Q, f z ^ 2

lemma N2_nonneg (f : ℝ × ℝ → ℝ) : 0 ≤ N2 f := integral_nonneg fun z => by positivity

lemma integrableOn_Q_real {h : ℝ × ℝ → ℝ} (hh : Continuous h) : IntegrableOn h Q :=
  hh.continuousOn.integrableOn_compact isCompact_Q

lemma setIntegral_Q_mono {h₁ h₂ : ℝ × ℝ → ℝ} (hh₁ : Continuous h₁) (hh₂ : Continuous h₂)
    (hle : ∀ z, h₁ z ≤ h₂ z) : ∫ z in Q, h₁ z ≤ ∫ z in Q, h₂ z :=
  integral_mono (integrableOn_Q_real hh₁) (integrableOn_Q_real hh₂) hle

/-- `‖f g‖² ≤ sup |f|² ‖g‖²`. -/
lemma N2_mul_le (hf : Continuous f) (hg : Continuous g) {B : ℝ} (hB : ∀ z, f z ^ 2 ≤ B) :
    N2 (fun z => f z * g z) ≤ B * N2 g := by
  unfold N2
  rw [← integral_const_mul]
  refine setIntegral_Q_mono (by fun_prop) (by fun_prop) fun z => ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (hB z) (by positivity)

/-- `‖f g‖² ≤ ‖f‖² sup |g|²`. -/
lemma N2_mul_le' (hf : Continuous f) (hg : Continuous g) {B : ℝ} (hB : ∀ z, g z ^ 2 ≤ B) :
    N2 (fun z => f z * g z) ≤ N2 f * B := by
  have := N2_mul_le hg hf hB
  simp_rw [mul_comm (g _) (f _)] at this
  linarith

/-- The Cauchy–Schwarz inequality on the period square. -/
lemma sq_integral_mul_le (hf : Continuous f) (hg : Continuous g) :
    (∫ z in Q, f z * g z) ^ 2 ≤ N2 f * N2 g := by
  have key : ∀ t : ℝ, 0 ≤ N2 g * (t * t) + 2 * (∫ z in Q, f z * g z) * t + N2 f := by
    intro t
    have h0 : 0 ≤ ∫ z in Q, (f z + t * g z) ^ 2 := integral_nonneg fun z => by positivity
    have e : ∀ z, (f z + t * g z) ^ 2 = f z ^ 2 + (2 * t) * (f z * g z) + t ^ 2 * g z ^ 2 :=
      fun z => by ring
    simp_rw [e] at h0
    have i1 : IntegrableOn (fun z => f z ^ 2) Q := integrableOn_Q_real (by fun_prop)
    have i2 : IntegrableOn (fun z => (2 * t) * (f z * g z)) Q := integrableOn_Q_real (by fun_prop)
    have i3 : IntegrableOn (fun z => t ^ 2 * g z ^ 2) Q := integrableOn_Q_real (by fun_prop)
    have i12 : IntegrableOn (fun z => f z ^ 2 + (2 * t) * (f z * g z)) Q := i1.add i2
    rw [integral_add (f := fun z => f z ^ 2 + (2 * t) * (f z * g z))
        (g := fun z => t ^ 2 * g z ^ 2) i12 i3,
      integral_add (f := fun z => f z ^ 2) (g := fun z => (2 * t) * (f z * g z)) i1 i2,
      integral_const_mul, integral_const_mul] at h0
    unfold N2
    nlinarith
  have := discrim_le_zero key
  unfold discrim at this
  nlinarith

lemma abs_integral_mul_le (hf : Continuous f) (hg : Continuous g) :
    |∫ z in Q, f z * g z| ≤ √(N2 f) * √(N2 g) := by
  rw [← Real.sqrt_mul (N2_nonneg f), ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (sq_integral_mul_le hf hg)

lemma continuous_listSum {ι : Type*} (l : List ι) {F : ι → ℝ × ℝ → ℝ}
    (hF : ∀ i ∈ l, Continuous (F i)) : Continuous fun z => (l.map fun i => F i z).sum := by
  induction l with
  | nil => simpa using continuous_const
  | cons b l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (hF b List.mem_cons_self).add (ih fun i hi => hF i (List.mem_cons_of_mem b hi))

lemma N2_add_le (hf : Continuous f) (hg : Continuous g) :
    N2 (fun z => f z + g z) ≤ 2 * N2 f + 2 * N2 g := by
  unfold N2
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add (integrableOn_Q_real (by fun_prop)) (integrableOn_Q_real (by fun_prop))]
  refine setIntegral_Q_mono (by fun_prop) (by fun_prop) fun z => ?_
  nlinarith [sq_nonneg (f z - g z)]

/-- `‖∑ᵢ Fᵢ‖² ≤ 2ⁿ ∑ᵢ ‖Fᵢ‖²` for a list of `n` functions. -/
lemma N2_listSum_le {ι : Type*} (l : List ι) {F : ι → ℝ × ℝ → ℝ} (hF : ∀ i ∈ l, Continuous (F i)) :
    N2 (fun z => (l.map fun i => F i z).sum) ≤ 2 ^ l.length * (l.map fun i => N2 (F i)).sum := by
  induction l with
  | nil => simp [N2]
  | cons a l ih =>
    have ha := hF a List.mem_cons_self
    have hl : ∀ i ∈ l, Continuous (F i) := fun i hi => hF i (List.mem_cons_of_mem a hi)
    have hc := continuous_listSum l hl
    have ih' := ih hl
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have hS0 : 0 ≤ (l.map fun i => N2 (F i)).sum := List.sum_nonneg (by
      intro x hx
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
      exact N2_nonneg _)
    have h1 := N2_add_le ha hc
    have h2 : (1 : ℝ) ≤ 2 ^ l.length := one_le_pow₀ (by norm_num)
    have h3 := N2_nonneg (F a)
    rw [pow_succ]
    nlinarith

/-! ### Words and Sobolev norms -/

/-- The words of length `n`. -/
def wordsLen : ℕ → Finset (List Bool)
  | 0 => {[]}
  | n + 1 => (wordsLen n).image (List.cons true) ∪ (wordsLen n).image (List.cons false)

lemma mem_wordsLen {n : ℕ} {w : List Bool} : w ∈ wordsLen n ↔ w.length = n := by
  induction n generalizing w with
  | zero => simp [wordsLen]
  | succ n ih =>
    simp only [wordsLen, Finset.mem_union, Finset.mem_image, ih]
    constructor
    · rintro (⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩) <;> simp [hv]
    · intro h
      cases w with
      | nil => simp at h
      | cons b v =>
        have hv : v.length = n := by simpa using h
        cases b
        · exact Or.inr ⟨v, hv, rfl⟩
        · exact Or.inl ⟨v, hv, rfl⟩

/-- The words of length at most `s`. -/
def words (s : ℕ) : Finset (List Bool) := (Finset.range (s + 1)).biUnion wordsLen

lemma mem_words {s : ℕ} {w : List Bool} : w ∈ words s ↔ w.length ≤ s := by
  simp only [words, Finset.mem_biUnion, Finset.mem_range, mem_wordsLen]
  constructor
  · rintro ⟨n, hn, rfl⟩
    omega
  · intro h
    exact ⟨w.length, by omega, rfl⟩

/-- The squared `H^s` norm: the sum of the squared `L²` norms of all iterated partial
derivatives along words of length at most `s`. -/
def Hs (s : ℕ) (f : ℝ × ℝ → ℝ) : ℝ := ∑ w ∈ words s, N2 (pdw w f)

lemma Hs_nonneg (s : ℕ) (f : ℝ × ℝ → ℝ) : 0 ≤ Hs s f :=
  Finset.sum_nonneg fun _ _ => N2_nonneg _

lemma N2_pdw_le_Hs {s : ℕ} {w : List Bool} (hw : w.length ≤ s) (f : ℝ × ℝ → ℝ) :
    N2 (pdw w f) ≤ Hs s f :=
  Finset.single_le_sum (f := fun w => N2 (pdw w f)) (fun _ _ => N2_nonneg _) (mem_words.mpr hw)

lemma N2_le_Hs (s : ℕ) (f : ℝ × ℝ → ℝ) : N2 f ≤ Hs s f :=
  N2_pdw_le_Hs (w := []) (Nat.zero_le _) f

lemma Hs_mono {s s' : ℕ} (h : s ≤ s') (f : ℝ × ℝ → ℝ) : Hs s f ≤ Hs s' f :=
  Finset.sum_le_sum_of_subset_of_nonneg
    (fun _ hw => mem_words.mpr ((mem_words.mp hw).trans h)) (fun _ _ _ => N2_nonneg _)

/-! ### Parseval's identity for smooth periodic functions -/

/-- `(1 - Δ) f`. -/
def lap (f : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  f z - pdw [true, true] f z - pdw [false, false] f z

lemma SP.lap (hf : SP f) : SP (lap f) :=
  (hf.sub (hf.pdw _)).sub (hf.pdw _)

lemma fourierCoeff_lap (hf : SP f) (k : ℤ × ℤ) :
    fourierCoeff (fun z => (lap f z : ℂ)) k =
      ((1 + (k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2 : ℝ) : ℂ) * fourierCoeff (fun z => (f z : ℂ)) k := by
  unfold lap
  simp only [Complex.ofReal_sub]
  rw [fourierCoeff_sub (f := fun z => (f z : ℂ) - (pdw [true, true] f z : ℂ))
      (g := fun z => (pdw [false, false] f z : ℂ))
      ((hf.continuous_ofReal).sub (hf.pdw _).continuous_ofReal) (hf.pdw _).continuous_ofReal,
    fourierCoeff_sub (f := fun z => (f z : ℂ)) (g := fun z => (pdw [true, true] f z : ℂ))
      hf.continuous_ofReal (hf.pdw _).continuous_ofReal,
    fourierCoeff_pdw hf, fourierCoeff_pdw hf]
  simp only [kw, kd, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, Bool.cond_true,
    Bool.cond_false, mul_one]
  push_cast
  linear_combination -(fourierCoeff (fun z => (f z : ℂ)) k) *
    ((k.1 : ℂ) ^ 2 + (k.2 : ℂ) ^ 2) * Complex.I_sq

/-- The weight `1 / (1 + |k|²)`. -/
def wgt (k : ℤ × ℤ) : ℝ := 1 / (1 + (k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2)

lemma wgt_pos (k : ℤ × ℤ) : 0 < wgt k := by unfold wgt; positivity

lemma summable_wgt_sq : Summable fun k => wgt k ^ 2 := by
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) summable_weight
  unfold wgt
  rw [one_div_mul_one_div, div_pow, one_pow]
  refine one_div_le_one_div_of_le (by positivity) ?_
  nlinarith [sq_nonneg (k.1 : ℝ), sq_nonneg (k.2 : ℝ),
    mul_nonneg (sq_nonneg (k.1 : ℝ)) (sq_nonneg (k.2 : ℝ))]

lemma norm_fourierCoeff_eq_wgt_mul (hf : SP f) (k : ℤ × ℤ) :
    ‖fourierCoeff (fun z => (f z : ℂ)) k‖ =
      wgt k * ‖fourierCoeff (fun z => (lap f z : ℂ)) k‖ := by
  rw [fourierCoeff_lap hf, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  unfold wgt
  field_simp

/-- The Cauchy–Schwarz inequality for infinite sums of nonnegative terms. -/
lemma tsum_mul_sq_le {ι : Type*} {a b : ι → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (hsa : Summable fun i => a i ^ 2) (hsb : Summable fun i => b i ^ 2) :
    (Summable fun i => a i * b i) ∧
      (∑' i, a i * b i) ^ 2 ≤ (∑' i, a i ^ 2) * (∑' i, b i ^ 2) := by
  have hs : Summable fun i => a i * b i := by
    refine Summable.of_nonneg_of_le (fun i => mul_nonneg (ha i) (hb i)) (fun i => ?_)
      (hsa.add hsb)
    nlinarith [sq_nonneg (a i - b i), sq_nonneg (a i), sq_nonneg (b i)]
  refine ⟨hs, ?_⟩
  set A := ∑' i, a i ^ 2
  set B := ∑' i, b i ^ 2
  have hA : 0 ≤ A := tsum_nonneg fun i => by positivity
  have hB : 0 ≤ B := tsum_nonneg fun i => by positivity
  have h1 : ∑' i, a i * b i ≤ √(A * B) := by
    refine hs.tsum_le_of_sum_le fun F => ?_
    refine Real.le_sqrt_of_sq_le ?_
    refine (Finset.sum_mul_sq_le_sq_mul_sq F a b).trans ?_
    exact mul_le_mul (hsa.sum_le_tsum F fun i _ => by positivity)
      (hsb.sum_le_tsum F fun i _ => by positivity) (Finset.sum_nonneg fun i _ => by positivity) hA
  have h0 : 0 ≤ ∑' i, a i * b i := tsum_nonneg fun i => mul_nonneg (ha i) (hb i)
  calc (∑' i, a i * b i) ^ 2 ≤ √(A * B) ^ 2 := by gcongr
    _ = A * B := Real.sq_sqrt (mul_nonneg hA hB)

/-- The Fourier coefficients of a smooth periodic function are absolutely summable. -/
lemma SP.summable_fourierCoeff (hf : SP f) :
    Summable fun k => ‖fourierCoeff (fun z => (f z : ℂ)) k‖ := by
  have h1 := (tsum_mul_sq_le (a := wgt)
    (b := fun k => ‖fourierCoeff (fun z => (SQG.lap f z : ℂ)) k‖) (fun k => (wgt_pos k).le)
    (fun k => norm_nonneg _) summable_wgt_sq
    (summable_sq_fourierCoeff hf.lap.continuous_ofReal)).1
  simpa only [← norm_fourierCoeff_eq_wgt_mul hf] using h1

lemma N2_eq_integral_norm (f : ℝ × ℝ → ℝ) : N2 f = ∫ z in Q, ‖(f z : ℂ)‖ ^ 2 := by
  unfold N2
  simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- **Parseval's identity** for smooth periodic real functions. -/
theorem SP.parseval (hf : SP f) :
    HasSum (fun k => ‖fourierCoeff (fun z => (f z : ℂ)) k‖ ^ 2)
      (((2 * π) ^ 2 : ℝ)⁻¹ * N2 f) := by
  rw [N2_eq_integral_norm]
  exact SQG.parseval hf.continuous_ofReal hf.per.ofReal hf.summable_fourierCoeff

/-- The `L²` norm is monotone in the absolute values of the Fourier coefficients. -/
theorem N2_le_of_fourierCoeff_le (hf : SP f) (hg : SP g)
    (h : ∀ k, ‖fourierCoeff (fun z => (f z : ℂ)) k‖ ≤ ‖fourierCoeff (fun z => (g z : ℂ)) k‖) :
    N2 f ≤ N2 g := by
  have h1 := hasSum_le (fun k => pow_le_pow_left₀ (norm_nonneg _) (h k) 2) hf.parseval hg.parseval
  have hπ : (0 : ℝ) < ((2 * π) ^ 2 : ℝ)⁻¹ := by positivity
  exact le_of_mul_le_mul_left h1 hπ

/-! ### The Sobolev embedding -/

/-- The constant in the Sobolev embedding. -/
def sobC : ℝ := 3 * (∑' k, wgt k ^ 2) * ((2 * π) ^ 2 : ℝ)⁻¹

lemma sobC_nonneg : 0 ≤ sobC := by
  unfold sobC
  have : 0 ≤ ∑' k, wgt k ^ 2 := tsum_nonneg fun k => by positivity
  positivity

/-- **Sobolev embedding**: `sup |f|² ≤ C (‖f‖² + ‖∂₁²f‖² + ‖∂₂²f‖²)`. -/
theorem sobolev (hf : SP f) (z : ℝ × ℝ) :
    f z ^ 2 ≤ sobC * (N2 f + N2 (pdw [true, true] f) + N2 (pdw [false, false] f)) := by
  have hsum := hf.summable_fourierCoeff
  have h1 := norm_le_tsum_norm_fourierCoeff hf.continuous_ofReal hf.per.ofReal hsum z
  rw [Complex.norm_real, Real.norm_eq_abs] at h1
  have h2 := (tsum_mul_sq_le (a := wgt)
    (b := fun k => ‖fourierCoeff (fun z => (lap f z : ℂ)) k‖) (fun k => (wgt_pos k).le)
    (fun k => norm_nonneg _) summable_wgt_sq
    (summable_sq_fourierCoeff hf.lap.continuous_ofReal)).2
  simp only [← norm_fourierCoeff_eq_wgt_mul hf] at h2
  have h3 := hf.lap.parseval.tsum_eq
  rw [h3] at h2
  have hA : 0 ≤ ∑' k, wgt k ^ 2 := tsum_nonneg fun k => by positivity
  have h4 : N2 (lap f) ≤ 3 * (N2 f + N2 (pdw [true, true] f) + N2 (pdw [false, false] f)) := by
    unfold N2
    rw [← integral_add (integrableOn_Q_real (by have := hf.continuous; fun_prop))
        (integrableOn_Q_real (by have := (hf.pdw [true, true]).continuous; fun_prop)),
      ← integral_add (integrableOn_Q_real
          (by have := hf.continuous; have := (hf.pdw [true, true]).continuous; fun_prop))
        (integrableOn_Q_real (by have := (hf.pdw [false, false]).continuous; fun_prop)),
      ← integral_const_mul]
    have c1 := hf.continuous
    have c2 := (hf.pdw [true, true]).continuous
    have c3 := (hf.pdw [false, false]).continuous
    have c4 := hf.lap.continuous
    refine setIntegral_Q_mono (by fun_prop) (by fun_prop) fun z => ?_
    unfold lap
    nlinarith [sq_nonneg (f z + pdw [true, true] f z), sq_nonneg (f z + pdw [false, false] f z),
      sq_nonneg (pdw [true, true] f z - pdw [false, false] f z)]
  have h5 : f z ^ 2 ≤ (∑' k, ‖fourierCoeff (fun z => (f z : ℂ)) k‖) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have hπ : (0 : ℝ) ≤ ((2 * π) ^ 2 : ℝ)⁻¹ := by positivity
  calc f z ^ 2 ≤ (∑' k, wgt k ^ 2) * (((2 * π) ^ 2 : ℝ)⁻¹ * N2 (lap f)) := h5.trans h2
    _ ≤ (∑' k, wgt k ^ 2) * (((2 * π) ^ 2 : ℝ)⁻¹ *
          (3 * (N2 f + N2 (pdw [true, true] f) + N2 (pdw [false, false] f)))) := by gcongr
    _ = sobC * (N2 f + N2 (pdw [true, true] f) + N2 (pdw [false, false] f)) := by
        unfold sobC; ring

/-- **Sobolev embedding** for derivatives: `sup |∂^w f|² ≤ C ‖f‖²_{H^s}` if `|w| + 2 ≤ s`. -/
theorem sobolev_Hs (hf : SP f) {s : ℕ} {w : List Bool} (hw : w.length + 2 ≤ s) (z : ℝ × ℝ) :
    pdw w f z ^ 2 ≤ sobC * Hs s f := by
  have h1 := sobolev (hf.pdw w) z
  have e1 : pdw [true, true] (pdw w f) = pdw (true :: true :: w) f := rfl
  have e2 : pdw [false, false] (pdw w f) = pdw (false :: false :: w) f := rfl
  rw [e1, e2] at h1
  have hT : (true :: true :: w) ∈ words s := mem_words.mpr (by simp only [List.length_cons]; omega)
  have hF : (false :: false :: w) ∈ words s :=
    mem_words.mpr (by simp only [List.length_cons]; omega)
  have hW : w ∈ words s := mem_words.mpr (by omega)
  have hne1 : w ≠ true :: true :: w := fun h => by
    have := congrArg List.length h
    simp only [List.length_cons] at this
    omega
  have hne2 : w ≠ false :: false :: w := fun h => by
    have := congrArg List.length h
    simp only [List.length_cons] at this
    omega
  have hne3 : (true :: true :: w) ≠ false :: false :: w := by simp
  have hsub : ({w, true :: true :: w, false :: false :: w} : Finset (List Bool)) ⊆ words s := by
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · exact hW
    · exact hT
    · exact hF
  have h2 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun w => N2 (pdw w f)) hsub
    (fun _ _ _ => N2_nonneg _)
  rw [Finset.sum_insert (by simp [hne1, hne2]), Finset.sum_insert (by simp [hne3]),
    Finset.sum_singleton] at h2
  calc pdw w f z ^ 2 ≤ sobC * (N2 (pdw w f) + N2 (pdw (true :: true :: w) f) +
        N2 (pdw (false :: false :: w) f)) := h1
    _ ≤ sobC * Hs s f := by
        refine mul_le_mul_of_nonneg_left ?_ sobC_nonneg
        unfold Hs
        linarith

end SQG
