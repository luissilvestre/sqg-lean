/-
Calculus of smooth periodic real functions on `ℝ × ℝ`: partial derivatives `pd`, iterated
partial derivatives `pdw` along a word of directions, Fourier coefficients of derivatives,
integration by parts on the period square, the Leibniz formula.

Everything in this file is proved (no `sorry`).
-/
import Sqg.WellPosed.Parseval

set_option maxSynthPendingDepth 3

open Real Set MeasureTheory
open scoped ContDiff ComplexConjugate

noncomputable section

namespace SQG

/-! ### Partial derivatives -/

/-- The two coordinate directions: `dir true = (1, 0)`, `dir false = (0, 1)`. -/
def dir (b : Bool) : ℝ × ℝ := bif b then (1, 0) else (0, 1)

@[simp] lemma dir_true : dir true = (1, 0) := rfl
@[simp] lemma dir_false : dir false = (0, 1) := rfl

lemma norm_dir (b : Bool) : ‖dir b‖ = 1 := by
  cases b <;> simp [Prod.norm_def]

/-- The partial derivative in the direction `dir b`. -/
def pd (b : Bool) (f : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ := fderiv ℝ f z (dir b)

/-- Iterated partial derivatives along a word: `pdw [b₁, …, bₙ] f = ∂_{b₁} ⋯ ∂_{bₙ} f`. -/
def pdw : List Bool → (ℝ × ℝ → ℝ) → ℝ × ℝ → ℝ
  | [], f => f
  | b :: w, f => pd b (pdw w f)

@[simp] lemma pdw_nil (f : ℝ × ℝ → ℝ) : pdw [] f = f := rfl
@[simp] lemma pdw_cons (b : Bool) (w : List Bool) (f : ℝ × ℝ → ℝ) :
    pdw (b :: w) f = pd b (pdw w f) := rfl

lemma pdw_append (v w : List Bool) (f : ℝ × ℝ → ℝ) : pdw (v ++ w) f = pdw v (pdw w f) := by
  induction v with
  | nil => rfl
  | cons b v ih => simp [ih]

/-- Smooth periodic functions. -/
structure SP (f : ℝ × ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ f
  per : Periodic2 f

/-- The derivative of a periodic function is periodic. -/
lemma periodic2_fderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {u : ℝ × ℝ → E}
    (hp : Periodic2 u) : Periodic2 (fderiv ℝ u) := by
  have hper : ∀ a : ℝ × ℝ, (∀ z, u (z + a) = u z) → ∀ z, fderiv ℝ u (z + a) = fderiv ℝ u z := by
    intro a ha z
    rw [← fderiv_comp_add_right]
    congr 1
    funext w
    exact ha w
  intro x y
  have ha1 : ∀ z : ℝ × ℝ, u (z + (2 * π, 0)) = u z := fun z => by
    have e : z + (2 * π, 0) = (z.1 + 2 * π, z.2) := by ext <;> simp
    rw [e]
    exact (hp z.1 z.2).1
  have ha2 : ∀ z : ℝ × ℝ, u (z + (0, 2 * π)) = u z := fun z => by
    have e : z + (0, 2 * π) = (z.1, z.2 + 2 * π) := by ext <;> simp
    rw [e]
    exact (hp z.1 z.2).2
  have b1 := hper _ ha1 (x, y)
  have b2 := hper _ ha2 (x, y)
  simp only [Prod.mk_add_mk, add_zero] at b1 b2
  exact ⟨b1, b2⟩

variable {f g : ℝ × ℝ → ℝ}

namespace SP

lemma differentiable (h : SP f) : Differentiable ℝ f := h.smooth.differentiable (by simp)

lemma continuous (h : SP f) : Continuous f := h.smooth.continuous

lemma hasFDerivAt (h : SP f) (z : ℝ × ℝ) : HasFDerivAt f (fderiv ℝ f z) z :=
  (h.differentiable z).hasFDerivAt

lemma pd (h : SP f) (b : Bool) : SP (pd b f) := by
  refine ⟨?_, (periodic2_fderiv h.per).comp fun L => L (dir b)⟩
  have h1 : ContDiff ℝ ∞ (fderiv ℝ f) := h.smooth.fderiv_right (by simp)
  exact h1.clm_apply contDiff_const

lemma pdw (h : SP f) (w : List Bool) : SP (pdw w f) := by
  induction w with
  | nil => exact h
  | cons b w ih => exact ih.pd b

lemma add (hf : SP f) (hg : SP g) : SP (fun z => f z + g z) :=
  ⟨hf.smooth.add hg.smooth, fun x y =>
    ⟨by simp only [(hf.per x y).1, (hg.per x y).1], by simp only [(hf.per x y).2, (hg.per x y).2]⟩⟩

lemma sub (hf : SP f) (hg : SP g) : SP (fun z => f z - g z) :=
  ⟨hf.smooth.sub hg.smooth, fun x y =>
    ⟨by simp only [(hf.per x y).1, (hg.per x y).1], by simp only [(hf.per x y).2, (hg.per x y).2]⟩⟩

lemma mul (hf : SP f) (hg : SP g) : SP (fun z => f z * g z) :=
  ⟨hf.smooth.mul hg.smooth, fun x y =>
    ⟨by simp only [(hf.per x y).1, (hg.per x y).1], by simp only [(hf.per x y).2, (hg.per x y).2]⟩⟩

lemma neg (hf : SP f) : SP (fun z => -f z) :=
  ⟨hf.smooth.neg, fun x y => ⟨by simp only [(hf.per x y).1], by simp only [(hf.per x y).2]⟩⟩

lemma const_mul (hf : SP f) (c : ℝ) : SP (fun z => c * f z) :=
  ⟨contDiff_const.mul hf.smooth, fun x y =>
    ⟨by simp only [(hf.per x y).1], by simp only [(hf.per x y).2]⟩⟩

lemma zero : SP (fun _ => (0 : ℝ)) := ⟨contDiff_const, fun _ _ => ⟨rfl, rfl⟩⟩

lemma sum {ι : Type*} (s : Finset ι) {F : ι → ℝ × ℝ → ℝ} (h : ∀ i ∈ s, SP (F i)) :
    SP (fun z => ∑ i ∈ s, F i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using SP.zero
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma continuous_ofReal (h : SP f) : Continuous fun z => (f z : ℂ) :=
  Complex.continuous_ofReal.comp h.continuous

lemma hasDerivAt_fst (h : SP f) (x y : ℝ) :
    HasDerivAt (fun r => f (r, y)) (SQG.pd true f (x, y)) x := by
  have := (h.hasFDerivAt (x, y)).comp_hasDerivAt x
    ((hasDerivAt_id x).prodMk (hasDerivAt_const x y))
  exact this

lemma hasDerivAt_snd (h : SP f) (x y : ℝ) :
    HasDerivAt (fun r => f (x, r)) (SQG.pd false f (x, y)) y := by
  have := (h.hasFDerivAt (x, y)).comp_hasDerivAt y
    ((hasDerivAt_const y x).prodMk (hasDerivAt_id y))
  exact this

end SP

/-! ### Rules of differentiation -/

lemma pd_add (hf : SP f) (hg : SP g) (b : Bool) :
    pd b (fun z => f z + g z) = fun z => pd b f z + pd b g z := by
  funext z
  unfold pd
  rw [show fderiv ℝ (fun z => f z + g z) z = fderiv ℝ f z + fderiv ℝ g z from
    ((hf.hasFDerivAt z).add (hg.hasFDerivAt z)).fderiv]
  rfl

lemma pd_sub (hf : SP f) (hg : SP g) (b : Bool) :
    pd b (fun z => f z - g z) = fun z => pd b f z - pd b g z := by
  funext z
  unfold pd
  rw [show fderiv ℝ (fun z => f z - g z) z = fderiv ℝ f z - fderiv ℝ g z from
    ((hf.hasFDerivAt z).sub (hg.hasFDerivAt z)).fderiv]
  rfl

lemma pd_neg (hf : SP f) (b : Bool) : pd b (fun z => -f z) = fun z => -pd b f z := by
  funext z
  unfold pd
  rw [show fderiv ℝ (fun z => -f z) z = -fderiv ℝ f z from (hf.hasFDerivAt z).neg.fderiv]
  rfl

lemma pd_const_mul (hf : SP f) (c : ℝ) (b : Bool) :
    pd b (fun z => c * f z) = fun z => c * pd b f z := by
  funext z
  unfold pd
  rw [((hf.hasFDerivAt z).const_mul c).fderiv]
  rfl

lemma pd_mul (hf : SP f) (hg : SP g) (b : Bool) :
    pd b (fun z => f z * g z) = fun z => pd b f z * g z + f z * pd b g z := by
  funext z
  unfold pd
  rw [show fderiv ℝ (fun z => f z * g z) z = f z • fderiv ℝ g z + g z • fderiv ℝ f z from
    ((hf.hasFDerivAt z).mul (hg.hasFDerivAt z)).fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

lemma pd_sum {ι : Type*} (s : Finset ι) {F : ι → ℝ × ℝ → ℝ} (h : ∀ i ∈ s, SP (F i))
    (b : Bool) : pd b (fun z => ∑ i ∈ s, F i z) = fun z => ∑ i ∈ s, pd b (F i) z := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    funext z
    simp [pd]
  | insert a s ha ih =>
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 : ∀ i ∈ s, SP (F i) := fun i hi => h i (Finset.mem_insert_of_mem hi)
    simp only [Finset.sum_insert ha]
    rw [pd_add h1 (SP.sum s h2), ih h2]

/-- Partial derivatives commute. -/
lemma pd_comm (hf : SP f) (a b : Bool) : pd a (pd b f) = pd b (pd a f) := by
  funext z
  have h1 : ContDiff ℝ ∞ (fderiv ℝ f) := hf.smooth.fderiv_right (by simp)
  have h2 : ∀ y, HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) y) y := fun y =>
    ((h1.differentiable (by simp)) y).hasFDerivAt
  have hsym := second_derivative_symmetric (f := f) (f' := fderiv ℝ f)
    (f'' := fderiv ℝ (fderiv ℝ f) z) (fun y => hf.hasFDerivAt y) (h2 z) (dir a) (dir b)
  have e : ∀ c d : Bool, pd c (pd d f) z = fderiv ℝ (fderiv ℝ f) z (dir c) (dir d) := by
    intro c d
    have h3 : HasFDerivAt (fun y => fderiv ℝ f y (dir d))
        ((ContinuousLinearMap.apply ℝ ℝ (dir d)).comp (fderiv ℝ (fderiv ℝ f) z)) z :=
      (ContinuousLinearMap.apply ℝ ℝ (dir d)).hasFDerivAt.comp z (h2 z)
    show fderiv ℝ (fun y => fderiv ℝ f y (dir d)) z (dir c) = _
    rw [h3.fderiv]
    rfl
  rw [e, e, hsym]

lemma pdw_pd (hf : SP f) (w : List Bool) (b : Bool) : pdw w (pd b f) = pd b (pdw w f) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [pdw_cons, ih, pd_comm (hf.pdw w), pdw_cons]

lemma pdw_add (hf : SP f) (hg : SP g) (w : List Bool) :
    pdw w (fun z => f z + g z) = fun z => pdw w f z + pdw w g z := by
  induction w with
  | nil => rfl
  | cons a w ih => rw [pdw_cons, ih, pd_add (hf.pdw w) (hg.pdw w)]; rfl

lemma pdw_sub (hf : SP f) (hg : SP g) (w : List Bool) :
    pdw w (fun z => f z - g z) = fun z => pdw w f z - pdw w g z := by
  induction w with
  | nil => rfl
  | cons a w ih => rw [pdw_cons, ih, pd_sub (hf.pdw w) (hg.pdw w)]; rfl

lemma pdw_neg (hf : SP f) (w : List Bool) :
    pdw w (fun z => -f z) = fun z => -pdw w f z := by
  induction w with
  | nil => rfl
  | cons a w ih => rw [pdw_cons, ih, pd_neg (hf.pdw w)]; rfl

lemma pdw_sum {ι : Type*} (s : Finset ι) {F : ι → ℝ × ℝ → ℝ} (h : ∀ i ∈ s, SP (F i))
    (w : List Bool) : pdw w (fun z => ∑ i ∈ s, F i z) = fun z => ∑ i ∈ s, pdw w (F i) z := by
  induction w with
  | nil => rfl
  | cons a w ih => rw [pdw_cons, ih, pd_sum s (fun i hi => (h i hi).pdw w)]; rfl

/-! ### Fourier coefficients of derivatives -/

/-- The component of the frequency `k` in the direction `dir b`. -/
def kd (b : Bool) (k : ℤ × ℤ) : ℤ := bif b then k.1 else k.2

lemma fourierCoeff_pd (hf : SP f) (b : Bool) (k : ℤ × ℤ) :
    fourierCoeff (fun z => (pd b f z : ℂ)) k =
      Complex.I * (kd b k : ℂ) * fourierCoeff (fun z => (f z : ℂ)) k := by
  cases b
  · exact fourierCoeff_deriv_snd (hf.pd false).continuous_ofReal hf.per.ofReal
      (fun x y => (hf.hasDerivAt_snd x y).ofReal_comp) k
  · exact fourierCoeff_deriv_fst hf.continuous_ofReal (hf.pd true).continuous_ofReal
      hf.per.ofReal (fun x y => (hf.hasDerivAt_fst x y).ofReal_comp) k

/-- The Fourier multiplier of `pdw w`. -/
def kw (w : List Bool) (k : ℤ × ℤ) : ℂ := (w.map fun b => Complex.I * (kd b k : ℂ)).prod

lemma fourierCoeff_pdw (hf : SP f) (w : List Bool) (k : ℤ × ℤ) :
    fourierCoeff (fun z => (pdw w f z : ℂ)) k =
      kw w k * fourierCoeff (fun z => (f z : ℂ)) k := by
  induction w with
  | nil => simp [kw]
  | cons b w ih =>
    rw [pdw_cons, fourierCoeff_pd (hf.pdw w), ih]
    simp only [kw, List.map_cons, List.prod_cons]
    ring

/-! ### Integration by parts -/

lemma SP.integrableOn (h : SP f) : IntegrableOn f Q :=
  h.continuous.continuousOn.integrableOn_compact isCompact_Q

/-- The integral of a derivative of a periodic function over a period vanishes. -/
lemma integral_pd (hf : SP f) (b : Bool) : ∫ z in Q, pd b f z = 0 := by
  have h1 := fourierCoeff_pd hf b 0
  have hk : ((kd b 0 : ℤ) : ℂ) = 0 := by cases b <;> simp [kd]
  rw [hk, mul_zero, zero_mul, fourierCoeff_eq (hf.pd b).continuous_ofReal] at h1
  simp only [neg_zero, ek_zero_index, one_mul] at h1
  have h2 : ∫ z in Q, ((pd b f z : ℝ) : ℂ) = ((∫ z in Q, pd b f z : ℝ) : ℂ) := integral_ofReal
  rw [h2] at h1
  have hπ : ((((2 * π) ^ 2 : ℝ)⁻¹ : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by positivity)
  exact_mod_cast (mul_eq_zero.mp h1).resolve_left hπ

/-- Integration by parts on the period square. -/
lemma integral_pd_mul (hf : SP f) (hg : SP g) (b : Bool) :
    ∫ z in Q, pd b f z * g z = -∫ z in Q, f z * pd b g z := by
  have h1 := integral_pd (hf.mul hg) b
  rw [pd_mul hf hg, integral_add ((hf.pd b).mul hg).integrableOn
    (hf.mul (hg.pd b)).integrableOn] at h1
  linarith

/-! ### The Leibniz formula -/

/-- All ways of distributing the derivatives of a word over two factors. -/
def splits : List Bool → List (List Bool × List Bool)
  | [] => [([], [])]
  | b :: w => (splits w).map (fun p => (b :: p.1, p.2)) ++ (splits w).map (fun p => (p.1, b :: p.2))

/-- The ways of distributing the derivatives of a word over two factors in which the first
factor receives at least one derivative. -/
def nsplits : List Bool → List (List Bool × List Bool)
  | [] => []
  | b :: w => (splits w).map (fun p => (b :: p.1, p.2)) ++ (nsplits w).map (fun p => (p.1, b :: p.2))

lemma length_of_mem_splits {w : List Bool} {p : List Bool × List Bool} (hp : p ∈ splits w) :
    p.1.length + p.2.length = w.length := by
  induction w generalizing p with
  | nil =>
    simp only [splits, List.mem_singleton] at hp
    subst hp
    rfl
  | cons b w ih =>
    simp only [splits, List.mem_append, List.mem_map] at hp
    rcases hp with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
    · have := ih hq
      simp only [List.length_cons]
      omega
    · have := ih hq
      simp only [List.length_cons]
      omega

lemma length_of_mem_nsplits {w : List Bool} {p : List Bool × List Bool} (hp : p ∈ nsplits w) :
    p.1.length + p.2.length = w.length ∧ 1 ≤ p.1.length := by
  induction w generalizing p with
  | nil => simp [nsplits] at hp
  | cons b w ih =>
    simp only [nsplits, List.mem_append, List.mem_map] at hp
    rcases hp with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
    · have := length_of_mem_splits hq
      simp only [List.length_cons]
      omega
    · have := ih hq
      simp only [List.length_cons]
      omega

lemma length_splits (w : List Bool) : (splits w).length = 2 ^ w.length := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    simp only [splits, List.length_append, List.length_map, ih, List.length_cons]
    ring

lemma length_nsplits_le (w : List Bool) : (nsplits w).length ≤ 2 ^ w.length := by
  induction w with
  | nil => simp [nsplits]
  | cons b w ih =>
    simp only [nsplits, List.length_append, List.length_map, length_splits, List.length_cons]
    rw [pow_succ]
    omega

/-- A finite sum over a list of smooth periodic functions. -/
lemma SP.listSum {ι : Type*} (l : List ι) {F : ι → ℝ × ℝ → ℝ} (h : ∀ i ∈ l, SP (F i)) :
    SP (fun z => (l.map fun i => F i z).sum) := by
  induction l with
  | nil => simpa using SP.zero
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (h a List.mem_cons_self).add (ih fun i hi => h i (List.mem_cons_of_mem a hi))

lemma pd_listSum {ι : Type*} (l : List ι) {F : ι → ℝ × ℝ → ℝ} (h : ∀ i ∈ l, SP (F i))
    (b : Bool) :
    pd b (fun z => (l.map fun i => F i z).sum) = fun z => (l.map fun i => pd b (F i) z).sum := by
  induction l with
  | nil =>
    funext z
    simp [pd]
  | cons a l ih =>
    have h1 := h a List.mem_cons_self
    have h2 : ∀ i ∈ l, SP (F i) := fun i hi => h i (List.mem_cons_of_mem a hi)
    simp only [List.map_cons, List.sum_cons]
    rw [pd_add h1 (SP.listSum l h2), ih h2]

/-- **Leibniz formula** for iterated partial derivatives of a product. -/
lemma pdw_mul (hf : SP f) (hg : SP g) (w : List Bool) :
    pdw w (fun z => f z * g z) =
      fun z => ((splits w).map fun p => pdw p.1 f z * pdw p.2 g z).sum := by
  induction w with
  | nil =>
    funext z
    simp [splits]
  | cons b w ih =>
    rw [pdw_cons, ih, pd_listSum _ (fun p _ => (hf.pdw p.1).mul (hg.pdw p.2))]
    funext z
    simp only [splits, List.map_append, List.map_map, List.sum_append]
    rw [← List.sum_map_add]
    congr 1
    refine List.map_congr_left fun p _ => ?_
    simp only [Function.comp, pdw_cons]
    rw [pd_mul (hf.pdw p.1) (hg.pdw p.2)]

lemma sum_splits (G : List Bool × List Bool → ℝ) (w : List Bool) :
    ((splits w).map G).sum = G ([], w) + ((nsplits w).map G).sum := by
  induction w generalizing G with
  | nil => simp [splits, nsplits]
  | cons b w ih =>
    simp only [splits, nsplits, List.map_append, List.map_map, List.sum_append]
    have := ih (G ∘ fun p => (p.1, b :: p.2))
    simp only [Function.comp] at this ⊢
    rw [this]
    ring

/-- Leibniz formula, with the term in which all derivatives fall on the second factor
separated. -/
lemma pdw_mul' (hf : SP f) (hg : SP g) (w : List Bool) :
    pdw w (fun z => f z * g z) =
      fun z => f z * pdw w g z + ((nsplits w).map fun p => pdw p.1 f z * pdw p.2 g z).sum := by
  rw [pdw_mul hf hg]
  funext z
  exact sum_splits (fun p => pdw p.1 f z * pdw p.2 g z) w

end SQG
