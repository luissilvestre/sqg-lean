/-
`sqg.tex`, Section 12 (`s:slow`, lines 2280–2305): the vertical `C^i(E, ℂ)` jet Banach algebra
`JetC i lo hi` for the label set `E = {y : ℝ | lo ≤ |y| ∧ |y| ≤ hi}`, together with:
* factorial-weighted Banach algebra norm `‖f‖ = ∑ k, (1/k!) ‖f_k‖_∞` with exact
  submultiplicativity `‖mulJet f g‖ ≤ ‖f‖ * ‖g‖` (constant 1) and `CompleteSpace`,
* conjugation & reflection isometries (`conjJet`, `negJet`), coordinate jet `coordY`, and
  exponential jet `expJet ω` (`y ↦ exp(i ω y)`) with `‖expJet ω‖ ≤ exp |ω|`,
* `C^m` smoothness & derivative bounds for curves `g : ℝ → JetC i lo hi` on `ℝ × E`
  (`jetC_curve_contDiffOn_and_bound`) and time-dependent `C¹` curves (`jetC_curve_c1_time`),
* linear `C^i(ℝ, ℂ)` extension operator `ext1DJet` built via `SQG.StripExt.stripExtOp`.

Flat minimal import (`Sqg.Strip.Graphs.StripExt` + FTC) — zero `Sqg.Strip.Graphs` diamond risk.
-/
import Sqg.Strip.Graphs.StripExt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open Real Set Filter Topology Finset MeasureTheory
open Complex (I)
open scoped ContDiff

noncomputable section

namespace SQG.Slow

/-! ### 1. The compact two-interval label set `Eset lo hi` -/

/-- The label set `E = {y : ℝ | lo ≤ |y| ∧ |y| ≤ hi}`. -/
def Eset (lo hi : ℝ) : Set ℝ := {y : ℝ | lo ≤ |y| ∧ |y| ≤ hi}

lemma isClosed_Eset (lo hi : ℝ) : IsClosed (Eset lo hi) :=
  (isClosed_le continuous_const continuous_abs).inter (isClosed_le continuous_abs continuous_const)

lemma isCompact_Eset (lo hi : ℝ) : IsCompact (Eset lo hi) :=
  isCompact_Icc (a := -|hi|) (b := |hi|) |>.of_isClosed_subset (isClosed_Eset lo hi) fun _ hy =>
    abs_le.1 (hy.2.trans (le_abs_self hi))

instance instCompactSpaceEset (lo hi : ℝ) : CompactSpace (Eset lo hi) :=
  isCompact_iff_compactSpace.mp (isCompact_Eset lo hi)

lemma Eset_eq_union {lo hi : ℝ} (hlo : 0 < lo) :
    Eset lo hi = Icc (-hi) (-lo) ∪ Icc lo hi := by
  ext y
  simp only [Eset, Set.mem_ofPred_eq, Set.mem_union, Set.mem_Icc]
  constructor
  · rintro ⟨h1, h2⟩
    rcases le_total 0 y with hy | hy
    · rw [abs_of_nonneg hy] at h1 h2; exact Or.inr ⟨h1, h2⟩
    · rw [abs_of_nonpos hy] at h1 h2; exact Or.inl ⟨by linarith, by linarith⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · have hy : y ≤ 0 := by linarith
      rw [abs_of_nonpos hy]; exact ⟨by linarith, by linarith⟩
    · have hy : 0 ≤ y := by linarith
      rw [abs_of_nonneg hy]; exact ⟨h1, h2⟩

lemma uniqueDiffOn_Eset {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi) :
    UniqueDiffOn ℝ (Eset lo hi) := by
  intro x hx
  rw [Eset_eq_union hlo] at hx ⊢
  rcases hx with h | h
  · exact (uniqueDiffOn_Icc (by linarith : -hi < -lo) x h).mono subset_union_left
  · exact (uniqueDiffOn_Icc hlt x h).mono subset_union_right

lemma uniqueDiffOn_univ_prod_Eset {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi) :
    UniqueDiffOn ℝ ((univ : Set ℝ) ×ˢ Eset lo hi) :=
  uniqueDiffOn_univ.prod (uniqueDiffOn_Eset hlo hlt)

lemma Icc_pos_subset_Eset {lo hi : ℝ} (hlo : 0 < lo) : Icc lo hi ⊆ Eset lo hi := by
  rw [Eset_eq_union hlo]; exact subset_union_right

lemma Icc_neg_subset_Eset {lo hi : ℝ} (hlo : 0 < lo) : Icc (-hi) (-lo) ⊆ Eset lo hi := by
  rw [Eset_eq_union hlo]; exact subset_union_left

lemma neg_mem_Eset {lo hi y : ℝ} (hy : y ∈ Eset lo hi) : -y ∈ Eset lo hi := by
  simpa [Eset, abs_neg] using hy

/-- Extension by zero of a continuous map on `Eset lo hi` to `ℝ`. -/
def jetFun {lo hi : ℝ} (g : C(Eset lo hi, ℂ)) (t : ℝ) : ℂ :=
  open Classical in
  if h : t ∈ Eset lo hi then g ⟨t, h⟩ else 0

lemma jetFun_of_mem {lo hi : ℝ} (g : C(Eset lo hi, ℂ)) {t : ℝ} (ht : t ∈ Eset lo hi) :
    jetFun g t = g ⟨t, ht⟩ := by
  classical exact dite_eq_left_of_eq_true (eq_true ht)

lemma jetFun_of_not_mem {lo hi : ℝ} (g : C(Eset lo hi, ℂ)) {t : ℝ} (ht : t ∉ Eset lo hi) :
    jetFun g t = 0 := by
  classical exact dite_eq_right_of_eq_false (eq_false ht)

lemma jetFun_zero {lo hi : ℝ} (t : ℝ) : jetFun (0 : C(Eset lo hi, ℂ)) t = 0 := by
  by_cases h : t ∈ Eset lo hi
  · rw [jetFun_of_mem _ h]; rfl
  · exact jetFun_of_not_mem _ h

lemma jetFun_add {lo hi : ℝ} (g₁ g₂ : C(Eset lo hi, ℂ)) (t : ℝ) :
    jetFun (g₁ + g₂) t = jetFun g₁ t + jetFun g₂ t := by
  by_cases h : t ∈ Eset lo hi
  · rw [jetFun_of_mem _ h, jetFun_of_mem _ h, jetFun_of_mem _ h]; rfl
  · rw [jetFun_of_not_mem _ h, jetFun_of_not_mem _ h, jetFun_of_not_mem _ h, add_zero]

lemma jetFun_neg {lo hi : ℝ} (g : C(Eset lo hi, ℂ)) (t : ℝ) :
    jetFun (-g) t = -jetFun g t := by
  by_cases h : t ∈ Eset lo hi
  · rw [jetFun_of_mem _ h, jetFun_of_mem _ h]; rfl
  · rw [jetFun_of_not_mem _ h, jetFun_of_not_mem _ h, neg_zero]

lemma jetFun_sub {lo hi : ℝ} (g₁ g₂ : C(Eset lo hi, ℂ)) (t : ℝ) :
    jetFun (g₁ - g₂) t = jetFun g₁ t - jetFun g₂ t := by
  by_cases h : t ∈ Eset lo hi
  · rw [jetFun_of_mem _ h, jetFun_of_mem _ h, jetFun_of_mem _ h]; rfl
  · rw [jetFun_of_not_mem _ h, jetFun_of_not_mem _ h, jetFun_of_not_mem _ h, sub_zero]

lemma jetFun_smul {lo hi : ℝ} (c : ℂ) (g : C(Eset lo hi, ℂ)) (t : ℝ) :
    jetFun (c • g) t = c * jetFun g t := by
  by_cases h : t ∈ Eset lo hi
  · rw [jetFun_of_mem _ h, jetFun_of_mem _ h]; rfl
  · rw [jetFun_of_not_mem _ h, jetFun_of_not_mem _ h, mul_zero]

lemma jetFun_rsmul {lo hi : ℝ} (c : ℝ) (g : C(Eset lo hi, ℂ)) (t : ℝ) :
    jetFun (c • g) t = (c : ℂ) * jetFun g t := by
  by_cases h : t ∈ Eset lo hi
  · rw [jetFun_of_mem _ h, jetFun_of_mem _ h]; exact Complex.real_smul
  · rw [jetFun_of_not_mem _ h, jetFun_of_not_mem _ h, mul_zero]

lemma jetFun_continuousOn_Eset {lo hi : ℝ} (g : C(Eset lo hi, ℂ)) :
    ContinuousOn (jetFun g) (Eset lo hi) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have heq : (Eset lo hi).domRestrict (jetFun g) = g := by
    ext ⟨t, ht⟩; exact jetFun_of_mem g ht
  rw [heq]
  exact g.continuous

lemma jetFun_continuousOn_pos {lo hi : ℝ} (hlo : 0 < lo) (g : C(Eset lo hi, ℂ)) :
    ContinuousOn (jetFun g) (Icc lo hi) :=
  (jetFun_continuousOn_Eset g).mono (Icc_pos_subset_Eset hlo)

lemma jetFun_continuousOn_neg {lo hi : ℝ} (hlo : 0 < lo) (g : C(Eset lo hi, ℂ)) :
    ContinuousOn (jetFun g) (Icc (-hi) (-lo)) :=
  (jetFun_continuousOn_Eset g).mono (Icc_neg_subset_Eset hlo)

lemma jetFun_intervalIntegrable_pos {lo hi : ℝ} (hlo : 0 < lo) (g : C(Eset lo hi, ℂ))
    {a b : ℝ} (ha : a ∈ Icc lo hi) (hb : b ∈ Icc lo hi) :
    IntervalIntegrable (jetFun g) volume a b :=
  ((jetFun_continuousOn_pos hlo g).mono (uIcc_subset_Icc ha hb)).intervalIntegrable

lemma jetFun_intervalIntegrable_neg {lo hi : ℝ} (hlo : 0 < lo) (g : C(Eset lo hi, ℂ))
    {a b : ℝ} (ha : a ∈ Icc (-hi) (-lo)) (hb : b ∈ Icc (-hi) (-lo)) :
    IntervalIntegrable (jetFun g) volume a b :=
  ((jetFun_continuousOn_neg hlo g).mono (uIcc_subset_Icc ha hb)).intervalIntegrable

lemma jetFun_norm_le {lo hi : ℝ} (g : C(Eset lo hi, ℂ)) (t : ℝ) :
    ‖jetFun g t‖ ≤ ‖g‖ := by
  by_cases h : t ∈ Eset lo hi
  · rw [jetFun_of_mem g h]; exact ContinuousMap.norm_coe_le_norm g ⟨t, h⟩
  · rw [jetFun_of_not_mem g h, norm_zero]; exact norm_nonneg g

/-! ### 2. The vertical `C^i(E, ℂ)` jet Banach space `JetC i lo hi` -/

/-- The Banach space of `C^i(E, ℂ)` jets on `E = Eset lo hi`, represented as tuples
`val : Fin (i + 1) → C(Eset lo hi, ℂ)` satisfying the fundamental theorem of calculus on each
component `[lo, hi]` and `[-hi, -lo]`. -/
@[ext]
structure JetC (i : ℕ) (lo hi : ℝ) where
  val : Fin (i + 1) → C(Eset lo hi, ℂ)
  ftc_pos : ∀ (k : Fin i) {a b : ℝ}, 0 < lo → a ∈ Icc lo hi → b ∈ Icc lo hi →
    jetFun (val k.castSucc) b - jetFun (val k.castSucc) a =
      ∫ t in a..b, jetFun (val k.succ) t
  ftc_neg : ∀ (k : Fin i) {a b : ℝ}, 0 < lo → a ∈ Icc (-hi) (-lo) → b ∈ Icc (-hi) (-lo) →
    jetFun (val k.castSucc) b - jetFun (val k.castSucc) a =
      ∫ t in a..b, jetFun (val k.succ) t

namespace JetC

variable {i : ℕ} {lo hi : ℝ}

instance : Zero (JetC i lo hi) where
  zero :=
    { val := 0
      ftc_pos := fun _ _ _ _ _ _ => by simp [jetFun_zero]
      ftc_neg := fun _ _ _ _ _ _ => by simp [jetFun_zero] }

instance : Add (JetC i lo hi) where
  add f g :=
    { val := f.val + g.val
      ftc_pos := fun k a b hlo ha hb => by
        simp only [Pi.add_apply, jetFun_add]
        rw [intervalIntegral.integral_add
          (jetFun_intervalIntegrable_pos hlo (f.val k.succ) ha hb)
          (jetFun_intervalIntegrable_pos hlo (g.val k.succ) ha hb),
          ← f.ftc_pos k hlo ha hb, ← g.ftc_pos k hlo ha hb]
        ring
      ftc_neg := fun k a b hlo ha hb => by
        simp only [Pi.add_apply, jetFun_add]
        rw [intervalIntegral.integral_add
          (jetFun_intervalIntegrable_neg hlo (f.val k.succ) ha hb)
          (jetFun_intervalIntegrable_neg hlo (g.val k.succ) ha hb),
          ← f.ftc_neg k hlo ha hb, ← g.ftc_neg k hlo ha hb]
        ring }

instance : Neg (JetC i lo hi) where
  neg f :=
    { val := -f.val
      ftc_pos := fun k a b hlo ha hb => by
        simp only [Pi.neg_apply, jetFun_neg, intervalIntegral.integral_neg, ← f.ftc_pos k hlo ha hb]
        ring
      ftc_neg := fun k a b hlo ha hb => by
        simp only [Pi.neg_apply, jetFun_neg, intervalIntegral.integral_neg, ← f.ftc_neg k hlo ha hb]
        ring }

instance : Sub (JetC i lo hi) where
  sub f g :=
    { val := f.val - g.val
      ftc_pos := fun k a b hlo ha hb => by
        simp only [Pi.sub_apply, jetFun_sub]
        rw [intervalIntegral.integral_sub
          (jetFun_intervalIntegrable_pos hlo (f.val k.succ) ha hb)
          (jetFun_intervalIntegrable_pos hlo (g.val k.succ) ha hb),
          ← f.ftc_pos k hlo ha hb, ← g.ftc_pos k hlo ha hb]
        ring
      ftc_neg := fun k a b hlo ha hb => by
        simp only [Pi.sub_apply, jetFun_sub]
        rw [intervalIntegral.integral_sub
          (jetFun_intervalIntegrable_neg hlo (f.val k.succ) ha hb)
          (jetFun_intervalIntegrable_neg hlo (g.val k.succ) ha hb),
          ← f.ftc_neg k hlo ha hb, ← g.ftc_neg k hlo ha hb]
        ring }

instance : SMul ℂ (JetC i lo hi) where
  smul c f :=
    { val := c • f.val
      ftc_pos := fun k a b hlo ha hb => by
        simp only [Pi.smul_apply, jetFun_smul, intervalIntegral.integral_const_mul,
          ← f.ftc_pos k hlo ha hb]
        ring
      ftc_neg := fun k a b hlo ha hb => by
        simp only [Pi.smul_apply, jetFun_smul, intervalIntegral.integral_const_mul,
          ← f.ftc_neg k hlo ha hb]
        ring }

instance : SMul ℝ (JetC i lo hi) where
  smul c f :=
    { val := c • f.val
      ftc_pos := fun k a b hlo ha hb => by
        simp only [Pi.smul_apply, jetFun_rsmul, intervalIntegral.integral_const_mul,
          ← f.ftc_pos k hlo ha hb]
        ring
      ftc_neg := fun k a b hlo ha hb => by
        simp only [Pi.smul_apply, jetFun_rsmul, intervalIntegral.integral_const_mul,
          ← f.ftc_neg k hlo ha hb]
        ring }

@[simp] lemma zero_val (k : Fin (i + 1)) : (0 : JetC i lo hi).val k = 0 := rfl
@[simp] lemma add_val (f g : JetC i lo hi) (k : Fin (i + 1)) :
    (f + g).val k = f.val k + g.val k := rfl
@[simp] lemma neg_val (f : JetC i lo hi) (k : Fin (i + 1)) :
    (-f).val k = -f.val k := rfl
@[simp] lemma sub_val (f g : JetC i lo hi) (k : Fin (i + 1)) :
    (f - g).val k = f.val k - g.val k := rfl
@[simp] lemma smul_val (c : ℂ) (f : JetC i lo hi) (k : Fin (i + 1)) :
    (c • f).val k = c • f.val k := rfl
@[simp] lemma rsmul_val (c : ℝ) (f : JetC i lo hi) (k : Fin (i + 1)) :
    (c • f).val k = c • f.val k := rfl

/-- The factorial-weighted `C^i` Banach algebra norm `‖f‖ = ∑ k, (1/k!) ‖f_k‖_∞`. -/
def jetNorm (f : JetC i lo hi) : ℝ :=
  ∑ k : Fin (i + 1), (1 / (k.1.factorial : ℝ)) * ‖f.val k‖

lemma jetNorm_nonneg (f : JetC i lo hi) : 0 ≤ jetNorm f :=
  Finset.sum_nonneg fun k _ => by positivity

lemma jetNorm_eq_zero_iff (f : JetC i lo hi) : jetNorm f = 0 ↔ f = 0 := by
  constructor
  · intro h
    have hall : ∀ k ∈ (Finset.univ : Finset (Fin (i + 1))),
        (1 / (k.1.factorial : ℝ)) * ‖f.val k‖ = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg
        (f := fun k : Fin (i + 1) => (1 / (k.1.factorial : ℝ)) * ‖f.val k‖)
        (fun k _ => by positivity)).1 h
    ext k y
    have hk := hall k (Finset.mem_univ k)
    have hfac : (1 / (k.1.factorial : ℝ)) ≠ 0 := by positivity
    have hnk : ‖f.val k‖ = 0 := (mul_eq_zero.1 hk).resolve_left hfac
    have hfk : f.val k = 0 := norm_eq_zero.1 hnk
    rw [hfk]; rfl
  · rintro rfl
    simp [jetNorm]

lemma jetNorm_add_le (f g : JetC i lo hi) : jetNorm (f + g) ≤ jetNorm f + jetNorm g := by
  simp only [jetNorm]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  have hfac : 0 ≤ (1 / (k.1.factorial : ℝ)) := by positivity
  calc (1 / (k.1.factorial : ℝ)) * ‖(f + g).val k‖
      ≤ (1 / (k.1.factorial : ℝ)) * (‖f.val k‖ + ‖g.val k‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le _ _) hfac
    _ = (1 / (k.1.factorial : ℝ)) * ‖f.val k‖ + (1 / (k.1.factorial : ℝ)) * ‖g.val k‖ := by ring

lemma jetNorm_neg (f : JetC i lo hi) : jetNorm (-f) = jetNorm f := by
  simp [jetNorm]

lemma jetNorm_smul (c : ℂ) (f : JetC i lo hi) : jetNorm (c • f) = ‖c‖ * jetNorm f := by
  simp only [jetNorm]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smul_val, norm_smul]; ring

lemma jetNorm_rsmul (c : ℝ) (f : JetC i lo hi) : jetNorm (c • f) = ‖c‖ * jetNorm f := by
  simp only [jetNorm]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [rsmul_val, norm_smul]; ring

instance : NormedAddCommGroup (JetC i lo hi) where
  add_assoc a b c := by ext k y; exact add_assoc _ _ _
  zero_add a := by ext k y; exact zero_add _
  add_zero a := by ext k y; exact add_zero _
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by ext k y; exact neg_add_cancel _
  add_comm a b := by ext k y; exact add_comm ((a.val k) y) ((b.val k) y)
  sub_eq_add_neg a b := by ext k y; exact sub_eq_add_neg _ _
  norm := jetNorm
  dist f g := jetNorm (f - g)
  dist_self x := by
    have h0 : x - x = 0 := by ext k y; exact sub_self _
    rw [h0]; exact (jetNorm_eq_zero_iff 0).2 rfl
  dist_comm x y := by
    have h : x - y = -(y - x) := by ext k y'; exact (neg_sub _ _).symm
    rw [h, jetNorm_neg]
  dist_triangle x y z := by
    have h : x - z = (x - y) + (y - z) := by ext k y'; exact (sub_add_sub_cancel _ _ _).symm
    rw [h]; exact jetNorm_add_le _ _
  eq_of_dist_eq_zero {x y} h := by
    have h0 : x - y = 0 := (jetNorm_eq_zero_iff _).1 h
    ext k z
    have hz : (x - y).val k z = 0 := by rw [h0]; rfl
    exact sub_eq_zero.1 hz
  dist_eq x y := by
    have h : x - y = -x + y → jetNorm (x - y) = jetNorm (-x + y) := congrArg jetNorm
    have h2 : x - y = -(-x + y) := by ext k z; change x.val k z - y.val k z = -(-x.val k z + y.val k z); ring
    rw [h2, jetNorm_neg]

lemma norm_def (f : JetC i lo hi) :
    ‖f‖ = ∑ k : Fin (i + 1), (1 / (k.1.factorial : ℝ)) * ‖f.val k‖ := rfl

instance : Module ℂ (JetC i lo hi) where
  one_smul f := by ext k y; simp
  mul_smul c₁ c₂ f := by ext k y; simp [mul_assoc]
  smul_zero c := by ext k y; simp
  smul_add c f g := by ext k y; simp
  add_smul c₁ c₂ f := by ext k y; simp [add_mul]
  zero_smul f := by ext k y; simp

instance : Module ℝ (JetC i lo hi) where
  one_smul f := by ext k y; simp
  mul_smul c₁ c₂ f := by ext k y; simp [Complex.real_smul, mul_assoc]
  smul_zero c := by ext k y; simp
  smul_add c f g := by ext k y; simp [Complex.real_smul]
  add_smul c₁ c₂ f := by ext k y; simp [Complex.real_smul, add_mul]
  zero_smul f := by ext k y; simp

instance : IsScalarTower ℝ ℂ (JetC i lo hi) where
  smul_assoc r c f := by ext k y; simp [Complex.real_smul, mul_assoc]

instance : NormedSpace ℂ (JetC i lo hi) where
  norm_smul_le c f := le_of_eq (jetNorm_smul c f)

instance : NormedSpace ℝ (JetC i lo hi) where
  norm_smul_le c f := le_of_eq (jetNorm_rsmul c f)

lemma val_norm_le (f : JetC i lo hi) (k : Fin (i + 1)) :
    ‖f.val k‖ ≤ (k.1.factorial : ℝ) * ‖f‖ := by
  have h1 : (1 / (k.1.factorial : ℝ)) * ‖f.val k‖ ≤ ‖f‖ :=
    Finset.single_le_sum (f := fun j : Fin (i + 1) => (1 / (j.1.factorial : ℝ)) * ‖f.val j‖)
      (fun j _ => by positivity) (Finset.mem_univ k)
  have hfac : 0 < (k.1.factorial : ℝ) := Nat.cast_pos.2 (Nat.factorial_pos _)
  have h2 := mul_le_mul_of_nonneg_left h1 hfac.le
  rwa [← mul_assoc, mul_one_div_cancel hfac.ne', one_mul] at h2

lemma apply_norm_le (f : JetC i lo hi) (k : Fin (i + 1)) (y : Eset lo hi) :
    ‖f.val k y‖ ≤ (k.1.factorial : ℝ) * ‖f‖ :=
  (ContinuousMap.norm_coe_le_norm (f.val k) y).trans (val_norm_le f k)

lemma jetFun_norm_le_jet (f : JetC i lo hi) (k : Fin (i + 1)) (t : ℝ) :
    ‖jetFun (f.val k) t‖ ≤ (k.1.factorial : ℝ) * ‖f‖ :=
  (jetFun_norm_le (f.val k) t).trans (val_norm_le f k)

/-- Completeness of `JetC i lo hi`: Cauchy sequences converge coordinatewise in `C(Eset lo hi, ℂ)`
and uniform convergence passes inside the FTC interval integrals. -/
instance : CompleteSpace (JetC i lo hi) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  have hcauchy_k : ∀ k : Fin (i + 1), CauchySeq (fun n => (u n).val k) := by
    intro k
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    have hfac : 0 < (k.1.factorial : ℝ) := Nat.cast_pos.2 (Nat.factorial_pos _)
    obtain ⟨N, hN⟩ := hu (ε / (k.1.factorial : ℝ)) (div_pos hε hfac)
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [dist_eq_norm]
    calc ‖(u m).val k - (u n).val k‖
        = ‖(u m - u n).val k‖ := rfl
      _ ≤ (k.1.factorial : ℝ) * ‖u m - u n‖ := val_norm_le _ k
      _ = (k.1.factorial : ℝ) * dist (u m) (u n) := by rw [dist_eq_norm]
      _ < (k.1.factorial : ℝ) * (ε / (k.1.factorial : ℝ)) :=
          mul_lt_mul_of_pos_left (hN m hm n hn) hfac
      _ = ε := mul_div_cancel₀ ε hfac.ne'
  choose g hg using fun k => cauchySeq_tendsto_of_complete (hcauchy_k k)
  have hlim_int : ∀ (k : Fin i) (a b : ℝ)
      (hsub : uIcc a b ⊆ Eset lo hi),
      Tendsto (fun n => ∫ t in a..b, jetFun ((u n).val k.succ) t) atTop
        (𝓝 (∫ t in a..b, jetFun (g k.succ) t)) := by
    intro k a b hsub
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hlen : 0 < |b - a| + 1 := by positivity
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 (hg k.succ) (ε / (|b - a| + 1)) (div_pos hε hlen)
    refine ⟨N, fun n hn => ?_⟩
    rw [dist_eq_norm]
    have hdiff_int : IntervalIntegrable (fun t => jetFun ((u n).val k.succ) t - jetFun (g k.succ) t)
        volume a b := by
      have h1 : IntervalIntegrable (jetFun ((u n).val k.succ)) volume a b :=
        ((jetFun_continuousOn_Eset _).mono hsub).intervalIntegrable
      have h2 : IntervalIntegrable (jetFun (g k.succ)) volume a b :=
        ((jetFun_continuousOn_Eset _).mono hsub).intervalIntegrable
      exact h1.sub h2
    rw [← intervalIntegral.integral_sub
      (((jetFun_continuousOn_Eset _).mono hsub).intervalIntegrable)
      (((jetFun_continuousOn_Eset _).mono hsub).intervalIntegrable)]
    have hbd : ∀ t ∈ uIoc a b,
        ‖jetFun ((u n).val k.succ) t - jetFun (g k.succ) t‖ ≤ ε / (|b - a| + 1) := by
      intro t ht
      have htm : t ∈ Eset lo hi := hsub (uIoc_subset_uIcc ht)
      rw [jetFun_of_mem _ htm, jetFun_of_mem _ htm]
      calc ‖(u n).val k.succ ⟨t, htm⟩ - g k.succ ⟨t, htm⟩‖
          ≤ ‖(u n).val k.succ - g k.succ‖ := ContinuousMap.norm_coe_le_norm _ _
        _ = dist ((u n).val k.succ) (g k.succ) := (dist_eq_norm _ _).symm
        _ ≤ ε / (|b - a| + 1) := (hN n hn).le
    calc ‖∫ t in a..b, (jetFun ((u n).val k.succ) t - jetFun (g k.succ) t)‖
        ≤ (ε / (|b - a| + 1)) * |b - a| :=
          intervalIntegral.norm_integral_le_of_norm_le_const hbd
      _ < (ε / (|b - a| + 1)) * (|b - a| + 1) :=
          mul_lt_mul_of_pos_left (by linarith) (div_pos hε hlen)
      _ = ε := div_mul_cancel₀ ε hlen.ne'
  have hlim_pt : ∀ (k : Fin (i + 1)) (t : ℝ), t ∈ Eset lo hi →
      Tendsto (fun n => jetFun ((u n).val k) t) atTop (𝓝 (jetFun (g k) t)) := by
    intro k t ht
    simp_rw [jetFun_of_mem _ ht]
    exact (continuous_eval_const (⟨t, ht⟩ : Eset lo hi)).continuousAt.tendsto.comp (hg k)
  let f : JetC i lo hi :=
    { val := g
      ftc_pos := fun k a b hlo ha hb => by
        have hsub : uIcc a b ⊆ Eset lo hi :=
          (uIcc_subset_Icc ha hb).trans (Icc_pos_subset_Eset hlo)
        have h1 := (hlim_pt k.castSucc b (Icc_pos_subset_Eset hlo hb)).sub
          (hlim_pt k.castSucc a (Icc_pos_subset_Eset hlo ha))
        have h2 := hlim_int k a b hsub
        have heq : (fun n => jetFun ((u n).val k.castSucc) b - jetFun ((u n).val k.castSucc) a) =
            fun n => ∫ t in a..b, jetFun ((u n).val k.succ) t :=
          funext fun n => (u n).ftc_pos k hlo ha hb
        rw [heq] at h1
        exact tendsto_nhds_unique h1 h2
      ftc_neg := fun k a b hlo ha hb => by
        have hsub : uIcc a b ⊆ Eset lo hi :=
          (uIcc_subset_Icc ha hb).trans (Icc_neg_subset_Eset hlo)
        have h1 := (hlim_pt k.castSucc b (Icc_neg_subset_Eset hlo hb)).sub
          (hlim_pt k.castSucc a (Icc_neg_subset_Eset hlo ha))
        have h2 := hlim_int k a b hsub
        have heq : (fun n => jetFun ((u n).val k.castSucc) b - jetFun ((u n).val k.castSucc) a) =
            fun n => ∫ t in a..b, jetFun ((u n).val k.succ) t :=
          funext fun n => (u n).ftc_neg k hlo ha hb
        rw [heq] at h1
        exact tendsto_nhds_unique h1 h2 }
  refine ⟨f, ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hpi : Tendsto (fun n (k : Fin (i + 1)) => ‖(u n).val k - g k‖) atTop (𝓝 0) :=
    tendsto_pi_nhds.2 fun k => tendsto_iff_norm_sub_tendsto_zero.1 (hg k)
  have hsum_cont : Continuous (fun w : Fin (i + 1) → ℝ =>
      ∑ k : Fin (i + 1), (1 / (k.1.factorial : ℝ)) * w k) := by fun_prop
  have hsum_tend := hsum_cont.continuousAt.tendsto.comp hpi
  simpa [Function.comp_def, norm_def, f] using hsum_tend

/-- Continuous linear point evaluation `f ↦ f.val k y`. -/
def evalCLM (k : Fin (i + 1)) (y : Eset lo hi) : JetC i lo hi →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    ({ toFun := fun f => f.val k y
       map_add' := fun _ _ => rfl
       map_smul' := fun _ _ => rfl } : JetC i lo hi →ₗ[ℂ] ℂ)
    (k.1.factorial : ℝ) (fun f => apply_norm_le f k y)

@[simp] lemma evalCLM_apply (k : Fin (i + 1)) (y : Eset lo hi) (f : JetC i lo hi) :
    evalCLM k y f = f.val k y := rfl

/-- Truncation `JetC (i + 1) →L[ℂ] JetC i` dropping the top derivative (norm `≤ 1`). -/
def truncCLM : JetC (i + 1) lo hi →L[ℂ] JetC i lo hi :=
  LinearMap.mkContinuous
    ({ toFun := fun f =>
        { val := fun k => f.val k.castSucc
          ftc_pos := fun k _ _ hlo ha hb => f.ftc_pos k.castSucc hlo ha hb
          ftc_neg := fun k _ _ hlo ha hb => f.ftc_neg k.castSucc hlo ha hb }
       map_add' := fun _ _ => by ext k y; rfl
       map_smul' := fun _ _ => by ext k y; rfl } : JetC (i + 1) lo hi →ₗ[ℂ] JetC i lo hi)
    1
    (fun f => by
      rw [one_mul, norm_def, norm_def]
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      conv_rhs => rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc]
      have hlast : 0 ≤ (1 / ((Fin.last (i + 1)).1.factorial : ℝ)) * ‖f.val (Fin.last (i + 1))‖ :=
        by positivity
      exact le_add_of_nonneg_right hlast)

@[simp] lemma truncCLM_val (f : JetC (i + 1) lo hi) (k : Fin (i + 1)) :
    (truncCLM f).val k = f.val k.castSucc := rfl

lemma truncCLM_norm_le (f : JetC (i + 1) lo hi) : ‖truncCLM f‖ ≤ ‖f‖ := by
  simpa using truncCLM.le_opNorm f |>.trans
    (mul_le_mul_of_nonneg_right (LinearMap.mkContinuous_norm_le _ zero_le_one _) (norm_nonneg f))

/-- Vertical derivative shift `JetC (i + 1) →L[ℂ] JetC i` (`k ↦ f_{k+1}`, norm `≤ i + 1`). -/
def shiftCLM : JetC (i + 1) lo hi →L[ℂ] JetC i lo hi :=
  LinearMap.mkContinuous
    ({ toFun := fun f =>
        { val := fun k => f.val k.succ
          ftc_pos := fun k _ _ hlo ha hb => f.ftc_pos k.succ hlo ha hb
          ftc_neg := fun k _ _ hlo ha hb => f.ftc_neg k.succ hlo ha hb }
       map_add' := fun _ _ => by ext k y; rfl
       map_smul' := fun _ _ => by ext k y; rfl } : JetC (i + 1) lo hi →ₗ[ℂ] JetC i lo hi)
    ((i + 1 : ℕ) : ℝ)
    (fun f => by
      rw [norm_def, norm_def, Finset.mul_sum]
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      conv_rhs => rw [Fin.sum_univ_succ]
      have h0 : 0 ≤ ((i + 1 : ℕ) : ℝ) * ((1 / ((0 : Fin (i + 2)).1.factorial : ℝ)) * ‖f.val 0‖) :=
        by positivity
      have hsum : ∑ k : Fin (i + 1), (1 / (k.1.factorial : ℝ)) * ‖f.val k.succ‖ ≤
          ∑ k : Fin (i + 1), ((i + 1 : ℕ) : ℝ) *
            ((1 / (k.succ.1.factorial : ℝ)) * ‖f.val k.succ‖) := by
        refine Finset.sum_le_sum fun k _ => ?_
        have hfac : (k.succ.1.factorial : ℝ) = ((k.1 + 1 : ℕ) : ℝ) * (k.1.factorial : ℝ) := by
          simp [Nat.factorial_succ]
        have hk_le : ((k.1 + 1 : ℕ) : ℝ) ≤ ((i + 1 : ℕ) : ℝ) := by exact_mod_cast k.2
        have hfac_pos : 0 < (k.1.factorial : ℝ) := Nat.cast_pos.2 (Nat.factorial_pos _)
        have hk1_pos : 0 < ((k.1 + 1 : ℕ) : ℝ) := by positivity
        rw [hfac]
        have hratio : 1 / (k.1.factorial : ℝ) ≤
            ((i + 1 : ℕ) : ℝ) * (1 / (((k.1 + 1 : ℕ) : ℝ) * (k.1.factorial : ℝ))) := by
          rw [mul_one_div, div_le_div_iff₀ hfac_pos (mul_pos hk1_pos hfac_pos)]
          nlinarith
        calc (1 / (k.1.factorial : ℝ)) * ‖f.val k.succ‖
            ≤ (((i + 1 : ℕ) : ℝ) * (1 / (((k.1 + 1 : ℕ) : ℝ) * (k.1.factorial : ℝ)))) *
                ‖f.val k.succ‖ :=
              mul_le_mul_of_nonneg_right hratio (norm_nonneg _)
          _ = ((i + 1 : ℕ) : ℝ) *
                ((1 / (((k.1 + 1 : ℕ) : ℝ) * (k.1.factorial : ℝ))) * ‖f.val k.succ‖) := by ring
      exact hsum.trans (le_add_of_nonneg_left h0))

@[simp] lemma shiftCLM_val (f : JetC (i + 1) lo hi) (k : Fin (i + 1)) :
    (shiftCLM f).val k = f.val k.succ := rfl

lemma shiftCLM_norm_le (f : JetC (i + 1) lo hi) :
    ‖shiftCLM f‖ ≤ ((i + 1 : ℕ) : ℝ) * ‖f‖ :=
  (shiftCLM.le_opNorm f).trans
    (mul_le_mul_of_nonneg_right
      (LinearMap.mkContinuous_norm_le _ (Nat.cast_nonneg _) _) (norm_nonneg f))

/-! ### 3. Vertical differentiability & submultiplicative Banach algebra product `mulJet` -/

lemma hasDerivWithinAt_pos (f : JetC i lo hi) (hlo : 0 < lo) (k : Fin i)
    {y : ℝ} (hy : y ∈ Icc lo hi) :
    HasDerivWithinAt (jetFun (f.val k.castSucc)) (jetFun (f.val k.succ) y) (Icc lo hi) y := by
  have hcont : ContinuousOn (jetFun (f.val k.succ)) (Icc lo hi) :=
    jetFun_continuousOn_pos hlo (f.val k.succ)
  rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.1 (hcont y hy) c hc
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  refine ⟨δ, hδ, fun z hz hzm => ?_⟩
  have hdiff : jetFun (f.val k.castSucc) z - jetFun (f.val k.castSucc) y -
      (z - y) • jetFun (f.val k.succ) y =
      ∫ t in y..z, (jetFun (f.val k.succ) t - jetFun (f.val k.succ) y) := by
    rw [f.ftc_pos k hlo hy hzm,
      intervalIntegral.integral_sub (jetFun_intervalIntegrable_pos hlo (f.val k.succ) hy hzm)
        intervalIntegrable_const,
      intervalIntegral.integral_const]
  rw [hdiff]
  have hbd : ∀ t ∈ uIoc y z, ‖jetFun (f.val k.succ) t - jetFun (f.val k.succ) y‖ ≤ c := by
    intro t ht
    have htm : t ∈ Icc lo hi := uIcc_subset_Icc hy hzm (uIoc_subset_uIcc ht)
    have htd : dist t y < δ := by
      rw [Real.dist_eq] at hz ⊢
      have h1 : |t - y| ≤ |z - y| := by
        rw [Set.mem_uIoc] at ht
        rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
        · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
      exact h1.trans_lt hz
    exact (dist_eq_norm (jetFun (f.val k.succ) t) (jetFun (f.val k.succ) y) ▸ hball htm htd).le
  simpa [Real.norm_eq_abs, mul_comm] using intervalIntegral.norm_integral_le_of_norm_le_const hbd

lemma hasDerivWithinAt_neg (f : JetC i lo hi) (hlo : 0 < lo) (k : Fin i)
    {y : ℝ} (hy : y ∈ Icc (-hi) (-lo)) :
    HasDerivWithinAt (jetFun (f.val k.castSucc)) (jetFun (f.val k.succ) y) (Icc (-hi) (-lo)) y := by
  have hcont : ContinuousOn (jetFun (f.val k.succ)) (Icc (-hi) (-lo)) :=
    jetFun_continuousOn_neg hlo (f.val k.succ)
  rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.1 (hcont y hy) c hc
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  refine ⟨δ, hδ, fun z hz hzm => ?_⟩
  have hdiff : jetFun (f.val k.castSucc) z - jetFun (f.val k.castSucc) y -
      (z - y) • jetFun (f.val k.succ) y =
      ∫ t in y..z, (jetFun (f.val k.succ) t - jetFun (f.val k.succ) y) := by
    rw [f.ftc_neg k hlo hy hzm,
      intervalIntegral.integral_sub (jetFun_intervalIntegrable_neg hlo (f.val k.succ) hy hzm)
        intervalIntegrable_const,
      intervalIntegral.integral_const]
  rw [hdiff]
  have hbd : ∀ t ∈ uIoc y z, ‖jetFun (f.val k.succ) t - jetFun (f.val k.succ) y‖ ≤ c := by
    intro t ht
    have htm : t ∈ Icc (-hi) (-lo) := uIcc_subset_Icc hy hzm (uIoc_subset_uIcc ht)
    have htd : dist t y < δ := by
      rw [Real.dist_eq] at hz ⊢
      have h1 : |t - y| ≤ |z - y| := by
        rw [Set.mem_uIoc] at ht
        rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
        · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
      exact h1.trans_lt hz
    exact (dist_eq_norm (jetFun (f.val k.succ) t) (jetFun (f.val k.succ) y) ▸ hball htm htd).le
  simpa [Real.norm_eq_abs, mul_comm] using intervalIntegral.norm_integral_le_of_norm_le_const hbd

lemma hasDerivWithinAt_Eset (f : JetC i lo hi) (hlo : 0 < lo) (k : Fin i)
    {y : ℝ} (hy : y ∈ Eset lo hi) :
    HasDerivWithinAt (jetFun (f.val k.castSucc)) (jetFun (f.val k.succ) y) (Eset lo hi) y := by
  rw [Eset_eq_union hlo] at hy ⊢
  rcases hy with hneg | hpos
  · have h1 := f.hasDerivWithinAt_neg hlo k hneg
    have hnhds : Icc (-hi) (-lo) ∈ 𝓝[Icc (-hi) (-lo) ∪ Icc lo hi] y := by
      refine mem_nhdsWithin.2 ⟨Iio 0, isOpen_Iio, show y < 0 by linarith [hneg.2, hlo], fun z hz => ?_⟩
      rcases hz.2 with hz1 | hz2
      · exact hz1
      · exfalso; have hzl : z < 0 := hz.1; linarith [hz2.1, hlo]
    exact h1.mono_of_mem_nhdsWithin hnhds
  · have h1 := f.hasDerivWithinAt_pos hlo k hpos
    have hnhds : Icc lo hi ∈ 𝓝[Icc (-hi) (-lo) ∪ Icc lo hi] y := by
      refine mem_nhdsWithin.2 ⟨Ioi 0, isOpen_Ioi, show 0 < y by linarith [hpos.1, hlo], fun z hz => ?_⟩
      rcases hz.2 with hz1 | hz2
      · exfalso; have hzg : 0 < z := hz.1; linarith [hz1.2, hlo]
      · exact hz2
    exact h1.mono_of_mem_nhdsWithin hnhds

/-- Helper: FTC on an interval `[a, b]` or `[b, a]` inside `Icc c d` from `HasDerivWithinAt`. -/
private lemma integral_eq_sub_of_hasDerivWithinAt_Icc {c d a b : ℝ} {F F' : ℝ → ℂ}
    (ha : a ∈ Icc c d) (hb : b ∈ Icc c d)
    (hder : ∀ t ∈ Icc c d, HasDerivWithinAt F (F' t) (Icc c d) t)
    (hcont : ContinuousOn F' (Icc c d)) :
    F b - F a = ∫ t in a..b, F' t := by
  rcases le_total a b with hab | hba
  · have hsub : Icc a b ⊆ Icc c d := Icc_subset_Icc ha.1 hb.2
    have h1 : ∀ t ∈ Ioo a b, HasDerivAt F (F' t) t := fun t ht =>
      (hder t (hsub ⟨ht.1.le, ht.2.le⟩)).hasDerivAt
        (Icc_mem_nhds (lt_of_le_of_lt ha.1 ht.1) (lt_of_lt_of_le ht.2 hb.2))
    have hFc : ContinuousOn F (Icc a b) := fun t ht =>
      (hder t (hsub ht)).continuousWithinAt.mono hsub
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hFc h1
      ((hcont.mono (uIcc_subset_Icc ha hb)).intervalIntegrable)).symm
  · have hsub : Icc b a ⊆ Icc c d := Icc_subset_Icc hb.1 ha.2
    have h1 : ∀ t ∈ Ioo b a, HasDerivAt F (F' t) t := fun t ht =>
      (hder t (hsub ⟨ht.1.le, ht.2.le⟩)).hasDerivAt
        (Icc_mem_nhds (lt_of_le_of_lt hb.1 ht.1) (lt_of_lt_of_le ht.2 ha.2))
    have hFc : ContinuousOn F (Icc b a) := fun t ht =>
      (hder t (hsub ht)).continuousWithinAt.mono hsub
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hba hFc h1
      ((hcont.mono (uIcc_subset_Icc hb ha)).intervalIntegrable)
    rw [intervalIntegral.integral_symm b a, hint]
    ring

/-- Leibniz product formula for two jets at order `k`. -/
private def leibnizVal (f g : JetC i lo hi) (k : Fin (i + 1)) : C(Eset lo hi, ℂ) :=
  ∑ j : Fin (k.1 + 1),
    ((k.1.choose j.1 : ℂ) • (f.val ⟨j.1, lt_of_lt_of_le j.2 k.2⟩ *
      g.val ⟨k.1 - j.1, lt_of_le_of_lt (Nat.sub_le _ _) k.2⟩))

private lemma jetFun_leibnizVal (f g : JetC i lo hi) (k : Fin (i + 1)) (t : ℝ) :
    jetFun (leibnizVal f g k) t =
      ∑ j : Fin (k.1 + 1), (k.1.choose j.1 : ℂ) *
        jetFun (f.val ⟨j.1, lt_of_lt_of_le j.2 k.2⟩) t *
        jetFun (g.val ⟨k.1 - j.1, lt_of_le_of_lt (Nat.sub_le _ _) k.2⟩) t := by
  by_cases ht : t ∈ Eset lo hi
  · rw [jetFun_of_mem _ ht]
    simp only [leibnizVal, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
      Pi.smul_apply, FunLike.coe_mul, Pi.mul_apply, smul_eq_mul, jetFun_of_mem _ ht, mul_assoc]
  · rw [jetFun_of_not_mem _ ht]
    exact (Finset.sum_eq_zero fun j _ => by rw [jetFun_of_not_mem _ ht, mul_zero, zero_mul]).symm

/-- Algebraic Pascal identity for differentiating a Leibniz sum. -/
private lemma leibniz_deriv_sum {α : ℕ → ℂ} {β : ℕ → ℂ} (k : ℕ) :
    ∑ j ∈ Finset.range (k + 1),
      ((k.choose j : ℂ) * (α (j + 1) * β (k - j) + α j * β (k - j + 1))) =
    ∑ j ∈ Finset.range (k + 2),
      (((k + 1).choose j : ℂ) * (α j * β (k + 1 - j))) := by
  have h1 : ∑ j ∈ Finset.range (k + 1),
      ((k.choose j : ℂ) * (α (j + 1) * β (k - j) + α j * β (k - j + 1))) =
      (∑ j ∈ Finset.range (k + 1), (k.choose j : ℂ) * (α (j + 1) * β (k - j))) +
      (∑ j ∈ Finset.range (k + 1), (k.choose j : ℂ) * (α j * β (k - j + 1))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [h1]
  have hshift : ∑ j ∈ Finset.range (k + 1), (k.choose j : ℂ) * (α (j + 1) * β (k - j)) =
      ∑ j ∈ Finset.range (k + 2),
        (if j = 0 then (0 : ℂ) else (k.choose (j - 1) : ℂ) * (α j * β (k + 1 - j))) := by
    symm
    rw [Finset.sum_range_succ']
    simp only [↓reduceIte, add_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.succ_sub_succ_eq_sub, Nat.sub_zero]
  have hpad : ∑ j ∈ Finset.range (k + 1), (k.choose j : ℂ) * (α j * β (k - j + 1)) =
      ∑ j ∈ Finset.range (k + 2),
        (if j = k + 1 then (0 : ℂ) else (k.choose j : ℂ) * (α j * β (k + 1 - j))) := by
    symm
    rw [Finset.sum_range_succ]
    simp only [↓reduceIte, add_zero]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjlt : j < k + 1 := Finset.mem_range.1 hj
    rw [ite_eq_right_iff.2 (fun h => absurd h hjlt.ne), Nat.sub_add_comm (Nat.le_of_lt_succ hjlt)]
  rw [hshift, hpad, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases eq_or_ne j 0 with rfl | hj0
  · simp
  · rcases eq_or_ne j (k + 1) with rfl | hjk
    · simp
    · simp only [hj0, hjk, ↓reduceIte]
      have hjp : (j - 1) + 1 = j := Nat.sub_add_cancel (Nat.pos_of_ne_zero hj0)
      have hpas : ((k + 1).choose j : ℂ) = (k.choose (j - 1) : ℂ) + (k.choose j : ℂ) := by
        have hnat : (k + 1).choose ((j - 1) + 1) = k.choose (j - 1) + k.choose ((j - 1) + 1) :=
          Nat.choose_succ_succ k (j - 1)
        rw [hjp] at hnat
        exact_mod_cast hnat
      rw [hpas]; ring

/-- Product of two `C^i(E, ℂ)` jets via Leibniz's rule. -/
def mulJet (f g : JetC i lo hi) : JetC i lo hi where
  val := leibnizVal f g
  ftc_pos := fun k a b hlo ha hb => by
    refine integral_eq_sub_of_hasDerivWithinAt_Icc ha hb (fun t ht => ?_)
      (jetFun_continuousOn_pos hlo (leibnizVal f g k.succ))
    have hterm : ∀ j : Fin (k.1 + 1),
        HasDerivWithinAt
          (fun s => (k.1.choose j.1 : ℂ) *
            jetFun (f.val ⟨j.1, lt_of_lt_of_le j.2 k.castSucc.2⟩) s *
            jetFun (g.val ⟨k.1 - j.1, lt_of_le_of_lt (Nat.sub_le _ _) k.castSucc.2⟩) s)
          ((k.1.choose j.1 : ℂ) *
            (jetFun (f.val ⟨j.1 + 1, by omega⟩) t *
              jetFun (g.val ⟨k.1 - j.1, by omega⟩) t +
             jetFun (f.val ⟨j.1, by omega⟩) t *
              jetFun (g.val ⟨k.1 - j.1 + 1, by omega⟩) t))
          (Icc lo hi) t := by
      intro j
      have hf := f.hasDerivWithinAt_pos hlo ⟨j.1, by omega⟩ ht
      have hg := g.hasDerivWithinAt_pos hlo ⟨k.1 - j.1, by omega⟩ ht
      have hmul := (hf.mul hg).const_mul (k.1.choose j.1 : ℂ)
      have hfun : ∀ s, (k.1.choose j.1 : ℂ) *
            jetFun (f.val ⟨j.1, lt_of_lt_of_le j.2 k.castSucc.2⟩) s *
            jetFun (g.val ⟨k.1 - j.1, lt_of_le_of_lt (Nat.sub_le _ _) k.castSucc.2⟩) s =
          (k.1.choose j.1 : ℂ) *
            (jetFun (f.val (⟨j.1, by omega⟩ : Fin i).castSucc) s *
             jetFun (g.val (⟨k.1 - j.1, by omega⟩ : Fin i).castSucc) s) := fun s => by
        simp only [Fin.castSucc_mk]; ring
      have hder_eq : (k.1.choose j.1 : ℂ) *
            (jetFun (f.val (⟨j.1, by omega⟩ : Fin i).succ) t *
              jetFun (g.val (⟨k.1 - j.1, by omega⟩ : Fin i).castSucc) t +
             jetFun (f.val (⟨j.1, by omega⟩ : Fin i).castSucc) t *
              jetFun (g.val (⟨k.1 - j.1, by omega⟩ : Fin i).succ) t) =
          (k.1.choose j.1 : ℂ) *
            (jetFun (f.val ⟨j.1 + 1, by omega⟩) t *
              jetFun (g.val ⟨k.1 - j.1, by omega⟩) t +
             jetFun (f.val ⟨j.1, by omega⟩) t *
              jetFun (g.val ⟨k.1 - j.1 + 1, by omega⟩) t) := by
        simp only [Fin.castSucc_mk, Fin.succ_mk]
      rw [← hder_eq]
      exact hmul.congr (fun s _ => hfun s) (hfun t)
    have hsum := HasDerivWithinAt.sum fun j (_ : j ∈ Finset.univ) => hterm j
    have hderiv_eq : (∑ j : Fin (k.1 + 1), (k.1.choose j.1 : ℂ) *
        (jetFun (f.val ⟨j.1 + 1, by omega⟩) t * jetFun (g.val ⟨k.1 - j.1, by omega⟩) t +
         jetFun (f.val ⟨j.1, by omega⟩) t * jetFun (g.val ⟨k.1 - j.1 + 1, by omega⟩) t)) =
        jetFun (leibnizVal f g k.succ) t := by
      rw [jetFun_leibnizVal f g k.succ t]
      let α : ℕ → ℂ := fun n => if h : n < i + 1 then jetFun (f.val ⟨n, h⟩) t else 0
      let β : ℕ → ℂ := fun n => if h : n < i + 1 then jetFun (g.val ⟨n, h⟩) t else 0
      have hlhs : (∑ j : Fin (k.1 + 1), (k.1.choose j.1 : ℂ) *
          (jetFun (f.val ⟨j.1 + 1, by omega⟩) t * jetFun (g.val ⟨k.1 - j.1, by omega⟩) t +
           jetFun (f.val ⟨j.1, by omega⟩) t * jetFun (g.val ⟨k.1 - j.1 + 1, by omega⟩) t)) =
          ∑ j ∈ Finset.range (k.1 + 1),
            ((k.1.choose j : ℂ) * (α (j + 1) * β (k.1 - j) + α j * β (k.1 - j + 1))) := by
        rw [← Fin.sum_univ_eq_sum_range (fun j => (k.1.choose j : ℂ) * (α (j + 1) * β (k.1 - j) + α j * β (k.1 - j + 1))) (k.1 + 1)]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [α, β, show j.1 + 1 < i + 1 by omega, show k.1 - j.1 < i + 1 by omega,
          show j.1 < i + 1 by omega, show k.1 - j.1 + 1 < i + 1 by omega, ↓reduceDIte]
      have hrhs : (∑ j : Fin (k.succ.1 + 1), (k.succ.1.choose j.1 : ℂ) *
          jetFun (f.val ⟨j.1, lt_of_lt_of_le j.2 k.succ.2⟩) t *
          jetFun (g.val ⟨k.succ.1 - j.1, lt_of_le_of_lt (Nat.sub_le _ _) k.succ.2⟩) t) =
          ∑ j ∈ Finset.range (k.1 + 2),
            (((k.1 + 1).choose j : ℂ) * (α j * β (k.1 + 1 - j))) := by
        change (∑ j : Fin (k.1 + 2), _) = _
        rw [← Fin.sum_univ_eq_sum_range (fun j => ((k.1 + 1).choose j : ℂ) * (α j * β (k.1 + 1 - j))) (k.1 + 2)]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [α, β, Fin.val_succ, show j.1 < i + 1 by omega,
          show k.1 + 1 - j.1 < i + 1 by omega, ↓reduceDIte, mul_assoc]
      rw [hlhs, hrhs, leibniz_deriv_sum k.1]
    rw [← hderiv_eq]
    exact hsum.congr
      (fun s _ => by rw [Finset.sum_apply]; exact jetFun_leibnizVal f g k.castSucc s)
      (by rw [Finset.sum_apply]; exact jetFun_leibnizVal f g k.castSucc t)
  ftc_neg := fun k a b hlo ha hb => by
    refine integral_eq_sub_of_hasDerivWithinAt_Icc ha hb (fun t ht => ?_)
      (jetFun_continuousOn_neg hlo (leibnizVal f g k.succ))
    have hterm : ∀ j : Fin (k.1 + 1),
        HasDerivWithinAt
          (fun s => (k.1.choose j.1 : ℂ) *
            jetFun (f.val ⟨j.1, lt_of_lt_of_le j.2 k.castSucc.2⟩) s *
            jetFun (g.val ⟨k.1 - j.1, lt_of_le_of_lt (Nat.sub_le _ _) k.castSucc.2⟩) s)
          ((k.1.choose j.1 : ℂ) *
            (jetFun (f.val ⟨j.1 + 1, by omega⟩) t *
              jetFun (g.val ⟨k.1 - j.1, by omega⟩) t +
             jetFun (f.val ⟨j.1, by omega⟩) t *
              jetFun (g.val ⟨k.1 - j.1 + 1, by omega⟩) t))
          (Icc (-hi) (-lo)) t := by
      intro j
      have hf := f.hasDerivWithinAt_neg hlo ⟨j.1, by omega⟩ ht
      have hg := g.hasDerivWithinAt_neg hlo ⟨k.1 - j.1, by omega⟩ ht
      have hmul := (hf.mul hg).const_mul (k.1.choose j.1 : ℂ)
      have hfun : ∀ s, (k.1.choose j.1 : ℂ) *
            jetFun (f.val ⟨j.1, lt_of_lt_of_le j.2 k.castSucc.2⟩) s *
            jetFun (g.val ⟨k.1 - j.1, lt_of_le_of_lt (Nat.sub_le _ _) k.castSucc.2⟩) s =
          (k.1.choose j.1 : ℂ) *
            (jetFun (f.val (⟨j.1, by omega⟩ : Fin i).castSucc) s *
             jetFun (g.val (⟨k.1 - j.1, by omega⟩ : Fin i).castSucc) s) := fun s => by
        simp only [Fin.castSucc_mk]; ring
      have hder_eq : (k.1.choose j.1 : ℂ) *
            (jetFun (f.val (⟨j.1, by omega⟩ : Fin i).succ) t *
              jetFun (g.val (⟨k.1 - j.1, by omega⟩ : Fin i).castSucc) t +
             jetFun (f.val (⟨j.1, by omega⟩ : Fin i).castSucc) t *
              jetFun (g.val (⟨k.1 - j.1, by omega⟩ : Fin i).succ) t) =
          (k.1.choose j.1 : ℂ) *
            (jetFun (f.val ⟨j.1 + 1, by omega⟩) t *
              jetFun (g.val ⟨k.1 - j.1, by omega⟩) t +
             jetFun (f.val ⟨j.1, by omega⟩) t *
              jetFun (g.val ⟨k.1 - j.1 + 1, by omega⟩) t) := by
        simp only [Fin.castSucc_mk, Fin.succ_mk]
      rw [← hder_eq]
      exact hmul.congr (fun s _ => hfun s) (hfun t)
    have hsum := HasDerivWithinAt.sum fun j (_ : j ∈ Finset.univ) => hterm j
    have hderiv_eq : (∑ j : Fin (k.1 + 1), (k.1.choose j.1 : ℂ) *
        (jetFun (f.val ⟨j.1 + 1, by omega⟩) t * jetFun (g.val ⟨k.1 - j.1, by omega⟩) t +
         jetFun (f.val ⟨j.1, by omega⟩) t * jetFun (g.val ⟨k.1 - j.1 + 1, by omega⟩) t)) =
        jetFun (leibnizVal f g k.succ) t := by
      rw [jetFun_leibnizVal f g k.succ t]
      let α : ℕ → ℂ := fun n => if h : n < i + 1 then jetFun (f.val ⟨n, h⟩) t else 0
      let β : ℕ → ℂ := fun n => if h : n < i + 1 then jetFun (g.val ⟨n, h⟩) t else 0
      have hlhs : (∑ j : Fin (k.1 + 1), (k.1.choose j.1 : ℂ) *
          (jetFun (f.val ⟨j.1 + 1, by omega⟩) t * jetFun (g.val ⟨k.1 - j.1, by omega⟩) t +
           jetFun (f.val ⟨j.1, by omega⟩) t * jetFun (g.val ⟨k.1 - j.1 + 1, by omega⟩) t)) =
          ∑ j ∈ Finset.range (k.1 + 1),
            ((k.1.choose j : ℂ) * (α (j + 1) * β (k.1 - j) + α j * β (k.1 - j + 1))) := by
        rw [← Fin.sum_univ_eq_sum_range (fun j => (k.1.choose j : ℂ) * (α (j + 1) * β (k.1 - j) + α j * β (k.1 - j + 1))) (k.1 + 1)]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [α, β, show j.1 + 1 < i + 1 by omega, show k.1 - j.1 < i + 1 by omega,
          show j.1 < i + 1 by omega, show k.1 - j.1 + 1 < i + 1 by omega, ↓reduceDIte]
      have hrhs : (∑ j : Fin (k.succ.1 + 1), (k.succ.1.choose j.1 : ℂ) *
          jetFun (f.val ⟨j.1, lt_of_lt_of_le j.2 k.succ.2⟩) t *
          jetFun (g.val ⟨k.succ.1 - j.1, lt_of_le_of_lt (Nat.sub_le _ _) k.succ.2⟩) t) =
          ∑ j ∈ Finset.range (k.1 + 2),
            (((k.1 + 1).choose j : ℂ) * (α j * β (k.1 + 1 - j))) := by
        change (∑ j : Fin (k.1 + 2), _) = _
        rw [← Fin.sum_univ_eq_sum_range (fun j => ((k.1 + 1).choose j : ℂ) * (α j * β (k.1 + 1 - j))) (k.1 + 2)]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [α, β, Fin.val_succ, show j.1 < i + 1 by omega,
          show k.1 + 1 - j.1 < i + 1 by omega, ↓reduceDIte, mul_assoc]
      rw [hlhs, hrhs, leibniz_deriv_sum k.1]
    rw [← hderiv_eq]
    exact hsum.congr
      (fun s _ => by rw [Finset.sum_apply]; exact jetFun_leibnizVal f g k.castSucc s)
      (by rw [Finset.sum_apply]; exact jetFun_leibnizVal f g k.castSucc t)

@[simp] lemma mulJet_val_zero (f g : JetC i lo hi) (y : Eset lo hi) :
    (mulJet f g).val 0 y = f.val 0 y * g.val 0 y := by
  dsimp only [mulJet, leibnizVal]
  rw [FunLike.coe_sum, Finset.sum_apply]
  change ∑ c : Fin 1, _ = _
  rw [Fin.sum_univ_one]
  simp

/-- Exact Banach-algebra submultiplicativity with constant 1: `‖mulJet f g‖ ≤ ‖f‖ * ‖g‖`. -/
theorem mulJet_norm_le (f g : JetC i lo hi) : ‖mulJet f g‖ ≤ ‖f‖ * ‖g‖ := by
  let a : ℕ → ℝ := fun n => if h : n < i + 1 then (1 / (n.factorial : ℝ)) * ‖f.val ⟨n, h⟩‖ else 0
  let b : ℕ → ℝ := fun n => if h : n < i + 1 then (1 / (n.factorial : ℝ)) * ‖g.val ⟨n, h⟩‖ else 0
  have ha_nn : ∀ n, 0 ≤ a n := fun n => by dsimp only [a]; split_ifs <;> positivity
  have hb_nn : ∀ n, 0 ≤ b n := fun n => by dsimp only [b]; split_ifs <;> positivity
  have hnorm_f : ‖f‖ = ∑ n ∈ Finset.range (i + 1), a n := by
    rw [norm_def, ← Fin.sum_univ_eq_sum_range a (i + 1)]
    refine Finset.sum_congr rfl fun k _ => by simp only [a, k.2, ↓reduceDIte]
  have hnorm_g : ‖g‖ = ∑ n ∈ Finset.range (i + 1), b n := by
    rw [norm_def, ← Fin.sum_univ_eq_sum_range b (i + 1)]
    refine Finset.sum_congr rfl fun k _ => by simp only [b, k.2, ↓reduceDIte]
  have hstep : ∀ k : Fin (i + 1),
      (1 / (k.1.factorial : ℝ)) * ‖(mulJet f g).val k‖ ≤
        ∑ j ∈ Finset.range (k.1 + 1), a j * b (k.1 - j) := by
    intro k
    have hle : ‖(mulJet f g).val k‖ ≤ ∑ j : Fin (k.1 + 1),
        (k.1.choose j.1 : ℝ) * ‖f.val ⟨j.1, lt_of_lt_of_le j.2 k.2⟩‖ *
          ‖g.val ⟨k.1 - j.1, lt_of_le_of_lt (Nat.sub_le _ _) k.2⟩‖ := by
      dsimp only [mulJet, leibnizVal]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [norm_smul, Complex.norm_natCast]
      calc (k.1.choose j.1 : ℝ) * ‖f.val ⟨j.1, lt_of_lt_of_le j.2 k.2⟩ *
            g.val ⟨k.1 - j.1, lt_of_le_of_lt (Nat.sub_le _ _) k.2⟩‖
          ≤ (k.1.choose j.1 : ℝ) * (‖f.val ⟨j.1, lt_of_lt_of_le j.2 k.2⟩‖ *
              ‖g.val ⟨k.1 - j.1, lt_of_le_of_lt (Nat.sub_le _ _) k.2⟩‖) :=
            mul_le_mul_of_nonneg_left (norm_mul_le _ _) (Nat.cast_nonneg _)
        _ = _ := by ring
    calc (1 / (k.1.factorial : ℝ)) * ‖(mulJet f g).val k‖
        ≤ (1 / (k.1.factorial : ℝ)) * ∑ j : Fin (k.1 + 1),
            (k.1.choose j.1 : ℝ) * ‖f.val ⟨j.1, lt_of_lt_of_le j.2 k.2⟩‖ *
              ‖g.val ⟨k.1 - j.1, lt_of_le_of_lt (Nat.sub_le _ _) k.2⟩‖ :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ = ∑ j ∈ Finset.range (k.1 + 1), a j * b (k.1 - j) := by
          rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range (fun j => a j * b (k.1 - j))]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hjk : j.1 ≤ k.1 := Nat.le_of_lt_succ j.2
          have hji : j.1 < i + 1 := lt_of_le_of_lt hjk k.2
          have hkji : k.1 - j.1 < i + 1 := lt_of_le_of_lt (Nat.sub_le _ _) k.2
          simp only [a, b, hji, hkji, ↓reduceDIte]
          have hchoose : (k.1.choose j.1 : ℝ) * (j.1.factorial : ℝ) * ((k.1 - j.1).factorial : ℝ) =
              (k.1.factorial : ℝ) := by
            exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjk
          have hf1 : (k.1.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
          have hf2 : (j.1.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
          have hf3 : ((k.1 - j.1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
          have hrat : (1 / (k.1.factorial : ℝ)) * (k.1.choose j.1 : ℝ) =
              (1 / (j.1.factorial : ℝ)) * (1 / ((k.1 - j.1).factorial : ℝ)) := by
            field_simp [hf1, hf2, hf3]
            linarith
          calc (1 / (k.1.factorial : ℝ)) * ((k.1.choose j.1 : ℝ) *
                ‖f.val ⟨j.1, hji⟩‖ * ‖g.val ⟨k.1 - j.1, hkji⟩‖)
              = ((1 / (k.1.factorial : ℝ)) * (k.1.choose j.1 : ℝ)) *
                  (‖f.val ⟨j.1, hji⟩‖ * ‖g.val ⟨k.1 - j.1, hkji⟩‖) := by ring
            _ = (1 / (j.1.factorial : ℝ) * ‖f.val ⟨j.1, hji⟩‖) *
                  (1 / ((k.1 - j.1).factorial : ℝ) * ‖g.val ⟨k.1 - j.1, hkji⟩‖) := by rw [hrat]; ring
  calc ‖mulJet f g‖
      = ∑ k : Fin (i + 1), (1 / (k.1.factorial : ℝ)) * ‖(mulJet f g).val k‖ := norm_def _
    _ ≤ ∑ k ∈ Finset.range (i + 1), ∑ j ∈ Finset.range (k + 1), a j * b (k - j) := by
        rw [← Fin.sum_univ_eq_sum_range (fun k => ∑ j ∈ Finset.range (k + 1), a j * b (k - j))]
        exact Finset.sum_le_sum fun k _ => hstep k
    _ ≤ (∑ j ∈ Finset.range (i + 1), a j) * (∑ l ∈ Finset.range (i + 1), b l) := by
        rw [Finset.sum_mul]
        have hswap : ∑ k ∈ Finset.range (i + 1), ∑ j ∈ Finset.range (k + 1), a j * b (k - j) =
            ∑ j ∈ Finset.range (i + 1), ∑ l ∈ Finset.range (i + 1 - j), a j * b l := by
          rw [Finset.sum_sigma', Finset.sum_sigma']
          refine Finset.sum_bij (fun p _ => ⟨p.2, p.1 - p.2⟩) ?_ ?_ ?_ ?_
          · intro p hp
            simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢
            omega
          · intro p₁ hp₁ p₂ hp₂ h
            simp only [Finset.mem_sigma, Finset.mem_range] at hp₁ hp₂
            have h2 : p₁.2 = p₂.2 := congrArg Sigma.fst h
            have h12 : p₁.1 - p₁.2 = p₂.1 - p₂.2 := by
              simpa [h2] using (Sigma.mk.inj_iff.1 h).2
            have h1 : p₁.1 = p₂.1 := by omega
            exact Sigma.ext h1 (by simp [h2])
          · intro q hq
            simp only [Finset.mem_sigma, Finset.mem_range] at hq
            refine ⟨⟨q.1 + q.2, q.1⟩, ?_, ?_⟩
            · simp only [Finset.mem_sigma, Finset.mem_range]; omega
            · ext <;> simp
          · intro p _; rfl
        rw [hswap]
        refine Finset.sum_le_sum fun j _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.sub_le _ _)) ?_
        intro l _ _; exact mul_nonneg (ha_nn j) (hb_nn l)
    _ = ‖f‖ * ‖g‖ := by rw [hnorm_f, hnorm_g]

lemma mulJet_add_left (f₁ f₂ g : JetC i lo hi) :
    mulJet (f₁ + f₂) g = mulJet f₁ g + mulJet f₂ g := by
  ext k y
  simp only [mulJet, leibnizVal, add_val, FunLike.coe_sum, Finset.sum_apply,
    FunLike.coe_smul, Pi.smul_apply, FunLike.coe_mul, Pi.mul_apply, FunLike.coe_add,
    Pi.add_apply, smul_eq_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => by ring

lemma mulJet_add_right (f g₁ g₂ : JetC i lo hi) :
    mulJet f (g₁ + g₂) = mulJet f g₁ + mulJet f g₂ := by
  ext k y
  simp only [mulJet, leibnizVal, add_val, FunLike.coe_sum, Finset.sum_apply,
    FunLike.coe_smul, Pi.smul_apply, FunLike.coe_mul, Pi.mul_apply, FunLike.coe_add,
    Pi.add_apply, smul_eq_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => by ring

lemma mulJet_smul_left (c : ℂ) (f g : JetC i lo hi) :
    mulJet (c • f) g = c • mulJet f g := by
  ext k y
  simp only [mulJet, leibnizVal, smul_val, FunLike.coe_sum, Finset.sum_apply,
    FunLike.coe_smul, Pi.smul_apply, FunLike.coe_mul, Pi.mul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => by ring

lemma mulJet_smul_right (c : ℂ) (f g : JetC i lo hi) :
    mulJet f (c • g) = c • mulJet f g := by
  ext k y
  simp only [mulJet, leibnizVal, smul_val, FunLike.coe_sum, Finset.sum_apply,
    FunLike.coe_smul, Pi.smul_apply, FunLike.coe_mul, Pi.mul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => by ring

lemma mulJet_zero_left (g : JetC i lo hi) : mulJet 0 g = 0 := by
  simpa using mulJet_smul_left 0 0 g

lemma mulJet_zero_right (f : JetC i lo hi) : mulJet f 0 = 0 := by
  simpa using mulJet_smul_right 0 f 0

lemma mulJet_sub_left (f₁ f₂ g : JetC i lo hi) :
    mulJet (f₁ - f₂) g = mulJet f₁ g - mulJet f₂ g := by
  rw [sub_eq_add_neg, mulJet_add_left, ← neg_one_smul ℂ f₂, mulJet_smul_left,
    neg_one_smul, ← sub_eq_add_neg]

lemma mulJet_sub_right (f g₁ g₂ : JetC i lo hi) :
    mulJet f (g₁ - g₂) = mulJet f g₁ - mulJet f g₂ := by
  rw [sub_eq_add_neg, mulJet_add_right, ← neg_one_smul ℂ g₂, mulJet_smul_right,
    neg_one_smul, ← sub_eq_add_neg]

/-- Bilinear continuous multiplication map `JetC →L[ℂ] JetC →L[ℂ] JetC` (norm `≤ 1`). -/
def mulCLM : JetC i lo hi →L[ℂ] JetC i lo hi →L[ℂ] JetC i lo hi :=
  LinearMap.mkContinuous₂
    ({ toFun := fun f =>
        { toFun := mulJet f
          map_add' := mulJet_add_right f
          map_smul' := fun c g => mulJet_smul_right c f g }
       map_add' := fun f₁ f₂ => LinearMap.ext fun g => mulJet_add_left f₁ f₂ g
       map_smul' := fun c f => LinearMap.ext fun g => mulJet_smul_left c f g } :
      JetC i lo hi →ₗ[ℂ] JetC i lo hi →ₗ[ℂ] JetC i lo hi)
    1 (fun f g => by rw [one_mul]; exact mulJet_norm_le f g)

/-! ### 4. Standard jets & involutions (`oneJet`, `coordY`, `expJet`, `conjJet`, `negJet`) -/

/-- Constant jet `1`. -/
def oneJet : JetC i lo hi where
  val := fun k => if k.1 = 0 then ContinuousMap.const _ (1 : ℂ) else 0
  ftc_pos := fun k a b hlo ha hb => by
    have hsucc : k.succ.1 ≠ 0 := Nat.succ_ne_zero _
    simp only [hsucc, ↓reduceIte, jetFun_zero, intervalIntegral.integral_zero]
    split_ifs <;> simp [jetFun_of_mem _ (Icc_pos_subset_Eset hlo ha),
      jetFun_of_mem _ (Icc_pos_subset_Eset hlo hb)]
  ftc_neg := fun k a b hlo ha hb => by
    have hsucc : k.succ.1 ≠ 0 := Nat.succ_ne_zero _
    simp only [hsucc, ↓reduceIte, jetFun_zero, intervalIntegral.integral_zero]
    split_ifs <;> simp [jetFun_of_mem _ (Icc_neg_subset_Eset hlo ha),
      jetFun_of_mem _ (Icc_neg_subset_Eset hlo hb)]

lemma oneJet_norm_le : ‖(oneJet : JetC i lo hi)‖ ≤ 1 := by
  rw [norm_def, Fin.sum_univ_succ]
  have htail : ∑ k : Fin i, (1 / (k.succ.1.factorial : ℝ)) * ‖(oneJet : JetC i lo hi).val k.succ‖ = 0 :=
    Finset.sum_eq_zero fun k _ => by simp [oneJet]
  rw [htail, add_zero]
  simp only [oneJet, Fin.val_zero, ↓reduceIte, Nat.factorial_zero, Nat.cast_one, div_one, one_mul]
  exact (ContinuousMap.norm_le _ zero_le_one).2 fun _ => by simp

lemma mulJet_one_left (f : JetC i lo hi) : mulJet oneJet f = f := by
  ext k y
  simp only [mulJet, leibnizVal, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
    Pi.smul_apply, FunLike.coe_mul, Pi.mul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single (0 : Fin (k.1 + 1))]
  · simp [oneJet]
  · intro j _ hj0
    have hj : j.1 ≠ 0 := fun h => hj0 (Fin.ext h)
    simp [oneJet, hj]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma mulJet_one_right (f : JetC i lo hi) : mulJet f oneJet = f := by
  ext k y
  simp only [mulJet, leibnizVal, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
    Pi.smul_apply, FunLike.coe_mul, Pi.mul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single (Fin.last k.1)]
  · simp [oneJet]
  · intro j _ hjk
    have hne : k.1 - j.1 ≠ 0 := by
      have : j.1 < k.1 := lt_of_le_of_ne (Nat.le_of_lt_succ j.2) (fun h => hjk (Fin.ext h))
      omega
    simp [oneJet, hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Linear coordinate jet `y ↦ (y : ℂ)`. -/
def coordY : JetC i lo hi where
  val := fun k =>
    if k.1 = 0 then ⟨fun y => (y.1 : ℂ), Complex.continuous_ofReal.comp continuous_subtypeVal⟩
    else if k.1 = 1 then ContinuousMap.const _ (1 : ℂ)
    else 0
  ftc_pos := fun k a b hlo ha hb => by
    have haE := Icc_pos_subset_Eset hlo ha
    have hbE := Icc_pos_subset_Eset hlo hb
    by_cases hk0 : k.1 = 0
    · have hk1 : k.succ.1 = 1 := by simp [hk0]
      simp only [Fin.val_castSucc, hk0, ↓reduceIte, hk1, one_ne_zero, jetFun_of_mem _ haE,
        jetFun_of_mem _ hbE, ContinuousMap.coe_mk]
      have hcongr : EqOn (jetFun (ContinuousMap.const (Eset lo hi) (1 : ℂ))) (fun _ => (1 : ℂ))
          (uIcc a b) := fun t ht => by
        rw [jetFun_of_mem _ ((uIcc_subset_Icc ha hb).trans (Icc_pos_subset_Eset hlo) ht)]; rfl
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const,
        Complex.real_smul, mul_one]; push_cast; rfl
    · have hk1 : k.succ.1 ≠ 0 := Nat.succ_ne_zero _
      have hk2 : k.succ.1 ≠ 1 := by simp [hk0]
      simp only [Fin.val_castSucc, hk0, hk1, hk2, ↓reduceIte, jetFun_zero,
        intervalIntegral.integral_zero]
      split_ifs <;> simp [jetFun_of_mem _ haE, jetFun_of_mem _ hbE]
  ftc_neg := fun k a b hlo ha hb => by
    have haE := Icc_neg_subset_Eset hlo ha
    have hbE := Icc_neg_subset_Eset hlo hb
    by_cases hk0 : k.1 = 0
    · have hk1 : k.succ.1 = 1 := by simp [hk0]
      simp only [Fin.val_castSucc, hk0, ↓reduceIte, hk1, one_ne_zero, jetFun_of_mem _ haE,
        jetFun_of_mem _ hbE, ContinuousMap.coe_mk]
      have hcongr : EqOn (jetFun (ContinuousMap.const (Eset lo hi) (1 : ℂ))) (fun _ => (1 : ℂ))
          (uIcc a b) := fun t ht => by
        rw [jetFun_of_mem _ ((uIcc_subset_Icc ha hb).trans (Icc_neg_subset_Eset hlo) ht)]; rfl
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const,
        Complex.real_smul, mul_one]; push_cast; rfl
    · have hk1 : k.succ.1 ≠ 0 := Nat.succ_ne_zero _
      have hk2 : k.succ.1 ≠ 1 := by simp [hk0]
      simp only [Fin.val_castSucc, hk0, hk1, hk2, ↓reduceIte, jetFun_zero,
        intervalIntegral.integral_zero]
      split_ifs <;> simp [jetFun_of_mem _ haE, jetFun_of_mem _ hbE]

lemma coordY_norm_le {hhi : 0 ≤ hi} : ‖(coordY : JetC i lo hi)‖ ≤ hi + 1 := by
  rw [norm_def]
  have hle : ∀ k : Fin (i + 1), (1 / (k.1.factorial : ℝ)) * ‖(coordY : JetC i lo hi).val k‖ ≤
      (if k.1 = 0 then hi else if k.1 = 1 then 1 else 0) := by
    intro k
    by_cases hk0 : k.1 = 0
    · simp only [coordY, hk0, ↓reduceIte, Nat.factorial_zero, Nat.cast_one, div_one, one_mul]
      exact (ContinuousMap.norm_le _ hhi).2 fun y => by
        simpa [Complex.norm_real, Real.norm_eq_abs] using y.2.2
    · by_cases hk1 : k.1 = 1
      · simp only [coordY, hk1, ↓reduceIte, Nat.factorial_one, Nat.cast_one, div_one, one_mul]
        exact (ContinuousMap.norm_le _ zero_le_one).2 fun _ => by simp
      · simp only [coordY, hk0, hk1, ↓reduceIte, norm_zero, mul_zero, le_refl]
  refine (Finset.sum_le_sum fun k _ => hle k).trans ?_
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, ↓reduceIte, Fin.val_succ, Nat.succ_ne_zero]
  cases i with
  | zero => simp
  | succ i' =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, zero_add, ↓reduceIte, Fin.val_succ]
    have hrest : ∑ x : Fin i', (if x.1 + 1 + 1 = 1 then (1 : ℝ) else 0) = 0 :=
      Finset.sum_eq_zero fun x _ => by simp
    rw [hrest, add_zero]

/-- Exponential jet `y ↦ exp(I * w * y)` on `Eset lo hi`. -/
def expJet (w : ℝ) : JetC i lo hi where
  val := fun k =>
    ⟨fun y => (I * (w : ℂ)) ^ k.1 * Complex.exp (I * (w : ℂ) * (y.1 : ℂ)),
      continuous_const.mul (Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp continuous_subtypeVal)))⟩
  ftc_pos := fun k a b hlo ha hb => by
    refine integral_eq_sub_of_hasDerivWithinAt_Icc ha hb (fun t ht => ?_)
      (jetFun_continuousOn_pos hlo _)
    have hder : HasDerivAt (fun s : ℝ => (I * (w : ℂ)) ^ k.1 * Complex.exp (I * (w : ℂ) * (s : ℂ)))
        ((I * (w : ℂ)) ^ (k.1 + 1) * Complex.exp (I * (w : ℂ) * (t : ℂ))) t := by
      have h1 : HasDerivAt (fun s : ℝ => I * (w : ℂ) * (s : ℂ)) (I * (w : ℂ)) t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (I * (w : ℂ))
      have h2 := h1.cexp.const_mul ((I * (w : ℂ)) ^ k.1)
      convert h2 using 1; rw [pow_succ]; ring
    refine (hder.hasDerivWithinAt.congr (fun s hs => ?_) ?_).congr_deriv ?_
    · rw [jetFun_of_mem _ (Icc_pos_subset_Eset hlo hs)]; rfl
    · rw [jetFun_of_mem _ (Icc_pos_subset_Eset hlo ht)]; rfl
    · rw [jetFun_of_mem _ (Icc_pos_subset_Eset hlo ht)]; rfl
  ftc_neg := fun k a b hlo ha hb => by
    refine integral_eq_sub_of_hasDerivWithinAt_Icc ha hb (fun t ht => ?_)
      (jetFun_continuousOn_neg hlo _)
    have hder : HasDerivAt (fun s : ℝ => (I * (w : ℂ)) ^ k.1 * Complex.exp (I * (w : ℂ) * (s : ℂ)))
        ((I * (w : ℂ)) ^ (k.1 + 1) * Complex.exp (I * (w : ℂ) * (t : ℂ))) t := by
      have h1 : HasDerivAt (fun s : ℝ => I * (w : ℂ) * (s : ℂ)) (I * (w : ℂ)) t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (I * (w : ℂ))
      have h2 := h1.cexp.const_mul ((I * (w : ℂ)) ^ k.1)
      convert h2 using 1; rw [pow_succ]; ring
    refine (hder.hasDerivWithinAt.congr (fun s hs => ?_) ?_).congr_deriv ?_
    · rw [jetFun_of_mem _ (Icc_neg_subset_Eset hlo hs)]; rfl
    · rw [jetFun_of_mem _ (Icc_neg_subset_Eset hlo ht)]; rfl
    · rw [jetFun_of_mem _ (Icc_neg_subset_Eset hlo ht)]; rfl

lemma expJet_norm_le (w : ℝ) : ‖(expJet w : JetC i lo hi)‖ ≤ exp |w| := by
  rw [norm_def]
  have hterm : ∀ k : Fin (i + 1),
      (1 / (k.1.factorial : ℝ)) * ‖(expJet w : JetC i lo hi).val k‖ ≤
        |w| ^ k.1 / (k.1.factorial : ℝ) := by
    intro k
    have hk_le : ‖(expJet w : JetC i lo hi).val k‖ ≤ |w| ^ k.1 := by
      refine (ContinuousMap.norm_le _ (by positivity)).2 fun y => ?_
      dsimp only [expJet, ContinuousMap.coe_mk]
      rw [norm_mul, norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs]
      have hexp1 : ‖Complex.exp (I * (w : ℂ) * (y.1 : ℂ))‖ = 1 := by
        rw [show I * (w : ℂ) * (y.1 : ℂ) = ↑(w * y.1) * I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I]
      rw [hexp1, mul_one]
    calc (1 / (k.1.factorial : ℝ)) * ‖(expJet w : JetC i lo hi).val k‖
        ≤ (1 / (k.1.factorial : ℝ)) * |w| ^ k.1 :=
          mul_le_mul_of_nonneg_left hk_le (by positivity)
      _ = |w| ^ k.1 / (k.1.factorial : ℝ) := by ring
  calc ∑ k : Fin (i + 1), (1 / (k.1.factorial : ℝ)) * ‖(expJet w : JetC i lo hi).val k‖
      ≤ ∑ k : Fin (i + 1), |w| ^ k.1 / (k.1.factorial : ℝ) :=
        Finset.sum_le_sum fun k _ => hterm k
    _ = ∑ k ∈ Finset.range (i + 1), |w| ^ k / (k.factorial : ℝ) :=
        Fin.sum_univ_eq_sum_range (fun k => |w| ^ k / (k.factorial : ℝ)) (i + 1)
    _ ≤ exp |w| := Real.sum_le_exp_of_nonneg (abs_nonneg w) (i + 1)

lemma expJet_continuous : Continuous (fun w : ℝ => (expJet w : JetC i lo hi)) := by
  rw [Metric.continuous_iff]
  intro w₀ ε hε
  have hcont_k : ∀ k : Fin (i + 1),
      Continuous (fun w : ℝ => (expJet w : JetC i lo hi).val k) := by
    intro k
    refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    exact (continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst)).pow k.1 |>.mul
      (Complex.continuous_exp.comp
        ((continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst)).mul
          (Complex.continuous_ofReal.comp (continuous_subtypeVal.comp continuous_snd))))
  have hnorm_cont : Continuous (fun w : ℝ => ‖(expJet w : JetC i lo hi) - expJet w₀‖) := by
    simp_rw [norm_def, sub_val]
    have hcont_each : ∀ k : Fin (i + 1),
        Continuous (fun w : ℝ => (1 / (k.1.factorial : ℝ)) *
          ‖(expJet w : JetC i lo hi).val k - (expJet w₀).val k‖) :=
      fun k => continuous_const.mul ((hcont_k k).sub continuous_const).norm
    exact Continuous.comp (g := fun v : Fin (i + 1) → ℝ => ∑ k, v k) (by fun_prop)
      (continuous_pi hcont_each)
  have h0 : ‖(expJet w₀ : JetC i lo hi) - expJet w₀‖ = 0 := by simp
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.1 hnorm_cont.continuousAt ε hε
  refine ⟨δ, hδ, fun w hw => ?_⟩
  have h := hball hw
  rw [Real.dist_eq, h0, sub_zero, abs_of_nonneg (norm_nonneg _)] at h
  rwa [dist_eq_norm]

/-- Complex conjugation involution on `JetC i lo hi`: `(conjJet f)_k(y) = conj (f_k y)`. -/
def conjJet (f : JetC i lo hi) : JetC i lo hi where
  val := fun k => ⟨fun y => starRingEnd ℂ (f.val k y), Complex.continuous_conj.comp (f.val k).continuous⟩
  ftc_pos := fun k a b hlo ha hb => by
    have hcongr : ∀ t, jetFun (⟨fun y => starRingEnd ℂ (f.val k.succ y),
        Complex.continuous_conj.comp (f.val k.succ).continuous⟩ : C(Eset lo hi, ℂ)) t =
        starRingEnd ℂ (jetFun (f.val k.succ) t) := fun t => by
      by_cases ht : t ∈ Eset lo hi
      · rw [jetFun_of_mem _ ht, jetFun_of_mem _ ht]; rfl
      · rw [jetFun_of_not_mem _ ht, jetFun_of_not_mem _ ht, map_zero]
    simp_rw [hcongr]
    have hconj_int : ∫ t in a..b, starRingEnd ℂ (jetFun (f.val k.succ) t) =
        starRingEnd ℂ (∫ t in a..b, jetFun (f.val k.succ) t) :=
      (Complex.conjCLE : ℂ →L[ℝ] ℂ).intervalIntegral_comp_comm
        (jetFun_intervalIntegrable_pos hlo (f.val k.succ) ha hb)
    rw [hconj_int]
    have h1 := congrArg (starRingEnd ℂ) (f.ftc_pos k hlo ha hb)
    simp only [map_sub] at h1
    rw [← h1]
    simp [jetFun_of_mem _ (Icc_pos_subset_Eset hlo ha),
      jetFun_of_mem _ (Icc_pos_subset_Eset hlo hb)]
  ftc_neg := fun k a b hlo ha hb => by
    have hcongr : ∀ t, jetFun (⟨fun y => starRingEnd ℂ (f.val k.succ y),
        Complex.continuous_conj.comp (f.val k.succ).continuous⟩ : C(Eset lo hi, ℂ)) t =
        starRingEnd ℂ (jetFun (f.val k.succ) t) := fun t => by
      by_cases ht : t ∈ Eset lo hi
      · rw [jetFun_of_mem _ ht, jetFun_of_mem _ ht]; rfl
      · rw [jetFun_of_not_mem _ ht, jetFun_of_not_mem _ ht, map_zero]
    simp_rw [hcongr]
    have hconj_int : ∫ t in a..b, starRingEnd ℂ (jetFun (f.val k.succ) t) =
        starRingEnd ℂ (∫ t in a..b, jetFun (f.val k.succ) t) :=
      (Complex.conjCLE : ℂ →L[ℝ] ℂ).intervalIntegral_comp_comm
        (jetFun_intervalIntegrable_neg hlo (f.val k.succ) ha hb)
    rw [hconj_int]
    have h1 := congrArg (starRingEnd ℂ) (f.ftc_neg k hlo ha hb)
    simp only [map_sub] at h1
    rw [← h1]
    simp [jetFun_of_mem _ (Icc_neg_subset_Eset hlo ha),
      jetFun_of_mem _ (Icc_neg_subset_Eset hlo hb)]

lemma conjJet_norm (f : JetC i lo hi) : ‖conjJet f‖ = ‖f‖ := by
  simp only [norm_def]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  refine le_antisymm ?_ ?_
  · refine (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun y => ?_
    simpa [conjJet] using ContinuousMap.norm_coe_le_norm (f.val k) y
  · refine (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun y => ?_
    have h := ContinuousMap.norm_coe_le_norm ((conjJet f).val k) y
    simpa [conjJet] using h

lemma conjJet_add (f g : JetC i lo hi) : conjJet (f + g) = conjJet f + conjJet g := by
  ext k y; simp [conjJet]

lemma conjJet_neg (f : JetC i lo hi) : conjJet (-f) = -conjJet f := by
  ext k y; simp [conjJet]

lemma conjJet_smul (c : ℂ) (f : JetC i lo hi) :
    conjJet (c • f) = (starRingEnd ℂ c) • conjJet f := by
  ext k y; simp [conjJet]

lemma conjJet_mulJet (f g : JetC i lo hi) :
    conjJet (mulJet f g) = mulJet (conjJet f) (conjJet g) := by
  ext k y
  simp only [conjJet, mulJet, leibnizVal, ContinuousMap.coe_mk, FunLike.coe_sum,
    Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, FunLike.coe_mul, Pi.mul_apply, smul_eq_mul,
    map_sum, map_mul, map_natCast]

lemma conjJet_conjJet (f : JetC i lo hi) : conjJet (conjJet f) = f := by
  ext k y; simp [conjJet]

lemma conjJet_expJet (w : ℝ) : conjJet (expJet w : JetC i lo hi) = expJet (-w) := by
  ext k y
  simp only [conjJet, expJet, ContinuousMap.coe_mk, map_mul, map_pow, Complex.conj_I,
    Complex.conj_ofReal, ← Complex.exp_conj, Complex.ofReal_neg]
  congr 1
  · congr 1; ring
  · congr 1; ring

lemma conjJet_coordY : conjJet (coordY : JetC i lo hi) = coordY := by
  ext k y
  dsimp only [conjJet, coordY, ContinuousMap.coe_mk]
  split_ifs <;> simp

/-- Vertical reflection isometry on `JetC i lo hi`: `(negJet f)_k(y) = (-1)^k * f_k(-y)`. -/
def negJet (f : JetC i lo hi) : JetC i lo hi where
  val := fun k =>
    ⟨fun y => (-1 : ℂ) ^ k.1 * f.val k ⟨-y.1, neg_mem_Eset y.2⟩,
      continuous_const.mul ((f.val k).continuous.comp
        (Continuous.subtype_mk (continuous_neg.comp continuous_subtypeVal) _))⟩
  ftc_pos := fun k a b hlo ha hb => by
    have ha' : -a ∈ Icc (-hi) (-lo) := ⟨by linarith [ha.2], by linarith [ha.1]⟩
    have hb' : -b ∈ Icc (-hi) (-lo) := ⟨by linarith [hb.2], by linarith [hb.1]⟩
    have hcongr : ∀ t, jetFun (⟨fun y => (-1 : ℂ) ^ k.succ.1 * f.val k.succ ⟨-y.1, neg_mem_Eset y.2⟩,
        continuous_const.mul ((f.val k.succ).continuous.comp
          (Continuous.subtype_mk (continuous_neg.comp continuous_subtypeVal) _))⟩ :
          C(Eset lo hi, ℂ)) t = (-1 : ℂ) ^ k.succ.1 * jetFun (f.val k.succ) (-t) := fun t => by
      by_cases ht : t ∈ Eset lo hi
      · rw [jetFun_of_mem _ ht, jetFun_of_mem _ (neg_mem_Eset ht)]; rfl
      · have hnt : -t ∉ Eset lo hi := fun h => ht (by simpa using neg_mem_Eset h)
        rw [jetFun_of_not_mem _ ht, jetFun_of_not_mem _ hnt, mul_zero]
    simp_rw [hcongr, intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_neg]
    have h1 := f.ftc_neg k hlo hb' ha'
    rw [← h1]
    simp only [jetFun_of_mem _ (Icc_pos_subset_Eset hlo ha),
      jetFun_of_mem _ (Icc_pos_subset_Eset hlo hb),
      jetFun_of_mem _ (Icc_neg_subset_Eset hlo ha'),
      jetFun_of_mem _ (Icc_neg_subset_Eset hlo hb'),
      ContinuousMap.coe_mk, Fin.val_castSucc, Fin.val_succ, pow_succ]
    ring
  ftc_neg := fun k a b hlo ha hb => by
    have ha' : -a ∈ Icc lo hi := ⟨by linarith [ha.2], by linarith [ha.1]⟩
    have hb' : -b ∈ Icc lo hi := ⟨by linarith [hb.2], by linarith [hb.1]⟩
    have hcongr : ∀ t, jetFun (⟨fun y => (-1 : ℂ) ^ k.succ.1 * f.val k.succ ⟨-y.1, neg_mem_Eset y.2⟩,
        continuous_const.mul ((f.val k.succ).continuous.comp
          (Continuous.subtype_mk (continuous_neg.comp continuous_subtypeVal) _))⟩ :
          C(Eset lo hi, ℂ)) t = (-1 : ℂ) ^ k.succ.1 * jetFun (f.val k.succ) (-t) := fun t => by
      by_cases ht : t ∈ Eset lo hi
      · rw [jetFun_of_mem _ ht, jetFun_of_mem _ (neg_mem_Eset ht)]; rfl
      · have hnt : -t ∉ Eset lo hi := fun h => ht (by simpa using neg_mem_Eset h)
        rw [jetFun_of_not_mem _ ht, jetFun_of_not_mem _ hnt, mul_zero]
    simp_rw [hcongr, intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_neg]
    have h1 := f.ftc_pos k hlo hb' ha'
    rw [← h1]
    simp only [jetFun_of_mem _ (Icc_neg_subset_Eset hlo ha),
      jetFun_of_mem _ (Icc_neg_subset_Eset hlo hb),
      jetFun_of_mem _ (Icc_pos_subset_Eset hlo ha'),
      jetFun_of_mem _ (Icc_pos_subset_Eset hlo hb'),
      ContinuousMap.coe_mk, Fin.val_castSucc, Fin.val_succ, pow_succ]
    ring

lemma negJet_norm (f : JetC i lo hi) : ‖negJet f‖ = ‖f‖ := by
  simp only [norm_def]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  refine le_antisymm ?_ ?_
  · refine (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun y => ?_
    simpa [negJet, norm_mul, norm_pow] using
      ContinuousMap.norm_coe_le_norm (f.val k) ⟨-y.1, neg_mem_Eset y.2⟩
  · refine (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun y => ?_
    have h := ContinuousMap.norm_coe_le_norm ((negJet f).val k) ⟨-y.1, neg_mem_Eset y.2⟩
    simpa [negJet, norm_mul, norm_pow] using h

lemma negJet_add (f g : JetC i lo hi) : negJet (f + g) = negJet f + negJet g := by
  ext k y; simp [negJet, mul_add]

lemma negJet_neg (f : JetC i lo hi) : negJet (-f) = -negJet f := by
  ext k y; simp [negJet]

lemma negJet_smul (c : ℂ) (f : JetC i lo hi) : negJet (c • f) = c • negJet f := by
  ext k y; simp [negJet]; ring

lemma negJet_mulJet (f g : JetC i lo hi) :
    negJet (mulJet f g) = mulJet (negJet f) (negJet g) := by
  ext k y
  simp only [negJet, mulJet, leibnizVal, ContinuousMap.coe_mk, FunLike.coe_sum,
    Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, FunLike.coe_mul, Pi.mul_apply, smul_eq_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hpow : (-1 : ℂ) ^ j.1 * (-1 : ℂ) ^ (k.1 - j.1) = (-1 : ℂ) ^ k.1 := by
    rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ j.2)]
  calc (-1 : ℂ) ^ k.1 * ((k.1.choose j.1 : ℂ) * (f.val ⟨j.1, lt_of_lt_of_le j.2 k.2⟩ ⟨-y.1, _⟩ *
          g.val ⟨k.1 - j.1, lt_of_le_of_lt (Nat.sub_le _ _) k.2⟩ ⟨-y.1, _⟩))
      = (k.1.choose j.1 : ℂ) * (((-1 : ℂ) ^ j.1 * (-1 : ℂ) ^ (k.1 - j.1)) *
          (f.val ⟨j.1, lt_of_lt_of_le j.2 k.2⟩ ⟨-y.1, _⟩ *
           g.val ⟨k.1 - j.1, lt_of_le_of_lt (Nat.sub_le _ _) k.2⟩ ⟨-y.1, _⟩)) := by rw [hpow]; ring
    _ = _ := by ring

lemma negJet_negJet (f : JetC i lo hi) : negJet (negJet f) = f := by
  ext k y
  simp only [negJet, ContinuousMap.coe_mk, neg_neg]
  rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul]
  norm_num

lemma negJet_expJet (w : ℝ) : negJet (expJet w : JetC i lo hi) = expJet (-w) := by
  ext k y
  simp only [negJet, expJet, ContinuousMap.coe_mk, Complex.ofReal_neg]
  have h1 : I * -(w : ℂ) = (-1 : ℂ) * (I * (w : ℂ)) := by ring
  have h2 : I * (w : ℂ) * -(y.1 : ℂ) = I * -(w : ℂ) * (y.1 : ℂ) := by ring
  rw [h2, h1, mul_pow]
  ring

lemma negJet_coordY : negJet (coordY : JetC i lo hi) = -coordY := by
  ext k y
  dsimp only [negJet, coordY, neg_val, ContinuousMap.coe_mk, FunLike.coe_neg, Pi.neg_apply]
  split_ifs with h0 h1
  · simp [h0]
  · simp [h1]
  · simp

/-- `negJet` as a continuous linear isometry `JetC i lo hi →L[ℂ] JetC i lo hi`. -/
def negJetCLM : JetC i lo hi →L[ℂ] JetC i lo hi :=
  LinearMap.mkContinuous
    ({ toFun := negJet
       map_add' := negJet_add
       map_smul' := negJet_smul } : JetC i lo hi →ₗ[ℂ] JetC i lo hi)
    1 (fun f => by rw [one_mul]; exact (negJet_norm f).le)

/-- Coordinate evaluation `f ↦ f.val k` is continuous from `JetC i lo hi` to `C(Eset lo hi, ℂ)`. -/
lemma continuous_val (k : Fin (i + 1)) : Continuous (fun f : JetC i lo hi => f.val k) := by
  rw [continuous_iff_continuousAt]
  intro f
  rw [Metric.continuousAt_iff]
  intro ε hε
  have hfac : 0 < (k.1.factorial : ℝ) := Nat.cast_pos.2 (Nat.factorial_pos _)
  refine ⟨ε / (k.1.factorial : ℝ), div_pos hε hfac, fun f' hf' => ?_⟩
  rw [dist_eq_norm] at hf' ⊢
  calc ‖f'.val k - f.val k‖
      = ‖(f' - f).val k‖ := rfl
    _ ≤ (k.1.factorial : ℝ) * ‖f' - f‖ := val_norm_le (f' - f) k
    _ < (k.1.factorial : ℝ) * (ε / (k.1.factorial : ℝ)) :=
        mul_lt_mul_of_pos_left hf' hfac
    _ = ε := mul_div_cancel₀ ε hfac.ne'

/-! ### 5. Joint `C^m` smoothness and derivative bounds on `ℝ × E` -/

private lemma clm_iteratedDeriv_comp_left {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) :
    ∀ (n : ℕ) (f : ℝ → E), ContDiff ℝ n f → ∀ x : ℝ,
      iteratedDeriv n (L ∘ f) x = L (iteratedDeriv n f x) := by
  intro n
  induction n with
  | zero => intro f _ x; simp
  | succ n ih =>
    intro f hf x
    have hderiv_eq : deriv (L ∘ f) = L ∘ deriv f := by
      ext t
      exact (L.hasFDerivAt.comp_hasDerivAt t (hf.differentiable (by simp) t).hasDerivAt).deriv
    rw [iteratedDeriv_succ', iteratedDeriv_succ', hderiv_eq]
    exact ih (deriv f) (contDiff_succ_iff_deriv.1 hf).2.2 x

/-- Exact `C^k` smoothness and `iteratedFDerivWithin` bound for a curve `g : ℝ → JetC k lo hi`
evaluated on `univ ×ˢ Eset lo hi`. -/
theorem curve_contDiffOn_and_bound_complex {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi) :
    ∀ (k : ℕ) (g : ℝ → JetC k lo hi), ContDiff ℝ k g →
      ContDiffOn ℝ k (fun q : ℝ × ℝ => jetFun ((g q.1).val 0) q.2) ((univ : Set ℝ) ×ˢ Eset lo hi) ∧
      ∀ q ∈ (univ : Set ℝ) ×ˢ Eset lo hi,
        ‖iteratedFDerivWithin ℝ k (fun q : ℝ × ℝ => jetFun ((g q.1).val 0) q.2)
            ((univ : Set ℝ) ×ˢ Eset lo hi) q‖ ≤
          ((k + 1).factorial : ℝ) * ∑ a ∈ Finset.range (k + 1), ‖iteratedDeriv a g q.1‖ := by
  intro k
  induction k with
  | zero =>
    intro g hg
    have hg_cont : Continuous g := hg.continuous
    have hcont : ContinuousOn (fun q : ℝ × ℝ => jetFun ((g q.1).val 0) q.2)
        ((univ : Set ℝ) ×ˢ Eset lo hi) := by
      rw [continuousOn_iff_continuous_domRestrict]
      have heq : ((univ : Set ℝ) ×ˢ Eset lo hi).domRestrict
          (fun q : ℝ × ℝ => jetFun ((g q.1).val 0) q.2) =
          fun p : ((univ : Set ℝ) ×ˢ Eset lo hi) => (g p.1.1).val 0 ⟨p.1.2, p.2.2⟩ := by
        ext ⟨⟨x, y⟩, ⟨_, hy⟩⟩; exact jetFun_of_mem _ hy
      rw [heq]
      have h1 : Continuous (fun p : ((univ : Set ℝ) ×ˢ Eset lo hi) => (g p.1.1).val 0) :=
        (continuous_val (0 : Fin 1)).comp (hg_cont.comp (continuous_fst.comp continuous_subtypeVal))
      have h2 : Continuous (fun p : ((univ : Set ℝ) ×ˢ Eset lo hi) => (⟨p.1.2, p.2.2⟩ : Eset lo hi)) :=
        Continuous.subtype_mk (continuous_snd.comp continuous_subtypeVal) _
      exact continuous_eval.comp (h1.prodMk h2)
    refine ⟨contDiffOn_zero.2 hcont, fun q hq => ?_⟩
    rw [norm_iteratedFDerivWithin_zero]
    simp only [Nat.zero_add, Nat.factorial_one, Nat.cast_one, one_mul, Finset.range_one,
      Finset.sum_singleton, iteratedDeriv_zero]
    simpa using jetFun_norm_le_jet (g q.1) 0 q.2
  | succ k ih =>
    intro g hg
    let s : Set (ℝ × ℝ) := (univ : Set ℝ) ×ˢ Eset lo hi
    have hs : UniqueDiffOn ℝ s := uniqueDiffOn_univ_prod_Eset hlo hlt
    let gx : ℝ → JetC k lo hi := fun x => truncCLM (deriv g x)
    let gy : ℝ → JetC k lo hi := fun x => shiftCLM (g x)
    have hgx_cd : ContDiff ℝ k gx :=
      (truncCLM.restrictScalars ℝ).contDiff.comp
        ((contDiff_succ_iff_deriv.1 (hg.of_le (by exact_mod_cast le_rfl : ((k + 1 : ℕ) : WithTop ℕ∞) ≤ _))).2.2)
    have hgy_cd : ContDiff ℝ k gy :=
      (shiftCLM.restrictScalars ℝ).contDiff.comp (hg.of_le (by exact_mod_cast Nat.le_succ k))
    obtain ⟨hgx_on, hgx_bd⟩ := ih gx hgx_cd
    obtain ⟨hgy_on, hgy_bd⟩ := ih gy hgy_cd
    let Fx : ℝ × ℝ → ℂ := fun q => jetFun ((gx q.1).val 0) q.2
    let Fy : ℝ × ℝ → ℂ := fun q => jetFun ((gy q.1).val 0) q.2
    let F : ℝ × ℝ → ℂ := fun q => jetFun ((g q.1).val 0) q.2
    let F' : ℝ × ℝ → (ℝ × ℝ →L[ℝ] ℂ) := fun q =>
      Fx q • (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ)) +
      Fy q • (Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ))
    have hder : ∀ q ∈ s, HasFDerivWithinAt F (F' q) s q := by
      intro q hq
      have hdg : HasDerivAt g (deriv g q.1) q.1 :=
        (hg.differentiable (by simp) q.1).hasDerivAt
      have hev : HasDerivAt (fun x => (g x).val 0 ⟨q.2, hq.2⟩)
          ((deriv g q.1).val 0 ⟨q.2, hq.2⟩) q.1 :=
        ((evalCLM (0 : Fin (k + 2)) ⟨q.2, hq.2⟩).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt
          q.1 hdg
      have hdy : HasDerivWithinAt (fun y => jetFun ((g q.1).val 0) y)
          (jetFun ((g q.1).val 1) q.2) (Eset lo hi) q.2 :=
        (g q.1).hasDerivWithinAt_Eset hlo 0 hq.2
      rw [hasFDerivWithinAt_iff_isLittleO]
      rw [Asymptotics.isLittleO_iff]
      intro c hc
      have hε : 0 < c / 4 := by positivity
      -- Control `g(x) - g(q.1) - (x - q.1) • g'(q.1)` uniformly in `y ∈ E`:
      have hdg_o := (hasDerivAt_iff_isLittleO.1 hdg)
      rw [Asymptotics.isLittleO_iff] at hdg_o
      have h1_ev := hdg_o hε
      -- Control `‖g'(q.1).val 0 y - g'(q.1).val 0 q.2‖` near `q.2`:
      have hg'0_cont : ContinuousOn (jetFun ((deriv g q.1).val 0)) (Eset lo hi) :=
        jetFun_continuousOn_Eset _
      have h2_ev := Metric.continuousWithinAt_iff.1 (hg'0_cont q.2 hq.2) (c / 4) hε
      -- Control `jetFun ((g q.1).val 0) y - jetFun ((g q.1).val 0) q.2 - (y - q.2) * (g q.1).val 1 q.2`:
      have hdy_o := (hasDerivWithinAt_iff_isLittleO.1 hdy)
      rw [Asymptotics.isLittleO_iff] at hdy_o
      have h3_ev := hdy_o hε
      rw [Metric.eventually_nhds_iff] at h1_ev
      obtain ⟨δ₁, hδ₁, h1⟩ := h1_ev
      obtain ⟨δ₂, hδ₂, h2⟩ := h2_ev
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h3_ev
      obtain ⟨δ₃, hδ₃, h3⟩ := h3_ev
      let δ := min δ₁ (min δ₂ δ₃)
      have hδ : 0 < δ := lt_min hδ₁ (lt_min hδ₂ hδ₃)
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
      refine ⟨δ, hδ, fun p hdist hp => ?_⟩
      have hdx : |p.1 - q.1| ≤ ‖p - q‖ := by
        simpa [Real.norm_eq_abs] using norm_fst_le (p - q)
      have hdy_le : |p.2 - q.2| ≤ ‖p - q‖ := by
        simpa [Real.norm_eq_abs] using norm_snd_le (p - q)
      have hdx_lt1 : dist p.1 q.1 < δ₁ := by
        rw [Real.dist_eq]; exact hdx.trans_lt (hdist.trans_le (min_le_left _ _))
      have hdy_lt2 : dist p.2 q.2 < δ₂ := by
        rw [Real.dist_eq]; exact hdy_le.trans_lt
          (hdist.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
      have hdy_lt3 : dist p.2 q.2 < δ₃ := by
        rw [Real.dist_eq]; exact hdy_le.trans_lt
          (hdist.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
      have hA : ‖jetFun ((g p.1).val 0) p.2 - jetFun ((g q.1).val 0) p.2 -
          ((p.1 - q.1 : ℝ) : ℂ) * jetFun ((deriv g q.1).val 0) p.2‖ ≤
          (c / 4) * |p.1 - q.1| := by
        rw [jetFun_of_mem _ hp.2, jetFun_of_mem _ hp.2, jetFun_of_mem _ hp.2]
        have hdiff_eq : (g p.1).val 0 ⟨p.2, hp.2⟩ - (g q.1).val 0 ⟨p.2, hp.2⟩ -
            ((p.1 - q.1 : ℝ) : ℂ) * (deriv g q.1).val 0 ⟨p.2, hp.2⟩ =
            (g p.1 - g q.1 - (p.1 - q.1) • deriv g q.1).val 0 ⟨p.2, hp.2⟩ := by
          simp [Complex.real_smul]
        rw [hdiff_eq]
        calc ‖(g p.1 - g q.1 - (p.1 - q.1) • deriv g q.1).val 0 ⟨p.2, hp.2⟩‖
            ≤ ((0 : Fin (k + 2)).1.factorial : ℝ) * ‖g p.1 - g q.1 - (p.1 - q.1) • deriv g q.1‖ :=
              apply_norm_le _ 0 _
          _ = ‖g p.1 - g q.1 - (p.1 - q.1) • deriv g q.1‖ := by simp
          _ ≤ (c / 4) * ‖p.1 - q.1‖ := h1 hdx_lt1
          _ = (c / 4) * |p.1 - q.1| := by rw [Real.norm_eq_abs]
      have hB : ‖((p.1 - q.1 : ℝ) : ℂ) *
          (jetFun ((deriv g q.1).val 0) p.2 - jetFun ((deriv g q.1).val 0) q.2)‖ ≤
          (c / 4) * |p.1 - q.1| := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have h2' : ‖jetFun ((deriv g q.1).val 0) p.2 - jetFun ((deriv g q.1).val 0) q.2‖ ≤ c / 4 :=
          (dist_eq_norm (jetFun ((deriv g q.1).val 0) p.2) (jetFun ((deriv g q.1).val 0) q.2) ▸
            h2 hp.2 hdy_lt2).le
        calc |p.1 - q.1| * ‖jetFun ((deriv g q.1).val 0) p.2 - jetFun ((deriv g q.1).val 0) q.2‖
            ≤ |p.1 - q.1| * (c / 4) := mul_le_mul_of_nonneg_left h2' (abs_nonneg _)
          _ = (c / 4) * |p.1 - q.1| := by ring
      have hC : ‖jetFun ((g q.1).val 0) p.2 - jetFun ((g q.1).val 0) q.2 -
          ((p.2 - q.2 : ℝ) : ℂ) * jetFun ((g q.1).val 1) q.2‖ ≤
          (c / 4) * |p.2 - q.2| := by
        have h3' := h3 hdy_lt3 hp.2
        simpa [Real.norm_eq_abs, Complex.real_smul, mul_comm] using h3'
      have hF'_eval : F' q (p - q) =
          ((p.1 - q.1 : ℝ) : ℂ) * jetFun ((deriv g q.1).val 0) q.2 +
          ((p.2 - q.2 : ℝ) : ℂ) * jetFun ((g q.1).val 1) q.2 := by
        change jetFun ((deriv g q.1).val 0) q.2 * ((p.1 - q.1 : ℝ) : ℂ) +
          jetFun ((g q.1).val 1) q.2 * ((p.2 - q.2 : ℝ) : ℂ) = _
        ring
      have hdecomp : F p - F q - F' q (p - q) =
          (jetFun ((g p.1).val 0) p.2 - jetFun ((g q.1).val 0) p.2 -
            ((p.1 - q.1 : ℝ) : ℂ) * jetFun ((deriv g q.1).val 0) p.2) +
          ((p.1 - q.1 : ℝ) : ℂ) *
            (jetFun ((deriv g q.1).val 0) p.2 - jetFun ((deriv g q.1).val 0) q.2) +
          (jetFun ((g q.1).val 0) p.2 - jetFun ((g q.1).val 0) q.2 -
            ((p.2 - q.2 : ℝ) : ℂ) * jetFun ((g q.1).val 1) q.2) := by
        dsimp only [F]
        rw [hF'_eval]; ring
      rw [hdecomp]
      have htri : ‖(jetFun ((g p.1).val 0) p.2 - jetFun ((g q.1).val 0) p.2 -
            ((p.1 - q.1 : ℝ) : ℂ) * jetFun ((deriv g q.1).val 0) p.2) +
          ((p.1 - q.1 : ℝ) : ℂ) *
            (jetFun ((deriv g q.1).val 0) p.2 - jetFun ((deriv g q.1).val 0) q.2) +
          (jetFun ((g q.1).val 0) p.2 - jetFun ((g q.1).val 0) q.2 -
            ((p.2 - q.2 : ℝ) : ℂ) * jetFun ((g q.1).val 1) q.2)‖ ≤
          ‖jetFun ((g p.1).val 0) p.2 - jetFun ((g q.1).val 0) p.2 -
            ((p.1 - q.1 : ℝ) : ℂ) * jetFun ((deriv g q.1).val 0) p.2‖ +
          ‖((p.1 - q.1 : ℝ) : ℂ) *
            (jetFun ((deriv g q.1).val 0) p.2 - jetFun ((deriv g q.1).val 0) q.2)‖ +
          ‖jetFun ((g q.1).val 0) p.2 - jetFun ((g q.1).val 0) q.2 -
            ((p.2 - q.2 : ℝ) : ℂ) * jetFun ((g q.1).val 1) q.2‖ := by
        have h1 := norm_add_le
          ((jetFun ((g p.1).val 0) p.2 - jetFun ((g q.1).val 0) p.2 -
            ((p.1 - q.1 : ℝ) : ℂ) * jetFun ((deriv g q.1).val 0) p.2) +
           ((p.1 - q.1 : ℝ) : ℂ) *
            (jetFun ((deriv g q.1).val 0) p.2 - jetFun ((deriv g q.1).val 0) q.2))
          (jetFun ((g q.1).val 0) p.2 - jetFun ((g q.1).val 0) q.2 -
            ((p.2 - q.2 : ℝ) : ℂ) * jetFun ((g q.1).val 1) q.2)
        have h2 := norm_add_le
          (jetFun ((g p.1).val 0) p.2 - jetFun ((g q.1).val 0) p.2 -
            ((p.1 - q.1 : ℝ) : ℂ) * jetFun ((deriv g q.1).val 0) p.2)
          (((p.1 - q.1 : ℝ) : ℂ) *
            (jetFun ((deriv g q.1).val 0) p.2 - jetFun ((deriv g q.1).val 0) q.2))
        linarith
      have hA' : (c / 4) * |p.1 - q.1| ≤ (c / 4) * ‖p - q‖ :=
        mul_le_mul_of_nonneg_left hdx (by positivity)
      have hC' : (c / 4) * |p.2 - q.2| ≤ (c / 4) * ‖p - q‖ :=
        mul_le_mul_of_nonneg_left hdy_le (by positivity)
      nlinarith [norm_nonneg (p - q), hc]
    let L₁ : ℂ →L[ℝ] (ℝ × ℝ →L[ℝ] ℂ) :=
      ContinuousLinearMap.smulRightL ℝ ℝ ℂ (ℝ × ℝ) ℂ
        (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ))
    let L₂ : ℂ →L[ℝ] (ℝ × ℝ →L[ℝ] ℂ) :=
      ContinuousLinearMap.smulRightL ℝ ℝ ℂ (ℝ × ℝ) ℂ
        (Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ))
    have hL₁_norm : ‖L₁‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => ?_
      rw [one_mul]
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg z) fun v => ?_
      change ‖(v.1 : ℂ) * z‖ ≤ ‖z‖ * ‖v‖
      rw [norm_mul, Complex.norm_real, mul_comm]
      exact mul_le_mul_of_nonneg_left (norm_fst_le v) (norm_nonneg z)
    have hL₂_norm : ‖L₂‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => ?_
      rw [one_mul]
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg z) fun v => ?_
      change ‖(v.2 : ℂ) * z‖ ≤ ‖z‖ * ‖v‖
      rw [norm_mul, Complex.norm_real, mul_comm]
      exact mul_le_mul_of_nonneg_left (norm_snd_le v) (norm_nonneg z)
    have hF'_eq : F' = fun q => L₁ (Fx q) + L₂ (Fy q) := by
      funext q; apply ContinuousLinearMap.ext; intro v
      change Fx q * (v.1 : ℂ) + Fy q * (v.2 : ℂ) = (v.1 : ℂ) * Fx q + (v.2 : ℂ) * Fy q
      ring
    have hF'_cd : ContDiffOn ℝ k F' s := by
      rw [hF'_eq]
      exact (L₁.contDiff.comp_contDiffOn hgx_on).add (L₂.contDiff.comp_contDiffOn hgy_on)
    have hF_cd : ContDiffOn ℝ (k + 1 : ℕ) F s := by
      rw [Nat.cast_add, Nat.cast_one,
        contDiffOn_succ_iff_hasFDerivWithinAt (by simp : ((k : ℕ) : WithTop ℕ∞) ≠ ∞)]
      intro x hx
      rw [Set.insert_eq_of_mem hx]
      exact ⟨s, self_mem_nhdsWithin, fun h => absurd h (by simp), F', hder, hF'_cd⟩
    refine ⟨hF_cd, fun q hq => ?_⟩
    have hfderiv_eq : EqOn (fderivWithin ℝ F s) F' s := fun p hp =>
      (hder p hp).fderivWithin (hs p hp)
    rw [← norm_iteratedFDerivWithin_fderivWithin hs hq,
      iteratedFDerivWithin_congr hfderiv_eq hq, hF'_eq]
    have hadd_fderiv := iteratedFDerivWithin_add_apply (i := k)
      ((L₁.contDiff.comp_contDiffOn hgx_on) q hq)
      ((L₂.contDiff.comp_contDiffOn hgy_on) q hq) hs hq
    change ‖iteratedFDerivWithin ℝ k ((L₁ ∘ Fx) + (L₂ ∘ Fy)) s q‖ ≤ _
    rw [hadd_fderiv]
    have hcomp1 : ‖iteratedFDerivWithin ℝ k (L₁ ∘ Fx) s q‖ ≤
        ‖L₁‖ * ‖iteratedFDerivWithin ℝ k Fx s q‖ := by
      rw [L₁.iteratedFDerivWithin_comp_left (hgx_on q hq) hs hq le_rfl]
      exact ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _
    have hcomp2 : ‖iteratedFDerivWithin ℝ k (L₂ ∘ Fy) s q‖ ≤
        ‖L₂‖ * ‖iteratedFDerivWithin ℝ k Fy s q‖ := by
      rw [L₂.iteratedFDerivWithin_comp_left (hgy_on q hq) hs hq le_rfl]
      exact ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _
    have hgx_iter : ∀ a ≤ k, ‖iteratedDeriv a gx q.1‖ ≤ ‖iteratedDeriv (a + 1) g q.1‖ := by
      intro a ha
      have hg' : ContDiff ℝ (((k : ℕ) : WithTop ℕ∞) + 1) g := by
        simpa [Nat.cast_add, Nat.cast_one] using hg
      have hda : ContDiff ℝ a (deriv g) :=
        ((contDiff_succ_iff_deriv.1 hg').2.2).of_le (by exact_mod_cast ha)
      have h1 : iteratedDeriv a gx q.1 = truncCLM (iteratedDeriv a (deriv g) q.1) :=
        clm_iteratedDeriv_comp_left (truncCLM.restrictScalars ℝ) a (deriv g) hda q.1
      rw [h1, ← iteratedDeriv_succ']
      exact truncCLM_norm_le _
    have hgy_iter : ∀ a ≤ k, ‖iteratedDeriv a gy q.1‖ ≤
        ((k + 1 : ℕ) : ℝ) * ‖iteratedDeriv a g q.1‖ := by
      intro a ha
      have hda : ContDiff ℝ a g := hg.of_le (by exact_mod_cast (ha.trans (Nat.le_succ k)))
      have h1 : iteratedDeriv a gy q.1 = shiftCLM (iteratedDeriv a g q.1) :=
        clm_iteratedDeriv_comp_left (shiftCLM.restrictScalars ℝ) a g hda q.1
      rw [h1]
      exact shiftCLM_norm_le _
    have hsum_x : ∑ a ∈ Finset.range (k + 1), ‖iteratedDeriv a gx q.1‖ ≤
        ∑ a ∈ Finset.range (k + 2), ‖iteratedDeriv a g q.1‖ := by
      calc ∑ a ∈ Finset.range (k + 1), ‖iteratedDeriv a gx q.1‖
          ≤ ∑ a ∈ Finset.range (k + 1), ‖iteratedDeriv (a + 1) g q.1‖ :=
            Finset.sum_le_sum fun a ha => hgx_iter a (Nat.le_of_lt_succ (Finset.mem_range.1 ha))
        _ ≤ ∑ a ∈ Finset.range (k + 1), ‖iteratedDeriv (a + 1) g q.1‖ + ‖iteratedDeriv 0 g q.1‖ :=
            le_add_of_nonneg_right (norm_nonneg _)
        _ = ∑ a ∈ Finset.range (k + 2), ‖iteratedDeriv a g q.1‖ :=
            (Finset.sum_range_succ' (fun a => ‖iteratedDeriv a g q.1‖) (k + 1)).symm
    have hsum_y : ∑ a ∈ Finset.range (k + 1), ‖iteratedDeriv a gy q.1‖ ≤
        ((k + 1 : ℕ) : ℝ) * ∑ a ∈ Finset.range (k + 2), ‖iteratedDeriv a g q.1‖ := by
      calc ∑ a ∈ Finset.range (k + 1), ‖iteratedDeriv a gy q.1‖
          ≤ ∑ a ∈ Finset.range (k + 1), ((k + 1 : ℕ) : ℝ) * ‖iteratedDeriv a g q.1‖ :=
            Finset.sum_le_sum fun a ha => hgy_iter a (Nat.le_of_lt_succ (Finset.mem_range.1 ha))
        _ = ((k + 1 : ℕ) : ℝ) * ∑ a ∈ Finset.range (k + 1), ‖iteratedDeriv a g q.1‖ := by
            rw [← Finset.mul_sum]
        _ ≤ ((k + 1 : ℕ) : ℝ) * ∑ a ∈ Finset.range (k + 2), ‖iteratedDeriv a g q.1‖ :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ _))
                (fun _ _ _ => norm_nonneg _))
              (Nat.cast_nonneg _)
    calc ‖iteratedFDerivWithin ℝ k (L₁ ∘ Fx) s q + iteratedFDerivWithin ℝ k (L₂ ∘ Fy) s q‖
        ≤ ‖iteratedFDerivWithin ℝ k (L₁ ∘ Fx) s q‖ +
            ‖iteratedFDerivWithin ℝ k (L₂ ∘ Fy) s q‖ := norm_add_le _ _
      _ ≤ 1 * ‖iteratedFDerivWithin ℝ k Fx s q‖ + 1 * ‖iteratedFDerivWithin ℝ k Fy s q‖ :=
          add_le_add
            (hcomp1.trans (mul_le_mul_of_nonneg_right hL₁_norm (norm_nonneg _)))
            (hcomp2.trans (mul_le_mul_of_nonneg_right hL₂_norm (norm_nonneg _)))
      _ = ‖iteratedFDerivWithin ℝ k Fx s q‖ + ‖iteratedFDerivWithin ℝ k Fy s q‖ := by ring
      _ ≤ ((k + 1).factorial : ℝ) * ∑ a ∈ Finset.range (k + 1), ‖iteratedDeriv a gx q.1‖ +
          ((k + 1).factorial : ℝ) * ∑ a ∈ Finset.range (k + 1), ‖iteratedDeriv a gy q.1‖ :=
          add_le_add (hgx_bd q hq) (hgy_bd q hq)
      _ ≤ ((k + 1).factorial : ℝ) * ∑ a ∈ Finset.range (k + 2), ‖iteratedDeriv a g q.1‖ +
          ((k + 1).factorial : ℝ) *
            (((k + 1 : ℕ) : ℝ) * ∑ a ∈ Finset.range (k + 2), ‖iteratedDeriv a g q.1‖) :=
          add_le_add
            (mul_le_mul_of_nonneg_left hsum_x (Nat.cast_nonneg _))
            (mul_le_mul_of_nonneg_left hsum_y (Nat.cast_nonneg _))
      _ = ((k + 2).factorial : ℝ) * ∑ a ∈ Finset.range (k + 2), ‖iteratedDeriv a g q.1‖ := by
          rw [Nat.factorial_succ (k + 1)]; push_cast; ring

/-- Real-valued version of `curve_contDiffOn_and_bound_complex`, applicable at any order `k ≤ m`
for a curve `g : ℝ → JetC i lo hi` (`m ≤ i`). -/
theorem curve_contDiffOn_and_bound {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi)
    {i m : ℕ} (hmi : m ≤ i) (g : ℝ → JetC i lo hi) (hg : ContDiff ℝ m g) :
    ContDiffOn ℝ m (fun q : ℝ × ℝ => (jetFun ((g q.1).val 0) q.2).re)
      ((univ : Set ℝ) ×ˢ Eset lo hi) ∧
    ∀ k ≤ m, ∀ q ∈ (univ : Set ℝ) ×ˢ Eset lo hi,
      ‖iteratedFDerivWithin ℝ k (fun q : ℝ × ℝ => (jetFun ((g q.1).val 0) q.2).re)
          ((univ : Set ℝ) ×ˢ Eset lo hi) q‖ ≤
        ((k + 1).factorial : ℝ) * ∑ a ∈ Finset.range (k + 1), ‖iteratedDeriv a g q.1‖ := by
  -- Helper truncation `JetC i →L[ℂ] JetC r` for any `r ≤ i`
  have htrunc' : ∀ (r : ℕ) (hr : r ≤ i),
      ∃ T : JetC i lo hi →L[ℂ] JetC r lo hi,
        (∀ f, ‖T f‖ ≤ ‖f‖) ∧ ∀ f, (T f).val 0 = f.val 0 := by
    intro r hr
    let Tlin : JetC i lo hi →ₗ[ℂ] JetC r lo hi :=
      { toFun := fun f =>
          { val := fun j => f.val ⟨j.1, lt_of_lt_of_le j.2 (Nat.add_le_add_right hr 1)⟩
            ftc_pos := fun j _ _ hlo' ha hb =>
              f.ftc_pos ⟨j.1, lt_of_lt_of_le j.2 hr⟩ hlo' ha hb
            ftc_neg := fun j _ _ hlo' ha hb =>
              f.ftc_neg ⟨j.1, lt_of_lt_of_le j.2 hr⟩ hlo' ha hb }
        map_add' := fun _ _ => by ext j y; rfl
        map_smul' := fun _ _ => by ext j y; rfl }
    let T : JetC i lo hi →L[ℂ] JetC r lo hi :=
      LinearMap.mkContinuous Tlin 1 (fun f => by
        rw [one_mul, norm_def, norm_def]
        dsimp only [Tlin, LinearMap.coe_mk, AddHom.coe_mk]
        let Fterm : ℕ → ℝ := fun n =>
          if h : n < i + 1 then (1 / (n.factorial : ℝ)) * ‖f.val ⟨n, h⟩‖ else 0
        have hL : ∑ j : Fin (r + 1), (1 / (j.1.factorial : ℝ)) *
            ‖f.val ⟨j.1, lt_of_lt_of_le j.2 (Nat.add_le_add_right hr 1)⟩‖ =
            ∑ n ∈ Finset.range (r + 1), Fterm n := by
          rw [← Fin.sum_univ_eq_sum_range Fterm (r + 1)]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hj2 : j.1 < i + 1 := lt_of_lt_of_le j.2 (Nat.add_le_add_right hr 1)
          simp only [Fterm, hj2, ↓reduceDIte]
        have hR : ∑ j : Fin (i + 1), (1 / (j.1.factorial : ℝ)) * ‖f.val j‖ =
            ∑ n ∈ Finset.range (i + 1), Fterm n := by
          rw [← Fin.sum_univ_eq_sum_range Fterm (i + 1)]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [Fterm, j.2, ↓reduceDIte]
        rw [hL, hR]
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_mono (Nat.add_le_add_right hr 1))
          (fun n _ _ => by dsimp only [Fterm]; split_ifs <;> positivity))
    refine ⟨T, fun f => (T.le_opNorm f).trans ?_, fun _ => rfl⟩
    have hTn : ‖T‖ ≤ 1 := LinearMap.mkContinuous_norm_le Tlin zero_le_one _
    simpa using mul_le_mul_of_nonneg_right hTn (norm_nonneg f)
  obtain ⟨Tm, hTm_n, hTm_0⟩ := htrunc' m hmi
  have hcm := curve_contDiffOn_and_bound_complex hlo hlt m (Tm ∘ g)
    ((Tm.restrictScalars ℝ).contDiff.comp hg)
  have hfun_eq : (fun q : ℝ × ℝ => (jetFun ((g q.1).val 0) q.2).re) =
      Complex.reCLM ∘ (fun q : ℝ × ℝ => jetFun (((Tm ∘ g) q.1).val 0) q.2) := by
    ext q; simp [hTm_0]
  refine ⟨by rw [hfun_eq]; exact Complex.reCLM.contDiff.comp_contDiffOn hcm.1, fun k hk q hq => ?_⟩
  obtain ⟨Tk, hTk_n, hTk_0⟩ := htrunc' k (hk.trans hmi)
  have hgk_cd : ContDiff ℝ k (Tk ∘ g) :=
    (Tk.restrictScalars ℝ).contDiff.comp (hg.of_le (by exact_mod_cast hk))
  obtain ⟨hck_on, hck_bd⟩ := curve_contDiffOn_and_bound_complex hlo hlt k (Tk ∘ g) hgk_cd
  have hfun_k : (fun q : ℝ × ℝ => (jetFun ((g q.1).val 0) q.2).re) =
      Complex.reCLM ∘ (fun q : ℝ × ℝ => jetFun (((Tk ∘ g) q.1).val 0) q.2) := by
    ext q; simp [hTk_0]
  rw [hfun_k, Complex.reCLM.iteratedFDerivWithin_comp_left (hck_on q hq)
    (uniqueDiffOn_univ_prod_Eset hlo hlt) hq le_rfl]
  have hre_norm : ‖Complex.reCLM‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => ?_
    rw [one_mul]; exact Complex.abs_re_le_norm z
  calc ‖Complex.reCLM.compContinuousMultilinearMap
          (iteratedFDerivWithin ℝ k (fun q : ℝ × ℝ => jetFun (((Tk ∘ g) q.1).val 0) q.2)
            ((univ : Set ℝ) ×ˢ Eset lo hi) q)‖
      ≤ ‖Complex.reCLM‖ * ‖iteratedFDerivWithin ℝ k
          (fun q : ℝ × ℝ => jetFun (((Tk ∘ g) q.1).val 0) q.2)
          ((univ : Set ℝ) ×ˢ Eset lo hi) q‖ :=
        ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _
    _ ≤ 1 * (((k + 1).factorial : ℝ) * ∑ a ∈ Finset.range (k + 1), ‖iteratedDeriv a (Tk ∘ g) q.1‖) :=
        mul_le_mul hre_norm (hck_bd q hq) (norm_nonneg _) zero_le_one
    _ ≤ ((k + 1).factorial : ℝ) * ∑ a ∈ Finset.range (k + 1), ‖iteratedDeriv a g q.1‖ := by
        rw [one_mul]
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a ha => ?_) (Nat.cast_nonneg _)
        have ha_le : a ≤ k := Nat.le_of_lt_succ (Finset.mem_range.1 ha)
        have hda : ContDiff ℝ a g := hg.of_le (by exact_mod_cast (ha_le.trans hk))
        change ‖iteratedDeriv a ((Tk.restrictScalars ℝ) ∘ g) q.1‖ ≤ _
        rw [clm_iteratedDeriv_comp_left (Tk.restrictScalars ℝ) a g hda q.1]
        exact hTk_n _

/-- Joint `(t, (x, y))` `C¹` regularity on `Icc t₁ t₂ ×ˢ (univ ×ˢ Eset lo hi)` for a time-dependent
jet family `g : ℝ → ℝ → JetC i lo hi` (`1 ≤ i`) with continuous `(t, x) ↦ g t x`, `∂_t g t x`,
and `∂_x g t x`. -/
theorem curve_c1_time {lo hi t₁ t₂ : ℝ} (hlo : 0 < lo) (hlt : lo < hi) (ht : t₁ < t₂)
    {i : ℕ} (hi1 : 1 ≤ i) (g gt gx : ℝ → ℝ → JetC i lo hi)
    (hg_cont : ContinuousOn (fun p : ℝ × ℝ => g p.1 p.2) (Icc t₁ t₂ ×ˢ univ))
    (hgt_cont : ContinuousOn (fun p : ℝ × ℝ => gt p.1 p.2) (Icc t₁ t₂ ×ˢ univ))
    (hgx_cont : ContinuousOn (fun p : ℝ × ℝ => gx p.1 p.2) (Icc t₁ t₂ ×ˢ univ))
    (hdt : ∀ t ∈ Icc t₁ t₂, ∀ x : ℝ, HasDerivWithinAt (fun s => g s x) (gt t x) (Icc t₁ t₂) t)
    (hdx : ∀ t ∈ Icc t₁ t₂, ∀ x : ℝ, HasDerivAt (fun ξ => g t ξ) (gx t x) x) :
    ContDiffOn ℝ 1 (fun a : ℝ × (ℝ × ℝ) => (jetFun ((g a.1 a.2.1).val 0) a.2.2).re)
      (Icc t₁ t₂ ×ˢ ((univ : Set ℝ) ×ˢ Eset lo hi)) := by
  let S : Set (ℝ × (ℝ × ℝ)) := Icc t₁ t₂ ×ˢ ((univ : Set ℝ) ×ˢ Eset lo hi)
  have hS : UniqueDiffOn ℝ S :=
    (uniqueDiffOn_Icc ht).prod (uniqueDiffOn_univ_prod_Eset hlo hlt)
  let F : ℝ × (ℝ × ℝ) → ℂ := fun a => jetFun ((g a.1 a.2.1).val 0) a.2.2
  let Ft : ℝ × (ℝ × ℝ) → ℂ := fun a => jetFun ((gt a.1 a.2.1).val 0) a.2.2
  let Fx : ℝ × (ℝ × ℝ) → ℂ := fun a => jetFun ((gx a.1 a.2.1).val 0) a.2.2
  let Fy : ℝ × (ℝ × ℝ) → ℂ := fun a => jetFun ((g a.1 a.2.1).val ⟨1, by omega⟩) a.2.2
  let p_t : ℝ × (ℝ × ℝ) →L[ℝ] ℂ := Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ))
  let p_x : ℝ × (ℝ × ℝ) →L[ℝ] ℂ :=
    Complex.ofRealCLM.comp ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
  let p_y : ℝ × (ℝ × ℝ) →L[ℝ] ℂ :=
    Complex.ofRealCLM.comp ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
  let F' : ℝ × (ℝ × ℝ) → (ℝ × (ℝ × ℝ) →L[ℝ] ℂ) := fun a =>
    Ft a • p_t + Fx a • p_x + Fy a • p_y
  have heval_cont : ∀ (h : ℝ → ℝ → JetC i lo hi) (k : Fin (i + 1)),
      ContinuousOn (fun p : ℝ × ℝ => h p.1 p.2) (Icc t₁ t₂ ×ˢ univ) →
      ContinuousOn (fun a : ℝ × (ℝ × ℝ) => jetFun ((h a.1 a.2.1).val k) a.2.2) S := by
    intro h k hh
    rw [continuousOn_iff_continuous_domRestrict]
    have heq : S.domRestrict (fun a : ℝ × (ℝ × ℝ) => jetFun ((h a.1 a.2.1).val k) a.2.2) =
        fun p : S => (h p.1.1 p.1.2.1).val k ⟨p.1.2.2, p.2.2.2⟩ := by
      ext ⟨⟨t, ⟨x, y⟩⟩, ⟨_, ⟨_, hy⟩⟩⟩; exact jetFun_of_mem _ hy
    rw [heq]
    have h1 : Continuous (fun p : S => (h p.1.1 p.1.2.1).val k) := by
      have hmaps : Continuous (fun p : S => (⟨(p.1.1, p.1.2.1), ⟨p.2.1, trivial⟩⟩ :
          ((Icc t₁ t₂ ×ˢ (univ : Set ℝ)) : Set (ℝ × ℝ)))) :=
        Continuous.subtype_mk
          ((continuous_fst.comp continuous_subtypeVal).prodMk
            (continuous_fst.comp (continuous_snd.comp continuous_subtypeVal))) _
      exact (continuous_val k).comp ((continuousOn_iff_continuous_domRestrict.1 hh).comp hmaps)
    have h2 : Continuous (fun p : S => (⟨p.1.2.2, p.2.2.2⟩ : Eset lo hi)) :=
      Continuous.subtype_mk (continuous_snd.comp (continuous_snd.comp continuous_subtypeVal)) _
    exact continuous_eval.comp (h1.prodMk h2)
  have hF'_cont : ContinuousOn F' S := by
    have h1 := heval_cont gt 0 hgt_cont
    have h2 := heval_cont gx 0 hgx_cont
    have h3 := heval_cont g ⟨1, by omega⟩ hg_cont
    let L₁ : ℂ →L[ℝ] (ℝ × (ℝ × ℝ) →L[ℝ] ℂ) :=
      ContinuousLinearMap.smulRightL ℝ ℝ ℂ (ℝ × (ℝ × ℝ)) ℂ p_t
    let L₂ : ℂ →L[ℝ] (ℝ × (ℝ × ℝ) →L[ℝ] ℂ) :=
      ContinuousLinearMap.smulRightL ℝ ℝ ℂ (ℝ × (ℝ × ℝ)) ℂ p_x
    let L₃ : ℂ →L[ℝ] (ℝ × (ℝ × ℝ) →L[ℝ] ℂ) :=
      ContinuousLinearMap.smulRightL ℝ ℝ ℂ (ℝ × (ℝ × ℝ)) ℂ p_y
    have hF'_eq : F' = fun a => L₁ (Ft a) + L₂ (Fx a) + L₃ (Fy a) := by
      funext a; apply ContinuousLinearMap.ext; intro v
      change Ft a * (v.1 : ℂ) + Fx a * (v.2.1 : ℂ) + Fy a * (v.2.2 : ℂ) =
        (v.1 : ℂ) * Ft a + (v.2.1 : ℂ) * Fx a + (v.2.2 : ℂ) * Fy a
      ring
    rw [hF'_eq]
    exact ((L₁.continuous.comp_continuousOn h1).add (L₂.continuous.comp_continuousOn h2)).add
      (L₃.continuous.comp_continuousOn h3)
  have hder : ∀ a ∈ S, HasFDerivWithinAt F (F' a) S a := by
    intro a ha
    rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro c hc
    have hε : 0 < c / 8 := by positivity
    -- 1. `g` differentiable in `x` at `(a.1, a.2.1)`:
    have hdx_o := (Asymptotics.isLittleO_iff.1 (hasDerivAt_iff_isLittleO.1 (hdx a.1 ha.1 a.2.1))) hε
    rw [Metric.eventually_nhds_iff] at hdx_o
    obtain ⟨δ₁, hδ₁, h1⟩ := hdx_o
    -- 2. `gt` continuous at `(a.1, a.2.1)`:
    obtain ⟨δ₃, hδ₃, h3⟩ := Metric.continuousWithinAt_iff.1
      (hgt_cont (a.1, a.2.1) ⟨ha.1, trivial⟩) (c / 8) hε
    -- 3. `g(a.1, a.2.1)` differentiable in `y` at `a.2.2`:
    have hdy := (g a.1 a.2.1).hasDerivWithinAt_Eset hlo ⟨0, by omega⟩ ha.2.2
    have hdy_o := (Asymptotics.isLittleO_iff.1 (hasDerivWithinAt_iff_isLittleO.1 hdy)) hε
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hdy_o
    obtain ⟨δ₄, hδ₄, h4⟩ := hdy_o
    -- 4. `gt(a.1, a.2.1).val 0` and `gx(a.1, a.2.1).val 0` continuous in `y` at `a.2.2`:
    obtain ⟨δ₅, hδ₅, h5⟩ := Metric.continuousWithinAt_iff.1
      ((jetFun_continuousOn_Eset ((gt a.1 a.2.1).val 0)) a.2.2 ha.2.2) (c / 8) hε
    obtain ⟨δ₆, hδ₆, h6⟩ := Metric.continuousWithinAt_iff.1
      ((jetFun_continuousOn_Eset ((gx a.1 a.2.1).val 0)) a.2.2 ha.2.2) (c / 8) hε
    let δ := min δ₁ (min (min δ₃ δ₄) (min δ₅ δ₆))
    have hδ : 0 < δ := lt_min hδ₁ (lt_min (lt_min hδ₃ hδ₄) (lt_min hδ₅ hδ₆))
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
    refine ⟨δ, hδ, fun b hdist hb => ?_⟩
    have hdt_le : |b.1 - a.1| ≤ ‖b - a‖ := by
      simpa [Real.norm_eq_abs] using norm_fst_le (b - a)
    have hdx_le : |b.2.1 - a.2.1| ≤ ‖b - a‖ := by
      calc |b.2.1 - a.2.1| = ‖(b - a).2.1‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖(b - a).2‖ := norm_fst_le (b - a).2
        _ ≤ ‖b - a‖ := norm_snd_le (b - a)
    have hdy_le : |b.2.2 - a.2.2| ≤ ‖b - a‖ := by
      calc |b.2.2 - a.2.2| = ‖(b - a).2.2‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖(b - a).2‖ := norm_snd_le (b - a).2
        _ ≤ ‖b - a‖ := norm_snd_le (b - a)
    have hdist_t : dist b.1 a.1 < δ := by rw [Real.dist_eq]; exact hdt_le.trans_lt hdist
    have hdist_x : dist b.2.1 a.2.1 < δ := by rw [Real.dist_eq]; exact hdx_le.trans_lt hdist
    have hdist_y : dist b.2.2 a.2.2 < δ := by rw [Real.dist_eq]; exact hdy_le.trans_lt hdist
    -- MVT in `t` for `s ↦ g s b.2.1 - g s a.2.1 - (s - a.1) • (gt a.1 a.2.1 - gt a.1 a.2.1)`:
    -- Actually even simpler: MVT for `s ↦ g s b.2.1 - s • gt a.1 a.2.1` between `a.1` and `b.1`!
    have hmvt : ‖(g b.1 b.2.1 - g a.1 b.2.1) - (b.1 - a.1) • gt a.1 a.2.1‖ ≤
        (c / 8) * |b.1 - a.1| := by
      let φ : ℝ → JetC i lo hi := fun s => g s b.2.1 - s • gt a.1 a.2.1
      have hφ_der : ∀ s ∈ Icc t₁ t₂,
          HasDerivWithinAt φ (gt s b.2.1 - gt a.1 a.2.1) (Icc t₁ t₂) s := fun s hs => by
        have hlin : HasDerivWithinAt (fun u : ℝ => u • gt a.1 a.2.1) (gt a.1 a.2.1) (Icc t₁ t₂) s := by
          simpa using (hasDerivWithinAt_id s (Icc t₁ t₂)).smul_const (gt a.1 a.2.1)
        exact (hdt s hs b.2.1).sub hlin
      have hφ_bd : ∀ s ∈ uIcc a.1 b.1, ‖gt s b.2.1 - gt a.1 a.2.1‖ ≤ c / 8 := by
        intro s hs
        have hsI : s ∈ Icc t₁ t₂ := (uIcc_subset_Icc ha.1 hb.1) hs
        have hsd : dist (s, b.2.1) (a.1, a.2.1) < δ₃ := by
          rw [Prod.dist_eq, max_lt_iff]
          refine ⟨?_, hdist_x.trans_le ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))⟩
          rw [Real.dist_eq]
          have h1s : |s - a.1| ≤ |b.1 - a.1| := by
            rw [Set.mem_uIcc] at hs
            rcases hs with ⟨hs1, hs2⟩ | ⟨hs1, hs2⟩
            · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
            · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
          exact h1s.trans_lt (by
            rw [Real.dist_eq] at hdist_t
            exact hdist_t.trans_le ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))))
        exact (dist_eq_norm (gt s b.2.1) (gt a.1 a.2.1) ▸ h3 ⟨hsI, trivial⟩ hsd).le
      have hφ_eq : φ b.1 - φ a.1 = (g b.1 b.2.1 - g a.1 b.2.1) - (b.1 - a.1) • gt a.1 a.2.1 := by
        dsimp only [φ]; rw [sub_smul]; abel
      rw [← hφ_eq]
      have hconv : Convex ℝ (uIcc a.1 b.1) := convex_uIcc _ _
      have hdiff_u : ∀ s ∈ uIcc a.1 b.1,
          HasDerivWithinAt φ (gt s b.2.1 - gt a.1 a.2.1) (uIcc a.1 b.1) s := fun s hs =>
        (hφ_der s (uIcc_subset_Icc ha.1 hb.1 hs)).mono (uIcc_subset_Icc ha.1 hb.1)
      have hlip := hconv.norm_image_sub_le_of_norm_hasDerivWithin_le hdiff_u hφ_bd
        left_mem_uIcc right_mem_uIcc
      simpa [Real.norm_eq_abs] using hlip
    -- Now assemble the 4 pieces:
    -- `F b - F a - F' a (b - a)`
    -- `= [g(b.1,b.2.1)(b.2.2) - g(a.1,b.2.1)(b.2.2) - (b.1-a.1)*gt(a.1,a.2.1)(b.2.2)]` (≤ c/8 |dt|)
    -- `+ (b.1-a.1) * [gt(a.1,a.2.1)(b.2.2) - gt(a.1,a.2.1)(a.2.2)]` (≤ c/8 |dt|)
    -- `+ [g(a.1,b.2.1)(b.2.2) - g(a.1,a.2.1)(b.2.2) - (b.2.1-a.2.1)*gx(a.1,a.2.1)(b.2.2)]` (≤ c/8 |dx|)
    -- `+ (b.2.1-a.2.1) * [gx(a.1,a.2.1)(b.2.2) - gx(a.1,a.2.1)(a.2.2)]` (≤ c/8 |dx|)
    -- `+ [g(a.1,a.2.1)(b.2.2) - g(a.1,a.2.1)(a.2.2) - (b.2.2-a.2.2)*g_y(a.1,a.2.1)(a.2.2)]` (≤ c/8 |dy|)
    have hP1 : ‖jetFun ((g b.1 b.2.1).val 0) b.2.2 - jetFun ((g a.1 b.2.1).val 0) b.2.2 -
        ((b.1 - a.1 : ℝ) : ℂ) * jetFun ((gt a.1 a.2.1).val 0) b.2.2‖ ≤ (c / 8) * |b.1 - a.1| := by
      rw [jetFun_of_mem _ hb.2.2, jetFun_of_mem _ hb.2.2, jetFun_of_mem _ hb.2.2]
      have heq : (g b.1 b.2.1).val 0 ⟨b.2.2, hb.2.2⟩ - (g a.1 b.2.1).val 0 ⟨b.2.2, hb.2.2⟩ -
          ((b.1 - a.1 : ℝ) : ℂ) * (gt a.1 a.2.1).val 0 ⟨b.2.2, hb.2.2⟩ =
          ((g b.1 b.2.1 - g a.1 b.2.1) - (b.1 - a.1) • gt a.1 a.2.1).val 0 ⟨b.2.2, hb.2.2⟩ := by
        simp [Complex.real_smul]
      rw [heq]
      have h0le : ‖((g b.1 b.2.1 - g a.1 b.2.1) - (b.1 - a.1) • gt a.1 a.2.1).val 0 ⟨b.2.2, hb.2.2⟩‖ ≤
          ‖(g b.1 b.2.1 - g a.1 b.2.1) - (b.1 - a.1) • gt a.1 a.2.1‖ := by
        simpa using apply_norm_le ((g b.1 b.2.1 - g a.1 b.2.1) - (b.1 - a.1) • gt a.1 a.2.1) 0 ⟨b.2.2, hb.2.2⟩
      exact h0le.trans hmvt
    have hP2 : ‖((b.1 - a.1 : ℝ) : ℂ) *
        (jetFun ((gt a.1 a.2.1).val 0) b.2.2 - jetFun ((gt a.1 a.2.1).val 0) a.2.2)‖ ≤
        (c / 8) * |b.1 - a.1| := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have h5' : ‖jetFun ((gt a.1 a.2.1).val 0) b.2.2 - jetFun ((gt a.1 a.2.1).val 0) a.2.2‖ ≤ c / 8 :=
        (dist_eq_norm (jetFun ((gt a.1 a.2.1).val 0) b.2.2) (jetFun ((gt a.1 a.2.1).val 0) a.2.2) ▸
          h5 hb.2.2 (hdist_y.trans_le
            ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))).le
      calc |b.1 - a.1| * _ ≤ |b.1 - a.1| * (c / 8) := mul_le_mul_of_nonneg_left h5' (abs_nonneg _)
        _ = (c / 8) * |b.1 - a.1| := by ring
    have hP3 : ‖jetFun ((g a.1 b.2.1).val 0) b.2.2 - jetFun ((g a.1 a.2.1).val 0) b.2.2 -
        ((b.2.1 - a.2.1 : ℝ) : ℂ) * jetFun ((gx a.1 a.2.1).val 0) b.2.2‖ ≤
        (c / 8) * |b.2.1 - a.2.1| := by
      rw [jetFun_of_mem _ hb.2.2, jetFun_of_mem _ hb.2.2, jetFun_of_mem _ hb.2.2]
      have heq : (g a.1 b.2.1).val 0 ⟨b.2.2, hb.2.2⟩ - (g a.1 a.2.1).val 0 ⟨b.2.2, hb.2.2⟩ -
          ((b.2.1 - a.2.1 : ℝ) : ℂ) * (gx a.1 a.2.1).val 0 ⟨b.2.2, hb.2.2⟩ =
          (g a.1 b.2.1 - g a.1 a.2.1 - (b.2.1 - a.2.1) • gx a.1 a.2.1).val 0 ⟨b.2.2, hb.2.2⟩ := by
        simp [Complex.real_smul]
      rw [heq]
      have h1' := h1 (hdist_x.trans_le (min_le_left _ _))
      have h0le : ‖(g a.1 b.2.1 - g a.1 a.2.1 - (b.2.1 - a.2.1) • gx a.1 a.2.1).val 0 ⟨b.2.2, hb.2.2⟩‖ ≤
          ‖g a.1 b.2.1 - g a.1 a.2.1 - (b.2.1 - a.2.1) • gx a.1 a.2.1‖ := by
        simpa using apply_norm_le (g a.1 b.2.1 - g a.1 a.2.1 - (b.2.1 - a.2.1) • gx a.1 a.2.1) 0 ⟨b.2.2, hb.2.2⟩
      exact h0le.trans (by simpa [Real.norm_eq_abs] using h1')
    have hP4 : ‖((b.2.1 - a.2.1 : ℝ) : ℂ) *
        (jetFun ((gx a.1 a.2.1).val 0) b.2.2 - jetFun ((gx a.1 a.2.1).val 0) a.2.2)‖ ≤
        (c / 8) * |b.2.1 - a.2.1| := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have h6' : ‖jetFun ((gx a.1 a.2.1).val 0) b.2.2 - jetFun ((gx a.1 a.2.1).val 0) a.2.2‖ ≤ c / 8 :=
        (dist_eq_norm (jetFun ((gx a.1 a.2.1).val 0) b.2.2) (jetFun ((gx a.1 a.2.1).val 0) a.2.2) ▸
          h6 hb.2.2 (hdist_y.trans_le
            ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))).le
      calc |b.2.1 - a.2.1| * _ ≤ |b.2.1 - a.2.1| * (c / 8) :=
            mul_le_mul_of_nonneg_left h6' (abs_nonneg _)
        _ = (c / 8) * |b.2.1 - a.2.1| := by ring
    have hP5 : ‖jetFun ((g a.1 a.2.1).val 0) b.2.2 - jetFun ((g a.1 a.2.1).val 0) a.2.2 -
        ((b.2.2 - a.2.2 : ℝ) : ℂ) * jetFun ((g a.1 a.2.1).val ⟨1, by omega⟩) a.2.2‖ ≤
        (c / 8) * |b.2.2 - a.2.2| := by
      have h4' := h4 (hdist_y.trans_le
        ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))) hb.2.2
      simpa [Real.norm_eq_abs, Complex.real_smul, mul_comm] using h4'
    have hF'_eval : F' a (b - a) =
        ((b.1 - a.1 : ℝ) : ℂ) * jetFun ((gt a.1 a.2.1).val 0) a.2.2 +
        ((b.2.1 - a.2.1 : ℝ) : ℂ) * jetFun ((gx a.1 a.2.1).val 0) a.2.2 +
        ((b.2.2 - a.2.2 : ℝ) : ℂ) * jetFun ((g a.1 a.2.1).val ⟨1, by omega⟩) a.2.2 := by
      change jetFun ((gt a.1 a.2.1).val 0) a.2.2 * ((b.1 - a.1 : ℝ) : ℂ) +
        jetFun ((gx a.1 a.2.1).val 0) a.2.2 * ((b.2.1 - a.2.1 : ℝ) : ℂ) +
        jetFun ((g a.1 a.2.1).val ⟨1, by omega⟩) a.2.2 * ((b.2.2 - a.2.2 : ℝ) : ℂ) = _
      ring
    set T1 : ℂ := jetFun ((g b.1 b.2.1).val 0) b.2.2 - jetFun ((g a.1 b.2.1).val 0) b.2.2 -
      ((b.1 - a.1 : ℝ) : ℂ) * jetFun ((gt a.1 a.2.1).val 0) b.2.2
    set T2 : ℂ := ((b.1 - a.1 : ℝ) : ℂ) *
      (jetFun ((gt a.1 a.2.1).val 0) b.2.2 - jetFun ((gt a.1 a.2.1).val 0) a.2.2)
    set T3 : ℂ := jetFun ((g a.1 b.2.1).val 0) b.2.2 - jetFun ((g a.1 a.2.1).val 0) b.2.2 -
      ((b.2.1 - a.2.1 : ℝ) : ℂ) * jetFun ((gx a.1 a.2.1).val 0) b.2.2
    set T4 : ℂ := ((b.2.1 - a.2.1 : ℝ) : ℂ) *
      (jetFun ((gx a.1 a.2.1).val 0) b.2.2 - jetFun ((gx a.1 a.2.1).val 0) a.2.2)
    set T5 : ℂ := jetFun ((g a.1 a.2.1).val 0) b.2.2 - jetFun ((g a.1 a.2.1).val 0) a.2.2 -
      ((b.2.2 - a.2.2 : ℝ) : ℂ) * jetFun ((g a.1 a.2.1).val ⟨1, by omega⟩) a.2.2
    have hdecomp : F b - F a - F' a (b - a) = (T1 + T2) + (T3 + T4) + T5 := by
      dsimp only [F, T1, T2, T3, T4, T5]; rw [hF'_eval]; ring
    rw [hdecomp]
    have htri : ‖(T1 + T2) + (T3 + T4) + T5‖ ≤ ‖T1‖ + ‖T2‖ + ‖T3‖ + ‖T4‖ + ‖T5‖ := by
      have h1 := norm_add_le ((T1 + T2) + (T3 + T4)) T5
      have h2 := norm_add_le (T1 + T2) (T3 + T4)
      have h3 := norm_add_le T1 T2
      have h4 := norm_add_le T3 T4
      linarith
    have hbd1 : ‖T1‖ ≤ (c / 8) * ‖b - a‖ := hP1.trans (mul_le_mul_of_nonneg_left hdt_le (by positivity))
    have hbd2 : ‖T2‖ ≤ (c / 8) * ‖b - a‖ := hP2.trans (mul_le_mul_of_nonneg_left hdt_le (by positivity))
    have hbd3 : ‖T3‖ ≤ (c / 8) * ‖b - a‖ := hP3.trans (mul_le_mul_of_nonneg_left hdx_le (by positivity))
    have hbd4 : ‖T4‖ ≤ (c / 8) * ‖b - a‖ := hP4.trans (mul_le_mul_of_nonneg_left hdx_le (by positivity))
    have hbd5 : ‖T5‖ ≤ (c / 8) * ‖b - a‖ := hP5.trans (mul_le_mul_of_nonneg_left hdy_le (by positivity))
    nlinarith [htri, hbd1, hbd2, hbd3, hbd4, hbd5, norm_nonneg (b - a), hc]
  have hF_c1 : ContDiffOn ℝ 1 F S := by
    rw [show (1 : WithTop ℕ∞) = ((0 : ℕ) : WithTop ℕ∞) + 1 by rfl,
      contDiffOn_succ_iff_hasFDerivWithinAt (by simp : ((0 : ℕ) : WithTop ℕ∞) ≠ ∞)]
    intro x hx
    rw [Set.insert_eq_of_mem hx]
    exact ⟨S, self_mem_nhdsWithin, fun h => absurd h (by simp), F', hder, contDiffOn_zero.2 hF'_cont⟩
  exact Complex.reCLM.contDiff.comp_contDiffOn hF_c1

/-! ### 6. Linear `C^i(ℝ, ℂ)` extension operator `ext1DJet` via `SQG.StripExt.stripExtOp` -/

/-- Linear `C^i(ℝ, ℂ)` extension of a jet `f : JetC i lo hi` from `Eset lo hi` to all of `ℝ`,
built from `SQG.StripExt.stripExtOp` applied to the real and imaginary parts. -/
def ext1DJet (hlo : 0 < lo) (hlt : lo < hi) (f : JetC i lo hi) (y : ℝ) : ℂ :=
  ((StripExt.stripExtOp lo hi hlo hlt i (fun q => (jetFun (f.val 0) q.2).re) (0, y) : ℝ) : ℂ) +
  I * ((StripExt.stripExtOp lo hi hlo hlt i (fun q => (jetFun (f.val 0) q.2).im) (0, y) : ℝ) : ℂ)

lemma ext1DJet_eq_of_mem (hlo : 0 < lo) (hlt : lo < hi) (f : JetC i lo hi)
    {y : ℝ} (hy : y ∈ Eset lo hi) :
    ext1DJet hlo hlt f y = f.val 0 ⟨y, hy⟩ := by
  have hyu : ((0 : ℝ), y).2 ∈ Icc (-hi) (-lo) ∪ Icc lo hi := by
    simpa [Eset_eq_union hlo] using hy
  dsimp only [ext1DJet]
  rw [StripExt.stripExtOp_eq_of_mem hlo hlt i _ hyu,
    StripExt.stripExtOp_eq_of_mem hlo hlt i _ hyu, jetFun_of_mem _ hy]
  simpa [mul_comm] using (Complex.re_add_im (f.val 0 ⟨y, hy⟩))

lemma ext1DJet_add (hlo : 0 < lo) (hlt : lo < hi) (f g : JetC i lo hi) (y : ℝ) :
    ext1DJet hlo hlt (f + g) y = ext1DJet hlo hlt f y + ext1DJet hlo hlt g y := by
  dsimp only [ext1DJet]
  have hre : (fun q : ℝ × ℝ => (jetFun ((f + g).val 0) q.2).re) =
      fun q => (jetFun (f.val 0) q.2).re + (jetFun (g.val 0) q.2).re := by
    ext q; simp [jetFun_add]
  have him : (fun q : ℝ × ℝ => (jetFun ((f + g).val 0) q.2).im) =
      fun q => (jetFun (f.val 0) q.2).im + (jetFun (g.val 0) q.2).im := by
    ext q; simp [jetFun_add]
  rw [hre, him, StripExt.stripExtOp_add, StripExt.stripExtOp_add]
  push_cast; ring

lemma ext1DJet_smul (hlo : 0 < lo) (hlt : lo < hi) (c : ℂ) (f : JetC i lo hi) (y : ℝ) :
    ext1DJet hlo hlt (c • f) y = c * ext1DJet hlo hlt f y := by
  dsimp only [ext1DJet]
  have hre : (fun q : ℝ × ℝ => (jetFun ((c • f).val 0) q.2).re) =
      fun q => c.re * (jetFun (f.val 0) q.2).re + (-c.im) * (jetFun (f.val 0) q.2).im := by
    ext q; simp [jetFun_smul, sub_eq_add_neg]
  have him : (fun q : ℝ × ℝ => (jetFun ((c • f).val 0) q.2).im) =
      fun q => c.re * (jetFun (f.val 0) q.2).im + c.im * (jetFun (f.val 0) q.2).re := by
    ext q; simp [jetFun_smul]
  rw [hre, him, StripExt.stripExtOp_add, StripExt.stripExtOp_add,
    StripExt.stripExtOp_smul, StripExt.stripExtOp_smul,
    StripExt.stripExtOp_smul, StripExt.stripExtOp_smul]
  apply Complex.ext
  · simp; ring
  · simp

lemma ext1DJet_zero_of_abs (hlo : 0 < lo) (hlt : lo < hi) (f : JetC i lo hi)
    {y : ℝ} (hy : hi + min (lo / 2) ((hi - lo) / 4) ≤ |y|) :
    ext1DJet hlo hlt f y = 0 := by
  dsimp only [ext1DJet]
  rw [StripExt.stripExtOp_zero_of_abs hlo hlt i _ hy,
    StripExt.stripExtOp_zero_of_abs hlo hlt i _ hy]
  simp

private lemma iteratedDeriv_inr_le {i k : ℕ} (hk : k ≤ i) {F : ℝ × ℝ → ℝ}
    (hF : ContDiff ℝ i F) {M : ℝ} (hM : 0 ≤ M)
    (hbd : ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ k F q‖ ≤ M) (y : ℝ) :
    ‖iteratedDeriv k (fun t : ℝ => F (0, t)) y‖ ≤ M := by
  let ι : ℝ →L[ℝ] ℝ × ℝ := ContinuousLinearMap.inr ℝ ℝ ℝ
  have hι_norm : ‖ι‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun t => ?_
    simp [ι, Prod.norm_def]
  rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  have hcomp : iteratedFDeriv ℝ k (F ∘ ι) y =
      (iteratedFDeriv ℝ k F (ι y)).compContinuousLinearMap fun _ => ι :=
    ι.iteratedFDeriv_comp_right (f := F) (hF.of_le (by exact_mod_cast hk)) y le_rfl
  change ‖iteratedFDeriv ℝ k (F ∘ ι) y‖ ≤ M
  rw [hcomp]
  have hprod1 : ∏ _ : Fin k, ‖ι‖ ≤ 1 := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact pow_le_one₀ (norm_nonneg _) hι_norm
  calc ‖(iteratedFDeriv ℝ k F (ι y)).compContinuousLinearMap fun _ => ι‖
      ≤ ‖iteratedFDeriv ℝ k F (ι y)‖ * ∏ _ : Fin k, ‖ι‖ :=
        ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
    _ ≤ M * 1 := mul_le_mul (hbd (ι y)) hprod1 (by positivity) hM
    _ = M := mul_one M

private lemma ext1DJet_bound_of_parts {i : ℕ} {FRe FIm : ℝ × ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hre_cd : ContDiff ℝ i FRe) (him_cd : ContDiff ℝ i FIm)
    (hre_sbd : ∀ k ≤ i, ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ k FRe q‖ ≤ M)
    (him_sbd : ∀ k ≤ i, ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ k FIm q‖ ≤ M) :
    ContDiff ℝ i (fun y : ℝ => (FRe (0, y) : ℂ) + I * (FIm (0, y) : ℂ)) ∧
    ∀ k ≤ i, ∀ y : ℝ,
      ‖iteratedDeriv k (fun t : ℝ => (FRe (0, t) : ℂ) + I * (FIm (0, t) : ℂ)) y‖ ≤ 2 * M := by
  let uRe : ℝ → ℝ := fun y => FRe (0, y)
  let uIm : ℝ → ℝ := fun y => FIm (0, y)
  have huRe_cd : ContDiff ℝ i uRe := hre_cd.comp (ContinuousLinearMap.inr ℝ ℝ ℝ).contDiff
  have huIm_cd : ContDiff ℝ i uIm := him_cd.comp (ContinuousLinearMap.inr ℝ ℝ ℝ).contDiff
  have h1_cd : ContDiff ℝ i (fun y => Complex.ofRealCLM (uRe y)) :=
    Complex.ofRealCLM.contDiff.comp huRe_cd
  have h2_cd : ContDiff ℝ i (fun y => I * Complex.ofRealCLM (uIm y)) :=
    contDiff_const.mul (Complex.ofRealCLM.contDiff.comp huIm_cd)
  refine ⟨h1_cd.add h2_cd, fun k hk y => ?_⟩
  have hadd := iteratedDeriv_add (n := k) (x := y)
    (h1_cd.of_le (by exact_mod_cast hk) |>.contDiffAt)
    (h2_cd.of_le (by exact_mod_cast hk) |>.contDiffAt)
  change ‖iteratedDeriv k ((fun t => Complex.ofRealCLM (uRe t)) +
      (fun t => I * Complex.ofRealCLM (uIm t))) y‖ ≤ 2 * M
  rw [hadd]
  have hre_k : ‖iteratedDeriv k (fun t => Complex.ofRealCLM (uRe t)) y‖ ≤ M := by
    change ‖iteratedDeriv k (Complex.ofRealCLM ∘ uRe) y‖ ≤ M
    rw [clm_iteratedDeriv_comp_left Complex.ofRealCLM k uRe (huRe_cd.of_le (by exact_mod_cast hk)),
      Complex.ofRealCLM_apply, Complex.norm_real]
    exact iteratedDeriv_inr_le hk hre_cd hM (hre_sbd k hk) y
  have him_k : ‖iteratedDeriv k (fun t => I * Complex.ofRealCLM (uIm t)) y‖ ≤ M := by
    rw [iteratedDeriv_const_mul_field]
    rw [norm_mul, Complex.norm_I, one_mul]
    change ‖iteratedDeriv k (Complex.ofRealCLM ∘ uIm) y‖ ≤ M
    rw [clm_iteratedDeriv_comp_left Complex.ofRealCLM k uIm (huIm_cd.of_le (by exact_mod_cast hk)),
      Complex.ofRealCLM_apply, Complex.norm_real]
    exact iteratedDeriv_inr_le hk him_cd hM (him_sbd k hk) y
  calc ‖iteratedDeriv k (fun t => Complex.ofRealCLM (uRe t)) y +
          iteratedDeriv k (fun t => I * Complex.ofRealCLM (uIm t)) y‖
      ≤ ‖iteratedDeriv k (fun t => Complex.ofRealCLM (uRe t)) y‖ +
          ‖iteratedDeriv k (fun t => I * Complex.ofRealCLM (uIm t)) y‖ := norm_add_le _ _
    _ ≤ M + M := add_le_add hre_k him_k
    _ = 2 * M := by ring

/-- Uniform `C^i(ℝ, ℂ)` smoothness and derivative bound for `ext1DJet hlo hlt f`:
`∃ C > 0, ∀ f : JetC i lo hi, ContDiff ℝ i (ext1DJet hlo hlt f) ∧ ∀ k ≤ i, ∀ y, ‖iteratedDeriv k (ext1DJet hlo hlt f) y‖ ≤ C * ‖f‖`. -/
theorem ext1DJet_contDiff_and_bound (i : ℕ) {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : JetC i lo hi,
      ContDiff ℝ i (ext1DJet hlo hlt f) ∧
      ∀ k ≤ i, ∀ y : ℝ, ‖iteratedDeriv k (ext1DJet hlo hlt f) y‖ ≤ C * ‖f‖ := by
  obtain ⟨Cs, hCs, hstrip⟩ := StripExt.stripExtOp_contDiff_and_bound hlo hlt i
  let C : ℝ := 2 * Cs * ((i + 1).factorial : ℝ)
  refine ⟨C, by positivity, fun f => ?_⟩
  let g : ℝ → JetC i lo hi := fun _ => f
  have hg_cd : ContDiff ℝ i g := contDiff_const
  have hre_all := curve_contDiffOn_and_bound hlo hlt le_rfl g hg_cd
  have hre_bd : ∀ k ≤ i, ∀ q ∈ (univ : Set ℝ) ×ˢ (Icc (-hi) (-lo) ∪ Icc lo hi),
      ‖iteratedFDerivWithin ℝ k (fun q : ℝ × ℝ => (jetFun (f.val 0) q.2).re)
          ((univ : Set ℝ) ×ˢ (Icc (-hi) (-lo) ∪ Icc lo hi)) q‖ ≤
        ((i + 1).factorial : ℝ) * ‖f‖ := by
    intro k hk q hq
    rw [← Eset_eq_union hlo] at hq ⊢
    refine (hre_all.2 k hk q hq).trans ?_
    have hsum : ∑ a ∈ Finset.range (k + 1), ‖iteratedDeriv a g q.1‖ = ‖f‖ := by
      rw [Finset.sum_range_succ']
      have h0 : ∑ a ∈ Finset.range k, ‖iteratedDeriv (a + 1) g q.1‖ = 0 :=
        Finset.sum_eq_zero fun a _ => by
          dsimp only [g]; rw [iteratedDeriv_const]; simp
      rw [h0, zero_add, iteratedDeriv_zero]
    rw [hsum]
    have hfac_le : ((k + 1).factorial : ℝ) ≤ ((i + 1).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le (Nat.add_le_add_right hk 1)
    exact mul_le_mul_of_nonneg_right hfac_le (norm_nonneg f)
  let gI : ℝ → JetC i lo hi := fun _ => (-I) • f
  have him_eq : (fun q : ℝ × ℝ => (jetFun (f.val 0) q.2).im) =
      fun q : ℝ × ℝ => (jetFun ((gI q.1).val 0) q.2).re := by
    ext q
    dsimp only [gI]
    rw [smul_val, jetFun_smul]
    simp
  have him_all := curve_contDiffOn_and_bound hlo hlt le_rfl gI contDiff_const
  have hnorm_gI : ‖(-I) • f‖ = ‖f‖ := by rw [norm_smul, norm_neg, Complex.norm_I, one_mul]
  have him_bd : ∀ k ≤ i, ∀ q ∈ (univ : Set ℝ) ×ˢ (Icc (-hi) (-lo) ∪ Icc lo hi),
      ‖iteratedFDerivWithin ℝ k (fun q : ℝ × ℝ => (jetFun (f.val 0) q.2).im)
          ((univ : Set ℝ) ×ˢ (Icc (-hi) (-lo) ∪ Icc lo hi)) q‖ ≤
        ((i + 1).factorial : ℝ) * ‖f‖ := by
    intro k hk q hq
    rw [← Eset_eq_union hlo] at hq ⊢
    rw [him_eq]
    refine (him_all.2 k hk q hq).trans ?_
    have hsum : ∑ a ∈ Finset.range (k + 1), ‖iteratedDeriv a gI q.1‖ = ‖f‖ := by
      rw [Finset.sum_range_succ']
      have h0 : ∑ a ∈ Finset.range k, ‖iteratedDeriv (a + 1) gI q.1‖ = 0 :=
        Finset.sum_eq_zero fun a _ => by
          dsimp only [gI]; rw [iteratedDeriv_const]; simp
      rw [h0, zero_add, iteratedDeriv_zero]
      exact hnorm_gI
    rw [hsum]
    have hfac_le : ((k + 1).factorial : ℝ) ≤ ((i + 1).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le (Nat.add_le_add_right hk 1)
    exact mul_le_mul_of_nonneg_right hfac_le (norm_nonneg f)
  have hre_on : ContDiffOn ℝ i (fun q : ℝ × ℝ => (jetFun (f.val 0) q.2).re)
      ((univ : Set ℝ) ×ˢ (Icc (-hi) (-lo) ∪ Icc lo hi)) := by
    rw [← Eset_eq_union hlo]; exact hre_all.1
  have him_on : ContDiffOn ℝ i (fun q : ℝ × ℝ => (jetFun (f.val 0) q.2).im)
      ((univ : Set ℝ) ×ˢ (Icc (-hi) (-lo) ∪ Icc lo hi)) := by
    rw [him_eq, ← Eset_eq_union hlo]; exact him_all.1
  obtain ⟨hre_cd, hre_sbd⟩ := hstrip _ (((i + 1).factorial : ℝ) * ‖f‖) (by positivity) hre_on hre_bd
  obtain ⟨him_cd, him_sbd⟩ := hstrip _ (((i + 1).factorial : ℝ) * ‖f‖) (by positivity) him_on him_bd
  have hmain := ext1DJet_bound_of_parts (M := Cs * (((i + 1).factorial : ℝ) * ‖f‖))
    (by positivity) hre_cd him_cd hre_sbd him_sbd
  refine ⟨hmain.1, fun k hk y => (hmain.2 k hk y).trans_eq (by dsimp only [C]; ring)⟩

end JetC

end SQG.Slow
