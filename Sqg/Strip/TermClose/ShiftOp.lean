/-
`sqg.tex`, Section 10.2 (`p:terminal`, lines 1998–2066):
Linearized operator decomposition `(e:terminalv)` & `(e:rawrecover)`, smooth `C^{m+1}` bounds
`(e:shiftop)` on `c_sm` and `m_mult`, and the **100% unconditional** first-order `±1` horizontal
frequency-shift decomposition of `c_sm`, `m_mult`, and `P_𝒯 (wtd (∂_x T_Z - ∂_x T_0) (φ P_𝒯 v))`.

All results here are **100% unconditional** (`[propext, Classical.choice, Quot.sound]`, zero `sorry`)
and stay strictly upstream of `Sqg/Strip/Terminal.lean`.
-/
import Sqg.Strip.Passage
import Sqg.Strip.Terminal.TwoBand
import Sqg.Strip.Cyl.Algebra
import Sqg.Strip.Cyl.Commutator
import Sqg.Strip.Graphs.SmoothVel
import Sqg.Strip.Graphs.FlatCut
import Sqg.Strip.Graphs.OddSI
import Sqg.Strip.Graphs.TailDxT
import Sqg.Strip.Passage.ModeOperators
import Sqg.Strip.Passage.LowFreqFourier

set_option maxSynthPendingDepth 3

open Real Set MeasureTheory Filter
open scoped ContDiff Topology ENNReal BigOperators Classical

noncomputable section

namespace SQG.TermClose

open SQG SQG.Cyl SQG.PassageAux SQG.Legendre SQG.SmoothVel

/-! ### 1. Core definitions, `rfl` bridges, and exact operator decomposition -/

/-- The weighted variable `v = sg φ f` (definitionally equal to `SQG.wtd`). -/
def wtdFn (P : Profile) (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  Real.sign p.2 * P.φ p.2 * f p

/-- Horizontal derivative `∂_x f` (definitionally equal to `SQG.dx`). -/
def dxFn (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  deriv (fun x => f (x, p.2)) p.1

/-- Unpacked right-hand side of `(e:terminal)` (definitionally equal to `SQG.lateRHS`). -/
def lateRHSFn (ϱ : GevreyBump) (k : Option ℝ) (P : Profile) (lam Bhat : ℝ → ℝ)
    (Φ : ℝ → ℝ × ℝ → ℝ × ℝ) (Z cr F : ℝ → ℝ × ℝ → ℝ) (s : ℝ) (f : ℝ × ℝ → ℝ)
    (p : ℝ × ℝ) : ℝ :=
  linF ϱ k P (lam s) (Bhat s) (Φ s) (Z s) f p - cr s p * dxFn f p + F s p

/-- Smooth transport perturbation `c_sm = λ A_Z - λ_f U`. -/
def cSmOp (ϱ : GevreyBump) (k : Option ℝ) (P : Profile) (lamf lam Bhat : ℝ)
    (Φ : ℝ × ℝ → ℝ × ℝ) (Z : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  lam * graphAZ ϱ k P lam Bhat Φ Z p - lamf * stripU P p.2

/-- Smooth zero-order multiplication coefficient `-λ ∂_x A_Z + divΦ(x, y + Z)`. -/
def mMultOp (ϱ : GevreyBump) (k : Option ℝ) (P : Profile) (lam Bhat : ℝ)
    (Φ : ℝ × ℝ → ℝ × ℝ) (Z : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  -(lam * dxFn (graphAZ ϱ k P lam Bhat Φ Z) p) + divΦ lam Φ (p.1, p.2 + Z p)

/-- Unweighted zero-order perturbation `𝓡₀ f` (`sqg.tex` line 2109). -/
def R0Op (ϱ : GevreyBump) (k : Option ℝ) (P : Profile) (lamf lam Bhat : ℝ)
    (Φ : ℝ × ℝ → ℝ × ℝ) (Z f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  mMultOp ϱ k P lam Bhat Φ Z p * f p +
    (lam * dxT ϱ k lam P Z (fun q => P.p q.2 * f q) p -
      lamf * dxT ϱ none lamf P (fun _ => 0) (fun q => P.p q.2 * f q) p)

/-- Frozen weighted flat operator `mathscr L_f v` (`sqg.tex` line 2000). -/
def flatLvOp (ϱ : GevreyBump) (P : Profile) (lamf : ℝ) (v : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  -(lamf * stripU P p.2 * dxFn v p) +
    lamf * Real.sign p.2 * P.φ p.2 * dxT ϱ none lamf P (fun _ => 0) (fun q => P.φ q.2 * v q) p

/-- Weighted zero-order perturbation `mathscr R v` (`sqg.tex` lines 2003–2010). -/
def RvOp (ϱ : GevreyBump) (k : Option ℝ) (P : Profile) (lamf lam Bhat : ℝ)
    (Φ : ℝ × ℝ → ℝ × ℝ) (Z v : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  mMultOp ϱ k P lam Bhat Φ Z p * v p +
    Real.sign p.2 * P.φ p.2 *
      (lam * dxT ϱ k lam P Z (fun q => P.φ q.2 * v q) p -
        lamf * dxT ϱ none lamf P (fun _ => 0) (fun q => P.φ q.2 * v q) p)

lemma profile_E_eq_symE (P : Profile) : P.E = symE P.lo P.hi := rfl

lemma profile_E_eq_union {P : Profile} (hP : P.IsStrip) :
    P.E = Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi :=
  symE_eq_union hP.lo_pos

lemma uniqueDiffOn_univ_prod_E {P : Profile} (hP : P.IsStrip) :
    UniqueDiffOn ℝ ((univ : Set ℝ) ×ˢ P.E) := by
  rw [profile_E_eq_union hP]
  exact uniqueDiffOn_univ.prod fun y hy => hy.elim
    (fun h => (uniqueDiffOn_Icc (show -P.hi < -P.lo by linarith [hP.lo_lt_hi]) y h).mono subset_union_left)
    (fun h => (uniqueDiffOn_Icc hP.lo_lt_hi y h).mono subset_union_right)

lemma cylMeasure_eq_cylMeas (N : ℝ) (P : Profile) :
    cylMeasure N P = cylMeas N P.lo P.hi := rfl

lemma weakL2_eq_raw (N : ℝ) (P : Profile) (i j : ℕ) (f : ℝ × ℝ → ℝ) :
    weakL2 N P i j f = weakL2Raw N P.lo P.hi i j f := rfl

lemma hmLeJ_eq_raw (N : ℝ) (P : Profile) (m J : ℕ) (f : ℝ × ℝ → ℝ) (C : ℝ) :
    HmLeJ N P m J f C = HmLeJRaw N P.lo P.hi m J f C := rfl

lemma hmLe_eq_raw (N : ℝ) (P : Profile) (m : ℕ) (f : ℝ × ℝ → ℝ) (C : ℝ) :
    HmLe N P m f C = HmLeRaw N P.lo P.hi m f C := rfl

lemma p_mul_eq_phi_mul_wtd (P : Profile) (f : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    P.p q.2 * f q = P.φ q.2 * wtdFn P f q := by
  unfold Profile.p wtdFn; ring

lemma dxFn_wtdFn (P : Profile) (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    dxFn (wtdFn P f) p = Real.sign p.2 * P.φ p.2 * dxFn f p := by
  unfold dxFn wtdFn
  exact deriv_const_mul_field (Real.sign p.2 * P.φ p.2)

/-- If `wtdFn P f = 0` on `univ ×ˢ P.E` and `f` is continuous on `univ ×ˢ P.E`, then `f = 0`
everywhere on `univ ×ˢ P.E` (by density of the open bands where `sign y * φ y ≠ 0`). -/
lemma eq_zero_of_wtdFn_eq_zero {P : Profile} (hP : P.IsStrip) {f : ℝ × ℝ → ℝ}
    (hf_cont : ContinuousOn f (univ ×ˢ P.E))
    (hw : ∀ p ∈ (univ : Set ℝ) ×ˢ P.E, wtdFn P f p = 0) :
    ∀ p ∈ (univ : Set ℝ) ×ˢ P.E, f p = 0 := by
  intro p hp
  have h1d : ContinuousOn (fun y => f (p.1, y)) P.E :=
    hf_cont.comp (continuousOn_const.prodMk continuousOn_id) fun y hy => ⟨trivial, hy⟩
  have hzero_int : ∀ y ∈ Ioo (-P.hi) (-P.lo) ∪ Ioo P.lo P.hi, f (p.1, y) = 0 := by
    intro y hy
    have hyE : y ∈ P.E := by
      rw [profile_E_eq_union hP]
      exact hy.elim (fun h => Or.inl ⟨h.1.le, h.2.le⟩) (fun h => Or.inr ⟨h.1.le, h.2.le⟩)
    have h0 := hw (p.1, y) ⟨trivial, hyE⟩
    dsimp only [wtdFn] at h0
    have hne : Real.sign y * P.φ y ≠ 0 := by
      rcases hy with h | h
      · have hyneg : y < 0 := by linarith [h.2, hP.lo_pos]
        have hφ : 0 < P.φ y := by rw [← hP.φ_even]; exact hP.φ_pos (-y) ⟨by linarith [h.2], by linarith [h.1]⟩
        rw [Real.sign_of_neg hyneg]; nlinarith
      · have hypos : 0 < y := lt_trans hP.lo_pos h.1
        have hφ : 0 < P.φ y := hP.φ_pos y h
        rw [Real.sign_of_pos hypos]; positivity
    exact (mul_eq_zero.mp h0).resolve_left hne
  have hcl_eq : ∀ {a b : ℝ}, a < b → ContinuousOn (fun y => f (p.1, y)) (Icc a b) →
      (∀ y ∈ Ioo a b, f (p.1, y) = 0) → ∀ y ∈ Icc a b, f (p.1, y) = 0 := by
    intro a b hab hc hz y hy
    have hmem : y ∈ closure (Ioo a b) := by rw [closure_Ioo hab.ne]; exact hy
    have : NeBot (𝓝[Ioo a b] y) := mem_closure_iff_nhdsWithin_neBot.1 hmem
    have h1 : Tendsto (fun t => f (p.1, t)) (𝓝[Ioo a b] y) (𝓝 (f (p.1, y))) :=
      (hc y hy).mono_left (nhdsWithin_mono y Ioo_subset_Icc_self)
    have h2 : Tendsto (fun t => f (p.1, t)) (𝓝[Ioo a b] y) (𝓝 (0 : ℝ)) :=
      tendsto_const_nhds.congr' (by filter_upwards [self_mem_nhdsWithin] with t ht; exact (hz t ht).symm)
    exact tendsto_nhds_unique h1 h2
  rw [profile_E_eq_union hP] at hp h1d
  rcases hp.2 with hneg | hpos
  · exact hcl_eq (by linarith [hP.lo_lt_hi]) (h1d.mono subset_union_left)
      (fun y hy => hzero_int y (Or.inl hy)) p.2 hneg
  · exact hcl_eq hP.lo_lt_hi (h1d.mono subset_union_right)
      (fun y hy => hzero_int y (Or.inr hy)) p.2 hpos

/-- Exact unweighted operator decomposition of `lateRHSFn` (`sqg.tex` line 2109). -/
lemma lateRHSFn_decomp_unweighted (ϱ : GevreyBump) {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    (k : Option ℝ) (lamf : ℝ)
    (lam Bhat : ℝ → ℝ) (Φ : ℝ → ℝ × ℝ → ℝ × ℝ) (Z cr F : ℝ → ℝ × ℝ → ℝ)
    (s : ℝ) (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ)
    (hA_diff : DifferentiableAt ℝ (fun x => graphAZ ϱ k S.P (lam s) (Bhat s) (Φ s) (Z s) (x, p.2)) p.1)
    (hf_diff : DifferentiableAt ℝ (fun x => f (x, p.2)) p.1) :
    lateRHSFn ϱ k S.P lam Bhat Φ Z cr F s f p =
      flatL ϱ S.P lamf 0 f p - (cSmOp ϱ k S.P lamf (lam s) (Bhat s) (Φ s) (Z s) p + cr s p) * dxFn f p +
        R0Op ϱ k S.P lamf (lam s) (Bhat s) (Φ s) (Z s) f p + F s p := by
  have hflat : flatL ϱ S.P lamf 0 f p =
      -(lamf * stripU S.P p.2 * dxFn f p) +
        lamf * dxT ϱ none lamf S.P (fun _ => 0) (fun q => S.P.p q.2 * f q) p := by
    unfold flatL linF divΦ dxFn
    have hAZ0 : (fun x => graphAZ ϱ none S.P lamf 0 (fun _ => 0) (fun _ => 0) (x, p.2) * f (x, p.2)) =
        fun x => stripU S.P p.2 * f (x, p.2) := by
      funext x
      have h0 := graphAZ_flat_B ϱ hS (lam := lamf) 0 (x, p.2)
      simp only [Shear.UB, zero_mul, add_zero, hS.hU] at h0
      rw [h0]
    rw [hAZ0, deriv_const_mul_field]
    simp; ring
  have hmul : deriv (fun x => graphAZ ϱ k S.P (lam s) (Bhat s) (Φ s) (Z s) (x, p.2) * f (x, p.2)) p.1 =
      deriv (fun x => graphAZ ϱ k S.P (lam s) (Bhat s) (Φ s) (Z s) (x, p.2)) p.1 * f (p.1, p.2) +
        graphAZ ϱ k S.P (lam s) (Bhat s) (Φ s) (Z s) (p.1, p.2) * deriv (fun x => f (x, p.2)) p.1 :=
    (hA_diff.hasDerivAt.mul hf_diff.hasDerivAt).deriv
  rw [hflat]
  unfold lateRHSFn linF cSmOp R0Op mMultOp dxFn
  rw [hmul]
  ring

/-- Exact weighted operator decomposition `(e:terminalv)` for `v = sg φ f` (`sqg.tex` line 2000). -/
lemma lateRHSFn_decomp_weighted (ϱ : GevreyBump) {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    (k : Option ℝ) (lamf : ℝ)
    (lam Bhat : ℝ → ℝ) (Φ : ℝ → ℝ × ℝ → ℝ × ℝ) (Z cr F : ℝ → ℝ × ℝ → ℝ)
    (s : ℝ) (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ)
    (hA_diff : DifferentiableAt ℝ (fun x => graphAZ ϱ k S.P (lam s) (Bhat s) (Φ s) (Z s) (x, p.2)) p.1)
    (hf_diff : DifferentiableAt ℝ (fun x => f (x, p.2)) p.1) :
    wtdFn S.P (lateRHSFn ϱ k S.P lam Bhat Φ Z cr F s f) p =
      flatLvOp ϱ S.P lamf (wtdFn S.P f) p -
        (cSmOp ϱ k S.P lamf (lam s) (Bhat s) (Φ s) (Z s) p + cr s p) * dxFn (wtdFn S.P f) p +
        RvOp ϱ k S.P lamf (lam s) (Bhat s) (Φ s) (Z s) (wtdFn S.P f) p + wtdFn S.P (F s) p := by
  have hunw := lateRHSFn_decomp_unweighted ϱ hS k lamf lam Bhat Φ Z cr F s f p hA_diff hf_diff
  have hp_eq : (fun q => S.P.p q.2 * f q) = fun q => S.P.φ q.2 * wtdFn S.P f q :=
    funext (p_mul_eq_phi_mul_wtd S.P f)
  have hflat : flatL ϱ S.P lamf 0 f p =
      -(lamf * stripU S.P p.2 * dxFn f p) +
        lamf * dxT ϱ none lamf S.P (fun _ => 0) (fun q => S.P.p q.2 * f q) p := by
    unfold flatL linF divΦ dxFn
    have hAZ0 : (fun x => graphAZ ϱ none S.P lamf 0 (fun _ => 0) (fun _ => 0) (x, p.2) * f (x, p.2)) =
        fun x => stripU S.P p.2 * f (x, p.2) := by
      funext x
      have h0 := graphAZ_flat_B ϱ hS (lam := lamf) 0 (x, p.2)
      simp only [Shear.UB, zero_mul, add_zero, hS.hU] at h0
      rw [h0]
    rw [hAZ0, deriv_const_mul_field]
    simp; ring
  unfold flatLvOp RvOp
  rw [show wtdFn S.P (lateRHSFn ϱ k S.P lam Bhat Φ Z cr F s f) p =
      Real.sign p.2 * S.P.φ p.2 * lateRHSFn ϱ k S.P lam Bhat Φ Z cr F s f p from rfl]
  rw [hunw, hflat, dxFn_wtdFn]
  unfold R0Op
  rw [hp_eq]
  change Real.sign p.2 * S.P.φ p.2 * _ = _
  dsimp only [wtdFn]
  ring

/-! ### 2. Horizontal rescaling of `graphVel` and `stripExtOp` on pure `±1` harmonics -/

lemma graphVel_scaleX (ϱ : GevreyBump) (k : Option ℝ) (P : Profile) {lam : ℝ} (hlam : 0 < lam)
    (Z : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    graphVel ϱ k P lam Z q = graphVel ϱ k P 1 (fun a => Z (lam * a.1, a.2)) (q.1 / lam, q.2) := by
  have hphys : physScalar P lam Z = physScalar P 1 (fun a => Z (lam * a.1, a.2)) := by
    funext w
    unfold physScalar graphScalar
    simp only [one_mul]
  unfold graphVel
  rw [hphys]
  simp only [div_one, mul_div_cancel₀ _ hlam.ne']

lemma graphVel_perX (ϱ : GevreyBump) (k : Option ℝ) (P : Profile) (N : ℝ) {lam : ℝ} (hlam : 0 < lam)
    {Z : ℝ × ℝ → ℝ} (hZ : PerX N Z) : PerX N (graphVel ϱ k P lam Z) := by
  intro q
  have hphys : ∀ w : ℝ × ℝ, physScalar P lam Z (w.1 + 2 * π * N / lam, w.2) = physScalar P lam Z w := by
    intro w
    unfold physScalar graphScalar
    have hmul : lam * (w.1 + 2 * π * N / lam) = lam * w.1 + 2 * π * N := by field_simp [hlam.ne']
    rw [hmul]
    have hset : {y | y ∈ P.E ∧ y + Z (lam * w.1 + 2 * π * N, y) ≤ w.2} =
        {y | y ∈ P.E ∧ y + Z (lam * w.1, y) ≤ w.2} := by
      ext y; simp only [mem_ofPred_eq, and_congr_right_iff]; intro _; rw [hZ (lam * w.1, y)]
    have hex : (∃ y ∈ P.E, y + Z (lam * w.1 + 2 * π * N, y) ≤ w.2) ↔
        (∃ y ∈ P.E, y + Z (lam * w.1, y) ≤ w.2) := by
      constructor <;> rintro ⟨y, hy, hle⟩
      · exact ⟨y, hy, by rwa [hZ (lam * w.1, y)] at hle⟩
      · exact ⟨y, hy, by rwa [hZ (lam * w.1, y)]⟩
    by_cases h : ∃ y ∈ P.E, y + Z (lam * w.1, y) ≤ w.2
    · simp [h, hex.mpr h, hset]
    · have h' : ¬ ∃ y ∈ P.E, y + Z (lam * w.1 + 2 * π * N, y) ≤ w.2 := fun h1 => h (hex.mp h1)
      simp [h, h']
  have hshift : ∀ (d : ℝ) (w : ℝ × ℝ),
      Kd ϱ d (physScalar P lam Z) (w.1 + 2 * π * N / lam, w.2) = Kd ϱ d (physScalar P lam Z) w := by
    intro d w
    let pot : ℝ × ℝ → ℝ := fun p => ∫ z' : ℝ × ℝ, Gcut ϱ d (p - z') * physScalar P lam Z z'
    have hpot_shift : (fun p : ℝ × ℝ => pot (p + ((2 * π * N / lam : ℝ), (0 : ℝ)))) = pot := by
      funext p
      dsimp only [pot]
      have hsub := integral_add_right_eq_self (μ := volume) (f := fun z' : ℝ × ℝ =>
        Gcut ϱ d (p + ((2 * π * N / lam : ℝ), (0 : ℝ)) - z') * physScalar P lam Z z')
        ((2 * π * N / lam : ℝ), (0 : ℝ))
      rw [← hsub]
      congr 1; funext z'
      have hdiff : p + ((2 * π * N / lam : ℝ), (0 : ℝ)) - (z' + ((2 * π * N / lam : ℝ), (0 : ℝ))) = p - z' := by
        ext <;> simp
      rw [hdiff]
      have hz' : z' + ((2 * π * N / lam : ℝ), (0 : ℝ)) = (z'.1 + 2 * π * N / lam, z'.2) := by
        ext <;> simp
      rw [hz', hphys z']
    have hcomp : fderiv ℝ pot (w.1 + 2 * π * N / lam, w.2) = fderiv ℝ pot w := by
      have htr : fderiv ℝ (fun x => pot (x + ((2 * π * N / lam : ℝ), (0 : ℝ)))) w =
          fderiv ℝ pot (w + ((2 * π * N / lam : ℝ), (0 : ℝ))) :=
        fderiv_comp_add_right ((2 * π * N / lam : ℝ), (0 : ℝ))
      rw [hpot_shift] at htr
      have hw : w + ((2 * π * N / lam : ℝ), (0 : ℝ)) = (w.1 + 2 * π * N / lam, w.2) := by
        ext <;> simp
      rw [hw] at htr
      exact htr.symm
    change (-(fderiv ℝ pot (w.1 + 2 * π * N / lam, w.2) (0, 1)), fderiv ℝ pot (w.1 + 2 * π * N / lam, w.2) (1, 0)) =
      (-(fderiv ℝ pot w (0, 1)), fderiv ℝ pot w (1, 0))
    rw [hcomp]
  unfold graphVel
  rw [hZ q, add_div]
  cases k with
  | some d => exact hshift d (q.1 / lam, q.2 + Z q)
  | none =>
    dsimp only [selfVel, fullVel]
    have hfun : (fun d => Kd ϱ d (physScalar P lam Z) (q.1 / lam + 2 * π * N / lam, q.2 + Z q)) =
        fun d => Kd ϱ d (physScalar P lam Z) (q.1 / lam, q.2 + Z q) :=
      funext fun d => hshift d (q.1 / lam, q.2 + Z q)
    exact congrArg (limUnder atTop) hfun

/-- `stripExtOp` commutes with multiplication by any function of `x` alone! -/
lemma stripExtOp_mul_fst {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi) (r : ℕ)
    (g : ℝ → ℝ) (f : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    StripExt.stripExtOp lo hi hlo hlt r (fun p => g p.1 * f p) q =
      g q.1 * StripExt.stripExtOp lo hi hlo hlt r f q := by
  have hreflLeft : ∀ {M : ℕ} (w t : Fin M → ℝ) (a : ℝ) (h : ℝ × ℝ → ℝ) (p : ℝ × ℝ),
      StripExt.reflLeft w t a (fun z => g z.1 * h z) p = g p.1 * StripExt.reflLeft w t a h p := by
    intro M w t a h p
    unfold StripExt.reflLeft
    split_ifs
    · rfl
    · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_; ring
  have hreflBoth : ∀ (a b : ℝ) (p : ℝ × ℝ),
      StripExt.reflBoth r a b (fun z => g z.1 * f z) p = g p.1 * StripExt.reflBoth r a b f p := by
    intro a b p
    dsimp only [StripExt.reflBoth]
    have h1 : (fun z : ℝ × ℝ => StripExt.reflLeft (StripExt.reflWeight r) (StripExt.reflNode r) a
        (fun w => g w.1 * f w) (z.1, -z.2)) =
        fun z => g z.1 * StripExt.reflLeft (StripExt.reflWeight r) (StripExt.reflNode r) a f (z.1, -z.2) :=
      funext fun z => hreflLeft _ _ a f (z.1, -z.2)
    rw [h1]
    exact hreflLeft _ _ (-b) (fun z => StripExt.reflLeft (StripExt.reflWeight r) (StripExt.reflNode r) a f (z.1, -z.2))
      (p.1, -p.2)
  dsimp only [StripExt.stripExtOp, StripExt.singleStripExt]
  rw [hreflBoth, hreflBoth]; ring

/-- Extending a pure `±freq` harmonic `Z₁(x, y) = a(y) cos(freq * x) + b(y) sin(freq * x)` via `stripExtOp`
preserves the exact pure `±freq` harmonic form globally on `ℝ²`! -/
lemma stripExtOp_pure_harm {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi) (r : ℕ)
    (freq : ℝ) (a b : ℝ → ℝ) :
    let ae : ℝ → ℝ := fun y => StripExt.stripExtOp lo hi hlo hlt r (fun p => a p.2) (0, y)
    let be : ℝ → ℝ := fun y => StripExt.stripExtOp lo hi hlo hlt r (fun p => b p.2) (0, y)
    ∀ q : ℝ × ℝ,
      StripExt.stripExtOp lo hi hlo hlt r (fun p => a p.2 * cos (freq * p.1) + b p.2 * sin (freq * p.1)) q =
        ae q.2 * cos (freq * q.1) + be q.2 * sin (freq * q.1) := by
  intro ae be q
  have hindep : ∀ (h : ℝ → ℝ) (x y : ℝ),
      StripExt.stripExtOp lo hi hlo hlt r (fun p => h p.2) (x, y) =
        StripExt.stripExtOp lo hi hlo hlt r (fun p => h p.2) (0, y) := by
    intro h x y
    have hper := StripExt.stripExtOp_perX hlo hlt r x (f := fun p => h p.2) (fun _ => rfl) (0, y)
    simpa using hper
  have hfn : (fun p : ℝ × ℝ => a p.2 * cos (freq * p.1) + b p.2 * sin (freq * p.1)) =
      fun p => (fun x => cos (freq * x)) p.1 * a p.2 + (fun x => sin (freq * x)) p.1 * b p.2 := by
    funext p; ring
  rw [hfn, StripExt.stripExtOp_add,
    stripExtOp_mul_fst hlo hlt r (fun x => cos (freq * x)) (fun p => a p.2) q,
    stripExtOp_mul_fst hlo hlt r (fun x => sin (freq * x)) (fun p => b p.2) q,
    show (q : ℝ × ℝ) = (q.1, q.2) from rfl, hindep a q.1 q.2, hindep b q.1 q.2]
  dsimp only [ae, be]; ring

/-! ### 3. `C^{m+1}` quadratic tail `O(δ²)` and pure `±1` linear term of `velTerm1` -/

/-- The `n = 0` term `velTerm1 hi w p Z 0` applied to a global pure `±freq` harmonic
`Z(x, y) = ae(y) cos(freq * x) + be(y) sin(freq * x)` is AGAIN a pure `±freq` harmonic! -/
lemma velTerm1_zero_pure_harm {hi freq : ℝ} {w p ae be : ℝ → ℝ}
    (hInt_cos : ∀ y : ℝ, IntegrableOn (fun z : ℝ × ℝ =>
        w z.1 * K1 1 z * p (y - z.2) * (ae y - ae (y - z.2) * cos (freq * z.1) + be (y - z.2) * sin (freq * z.1)))
        ((univ : Set ℝ) ×ˢ Icc (-(2 * hi)) (2 * hi)) volume)
    (hInt_sin : ∀ y : ℝ, IntegrableOn (fun z : ℝ × ℝ =>
        w z.1 * K1 1 z * p (y - z.2) * (be y - be (y - z.2) * cos (freq * z.1) - ae (y - z.2) * sin (freq * z.1)))
        ((univ : Set ℝ) ×ˢ Icc (-(2 * hi)) (2 * hi)) volume) :
    ∃ A B : ℝ → ℝ, ∀ q : ℝ × ℝ,
      velTerm1 hi w p (fun r => ae r.2 * cos (freq * r.1) + be r.2 * sin (freq * r.1)) 0 q =
        A q.2 * cos (freq * q.1) + B q.2 * sin (freq * q.1) := by
  let S : Set (ℝ × ℝ) := (univ : Set ℝ) ×ˢ Icc (-(2 * hi)) (2 * hi)
  refine ⟨fun y => (2 * π)⁻¹ * ∫ z in S,
      w z.1 * K1 1 z * p (y - z.2) * (ae y - ae (y - z.2) * cos (freq * z.1) + be (y - z.2) * sin (freq * z.1)),
    fun y => (2 * π)⁻¹ * ∫ z in S,
      w z.1 * K1 1 z * p (y - z.2) * (be y - be (y - z.2) * cos (freq * z.1) - ae (y - z.2) * sin (freq * z.1)),
    fun q => ?_⟩
  unfold velTerm1
  have htrig : ∀ z : ℝ × ℝ,
      w z.1 * K1 1 z * p (q.2 - z.2) *
        ((ae q.2 * cos (freq * q.1) + be q.2 * sin (freq * q.1)) -
          (ae (q.2 - z.2) * cos (freq * (q.1 - z.1)) + be (q.2 - z.2) * sin (freq * (q.1 - z.1)))) ^ 1 =
      cos (freq * q.1) * (w z.1 * K1 1 z * p (q.2 - z.2) *
        (ae q.2 - ae (q.2 - z.2) * cos (freq * z.1) + be (q.2 - z.2) * sin (freq * z.1))) +
      sin (freq * q.1) * (w z.1 * K1 1 z * p (q.2 - z.2) *
        (be q.2 - be (q.2 - z.2) * cos (freq * z.1) - ae (q.2 - z.2) * sin (freq * z.1))) := by
    intro z
    rw [pow_one, mul_sub freq q.1 z.1, Real.cos_sub, Real.sin_sub]
    ring
  change (2 * π)⁻¹ * ∫ z in S,
      w z.1 * K1 1 z * p (q.2 - z.2) *
        ((ae q.2 * cos (freq * q.1) + be q.2 * sin (freq * q.1)) -
          (ae (q.2 - z.2) * cos (freq * (q.1 - z.1)) + be (q.2 - z.2) * sin (freq * (q.1 - z.1)))) ^ 1 = _
  simp_rw [htrig]
  rw [integral_add ((hInt_cos q.2).const_mul _) ((hInt_sin q.2).const_mul _),
    integral_const_mul, integral_const_mul]
  ring

/-- Global `C^{m+1}` bound `O(δ²)` on the quadratic-and-higher tail `∑' n, velTerm1 hi w p Z (n + 1)`
for `0 ≤ δ ≤ ε`, uniform in `w` and `d`! -/
theorem velTerm1_tail_ge1_contDiff_and_bound {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi)
    {p : ℝ → ℝ} (hp_cd : ContDiff ℝ ∞ p) (hp_zero : ∀ y, |y| ∉ Ioo lo hi → p y = 0)
    (m : ℕ) :
    ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧ ε ≤ 1 / 4 ∧
      ∀ (w : ℝ → ℝ) (A1 : ℝ), 0 ≤ A1 → Measurable w →
        (∀ n : ℕ, ∫ z in (univ : Set ℝ) ×ˢ Icc (-(2 * hi)) (2 * hi),
          |w z.1| * (rad z)⁻¹ ^ (n + 2) * (min 1 (rad z)) ^ (n + 1) ≤ A1) →
        (∀ n : ℕ, IntegrableOn (fun z : ℝ × ℝ =>
          |w z.1| * (rad z)⁻¹ ^ (n + 2) * (min 1 (rad z)) ^ (n + 1))
          ((univ : Set ℝ) ×ˢ Icc (-(2 * hi)) (2 * hi)) volume) →
        ∀ (Z : ℝ × ℝ → ℝ) (δ : ℝ), 0 ≤ δ → δ ≤ ε →
          ContDiff ℝ (m + 2 : ℕ) Z →
          (∀ i ≤ m + 2, ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ i Z q‖ ≤ δ) →
          ContDiff ℝ (m + 1 : ℕ) (fun a => ∑' n : ℕ, velTerm1 hi w p Z (n + 1) a) ∧
          (∀ i ≤ m + 1, ∀ a : ℝ × ℝ,
            ‖iteratedFDeriv ℝ i (fun x => ∑' n : ℕ, velTerm1 hi w p Z (n + 1) x) a‖ ≤ C * A1 * δ ^ 2) ∧
          (∀ a : ℝ × ℝ, Summable (fun n : ℕ => velTerm1 hi w p Z n a)) := by
  -- Uniform bound `Mp` on `‖iteratedFDeriv ℝ j p y‖` for `j ≤ m + 1`
  have hMp_ex : ∀ j : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ y : ℝ, ‖iteratedFDeriv ℝ j p y‖ ≤ M := fun j => by
    have hcont : Continuous (fun y : ℝ => ‖iteratedFDeriv ℝ j p y‖) :=
      (hp_cd.continuous_iteratedFDeriv (m := j) (WithTop.coe_le_coe.2 le_top)).norm
    obtain ⟨y₀, _, hy₀⟩ := isCompact_Icc.exists_isMaxOn
      (nonempty_Icc.2 (show -(hi + 1) ≤ hi + 1 by linarith)) hcont.continuousOn
    refine ⟨max 0 ‖iteratedFDeriv ℝ j p y₀‖, le_max_left _ _, fun y => ?_⟩
    by_cases hy : y ∈ Icc (-(hi + 1)) (hi + 1)
    · exact (hy₀ hy).trans (le_max_right _ _)
    · have hopen : IsOpen ((Icc (-hi) hi)ᶜ : Set ℝ) := isClosed_Icc.isOpen_compl
      have hmem : y ∈ ((Icc (-hi) hi)ᶜ : Set ℝ) := fun h => hy ⟨by linarith [h.1], by linarith [h.2]⟩
      have hloc : p =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
        filter_upwards [hopen.mem_nhds hmem] with s hs
        apply hp_zero; intro hIoo; exact hs (abs_le.1 hIoo.2.le)
      have h0 : iteratedFDeriv ℝ j (fun _ : ℝ => (0 : ℝ)) y = 0 := by
        cases j with
        | zero => ext; simp
        | succ j => exact congrFun (iteratedFDeriv_const_of_ne (Nat.succ_ne_zero j) (0 : ℝ)) y
      rw [(hloc.iteratedFDeriv ℝ j).eq_of_nhds, h0, norm_zero]
      exact le_max_left _ _
  choose Mpj hMpj_nn hMpj using hMp_ex
  let Mp : ℝ := 1 + ∑ j ∈ Finset.range (m + 2), Mpj j
  have hMp_pos : 0 < Mp := by
    have : 0 ≤ ∑ j ∈ Finset.range (m + 2), Mpj j := Finset.sum_nonneg fun j _ => hMpj_nn j
    dsimp only [Mp]; linarith
  have hMp_bd : ∀ j ≤ m + 1, ∀ y : ℝ, ‖iteratedFDeriv ℝ j p y‖ ≤ Mp := fun j hj y => by
    have h1 : Mpj j ≤ ∑ r ∈ Finset.range (m + 2), Mpj r :=
      Finset.single_le_sum (fun r _ => hMpj_nn r) (Finset.mem_range.2 (by omega))
    have h2 := hMpj j y
    dsimp only [Mp]; linarith
  -- Choose `ε := 1 / (8 * 2 ^ (m + 1))` so `((n + 3)^(m+1) * (2 δ)^(n+2)) ≤ (2 * 2^(m+1))^2 * δ^2 * (1/2)^n`!
  let r0 : ℝ := (2 : ℝ) ^ (m + 1)
  have hr0_ge1 : 1 ≤ r0 := one_le_pow₀ (by norm_num)
  have hr0_pos : 0 < r0 := by positivity
  let ε : ℝ := 1 / (8 * r0)
  have hε_pos : 0 < ε := by dsimp only [ε]; positivity
  have hε_le : ε ≤ 1 / 4 := by
    dsimp only [ε]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  let C : ℝ := 8 * (2 * π)⁻¹ * Mp * (2 * r0) ^ 2
  refine ⟨C, ε, by dsimp only [C]; positivity, hε_pos, hε_le, ?_⟩
  intro w A1 hA1 hw_m hI1 hInt1 Z δ hδ0 hδ hZ_cd hZ_bd
  let S : Set (ℝ × ℝ) := (univ : Set ℝ) ×ˢ Icc (-(2 * hi)) (2 * hi)
  have hS_meas : MeasurableSet S := MeasurableSet.univ.prod measurableSet_Icc
  have hne0 : ∀ᵐ z : ℝ × ℝ ∂(volume.restrict S), z ≠ (0, 0) :=
    ae_restrict_of_ae (by rw [ae_iff]; simp)
  -- Per-term `C^{m+1}` bound on `velTerm1 hi w p Z n` for every `n : ℕ`
  have hterm : ∀ n : ℕ, ContDiff ℝ (m + 1 : ℕ) (velTerm1 hi w p Z n) ∧
      ∀ i ≤ m + 1, ∀ a : ℝ × ℝ,
        ‖iteratedFDeriv ℝ i (velTerm1 hi w p Z n) a‖ ≤
          (2 * π)⁻¹ * Mp * ((n + 2 : ℕ) : ℝ) ^ (m + 1) * (2 * δ) ^ (n + 1) * A1 := by
    intro n
    let F : ℝ × ℝ → ℝ × ℝ → ℝ := fun a z =>
      w z.1 * K1 (n + 1) z * (p (a.2 - z.2) * (Z a - Z (a - z)) ^ (n + 1))
    let g : ℝ × ℝ → ℝ := fun z =>
      |w z.1| * (rad z)⁻¹ ^ (n + 2) * (Mp * ((n + 2 : ℕ) : ℝ) ^ (m + 1) * (2 * δ * min 1 (rad z)) ^ (n + 1))
    have hg_int : Integrable g (volume.restrict S) := by
      have heq : g = fun z => (Mp * ((n + 2 : ℕ) : ℝ) ^ (m + 1) * (2 * δ) ^ (n + 1)) *
          (|w z.1| * (rad z)⁻¹ ^ (n + 2) * (min 1 (rad z)) ^ (n + 1)) := by
        funext z; dsimp only [g]; rw [mul_pow]; ring
      rw [heq]
      exact (hInt1 n).const_mul _
    have hK1_ae : AEStronglyMeasurable (K1 (n + 1)) (volume.restrict S) := by
      have hopen : IsOpen ({(0 : ℝ × ℝ)}ᶜ : Set (ℝ × ℝ)) := isClosed_singleton.isOpen_compl
      have h1 := (continuousOn_K1 (n + 1)).aestronglyMeasurable (μ := volume) hopen.measurableSet
      have h2 : AEStronglyMeasurable (K1 (n + 1)) volume := by
        have hres : volume.restrict ({(0 : ℝ × ℝ)}ᶜ : Set (ℝ × ℝ)) = volume :=
          Measure.restrict_eq_self_of_ae_mem (by rw [ae_iff]; simp)
        rwa [hres] at h1
      exact h2.restrict
    have hF_inner_cd : ∀ z : ℝ × ℝ, ContDiff ℝ (m + 1 : ℕ)
        (fun x => p (x.2 - z.2) * (Z x - Z (x - z)) ^ (n + 1)) := fun z =>
      ((hp_cd.of_le (by simp)).comp (contDiff_snd.sub contDiff_const)).mul
        (((hZ_cd.of_le (by exact_mod_cast Nat.le_succ (m + 1))).sub
          ((hZ_cd.of_le (by exact_mod_cast Nat.le_succ (m + 1))).comp (contDiff_id.sub contDiff_const))).pow (n + 1))
    have hcd_int := contDiff_integral_of_dominated hg_int
      (fun z => by
        have hrad_nn : 0 ≤ rad z := Real.sqrt_nonneg _
        have hmin_nn : 0 ≤ min 1 (rad z) := le_min zero_le_one hrad_nn
        dsimp only [g]; positivity)
      (m + 1) F
      (fun z => contDiff_const.mul (hF_inner_cd z))
      (fun i hi a => by
        have hsc : ∀ z : ℝ × ℝ, iteratedFDeriv ℝ i (fun x => F x z) a =
            (w z.1 * K1 (n + 1) z) • iteratedFDeriv ℝ i (fun x => p (x.2 - z.2) * (Z x - Z (x - z)) ^ (n + 1)) a :=
          fun z => by
            change iteratedFDeriv ℝ i ((w z.1 * K1 (n + 1) z) •
              fun x => p (x.2 - z.2) * (Z x - Z (x - z)) ^ (n + 1)) a = _
            exact iteratedFDeriv_const_smul_apply (((hF_inner_cd z).of_le (by exact_mod_cast hi)).contDiffAt)
        simp_rw [hsc]
        have hmeas_fac : AEStronglyMeasurable (fun z : ℝ × ℝ => w z.1 * K1 (n + 1) z) (volume.restrict S) :=
          (hw_m.comp measurable_fst).aestronglyMeasurable.mul hK1_ae
        have hcont_rhs : Continuous (fun z : ℝ × ℝ =>
            iteratedFDeriv ℝ i (fun x => p (x.2 - z.2) * (Z x - Z (x - z)) ^ (n + 1)) a) := by
          have hjoint : ContDiff ℝ (m + 1 : ℕ) (fun q : (ℝ × ℝ) × (ℝ × ℝ) =>
              p (q.2.2 - q.1.2) * (Z q.2 - Z (q.2 - q.1)) ^ (n + 1)) :=
            ((hp_cd.of_le (by simp)).comp ((contDiff_snd.comp contDiff_snd).sub (contDiff_snd.comp contDiff_fst))).mul
              (((hZ_cd.of_le (by exact_mod_cast Nat.le_succ (m + 1))).comp contDiff_snd |>.sub
                ((hZ_cd.of_le (by exact_mod_cast Nat.le_succ (m + 1))).comp (contDiff_snd.sub contDiff_fst))).pow (n + 1))
          have hcomp_in : ∀ z : ℝ × ℝ, iteratedFDeriv ℝ i (fun x => p (x.2 - z.2) * (Z x - Z (x - z)) ^ (n + 1)) a =
              (iteratedFDeriv ℝ i (fun q : (ℝ × ℝ) × (ℝ × ℝ) =>
                p (q.2.2 - q.1.2) * (Z q.2 - Z (q.2 - q.1)) ^ (n + 1)) (z, a)).compContinuousLinearMap
                (fun _ => ContinuousLinearMap.inr ℝ (ℝ × ℝ) (ℝ × ℝ)) := fun z => by
            let L : ℝ × ℝ →L[ℝ] (ℝ × ℝ) × (ℝ × ℝ) := ContinuousLinearMap.inr ℝ (ℝ × ℝ) (ℝ × ℝ)
            have htr := iteratedFDeriv_comp_add_right (𝕜 := ℝ) i
              (f := fun q : (ℝ × ℝ) × (ℝ × ℝ) => p (q.2.2 - q.1.2) * (Z q.2 - Z (q.2 - q.1)) ^ (n + 1))
              (z, (0 : ℝ × ℝ)) (L a)
            have hLa : L a + (z, (0 : ℝ × ℝ)) = (z, a) := by ext <;> simp [L]
            rw [hLa] at htr
            rw [← htr]
            have hcomp := L.iteratedFDeriv_comp_right
              (hjoint.comp (contDiff_id.add (contDiff_const (c := (z, (0 : ℝ × ℝ)))))) a
              (show (i : WithTop ℕ∞) ≤ (m + 1 : ℕ) by exact_mod_cast hi)
            have hfn_eq : (((fun q : (ℝ × ℝ) × (ℝ × ℝ) =>
                  p (q.2.2 - q.1.2) * (Z q.2 - Z (q.2 - q.1)) ^ (n + 1)) ∘
                fun x : (ℝ × ℝ) × (ℝ × ℝ) => id x + (z, (0 : ℝ × ℝ))) ∘ (L : ℝ × ℝ → (ℝ × ℝ) × (ℝ × ℝ))) =
                fun x : ℝ × ℝ => p (x.2 - z.2) * (Z x - Z (x - z)) ^ (n + 1) := by
              funext x; simp [L]
            rw [hfn_eq] at hcomp
            exact hcomp
          simp_rw [hcomp_in]
          have hiter_cont : Continuous (fun z : ℝ × ℝ =>
              iteratedFDeriv ℝ i (fun q : (ℝ × ℝ) × (ℝ × ℝ) =>
                p (q.2.2 - q.1.2) * (Z q.2 - Z (q.2 - q.1)) ^ (n + 1)) (z, a)) :=
            (hjoint.continuous_iteratedFDeriv (by exact_mod_cast hi)).comp (continuous_id.prodMk continuous_const)
          exact (ContinuousMultilinearMap.compContinuousLinearMapL
            (fun _ : Fin i => ContinuousLinearMap.inr ℝ (ℝ × ℝ) (ℝ × ℝ))).continuous.comp hiter_cont
        exact hmeas_fac.smul hcont_rhs.aestronglyMeasurable)
      (fun i hi => by
        filter_upwards [hne0] with z hne a
        have hsc : iteratedFDeriv ℝ i (fun x => F x z) a =
            (w z.1 * K1 (n + 1) z) • iteratedFDeriv ℝ i (fun x => p (x.2 - z.2) * (Z x - Z (x - z)) ^ (n + 1)) a := by
          change iteratedFDeriv ℝ i ((w z.1 * K1 (n + 1) z) •
            fun x => p (x.2 - z.2) * (Z x - Z (x - z)) ^ (n + 1)) a = _
          exact iteratedFDeriv_const_smul_apply (((hF_inner_cd z).of_le (by exact_mod_cast hi)).contDiffAt)
        rw [hsc, norm_smul, Real.norm_eq_abs, abs_mul]
        have hK1 := abs_K1_le (n + 1) hne
        have hfac := norm_iteratedFDeriv_p_mul_diff_pow_le hMp_pos.le hp_cd hMp_bd hδ0 hZ_cd hZ_bd
          z (Nat.succ_pos n) hi a
        have hpow_le : ((n + 2 : ℕ) : ℝ) ^ i ≤ ((n + 2 : ℕ) : ℝ) ^ (m + 1) :=
          pow_le_pow_right₀ (by norm_cast; omega) hi
        have hrad_nn : 0 ≤ rad z := Real.sqrt_nonneg _
        have hmin_nn : 0 ≤ min 1 (rad z) := le_min zero_le_one hrad_nn
        have hfac' : ‖iteratedFDeriv ℝ i (fun x => p (x.2 - z.2) * (Z x - Z (x - z)) ^ (n + 1)) a‖ ≤
            Mp * ((n + 2 : ℕ) : ℝ) ^ (m + 1) * (2 * δ * min 1 (rad z)) ^ (n + 1) :=
          hfac.trans (by gcongr)
        dsimp only [g]
        calc |w z.1| * |K1 (n + 1) z| * ‖iteratedFDeriv ℝ i (fun x => p (x.2 - z.2) * (Z x - Z (x - z)) ^ (n + 1)) a‖
            ≤ |w z.1| * (rad z)⁻¹ ^ (n + 2) * (Mp * ((n + 2 : ℕ) : ℝ) ^ (m + 1) * (2 * δ * min 1 (rad z)) ^ (n + 1)) := by
              gcongr)
    have hvel_eq : velTerm1 hi w p Z n = fun a => (2 * π)⁻¹ * ∫ z in S, F a z := by
      funext a; unfold velTerm1; congr 1; refine setIntegral_congr_fun hS_meas fun z _ => ?_; dsimp only [F]; ring
    rw [hvel_eq]
    refine ⟨contDiff_const.mul hcd_int.1, fun i hi a => ?_⟩
    have hsc_out : iteratedFDeriv ℝ i (fun a => (2 * π)⁻¹ * ∫ z in S, F a z) a =
        (2 * π)⁻¹ • iteratedFDeriv ℝ i (fun a => ∫ z in S, F a z) a := by
      change iteratedFDeriv ℝ i ((2 * π)⁻¹ • fun a => ∫ z in S, F a z) a = _
      exact iteratedFDeriv_const_smul_apply ((hcd_int.1.of_le (by exact_mod_cast hi)).contDiffAt)
    rw [hsc_out, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have hint_g : ∫ z in S, g z ≤ Mp * ((n + 2 : ℕ) : ℝ) ^ (m + 1) * (2 * δ) ^ (n + 1) * A1 := by
      have heq : g = fun z => (Mp * ((n + 2 : ℕ) : ℝ) ^ (m + 1) * (2 * δ) ^ (n + 1)) *
          (|w z.1| * (rad z)⁻¹ ^ (n + 2) * (min 1 (rad z)) ^ (n + 1)) := by
        funext z; dsimp only [g]; rw [mul_pow]; ring
      rw [heq, integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hI1 n) (by positivity)
    calc (2 * π)⁻¹ * ‖iteratedFDeriv ℝ i (fun a => ∫ z in S, F a z) a‖
        ≤ (2 * π)⁻¹ * ∫ z in S, g z := mul_le_mul_of_nonneg_left (hcd_int.2 i hi a) (by positivity)
      _ ≤ (2 * π)⁻¹ * (Mp * ((n + 2 : ℕ) : ℝ) ^ (m + 1) * (2 * δ) ^ (n + 1) * A1) :=
          mul_le_mul_of_nonneg_left hint_g (by positivity)
      _ = (2 * π)⁻¹ * Mp * ((n + 2 : ℕ) : ℝ) ^ (m + 1) * (2 * δ) ^ (n + 1) * A1 := by ring
  -- Geometric bound for `n + 1 ≥ 1`: `((n + 3)^(m+1) * (2 δ)^(n+2)) ≤ 4 * r0^2 * δ^2 * (1/2)^n`!
  have hgeom : ∀ n : ℕ, ((n + 3 : ℕ) : ℝ) ^ (m + 1) * (2 * δ) ^ (n + 2) ≤
      4 * (2 * r0) ^ 2 * δ ^ 2 * (1 / 2 : ℝ) ^ n := by
    intro n
    have hnat : (n + 3 : ℝ) ≤ 4 * (2 : ℝ) ^ n := by
      induction n with
      | zero => norm_num
      | succ k ih =>
        push_cast at ih ⊢; rw [pow_succ]; linarith [show (1 : ℝ) ≤ (2 : ℝ) ^ k from one_le_pow₀ (by norm_num)]
    have hpow_nat : ((n + 3 : ℕ) : ℝ) ^ (m + 1) ≤ r0 ^ 2 * r0 ^ n := by
      have h1 : ((n + 3 : ℕ) : ℝ) ≤ 4 * (2 : ℝ) ^ n := by exact_mod_cast hnat
      have h2 : ((n + 3 : ℕ) : ℝ) ^ (m + 1) ≤ (4 * (2 : ℝ) ^ n) ^ (m + 1) :=
        pow_le_pow_left₀ (by positivity) h1 _
      have h4 : (4 : ℝ) ^ (m + 1) = r0 ^ 2 := by
        dsimp only [r0]; rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm, pow_mul]
      have h2n : ((2 : ℝ) ^ n) ^ (m + 1) = r0 ^ n := by
        dsimp only [r0]; rw [← pow_mul, mul_comm, pow_mul]
      calc ((n + 3 : ℕ) : ℝ) ^ (m + 1) ≤ (4 * (2 : ℝ) ^ n) ^ (m + 1) := h2
        _ = (4 : ℝ) ^ (m + 1) * ((2 : ℝ) ^ n) ^ (m + 1) := mul_pow _ _ _
        _ = r0 ^ 2 * r0 ^ n := by rw [h4, h2n]
    have hstep : 2 * δ * r0 ≤ 1 / 2 := by
      have h1 : 2 * δ * r0 ≤ 2 * ε * r0 := by gcongr
      have h2 : 2 * ε * r0 = 1 / 4 := by dsimp only [ε]; field_simp [hr0_pos.ne']; ring
      linarith
    have hpow_step : (2 * δ * r0) ^ n ≤ (1 / 2 : ℝ) ^ n :=
      pow_le_pow_left₀ (by positivity) hstep n
    have hr0_le : r0 ^ 2 ≤ (2 * r0) ^ 2 := by nlinarith
    calc ((n + 3 : ℕ) : ℝ) ^ (m + 1) * (2 * δ) ^ (n + 2)
        ≤ (r0 ^ 2 * r0 ^ n) * (2 * δ) ^ (n + 2) := mul_le_mul_of_nonneg_right hpow_nat (by positivity)
      _ = 4 * r0 ^ 2 * δ ^ 2 * (2 * δ * r0) ^ n := by rw [pow_succ, pow_succ, mul_pow]; ring
      _ ≤ 4 * (2 * r0) ^ 2 * δ ^ 2 * (1 / 2 : ℝ) ^ n := by gcongr
  let u : ℕ → ℝ := fun n => (2 * π)⁻¹ * Mp * (4 * (2 * r0) ^ 2 * δ ^ 2 * (1 / 2 : ℝ) ^ n) * A1
  have hu_summ : Summable u := by
    have heq : u = fun n => ((2 * π)⁻¹ * Mp * (4 * (2 * r0) ^ 2 * δ ^ 2) * A1) * (1 / 2 : ℝ) ^ n := by
      funext n; dsimp only [u]; ring
    rw [heq]
    exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hu_tsum : ∑' n, u n = C * A1 * δ ^ 2 := by
    have heq : u = fun n => ((2 * π)⁻¹ * Mp * (4 * (2 * r0) ^ 2 * δ ^ 2) * A1) * (1 / 2 : ℝ) ^ n := by
      funext n; dsimp only [u]; ring
    rw [heq, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    dsimp only [C]; ring
  have htsum := contDiff_tsum_of_dominated hu_summ (fun n => by dsimp only [u]; positivity) (m + 1)
    (fun n => velTerm1 hi w p Z (n + 1)) (fun n => (hterm (n + 1)).1)
    (fun n i h_i a => by
      have h1 := (hterm (n + 1)).2 i h_i a
      calc ‖iteratedFDeriv ℝ i (velTerm1 hi w p Z (n + 1)) a‖
          ≤ (2 * π)⁻¹ * Mp * ((n + 3 : ℕ) : ℝ) ^ (m + 1) * (2 * δ) ^ (n + 2) * A1 := h1
        _ ≤ u n := by
            dsimp only [u]
            have h2 := hgeom n
            have hfac_nn : 0 ≤ (2 * π)⁻¹ * Mp := by positivity
            have h3 := mul_le_mul_of_nonneg_left h2 hfac_nn
            have h4 := mul_le_mul_of_nonneg_right h3 hA1
            linarith)
  refine ⟨htsum.1, fun i h_i a => (htsum.2 i h_i a).trans_eq hu_tsum, fun a => ?_⟩
  rw [← summable_nat_add_iff 1]
  refine Summable.of_norm_bounded hu_summ fun n => ?_
  have h1 := (hterm (n + 1)).2 0 (Nat.zero_le _) a
  rw [norm_iteratedFDeriv_zero] at h1
  calc ‖velTerm1 hi w p Z (n + 1) a‖
      ≤ (2 * π)⁻¹ * Mp * ((n + 3 : ℕ) : ℝ) ^ (m + 1) * (2 * δ) ^ (n + 2) * A1 := h1
    _ ≤ u n := by
        dsimp only [u]
        have h2 := hgeom n
        have hfac_nn : 0 ≤ (2 * π)⁻¹ * Mp := by positivity
        have h3 := mul_le_mul_of_nonneg_left h2 hfac_nn
        have h4 := mul_le_mul_of_nonneg_right h3 hA1
        linarith

/-- Global `C¹` regularity and bounded `fderiv` of `physScalar P 1 Z` for a `PerX N`, `C¹`,
admissible graph `Z` (strictly upstream of `Terminal.lean`). -/
lemma physScalar_one_contDiff_and_bdd {P : Profile} (hP : P.IsStrip) {N : ℝ} (hN : 0 < N)
    {Z : ℝ × ℝ → ℝ} (hZ_per : PerX N Z) (hZ_cd : ContDiffOn ℝ (1 : ℕ) Z (univ ×ˢ P.E))
    (hZ_ok : GraphOK P Z) :
    ContDiff ℝ (1 : ℕ) (physScalar P 1 Z) ∧
    (∃ M : ℝ, 0 ≤ M ∧ (∀ z, |physScalar P 1 Z z| ≤ M) ∧
      ∀ z, ‖fderiv ℝ (physScalar P 1 Z) z‖ ≤ M) := by
  have hsc := scalar_of_graph P hP 0 1 zero_lt_one (fun _ _ => (0, 0)) (fun _ => Z)
    (hZ_cd.comp contDiff_snd.contDiffOn (fun a ha => ha.2))
    (fun _ _ => hZ_ok)
    (fun s _ q _ => by
      have h0 : (0 : ℝ) - 0 * deriv (fun x => Z (x, q.2)) q.1 = 0 := by ring
      rw [h0]; exact hasDerivWithinAt_const s (Icc 0 1) (Z q))
  have hgs_cd : ContDiff ℝ (1 : ℕ) (graphScalar P Z) :=
    contDiffOn_univ.1 (hsc.1.comp (contDiff_const (c := (1 / 2 : ℝ)) |>.prodMk contDiff_id).contDiffOn
      (fun z _ => ⟨⟨by norm_num, by norm_num⟩, mem_univ z⟩))
  have hθ_eq : physScalar P 1 Z = graphScalar P Z := by
    funext z; unfold physScalar; simp
  rw [hθ_eq]
  refine ⟨hgs_cd, ?_⟩
  have h2πN : 0 < 2 * π * N := by positivity
  have hθ_bd : ∀ z : ℝ × ℝ, |graphScalar P Z z| ≤ 1 := fun z => by
    have hr := (graphScalar_range P hP Z hZ_ok z).1
    rw [abs_le]; constructor <;> linarith [hr.1, hr.2]
  have hθ_zero_far : ∀ z : ℝ × ℝ, P.hi + P.lo / 2 < |z.2| → graphScalar P Z z = 0 := fun z hz => by
    have hhiE : P.hi ∈ P.E := by rw [profile_E_eq_union hP]; exact Or.inr ⟨hP.lo_lt_hi.le, le_rfl⟩
    have h1 := hZ_ok.small z.1 P.hi hhiE
    have hb_hi : P.b P.hi = 0 := hP.b_top P.hi le_rfl
    rcases le_total 0 z.2 with h0 | h0
    · rw [abs_of_nonneg h0] at hz
      have hmem : P.hi ∈ {y | y ∈ P.E ∧ y + Z (z.1, y) ≤ z.2} :=
        ⟨hhiE, by linarith [(abs_le.1 h1).2]⟩
      have hex : ∃ y ∈ P.E, y + Z (z.1, y) ≤ z.2 := ⟨P.hi, hmem⟩
      have hgr : IsGreatest {y | y ∈ P.E ∧ y + Z (z.1, y) ≤ z.2} P.hi :=
        ⟨hmem, fun y hy => (abs_le.1 hy.1.2).2⟩
      simp only [graphScalar, hex, ↓reduceIte, hgr.csSup_eq, hb_hi]
    · rw [abs_of_nonpos h0] at hz
      have hno : ¬ ∃ y ∈ P.E, y + Z (z.1, y) ≤ z.2 := by
        rintro ⟨y, hyE, hyY⟩
        have hsm := hZ_ok.small z.1 y hyE
        have hy_lb : -P.hi ≤ y := (abs_le.1 hyE.2).1
        linarith [(abs_le.1 hsm).1]
      simp only [graphScalar, hno, ↓reduceIte, hb_hi]
  have hK : IsCompact (Icc (0 : ℝ) (2 * π * N) ×ˢ Icc (-(P.hi + P.lo)) (P.hi + P.lo)) :=
    isCompact_Icc.prod isCompact_Icc
  obtain ⟨M1, hM1⟩ := hK.exists_bound_of_continuousOn
    (hgs_cd.continuous_fderiv (by simp)).continuousOn
  refine ⟨max 1 (max M1 0), by positivity, fun z => (hθ_bd z).trans (le_max_left _ _), fun z => ?_⟩
  by_cases hfar : P.hi + P.lo < |z.2|
  · have hopen : IsOpen {w : ℝ × ℝ | P.hi + P.lo / 2 < |w.2|} :=
      isOpen_lt continuous_const (continuous_abs.comp continuous_snd)
    have hloc : graphScalar P Z =ᶠ[𝓝 z] fun _ => (0 : ℝ) :=
      Filter.eventually_of_mem (hopen.mem_nhds (by show P.hi + P.lo / 2 < |z.2|; linarith [hP.lo_pos])) hθ_zero_far
    rw [hloc.fderiv_eq, fderiv_const_apply]; simp
  · push Not at hfar
    set x₀ := toIocMod h2πN 0 z.1
    let k : ℤ := -toIocDiv h2πN 0 z.1
    have hk : z.1 = x₀ + (-k : ℤ) * (2 * π * N) := by
      have h1 : x₀ - z.1 = (k : ℝ) * (2 * π * N) := by simp [k, x₀, zsmul_eq_mul]
      push_cast; linarith
    have hx₀ : x₀ ∈ Icc (0 : ℝ) (2 * π * N) := by
      have hm := toIocMod_mem_Ioc h2πN 0 z.1; exact ⟨hm.1.le, by linarith [hm.2]⟩
    have hθ_per : ∀ w : ℝ × ℝ, graphScalar P Z (w + (((-k : ℤ) : ℝ) * (2 * π * N), (0 : ℝ))) =
        graphScalar P Z w := fun w => by
      dsimp only [graphScalar]
      have hZ_eq : ∀ y, Z (w.1 + ((-k : ℤ) : ℝ) * (2 * π * N), y) = Z (w.1, y) := fun y =>
        (show Function.Periodic (fun t => Z (t, y)) (2 * π * N) from fun t => hZ_per (t, y)).int_mul (-k) w.1
      simp only [Prod.fst_add, Prod.snd_add, add_zero, hZ_eq]
    have hpt : (x₀, z.2) + (((-k : ℤ) : ℝ) * (2 * π * N), (0 : ℝ)) = z :=
      Prod.ext (by simp only [Prod.fst_add]; linarith) (by simp)
    have hfd : fderiv ℝ (fun w : ℝ × ℝ => graphScalar P Z (w + (((-k : ℤ) : ℝ) * (2 * π * N), (0 : ℝ)))) (x₀, z.2) =
        fderiv ℝ (graphScalar P Z) ((x₀, z.2) + (((-k : ℤ) : ℝ) * (2 * π * N), (0 : ℝ))) :=
      fderiv_comp_add_right (((-k : ℤ) : ℝ) * (2 * π * N), (0 : ℝ))
    have hfun : (fun w : ℝ × ℝ => graphScalar P Z (w + (((-k : ℤ) : ℝ) * (2 * π * N), (0 : ℝ)))) =
        graphScalar P Z := funext hθ_per
    rw [hfun, hpt] at hfd
    rw [← hfd]
    exact (hM1 (x₀, z.2) ⟨hx₀, abs_le.1 hfar⟩).trans ((le_max_left M1 0).trans (le_max_right _ _))

/-- Public `(e:Vgraph)` horizontal identity at `λ = 1` for any `PerX N`, `C¹`, admissible graph `Z`:
`(graphVel ϱ (some d) P 1 Z a).1 = Tcut ϱ d 1 P Z (fun q => P.p q.2) a`. -/
lemma graphVel_cut_fst_eq_Tcut {ϱ : GevreyBump} {P : Profile} (hP : P.IsStrip)
    {d N : ℝ} (hd : 0 < d) (hN : 0 < N) {Z : ℝ × ℝ → ℝ}
    (hZ_per : PerX N Z) (hZ_cd : ContDiffOn ℝ (1 : ℕ) Z (univ ×ˢ P.E))
    (hZ_ok : GraphOK P Z) (a : ℝ × ℝ) :
    (graphVel ϱ (some d) P 1 Z a).1 = Tcut ϱ d 1 P Z (fun q => P.p q.2) a := by
  obtain ⟨hθ_cd, M, hM_nn, hθ_bd, hθ'_bd⟩ := physScalar_one_contDiff_and_bdd hP hN hZ_per hZ_cd hZ_ok
  have hKd := NearPot.Kd_eq_integral_fderiv ϱ hd M hθ_cd.continuous (hθ_cd.continuous_fderiv (by simp))
    hθ_bd hθ'_bd (fun z => (hθ_cd.differentiable (by simp) z).hasFDerivAt) (a.1 / 1, a.2 + Z a)
  change (Kd ϱ d (physScalar P 1 Z) (a.1 / 1, a.2 + Z a)).1 = _
  rw [hKd, div_one]
  -- Integrability of `z' ↦ Gcut ϱ d ((a.1, a.2 + Z a) - z') * (-fderiv θ z' (0, 1))`
  let F : ℝ × ℝ → ℝ := fun z' =>
    Gcut ϱ d ((a.1, a.2 + Z a) - z') * (-(fderiv ℝ (physScalar P 1 Z) z' (0, 1)))
  have hF_int : Integrable F volume := by
    have hG_int : Integrable (fun z' : ℝ × ℝ => Gcut ϱ d ((a.1, a.2 + Z a) - z')) volume :=
      (NearPot.Gcut_integrable ϱ hd).comp_sub_left (a.1, a.2 + Z a)
    have hcont_f : Continuous (fun z' : ℝ × ℝ => -(fderiv ℝ (physScalar P 1 Z) z' (0, 1))) :=
      ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).continuous.comp
        (hθ_cd.continuous_fderiv (by simp))).neg
    refine (hG_int.const_mul M).mono'
      (((NearPot.Gcut_measurable ϱ d).comp (measurable_const.sub measurable_id)).aestronglyMeasurable.mul
        hcont_f.aestronglyMeasurable) (Eventually.of_forall fun z' => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (NearPot.Gcut_nonneg ϱ d _), abs_neg]
    have hle : |fderiv ℝ (physScalar P 1 Z) z' (0, 1)| ≤ M := by
      calc |fderiv ℝ (physScalar P 1 Z) z' (0, 1)|
          = ‖fderiv ℝ (physScalar P 1 Z) z' (0, 1)‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖fderiv ℝ (physScalar P 1 Z) z'‖ * ‖((0 : ℝ), (1 : ℝ))‖ :=
            (fderiv ℝ (physScalar P 1 Z) z').le_opNorm _
        _ ≤ M * 1 := by
            have h01 : ‖((0 : ℝ), (1 : ℝ))‖ = 1 := by simp [Prod.norm_def]
            rw [h01]; exact mul_le_mul_of_nonneg_right (hθ'_bd z') zero_le_one
        _ = M := mul_one M
    calc Gcut ϱ d ((a.1, a.2 + Z a) - z') * |fderiv ℝ (physScalar P 1 Z) z' (0, 1)|
        ≤ Gcut ϱ d ((a.1, a.2 + Z a) - z') * M :=
          mul_le_mul_of_nonneg_left hle (NearPot.Gcut_nonneg ϱ d _)
      _ = M * Gcut ϱ d ((a.1, a.2 + Z a) - z') := mul_comm _ _
  -- Rewrite `-∫ Gcut * fderiv θ (0, 1)` via Fubini as `∫ x', ∫ Y', F (x', Y')`
  have hF_eq : -(∫ z' : ℝ × ℝ, Gcut ϱ d ((a.1, a.2 + Z a) - z') * fderiv ℝ (physScalar P 1 Z) z' (0, 1)) =
      ∫ x', ∫ Y', F (x', Y') := by
    rw [← integral_neg]
    have hneg : (fun z' : ℝ × ℝ => -(Gcut ϱ d ((a.1, a.2 + Z a) - z') * fderiv ℝ (physScalar P 1 Z) z' (0, 1))) = F := by
      funext z'; dsimp only [F]; simp [mul_neg]
    rw [hneg, Measure.volume_eq_prod, integral_prod F (by rwa [← Measure.volume_eq_prod])]
  rw [hF_eq]
  unfold Tcut
  simp only [div_one]
  -- A.e. in `x'` (`x' ≠ a.1`): change of variables `Y' = y' + Z (x', y')` on `Ioo (-hi) (-lo)` and `Ioo lo hi`!
  refine integral_congr_ae ?_
  have hne_a1 : ∀ᵐ x' : ℝ ∂volume, x' ≠ a.1 := by rw [ae_iff]; simp
  filter_upwards [hne_a1] with x' hne_x
  have hE_eq : P.E = Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi := profile_E_eq_union hP
  have hhi_neg : -P.hi < -P.lo := by linarith [hP.lo_lt_hi]
  let g : ℝ → ℝ := fun y => y + Z (x', y)
  have hg_mono_pair : ∀ y₁ y₂ : ℝ, y₁ ∈ P.E → y₂ ∈ P.E → 0 < y₁ * y₂ → y₁ ≤ y₂ →
      (y₂ - y₁) / 2 ≤ g y₂ - g y₁ := fun y₁ y₂ hy₁ hy₂ hprod hle => by
    have hlip := hZ_ok.lip x' y₁ hy₁ y₂ hy₂ hprod
    rw [abs_of_nonpos (sub_nonpos.2 hle)] at hlip
    have h1 := (abs_le.1 hlip).2
    dsimp only [g]; linarith
  have hg_strict_neg : StrictMonoOn g (Icc (-P.hi) (-P.lo)) := fun y₁ hy₁ y₂ hy₂ hlt => by
    have h1 : y₁ ∈ P.E := by rw [hE_eq]; exact Or.inl hy₁
    have h2 : y₂ ∈ P.E := by rw [hE_eq]; exact Or.inl hy₂
    have hprod : 0 < y₁ * y₂ := mul_pos_of_neg_of_neg (by linarith [hy₁.2, hP.lo_pos]) (by linarith [hy₂.2, hP.lo_pos])
    have := hg_mono_pair y₁ y₂ h1 h2 hprod hlt.le
    linarith
  have hg_strict_pos : StrictMonoOn g (Icc P.lo P.hi) := fun y₁ hy₁ y₂ hy₂ hlt => by
    have h1 : y₁ ∈ P.E := by rw [hE_eq]; exact Or.inr hy₁
    have h2 : y₂ ∈ P.E := by rw [hE_eq]; exact Or.inr hy₂
    have hprod : 0 < y₁ * y₂ := mul_pos (by linarith [hy₁.1, hP.lo_pos]) (by linarith [hy₂.1, hP.lo_pos])
    have := hg_mono_pair y₁ y₂ h1 h2 hprod hlt.le
    linarith
  have hg_gap : g (-P.lo) < g P.lo := by
    have h1 := hZ_ok.small x' (-P.lo) (by rw [hE_eq]; exact Or.inl ⟨hhi_neg.le, le_rfl⟩)
    have h2 := hZ_ok.small x' P.lo (by rw [hE_eq]; exact Or.inr ⟨le_rfl, hP.lo_lt_hi.le⟩)
    dsimp only [g]; linarith [(abs_le.1 h1).2, (abs_le.1 h2).1, hP.lo_pos]
  have hg_deriv_open : ∀ y ∈ Ioo (-P.hi) (-P.lo) ∪ Ioo P.lo P.hi,
      HasDerivAt g (1 + deriv (fun t => Z (x', t)) y) y ∧ 1 / 2 ≤ 1 + deriv (fun t => Z (x', t)) y := by
    intro y hy
    have hopen : IsOpen (Ioo (-P.hi) (-P.lo) ∪ Ioo P.lo P.hi) := isOpen_Ioo.union isOpen_Ioo
    have hsub : Ioo (-P.hi) (-P.lo) ∪ Ioo P.lo P.hi ⊆ P.E := by
      rw [hE_eq]; exact union_subset_union Ioo_subset_Icc_self Ioo_subset_Icc_self
    have hnhds : univ ×ˢ P.E ∈ 𝓝 (x', y) :=
      Filter.mem_of_superset ((isOpen_univ.prod hopen).mem_nhds ⟨trivial, hy⟩) (prod_mono Subset.rfl hsub)
    have hfd : DifferentiableAt ℝ Z (x', y) :=
      (hZ_cd.differentiableOn one_ne_zero (x', y) ⟨trivial, hsub hy⟩).differentiableAt hnhds
    have hZ_y : DifferentiableAt ℝ (fun t => Z (x', t)) y :=
      hfd.comp y ((differentiableAt_const x').prodMk differentiableAt_id)
    have hda : HasDerivAt g (1 + deriv (fun t => Z (x', t)) y) y :=
      (hasDerivAt_id y).add hZ_y.hasDerivAt
    have hge_half : 1 / 2 ≤ 1 + deriv (fun t => Z (x', t)) y := by
      have hslope : ∀ᶠ t in 𝓝[>] y, (1 / 2 : ℝ) ≤ (g t - g y) / (t - y) := by
        rcases hy with hneg | hpos
        · have hmem : Ioo y (-P.lo) ∈ 𝓝[>] y := Ioo_mem_nhdsGT hneg.2
          filter_upwards [hmem] with t ht
          have hyt : y < t := ht.1
          have h1 := hg_mono_pair y t (hsub (Or.inl hneg)) (hsub (Or.inl ⟨by linarith [hneg.1], ht.2⟩))
            (mul_pos_of_neg_of_neg (by linarith [hneg.2, hP.lo_pos]) (by linarith [ht.2, hP.lo_pos])) hyt.le
          rw [le_div_iff₀ (sub_pos.2 hyt)]; linarith
        · have hmem : Ioo y P.hi ∈ 𝓝[>] y := Ioo_mem_nhdsGT hpos.2
          filter_upwards [hmem] with t ht
          have hyt : y < t := ht.1
          have h1 := hg_mono_pair y t (hsub (Or.inr hpos)) (hsub (Or.inr ⟨by linarith [hpos.1], ht.2⟩))
            (mul_pos (by linarith [hpos.1, hP.lo_pos]) (by linarith [hpos.1, hP.lo_pos])) hyt.le
          rw [le_div_iff₀ (sub_pos.2 hyt)]; linarith
      have htend : Tendsto (fun t => (g t - g y) / (t - y)) (𝓝[>] y) (𝓝 (1 + deriv (fun t => Z (x', t)) y)) := by
        have h1 := (hasDerivAt_iff_tendsto_slope.1 hda).mono_left
          (nhdsWithin_mono y (show Ioi y ⊆ {y}ᶜ from fun t ht => Set.mem_compl_singleton_iff.2 (ne_of_gt ht)))
        exact h1.congr fun t => slope_def_field g y t
      exact ge_of_tendsto htend hslope
    exact ⟨hda, hge_half⟩
  have hgraphScalar_eval : ∀ y ∈ P.E, graphScalar P Z (x', g y) = P.b y := by
    intro y hy
    have hmem : y ∈ {t | t ∈ P.E ∧ t + Z (x', t) ≤ g y} := ⟨hy, le_rfl⟩
    have hex : ∃ t ∈ P.E, t + Z (x', t) ≤ g y := ⟨y, hmem⟩
    have hgr : IsGreatest {t | t ∈ P.E ∧ t + Z (x', t) ≤ g y} y := by
      refine ⟨hmem, fun t ht => ?_⟩
      have htE := ht.1; have hyE := hy
      rw [hE_eq] at htE hyE
      rcases hyE with hyn | hyp
      · rcases htE with htn | htp
        · by_contra hlt; push Not at hlt
          have := hg_strict_neg hyn htn hlt; dsimp only [g] at this; linarith [ht.2]
        · have h1 : g y ≤ g (-P.lo) := hg_strict_neg.monotoneOn hyn ⟨hhi_neg.le, le_rfl⟩ hyn.2
          have h2 : g P.lo ≤ g t := hg_strict_pos.monotoneOn ⟨le_rfl, hP.lo_lt_hi.le⟩ htp htp.1
          dsimp only [g] at h1 h2; linarith [ht.2, hg_gap]
      · rcases htE with htn | htp
        · linarith [htn.2, hyp.1, hP.lo_pos]
        · by_contra hlt; push Not at hlt
          have := hg_strict_pos hyp htp hlt; dsimp only [g] at this; linarith [ht.2]
    simp only [graphScalar, hex, ↓reduceIte, hgr.csSup_eq]
  -- Derivative identity on open bands: `-(fderiv θ (x', g y) (0, 1)) * g'(y) = P.p y`
  have hchain_band : ∀ y ∈ Ioo (-P.hi) (-P.lo) ∪ Ioo P.lo P.hi,
      -(fderiv ℝ (physScalar P 1 Z) (x', g y) (0, 1)) * (1 + deriv (fun t => Z (x', t)) y) = P.p y := by
    intro y hy
    have hopen : IsOpen (Ioo (-P.hi) (-P.lo) ∪ Ioo P.lo P.hi) := isOpen_Ioo.union isOpen_Ioo
    have hsub : Ioo (-P.hi) (-P.lo) ∪ Ioo P.lo P.hi ⊆ P.E := by
      rw [hE_eq]; exact union_subset_union Ioo_subset_Icc_self Ioo_subset_Icc_self
    have hcomp_eq : (fun t => physScalar P 1 Z (x', g t)) =ᶠ[𝓝 y] P.b := by
      filter_upwards [hopen.mem_nhds hy] with t ht
      change graphScalar P Z (1 * x', g t) = P.b t
      rw [one_mul]; exact hgraphScalar_eval t (hsub ht)
    have hfd_θ := (hθ_cd.differentiable (by simp) (x', g y)).hasFDerivAt
    have hγ : HasDerivAt (fun t => (x', g t)) ((0 : ℝ), 1 + deriv (fun t => Z (x', t)) y) y :=
      (hasDerivAt_const y x').prodMk (hg_deriv_open y hy).1
    have hda1 : HasDerivAt (fun t => physScalar P 1 Z (x', g t))
        (fderiv ℝ (physScalar P 1 Z) (x', g y) (0, 1 + deriv (fun t => Z (x', t)) y)) y := by
      simpa [Function.comp_def] using hfd_θ.comp_hasDerivAt y hγ
    have hda2 : HasDerivAt P.b (-P.p y) y := by
      rw [← hP.b_deriv]; exact (hP.b_smooth.differentiable (by simp) y).hasDerivAt
    have heq := (hda1.congr_of_eventuallyEq hcomp_eq.symm).unique hda2
    have hsm : ((0 : ℝ), 1 + deriv (fun t => Z (x', t)) y) = (1 + deriv (fun t => Z (x', t)) y) • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    rw [hsm, map_smul, smul_eq_mul] at heq
    linarith
  -- Outside `g '' (Icc (-hi) (-lo)) ∪ g '' (Icc lo hi)`, `physScalar P 1 Z (x', ·)` is locally constant, so `fderiv = 0`!
  let I₁ : Set ℝ := Ioo (g (-P.hi)) (g (-P.lo))
  let I₂ : Set ℝ := Ioo (g P.lo) (g P.hi)
  have hg_cont : ContinuousOn g P.E := continuousOn_id.add
    (hZ_cd.continuousOn.comp (continuousOn_const.prodMk continuousOn_id) fun y hy => ⟨trivial, hy⟩)
  have hIm1 : g '' Ioo (-P.hi) (-P.lo) = I₁ := by
    have hc : ContinuousOn g (Icc (-P.hi) (-P.lo)) := hg_cont.mono (by rw [hE_eq]; exact subset_union_left)
    have h1 : g '' Icc (-P.hi) (-P.lo) = Icc (g (-P.hi)) (g (-P.lo)) := by
      refine Subset.antisymm (fun Y ⟨y, hy, hyeq⟩ => hyeq ▸ ⟨hg_strict_neg.monotoneOn ⟨le_rfl, hhi_neg.le⟩ hy hy.1,
          hg_strict_neg.monotoneOn hy ⟨hhi_neg.le, le_rfl⟩ hy.2⟩) ?_
      exact intermediate_value_Icc hhi_neg.le hc
    ext Y; constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨hg_strict_neg ⟨le_rfl, hhi_neg.le⟩ ⟨hy.1.le, hy.2.le⟩ hy.1,
             hg_strict_neg ⟨hy.1.le, hy.2.le⟩ ⟨hhi_neg.le, le_rfl⟩ hy.2⟩
    · intro hY
      have hmem : Y ∈ g '' Icc (-P.hi) (-P.lo) := h1 ▸ ⟨hY.1.le, hY.2.le⟩
      rcases hmem with ⟨y, hy, rfl⟩
      refine ⟨y, ⟨lt_of_le_of_ne hy.1 (fun heq => by subst heq; exact lt_irrefl _ hY.1),
                  lt_of_le_of_ne hy.2 (fun heq => by subst heq; exact lt_irrefl _ hY.2)⟩, rfl⟩
  have hIm2 : g '' Ioo P.lo P.hi = I₂ := by
    have hc : ContinuousOn g (Icc P.lo P.hi) := hg_cont.mono (by rw [hE_eq]; exact subset_union_right)
    have h1 : g '' Icc P.lo P.hi = Icc (g P.lo) (g P.hi) := by
      refine Subset.antisymm (fun Y ⟨y, hy, hyeq⟩ => hyeq ▸ ⟨hg_strict_pos.monotoneOn ⟨le_rfl, hP.lo_lt_hi.le⟩ hy hy.1,
          hg_strict_pos.monotoneOn hy ⟨hP.lo_lt_hi.le, le_rfl⟩ hy.2⟩) ?_
      exact intermediate_value_Icc hP.lo_lt_hi.le hc
    ext Y; constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨hg_strict_pos ⟨le_rfl, hP.lo_lt_hi.le⟩ ⟨hy.1.le, hy.2.le⟩ hy.1,
             hg_strict_pos ⟨hy.1.le, hy.2.le⟩ ⟨hP.lo_lt_hi.le, le_rfl⟩ hy.2⟩
    · intro hY
      have hmem : Y ∈ g '' Icc P.lo P.hi := h1 ▸ ⟨hY.1.le, hY.2.le⟩
      rcases hmem with ⟨y, hy, rfl⟩
      refine ⟨y, ⟨lt_of_le_of_ne hy.1 (fun heq => by subst heq; exact lt_irrefl _ hY.1),
                  lt_of_le_of_ne hy.2 (fun heq => by subst heq; exact lt_irrefl _ hY.2)⟩, rfl⟩
  have hF_zero_out : ∀ Y' : ℝ, Y' < g (-P.hi) ∨ (g (-P.lo) < Y' ∧ Y' < g P.lo) ∨ g P.hi < Y' →
      F (x', Y') = 0 := by
    intro Y' hY'
    have hconst : ∃ c₀ : ℝ, (fun t => physScalar P 1 Z (x', t)) =ᶠ[𝓝 Y'] fun _ => c₀ := by
      have hEval_b : ∀ (y₀ : ℝ), y₀ ∈ P.E → g y₀ = y₀ + Z (x', y₀) := fun _ _ => rfl
      rcases hY' with hlt1 | ⟨hmid1, hmid2⟩ | hgt2
      · refine ⟨P.b P.hi, Filter.eventually_of_mem (isOpen_Iio.mem_nhds hlt1) fun t (ht : t < g (-P.hi)) => ?_⟩
        change graphScalar P Z (1 * x', t) = P.b P.hi; rw [one_mul]
        have hno : ¬ ∃ y ∈ P.E, y + Z (x', y) ≤ t := by
          rintro ⟨y, hyE, hyY⟩
          rw [hE_eq] at hyE
          rcases hyE with hn | hp
          · have : g (-P.hi) ≤ g y := hg_strict_neg.monotoneOn ⟨le_rfl, hhi_neg.le⟩ hn hn.1
            dsimp only [g] at this; linarith
          · have h1 : g (-P.hi) ≤ g (-P.lo) := hg_strict_neg.monotoneOn ⟨le_rfl, hhi_neg.le⟩ ⟨hhi_neg.le, le_rfl⟩ hhi_neg.le
            have h2 : g P.lo ≤ g y := hg_strict_pos.monotoneOn ⟨le_rfl, hP.lo_lt_hi.le⟩ hp hp.1
            dsimp only [g] at h1 h2; linarith
        simp only [graphScalar, hno, ↓reduceIte]
      · refine ⟨P.b (-P.lo), Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ⟨hmid1, hmid2⟩) fun t ht => ?_⟩
        change graphScalar P Z (1 * x', t) = P.b (-P.lo); rw [one_mul]
        have hmem : -P.lo ∈ {y | y ∈ P.E ∧ y + Z (x', y) ≤ t} :=
          ⟨by rw [hE_eq]; exact Or.inl ⟨hhi_neg.le, le_rfl⟩, ht.1.le⟩
        have hex : ∃ y ∈ P.E, y + Z (x', y) ≤ t := ⟨-P.lo, hmem⟩
        have hgr : IsGreatest {y | y ∈ P.E ∧ y + Z (x', y) ≤ t} (-P.lo) := by
          refine ⟨hmem, fun y hy => ?_⟩
          have hyE := hy.1; rw [hE_eq] at hyE
          rcases hyE with hn | hp
          · exact hn.2
          · have h2 : g P.lo ≤ g y := hg_strict_pos.monotoneOn ⟨le_rfl, hP.lo_lt_hi.le⟩ hp hp.1
            dsimp only [g] at h2; linarith [hy.2, ht.2]
        simp only [graphScalar, hex, ↓reduceIte, hgr.csSup_eq]
      · refine ⟨P.b P.hi, Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hgt2) fun t (ht : g P.hi < t) => ?_⟩
        change graphScalar P Z (1 * x', t) = P.b P.hi; rw [one_mul]
        have hmem : P.hi ∈ {y | y ∈ P.E ∧ y + Z (x', y) ≤ t} :=
          ⟨by rw [hE_eq]; exact Or.inr ⟨hP.lo_lt_hi.le, le_rfl⟩, ht.le⟩
        have hex : ∃ y ∈ P.E, y + Z (x', y) ≤ t := ⟨P.hi, hmem⟩
        have hgr : IsGreatest {y | y ∈ P.E ∧ y + Z (x', y) ≤ t} P.hi :=
          ⟨hmem, fun y hy => (abs_le.1 hy.1.2).2⟩
        simp only [graphScalar, hex, ↓reduceIte, hgr.csSup_eq]
    rcases hconst with ⟨c₀, hloc⟩
    have hda1 : HasDerivAt (fun t => physScalar P 1 Z (x', t)) (fderiv ℝ (physScalar P 1 Z) (x', Y') (0, 1)) Y' :=
      (hθ_cd.differentiable (by simp) (x', Y')).hasFDerivAt.comp_hasDerivAt Y'
        ((hasDerivAt_const Y' x').prodMk (hasDerivAt_id Y'))
    have h0 : fderiv ℝ (physScalar P 1 Z) (x', Y') (0, 1) = 0 :=
      (hda1.congr_of_eventuallyEq hloc.symm).unique (hasDerivAt_const Y' c₀)
    dsimp only [F]; rw [h0, neg_zero, mul_zero]
  -- Split `∫ Y', F (x', Y')` into `I₁` and `I₂` (since the complement is null ∪ {F = 0})
  have hF_ae : (fun Y' => F (x', Y')) =ᵐ[volume] (I₁ ∪ I₂).indicator (fun Y' => F (x', Y')) := by
    have hne : ∀ᵐ Y' : ℝ ∂volume, Y' ≠ g (-P.hi) ∧ Y' ≠ g (-P.lo) ∧ Y' ≠ g P.lo ∧ Y' ≠ g P.hi := by
      have h1 : ∀ c : ℝ, ∀ᵐ Y' : ℝ ∂volume, Y' ≠ c := fun c => by rw [ae_iff]; simp
      exact (h1 _).and ((h1 _).and ((h1 _).and (h1 _)))
    filter_upwards [hne] with Y' ⟨h1, h2, h3, h4⟩
    by_cases hmem : Y' ∈ I₁ ∪ I₂
    · rw [Set.indicator_of_mem hmem]
    · rw [Set.indicator_of_notMem hmem]
      apply hF_zero_out
      have hnot1 : ¬ (g (-P.hi) < Y' ∧ Y' < g (-P.lo)) := fun h => hmem (Or.inl h)
      have hnot2 : ¬ (g P.lo < Y' ∧ Y' < g P.hi) := fun h => hmem (Or.inr h)
      rcases lt_or_gt_of_ne h1 with hlt | hgt
      · exact Or.inl hlt
      · rcases lt_or_gt_of_ne h2 with hlt2 | hgt2
        · exact absurd ⟨hgt, hlt2⟩ hnot1
        · rcases lt_or_gt_of_ne h3 with hlt3 | hgt3
          · exact Or.inr (Or.inl ⟨hgt2, hlt3⟩)
          · rcases lt_or_gt_of_ne h4 with hlt4 | hgt4
            · exact absurd ⟨hgt3, hlt4⟩ hnot2
            · exact Or.inr (Or.inr hgt4)
  have hdisj_I : Disjoint I₁ I₂ := by
    rw [Set.disjoint_iff]; intro Y' ⟨h1, h2⟩; linarith [h1.2, h2.1, hg_gap]
  have hdisj_E : Disjoint (Ioo (-P.hi) (-P.lo)) (Ioo P.lo P.hi) := by
    rw [Set.disjoint_iff]; intro y ⟨h1, h2⟩; linarith [h1.2, h2.1, hP.lo_pos]
  -- Apply 1D change of variables on `Ioo (-hi) (-lo)` and `Ioo lo hi`
  have hcov1 : ∫ Y' in I₁, F (x', Y') =
      ∫ y' in Ioo (-P.hi) (-P.lo), Gcut ϱ d (a.1 - x', a.2 - y' + Z a - Z (x', y')) * P.p y' := by
    rw [← hIm1, MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
      (fun y hy => (hg_deriv_open y (Or.inl hy)).1.hasDerivWithinAt)
      (hg_strict_neg.injOn.mono Ioo_subset_Icc_self)]
    refine setIntegral_congr_fun measurableSet_Ioo fun y hy => ?_
    have hpos := (hg_deriv_open y (Or.inl hy)).2
    rw [smul_eq_mul, abs_of_pos (by linarith)]
    dsimp only [F]
    have hpair : (a.1, a.2 + Z a) - (x', g y) = (a.1 - x', a.2 - y + Z a - Z (x', y)) :=
      Prod.ext (by simp) (by simp only [Prod.snd_sub, g]; ring)
    rw [hpair]
    calc (1 + deriv (fun t => Z (x', t)) y) *
          (Gcut ϱ d (a.1 - x', a.2 - y + Z a - Z (x', y)) * -(fderiv ℝ (physScalar P 1 Z) (x', g y) (0, 1)))
        = Gcut ϱ d (a.1 - x', a.2 - y + Z a - Z (x', y)) *
            (-(fderiv ℝ (physScalar P 1 Z) (x', g y) (0, 1)) * (1 + deriv (fun t => Z (x', t)) y)) := by ring
      _ = Gcut ϱ d (a.1 - x', a.2 - y + Z a - Z (x', y)) * P.p y := by rw [hchain_band y (Or.inl hy)]
  have hcov2 : ∫ Y' in I₂, F (x', Y') =
      ∫ y' in Ioo P.lo P.hi, Gcut ϱ d (a.1 - x', a.2 - y' + Z a - Z (x', y')) * P.p y' := by
    rw [← hIm2, MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
      (fun y hy => (hg_deriv_open y (Or.inr hy)).1.hasDerivWithinAt)
      (hg_strict_pos.injOn.mono Ioo_subset_Icc_self)]
    refine setIntegral_congr_fun measurableSet_Ioo fun y hy => ?_
    have hpos := (hg_deriv_open y (Or.inr hy)).2
    rw [smul_eq_mul, abs_of_pos (by linarith)]
    dsimp only [F]
    have hpair : (a.1, a.2 + Z a) - (x', g y) = (a.1 - x', a.2 - y + Z a - Z (x', y)) :=
      Prod.ext (by simp) (by simp only [Prod.snd_sub, g]; ring)
    rw [hpair]
    calc (1 + deriv (fun t => Z (x', t)) y) *
          (Gcut ϱ d (a.1 - x', a.2 - y + Z a - Z (x', y)) * -(fderiv ℝ (physScalar P 1 Z) (x', g y) (0, 1)))
        = Gcut ϱ d (a.1 - x', a.2 - y + Z a - Z (x', y)) *
            (-(fderiv ℝ (physScalar P 1 Z) (x', g y) (0, 1)) * (1 + deriv (fun t => Z (x', t)) y)) := by ring
      _ = Gcut ϱ d (a.1 - x', a.2 - y + Z a - Z (x', y)) * P.p y := by rw [hchain_band y (Or.inr hy)]
  -- Since `x' ≠ a.1`, `|Gcut (a.1 - x', ·)| ≤ (2π)⁻¹ |a.1 - x'|⁻¹`, so all integrands are bounded & integrable on bounded intervals!
  have hax_pos : 0 < |a.1 - x'| := abs_pos.2 (sub_ne_zero.2 hne_x.symm)
  have hG_bd : ∀ v : ℝ, Gcut ϱ d (a.1 - x', v) ≤ (2 * π)⁻¹ * |a.1 - x'|⁻¹ := fun v => by
    dsimp only [Gcut]
    have h1 : ϱ.toFun ((a.1 - x') / d) ≤ 1 := (ϱ.range _).2
    have h2 : ϱ.toFun (v / d) ≤ 1 := (ϱ.range _).2
    have h01 : 0 ≤ ϱ.toFun ((a.1 - x') / d) := (ϱ.range _).1
    have h02 : 0 ≤ ϱ.toFun (v / d) := (ϱ.range _).1
    have hrad : |a.1 - x'| ≤ √((a.1 - x') ^ 2 + v ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg v])
    have hinv : (√((a.1 - x') ^ 2 + v ^ 2))⁻¹ ≤ |a.1 - x'|⁻¹ := inv_anti₀ hax_pos hrad
    have hmul1 : ϱ.toFun ((a.1 - x') / d) * ϱ.toFun (v / d) ≤ 1 := by nlinarith
    calc ϱ.toFun ((a.1 - x') / d) * ϱ.toFun (v / d) / (2 * π * √((a.1 - x') ^ 2 + v ^ 2))
        = (2 * π)⁻¹ * (ϱ.toFun ((a.1 - x') / d) * ϱ.toFun (v / d)) * (√((a.1 - x') ^ 2 + v ^ 2))⁻¹ := by ring
      _ ≤ (2 * π)⁻¹ * 1 * |a.1 - x'|⁻¹ := by
          gcongr
      _ = (2 * π)⁻¹ * |a.1 - x'|⁻¹ := by ring
  have hF_meas_y : AEStronglyMeasurable (fun Y' => F (x', Y')) volume := by
    have hG_m : Measurable (fun Y' : ℝ => Gcut ϱ d (a.1 - x', a.2 + Z a - Y')) :=
      (NearPot.Gcut_measurable ϱ d).comp (measurable_const.prodMk (measurable_const.sub measurable_id))
    have hθ_c : Continuous (fun Y' : ℝ => -(fderiv ℝ (physScalar P 1 Z) (x', Y') (0, 1))) :=
      ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).continuous.comp
        ((hθ_cd.continuous_fderiv (by simp)).comp (continuous_const.prodMk continuous_id))).neg
    exact hG_m.aestronglyMeasurable.mul hθ_c.aestronglyMeasurable
  have hF_bdd_y : ∀ Y' : ℝ, ‖F (x', Y')‖ ≤ (2 * π)⁻¹ * |a.1 - x'|⁻¹ * M := fun Y' => by
    rw [Real.norm_eq_abs]; dsimp only [F]; rw [abs_mul, abs_of_nonneg (NearPot.Gcut_nonneg ϱ d _), abs_neg]
    have hle : |fderiv ℝ (physScalar P 1 Z) (x', Y') (0, 1)| ≤ M := by
      calc |fderiv ℝ (physScalar P 1 Z) (x', Y') (0, 1)|
          = ‖fderiv ℝ (physScalar P 1 Z) (x', Y') (0, 1)‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖fderiv ℝ (physScalar P 1 Z) (x', Y')‖ * ‖((0 : ℝ), (1 : ℝ))‖ :=
            (fderiv ℝ (physScalar P 1 Z) (x', Y')).le_opNorm _
        _ ≤ M * 1 := by
            have h01 : ‖((0 : ℝ), (1 : ℝ))‖ = 1 := by simp [Prod.norm_def]
            rw [h01]; exact mul_le_mul_of_nonneg_right (hθ'_bd (x', Y')) zero_le_one
        _ = M := mul_one M
    exact mul_le_mul (hG_bd _) hle (abs_nonneg _) (by positivity)
  have hInt_I1 : IntegrableOn (fun Y' => F (x', Y')) I₁ volume := by
    have hfin : volume I₁ < ⊤ := measure_Ioo_lt_top
    have : IsFiniteMeasure (volume.restrict I₁) := ⟨by rw [Measure.restrict_apply_univ]; exact hfin⟩
    exact (integrable_const ((2 * π)⁻¹ * |a.1 - x'|⁻¹ * M)).mono' hF_meas_y.restrict
      (Eventually.of_forall hF_bdd_y)
  have hInt_I2 : IntegrableOn (fun Y' => F (x', Y')) I₂ volume := by
    have hfin : volume I₂ < ⊤ := measure_Ioo_lt_top
    have : IsFiniteMeasure (volume.restrict I₂) := ⟨by rw [Measure.restrict_apply_univ]; exact hfin⟩
    exact (integrable_const ((2 * π)⁻¹ * |a.1 - x'|⁻¹ * M)).mono' hF_meas_y.restrict
      (Eventually.of_forall hF_bdd_y)
  have hp_cont : Continuous P.p := by
    have : P.p = fun y => -deriv P.b y := funext fun y => by rw [hP.b_deriv]; ring
    rw [this]; exact (hP.b_smooth.continuous_deriv (by simp)).neg
  obtain ⟨Mp, hMp⟩ := (isCompact_Icc (a := -P.hi) (b := P.hi)).exists_bound_of_continuousOn hp_cont.continuousOn
  have hRHS_int : ∀ s : Set ℝ, MeasurableSet s → s ⊆ P.E → volume s < ⊤ →
      IntegrableOn (fun y' => Gcut ϱ d (a.1 - x', a.2 - y' + Z a - Z (x', y')) * P.p y') s volume := by
    intro s hs hsub hfin
    have : IsFiniteMeasure (volume.restrict s) := ⟨by rw [Measure.restrict_apply_univ]; exact hfin⟩
    have hZ_c : ContinuousOn (fun y' => Z (x', y')) s :=
      (hZ_cd.continuousOn.comp (continuousOn_const.prodMk continuousOn_id) fun y' hy' => ⟨trivial, hsub hy'⟩)
    have hG_m : AEStronglyMeasurable (fun y' => Gcut ϱ d (a.1 - x', a.2 - y' + Z a - Z (x', y'))) (volume.restrict s) :=
      ((NearPot.Gcut_measurable ϱ d).comp_aemeasurable
        (aestronglyMeasurable_const.prodMk
          ((((continuousOn_const.sub continuousOn_id).add continuousOn_const).sub hZ_c).aestronglyMeasurable hs)).aemeasurable).aestronglyMeasurable
    refine (integrable_const ((2 * π)⁻¹ * |a.1 - x'|⁻¹ * max Mp 0)).mono'
      (hG_m.mul hp_cont.aestronglyMeasurable.restrict) ?_
    filter_upwards [ae_restrict_mem hs] with y' hy'
    have hyIcc : y' ∈ Icc (-P.hi) P.hi := abs_le.1 (hsub hy').2
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (NearPot.Gcut_nonneg ϱ d _)]
    exact mul_le_mul (hG_bd _) ((hMp y' hyIcc).trans (le_max_left _ _)) (abs_nonneg _) (by positivity)
  have hE_ae : (Ioo (-P.hi) (-P.lo) ∪ Ioo P.lo P.hi : Set ℝ) =ᵐ[volume] P.E := by
    rw [hE_eq]
    exact Filter.EventuallyEqSet.union Ioo_ae_eq_Icc Ioo_ae_eq_Icc
  calc ∫ Y', F (x', Y')
      = ∫ Y', (I₁ ∪ I₂).indicator (fun Y' => F (x', Y')) Y' := integral_congr_ae hF_ae
    _ = ∫ Y' in I₁ ∪ I₂, F (x', Y') := integral_indicator (measurableSet_Ioo.union measurableSet_Ioo)
    _ = (∫ Y' in I₁, F (x', Y')) + (∫ Y' in I₂, F (x', Y')) :=
        setIntegral_union hdisj_I measurableSet_Ioo hInt_I1 hInt_I2
    _ = (∫ y' in Ioo (-P.hi) (-P.lo), Gcut ϱ d (a.1 - x', a.2 - y' + Z a - Z (x', y')) * P.p y') +
        (∫ y' in Ioo P.lo P.hi, Gcut ϱ d (a.1 - x', a.2 - y' + Z a - Z (x', y')) * P.p y') := by
        rw [hcov1, hcov2]
    _ = ∫ y' in Ioo (-P.hi) (-P.lo) ∪ Ioo P.lo P.hi,
          Gcut ϱ d (a.1 - x', a.2 - y' + Z a - Z (x', y')) * P.p y' :=
        (setIntegral_union hdisj_E measurableSet_Ioo
          (hRHS_int _ measurableSet_Ioo (by rw [hE_eq]; exact Ioo_subset_Icc_self.trans subset_union_left) measure_Ioo_lt_top)
          (hRHS_int _ measurableSet_Ioo (by rw [hE_eq]; exact Ioo_subset_Icc_self.trans subset_union_right) measure_Ioo_lt_top)).symm
    _ = ∫ y' in P.E, Gcut ϱ d (a.1 - x', a.2 - y' + Z a - Z (x', y')) * P.p y' :=
        setIntegral_congr_set hE_ae

/-! ### 5. `CmLe` calculus helpers and `±1` frequency-shift decomposition of `graphVel`, `cSmOp`, `mMultOp` -/

lemma perX_pure_harm (N : ℕ) (a b : ℝ → ℝ) :
    PerX (N : ℝ) (fun p : ℝ × ℝ => a p.2 * cos p.1 + b p.2 * sin p.1) := fun q => by
  dsimp only
  have harg : q.1 + 2 * π * (N : ℝ) = q.1 + (N : ℝ) * (2 * π) := by ring
  rw [harg, Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi]

lemma cmLe_congr {P : Profile} {m : ℕ} {f g : ℝ × ℝ → ℝ} {C : ℝ}
    (hfg : ∀ q ∈ (univ : Set ℝ) ×ˢ P.E, f q = g q) (hg : CmLe P m g C) :
    CmLe P m f C := by
  refine ⟨hg.1.congr hfg, fun i hi q hq => ?_⟩
  rw [iteratedFDerivWithin_congr hfg hq i]
  exact hg.2 i hi q hq

lemma cmLe_of_global {P : Profile} (hP : P.IsStrip) {m : ℕ} {f g : ℝ × ℝ → ℝ} {C : ℝ}
    (hfg : ∀ q ∈ (univ : Set ℝ) ×ˢ P.E, f q = g q)
    (hg_cd : ContDiff ℝ (m : ℕ) g)
    (hg_bd : ∀ i ≤ m, ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ i g q‖ ≤ C) :
    CmLe P m f C := by
  refine ⟨hg_cd.contDiffOn.congr hfg, fun i hi q hq => ?_⟩
  rw [iteratedFDerivWithin_congr hfg hq i,
    iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_univ_prod_E hP)
      ((hg_cd.of_le (Nat.cast_le.2 hi)).contDiffAt) hq]
  exact hg_bd i hi q

lemma cmLe_mono {P : Profile} {m : ℕ} {f : ℝ × ℝ → ℝ} {C₁ C₂ : ℝ}
    (hf : CmLe P m f C₁) (hC : C₁ ≤ C₂) : CmLe P m f C₂ :=
  ⟨hf.1, fun i hi q hq => (hf.2 i hi q hq).trans hC⟩

lemma cmLe_of_le {P : Profile} {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) {f : ℝ × ℝ → ℝ} {C : ℝ}
    (hf : CmLe P m₂ f C) : CmLe P m₁ f C :=
  ⟨hf.1.of_le (Nat.cast_le.2 hm), fun i hi q hq => hf.2 i (hi.trans hm) q hq⟩

lemma cmLe_add {P : Profile} (hP : P.IsStrip) {m : ℕ} {f g : ℝ × ℝ → ℝ} {C₁ C₂ : ℝ}
    (hf : CmLe P m f C₁) (hg : CmLe P m g C₂) :
    CmLe P m (fun q => f q + g q) (C₁ + C₂) := by
  refine ⟨hf.1.add hg.1, fun i hi q hq => ?_⟩
  change ‖iteratedFDerivWithin ℝ i (f + g) (univ ×ˢ P.E) q‖ ≤ C₁ + C₂
  rw [iteratedFDerivWithin_add_apply (hf.1.of_le (Nat.cast_le.2 hi) q hq)
    (hg.1.of_le (Nat.cast_le.2 hi) q hq) (uniqueDiffOn_univ_prod_E hP) hq]
  exact (norm_add_le _ _).trans (add_le_add (hf.2 i hi q hq) (hg.2 i hi q hq))

lemma cmLe_neg {P : Profile} (hP : P.IsStrip) {m : ℕ} {f : ℝ × ℝ → ℝ} {C : ℝ}
    (hf : CmLe P m f C) : CmLe P m (fun q => -f q) C := by
  refine ⟨hf.1.neg, fun i hi q hq => ?_⟩
  change ‖iteratedFDerivWithin ℝ i (-f) (univ ×ˢ P.E) q‖ ≤ C
  rw [iteratedFDerivWithin_neg_apply (uniqueDiffOn_univ_prod_E hP) hq, norm_neg]
  exact hf.2 i hi q hq

lemma cmLe_sub {P : Profile} (hP : P.IsStrip) {m : ℕ} {f g : ℝ × ℝ → ℝ} {C₁ C₂ : ℝ}
    (hf : CmLe P m f C₁) (hg : CmLe P m g C₂) :
    CmLe P m (fun q => f q - g q) (C₁ + C₂) := by
  have heq : (fun q => f q - g q) = fun q => f q + (-g q) := funext fun q => sub_eq_add_neg _ _
  rw [heq]; exact cmLe_add hP hf (cmLe_neg hP hg)

lemma cmLe_const_mul {P : Profile} (hP : P.IsStrip) {m : ℕ} (c : ℝ) {f : ℝ × ℝ → ℝ} {C : ℝ}
    (hf : CmLe P m f C) : CmLe P m (fun q => c * f q) (|c| * C) := by
  refine ⟨contDiffOn_const.mul hf.1, fun i hi q hq => ?_⟩
  change ‖iteratedFDerivWithin ℝ i (c • f) (univ ×ˢ P.E) q‖ ≤ |c| * C
  rw [iteratedFDerivWithin_const_smul_apply (hf.1.of_le (Nat.cast_le.2 hi) q hq)
    (uniqueDiffOn_univ_prod_E hP) hq, norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hf.2 i hi q hq) (abs_nonneg c)

/-- Horizontal rescaling `q ↦ (c * q.1, q.2)` on global `C^m` functions. -/
lemma contDiff_scaleX_global {m : ℕ} {c : ℝ} (hc : 0 < c) {f : ℝ × ℝ → ℝ} {B : ℝ}
    (hB : 0 ≤ B) (hf_cd : ContDiff ℝ (m : ℕ) f)
    (hf_bd : ∀ i ≤ m, ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ i f q‖ ≤ B) :
    ContDiff ℝ (m : ℕ) (fun q : ℝ × ℝ => f (c * q.1, q.2)) ∧
    ∀ i ≤ m, ∀ q : ℝ × ℝ,
      ‖iteratedFDeriv ℝ i (fun w : ℝ × ℝ => f (c * w.1, w.2)) q‖ ≤ (max 1 c) ^ m * B := by
  let L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    (c • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hL_apply : ∀ w : ℝ × ℝ, L w = (c * w.1, w.2) := fun w => by simp [L]
  have hL_norm : ‖L‖ ≤ max 1 c := ContinuousLinearMap.opNorm_le_bound L (le_trans zero_le_one (le_max_left 1 c)) fun w => by
    rw [hL_apply, Prod.norm_def, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos hc]
    refine max_le ?_ ?_
    · calc c * |w.1| ≤ max 1 c * |w.1| := mul_le_mul_of_nonneg_right (le_max_right 1 c) (abs_nonneg _)
        _ ≤ max 1 c * max |w.1| |w.2| := mul_le_mul_of_nonneg_left (le_max_left _ _) (le_trans zero_le_one (le_max_left 1 c))
    · calc |w.2| = 1 * |w.2| := (one_mul _).symm
        _ ≤ max 1 c * |w.2| := mul_le_mul_of_nonneg_right (le_max_left 1 c) (abs_nonneg _)
        _ ≤ max 1 c * max |w.1| |w.2| := mul_le_mul_of_nonneg_left (le_max_right _ _) (le_trans zero_le_one (le_max_left 1 c))
  have hfun : (fun w : ℝ × ℝ => f (c * w.1, w.2)) = f ∘ L := funext fun w => by simp [hL_apply]
  rw [hfun]
  refine ⟨hf_cd.comp L.contDiff, fun i hi q => ?_⟩
  rw [L.iteratedFDeriv_comp_right hf_cd q (Nat.cast_le.2 hi)]
  calc ‖(iteratedFDeriv ℝ i f (L q)).compContinuousLinearMap (fun _ : Fin i => L)‖
      ≤ ‖iteratedFDeriv ℝ i f (L q)‖ * ∏ _ : Fin i, ‖L‖ :=
        ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
    _ = ‖iteratedFDeriv ℝ i f (L q)‖ * ‖L‖ ^ i := by simp
    _ ≤ B * (max 1 c) ^ i := mul_le_mul (hf_bd i hi (L q)) (pow_le_pow_left₀ (norm_nonneg L) hL_norm i)
        (by positivity) hB
    _ ≤ B * (max 1 c) ^ m := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (le_max_left 1 c) hi) hB
    _ = (max 1 c) ^ m * B := mul_comm _ _

/-- Horizontal rescaling on `CmLe P m` via `StripExt.stripExtOp`. -/
lemma cmLe_scaleX {P : Profile} (hP : P.IsStrip) (m : ℕ) :
    ∃ C_sc : ℝ, 0 < C_sc ∧
      ∀ {c : ℝ}, 0 < c → ∀ {f : ℝ × ℝ → ℝ} {B : ℝ}, 0 ≤ B → CmLe P m f B →
        CmLe P m (fun q : ℝ × ℝ => f (c * q.1, q.2)) (C_sc * (max 1 c) ^ m * B) := by
  obtain ⟨C_ext, hC_ext_pos, hExt⟩ := StripExt.stripExtOp_contDiff_and_bound hP.lo_pos hP.lo_lt_hi m
  refine ⟨C_ext, hC_ext_pos, fun {c} hc {f} {B} hB hf => ?_⟩
  have hE : P.E = Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi := profile_E_eq_union hP
  have hf_cd : ContDiffOn ℝ (m : ℕ) f (univ ×ˢ (Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi)) := by
    rw [← hE]; exact hf.1
  have hf_bd : ∀ i ≤ m, ∀ q ∈ (univ : Set ℝ) ×ˢ (Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi),
      ‖iteratedFDerivWithin ℝ i f (univ ×ˢ (Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi)) q‖ ≤ B := by
    rw [← hE]; exact hf.2
  obtain ⟨hfe_cd, hfe_bd⟩ := hExt f B hB hf_cd hf_bd
  obtain ⟨hgs_cd, hgs_bd⟩ := contDiff_scaleX_global hc (mul_nonneg hC_ext_pos.le hB) hfe_cd hfe_bd
  refine cmLe_of_global hP (g := fun q => StripExt.stripExtOp P.lo P.hi hP.lo_pos hP.lo_lt_hi m f (c * q.1, q.2))
    (fun q hq => (StripExt.stripExtOp_eq_of_mem hP.lo_pos hP.lo_lt_hi m f (q := (c * q.1, q.2)) (by rw [← hE]; exact hq.2)).symm)
    hgs_cd (fun i hi q => ?_)
  exact (hgs_bd i hi q).trans (le_of_eq (by ring))

/-- `CmLe P (m + 1)` controls `CmLe P m` of the horizontal derivative `dxFn f`. -/
lemma cmLe_dxFn {P : Profile} (hP : P.IsStrip) (m : ℕ) :
    ∃ C_dx : ℝ, 0 < C_dx ∧
      ∀ {f : ℝ × ℝ → ℝ} {B : ℝ}, 0 ≤ B → CmLe P (m + 1) f B →
        CmLe P m (dxFn f) (C_dx * B) := by
  obtain ⟨C_ext, hC_ext_pos, hExt⟩ := StripExt.stripExtOp_contDiff_and_bound hP.lo_pos hP.lo_lt_hi (m + 1)
  refine ⟨C_ext, hC_ext_pos, fun {f} {B} hB hf => ?_⟩
  have hE : P.E = Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi := profile_E_eq_union hP
  have hf_cd : ContDiffOn ℝ (m + 1 : ℕ) f (univ ×ˢ (Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi)) := by
    rw [← hE]; exact hf.1
  have hf_bd : ∀ i ≤ m + 1, ∀ q ∈ (univ : Set ℝ) ×ˢ (Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi),
      ‖iteratedFDerivWithin ℝ i f (univ ×ˢ (Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi)) q‖ ≤ B := by
    rw [← hE]; exact hf.2
  obtain ⟨hfe_cd, hfe_bd⟩ := hExt f B hB hf_cd hf_bd
  let fe : ℝ × ℝ → ℝ := StripExt.stripExtOp P.lo P.hi hP.lo_pos hP.lo_lt_hi (m + 1) f
  let ev1 : ((ℝ × ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))
  let g : ℝ × ℝ → ℝ := fun q => ev1 (fderiv ℝ fe q)
  have hfe_fderiv_cd : ContDiff ℝ (m : ℕ) (fderiv ℝ fe) := by
    have h1 := hfe_cd.fderiv_right (m := (m : ℕ)) (by exact_mod_cast le_rfl)
    exact h1
  have hg_cd : ContDiff ℝ (m : ℕ) g := ev1.contDiff.comp hfe_fderiv_cd
  have hg_eq : ∀ q ∈ (univ : Set ℝ) ×ˢ P.E, dxFn f q = g q := by
    intro q hq
    have hfun : (fun x => f (x, q.2)) = fun x => fe (x, q.2) := funext fun x =>
      (StripExt.stripExtOp_eq_of_mem hP.lo_pos hP.lo_lt_hi (m + 1) f (q := (x, q.2)) (by rw [← hE]; exact hq.2)).symm
    dsimp only [dxFn, g, ev1]
    rw [hfun]
    have hda : HasDerivAt (fun x => fe (x, q.2)) (fderiv ℝ fe q (1, 0)) q.1 := by
      have hfd := (hfe_cd.differentiable (by simp) q).hasFDerivAt
      have hγ : HasDerivAt (fun x : ℝ => (x, q.2)) ((1 : ℝ), (0 : ℝ)) q.1 :=
        (hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2)
      simpa [Function.comp_def] using hfd.comp_hasDerivAt q.1 hγ
    exact hda.deriv
  have hev1_norm : ‖ev1‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound ev1 zero_le_one fun L => by
    have h10 : ‖((1 : ℝ), (0 : ℝ))‖ = 1 := by simp [Prod.norm_def]
    simpa [ev1, h10] using L.le_opNorm ((1 : ℝ), (0 : ℝ))
  refine cmLe_of_global hP hg_eq hg_cd fun i hi q => ?_
  change ‖iteratedFDeriv ℝ i (ev1 ∘ fderiv ℝ fe) q‖ ≤ C_ext * B
  rw [ev1.iteratedFDeriv_comp_left ((hfe_fderiv_cd.of_le (Nat.cast_le.2 hi)).contDiffAt) le_rfl]
  calc ‖ev1.compContinuousMultilinearMap (iteratedFDeriv ℝ i (fderiv ℝ fe) q)‖
      ≤ ‖ev1‖ * ‖iteratedFDeriv ℝ i (fderiv ℝ fe) q‖ := ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _
    _ ≤ 1 * ‖iteratedFDeriv ℝ i (fderiv ℝ fe) q‖ := mul_le_mul_of_nonneg_right hev1_norm (norm_nonneg _)
    _ = ‖iteratedFDeriv ℝ (i + 1) fe q‖ := by rw [one_mul, norm_iteratedFDeriv_fderiv]
    _ ≤ C_ext * B := hfe_bd (i + 1) (by omega) q

/-- Composition of a globally `C^k` function `g` with `(x, y) ↦ (x, y + Z(x, y))` obeys `CmLe P k`. -/
lemma cmLe_comp_graph {P : Profile} (hP : P.IsStrip) (k : ℕ) :
    ∃ C_cmp : ℝ, 0 < C_cmp ∧
      ∀ {g : ℝ × ℝ → ℝ} {Bg : ℝ}, 0 ≤ Bg →
        ContDiff ℝ (k : ℕ) g → (∀ i ≤ k, ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ i g q‖ ≤ Bg) →
        ∀ {Z : ℝ × ℝ → ℝ}, CmLe P k Z 1 →
          CmLe P k (fun q : ℝ × ℝ => g (q.1, q.2 + Z q)) (C_cmp * Bg) := by
  obtain ⟨C_ext, hC_ext_pos, hExt⟩ := StripExt.stripExtOp_contDiff_and_bound hP.lo_pos hP.lo_lt_hi k
  let Mψ : ℝ := max 1 (1 + C_ext)
  have hMψ_ge1 : 1 ≤ Mψ := le_max_left _ _
  let C_cmp : ℝ := max 1 ((k.factorial : ℝ) * Mψ ^ k)
  refine ⟨C_cmp, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun {g} {Bg} hBg hg_cd hg_bd {Z} hZ => ?_⟩
  have hE : P.E = Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi := profile_E_eq_union hP
  have hZ_cd : ContDiffOn ℝ (k : ℕ) Z (univ ×ˢ (Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi)) := by
    rw [← hE]; exact hZ.1
  have hZ_bd : ∀ i ≤ k, ∀ q ∈ (univ : Set ℝ) ×ˢ (Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi),
      ‖iteratedFDerivWithin ℝ i Z (univ ×ˢ (Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi)) q‖ ≤ 1 := by
    rw [← hE]; exact hZ.2
  obtain ⟨hZe_cd, hZe_bd⟩ := hExt Z 1 zero_le_one hZ_cd hZ_bd
  let Ze : ℝ × ℝ → ℝ := StripExt.stripExtOp P.lo P.hi hP.lo_pos hP.lo_lt_hi k Z
  let ψ : ℝ × ℝ → ℝ × ℝ := fun q => (q.1, q.2 + Ze q)
  have hψ_cd : ContDiff ℝ (k : ℕ) ψ := contDiff_fst.prodMk (contDiff_snd.add hZe_cd)
  have hψ_deriv_bd : ∀ j : ℕ, 1 ≤ j → j ≤ k → ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ j ψ q‖ ≤ Mψ := by
    intro j hj1 hjk q
    let inrL : ℝ →L[ℝ] ℝ × ℝ := ContinuousLinearMap.inr ℝ ℝ ℝ
    have hψ_eq : ψ = id + (inrL ∘ Ze) := by funext w; ext <;> simp [ψ, inrL]
    rw [hψ_eq, iteratedFDeriv_add_apply (contDiff_id.contDiffAt)
      ((inrL.contDiff.comp (hZe_cd.of_le (Nat.cast_le.2 hjk))).contDiffAt)]
    have hinr_norm : ‖inrL‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound inrL zero_le_one fun t => by
      simp [inrL, Prod.norm_def]
    have hZe_part : ‖iteratedFDeriv ℝ j (inrL ∘ Ze) q‖ ≤ C_ext := by
      rw [inrL.iteratedFDeriv_comp_left ((hZe_cd.of_le (Nat.cast_le.2 hjk)).contDiffAt) le_rfl]
      calc ‖inrL.compContinuousMultilinearMap (iteratedFDeriv ℝ j Ze q)‖
          ≤ ‖inrL‖ * ‖iteratedFDeriv ℝ j Ze q‖ := ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _
        _ ≤ 1 * (C_ext * 1) := mul_le_mul hinr_norm (hZe_bd j hjk q) (norm_nonneg _) zero_le_one
        _ = C_ext := by ring
    have hid_part : ‖iteratedFDeriv ℝ j (id : ℝ × ℝ → ℝ × ℝ) q‖ ≤ 1 := by
      cases j with
      | zero => omega
      | succ j' =>
        cases j' with
        | zero =>
          rw [norm_iteratedFDeriv_one, fderiv_id]
          exact ContinuousLinearMap.norm_id_le
        | succ j'' =>
          have h0 : iteratedFDeriv ℝ (j'' + 2) (id : ℝ × ℝ → ℝ × ℝ) q = 0 := by
            rw [iteratedFDeriv_succ_eq_comp_right]
            have hfd : fderiv ℝ (id : ℝ × ℝ → ℝ × ℝ) = fun _ => ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
              funext _; exact fderiv_id
            simp only [Function.comp_def, hfd]
            have hc := congrFun (iteratedFDeriv_const_of_ne (𝕜 := ℝ) (Nat.succ_ne_zero j'')
              (ContinuousLinearMap.id ℝ (ℝ × ℝ))) q
            simp [hc]
          rw [h0, norm_zero]; exact zero_le_one
    exact (norm_add_le _ _).trans ((add_le_add hid_part hZe_part).trans (le_max_right _ _))
  refine cmLe_of_global hP (g := g ∘ ψ) (fun q hq => by
    simp only [Function.comp_def, ψ, Ze, StripExt.stripExtOp_eq_of_mem hP.lo_pos hP.lo_lt_hi k Z (q := q) (by rw [← hE]; exact hq.2)]) (hg_cd.comp hψ_cd) fun i hi q => ?_
  have hle := norm_iteratedFDeriv_comp_le (𝕜 := ℝ) (n := i) (N := (k : ℕ))
    hg_cd hψ_cd (Nat.cast_le.2 hi) q
    (fun l hl => hg_bd l (hl.trans hi) (ψ q))
    (fun l hl1 hli => (hψ_deriv_bd l hl1 (hli.trans hi) q).trans (le_self_pow₀ hMψ_ge1 (by omega)))
  have hfac : (i.factorial : ℝ) ≤ (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_le hi
  have hpow : Mψ ^ i ≤ Mψ ^ k := pow_le_pow_right₀ hMψ_ge1 hi
  calc ‖iteratedFDeriv ℝ i (g ∘ ψ) q‖
      ≤ (i.factorial : ℝ) * Bg * Mψ ^ i := hle
    _ ≤ (k.factorial : ℝ) * Bg * Mψ ^ k := mul_le_mul (mul_le_mul_of_nonneg_right hfac hBg) hpow (by positivity) (by positivity)
    _ = ((k.factorial : ℝ) * Mψ ^ k) * Bg := by ring
    _ ≤ C_cmp * Bg := mul_le_mul_of_nonneg_right (le_max_right _ _) hBg

/-- `graphVel` depends only on the values of `Z` on `univ ×ˢ P.E`. -/
lemma graphVel_congr_E (ϱ : GevreyBump) (k : Option ℝ) (P : Profile) (lam : ℝ)
    {Z Z' : ℝ × ℝ → ℝ} (hZ : ∀ q : ℝ × ℝ, q.2 ∈ P.E → Z q = Z' q)
    {q : ℝ × ℝ} (hq : q.2 ∈ P.E) :
    graphVel ϱ k P lam Z q = graphVel ϱ k P lam Z' q := by
  have hphys : physScalar P lam Z = physScalar P lam Z' := by
    funext w; dsimp only [physScalar, graphScalar]
    have hset : {y | y ∈ P.E ∧ y + Z (lam * w.1, y) ≤ w.2} =
        {y | y ∈ P.E ∧ y + Z' (lam * w.1, y) ≤ w.2} := by
      ext y; simp only [Set.mem_ofPred_eq]
      exact and_congr_right fun hy => by rw [hZ (lam * w.1, y) hy]
    have hex : (∃ y ∈ P.E, y + Z (lam * w.1, y) ≤ w.2) ↔ (∃ y ∈ P.E, y + Z' (lam * w.1, y) ≤ w.2) :=
      exists_congr fun y => and_congr_right fun hy => by rw [hZ (lam * w.1, y) hy]
    simp only [hset, hex]
  dsimp only [graphVel]; rw [hphys, hZ q hq]

lemma graphAZ_congr_E (ϱ : GevreyBump) (k : Option ℝ) (P : Profile) (lam Bhat : ℝ)
    (Φ : ℝ → ℝ × ℝ → ℝ × ℝ) {Z Z' : ℝ × ℝ → ℝ} (s : ℝ)
    (hZ : ∀ q : ℝ × ℝ, q.2 ∈ P.E → Z q = Z' q) {q : ℝ × ℝ} (hq : q.2 ∈ P.E) :
    graphAZ ϱ k P lam Bhat (Φ s) Z q = graphAZ ϱ k P lam Bhat (Φ s) Z' q := by
  dsimp only [graphAZ, graphA]
  have hv := graphVel_congr_E ϱ k P lam hZ hq
  dsimp only [graphVel] at hv
  rw [hv, hZ q hq]

/-- Auxiliary `A1` strip integral bound for `w u = ϱ (u / d)` (`d > 0`, `R = max 1 (2 * hi)`). -/
lemma bump_strip_A1_bound (ϱ : GevreyBump) {hi : ℝ} (_hhi : 0 < hi) (d : ℝ) :
    let R : ℝ := max 1 (2 * hi)
    let S : Set (ℝ × ℝ) := (univ : Set ℝ) ×ˢ Icc (-(2 * hi)) (2 * hi)
    ∀ n : ℕ,
      IntegrableOn (fun z : ℝ × ℝ => |ϱ.toFun (z.1 / d)| * (rad z)⁻¹ ^ (n + 2) * (min 1 (rad z)) ^ (n + 1)) S volume ∧
      ∫ z in S, |ϱ.toFun (z.1 / d)| * (rad z)⁻¹ ^ (n + 2) * (min 1 (rad z)) ^ (n + 1) ≤ 8 * R + 16 := by
  intro R S n
  have hR1 : 1 ≤ R := le_max_left _ _
  have hRhi : 2 * hi ≤ R := le_max_right _ _
  obtain ⟨henv_int, henv_le⟩ := integrable_strip_env hR1
  let env : ℝ × ℝ → ℝ := fun z => if rad z ≤ 1 then (rad z)⁻¹ else if |z.1| ≤ 1 then 1 else (|z.1| ^ 2)⁻¹
  have hS_sub : S ⊆ (univ : Set ℝ) ×ˢ Icc (-R) R :=
    prod_mono Subset.rfl (Icc_subset_Icc (by linarith) hRhi)
  have henv_S : IntegrableOn env S volume := henv_int.mono_set hS_sub
  have hS_meas : MeasurableSet S := MeasurableSet.univ.prod measurableSet_Icc
  have hne0 : ∀ᵐ z : ℝ × ℝ ∂(volume.restrict S), z ≠ (0, 0) :=
    ae_restrict_of_ae (by rw [ae_iff]; simp)
  have hdom : ∀ᵐ z : ℝ × ℝ ∂(volume.restrict S),
      ‖|ϱ.toFun (z.1 / d)| * (rad z)⁻¹ ^ (n + 2) * (min 1 (rad z)) ^ (n + 1)‖ ≤ env z := by
    filter_upwards [hne0] with z hne
    have hrad_pos : 0 < rad z := Real.sqrt_pos.2 (by
      rcases not_and_or.1 (fun h => hne (Prod.ext h.1 h.2)) with hx | hy
      · positivity
      · positivity)
    have hmin_nn : 0 ≤ min 1 (rad z) := le_min zero_le_one hrad_pos.le
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hϱ : |ϱ.toFun (z.1 / d)| ≤ 1 := by
      rw [abs_of_nonneg (ϱ.range _).1]; exact (ϱ.range _).2
    have hpow : (rad z)⁻¹ ^ (n + 2) * (min 1 (rad z)) ^ (n + 1) ≤ env z := by
      dsimp only [env]
      by_cases hr : rad z ≤ 1
      · simp only [hr, ↓reduceIte, min_eq_right hr]
        have h1 : (rad z)⁻¹ ^ (n + 2) * (rad z) ^ (n + 1) = (rad z)⁻¹ := by
          rw [pow_succ, mul_comm _ (rad z)⁻¹, mul_assoc, ← mul_pow, inv_mul_cancel₀ hrad_pos.ne', one_pow, mul_one]
        exact le_of_eq h1
      · simp only [hr, ↓reduceIte, min_eq_left (le_of_not_ge hr), one_pow, mul_one]
        have hr1 : 1 ≤ rad z := le_of_not_ge hr
        have hinv_le1 : (rad z)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hr1
        have hpow_le2 : (rad z)⁻¹ ^ (n + 2) ≤ (rad z)⁻¹ ^ 2 :=
          pow_le_pow_of_le_one (by positivity) hinv_le1 (by omega)
        by_cases hx : |z.1| ≤ 1
        · simp only [hx, ↓reduceIte]
          exact hpow_le2.trans (by nlinarith [hinv_le1, inv_nonneg.2 hrad_pos.le])
        · simp only [hx, ↓reduceIte]
          have hx_pos : 0 < |z.1| := lt_of_lt_of_le zero_lt_one (le_of_not_ge hx)
          have hxr : |z.1| ≤ rad z := by
            rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg z.2])
          calc (rad z)⁻¹ ^ (n + 2) ≤ (rad z)⁻¹ ^ 2 := hpow_le2
            _ ≤ (|z.1|⁻¹) ^ 2 := pow_le_pow_left₀ (by positivity) (inv_anti₀ hx_pos hxr) 2
            _ = (|z.1| ^ 2)⁻¹ := by rw [inv_pow]
    calc |ϱ.toFun (z.1 / d)| * (rad z)⁻¹ ^ (n + 2) * (min 1 (rad z)) ^ (n + 1)
        ≤ 1 * ((rad z)⁻¹ ^ (n + 2) * (min 1 (rad z)) ^ (n + 1)) := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_right hϱ (by positivity)
      _ ≤ env z := by rwa [one_mul]
  have hmeas : AEStronglyMeasurable
      (fun z : ℝ × ℝ => |ϱ.toFun (z.1 / d)| * (rad z)⁻¹ ^ (n + 2) * (min 1 (rad z)) ^ (n + 1))
      (volume.restrict S) := by
    have hcont_rad : Continuous rad := (continuous_fst.pow 2 |>.add (continuous_snd.pow 2)).sqrt
    have h1 : Continuous (fun z : ℝ × ℝ => |ϱ.toFun (z.1 / d)|) :=
      ((ϱ.smooth.continuous.comp (continuous_fst.div_const d))).abs
    have h2 : Measurable (fun z : ℝ × ℝ => (rad z)⁻¹ ^ (n + 2)) :=
      (hcont_rad.measurable.inv).pow_const _
    have h3 : Continuous (fun z : ℝ × ℝ => (min 1 (rad z)) ^ (n + 1)) :=
      (continuous_const.min hcont_rad).pow _
    exact ((h1.aestronglyMeasurable.mul h2.aestronglyMeasurable).mul h3.aestronglyMeasurable).restrict
  have hint : IntegrableOn
      (fun z : ℝ × ℝ => |ϱ.toFun (z.1 / d)| * (rad z)⁻¹ ^ (n + 2) * (min 1 (rad z)) ^ (n + 1)) S volume :=
    henv_S.mono' hmeas hdom
  refine ⟨hint, ?_⟩
  have hle1 : ∫ z in S, |ϱ.toFun (z.1 / d)| * (rad z)⁻¹ ^ (n + 2) * (min 1 (rad z)) ^ (n + 1) ≤
      ∫ z in S, env z := by
    refine integral_mono_ae hint henv_S ?_
    filter_upwards [hdom] with z hz
    exact (le_abs_self _).trans (by rwa [← Real.norm_eq_abs])
  have henv_nn : ∀ z : ℝ × ℝ, 0 ≤ env z := fun z => by
    dsimp only [env]
    split_ifs
    · exact inv_nonneg.2 (Real.sqrt_nonneg _)
    · exact zero_le_one
    · positivity
  have hle2 : ∫ z in S, env z ≤ ∫ z in (univ : Set ℝ) ×ˢ Icc (-R) R, env z :=
    setIntegral_mono_set henv_int (Eventually.of_forall henv_nn) (ae_of_all _ fun _ h => hS_sub h)
  exact (hle1.trans hle2).trans henv_le

/-- Public `GraphOK` from small `CmLe P m Z δ` (`m ≥ 1`, `δ ≤ lo/2`, `δ ≤ 1/2`). -/
lemma graphOK_of_cmLe_small {P : Profile} (hP : P.IsStrip) {m : ℕ} (hm : 1 ≤ m)
    {Z : ℝ × ℝ → ℝ} {δ : ℝ} (hZ : CmLe P m Z δ) (hδ_lo : δ ≤ P.lo / 2) (hδ_half : δ ≤ 1 / 2) :
    GraphOK P Z := by
  have hE : P.E = Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi := profile_E_eq_union hP
  refine ⟨fun x y hy => ?_, fun x y hy y' hy' hprod => ?_⟩
  · have h0 := hZ.2 0 (Nat.zero_le m) (x, y) ⟨trivial, hy⟩
    rw [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs] at h0
    exact h0.trans hδ_lo
  · have hlip : ∀ (α β : ℝ), Icc α β ⊆ P.E → ∀ y₁ ∈ Icc α β, ∀ y₂ ∈ Icc α β,
        |Z (x, y₁) - Z (x, y₂)| ≤ δ * |y₁ - y₂| := by
      intro α β hsub y₁ hy₁ y₂ hy₂
      have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun t => Z (x, t))
        (f' := fun t => fderivWithin ℝ Z (univ ×ˢ P.E) (x, t) (0, 1))
        (s := Icc α β) (C := δ)
        (fun t ht => by
          have hfd := ((hZ.1.of_le (Nat.cast_le.2 hm)).differentiableOn
            one_ne_zero (x, t) ⟨trivial, hsub ht⟩).hasFDerivWithinAt
          have hγ : HasDerivWithinAt (fun s : ℝ => (x, s)) ((0 : ℝ), (1 : ℝ)) (Icc α β) t :=
            (hasDerivWithinAt_const t _ x).prodMk (hasDerivWithinAt_id t _)
          exact hfd.comp_hasDerivWithinAt t hγ fun s hs => ⟨trivial, hsub hs⟩)
        (fun t ht => by
          have h1 := hZ.2 1 hm (x, t) ⟨trivial, hsub ht⟩
          rw [norm_iteratedFDerivWithin_one (f := Z) (uniqueDiffOn_univ_prod_E hP (x, t) ⟨trivial, hsub ht⟩)] at h1
          have h01 : ‖((0 : ℝ), (1 : ℝ))‖ = 1 := by simp [Prod.norm_def]
          exact ((fderivWithin ℝ Z (univ ×ˢ P.E) (x, t)).le_opNorm _).trans (by rw [h01, mul_one]; exact h1))
        (convex_Icc α β) hy₂ hy₁
      simpa [Real.norm_eq_abs] using hmv
    rw [hE] at hy hy'
    rcases hy with hn | hp <;> rcases hy' with hn' | hp'
    · exact (hlip (-P.hi) (-P.lo) (by rw [hE]; exact subset_union_left)
        y hn y' hn').trans (by nlinarith [abs_nonneg (y - y')])
    · have : y * y' < 0 := mul_neg_of_neg_of_pos (by linarith [hn.2, hP.lo_pos]) (by linarith [hp'.1, hP.lo_pos])
      linarith
    · have : y * y' < 0 := mul_neg_of_pos_of_neg (by linarith [hp.1, hP.lo_pos]) (by linarith [hn'.2, hP.lo_pos])
      linarith
    · exact (hlip P.lo P.hi (by rw [hE]; exact subset_union_right)
        y hp y' hp').trans (by nlinarith [abs_nonneg (y - y')])

/-- Integrability of the `n = 0` Legendre velocity integrand on `ℝ × [-2 hi, 2 hi]`. -/
lemma integrableOn_vel1_zero (ϱ : GevreyBump) {P : Profile} (hP : P.IsStrip) (d : ℝ)
    {Z : ℝ × ℝ → ℝ} {δ : ℝ} (hδ : 0 ≤ δ) (hZ_cd : ContDiff ℝ (2 : ℕ) Z)
    (hZ_bd : ∀ i ≤ 2, ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ i Z q‖ ≤ δ) (q : ℝ × ℝ) :
    IntegrableOn (fun z : ℝ × ℝ =>
        ϱ.toFun (z.1 / d) * K1 1 z * P.p (q.2 - z.2) * (Z q - Z (q - z)))
      ((univ : Set ℝ) ×ˢ Icc (-(2 * P.hi)) (2 * P.hi)) volume := by
  have hhi_pos : 0 < P.hi := hP.lo_pos.trans hP.lo_lt_hi
  have hp_sm : ContDiff ℝ ∞ P.p := by
    have : P.p = fun y => -deriv P.b y := funext fun y => by rw [hP.b_deriv]; ring
    rw [this]; exact (contDiff_infty_iff_deriv.1 hP.b_smooth).2.neg
  have hp_zero : ∀ y, |y| ∉ Ioo P.lo P.hi → P.p y = 0 := fun y hy => by
    dsimp only [Profile.p]
    have hφ : P.φ y = 0 := by
      rcases le_total 0 y with h0 | h0
      · exact hP.φ_zero y h0 (by rwa [abs_of_nonneg h0] at hy)
      · rw [← hP.φ_even]; exact hP.φ_zero (-y) (by linarith) (by rwa [abs_of_nonpos h0] at hy)
    rw [hφ]; ring
  let S : Set (ℝ × ℝ) := (univ : Set ℝ) ×ˢ Icc (-(2 * P.hi)) (2 * P.hi)
  obtain ⟨y₀, _, hy₀⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.2 (show -P.hi ≤ P.hi by linarith)) hp_sm.continuous.abs.continuousOn
  let Mp : ℝ := max 1 |P.p y₀|
  have hp_le : ∀ t, |P.p t| ≤ Mp := fun t => by
    by_cases ht : |t| ∈ Ioo P.lo P.hi
    · exact (hy₀ (abs_le.1 ht.2.le)).trans (le_max_right _ _)
    · rw [hp_zero t ht, abs_zero]; exact le_trans zero_le_one (le_max_left _ _)
  have hK1_ae : AEStronglyMeasurable (K1 1) (volume.restrict S) := by
    have hopen : IsOpen ({(0 : ℝ × ℝ)}ᶜ : Set (ℝ × ℝ)) := isClosed_singleton.isOpen_compl
    have h1 := (continuousOn_K1 1).aestronglyMeasurable (μ := volume) hopen.measurableSet
    have hres : volume.restrict ({(0 : ℝ × ℝ)}ᶜ : Set (ℝ × ℝ)) = volume :=
      Measure.restrict_eq_self_of_ae_mem (by rw [ae_iff]; simp)
    rw [hres] at h1
    exact h1.restrict
  have hwd_m : Measurable (fun u : ℝ => ϱ.toFun (u / d)) :=
    (ϱ.smooth.continuous.comp (continuous_id.div_const d)).measurable
  have hmeas : AEStronglyMeasurable (fun z : ℝ × ℝ =>
      ϱ.toFun (z.1 / d) * K1 1 z * P.p (q.2 - z.2) * (Z q - Z (q - z))) (volume.restrict S) :=
    ((((hwd_m.comp measurable_fst).aestronglyMeasurable.mul hK1_ae).mul
      (hp_sm.continuous.comp (continuous_const.sub continuous_snd)).aestronglyMeasurable.restrict).mul
      (continuous_const.sub (hZ_cd.continuous.comp (continuous_const.sub continuous_id))).aestronglyMeasurable.restrict)
  have hne0 : ∀ᵐ z : ℝ × ℝ ∂(volume.restrict S), z ≠ (0, 0) :=
    ae_restrict_of_ae (by rw [ae_iff]; simp)
  have hA1_0 := (bump_strip_A1_bound ϱ hhi_pos d 0).1
  refine (hA1_0.const_mul (Mp * (2 * δ))).mono' hmeas ?_
  filter_upwards [hne0] with z hne
  have hdiff := norm_iteratedFDeriv_diff_le (m := 0) hδ hZ_cd hZ_bd z (j := 0) (Nat.zero_le 1) q
  rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at hdiff
  have hK1 := abs_K1_le 1 hne
  have hrad_nn : 0 ≤ rad z := Real.sqrt_nonneg _
  have hmin_nn : 0 ≤ min 1 (rad z) := le_min zero_le_one hrad_nn
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
  calc |ϱ.toFun (z.1 / d)| * |K1 1 z| * |P.p (q.2 - z.2)| * |Z q - Z (q - z)|
      ≤ |ϱ.toFun (z.1 / d)| * (rad z)⁻¹ ^ 2 * Mp * (2 * δ * min 1 (rad z)) := by
        gcongr; exact hp_le _
    _ = Mp * (2 * δ) * (|ϱ.toFun (z.1 / d)| * (rad z)⁻¹ ^ (0 + 2) * min 1 (rad z) ^ (0 + 1)) := by ring

/-- Scale-1 cut-off `±freq` harmonic shift decomposition of `(graphVel (some d) P 1 (Z₁ + Z₂) - graphVel (some d) P 1 0).1`,
uniform in `d ≥ 4 * (P.hi + 1)` and `N > 0`! -/
theorem vel_cut_fst_shift_decomp_scale1 (ϱ : GevreyBump) {P : Profile} (hP : P.IsStrip) (m : ℕ) :
    ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧ ε ≤ 1 ∧
      ∀ (N d freq : ℝ), 0 < N → 4 * (P.hi + 1) ≤ d → 0 < freq →
        ∀ (Z₁ Z₂ : ℝ × ℝ → ℝ) (a b : ℝ → ℝ) (δ₁ δ₂ : ℝ),
          (∀ p : ℝ × ℝ, Z₁ p = a p.2 * cos (freq * p.1) + b p.2 * sin (freq * p.1)) →
          PerX N Z₁ → CmLe P (m + 2) Z₁ δ₁ →
          PerX N Z₂ → CmLe P (m + 2) Z₂ δ₂ →
          0 ≤ δ₁ → 0 ≤ δ₂ → δ₁ + δ₂ ≤ ε →
          ∃ A B : ℝ → ℝ,
            let g_harm : ℝ × ℝ → ℝ := fun u => A u.2 * cos (freq * u.1) + B u.2 * sin (freq * u.1)
            let g_rem : ℝ × ℝ → ℝ := fun u =>
              (graphVel ϱ (some d) P 1 (fun q => Z₁ q + Z₂ q) u).1 -
              (graphVel ϱ (some d) P 1 (fun _ => 0) u).1 - g_harm u
            ContDiff ℝ (m + 1 : ℕ) g_harm ∧
            (∀ i ≤ m + 1, ∀ u : ℝ × ℝ, ‖iteratedFDeriv ℝ i g_harm u‖ ≤ C * δ₁) ∧
            CmLe P (m + 1) g_rem (C * (δ₁ ^ 2 + δ₂)) := by
  have hhi_pos : 0 < P.hi := hP.lo_pos.trans hP.lo_lt_hi
  have hp_sm : ContDiff ℝ ∞ P.p := by
    have : P.p = fun y => -deriv P.b y := funext fun y => by rw [hP.b_deriv]; ring
    rw [this]; exact (contDiff_infty_iff_deriv.1 hP.b_smooth).2.neg
  have hp_zero : ∀ y, |y| ∉ Ioo P.lo P.hi → P.p y = 0 := fun y hy => by
    dsimp only [Profile.p]
    have hφ : P.φ y = 0 := by
      rcases le_total 0 y with h0 | h0
      · exact hP.φ_zero y h0 (by rwa [abs_of_nonneg h0] at hy)
      · rw [← hP.φ_even]; exact hP.φ_zero (-y) (by linarith) (by rwa [abs_of_nonpos h0] at hy)
    rw [hφ]; ring
  obtain ⟨C_ext, hC_ext_pos, hExt⟩ := StripExt.stripExtOp_contDiff_and_bound hP.lo_pos hP.lo_lt_hi (m + 2)
  obtain ⟨C_tail, ε_tail, hC_tail_pos, hε_tail_pos, hε_tail_le, hTailGe1⟩ :=
    velTerm1_tail_ge1_contDiff_and_bound hP.lo_pos hP.lo_lt_hi hp_sm hp_zero m
  obtain ⟨C_ser, ε_ser, hC_ser_pos, hε_ser_pos, _hε_ser_le, hSer⟩ :=
    velCut_contDiff_and_bound ϱ hP.lo_pos hP.lo_lt_hi hp_sm hp_zero m
  let R : ℝ := max 1 (2 * P.hi)
  let A1 : ℝ := 8 * R + 16
  have hA1_pos : 0 < A1 := by dsimp only [A1, R]; positivity
  let ε : ℝ := min (min (min ε_tail ε_ser / C_ext) (min (P.lo / 2) (1 / 2))) 1
  have hε_pos : 0 < ε := by
    dsimp only [ε]
    exact lt_min (lt_min (div_pos (lt_min hε_tail_pos hε_ser_pos) hC_ext_pos)
      (lt_min (by linarith [hP.lo_pos]) (by norm_num))) zero_lt_one
  let C : ℝ := C_ser * C_ext + 3 * C_tail * A1 * C_ext ^ 2
  refine ⟨C, ε, by dsimp only [C]; positivity, hε_pos, min_le_right _ _, ?_⟩
  intro N d freq hN hd4 hfreq Z₁ Z₂ a b δ₁ δ₂ hZ₁_form hZ₁_per hZ₁_cm hZ₂_per hZ₂_cm hδ₁0 hδ₂0 hδ_sum
  have hd_pos : 0 < d := by linarith
  have hE : P.E = Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi := profile_E_eq_union hP
  let Z : ℝ × ℝ → ℝ := fun q => Z₁ q + Z₂ q
  have hZ_per : PerX N Z := fun q => by dsimp only [Z]; rw [hZ₁_per q, hZ₂_per q]
  have hZ_cm : CmLe P (m + 2) Z (δ₁ + δ₂) := cmLe_add hP hZ₁_cm hZ₂_cm
  let Z1e : ℝ × ℝ → ℝ := StripExt.stripExtOp P.lo P.hi hP.lo_pos hP.lo_lt_hi (m + 2) Z₁
  let Z2e : ℝ × ℝ → ℝ := StripExt.stripExtOp P.lo P.hi hP.lo_pos hP.lo_lt_hi (m + 2) Z₂
  let Ze : ℝ × ℝ → ℝ := StripExt.stripExtOp P.lo P.hi hP.lo_pos hP.lo_lt_hi (m + 2) Z
  have hZe_add : ∀ w, Ze w = Z1e w + Z2e w := StripExt.stripExtOp_add hP.lo_pos hP.lo_lt_hi (m + 2) Z₁ Z₂
  obtain ⟨hZ1e_cd, hZ1e_bd⟩ := hExt Z₁ δ₁ hδ₁0 (by rw [← hE]; exact hZ₁_cm.1) (by rw [← hE]; exact hZ₁_cm.2)
  obtain ⟨hZ2e_cd, hZ2e_bd⟩ := hExt Z₂ δ₂ hδ₂0 (by rw [← hE]; exact hZ₂_cm.1) (by rw [← hE]; exact hZ₂_cm.2)
  obtain ⟨hZe_cd, hZe_bd⟩ := hExt Z (δ₁ + δ₂) (by linarith) (by rw [← hE]; exact hZ_cm.1) (by rw [← hE]; exact hZ_cm.2)
  have hZe_eq : ∀ q : ℝ × ℝ, q.2 ∈ Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi → Ze q = Z q :=
    fun q hq => StripExt.stripExtOp_eq_of_mem hP.lo_pos hP.lo_lt_hi (m + 2) Z (q := q) hq
  let ae : ℝ → ℝ := fun y => StripExt.stripExtOp P.lo P.hi hP.lo_pos hP.lo_lt_hi (m + 2) (fun p => a p.2) (0, y)
  let be : ℝ → ℝ := fun y => StripExt.stripExtOp P.lo P.hi hP.lo_pos hP.lo_lt_hi (m + 2) (fun p => b p.2) (0, y)
  have hZ1e_harm : ∀ w : ℝ × ℝ, Z1e w = ae w.2 * cos (freq * w.1) + be w.2 * sin (freq * w.1) := fun w => by
    have hfun : Z₁ = fun p => a p.2 * cos (freq * p.1) + b p.2 * sin (freq * p.1) := funext hZ₁_form
    dsimp only [Z1e, ae, be]; rw [hfun]
    exact stripExtOp_pure_harm hP.lo_pos hP.lo_lt_hi (m + 2) freq a b w
  let wd : ℝ → ℝ := fun u => ϱ.toFun (u / d)
  have hwd_m : Measurable wd := (ϱ.smooth.continuous.comp (continuous_id.div_const d)).measurable
  have hA1_bd := bump_strip_A1_bound ϱ hhi_pos d
  have hδ_le_ext : C_ext * (δ₁ + δ₂) ≤ min ε_tail ε_ser := by
    have h1 : δ₁ + δ₂ ≤ min ε_tail ε_ser / C_ext :=
      hδ_sum.trans ((min_le_left _ _).trans (min_le_left _ _))
    exact (le_div_iff₀' hC_ext_pos).1 h1
  have hδ_tail : C_ext * (δ₁ + δ₂) ≤ ε_tail := hδ_le_ext.trans (min_le_left _ _)
  have hδ_ser : C_ext * (δ₁ + δ₂) ≤ ε_ser := hδ_le_ext.trans (min_le_right _ _)
  have hδ1_tail : C_ext * δ₁ ≤ ε_tail := (mul_le_mul_of_nonneg_left (by linarith) hC_ext_pos.le).trans hδ_tail
  have hδ2_tail : C_ext * δ₂ ≤ ε_tail := (mul_le_mul_of_nonneg_left (by linarith) hC_ext_pos.le).trans hδ_tail
  have hδ1_ser : C_ext * δ₁ ≤ ε_ser := (mul_le_mul_of_nonneg_left (by linarith) hC_ext_pos.le).trans hδ_ser
  have hδ2_ser : C_ext * δ₂ ≤ ε_ser := (mul_le_mul_of_nonneg_left (by linarith) hC_ext_pos.le).trans hδ_ser
  obtain ⟨hS1_cd, hS1_bd⟩ := (hSer d hd4 Z1e (C_ext * δ₁) (by positivity) hδ1_ser hZ1e_cd hZ1e_bd).1
  obtain ⟨hS2_cd, hS2_bd⟩ := (hSer d hd4 Z2e (C_ext * δ₂) (by positivity) hδ2_ser hZ2e_cd hZ2e_bd).1
  obtain ⟨hT1_cd, hT1_bd, hS1_sum⟩ := hTailGe1 wd A1 hA1_pos.le hwd_m
    (fun n => (hA1_bd n).2) (fun n => (hA1_bd n).1) Z1e (C_ext * δ₁) (by positivity) hδ1_tail hZ1e_cd hZ1e_bd
  obtain ⟨hT2_cd, hT2_bd, hS2_sum⟩ := hTailGe1 wd A1 hA1_pos.le hwd_m
    (fun n => (hA1_bd n).2) (fun n => (hA1_bd n).1) Z2e (C_ext * δ₂) (by positivity) hδ2_tail hZ2e_cd hZ2e_bd
  obtain ⟨hTZ_cd, hTZ_bd, hTZ_sum⟩ := hTailGe1 wd A1 hA1_pos.le hwd_m
    (fun n => (hA1_bd n).2) (fun n => (hA1_bd n).1) Ze (C_ext * (δ₁ + δ₂)) (by positivity) hδ_tail hZe_cd hZe_bd
  -- Pure `±freq` harmonic property of `H1 := velTerm1 P.hi wd P.p Z1e 0`
  have hInt_harm : ∀ y : ℝ,
      IntegrableOn (fun z : ℝ × ℝ =>
        wd z.1 * K1 1 z * P.p (y - z.2) * (ae y - ae (y - z.2) * cos (freq * z.1) + be (y - z.2) * sin (freq * z.1)))
        ((univ : Set ℝ) ×ˢ Icc (-(2 * P.hi)) (2 * P.hi)) volume ∧
      IntegrableOn (fun z : ℝ × ℝ =>
        wd z.1 * K1 1 z * P.p (y - z.2) * (be y - be (y - z.2) * cos (freq * z.1) - ae (y - z.2) * sin (freq * z.1)))
        ((univ : Set ℝ) ×ˢ Icc (-(2 * P.hi)) (2 * P.hi)) volume := fun y => by
    have hI := fun q => integrableOn_vel1_zero ϱ hP d (by positivity) (Z := Z1e)
      (hZ1e_cd.of_le (by exact_mod_cast (show 2 ≤ m + 2 by omega)))
      (fun i hi a => hZ1e_bd i (by omega) a) q
    constructor
    · refine (hI (0, y)).congr (Eventually.of_forall fun z => ?_)
      dsimp only [wd]
      rw [hZ1e_harm (0, y), hZ1e_harm ((0, y) - z)]
      simp only [Prod.fst_sub, Prod.snd_sub, zero_sub, mul_zero, mul_neg, Real.cos_zero, Real.sin_zero,
        Real.cos_neg, Real.sin_neg]
      ring
    · refine (hI (π / (2 * freq), y)).congr (Eventually.of_forall fun z => ?_)
      dsimp only [wd]
      rw [hZ1e_harm (π / (2 * freq), y), hZ1e_harm ((π / (2 * freq), y) - z)]
      simp only [Prod.fst_sub, Prod.snd_sub]
      have h1 : freq * (π / (2 * freq)) = π / 2 := by field_simp
      have h2 : freq * (π / (2 * freq) - z.1) = π / 2 - freq * z.1 := by field_simp
      rw [h1, h2, Real.cos_pi_div_two, Real.sin_pi_div_two, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub]
      ring
  obtain ⟨A, B, hAB⟩ := velTerm1_zero_pure_harm (fun y => (hInt_harm y).1) (fun y => (hInt_harm y).2)
  let H1 : ℝ × ℝ → ℝ := velTerm1 P.hi wd P.p Z1e 0
  let H2 : ℝ × ℝ → ℝ := velTerm1 P.hi wd P.p Z2e 0
  have hH1_eq_AB : ∀ u : ℝ × ℝ, H1 u = A u.2 * cos (freq * u.1) + B u.2 * sin (freq * u.1) := fun u => by
    dsimp only [H1]; rw [show Z1e = fun r => ae r.2 * cos (freq * r.1) + be r.2 * sin (freq * r.1) from funext hZ1e_harm]
    exact hAB u
  have hH1_fn : H1 = (fun x => ∑' n, velTerm1 P.hi wd P.p Z1e n x) -
      (fun x => ∑' n, velTerm1 P.hi wd P.p Z1e (n + 1) x) := funext fun u => by
    have hsp := (hS1_sum u).tsum_eq_zero_add; dsimp only [H1, Pi.sub_apply]; linarith
  have hH2_fn : H2 = (fun x => ∑' n, velTerm1 P.hi wd P.p Z2e n x) -
      (fun x => ∑' n, velTerm1 P.hi wd P.p Z2e (n + 1) x) := funext fun u => by
    have hsp := (hS2_sum u).tsum_eq_zero_add; dsimp only [H2, Pi.sub_apply]; linarith
  have hH1_cd : ContDiff ℝ (m + 1 : ℕ) H1 := by rw [hH1_fn]; exact hS1_cd.sub hT1_cd
  have hH2_cd : ContDiff ℝ (m + 1 : ℕ) H2 := by rw [hH2_fn]; exact hS2_cd.sub hT2_cd
  have hδ1_le1 : δ₁ ≤ 1 := by linarith [hδ_sum.trans (min_le_right _ _)]
  have hδ2_le1 : δ₂ ≤ 1 := by linarith [hδ_sum.trans (min_le_right _ _)]
  have hδ1_sq : δ₁ ^ 2 ≤ δ₁ := by
    calc δ₁ ^ 2 = δ₁ * δ₁ := sq δ₁
      _ ≤ 1 * δ₁ := mul_le_mul_of_nonneg_right hδ1_le1 hδ₁0
      _ = δ₁ := one_mul _
  have hδ2_sq : δ₂ ^ 2 ≤ δ₂ := by
    calc δ₂ ^ 2 = δ₂ * δ₂ := sq δ₂
      _ ≤ 1 * δ₂ := mul_le_mul_of_nonneg_right hδ2_le1 hδ₂0
      _ = δ₂ := one_mul _
  have hH1_bd : ∀ i ≤ m + 1, ∀ u : ℝ × ℝ, ‖iteratedFDeriv ℝ i H1 u‖ ≤ C * δ₁ := fun i hi u => by
    rw [hH1_fn, iteratedFDeriv_sub_apply ((hS1_cd.of_le (Nat.cast_le.2 hi)).contDiffAt)
      ((hT1_cd.of_le (Nat.cast_le.2 hi)).contDiffAt)]
    have h1 := hS1_bd i hi u
    have h2 := hT1_bd i hi u
    have hnn : 0 ≤ C_tail * A1 * C_ext ^ 2 := by positivity
    calc ‖_ - _‖ ≤ C_ser * (C_ext * δ₁) + C_tail * A1 * (C_ext * δ₁) ^ 2 :=
          (norm_sub_le _ _).trans (add_le_add h1 h2)
      _ = C_ser * C_ext * δ₁ + (C_tail * A1 * C_ext ^ 2) * δ₁ ^ 2 := by ring
      _ ≤ C_ser * C_ext * δ₁ + (C_tail * A1 * C_ext ^ 2) * δ₁ := by gcongr
      _ ≤ C * δ₁ := by dsimp only [C]; nlinarith
  have hH2_bd : ∀ i ≤ m + 1, ∀ u : ℝ × ℝ,
      ‖iteratedFDeriv ℝ i H2 u‖ ≤ (C_ser * C_ext + C_tail * A1 * C_ext ^ 2) * δ₂ := fun i hi u => by
    rw [hH2_fn, iteratedFDeriv_sub_apply ((hS2_cd.of_le (Nat.cast_le.2 hi)).contDiffAt)
      ((hT2_cd.of_le (Nat.cast_le.2 hi)).contDiffAt)]
    have h1 := hS2_bd i hi u
    have h2 := hT2_bd i hi u
    have hnn : 0 ≤ C_tail * A1 * C_ext ^ 2 := by positivity
    calc ‖_ - _‖ ≤ C_ser * (C_ext * δ₂) + C_tail * A1 * (C_ext * δ₂) ^ 2 :=
          (norm_sub_le _ _).trans (add_le_add h1 h2)
      _ = C_ser * C_ext * δ₂ + (C_tail * A1 * C_ext ^ 2) * δ₂ ^ 2 := by ring
      _ ≤ C_ser * C_ext * δ₂ + (C_tail * A1 * C_ext ^ 2) * δ₂ := by gcongr
      _ = (C_ser * C_ext + C_tail * A1 * C_ext ^ 2) * δ₂ := by ring
  have hlin0 : ∀ u : ℝ × ℝ, velTerm1 P.hi wd P.p Ze 0 u = H1 u + H2 u := fun u => by
    have hI1 := integrableOn_vel1_zero ϱ hP d (by positivity)
      (hZ1e_cd.of_le (by exact_mod_cast (show 2 ≤ m + 2 by omega))) (fun i hi a => hZ1e_bd i (by omega) a) u
    have hI2 := integrableOn_vel1_zero ϱ hP d (by positivity)
      (hZ2e_cd.of_le (by exact_mod_cast (show 2 ≤ m + 2 by omega))) (fun i hi a => hZ2e_bd i (by omega) a) u
    dsimp only [H1, H2, velTerm1, wd]
    have hpt : (fun z : ℝ × ℝ => ϱ.toFun (z.1 / d) * K1 (0 + 1) z * P.p (u.2 - z.2) * (Ze u - Ze (u - z)) ^ (0 + 1)) =
        fun z => ϱ.toFun (z.1 / d) * K1 1 z * P.p (u.2 - z.2) * (Z1e u - Z1e (u - z)) +
          ϱ.toFun (z.1 / d) * K1 1 z * P.p (u.2 - z.2) * (Z2e u - Z2e (u - z)) := by
      funext z; simp only [zero_add, pow_one, hZe_add]; ring
    have hpt1 : (fun z : ℝ × ℝ => ϱ.toFun (z.1 / d) * K1 (0 + 1) z * P.p (u.2 - z.2) * (Z1e u - Z1e (u - z)) ^ (0 + 1)) =
        fun z => ϱ.toFun (z.1 / d) * K1 1 z * P.p (u.2 - z.2) * (Z1e u - Z1e (u - z)) := by
      funext z; simp only [zero_add, pow_one]
    have hpt2 : (fun z : ℝ × ℝ => ϱ.toFun (z.1 / d) * K1 (0 + 1) z * P.p (u.2 - z.2) * (Z2e u - Z2e (u - z)) ^ (0 + 1)) =
        fun z => ϱ.toFun (z.1 / d) * K1 1 z * P.p (u.2 - z.2) * (Z2e u - Z2e (u - z)) := by
      funext z; simp only [zero_add, pow_one]
    rw [hpt, hpt1, hpt2, integral_add hI1 hI2]; ring
  have hZ_ok : GraphOK P Z := graphOK_of_cmLe_small hP (by omega) hZ_cm
    (hδ_sum.trans (((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_left _ _)))
    (hδ_sum.trans (((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_right _ _)))
  have h0_ok : GraphOK P (fun _ => 0) :=
    ⟨fun _ _ _ => by simp; linarith [hP.lo_pos], fun _ _ _ _ _ _ => by simp; positivity⟩
  have hcut_eq : ∀ u : ℝ × ℝ, u.2 ∈ P.E →
      (graphVel ϱ (some d) P 1 Z u).1 - (graphVel ϱ (some d) P 1 (fun _ => 0) u).1 =
        H1 u + (H2 u + ∑' n, velTerm1 P.hi wd P.p Ze (n + 1) u) := fun u hu => by
    rw [graphVel_cut_fst_eq_Tcut hP hd_pos hN hZ_per (hZ_cm.1.of_le (by exact_mod_cast (show 1 ≤ m + 2 by omega))) hZ_ok u,
      graphVel_cut_fst_eq_Tcut hP hd_pos hN (fun _ => rfl) contDiffOn_const h0_ok u]
    dsimp only [Tcut]; simp only [div_one]
    have hZe_T : ∀ x', ∫ y' in P.E, Gcut ϱ d (u.1 - x', u.2 - y' + Z u - Z (x', y')) * P.p y' =
        ∫ y' in (Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi),
          Gcut ϱ d (u.1 - x', u.2 - y' + Ze u - Ze (x', y')) * P.p y' := fun x' => by
      rw [hE]
      refine setIntegral_congr_fun (measurableSet_Icc.union measurableSet_Icc) fun y' hy' => ?_
      rw [hZe_eq u (by rw [← hE]; exact hu), hZe_eq (x', y') hy']
    have h0_T : ∀ x', ∫ y' in P.E, Gcut ϱ d (u.1 - x', u.2 - y' + (0 : ℝ) - 0) * P.p y' =
        ∫ y' in (Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi), Gcut ϱ d (u.1 - x', u.2 - y') * P.p y' := fun x' => by
      rw [hE]; simp only [add_zero, sub_zero]
    simp_rw [hZe_T, h0_T]
    have htsum := Tcut_p_sub_zero_eq_tsum ϱ hP.lo_pos hP.lo_lt_hi hp_sm hp_zero hd4
      (by positivity : 0 ≤ C_ext * (δ₁ + δ₂)) (hδ_tail.trans hε_tail_le)
      (hZe_cd.of_le (by exact_mod_cast (show 2 ≤ m + 2 by omega)))
      (fun i hi q => hZe_bd i (by omega) q) hu.2
    rw [htsum, (hTZ_sum u).tsum_eq_zero_add, hlin0 u]
    ring
  have hR_cd : ContDiff ℝ (m + 1 : ℕ) (H2 + fun x => ∑' n, velTerm1 P.hi wd P.p Ze (n + 1) x) :=
    hH2_cd.add hTZ_cd
  have hR_bd : ∀ i ≤ m + 1, ∀ u : ℝ × ℝ,
      ‖iteratedFDeriv ℝ i (H2 + fun x => ∑' n, velTerm1 P.hi wd P.p Ze (n + 1) x) u‖ ≤ C * (δ₁ ^ 2 + δ₂) := by
    intro i hi u
    rw [iteratedFDeriv_add_apply ((hH2_cd.of_le (Nat.cast_le.2 hi)).contDiffAt)
      ((hTZ_cd.of_le (Nat.cast_le.2 hi)).contDiffAt)]
    have h1 := hH2_bd i hi u
    have h2 := hTZ_bd i hi u
    have hsq : (δ₁ + δ₂) ^ 2 ≤ 2 * (δ₁ ^ 2 + δ₂) := by
      have : (δ₁ + δ₂) ^ 2 ≤ 2 * (δ₁ ^ 2 + δ₂ ^ 2) := by have := sq_nonneg (δ₁ - δ₂); linarith
      linarith
    have hnn : 0 ≤ C_tail * A1 * C_ext ^ 2 := by positivity
    calc ‖_ + _‖ ≤ (C_ser * C_ext + C_tail * A1 * C_ext ^ 2) * δ₂ + C_tail * A1 * (C_ext * (δ₁ + δ₂)) ^ 2 :=
          (norm_add_le _ _).trans (add_le_add h1 h2)
      _ = (C_ser * C_ext + C_tail * A1 * C_ext ^ 2) * δ₂ + (C_tail * A1 * C_ext ^ 2) * (δ₁ + δ₂) ^ 2 := by ring
      _ ≤ (C_ser * C_ext + C_tail * A1 * C_ext ^ 2) * δ₂ + (C_tail * A1 * C_ext ^ 2) * (2 * (δ₁ ^ 2 + δ₂)) := by gcongr
      _ ≤ C * (δ₁ ^ 2 + δ₂) := by
          have hnn1 : 0 ≤ C_ser * C_ext * δ₁ ^ 2 := by positivity
          have hnn2 : 0 ≤ C_tail * A1 * C_ext ^ 2 * δ₁ ^ 2 := by positivity
          dsimp only [C]; linarith
  refine ⟨A, B, ?_, ?_, ?_⟩
  · rw [show (fun u : ℝ × ℝ => A u.2 * cos (freq * u.1) + B u.2 * sin (freq * u.1)) = H1 from
      (funext hH1_eq_AB).symm]
    exact hH1_cd
  · intro i hi u
    rw [show (fun x : ℝ × ℝ => A x.2 * cos (freq * x.1) + B x.2 * sin (freq * x.1)) = H1 from
      (funext hH1_eq_AB).symm]
    exact hH1_bd i hi u
  · refine cmLe_of_global hP (g := H2 + fun x => ∑' n, velTerm1 P.hi wd P.p Ze (n + 1) x)
      (fun u hu => ?_) hR_cd hR_bd
    have hc := hcut_eq u hu.2
    rw [hH1_eq_AB] at hc
    dsimp only [Pi.add_apply]; linarith

/-- **First-order `±1` horizontal frequency-shift decomposition of `(graphVel Z - graphVel 0).1`**
for `Z = Z₁ + Z₂` with `Z₁` a pure `±1` harmonic (`‖Z₁‖_{C^{m+2}} ≤ δ₁`), `PerX N Z₂` (`‖Z₂‖_{C^{m+2}} ≤ δ₂`),
uniform in `N ≥ N₀`, `lam ∈ [1/2, 2]`, and both `k = some d` (`d ≥ d₀`) and `k = none`! -/
theorem vel_cut_fst_shift_decomp (ϱ : GevreyBump) {P : Profile} (hP : P.IsStrip)
    (m : ℕ) (hm : 7 ≤ m) (N₀ : ℝ) (hN₀ : 0 < N₀) :
    ∃ C ε d₀ : ℝ, 0 < C ∧ 0 < ε ∧ 4 * (P.hi + 1) ≤ d₀ ∧
      ∀ (N : ℕ) (k : Option ℝ) (lam : ℝ), 1 ≤ N → N₀ ≤ (N : ℝ) → KindOK d₀ k →
        (1 / 2 ≤ lam ∧ lam ≤ 2) →
        ∀ (Z₁ Z₂ : ℝ × ℝ → ℝ) (a b : ℝ → ℝ) (δ₁ δ₂ : ℝ),
          (∀ p : ℝ × ℝ, Z₁ p = a p.2 * cos p.1 + b p.2 * sin p.1) →
          CmLe P (m + 2) Z₁ δ₁ → PerX (N : ℝ) Z₂ → CmLe P (m + 2) Z₂ δ₂ →
          0 ≤ δ₁ → 0 ≤ δ₂ → δ₁ + δ₂ ≤ ε →
          ∃ A B : ℝ → ℝ,
            let g_harm : ℝ × ℝ → ℝ := fun p => A p.2 * cos p.1 + B p.2 * sin p.1
            let g_rem : ℝ × ℝ → ℝ := fun p =>
              (graphVel ϱ k P lam (fun q => Z₁ q + Z₂ q) p).1 -
              (graphVel ϱ k P lam (fun _ => 0) p).1 - g_harm p
            CmLe P (m + 1) g_harm (C * δ₁) ∧ CmLe P (m + 1) g_rem (C * (δ₁ ^ 2 + δ₂)) := by
  obtain ⟨C1, ε1, hC1_pos, hε1_pos, _hε1_le, hScale1⟩ := vel_cut_fst_shift_decomp_scale1 ϱ hP m
  obtain ⟨C_sc, hC_sc_pos, hSc⟩ := cmLe_scaleX hP (m + 2)
  obtain ⟨C_sc1, hC_sc1_pos, hSc1⟩ := cmLe_scaleX hP (m + 1)
  obtain ⟨C_cf, ε_cf, d_cf, hε_cf_pos, hCF⟩ := kernel_cut_vs_full ϱ P hP m hm (N₀ / 2) (by positivity)
  let K_sc : ℝ := C_sc * (2 : ℝ) ^ (m + 2)
  have hK_sc_pos : 0 < K_sc := by dsimp only [K_sc]; positivity
  let K_back : ℝ := (2 : ℝ) ^ (m + 1)
  let ε : ℝ := min (min ε1 ε_cf / K_sc) 1
  have hε_pos : 0 < ε := lt_min (div_pos (lt_min hε1_pos hε_cf_pos) hK_sc_pos) zero_lt_one
  let d₀ : ℝ := max d_cf (4 * (P.hi + 1))
  have hd₀_ge : 4 * (P.hi + 1) ≤ d₀ := le_max_right _ _
  have hd₀_pos : 0 < d₀ := lt_of_lt_of_le (by linarith [hP.lo_pos, hP.lo_lt_hi]) hd₀_ge
  let C_h : ℝ := K_back * C1 * K_sc
  let C_r : ℝ := C_sc1 * K_back * (C1 * max K_sc (K_sc ^ 2) + 2 * max C_cf 0 * K_sc)
  let C : ℝ := max 1 (max C_h C_r)
  refine ⟨C, ε, d₀, lt_of_lt_of_le zero_lt_one (le_max_left _ _), hε_pos, hd₀_ge, ?_⟩
  intro N k lam hN1 hN0 hk ⟨hlam_lo, hlam_hi⟩ Z₁ Z₂ a b δ₁ δ₂ hZ₁_form hZ₁_cm hZ₂_per hZ₂_cm hδ₁0 hδ₂0 hδ_sum
  have hlam_pos : 0 < lam := by linarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (by omega)
  let Z1s : ℝ × ℝ → ℝ := fun w => Z₁ (lam * w.1, w.2)
  let Z2s : ℝ × ℝ → ℝ := fun w => Z₂ (lam * w.1, w.2)
  let Zs : ℝ × ℝ → ℝ := fun w => Z1s w + Z2s w
  have hmax_lam : max 1 lam ≤ 2 := max_le (by norm_num) hlam_hi
  have hmax_inv : max 1 lam⁻¹ ≤ 2 := max_le (by norm_num) (by rw [inv_le_comm₀ hlam_pos (by norm_num)]; linarith)
  have hZ1s_cm : CmLe P (m + 2) Z1s (K_sc * δ₁) :=
    cmLe_mono (hSc hlam_pos hδ₁0 hZ₁_cm) (by
      have hpow : (max 1 lam) ^ (m + 2) ≤ (2 : ℝ) ^ (m + 2) :=
        pow_le_pow_left₀ (le_trans zero_le_one (le_max_left _ _)) hmax_lam _
      dsimp only [K_sc]; gcongr)
  have hZ2s_cm : CmLe P (m + 2) Z2s (K_sc * δ₂) :=
    cmLe_mono (hSc hlam_pos hδ₂0 hZ₂_cm) (by
      have hpow : (max 1 lam) ^ (m + 2) ≤ (2 : ℝ) ^ (m + 2) :=
        pow_le_pow_left₀ (le_trans zero_le_one (le_max_left _ _)) hmax_lam _
      dsimp only [K_sc]; gcongr)
  have hZ1s_per : PerX ((N : ℝ) / lam) Z1s := fun w => by
    dsimp only [Z1s]
    have hmul : lam * (w.1 + 2 * π * ((N : ℝ) / lam)) = lam * w.1 + 2 * π * (N : ℝ) := by field_simp
    rw [hmul, hZ₁_form, hZ₁_form]; exact perX_pure_harm N a b (lam * w.1, w.2)
  have hZ2s_per : PerX ((N : ℝ) / lam) Z2s := fun w => by
    dsimp only [Z2s]
    have hmul : lam * (w.1 + 2 * π * ((N : ℝ) / lam)) = lam * w.1 + 2 * π * (N : ℝ) := by field_simp
    rw [hmul]; exact hZ₂_per (lam * w.1, w.2)
  by_cases hδ_zero : δ₁ + δ₂ = 0
  · have hδ1_0 : δ₁ = 0 := by linarith
    have hδ2_0 : δ₂ = 0 := by linarith
    refine ⟨fun _ => 0, fun _ => 0, ?_, ?_⟩
    · refine cmLe_of_global hP (g := fun _ => 0) (fun _ _ => by simp) contDiff_const fun i _ q => ?_
      cases i with
      | zero => rw [norm_iteratedFDeriv_zero, norm_zero]; positivity
      | succ i =>
        rw [congrFun (iteratedFDeriv_const_of_ne (𝕜 := ℝ) (Nat.succ_ne_zero i) (0 : ℝ)) q]
        simp only [Pi.zero_apply, norm_zero]; positivity
    · have hZ_zero : ∀ q : ℝ × ℝ, q.2 ∈ P.E → Z₁ q + Z₂ q = 0 := fun q hq => by
        have h1 := hZ₁_cm.2 0 (Nat.zero_le _) q ⟨trivial, hq⟩
        have h2 := hZ₂_cm.2 0 (Nat.zero_le _) q ⟨trivial, hq⟩
        rw [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs, hδ1_0] at h1
        rw [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs, hδ2_0] at h2
        linarith [(abs_nonpos_iff.1 h1), (abs_nonpos_iff.1 h2)]
      refine cmLe_of_global hP (g := fun _ => 0) (fun p hp => ?_) contDiff_const fun i _ q => ?_
      · simp only [zero_mul, add_zero, sub_zero]
        rw [graphVel_congr_E ϱ k P lam hZ_zero hp.2, sub_self]
      · cases i with
        | zero => rw [norm_iteratedFDeriv_zero, norm_zero]; positivity
        | succ i =>
          rw [congrFun (iteratedFDeriv_const_of_ne (𝕜 := ℝ) (Nat.succ_ne_zero i) (0 : ℝ)) q]
          simp only [Pi.zero_apply, norm_zero]; positivity
  · have hδ_pos : 0 < δ₁ + δ₂ := lt_of_le_of_ne (by linarith) (Ne.symm hδ_zero)
    let d : ℝ := match k with | some d' => d' | none => max d₀ ((δ₁ + δ₂)⁻¹)
    have hd_ge_d0 : d₀ ≤ d := by cases k with | some d' => exact hk | none => exact le_max_left _ _
    have hd_pos : 0 < d := lt_of_lt_of_le hd₀_pos hd_ge_d0
    have hδs_le : K_sc * δ₁ + K_sc * δ₂ ≤ min ε1 ε_cf := by
      have h1 : δ₁ + δ₂ ≤ min ε1 ε_cf / K_sc := hδ_sum.trans (min_le_left _ _)
      have h2 := (le_div_iff₀' hK_sc_pos).1 h1
      linarith
    obtain ⟨A, B, hH_cd, hH_bd, hR_cm⟩ := hScale1 ((N : ℝ) / lam) d lam
      (div_pos hN_pos hlam_pos) (hd₀_ge.trans hd_ge_d0) hlam_pos
      Z1s Z2s a b (K_sc * δ₁) (K_sc * δ₂) (fun w => hZ₁_form (lam * w.1, w.2))
      hZ1s_per hZ1s_cm hZ2s_per hZ2s_cm (by positivity) (by positivity) (hδs_le.trans (min_le_left _ _))
    refine ⟨A, B, ?_, ?_⟩
    · obtain ⟨hcd_h, hbd_h⟩ := contDiff_scaleX_global (inv_pos.2 hlam_pos) (by positivity) hH_cd hH_bd
      refine cmLe_of_global hP (g := fun p => A p.2 * cos (lam * (lam⁻¹ * p.1)) + B p.2 * sin (lam * (lam⁻¹ * p.1)))
        (fun p _ => by
          have hmul : lam * (lam⁻¹ * p.1) = p.1 := by field_simp
          rw [hmul]) hcd_h fun i hi q => ?_
      have hpow : (max 1 lam⁻¹) ^ (m + 1) ≤ K_back :=
        pow_le_pow_left₀ (le_trans zero_le_one (le_max_left _ _)) hmax_inv _
      calc ‖iteratedFDeriv ℝ i _ q‖ ≤ (max 1 lam⁻¹) ^ (m + 1) * (C1 * (K_sc * δ₁)) := hbd_h i hi q
        _ ≤ K_back * (C1 * (K_sc * δ₁)) := mul_le_mul_of_nonneg_right hpow (by positivity)
        _ = C_h * δ₁ := by dsimp only [C_h]; ring
        _ ≤ C * δ₁ := mul_le_mul_of_nonneg_right ((le_max_left C_h C_r).trans (le_max_right _ _)) hδ₁0
    · have hR_bd_le : C1 * ((K_sc * δ₁) ^ 2 + K_sc * δ₂) ≤ C1 * max K_sc (K_sc ^ 2) * (δ₁ ^ 2 + δ₂) := by
        have h1 : K_sc ^ 2 ≤ max K_sc (K_sc ^ 2) := le_max_right _ _
        have h2 : K_sc ≤ max K_sc (K_sc ^ 2) := le_max_left _ _
        have hnn1 : 0 ≤ δ₁ ^ 2 := sq_nonneg δ₁
        have hsum : K_sc ^ 2 * δ₁ ^ 2 + K_sc * δ₂ ≤ max K_sc (K_sc ^ 2) * (δ₁ ^ 2 + δ₂) := by
          have ha := mul_le_mul_of_nonneg_right h1 hnn1
          have hb := mul_le_mul_of_nonneg_right h2 hδ₂0
          linarith
        calc C1 * ((K_sc * δ₁) ^ 2 + K_sc * δ₂) = C1 * (K_sc ^ 2 * δ₁ ^ 2 + K_sc * δ₂) := by ring
          _ ≤ C1 * (max K_sc (K_sc ^ 2) * (δ₁ ^ 2 + δ₂)) := mul_le_mul_of_nonneg_left hsum hC1_pos.le
          _ = C1 * max K_sc (K_sc ^ 2) * (δ₁ ^ 2 + δ₂) := by ring
      have hR_cm' := cmLe_mono hR_cm hR_bd_le
      have hR_sc : CmLe P (m + 1) (fun p =>
          (graphVel ϱ (some d) P 1 Zs (p.1 / lam, p.2)).1 -
          (graphVel ϱ (some d) P 1 (fun _ => 0) (p.1 / lam, p.2)).1 -
          (A p.2 * cos p.1 + B p.2 * sin p.1))
          (C_sc1 * K_back * (C1 * max K_sc (K_sc ^ 2)) * (δ₁ ^ 2 + δ₂)) := by
        have h1 := hSc1 (inv_pos.2 hlam_pos) (by positivity) hR_cm'
        have hpow : (max 1 lam⁻¹) ^ (m + 1) ≤ K_back :=
          pow_le_pow_left₀ (le_trans zero_le_one (le_max_left _ _)) hmax_inv _
        refine cmLe_mono (cmLe_congr (fun p _ => by
          have hmul : lam * (lam⁻¹ * p.1) = p.1 := by field_simp
          simp only [div_eq_inv_mul, hmul]
          rfl) h1) ?_
        calc C_sc1 * (max 1 lam⁻¹) ^ (m + 1) * (C1 * max K_sc (K_sc ^ 2) * (δ₁ ^ 2 + δ₂))
            ≤ C_sc1 * K_back * (C1 * max K_sc (K_sc ^ 2) * (δ₁ ^ 2 + δ₂)) := by gcongr
          _ = _ := by ring
      cases k with
      | some d' =>
        refine cmLe_mono (cmLe_congr (fun p _ => by
          rw [graphVel_scaleX ϱ (some d') P hlam_pos (fun q => Z₁ q + Z₂ q) p,
            graphVel_scaleX ϱ (some d') P hlam_pos (fun _ => 0) p]) hR_sc) ?_
        have hCle : C_sc1 * K_back * (C1 * max K_sc (K_sc ^ 2)) ≤ C := by
          have hnn : 0 ≤ C_sc1 * K_back * (2 * max C_cf 0 * K_sc) := by positivity
          exact (by dsimp only [C_r]; linarith : _ ≤ C_r).trans ((le_max_right C_h C_r).trans (le_max_right _ _))
        exact mul_le_mul_of_nonneg_right hCle (by positivity)
      | none =>
        have hN_lam : N₀ / 2 ≤ (N : ℝ) / lam :=
          (div_le_div_of_nonneg_right hN0 (by norm_num)).trans (div_le_div_of_nonneg_left hN_pos.le hlam_pos hlam_hi)
        have hZs_cm : CmLe P (m + 2) Zs (K_sc * (δ₁ + δ₂)) :=
          cmLe_mono (cmLe_add hP hZ1s_cm hZ2s_cm) (le_of_eq (by ring))
        have hZs_per : PerX ((N : ℝ) / lam) Zs := fun w => by dsimp only [Zs]; rw [hZ1s_per w, hZ2s_per w]
        have hcf_res := (hCF ((N : ℝ) / lam) d hN_lam ((le_max_left _ _).trans hd_ge_d0)).2
          Zs (K_sc * (δ₁ + δ₂)) hZs_per (by linarith [hδs_le.trans (min_le_right _ _)]) hZs_cm
        have hd_inv : d⁻¹ ≤ δ₁ + δ₂ := (inv_le_comm₀ hd_pos hδ_pos).2 (le_max_right _ _)
        have hδ2_le1 : δ₂ ≤ 1 := by linarith [hδ_sum.trans (min_le_right _ _)]
        have hδ2_sq : δ₂ ^ 2 ≤ δ₂ := by
          calc δ₂ ^ 2 = δ₂ * δ₂ := sq δ₂
            _ ≤ 1 * δ₂ := mul_le_mul_of_nonneg_right hδ2_le1 hδ₂0
            _ = δ₂ := one_mul _
        have hsq : (δ₁ + δ₂) ^ 2 ≤ 2 * (δ₁ ^ 2 + δ₂) := by
          have : (δ₁ + δ₂) ^ 2 ≤ 2 * (δ₁ ^ 2 + δ₂ ^ 2) := by have := sq_nonneg (δ₁ - δ₂); linarith
          linarith
        have hcf_bd_le : C_cf * (K_sc * (δ₁ + δ₂)) / d ≤ 2 * max C_cf 0 * K_sc * (δ₁ ^ 2 + δ₂) := by
          calc C_cf * (K_sc * (δ₁ + δ₂)) / d
              ≤ max C_cf 0 * (K_sc * (δ₁ + δ₂)) * d⁻¹ := by rw [div_eq_mul_inv]; gcongr; exact le_max_left _ _
            _ ≤ max C_cf 0 * (K_sc * (δ₁ + δ₂)) * (δ₁ + δ₂) := by gcongr
            _ = max C_cf 0 * K_sc * (δ₁ + δ₂) ^ 2 := by ring
            _ ≤ max C_cf 0 * K_sc * (2 * (δ₁ ^ 2 + δ₂)) := by gcongr
            _ = _ := by ring
        have hcf_sc : CmLe P (m + 1) (fun p =>
            ((graphVel ϱ (some d) P 1 Zs (p.1 / lam, p.2)).1 - (graphVel ϱ (some d) P 1 (fun _ => 0) (p.1 / lam, p.2)).1) -
            ((graphVel ϱ none P 1 Zs (p.1 / lam, p.2)).1 - (graphVel ϱ none P 1 (fun _ => 0) (p.1 / lam, p.2)).1))
            (C_sc1 * K_back * (2 * max C_cf 0 * K_sc) * (δ₁ ^ 2 + δ₂)) := by
          have h1 := hSc1 (inv_pos.2 hlam_pos) (by positivity) (cmLe_mono hcf_res.1.1 hcf_bd_le)
          have hpow : (max 1 lam⁻¹) ^ (m + 1) ≤ K_back :=
            pow_le_pow_left₀ (le_trans zero_le_one (le_max_left _ _)) hmax_inv _
          refine cmLe_mono (cmLe_congr (fun p _ => by simp [div_eq_inv_mul]) h1) ?_
          calc C_sc1 * (max 1 lam⁻¹) ^ (m + 1) * (2 * max C_cf 0 * K_sc * (δ₁ ^ 2 + δ₂))
              ≤ C_sc1 * K_back * (2 * max C_cf 0 * K_sc * (δ₁ ^ 2 + δ₂)) := by gcongr
            _ = _ := by ring
        refine cmLe_mono (cmLe_congr (fun p _ => by
          rw [graphVel_scaleX ϱ none P hlam_pos (fun q => Z₁ q + Z₂ q) p,
            graphVel_scaleX ϱ none P hlam_pos (fun _ => 0) p]; ring) (cmLe_sub hP hR_sc hcf_sc)) ?_
        calc C_sc1 * K_back * (C1 * max K_sc (K_sc ^ 2)) * (δ₁ ^ 2 + δ₂) +
              C_sc1 * K_back * (2 * max C_cf 0 * K_sc) * (δ₁ ^ 2 + δ₂)
            = C_r * (δ₁ ^ 2 + δ₂) := by dsimp only [C_r]; ring
          _ ≤ C * (δ₁ ^ 2 + δ₂) :=
              mul_le_mul_of_nonneg_right ((le_max_right C_h C_r).trans (le_max_right _ _)) (by positivity)

/-- `CmLe P (m + 1)` bound `O(1/d)` on the flat cut-off velocity error
`(graphVel (some d) P lam 0 q).1 - stripU P q.2` (and `= 0` for `k = none`). -/
lemma cmLe_flat_cut_diff (ϱ : GevreyBump) {P : Profile} (hP : P.IsStrip)
    (m : ℕ) (hm : 7 ≤ m) :
    ∃ C d₀ : ℝ, 0 < C ∧ 0 < d₀ ∧
      ∀ (k : Option ℝ) (lam : ℝ), KindOK d₀ k → 0 < lam →
        CmLe P (m + 1)
          (fun q => (graphVel ϱ k P lam (fun _ => 0) q).1 - stripU P q.2)
          (match k with | some d => C / d | none => 0) := by
  have hhi_pos : 0 < P.hi := hP.lo_pos.trans hP.lo_lt_hi
  have hp_sm : ContDiff ℝ ∞ P.p := by
    have : P.p = fun y => -deriv P.b y := funext fun y => by rw [hP.b_deriv]; ring
    rw [this]; exact (contDiff_infty_iff_deriv.1 hP.b_smooth).2.neg
  have hp_zero : ∀ y, |y| ∉ Ioo P.lo P.hi → P.p y = 0 := fun y hy => by
    dsimp only [Profile.p]
    have hφ : P.φ y = 0 := by
      rcases le_total 0 y with h0 | h0
      · exact hP.φ_zero y h0 (by rwa [abs_of_nonneg h0] at hy)
      · rw [← hP.φ_even]; exact hP.φ_zero (-y) (by linarith) (by rwa [abs_of_nonpos h0] at hy)
    rw [hφ]; ring
  obtain ⟨C_cf, _, d_cf, _, hCF⟩ := kernel_cut_vs_full ϱ P hP (m + 1) (by omega) 1 zero_lt_one
  refine ⟨max 1 C_cf, max 1 d_cf, lt_of_lt_of_le zero_lt_one (le_max_left _ _),
    lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro k lam hk hlam
  have hphys0 : physScalar P lam (fun _ => 0) = fun v => P.b v.2 :=
    funext fun v => graphScalar_flat P hP (lam * v.1, v.2)
  cases k with
  | none =>
    refine cmLe_of_global hP (g := fun _ => 0) (fun q _ => ?_) contDiff_const fun i _ q => ?_
    · change (fullVel ϱ (physScalar P lam (fun _ => 0)) (q.1 / lam, q.2 + 0)).1 - stripU P q.2 = 0
      unfold fullVel
      rw [add_zero, hphys0, (fullVel_flat ϱ P hP (q.1 / lam, q.2)).limUnder_eq]
      simp
    · cases i with
      | zero => simp
      | succ i =>
        rw [congrFun (iteratedFDeriv_const_of_ne (𝕜 := ℝ) (Nat.succ_ne_zero i) (0 : ℝ)) q]
        simp
  | some d =>
    have hd_pos : 0 < d := lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) hk
    have hd_cf : d_cf ≤ d := (le_max_right _ _).trans hk
    -- Global `C^{m+1}` smoothness of `w ↦ (Kd ϱ d (fun v => P.b v.2) w).1` via convolution `∫ z', Gcut ϱ d z' * P.p (w.2 - z'.2)`!
    have hKd_eq : ∀ w : ℝ × ℝ, (Kd ϱ d (fun v => P.b v.2) w).1 = ∫ z' : ℝ × ℝ, Gcut ϱ d z' * P.p (w.2 - z'.2) := by
      intro w
      have h0_ok : GraphOK P (fun _ => 0) :=
        ⟨fun _ _ _ => by simp; linarith [hP.lo_pos], fun _ _ _ _ _ _ => by simp; positivity⟩
      obtain ⟨hθ_cd, M, _, hθ_bd, hθ'_bd⟩ := physScalar_one_contDiff_and_bdd hP zero_lt_one
        (fun _ => rfl) contDiffOn_const h0_ok
      have hθ1 : physScalar P 1 (fun _ => 0) = fun v => P.b v.2 :=
        funext fun v => graphScalar_flat P hP (1 * v.1, v.2)
      rw [hθ1] at hθ_cd hθ_bd hθ'_bd
      have hKd := NearPot.Kd_eq_integral_fderiv ϱ hd_pos M hθ_cd.continuous
        (hθ_cd.continuous_fderiv (by simp)) hθ_bd hθ'_bd
        (fun z => (hθ_cd.differentiable (by simp) z).hasFDerivAt) w
      rw [hKd]
      have hfd : ∀ z : ℝ × ℝ, fderiv ℝ (fun v : ℝ × ℝ => P.b v.2) z (0, 1) = -P.p z.2 := fun z => by
        have hda : HasDerivAt (fun t : ℝ => P.b t) (-P.p z.2) z.2 := by
          rw [← hP.b_deriv]; exact (hP.b_smooth.differentiable (by simp) z.2).hasDerivAt
        have hhf := hda.comp_hasFDerivAt z (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ))
        simpa [Function.comp_def] using congrArg (fun L => L ((0 : ℝ), (1 : ℝ))) hhf.fderiv
      simp_rw [hfd, mul_neg, integral_neg, neg_neg]
      have hsub := MeasureTheory.integral_sub_left_eq_self (fun z' : ℝ × ℝ => Gcut ϱ d (w - z') * P.p z'.2) volume w
      simpa [sub_sub_cancel] using hsub.symm
    have hKd_indep : ∀ w : ℝ × ℝ, (Kd ϱ d (fun v => P.b v.2) (w.1 / lam, w.2)).1 = (Kd ϱ d (fun v => P.b v.2) w).1 :=
      fun w => by rw [hKd_eq, hKd_eq]
    -- Uniform bound `Mp` on `‖D^j P.p‖` for `j ≤ m + 1`
    have hMp_ex : ∀ j : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ y : ℝ, ‖iteratedFDeriv ℝ j P.p y‖ ≤ M := fun j => by
      have hcont : Continuous (fun y : ℝ => ‖iteratedFDeriv ℝ j P.p y‖) :=
        (hp_sm.continuous_iteratedFDeriv (m := j) (WithTop.coe_le_coe.2 le_top)).norm
      obtain ⟨y₀, _, hy₀⟩ := isCompact_Icc.exists_isMaxOn
        (nonempty_Icc.2 (show -(P.hi + 1) ≤ P.hi + 1 by linarith)) hcont.continuousOn
      refine ⟨max 0 ‖iteratedFDeriv ℝ j P.p y₀‖, le_max_left _ _, fun y => ?_⟩
      by_cases hy : y ∈ Icc (-(P.hi + 1)) (P.hi + 1)
      · exact (hy₀ hy).trans (le_max_right _ _)
      · have hopen : IsOpen ((Icc (-P.hi) P.hi)ᶜ : Set ℝ) := isClosed_Icc.isOpen_compl
        have hmem : y ∈ ((Icc (-P.hi) P.hi)ᶜ : Set ℝ) := fun h => hy ⟨by linarith [h.1], by linarith [h.2]⟩
        have hloc : P.p =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
          filter_upwards [hopen.mem_nhds hmem] with s hs
          exact hp_zero s fun hIoo => hs (abs_le.1 hIoo.2.le)
        have h0 : iteratedFDeriv ℝ j (fun _ : ℝ => (0 : ℝ)) y = 0 := by
          cases j with
          | zero => ext; simp
          | succ j => exact congrFun (iteratedFDeriv_const_of_ne (𝕜 := ℝ) (Nat.succ_ne_zero j) (0 : ℝ)) y
        rw [(hloc.iteratedFDeriv ℝ j).eq_of_nhds, h0, norm_zero]
        exact le_max_left _ _
    choose Mpj hMpj_nn hMpj using hMp_ex
    let Mp : ℝ := 1 + ∑ j ∈ Finset.range (m + 2), Mpj j
    have hMp_pos : 0 < Mp := by
      have : 0 ≤ ∑ j ∈ Finset.range (m + 2), Mpj j := Finset.sum_nonneg fun j _ => hMpj_nn j
      dsimp only [Mp]; linarith
    have hMp_bd : ∀ j ≤ m + 1, ∀ y : ℝ, ‖iteratedFDeriv ℝ j P.p y‖ ≤ Mp := fun j hj y => by
      have h1 : Mpj j ≤ ∑ r ∈ Finset.range (m + 2), Mpj r :=
        Finset.single_le_sum (fun r _ => hMpj_nn r) (Finset.mem_range.2 (by omega))
      have h2 := hMpj j y
      dsimp only [Mp]; linarith
    have hKd_cd : ContDiff ℝ (m + 1 : ℕ) (fun w : ℝ × ℝ => (Kd ϱ d (fun v => P.b v.2) w).1) := by
      rw [show (fun w : ℝ × ℝ => (Kd ϱ d (fun v => P.b v.2) w).1) =
          fun w => ∫ z' : ℝ × ℝ, Gcut ϱ d z' * P.p (w.2 - z'.2) from funext hKd_eq]
      let sndL : ℝ × ℝ →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ ℝ ℝ
      have hsnd_norm : ‖sndL‖ ≤ 1 := ContinuousLinearMap.norm_snd_le ℝ ℝ ℝ
      have hdom := contDiff_integral_of_dominated
        ((NearPot.Gcut_integrable ϱ hd_pos).const_mul Mp)
        (fun z' => mul_nonneg hMp_pos.le (NearPot.Gcut_nonneg ϱ d z'))
        (m + 1) (fun w z' => Gcut ϱ d z' * P.p (w.2 - z'.2))
        (fun z' => contDiff_const.mul ((hp_sm.of_le (by simp)).comp (contDiff_snd.sub contDiff_const)))
        (fun i hi a => by
          have hsc : ∀ z' : ℝ × ℝ, iteratedFDeriv ℝ i (fun x : ℝ × ℝ => Gcut ϱ d z' * P.p (x.2 - z'.2)) a =
              Gcut ϱ d z' • iteratedFDeriv ℝ i (fun x : ℝ × ℝ => P.p (x.2 - z'.2)) a := fun z' => by
            change iteratedFDeriv ℝ i (Gcut ϱ d z' • fun x : ℝ × ℝ => P.p (x.2 - z'.2)) a = _
            exact iteratedFDeriv_const_smul_apply (((hp_sm.of_le (by simp)).comp
              (contDiff_snd.sub contDiff_const)).contDiffAt)
          simp_rw [hsc]
          have hcomp : ∀ z' : ℝ × ℝ, iteratedFDeriv ℝ i (fun x : ℝ × ℝ => P.p (x.2 - z'.2)) a =
              (iteratedFDeriv ℝ i P.p (a.2 - z'.2)).compContinuousLinearMap (fun _ => sndL) := fun z' => by
            have h1 := sndL.iteratedFDeriv_comp_right
              ((hp_sm.of_le (by simp)).comp (contDiff_id.sub (contDiff_const (c := z'.2)))) a (Nat.cast_le.2 hi)
            have h2 := iteratedFDeriv_comp_sub (𝕜 := ℝ) i (f := P.p) z'.2 a.2
            have hfn : ((P.p ∘ fun t => id t - z'.2) ∘ (sndL : ℝ × ℝ → ℝ)) = fun x : ℝ × ℝ => P.p (x.2 - z'.2) :=
              funext fun x => rfl
            rw [hfn] at h1
            rw [h1, ← h2]
            rfl
          simp_rw [hcomp]
          have hcont_rhs : Continuous (fun z' : ℝ × ℝ =>
              (iteratedFDeriv ℝ i P.p (a.2 - z'.2)).compContinuousLinearMap (fun _ : Fin i => sndL)) :=
            (ContinuousMultilinearMap.compContinuousLinearMapL (fun _ : Fin i => sndL)).continuous.comp
              ((hp_sm.continuous_iteratedFDeriv (m := i) (WithTop.coe_le_coe.2 le_top)).comp
                (continuous_const.sub continuous_snd))
          exact (NearPot.Gcut_measurable ϱ d).aestronglyMeasurable.smul hcont_rhs.aestronglyMeasurable)
        (fun i hi => Eventually.of_forall fun z' a => by
          have hsc : iteratedFDeriv ℝ i (fun x : ℝ × ℝ => Gcut ϱ d z' * P.p (x.2 - z'.2)) a =
              Gcut ϱ d z' • iteratedFDeriv ℝ i (fun x : ℝ × ℝ => P.p (x.2 - z'.2)) a := by
            change iteratedFDeriv ℝ i (Gcut ϱ d z' • fun x : ℝ × ℝ => P.p (x.2 - z'.2)) a = _
            exact iteratedFDeriv_const_smul_apply (((hp_sm.of_le (by simp)).comp
              (contDiff_snd.sub contDiff_const)).contDiffAt)
          have hcomp : iteratedFDeriv ℝ i (fun x : ℝ × ℝ => P.p (x.2 - z'.2)) a =
              (iteratedFDeriv ℝ i P.p (a.2 - z'.2)).compContinuousLinearMap (fun _ => sndL) := by
            have h1 := sndL.iteratedFDeriv_comp_right
              ((hp_sm.of_le (by simp)).comp (contDiff_id.sub (contDiff_const (c := z'.2)))) a (Nat.cast_le.2 hi)
            have h2 := iteratedFDeriv_comp_sub (𝕜 := ℝ) i (f := P.p) z'.2 a.2
            have hfn : ((P.p ∘ fun t => id t - z'.2) ∘ (sndL : ℝ × ℝ → ℝ)) = fun x : ℝ × ℝ => P.p (x.2 - z'.2) :=
              funext fun x => rfl
            rw [hfn] at h1; rw [h1, ← h2]; rfl
          rw [hsc, hcomp, norm_smul, Real.norm_eq_abs, abs_of_nonneg (NearPot.Gcut_nonneg ϱ d z')]
          have hnorm : ‖(iteratedFDeriv ℝ i P.p (a.2 - z'.2)).compContinuousLinearMap (fun _ : Fin i => sndL)‖ ≤ Mp := by
            calc _ ≤ ‖iteratedFDeriv ℝ i P.p (a.2 - z'.2)‖ * ∏ _ : Fin i, ‖sndL‖ :=
                  ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
              _ = ‖iteratedFDeriv ℝ i P.p (a.2 - z'.2)‖ * ‖sndL‖ ^ i := by simp
              _ ≤ Mp * 1 := mul_le_mul (hMp_bd i hi _) (pow_le_one₀ (norm_nonneg sndL) hsnd_norm) (by positivity) hMp_pos.le
              _ = Mp := mul_one _
          calc Gcut ϱ d z' * ‖(iteratedFDeriv ℝ i P.p (a.2 - z'.2)).compContinuousLinearMap (fun _ : Fin i => sndL)‖
              ≤ Gcut ϱ d z' * Mp := mul_le_mul_of_nonneg_left hnorm (NearPot.Gcut_nonneg ϱ d z')
            _ = Mp * Gcut ϱ d z' := mul_comm _ _)
      exact hdom.1
    have hU_cd : ContDiff ℝ (m + 1 : ℕ) (fun w : ℝ × ℝ => stripU P w.2) :=
      ((stripU_contDiff hP).of_le (by simp)).comp contDiff_snd
    have hdiff_cd : ContDiff ℝ (m + 1 : ℕ) (fun w : ℝ × ℝ => (Kd ϱ d (fun v => P.b v.2) w).1 - stripU P w.2) :=
      hKd_cd.sub hU_cd
    let fstL : (ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ
    have hfst_norm : ‖fstL‖ ≤ 1 := ContinuousLinearMap.norm_fst_le ℝ ℝ ℝ
    have hcf1 := (hCF 1 d le_rfl hd_cf).1
    refine ⟨hdiff_cd.contDiffOn.congr fun q _ => ?_, fun i hi q hq => ?_⟩
    · change (Kd ϱ d (physScalar P lam (fun _ => 0)) (q.1 / lam, q.2 + 0)).1 - stripU P q.2 = _
      rw [add_zero, hphys0, hKd_indep q]
    · have hfg : ∀ w ∈ (univ : Set ℝ) ×ˢ P.E,
          (graphVel ϱ (some d) P lam (fun _ => 0) w).1 - stripU P w.2 =
          (Kd ϱ d (fun v => P.b v.2) w).1 - stripU P w.2 := fun w _ => by
        change (Kd ϱ d (physScalar P lam (fun _ => 0)) (w.1 / lam, w.2 + 0)).1 - stripU P w.2 = _
        rw [add_zero, hphys0, hKd_indep w]
      rw [iteratedFDerivWithin_congr hfg hq i,
        iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_univ_prod_E hP)
          ((hdiff_cd.of_le (Nat.cast_le.2 hi)).contDiffAt) hq]
      -- `(Kd - (stripU, 0)).1 = fstL ∘ (Kd - (stripU, 0))`!
      have hpair_cd : ContDiff ℝ (m + 1 : ℕ) (fun w : ℝ × ℝ => Kd ϱ d (fun v => P.b v.2) w - (stripU P w.2, (0 : ℝ))) := by
        have h2 : ∀ w : ℝ × ℝ, (Kd ϱ d (fun v => P.b v.2) w).2 = 0 := fun w => by
          have h0_ok : GraphOK P (fun _ => 0) :=
            ⟨fun _ _ _ => by simp; linarith [hP.lo_pos], fun _ _ _ _ _ _ => by simp; positivity⟩
          obtain ⟨hθ_cd, M, _, hθ_bd, hθ'_bd⟩ := physScalar_one_contDiff_and_bdd hP zero_lt_one
            (fun _ => rfl) contDiffOn_const h0_ok
          have hθ1 : physScalar P 1 (fun _ => 0) = fun v => P.b v.2 :=
            funext fun v => graphScalar_flat P hP (1 * v.1, v.2)
          rw [hθ1] at hθ_cd hθ_bd hθ'_bd
          rw [NearPot.Kd_eq_integral_fderiv ϱ hd_pos M hθ_cd.continuous
            (hθ_cd.continuous_fderiv (by simp)) hθ_bd hθ'_bd
            (fun z => (hθ_cd.differentiable (by simp) z).hasFDerivAt) w]
          have hfd0 : ∀ z : ℝ × ℝ, fderiv ℝ (fun v : ℝ × ℝ => P.b v.2) z (1, 0) = 0 := fun z => by
            have hda : HasDerivAt (fun t : ℝ => P.b t) (-P.p z.2) z.2 := by
              rw [← hP.b_deriv]; exact (hP.b_smooth.differentiable (by simp) z.2).hasDerivAt
            have hhf := hda.comp_hasFDerivAt z (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ))
            simpa [Function.comp_def] using congrArg (fun L => L ((1 : ℝ), (0 : ℝ))) hhf.fderiv
          simp_rw [hfd0, mul_zero, integral_zero]
        have heq : (fun w : ℝ × ℝ => Kd ϱ d (fun v => P.b v.2) w - (stripU P w.2, (0 : ℝ))) =
            fun w => ((Kd ϱ d (fun v => P.b v.2) w).1 - stripU P w.2, (0 : ℝ)) := by
          funext w; ext
          · simp
          · simp [h2 w]
        rw [heq]; exact hdiff_cd.prodMk contDiff_const
      have hcomp_fst : (fun w : ℝ × ℝ => (Kd ϱ d (fun v => P.b v.2) w).1 - stripU P w.2) =
          fstL ∘ (fun w => Kd ϱ d (fun v => P.b v.2) w - (stripU P w.2, (0 : ℝ))) := funext fun _ => rfl
      rw [hcomp_fst, fstL.iteratedFDeriv_comp_left ((hpair_cd.of_le (Nat.cast_le.2 hi)).contDiffAt) le_rfl]
      have hq_abs : |q.2| ≤ P.hi + 1 := by linarith [hq.2.2]
      calc ‖fstL.compContinuousMultilinearMap (iteratedFDeriv ℝ i _ q)‖
          ≤ ‖fstL‖ * ‖iteratedFDeriv ℝ i _ q‖ := ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _
        _ ≤ 1 * (C_cf / d) := mul_le_mul hfst_norm (hcf1 i hi q hq_abs) (norm_nonneg _) zero_le_one
        _ = C_cf / d := one_mul _
        _ ≤ max 1 C_cf / d := div_le_div_of_nonneg_right (le_max_right _ _) hd_pos.le

/-- `CmLe P m` bound on `p ↦ divΦ lam Φ (p.1, p.2 + Z p)` from `FieldCmLe (m + 2) Φ bΦ` and `CmLe P m Z 1`. -/
lemma cmLe_divΦ {P : Profile} (hP : P.IsStrip) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (lam : ℝ) (Φ : ℝ × ℝ → ℝ × ℝ) (Z : ℝ × ℝ → ℝ) (bΦ : ℝ),
      0 ≤ bΦ → FieldCmLe (m + 2) Φ bΦ → CmLe P m Z 1 →
      CmLe P m (fun p => divΦ lam Φ (p.1, p.2 + Z p)) (C * (|lam| + 1) * bΦ) := by
  obtain ⟨C_cmp, hC_cmp_pos, hCmp⟩ := cmLe_comp_graph hP m
  refine ⟨C_cmp, hC_cmp_pos, fun lam Φ Z bΦ hbΦ hΦ hZ => ?_⟩
  let ev1 : ((ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.apply ℝ (ℝ × ℝ) ((1 : ℝ), (0 : ℝ)))
  let ev2 : ((ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.apply ℝ (ℝ × ℝ) ((0 : ℝ), (1 : ℝ)))
  have hev1_norm : ‖ev1‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound ev1 zero_le_one fun L => by
    have h10 : ‖((1 : ℝ), (0 : ℝ))‖ = 1 := by simp [Prod.norm_def]
    calc ‖ev1 L‖ = ‖(L (1, 0)).1‖ := rfl
      _ ≤ ‖L (1, 0)‖ := (ContinuousLinearMap.fst ℝ ℝ ℝ).le_opNorm (L (1, 0)) |>.trans
          (by have := ContinuousLinearMap.norm_fst_le ℝ ℝ ℝ; nlinarith [norm_nonneg (L (1, 0))])
      _ ≤ ‖L‖ * 1 := by rw [← h10]; exact L.le_opNorm _
      _ = 1 * ‖L‖ := by ring
  have hev2_norm : ‖ev2‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound ev2 zero_le_one fun L => by
    have h01 : ‖((0 : ℝ), (1 : ℝ))‖ = 1 := by simp [Prod.norm_def]
    calc ‖ev2 L‖ = ‖(L (0, 1)).2‖ := rfl
      _ ≤ ‖L (0, 1)‖ := (ContinuousLinearMap.snd ℝ ℝ ℝ).le_opNorm (L (0, 1)) |>.trans
          (by have := ContinuousLinearMap.norm_snd_le ℝ ℝ ℝ; nlinarith [norm_nonneg (L (0, 1))])
      _ ≤ ‖L‖ * 1 := by rw [← h01]; exact L.le_opNorm _
      _ = 1 * ‖L‖ := by ring
  have hfd_cd : ContDiff ℝ (m : ℕ) (fderiv ℝ Φ) :=
    hΦ.1.fderiv_right (m := (m : ℕ)) (by exact_mod_cast (show m + 1 ≤ m + 2 by omega))
  have hg1_cd : ContDiff ℝ (m : ℕ) (ev1 ∘ fderiv ℝ Φ) := ev1.contDiff.comp hfd_cd
  have hg2_cd : ContDiff ℝ (m : ℕ) (ev2 ∘ fderiv ℝ Φ) := ev2.contDiff.comp hfd_cd
  have hg1_bd : ∀ i ≤ m, ∀ q, ‖iteratedFDeriv ℝ i (ev1 ∘ fderiv ℝ Φ) q‖ ≤ bΦ := fun i hi q => by
    rw [ev1.iteratedFDeriv_comp_left ((hfd_cd.of_le (Nat.cast_le.2 hi)).contDiffAt) le_rfl]
    calc _ ≤ ‖ev1‖ * ‖iteratedFDeriv ℝ i (fderiv ℝ Φ) q‖ := ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _
      _ ≤ 1 * ‖iteratedFDeriv ℝ (i + 1) Φ q‖ := by
          rw [norm_iteratedFDeriv_fderiv]; exact mul_le_mul_of_nonneg_right hev1_norm (norm_nonneg _)
      _ ≤ bΦ := by rw [one_mul]; exact hΦ.2 (i + 1) (by omega) q
  have hg2_bd : ∀ i ≤ m, ∀ q, ‖iteratedFDeriv ℝ i (ev2 ∘ fderiv ℝ Φ) q‖ ≤ bΦ := fun i hi q => by
    rw [ev2.iteratedFDeriv_comp_left ((hfd_cd.of_le (Nat.cast_le.2 hi)).contDiffAt) le_rfl]
    calc _ ≤ ‖ev2‖ * ‖iteratedFDeriv ℝ i (fderiv ℝ Φ) q‖ := ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _
      _ ≤ 1 * ‖iteratedFDeriv ℝ (i + 1) Φ q‖ := by
          rw [norm_iteratedFDeriv_fderiv]; exact mul_le_mul_of_nonneg_right hev2_norm (norm_nonneg _)
      _ ≤ bΦ := by rw [one_mul]; exact hΦ.2 (i + 1) (by omega) q
  have h1 := cmLe_const_mul hP lam (hCmp hbΦ hg1_cd hg1_bd hZ)
  have h2 := hCmp hbΦ hg2_cd hg2_bd hZ
  refine cmLe_mono (cmLe_congr (fun p _ => by rfl) (cmLe_add hP h1 h2)) (le_of_eq (by ring))

/-- **Master `±1` frequency-shift & `C^{m+1}` / `C^m` decomposition of `cSmOp` and `mMultOp`**
(`sqg.tex` `(e:shiftop)`, lines 2001–2008), 100% unconditional for both `k = some d` and `k = none`! -/
theorem cSmOp_and_mMultOp_shift_decomp (ϱ : GevreyBump) {P : Profile} (hP : P.IsStrip)
    (m : ℕ) (hm : 7 ≤ m) (N₀ : ℝ) (hN₀ : 0 < N₀) :
    ∃ C ε d₀ : ℝ, 0 < C ∧ 0 < ε ∧ 4 * (P.hi + 1) ≤ d₀ ∧
      ∀ (N : ℕ) (k : Option ℝ) (lamf lam Bhat : ℝ) (Φ : ℝ × ℝ → ℝ × ℝ) (Z Z₁ Z₂ : ℝ × ℝ → ℝ)
        (a b : ℝ → ℝ) (δ₁ δ₂ bΦ : ℝ),
        1 ≤ N → N₀ ≤ (N : ℝ) → KindOK d₀ k →
        (1 / 2 ≤ lamf ∧ lamf ≤ 2) → (1 / 2 ≤ lam ∧ lam ≤ 2) →
        (∀ p : ℝ × ℝ, p.2 ∈ P.E → Z p = Z₁ p + Z₂ p) →
        (∀ p : ℝ × ℝ, Z₁ p = a p.2 * cos p.1 + b p.2 * sin p.1) →
        CmLe P (m + 2) Z₁ δ₁ → PerX (N : ℝ) Z₂ → CmLe P (m + 2) Z₂ δ₂ →
        PerX (N : ℝ) Φ → FieldCmLe (m + 2) Φ bΦ →
        0 ≤ δ₁ → 0 ≤ δ₂ → 0 ≤ bΦ → δ₁ + δ₂ ≤ ε →
        let dInv : ℝ := match k with | some d => d⁻¹ | none => 0
        let rem : ℝ := δ₁ ^ 2 + δ₂ + dInv + |lam - lamf| + |Bhat| + bΦ
        let Zs : ℝ × ℝ → ℝ := fun q => Z₁ q + Z₂ q
        (∀ p : ℝ × ℝ, p.2 ∈ P.E →
          cSmOp ϱ k P lamf lam Bhat Φ Z p = cSmOp ϱ k P lamf lam Bhat Φ Zs p ∧
          mMultOp ϱ k P lam Bhat Φ Z p = mMultOp ϱ k P lam Bhat Φ Zs p) ∧
        (∃ Ac Bc : ℝ → ℝ,
          let c_harm : ℝ × ℝ → ℝ := fun p => Ac p.2 * cos p.1 + Bc p.2 * sin p.1
          let c_rem : ℝ × ℝ → ℝ := fun p => cSmOp ϱ k P lamf lam Bhat Φ Zs p - c_harm p
          PerX (N : ℝ) (cSmOp ϱ k P lamf lam Bhat Φ Zs) ∧
          PerX (N : ℝ) c_rem ∧
          CmLe P (m + 1) (cSmOp ϱ k P lamf lam Bhat Φ Z) (C * (δ₁ + rem)) ∧
          CmLe P (m + 1) c_harm (C * δ₁) ∧
          CmLe P (m + 1) c_rem (C * rem)) ∧
        (∃ Am Bm : ℝ → ℝ,
          let m_harm : ℝ × ℝ → ℝ := fun p => Am p.2 * cos p.1 + Bm p.2 * sin p.1
          let m_rem : ℝ × ℝ → ℝ := fun p => mMultOp ϱ k P lam Bhat Φ Zs p - m_harm p
          PerX (N : ℝ) (mMultOp ϱ k P lam Bhat Φ Zs) ∧
          PerX (N : ℝ) m_rem ∧
          CmLe P m (mMultOp ϱ k P lam Bhat Φ Z) (C * (δ₁ + rem)) ∧
          CmLe P m m_harm (C * δ₁) ∧
          CmLe P m m_rem (C * rem)) := by
  have hhi_pos : 0 < P.hi := hP.lo_pos.trans hP.lo_lt_hi
  obtain ⟨C_v, ε_v, d_v, hC_v_pos, hε_v_pos, hd_v_ge, hVel⟩ := vel_cut_fst_shift_decomp ϱ hP m hm N₀ hN₀
  obtain ⟨C_fl, d_fl, hC_fl_pos, hd_fl_pos, hFlat⟩ := cmLe_flat_cut_diff ϱ hP m hm
  obtain ⟨C_cmp1, hC_cmp1_pos, hCmp1⟩ := cmLe_comp_graph hP (m + 1)
  obtain ⟨C_div, hC_div_pos, hDiv⟩ := cmLe_divΦ hP m
  obtain ⟨C_dx, hC_dx_pos, hDx⟩ := cmLe_dxFn hP m
  -- Uniform `CmLe P (m + 1)` bound `M_U` on `q ↦ stripU P q.2` and `M_y` on `q ↦ q.2`
  have hU_cd : ContDiff ℝ (m + 1 : ℕ) (fun q : ℝ × ℝ => stripU P q.2) :=
    ((stripU_contDiff hP).of_le (by simp)).comp contDiff_snd
  have hU_ex : ∀ i : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ y ∈ Icc (-P.hi) P.hi,
      ‖iteratedFDeriv ℝ i (fun q : ℝ × ℝ => stripU P q.2) (0, y)‖ ≤ M := fun i => by
    have hcont : Continuous (fun y : ℝ => ‖iteratedFDeriv ℝ i (fun q : ℝ × ℝ => stripU P q.2) (0, y)‖) :=
      (((stripU_contDiff hP).comp contDiff_snd).continuous_iteratedFDeriv (m := i)
        (WithTop.coe_le_coe.2 le_top)).norm.comp (continuous_const.prodMk continuous_id)
    obtain ⟨y₀, _, hy₀⟩ := isCompact_Icc.exists_isMaxOn
      (nonempty_Icc.2 (show -P.hi ≤ P.hi by linarith)) hcont.continuousOn
    exact ⟨max 0 ‖iteratedFDeriv ℝ i (fun q : ℝ × ℝ => stripU P q.2) (0, y₀)‖, le_max_left _ _,
      fun y hy => (hy₀ hy).trans (le_max_right _ _)⟩
  choose MUj hMUj_nn hMUj using hU_ex
  let M_U : ℝ := 1 + ∑ j ∈ Finset.range (m + 2), MUj j
  have hM_U_pos : 0 < M_U := by
    have : 0 ≤ ∑ j ∈ Finset.range (m + 2), MUj j := Finset.sum_nonneg fun j _ => hMUj_nn j
    dsimp only [M_U]; linarith
  have hU_cm : CmLe P (m + 1) (fun q => stripU P q.2) M_U := by
    refine ⟨hU_cd.contDiffOn, fun i hi q hq => ?_⟩
    rw [iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_univ_prod_E hP)
      ((hU_cd.of_le (Nat.cast_le.2 hi)).contDiffAt) hq]
    have htr := iteratedFDeriv_comp_add_right (𝕜 := ℝ) i (f := fun w : ℝ × ℝ => stripU P w.2)
      (q.1, (0 : ℝ)) ((0 : ℝ), q.2)
    have hpt : ((0 : ℝ), q.2) + (q.1, (0 : ℝ)) = q := Prod.ext (by simp) (by simp)
    have hfun : (fun w : ℝ × ℝ => stripU P (w + (q.1, (0 : ℝ))).2) = fun w => stripU P w.2 :=
      funext fun w => congrArg (stripU P) (add_zero w.2)
    rw [hpt, hfun] at htr
    rw [← htr]
    have h1 : MUj i ≤ ∑ j ∈ Finset.range (m + 2), MUj j :=
      Finset.single_le_sum (fun j _ => hMUj_nn j) (Finset.mem_range.2 (by omega))
    have h2 := hMUj i q.2 (abs_le.1 hq.2.2)
    dsimp only [M_U]; linarith
  let M_y : ℝ := max 1 P.hi
  have hM_y_pos : 0 < M_y := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hy_cm : CmLe P (m + 1) (fun q : ℝ × ℝ => q.2) M_y := by
    refine ⟨contDiff_snd.contDiffOn, fun i hi q hq => ?_⟩
    rw [iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_univ_prod_E hP)
      (contDiff_snd (n := (i : ℕ))).contDiffAt hq]
    cases i with
    | zero =>
      rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
      exact hq.2.2.trans (le_max_right _ _)
    | succ i' =>
      cases i' with
      | zero =>
        rw [norm_iteratedFDeriv_one]
        have hfd : fderiv ℝ (fun w : ℝ × ℝ => w.2) q = ContinuousLinearMap.snd ℝ ℝ ℝ :=
          (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)).fderiv
        rw [hfd]
        exact (ContinuousLinearMap.norm_snd_le ℝ ℝ ℝ).trans (le_max_left _ _)
      | succ i'' =>
        have h0 : iteratedFDeriv ℝ (i'' + 2) (fun w : ℝ × ℝ => w.2) q = 0 := by
          rw [iteratedFDeriv_succ_eq_comp_right]
          have hfd : fderiv ℝ (fun w : ℝ × ℝ => w.2) = fun _ => ContinuousLinearMap.snd ℝ ℝ ℝ := by
            funext _; exact (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)).fderiv
          simp only [Function.comp_def, hfd]
          have hc := congrFun (iteratedFDeriv_const_of_ne (𝕜 := ℝ) (Nat.succ_ne_zero i'')
            (ContinuousLinearMap.snd ℝ ℝ ℝ)) q
          simp [hc]
        rw [h0, norm_zero]; exact hM_y_pos.le
  let ε : ℝ := min ε_v 1
  have hε_pos : 0 < ε := lt_min hε_v_pos zero_lt_one
  let d₀ : ℝ := max d_v d_fl
  have hd₀_ge : 4 * (P.hi + 1) ≤ d₀ := hd_v_ge.trans (le_max_left _ _)
  let C_c_h : ℝ := 2 * C_v
  let C_c_r : ℝ := 2 * C_v + 2 * C_fl + M_U + 2 * (M_y + 1) + 2 * C_cmp1
  let C_m_h : ℝ := C_dx * C_c_h
  let C_m_r : ℝ := C_dx * C_c_r + 3 * C_div
  let C : ℝ := max (max C_c_h C_c_r) (max C_m_h C_m_r)
  have hC_pos : 0 < C := lt_of_lt_of_le (by dsimp only [C_c_h]; positivity)
    ((le_max_left C_c_h C_c_r).trans (le_max_left _ _))
  refine ⟨C, ε, d₀, hC_pos, hε_pos, hd₀_ge, ?_⟩
  intro N k lamf lam Bhat Φ Z Z₁ Z₂ a b δ₁ δ₂ bΦ hN1 hN0 hk ⟨hlamf_lo, hlamf_hi⟩ ⟨hlam_lo, hlam_hi⟩
    hZ_eq hZ₁_form hZ₁_cm hZ₂_per hZ₂_cm hΦ_per hΦ_cm hδ₁0 hδ₂0 hbΦ0 hδ_sum dInv rem Zs
  have hlam_pos : 0 < lam := by linarith
  have hlam_abs : |lam| = lam := abs_of_pos hlam_pos
  have hZs_per : PerX (N : ℝ) Zs := fun q => by
    dsimp only [Zs]
    have h1 := perX_pure_harm N a b q; dsimp only at h1
    rw [hZ₁_form, hZ₁_form, h1, hZ₂_per q]
  have hZs_cm1 : CmLe P (m + 1) Zs 1 :=
    cmLe_mono (cmLe_of_le (Nat.le_succ (m + 1)) (cmLe_add hP hZ₁_cm hZ₂_cm)) (hδ_sum.trans (min_le_right _ _))
  -- Step 1: Agreement of `cSmOp` and `mMultOp` for `Z` and `Zs` on `univ ×ˢ P.E`, plus global `PerX N` of `Zs` versions!
  have hAZ_congr : ∀ p : ℝ × ℝ, p.2 ∈ P.E →
      graphAZ ϱ k P lam Bhat Φ Z p = graphAZ ϱ k P lam Bhat Φ Zs p := fun p hp => by
    dsimp only [graphAZ, graphA]
    have hv := graphVel_congr_E ϱ k P lam hZ_eq hp
    dsimp only [graphVel] at hv
    rw [hv, hZ_eq p hp]
  have hEq_E : ∀ p : ℝ × ℝ, p.2 ∈ P.E →
      cSmOp ϱ k P lamf lam Bhat Φ Z p = cSmOp ϱ k P lamf lam Bhat Φ Zs p ∧
      mMultOp ϱ k P lam Bhat Φ Z p = mMultOp ϱ k P lam Bhat Φ Zs p := fun p hp => by
    constructor
    · dsimp only [cSmOp]; rw [hAZ_congr p hp]
    · dsimp only [mMultOp, dxFn]
      have hfun : (fun x => graphAZ ϱ k P lam Bhat Φ Z (x, p.2)) =
          fun x => graphAZ ϱ k P lam Bhat Φ Zs (x, p.2) := funext fun x => hAZ_congr (x, p.2) hp
      rw [hfun, hZ_eq p hp]
  have hAZ_per : PerX (N : ℝ) (graphAZ ϱ k P lam Bhat Φ Zs) := fun q => by
    dsimp only [graphAZ, graphA]
    have hv := graphVel_perX ϱ k P (N : ℝ) hlam_pos hZs_per q
    dsimp only [graphVel] at hv
    have hZsq : Zs (q.1 + 2 * π * (N : ℝ), q.2) = Zs q := hZs_per q
    have hΦq : Φ (q.1 + 2 * π * (N : ℝ), q.2 + Zs q) = Φ (q.1, q.2 + Zs q) := hΦ_per (q.1, q.2 + Zs q)
    rw [hv, hZsq, hΦq]
  have hcSm_per : PerX (N : ℝ) (cSmOp ϱ k P lamf lam Bhat Φ Zs) := fun q => by
    dsimp only [cSmOp]; rw [hAZ_per q]
  have hmMult_per : PerX (N : ℝ) (mMultOp ϱ k P lam Bhat Φ Zs) := fun q => by
    dsimp only [mMultOp, dxFn]
    have hdx : deriv (fun x => graphAZ ϱ k P lam Bhat Φ Zs (x, q.2)) (q.1 + 2 * π * (N : ℝ)) =
        deriv (fun x => graphAZ ϱ k P lam Bhat Φ Zs (x, q.2)) q.1 := by
      have htr := deriv_comp_add_const (f := fun x => graphAZ ϱ k P lam Bhat Φ Zs (x, q.2)) (2 * π * (N : ℝ)) q.1
      have hfun : (fun x => graphAZ ϱ k P lam Bhat Φ Zs (x + 2 * π * (N : ℝ), q.2)) =
          fun x => graphAZ ϱ k P lam Bhat Φ Zs (x, q.2) := funext fun x => hAZ_per (x, q.2)
      rw [hfun] at htr; exact htr.symm
    have hdiv : divΦ lam Φ (q.1 + 2 * π * (N : ℝ), q.2 + Zs (q.1 + 2 * π * (N : ℝ), q.2)) =
        divΦ lam Φ (q.1, q.2 + Zs q) := by
      rw [hZs_per q]; dsimp only [divΦ]
      have hfd : fderiv ℝ (fun w : ℝ × ℝ => Φ (w + (2 * π * (N : ℝ), (0 : ℝ)))) (q.1, q.2 + Zs q) =
          fderiv ℝ Φ ((q.1, q.2 + Zs q) + (2 * π * (N : ℝ), (0 : ℝ))) :=
        fderiv_comp_add_right (2 * π * (N : ℝ), (0 : ℝ))
      have hfun : (fun w : ℝ × ℝ => Φ (w + (2 * π * (N : ℝ), (0 : ℝ)))) = Φ := funext fun w => by
        have hw : w + (2 * π * (N : ℝ), (0 : ℝ)) = (w.1 + 2 * π * (N : ℝ), w.2) := Prod.ext rfl (add_zero _)
        rw [hw, hΦ_per w]
      have hpt : (q.1, q.2 + Zs q) + (2 * π * (N : ℝ), (0 : ℝ)) = (q.1 + 2 * π * (N : ℝ), q.2 + Zs q) :=
        Prod.ext rfl (add_zero _)
      rw [hfun, hpt] at hfd; rw [← hfd]
    rw [hdx, hdiv]
  -- Step 2: Decompose `cSmOp` via `vel_cut_fst_shift_decomp`, `cmLe_flat_cut_diff`, `hU_cm`, `hy_cm`, `hCmp1`!
  have hk_v : KindOK d_v k := by cases k with | some d => exact (le_max_left _ _).trans hk | none => trivial
  have hk_fl : KindOK d_fl k := by cases k with | some d => exact (le_max_right _ _).trans hk | none => trivial
  obtain ⟨Av, Bv, hgv_harm, hgv_rem⟩ := hVel N k lam hN1 hN0 hk_v ⟨hlam_lo, hlam_hi⟩
    Z₁ Z₂ a b δ₁ δ₂ hZ₁_form hZ₁_cm hZ₂_per hZ₂_cm hδ₁0 hδ₂0 (hδ_sum.trans (min_le_left _ _))
  let Ac : ℝ → ℝ := fun y => lam * Av y
  let Bc : ℝ → ℝ := fun y => lam * Bv y
  let c_harm : ℝ × ℝ → ℝ := fun p => Ac p.2 * cos p.1 + Bc p.2 * sin p.1
  let c_rem : ℝ × ℝ → ℝ := fun p => cSmOp ϱ k P lamf lam Bhat Φ Zs p - c_harm p
  have hc_harm_eq : ∀ p : ℝ × ℝ, c_harm p = lam * (Av p.2 * cos p.1 + Bv p.2 * sin p.1) := fun p => by
    dsimp only [c_harm, Ac, Bc]; ring
  have hc_harm_cm : CmLe P (m + 1) c_harm (C_c_h * δ₁) := by
    have h1 := cmLe_const_mul hP lam hgv_harm
    refine cmLe_mono (cmLe_congr (fun p _ => hc_harm_eq p) h1) ?_
    rw [hlam_abs]; dsimp only [C_c_h]
    calc lam * (C_v * δ₁) ≤ 2 * (C_v * δ₁) := mul_le_mul_of_nonneg_right hlam_hi (by positivity)
      _ = 2 * C_v * δ₁ := by ring
  -- Bound each of the 5 pieces of `c_rem`:
  have hrem_nn : 0 ≤ rem := by
    dsimp only [rem, dInv]
    have hdInv_nn : 0 ≤ match k with | some d => d⁻¹ | none => 0 := by
      cases k with
      | none => exact le_rfl
      | some d => exact inv_nonneg.2 (lt_of_lt_of_le (by linarith : 0 < 4 * (P.hi + 1)) (hd₀_ge.trans hk)).le
    positivity
  have hpc1 : CmLe P (m + 1) (fun p => lam * ((graphVel ϱ k P lam Zs p).1 -
      (graphVel ϱ k P lam (fun _ => 0) p).1 - (Av p.2 * cos p.1 + Bv p.2 * sin p.1)))
      (2 * C_v * (δ₁ ^ 2 + δ₂)) := by
    refine cmLe_mono (cmLe_const_mul hP lam hgv_rem) ?_
    rw [hlam_abs]
    calc lam * (C_v * (δ₁ ^ 2 + δ₂)) ≤ 2 * (C_v * (δ₁ ^ 2 + δ₂)) := mul_le_mul_of_nonneg_right hlam_hi (by positivity)
      _ = 2 * C_v * (δ₁ ^ 2 + δ₂) := by ring
  have hpc2 : CmLe P (m + 1) (fun p => lam * ((graphVel ϱ k P lam (fun _ => 0) p).1 - stripU P p.2))
      (2 * C_fl * dInv) := by
    have h1 := cmLe_const_mul hP lam (hFlat k lam hk_fl hlam_pos)
    refine cmLe_mono h1 ?_
    rw [hlam_abs]
    cases k with
    | none => simp [dInv]
    | some d =>
      dsimp only [dInv]; rw [div_eq_mul_inv]
      have hd_pos : 0 < d := lt_of_lt_of_le (by linarith : 0 < 4 * (P.hi + 1)) (hd₀_ge.trans hk)
      calc lam * (C_fl * d⁻¹) ≤ 2 * (C_fl * d⁻¹) := mul_le_mul_of_nonneg_right hlam_hi (by positivity)
        _ = 2 * C_fl * d⁻¹ := by ring
  have hpc3 : CmLe P (m + 1) (fun p => (lam - lamf) * stripU P p.2) (M_U * |lam - lamf|) :=
    cmLe_mono (cmLe_const_mul hP (lam - lamf) hU_cm) (le_of_eq (mul_comm _ _))
  have hpc4 : CmLe P (m + 1) (fun p => lam * Bhat * (p.2 + Zs p)) (2 * (M_y + 1) * |Bhat|) := by
    have h1 := cmLe_const_mul hP (lam * Bhat) (cmLe_add hP hy_cm hZs_cm1)
    refine cmLe_mono h1 ?_
    rw [abs_mul, hlam_abs]
    calc lam * |Bhat| * (M_y + 1) ≤ 2 * |Bhat| * (M_y + 1) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hlam_hi (abs_nonneg _)) (by positivity)
      _ = 2 * (M_y + 1) * |Bhat| := by ring
  have hpc5 : CmLe P (m + 1) (fun p => lam * (Φ (p.1, p.2 + Zs p)).1) (2 * C_cmp1 * bΦ) := by
    let fstL : (ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ
    have hΦ1_cd : ContDiff ℝ (m + 1 : ℕ) (fstL ∘ Φ) :=
      fstL.contDiff.comp (hΦ_cm.1.of_le (by exact_mod_cast Nat.le_succ (m + 1)))
    have hΦ1_bd : ∀ i ≤ m + 1, ∀ q, ‖iteratedFDeriv ℝ i (fstL ∘ Φ) q‖ ≤ bΦ := fun i hi q => by
      rw [fstL.iteratedFDeriv_comp_left ((hΦ_cm.1.of_le (by exact_mod_cast (by omega : i ≤ m + 2))).contDiffAt) le_rfl]
      calc _ ≤ ‖fstL‖ * ‖iteratedFDeriv ℝ i Φ q‖ := ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _
        _ ≤ 1 * bΦ := mul_le_mul (ContinuousLinearMap.norm_fst_le ℝ ℝ ℝ) (hΦ_cm.2 i (by omega) q) (norm_nonneg _) zero_le_one
        _ = bΦ := one_mul _
    have h1 := cmLe_const_mul hP lam (hCmp1 hbΦ0 hΦ1_cd hΦ1_bd hZs_cm1)
    refine cmLe_mono h1 ?_
    rw [hlam_abs]
    calc lam * (C_cmp1 * bΦ) ≤ 2 * (C_cmp1 * bΦ) := mul_le_mul_of_nonneg_right hlam_hi (by positivity)
      _ = 2 * C_cmp1 * bΦ := by ring
  have hc_rem_cm : CmLe P (m + 1) c_rem (C_c_r * rem) := by
    have hsum := cmLe_add hP (cmLe_add hP (cmLe_add hP (cmLe_add hP hpc1 hpc2) hpc3) hpc4) hpc5
    refine cmLe_mono (cmLe_congr (fun p _ => ?_) hsum) ?_
    · dsimp only [c_rem, cSmOp, graphAZ, graphA, graphVel]
      rw [hc_harm_eq]; ring
    · have h1 : δ₁ ^ 2 + δ₂ ≤ rem := by
        dsimp only [rem, dInv]
        have : 0 ≤ match k with | some d => d⁻¹ | none => 0 := by
          cases k with
          | none => exact le_rfl
          | some d => exact inv_nonneg.2 (lt_of_lt_of_le (by linarith : 0 < 4 * (P.hi + 1)) (hd₀_ge.trans hk)).le
        linarith [abs_nonneg (lam - lamf), abs_nonneg Bhat, hbΦ0]
      have h2 : dInv ≤ rem := by
        dsimp only [rem]; linarith [sq_nonneg δ₁, hδ₂0, abs_nonneg (lam - lamf), abs_nonneg Bhat, hbΦ0]
      have h3 : |lam - lamf| ≤ rem := by
        dsimp only [rem, dInv]
        have : 0 ≤ match k with | some d => d⁻¹ | none => 0 := by
          cases k with
          | none => exact le_rfl
          | some d => exact inv_nonneg.2 (lt_of_lt_of_le (by linarith : 0 < 4 * (P.hi + 1)) (hd₀_ge.trans hk)).le
        linarith [sq_nonneg δ₁, hδ₂0, abs_nonneg Bhat, hbΦ0]
      have h4 : |Bhat| ≤ rem := by
        dsimp only [rem, dInv]
        have : 0 ≤ match k with | some d => d⁻¹ | none => 0 := by
          cases k with
          | none => exact le_rfl
          | some d => exact inv_nonneg.2 (lt_of_lt_of_le (by linarith : 0 < 4 * (P.hi + 1)) (hd₀_ge.trans hk)).le
        linarith [sq_nonneg δ₁, hδ₂0, abs_nonneg (lam - lamf), hbΦ0]
      have h5 : bΦ ≤ rem := by
        dsimp only [rem, dInv]
        have : 0 ≤ match k with | some d => d⁻¹ | none => 0 := by
          cases k with
          | none => exact le_rfl
          | some d => exact inv_nonneg.2 (lt_of_lt_of_le (by linarith : 0 < 4 * (P.hi + 1)) (hd₀_ge.trans hk)).le
        linarith [sq_nonneg δ₁, hδ₂0, abs_nonneg (lam - lamf), abs_nonneg Bhat]
      dsimp only [C_c_r]
      have ha := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 * C_v by positivity)
      have hb := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 2 * C_fl by positivity)
      have hc := mul_le_mul_of_nonneg_left h3 hM_U_pos.le
      have hd := mul_le_mul_of_nonneg_left h4 (show 0 ≤ 2 * (M_y + 1) by positivity)
      have he := mul_le_mul_of_nonneg_left h5 (show 0 ≤ 2 * C_cmp1 by positivity)
      linarith
  have hc_rem_per : PerX (N : ℝ) c_rem := fun q => by
    dsimp only [c_rem, c_harm]
    have h1 := perX_pure_harm N Ac Bc q; dsimp only at h1
    rw [hcSm_per q, h1]
  -- Step 3: Decompose `mMultOp` using `-lam * dxFn (graphAZ) = -dxFn (cSmOp) = -dxFn c_harm - dxFn c_rem`!
  let Am : ℝ → ℝ := fun y => -Bc y
  let Bm : ℝ → ℝ := fun y => Ac y
  let m_harm : ℝ × ℝ → ℝ := fun p => Am p.2 * cos p.1 + Bm p.2 * sin p.1
  let m_rem : ℝ × ℝ → ℝ := fun p => mMultOp ϱ k P lam Bhat Φ Zs p - m_harm p
  have hm_harm_eq : ∀ p : ℝ × ℝ, m_harm p = -dxFn c_harm p := fun p => by
    dsimp only [m_harm, Am, Bm, dxFn, c_harm]
    have hda : HasDerivAt (fun x => Ac p.2 * cos x + Bc p.2 * sin x)
        (Ac p.2 * (-sin p.1) + Bc p.2 * cos p.1) p.1 :=
      ((Real.hasDerivAt_cos p.1).const_mul (Ac p.2)).add ((Real.hasDerivAt_sin p.1).const_mul (Bc p.2))
    rw [hda.deriv]; ring
  have hm_harm_cm : CmLe P m m_harm (C_m_h * δ₁) := by
    have h1 := cmLe_neg hP (hDx (by positivity) hc_harm_cm)
    refine cmLe_mono (cmLe_congr (fun p _ => hm_harm_eq p) h1) (le_of_eq (by dsimp only [C_m_h]; ring))
  have hm_rem_eq : ∀ p ∈ (univ : Set ℝ) ×ˢ P.E,
      m_rem p = -dxFn c_rem p + divΦ lam Φ (p.1, p.2 + Zs p) := fun p hp => by
    have hdiff_h : DifferentiableAt ℝ (fun x => c_harm (x, p.2)) p.1 :=
      (((Real.hasDerivAt_cos p.1).const_mul (Ac p.2)).add ((Real.hasDerivAt_sin p.1).const_mul (Bc p.2))).differentiableAt
    have hdiff_r : DifferentiableAt ℝ (fun x => c_rem (x, p.2)) p.1 := by
      have hfd := ((hc_rem_cm.1.of_le (by exact_mod_cast (show 1 ≤ m + 1 by omega))).differentiableOn
        one_ne_zero p hp).hasFDerivWithinAt
      have hγ : HasDerivWithinAt (fun x : ℝ => (x, p.2)) ((1 : ℝ), (0 : ℝ)) univ p.1 :=
        (hasDerivWithinAt_id p.1 univ).prodMk (hasDerivWithinAt_const p.1 univ p.2)
      exact (hasDerivWithinAt_univ.1 (hfd.comp_hasDerivWithinAt p.1 hγ
        fun x _ => show (x, p.2) ∈ (univ : Set ℝ) ×ˢ P.E from ⟨trivial, hp.2⟩)).differentiableAt
    have hdx_cSm : dxFn (cSmOp ϱ k P lamf lam Bhat Φ Zs) p = dxFn c_harm p + dxFn c_rem p := by
      dsimp only [dxFn]
      have hfun : (fun x => cSmOp ϱ k P lamf lam Bhat Φ Zs (x, p.2)) =
          fun x => c_harm (x, p.2) + c_rem (x, p.2) := funext fun x => by dsimp only [c_rem]; ring
      rw [hfun]; exact (hdiff_h.hasDerivAt.add hdiff_r.hasDerivAt).deriv
    have hdx_AZ : lam * dxFn (graphAZ ϱ k P lam Bhat Φ Zs) p = dxFn (cSmOp ϱ k P lamf lam Bhat Φ Zs) p := by
      dsimp only [dxFn, cSmOp]
      rw [deriv_sub_const, deriv_const_mul_field]
    dsimp only [m_rem, mMultOp]
    rw [hm_harm_eq p, hdx_AZ, hdx_cSm]; ring
  have hm_rem_cm : CmLe P m m_rem (C_m_r * rem) := by
    have h1 := cmLe_neg hP (hDx (by positivity) hc_rem_cm)
    have h2 := hDiv lam Φ Zs bΦ hbΦ0 hΦ_cm (cmLe_of_le (Nat.le_succ m) hZs_cm1)
    have h2' : CmLe P m (fun p => divΦ lam Φ (p.1, p.2 + Zs p)) (3 * C_div * rem) := by
      refine cmLe_mono h2 ?_
      have hb_le : bΦ ≤ rem := by
        dsimp only [rem, dInv]
        have : 0 ≤ match k with | some d => d⁻¹ | none => 0 := by
          cases k with
          | none => exact le_rfl
          | some d => exact inv_nonneg.2 (lt_of_lt_of_le (by linarith : 0 < 4 * (P.hi + 1)) (hd₀_ge.trans hk)).le
        linarith [sq_nonneg δ₁, hδ₂0, abs_nonneg (lam - lamf), abs_nonneg Bhat]
      rw [hlam_abs]
      calc C_div * (lam + 1) * bΦ ≤ C_div * (2 + 1) * rem := by gcongr
        _ = 3 * C_div * rem := by ring
    refine cmLe_mono (cmLe_congr hm_rem_eq (cmLe_add hP h1 h2')) (le_of_eq (by dsimp only [C_m_r]; ring))
  have hm_rem_per : PerX (N : ℝ) m_rem := fun q => by
    dsimp only [m_rem, m_harm]
    have h1 := perX_pure_harm N Am Bm q; dsimp only at h1
    rw [hmMult_per q, h1]
  -- Assemble all conclusions cleanly!
  have hCch_le : C_c_h ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hCcr_le : C_c_r ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have hCmh_le : C_m_h ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hCmr_le : C_m_r ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨hEq_E, ⟨Ac, Bc, hcSm_per, hc_rem_per, ?_, cmLe_mono hc_harm_cm (by gcongr), cmLe_mono hc_rem_cm (by gcongr)⟩,
    ⟨Am, Bm, hmMult_per, hm_rem_per, ?_, cmLe_mono hm_harm_cm (by gcongr), cmLe_mono hm_rem_cm (by gcongr)⟩⟩
  · have htot := cmLe_add hP (cmLe_mono hc_harm_cm (mul_le_mul_of_nonneg_right hCch_le hδ₁0))
      (cmLe_mono hc_rem_cm (mul_le_mul_of_nonneg_right hCcr_le hrem_nn))
    refine cmLe_mono (cmLe_congr (fun p hp => by rw [(hEq_E p hp.2).1]; dsimp only [c_rem]; ring) htot)
      (le_of_eq (by ring))
  · have htot := cmLe_add hP (cmLe_mono hm_harm_cm (mul_le_mul_of_nonneg_right hCmh_le hδ₁0))
      (cmLe_mono hm_rem_cm (mul_le_mul_of_nonneg_right hCmr_le hrem_nn))
    refine cmLe_mono (cmLe_congr (fun p hp => by rw [(hEq_E p hp.2).2]; dsimp only [m_rem]; ring) htot)
      (le_of_eq (by ring))

end SQG.TermClose

