/-
Proof of `SQG.linF_early` (`sqg.tex` line 2161, `Sqg/Strip/Nonlinear.lean:112–128`):
linearization `𝓕'(Z)` on the early interval `𝓘 = [s₀, s_e]` decomposed as
`𝓛_{λ,B} - c_sm ∂_x + 𝓡` with `c_r = 0` and `EarlyPert.OK` at level `Q^{-P₁}`.

Imports stay strictly upstream of `Sqg/Strip/Nonlinear.lean` (so `Nonlinear.lean` can import
`Sqg.Strip.NonlinClose.LinFEarly` directly with a 1-line wrapper unpacking `EarlyRef`).
Zero local `sorry`s; only upstream `SQG.Graphs.{kernel_tbound,kernel_tbound_horizontal}`
(currently being proved in `Graphs/Multilinear.lean`) are used for `dxT` difference bounds.
-/
import Sqg.Strip.NonlinClose.MeasTools
import Sqg.Strip.Cyl.Algebra
import Sqg.Strip.Nonlinear.Iteration
import Sqg.Strip.Terminal
import Sqg.Strip.RefClose.RefResidual

set_option maxSynthPendingDepth 3

open Real Set MeasureTheory Filter
open scoped ContDiff Topology RealInnerProductSpace Classical

noncomputable section

namespace SQG.NonlinClose

open SQG SQG.Cyl SQG.PassageAux

/-! ### 1. `CmLe` algebra, horizontal differentiation, and composition with `(x, y + Z)` -/

private lemma le_rpow_3000 {x y : ℝ} (h : x ≤ y ^ (3000 : ℕ)) : x ≤ y ^ (3000 : ℝ) := by
  have heq : y ^ (3000 : ℝ) = y ^ (3000 : ℕ) := by
    rw [show (3000 : ℝ) = ((3000 : ℕ) : ℝ) from Nat.cast_ofNat.symm, Real.rpow_natCast]
  rwa [heq]

lemma profile_p_smooth {P : Profile} (hP : P.IsStrip) : ContDiff ℝ ∞ P.p := by
  have heq : P.p = fun y => -deriv P.b y := funext fun y => by rw [hP.b_deriv]; ring
  rw [heq]
  exact (contDiff_infty_iff_deriv.1 hP.b_smooth).2.neg

lemma cmLe_nonneg {P : Profile} (hP : P.IsStrip) {m : ℕ} {f : ℝ × ℝ → ℝ} {B : ℝ}
    (hf : CmLe P m f B) : 0 ≤ B := by
  have hmem : ((0 : ℝ), P.hi) ∈ (univ : Set ℝ) ×ˢ P.E := by
    refine ⟨trivial, ?_⟩
    rw [profile_E_eq_union hP]; exact Or.inr ⟨hP.lo_lt_hi.le, le_rfl⟩
  exact (norm_nonneg _).trans (hf.2 0 (Nat.zero_le _) _ hmem)

lemma cmLe_congr {P : Profile} (hP : P.IsStrip) {m : ℕ} {f g : ℝ × ℝ → ℝ} {B : ℝ}
    (hfg : ∀ q ∈ (univ : Set ℝ) ×ˢ P.E, f q = g q) (hf : CmLe P m f B) :
    CmLe P m g B := by
  have hU := uniqueDiffOn_univ_prod_E hP
  refine ⟨hf.1.congr (fun q hq => (hfg q hq).symm), fun i hi q hq => ?_⟩
  rw [iteratedFDerivWithin_congr (fun p hp => (hfg p hp).symm) hq]
  exact hf.2 i hi q hq

lemma cmLe_mono_C {P : Profile} {m : ℕ} {f : ℝ × ℝ → ℝ} {B₁ B₂ : ℝ}
    (hB : B₁ ≤ B₂) (hf : CmLe P m f B₁) : CmLe P m f B₂ :=
  ⟨hf.1, fun i hi q hq => (hf.2 i hi q hq).trans hB⟩

lemma cmLe_mono_order {P : Profile} {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) {f : ℝ × ℝ → ℝ} {B : ℝ}
    (hf : CmLe P m₂ f B) : CmLe P m₁ f B :=
  ⟨hf.1.of_le (by exact_mod_cast hm), fun i hi q hq => hf.2 i (hi.trans hm) q hq⟩

lemma cmLe_of_contDiff {P : Profile} (hP : P.IsStrip) {m : ℕ} {f : ℝ × ℝ → ℝ} {B : ℝ}
    (hf : ContDiff ℝ (m : ℕ) f)
    (hbd : ∀ i ≤ m, ∀ q ∈ (univ : Set ℝ) ×ˢ P.E, ‖iteratedFDeriv ℝ i f q‖ ≤ B) :
    CmLe P m f B := by
  have hU := uniqueDiffOn_univ_prod_E hP
  refine ⟨hf.contDiffOn, fun i hi q hq => ?_⟩
  rw [iteratedFDerivWithin_eq_iteratedFDeriv hU ((hf.of_le (by exact_mod_cast hi)).contDiffAt) hq]
  exact hbd i hi q hq

lemma cmLe_zero {P : Profile} {m : ℕ} {B : ℝ} (hB : 0 ≤ B) :
    CmLe P m (fun _ : ℝ × ℝ => (0 : ℝ)) B := by
  refine ⟨contDiffOn_const, fun i _ q _ => ?_⟩
  cases i with
  | zero => simp [hB]
  | succ k =>
    rw [iteratedFDerivWithin_const_of_ne (Nat.succ_ne_zero k), Pi.zero_apply, norm_zero]; exact hB

lemma cmLe_add {P : Profile} (hP : P.IsStrip) {m : ℕ} {f g : ℝ × ℝ → ℝ} {B₁ B₂ : ℝ}
    (hf : CmLe P m f B₁) (hg : CmLe P m g B₂) :
    CmLe P m (fun q => f q + g q) (B₁ + B₂) := by
  have hU := uniqueDiffOn_univ_prod_E hP
  refine ⟨hf.1.add hg.1, fun i hi q hq => ?_⟩
  change ‖iteratedFDerivWithin ℝ i (f + g) (univ ×ˢ P.E) q‖ ≤ B₁ + B₂
  rw [iteratedFDerivWithin_add_apply (hf.1.of_le (by exact_mod_cast hi) q hq)
    (hg.1.of_le (by exact_mod_cast hi) q hq) hU hq]
  exact (norm_add_le _ _).trans (add_le_add (hf.2 i hi q hq) (hg.2 i hi q hq))

lemma cmLe_neg {P : Profile} (hP : P.IsStrip) {m : ℕ} {f : ℝ × ℝ → ℝ} {B : ℝ}
    (hf : CmLe P m f B) : CmLe P m (fun q => -f q) B := by
  have hU := uniqueDiffOn_univ_prod_E hP
  refine ⟨hf.1.neg, fun i hi q hq => ?_⟩
  change ‖iteratedFDerivWithin ℝ i (-f) (univ ×ˢ P.E) q‖ ≤ B
  rw [iteratedFDerivWithin_neg_apply hU hq, norm_neg]
  exact hf.2 i hi q hq

lemma cmLe_sub {P : Profile} (hP : P.IsStrip) {m : ℕ} {f g : ℝ × ℝ → ℝ} {B₁ B₂ : ℝ}
    (hf : CmLe P m f B₁) (hg : CmLe P m g B₂) :
    CmLe P m (fun q => f q - g q) (B₁ + B₂) := by
  simpa only [sub_eq_add_neg] using cmLe_add hP hf (cmLe_neg hP hg)

lemma cmLe_const_mul {P : Profile} (hP : P.IsStrip) {m : ℕ} {f : ℝ × ℝ → ℝ} {t B : ℝ}
    (hf : CmLe P m f B) :
    CmLe P m (fun q => t * f q) (|t| * B) := by
  have hU := uniqueDiffOn_univ_prod_E hP
  refine ⟨contDiffOn_const.mul hf.1, fun i hi q hq => ?_⟩
  have heq : (fun p => t * f p) = t • f := funext fun _ => rfl
  rw [heq, iteratedFDerivWithin_const_smul_apply (hf.1.of_le (by exact_mod_cast hi) q hq) hU hq,
    norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hf.2 i hi q hq) (abs_nonneg t)

lemma cmLe_snd_mul {P : Profile} (hP : P.IsStrip) {m : ℕ} (a : ℝ) :
    CmLe P m (fun q : ℝ × ℝ => a * q.2) (|a| * max P.hi 1) := by
  have hhi : 0 < P.hi := hP.lo_pos.trans hP.lo_lt_hi
  refine cmLe_of_contDiff hP (contDiff_const.mul contDiff_snd) fun i _ q hq => ?_
  have hlin : (fun p : ℝ × ℝ => a * p.2) = ⇑(a • ContinuousLinearMap.snd ℝ ℝ ℝ) := by
    ext p; simp
  rw [hlin]
  cases i with
  | zero =>
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
    change |a * q.2| ≤ |a| * max P.hi 1
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hq.2.2.trans (le_max_left _ _)) (abs_nonneg a)
  | succ k =>
    cases k with
    | zero =>
      rw [norm_iteratedFDeriv_one, ContinuousLinearMap.fderiv]
      have hle : ‖a • ContinuousLinearMap.snd ℝ ℝ ℝ‖ ≤ |a| * 1 := by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
          rw [one_mul]; exact norm_snd_le v) (abs_nonneg a)
      exact hle.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (abs_nonneg a))
    | succ k' =>
      have h0 : iteratedFDeriv ℝ (k' + 2) (⇑(a • ContinuousLinearMap.snd ℝ ℝ ℝ)) q = 0 := by
        rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply]
        have hf : fderiv ℝ (⇑(a • ContinuousLinearMap.snd ℝ ℝ ℝ)) = fun _ => a • ContinuousLinearMap.snd ℝ ℝ ℝ :=
          funext fun _ => ContinuousLinearMap.fderiv _
        rw [hf, iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k'), Pi.zero_apply, map_zero]
      rw [h0, norm_zero]; positivity

/-- Horizontal derivative drops `CmLe` order by `1` with the same bound. -/
lemma cmLe_dx {P : Profile} (hP : P.IsStrip) {m : ℕ} {f : ℝ × ℝ → ℝ} {B : ℝ}
    (hf : CmLe P (m + 1) f B) :
    CmLe P m (dx f) B := by
  have hU := uniqueDiffOn_univ_prod_E hP
  let ev : ((ℝ × ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))
  have hev_norm : ‖ev‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun L => by
    rw [one_mul]
    calc ‖L (1, 0)‖ ≤ ‖L‖ * ‖((1 : ℝ), (0 : ℝ))‖ := L.le_opNorm _
      _ = ‖L‖ := by simp [Prod.norm_def]
  have hfd_cd : ContDiffOn ℝ (m : ℕ) (fderivWithin ℝ f (univ ×ˢ P.E)) (univ ×ˢ P.E) :=
    hf.1.fderivWithin hU (by norm_cast)
  have hdx_eq : ∀ q ∈ (univ : Set ℝ) ×ˢ P.E, dx f q = ev (fderivWithin ℝ f (univ ×ˢ P.E) q) := fun q hq => by
    have hdiff : HasFDerivWithinAt f (fderivWithin ℝ f (univ ×ˢ P.E) q) (univ ×ˢ P.E) q :=
      (hf.1.differentiableOn (by simp) q hq).hasFDerivWithinAt
    have hline : HasDerivWithinAt (fun x : ℝ => (x, q.2)) ((1 : ℝ), (0 : ℝ)) univ q.1 :=
      (hasDerivWithinAt_id q.1 univ).prodMk (hasDerivWithinAt_const q.1 univ q.2)
    have hmaps : MapsTo (fun x : ℝ => (x, q.2)) univ (univ ×ˢ P.E) := fun _ _ => ⟨trivial, hq.2⟩
    have hcomp := HasFDerivWithinAt.comp_hasDerivWithinAt q.1 hdiff hline hmaps
    rw [hasDerivWithinAt_univ] at hcomp
    exact hcomp.deriv
  refine cmLe_congr hP (fun q hq => (hdx_eq q hq).symm) ⟨ev.contDiff.comp_contDiffOn hfd_cd, fun i hi q hq => ?_⟩
  have hcomp := ev.iteratedFDerivWithin_comp_left (hfd_cd q hq) hU hq (i := i) (by exact_mod_cast hi)
  change ‖iteratedFDerivWithin ℝ i (ev ∘ fderivWithin ℝ f (univ ×ˢ P.E)) (univ ×ˢ P.E) q‖ ≤ B
  rw [hcomp]
  have hfderiv_norm :
      ‖iteratedFDerivWithin ℝ i (fderivWithin ℝ f (univ ×ˢ P.E)) (univ ×ˢ P.E) q‖ =
      ‖iteratedFDerivWithin ℝ (i + 1) f (univ ×ˢ P.E) q‖ := by
    rw [iteratedFDerivWithin_succ_eq_comp_right hU hq, Function.comp_apply, LinearIsometryEquiv.norm_map]
  calc ‖ev.compContinuousMultilinearMap _‖
      ≤ ‖ev‖ * ‖iteratedFDerivWithin ℝ i (fderivWithin ℝ f (univ ×ˢ P.E)) (univ ×ˢ P.E) q‖ :=
        ev.norm_compContinuousMultilinearMap_le _
    _ ≤ 1 * ‖iteratedFDerivWithin ℝ (i + 1) f (univ ×ˢ P.E) q‖ := by
        rw [hfderiv_norm]; exact mul_le_mul_of_nonneg_right hev_norm (norm_nonneg _)
    _ = ‖iteratedFDerivWithin ℝ (i + 1) f (univ ×ˢ P.E) q‖ := one_mul _
    _ ≤ B := hf.2 (i + 1) (Nat.succ_le_succ hi) q hq

/-- Composition of a globally `C^k`-bounded scalar function `G` with the graph map `p ↦ (p.1, p.2 + Z p)`. -/
theorem cmLe_comp_graph {P : Profile} (hP : P.IsStrip) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (G : ℝ × ℝ → ℝ) (Z : ℝ × ℝ → ℝ) (MG : ℝ),
      0 ≤ MG → ContDiff ℝ (k : ℕ) G → (∀ i ≤ k, ∀ z, ‖iteratedFDeriv ℝ i G z‖ ≤ MG) →
      CmLe P k Z 1 →
      CmLe P k (fun q => G (q.1, q.2 + Z q)) (C * MG) := by
  obtain ⟨C_ext, hC_ext_pos, hExt⟩ := StripExt.stripExtOp_contDiff_and_bound hP.lo_pos hP.lo_lt_hi k
  let B : ℝ := max 1 (1 + C_ext)
  let C : ℝ := (k.factorial : ℝ) * B ^ k
  have hB1 : 1 ≤ B := le_max_left _ _
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun G Z MG hMG hG_cd hG_bd hZ => ?_⟩
  have hE_eq : P.E = Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi := profile_E_eq_union hP
  let Ze : ℝ × ℝ → ℝ := StripExt.stripExtOp P.lo P.hi hP.lo_pos hP.lo_lt_hi k Z
  obtain ⟨hZe_cd, hZe_bd⟩ := hExt Z 1 zero_le_one (by rw [← hE_eq]; exact hZ.1) (by rw [← hE_eq]; exact hZ.2)
  have hZe_eq : ∀ q ∈ (univ : Set ℝ) ×ˢ P.E, Ze q = Z q := fun q hq =>
    StripExt.stripExtOp_eq_of_mem hP.lo_pos hP.lo_lt_hi k Z (by rw [← hE_eq]; exact hq.2)
  let g : ℝ × ℝ → ℝ × ℝ := fun q => (q.1, q.2 + Ze q)
  have hg_cd : ContDiff ℝ (k : ℕ) g := contDiff_fst.prodMk (contDiff_snd.add hZe_cd)
  let inrL : ℝ →L[ℝ] ℝ × ℝ := ContinuousLinearMap.inr ℝ ℝ ℝ
  have hinr_n : ‖inrL‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => by
    simp [inrL, Prod.norm_def]
  have hg_deriv_bd : ∀ l, 1 ≤ l → l ≤ k → ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ l g q‖ ≤ B := fun l hl1 hlk q => by
    have hsplit : g = ⇑(ContinuousLinearMap.id ℝ (ℝ × ℝ)) + inrL ∘ Ze := by ext q <;> simp [g, inrL]
    rw [hsplit, iteratedFDeriv_add_apply (ContinuousLinearMap.contDiff _ |>.contDiffAt)
      ((inrL.contDiff.comp hZe_cd).of_le (by exact_mod_cast hlk) |>.contDiffAt)]
    have h1 : ‖iteratedFDeriv ℝ l (⇑(ContinuousLinearMap.id ℝ (ℝ × ℝ))) q‖ ≤ 1 := by
      cases l with
      | zero => omega
      | succ l' =>
        cases l' with
        | zero =>
          rw [norm_iteratedFDeriv_one, ContinuousLinearMap.fderiv]
          exact ContinuousLinearMap.norm_id_le
        | succ l'' =>
          have h0 : iteratedFDeriv ℝ (l'' + 2) (⇑(ContinuousLinearMap.id ℝ (ℝ × ℝ))) q = 0 := by
            rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply]
            have hf : fderiv ℝ (⇑(ContinuousLinearMap.id ℝ (ℝ × ℝ))) = fun _ => ContinuousLinearMap.id ℝ (ℝ × ℝ) :=
              funext fun _ => ContinuousLinearMap.fderiv _
            rw [hf, iteratedFDeriv_const_of_ne (Nat.succ_ne_zero l''), Pi.zero_apply, map_zero]
          rw [h0, norm_zero]; exact zero_le_one
    have h2 : ‖iteratedFDeriv ℝ l (inrL ∘ Ze) q‖ ≤ C_ext := by
      rw [inrL.iteratedFDeriv_comp_left ((hZe_cd.of_le (by exact_mod_cast hlk)).contDiffAt) le_rfl]
      calc ‖inrL.compContinuousMultilinearMap (iteratedFDeriv ℝ l Ze q)‖
          ≤ ‖inrL‖ * ‖iteratedFDeriv ℝ l Ze q‖ := inrL.norm_compContinuousMultilinearMap_le _
        _ ≤ 1 * (C_ext * 1) := mul_le_mul hinr_n (hZe_bd l hlk q) (norm_nonneg _) zero_le_one
        _ = C_ext := by ring
    exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans (le_max_right _ _))
  refine cmLe_congr hP (fun q hq => by simp [g, hZe_eq q hq])
    (cmLe_of_contDiff hP (hG_cd.comp hg_cd) fun i hi q _ => ?_)
  have hle := norm_iteratedFDeriv_comp_le (𝕜 := ℝ) (n := i) (N := (k : ℕ))
    hG_cd hg_cd (by exact_mod_cast hi) q
    (fun l hl => hG_bd l (hl.trans hi) (g q))
    (fun l hl1 hli => (hg_deriv_bd l hl1 (hli.trans hi) q).trans (le_self_pow₀ hB1 (by omega)))
  have hfac : (i.factorial : ℝ) ≤ (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_le hi
  have hpow : B ^ i ≤ B ^ k := pow_le_pow_right₀ hB1 hi
  calc ‖iteratedFDeriv ℝ i (G ∘ g) q‖
      ≤ (i.factorial : ℝ) * MG * B ^ i := hle
    _ ≤ (k.factorial : ℝ) * MG * B ^ k := mul_le_mul (mul_le_mul_of_nonneg_right hfac hMG) hpow (by positivity) (by positivity)
    _ = C * MG := by dsimp only [C]; ring

/-- `CmLe P m` bound on `p ↦ divΦ lam Φ (p.1, p.2 + Z p)` from `FieldCmLe (m + 2) Φ ε` and `CmLe P m Z 1`. -/
lemma cmLe_divΦ {P : Profile} (hP : P.IsStrip) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (lam : ℝ) (Φ : ℝ × ℝ → ℝ × ℝ) (Z : ℝ × ℝ → ℝ) (ε : ℝ),
      0 ≤ ε → FieldCmLe (m + 2) Φ ε → CmLe P m Z 1 →
      CmLe P m (fun p => divΦ lam Φ (p.1, p.2 + Z p)) (C * (|lam| + 1) * ε) := by
  obtain ⟨C_c, hC_c_pos, hComp⟩ := cmLe_comp_graph hP m
  refine ⟨C_c, hC_c_pos, fun lam Φ Z ε hε hΦ hZ => ?_⟩
  let fstL : ℝ × ℝ →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ
  let sndL : ℝ × ℝ →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ ℝ ℝ
  let ev1 : ((ℝ × ℝ) →L[ℝ] ℝ × ℝ) →L[ℝ] ℝ := fstL.comp (ContinuousLinearMap.apply ℝ (ℝ × ℝ) (1, 0))
  let ev2 : ((ℝ × ℝ) →L[ℝ] ℝ × ℝ) →L[ℝ] ℝ := sndL.comp (ContinuousLinearMap.apply ℝ (ℝ × ℝ) (0, 1))
  have hev1_n : ‖ev1‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun L => by
    rw [one_mul]; change ‖(L (1, 0)).1‖ ≤ ‖L‖
    calc ‖(L (1, 0)).1‖ ≤ ‖L (1, 0)‖ := norm_fst_le _
      _ ≤ ‖L‖ * ‖((1 : ℝ), (0 : ℝ))‖ := L.le_opNorm _
      _ = ‖L‖ := by simp [Prod.norm_def]
  have hev2_n : ‖ev2‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun L => by
    rw [one_mul]; change ‖(L (0, 1)).2‖ ≤ ‖L‖
    calc ‖(L (0, 1)).2‖ ≤ ‖L (0, 1)‖ := norm_snd_le _
      _ ≤ ‖L‖ * ‖((0 : ℝ), (1 : ℝ))‖ := L.le_opNorm _
      _ = ‖L‖ := by simp [Prod.norm_def]
  have hfd_cd : ContDiff ℝ (m : ℕ) (fderiv ℝ Φ) := hΦ.1.fderiv_right (by norm_cast; omega)
  have hG_cd : ContDiff ℝ (m : ℕ) (divΦ lam Φ) :=
    (contDiff_const.mul (ev1.contDiff.comp hfd_cd)).add (ev2.contDiff.comp hfd_cd)
  have hG_bd : ∀ i ≤ m, ∀ z : ℝ × ℝ, ‖iteratedFDeriv ℝ i (divΦ lam Φ) z‖ ≤ (|lam| + 1) * ε := fun i hi z => by
    have heq : divΦ lam Φ = (fun w => lam • (ev1 ∘ fderiv ℝ Φ) w) + (ev2 ∘ fderiv ℝ Φ) := by
      ext w; simp [divΦ, ev1, ev2, fstL, sndL]
    rw [heq, iteratedFDeriv_add_apply
      (((ev1.contDiff.comp hfd_cd).const_smul lam).of_le (by exact_mod_cast hi) |>.contDiffAt)
      ((ev2.contDiff.comp hfd_cd).of_le (by exact_mod_cast hi) |>.contDiffAt),
      iteratedFDeriv_const_smul_apply' ((ev1.contDiff.comp hfd_cd).of_le (by exact_mod_cast hi) |>.contDiffAt)]
    have hfd_norm : ‖iteratedFDeriv ℝ i (fderiv ℝ Φ) z‖ = ‖iteratedFDeriv ℝ (i + 1) Φ z‖ := by
      rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply, LinearIsometryEquiv.norm_map]
    have h1 : ‖iteratedFDeriv ℝ i (ev1 ∘ fderiv ℝ Φ) z‖ ≤ ε := by
      rw [ev1.iteratedFDeriv_comp_left ((hfd_cd.of_le (by exact_mod_cast hi)).contDiffAt) le_rfl]
      calc ‖ev1.compContinuousMultilinearMap _‖
          ≤ ‖ev1‖ * ‖iteratedFDeriv ℝ i (fderiv ℝ Φ) z‖ := ev1.norm_compContinuousMultilinearMap_le _
        _ ≤ 1 * ‖iteratedFDeriv ℝ (i + 1) Φ z‖ := by rw [hfd_norm]; exact mul_le_mul_of_nonneg_right hev1_n (norm_nonneg _)
        _ = ‖iteratedFDeriv ℝ (i + 1) Φ z‖ := one_mul _
        _ ≤ ε := hΦ.2 (i + 1) (by omega) z
    have h2 : ‖iteratedFDeriv ℝ i (ev2 ∘ fderiv ℝ Φ) z‖ ≤ ε := by
      rw [ev2.iteratedFDeriv_comp_left ((hfd_cd.of_le (by exact_mod_cast hi)).contDiffAt) le_rfl]
      calc ‖ev2.compContinuousMultilinearMap _‖
          ≤ ‖ev2‖ * ‖iteratedFDeriv ℝ i (fderiv ℝ Φ) z‖ := ev2.norm_compContinuousMultilinearMap_le _
        _ ≤ 1 * ‖iteratedFDeriv ℝ (i + 1) Φ z‖ := by rw [hfd_norm]; exact mul_le_mul_of_nonneg_right hev2_n (norm_nonneg _)
        _ = ‖iteratedFDeriv ℝ (i + 1) Φ z‖ := one_mul _
        _ ≤ ε := hΦ.2 (i + 1) (by omega) z
    calc ‖lam • iteratedFDeriv ℝ i (ev1 ∘ fderiv ℝ Φ) z + iteratedFDeriv ℝ i (ev2 ∘ fderiv ℝ Φ) z‖
        ≤ |lam| * ‖iteratedFDeriv ℝ i (ev1 ∘ fderiv ℝ Φ) z‖ + ‖iteratedFDeriv ℝ i (ev2 ∘ fderiv ℝ Φ) z‖ := by
          simpa [norm_smul, Real.norm_eq_abs] using norm_add_le (lam • iteratedFDeriv ℝ i (ev1 ∘ fderiv ℝ Φ) z)
            (iteratedFDeriv ℝ i (ev2 ∘ fderiv ℝ Φ) z)
      _ ≤ |lam| * ε + ε := add_le_add (mul_le_mul_of_nonneg_left h1 (abs_nonneg lam)) h2
      _ = (|lam| + 1) * ε := by ring
  simpa only [mul_assoc] using hComp (divΦ lam Φ) Z ((|lam| + 1) * ε) (by positivity) hG_cd hG_bd hZ

/-! ### 2. `dxT` congruence, `L²` bound from `HmLe 0`, and `dxT` difference `H^i` bound -/

lemma dxT_congr_E (ϱ : GevreyBump) (k : Option ℝ) (lam : ℝ) {P : Profile} (hP : P.IsStrip)
    (Z : ℝ × ℝ → ℝ) {q₁ q₂ : ℝ × ℝ → ℝ} (hq : ∀ p : ℝ × ℝ, p.2 ∈ P.E → q₁ p = q₂ p) :
    dxT ϱ k lam P Z q₁ = dxT ϱ k lam P Z q₂ := by
  have hE_meas : MeasurableSet P.E := by rw [profile_E_eq_symE]; exact measurableSet_symE hP.lo_pos
  have hT : ∀ d : ℝ, Tcut ϱ d lam P Z q₁ = Tcut ϱ d lam P Z q₂ := fun d => by
    ext a; unfold Tcut; congr 1; ext x'
    exact setIntegral_congr_fun hE_meas fun y' hy' => by rw [hq (x', y') hy']
  cases k with
  | some d => ext a; dsimp only [dxT]; rw [hT d]
  | none => ext a; dsimp only [dxT]; simp_rw [hT]

/-- For a `PerX N`, `ContinuousOn` function `q` on `univ ×ˢ P.E`, `HmLe N P 0 q A` (`0 ≤ A`)
implies the classical `L²` integral bound `∫ p, q p ^ 2 ∂(cylMeasure N P) ≤ A ^ 2`. -/
lemma integral_sq_le_of_hmLe0 {P : Profile} (hP : P.IsStrip) {N : ℝ} (hN : 0 < N)
    {q : ℝ × ℝ → ℝ} {A : ℝ} (hA : 0 ≤ A) (hq_per : PerX N q)
    (hq_cont : ContinuousOn q (univ ×ˢ P.E)) (hq_hm : HmLe N P 0 q A) :
    ∫ p, q p ^ 2 ∂(cylMeasure N P) ≤ A ^ 2 := by
  have h2πN : 0 < 2 * π * N := by positivity
  have hE_eq : P.E = symE P.lo P.hi := profile_E_eq_symE P
  have hE_meas : MeasurableSet P.E := by rw [hE_eq]; exact measurableSet_symE hP.lo_pos
  have hK : IsCompact (Icc (0 : ℝ) (2 * π * N) ×ˢ P.E) := by
    rw [hE_eq]; exact isCompact_Icc.prod (isCompact_symE hP.lo_pos)
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn
    (hq_cont.mono (prod_mono (subset_univ _) subset_rfl))
  have hmeq : cylMeasure N P = volume.restrict (Ioc (0 : ℝ) (2 * π * N) ×ˢ P.E) := by
    rw [cylMeasure, Measure.prod_restrict, Measure.volume_eq_prod]
  have hfin : cylMeasure N P univ < ⊤ := by
    rw [hmeq, Measure.restrict_apply_univ, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc]
    refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
    rw [hE_eq]; exact (isCompact_symE hP.lo_pos).measure_lt_top
  have hmem : MemLp q 2 (cylMeas N P.lo P.hi) := by
    rw [← cylMeasure_eq_cylMeas N P]
    have : IsFiniteMeasure (cylMeasure N P) := ⟨hfin⟩
    refine MemLp.of_bound ?_ (max M 0) ?_
    · rw [hmeq]
      exact (hq_cont.mono (prod_mono (subset_univ _) subset_rfl)).aestronglyMeasurable
        (measurableSet_Ioc.prod hE_meas)
    · rw [hmeq]; filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod hE_meas)] with p hp
      exact (hM p ⟨Ioc_subset_Icc_self hp.1, hp.2⟩).trans (le_max_left _ _)
  have hw : HasWeakDxy N P.lo P.hi 0 0 q (hmem.toLp q) := fun ψ hψ => by
    have h0 : ∀ p, dxyRaw 0 0 ψ p = ψ p := fun p => by rw [← dxy_eq_dxyRaw]; exact Nonlinear.dxy_zero_zero ψ p
    simp only [h0, Nat.add_zero, pow_zero, one_mul]
    refine integral_congr_ae ?_
    filter_upwards [hmem.coeFn_toLp] with p hp; rw [hp]
  have hweak : weakL2Raw N P.lo P.hi 0 0 q ≤ ENNReal.ofReal A := by
    have h1 := hq_hm.2
    rw [hmSq_eq_raw] at h1
    have hsq_le : weakL2Raw N P.lo P.hi 0 0 q ^ 2 ≤ ENNReal.ofReal (A ^ 2) := by
      simpa [hmSqRaw] using h1
    rw [ENNReal.ofReal_pow hA] at hsq_le
    have hpow := ENNReal.rpow_le_rpow hsq_le (show (0 : ℝ) ≤ (1 / 2 : ℝ) by norm_num)
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul] at hpow
    simpa using hpow
  have hnorm_le : ‖hmem.toLp q‖ ≤ A :=
    Cyl.norm_toLp_le_of_hasWeakDxy_continuousOn hN hP.lo_pos hP.lo_lt_hi hA
      hq_per (by rw [← hE_eq]; exact hq_cont) hmem hw hweak
  have hint_sq : (∫ p, q p ^ 2 ∂(cylMeasure N P)) = ‖hmem.toLp q‖ ^ 2 := by
    rw [cylMeasure_eq_cylMeas N P, ← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hmem.coeFn_toLp] with p hp
    rw [hp, RCLike.inner_apply, conj_trivial, sq]
  rw [hint_sq]
  exact pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2

/-- Tail bound `HmLe N P i (dxT (some d) 1 P 0 q - dxT none 1 P 0 q) (C * A / d)` for ANY
`PerX N`, `ContDiffOn ℝ 1` function `q` with `HmLe N P 0 q A` (NO `ZeroExt` needed!). -/
lemma dxT_tail_hmLe (ϱ : GevreyBump) {P : Profile} (hP : P.IsStrip) (i : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {N d : ℝ}, 0 < N → max (4 * (P.hi + 1)) 12 ≤ d →
      ∀ {q : ℝ × ℝ → ℝ} {A : ℝ}, 0 ≤ A → PerX N q → ContDiffOn ℝ (1 : ℕ) q (univ ×ˢ P.E) →
      HmLe N P 0 q A →
      HmLe N P i (fun a => dxT ϱ (some d) 1 P (fun _ => 0) q a - dxT ϱ none 1 P (fun _ => 0) q a)
        (C * A / d) := by
  obtain ⟨C_dx, ε_dx, hC_dx_pos, hε_dx_pos, hDx⟩ :=
    TailDxT.tail_dxT_weak_bound ϱ hP.lo_pos hP.lo_lt_hi i
  refine ⟨((i + 1 : ℕ) : ℝ) * C_dx, by positivity, fun {N d} hN hd {q} {A} hA hq_per hq_cd1 hq_hm0 => ?_⟩
  have hE_eq : P.E = Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi := profile_E_eq_union hP
  have hd_pos : 0 < d := lt_of_lt_of_le (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 12) (le_max_right _ _)) hd
  have hL2 : ∫ p, q p ^ 2 ∂((volume.restrict (Ioc 0 (2 * π * N))).prod
      (volume.restrict (Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi))) ≤ A ^ 2 := by
    rw [← hE_eq]; exact integral_sq_le_of_hmLe0 hP hN hA hq_per hq_cd1.continuousOn hq_hm0
  have hres := hDx (Z := fun _ => 0) (δ := 0) hN hd (fun _ => rfl) hε_dx_pos.le
    contDiffOn_const (fun k _ p _ => by
      cases k with
      | zero => simp
      | succ k' => rw [iteratedFDerivWithin_const_of_ne (Nat.succ_ne_zero k'), Pi.zero_apply, norm_zero])
    hq_per (by rw [← hE_eq]; exact hq_cd1) hL2
  have hD_eq : ∀ d' a, deriv (fun x => ∫ x', ∫ y' in Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi,
      Gcut ϱ d' (x - x', a.2 - y' + (0 : ℝ) - 0) * q (x', y')) a.1 =
      dxT ϱ (some d') 1 P (fun _ => 0) q a := fun d' a => by
    dsimp only [dxT]; congr 1; ext x; unfold Tcut; simp only [← hE_eq, div_one, add_zero, sub_zero]
  have hDinf_eq : ∀ a, limUnder atTop (fun d' => deriv (fun x => ∫ x', ∫ y' in Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi,
      Gcut ϱ d' (x - x', a.2 - y' + (0 : ℝ) - 0) * q (x', y')) a.1) =
      dxT ϱ none 1 P (fun _ => 0) q a := fun a => by
    dsimp only [dxT]; congr 1; funext d'; exact hD_eq d' a
  have hfun_eq : (fun p => dxT ϱ (some d) 1 P (fun _ => 0) q p - dxT ϱ none 1 P (fun _ => 0) q p) =
      fun p => deriv (fun x => ∫ x', ∫ y' in Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi,
        Gcut ϱ d (x - x', p.2 - y' + (0 : ℝ) - 0) * q (x', y')) p.1 -
        limUnder atTop (fun d' => deriv (fun x => ∫ x', ∫ y' in Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi,
          Gcut ϱ d' (x - x', p.2 - y' + (0 : ℝ) - 0) * q (x', y')) p.1) :=
    funext fun p => by rw [hD_eq, hDinf_eq]
  rw [hfun_eq]
  refine ⟨by rw [cylMeasure, hE_eq]; exact hres.1, ?_⟩
  have hwl : ∀ a b : ℕ, a + b ≤ i →
      weakL2 N P a b (fun p => deriv (fun x => ∫ x', ∫ y' in Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi,
        Gcut ϱ d (x - x', p.2 - y' + (0 : ℝ) - 0) * q (x', y')) p.1 -
        limUnder atTop (fun d' => deriv (fun x => ∫ x', ∫ y' in Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi,
          Gcut ϱ d' (x - x', p.2 - y' + (0 : ℝ) - 0) * q (x', y')) p.1)) ≤
        ENNReal.ofReal (C_dx * A / d) := fun a b hab => by
    refine iSup_le fun ⟨ψ, hψ_test, hψ_L2⟩ => ?_
    refine ENNReal.ofReal_le_ofReal ?_
    have hbd := hres.2 a b hab ψ hψ_test.1 hψ_test.2.1 hψ_test.2.2 (by rw [← hE_eq]; exact hψ_L2)
    rw [abs_of_nonneg hA] at hbd
    simpa only [cylMeasure, hE_eq, dxy, TailDxT.dxyAux] using hbd
  unfold hmSq
  have hsum_le : ∑ a ∈ Finset.range (i + 1), ∑ b ∈ Finset.range (min i (i - a) + 1),
      weakL2 N P a b (fun p => deriv (fun x => ∫ x', ∫ y' in Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi,
        Gcut ϱ d (x - x', p.2 - y' + (0 : ℝ) - 0) * q (x', y')) p.1 -
        limUnder atTop (fun d' => deriv (fun x => ∫ x', ∫ y' in Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi,
          Gcut ϱ d' (x - x', p.2 - y' + (0 : ℝ) - 0) * q (x', y')) p.1)) ^ 2 ≤
      ∑ _a ∈ Finset.range (i + 1), ∑ _b ∈ Finset.range (i + 1), ENNReal.ofReal ((C_dx * A / d) ^ 2) := by
    refine Finset.sum_le_sum fun a ha => ?_
    have ha_le : a ≤ i := Nat.lt_succ_iff.1 (Finset.mem_range.1 ha)
    refine (Finset.sum_le_sum fun b hb => ?_).trans
      (Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_succ ((min_le_left i (i - a))))))
    have hb_le : b ≤ i - a := (Nat.lt_succ_iff.1 (Finset.mem_range.1 hb)).trans (min_le_right _ _)
    have hsq := pow_le_pow_left₀ (by simp) (hwl a b (by omega)) 2
    rwa [← ENNReal.ofReal_pow (by positivity) 2] at hsq
  refine hsum_le.trans ?_
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [← mul_assoc, ← Nat.cast_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  push_cast; exact le_of_eq (by ring)

/-- Combined `H^i` operator bound (`7 ≤ i ≤ m`) for `lam * (dxT k lam Z (P.p * g) - dxT none lam 0 (P.p * g))`
with `g = sobolevRep N P f`, rescaled via `K₀ = max 1 ⌈lam⌉` so `N' ≥ 1` and `√K₀` cancels completely! -/
theorem dxT_diff_hmLe (ϱ : GevreyBump) {P : Profile} (hP : P.IsStrip) (m : ℕ) (hm : 8 ≤ m) :
    ∃ C ε₀ d₀ : ℝ, 0 < C ∧ 0 < ε₀ ∧ 4 * (P.hi + 1) ≤ d₀ ∧
      ∀ (i : ℕ), (i = m - 1 ∨ i = m) →
      ∀ (N : ℕ) (lam : ℝ) (k : Option ℝ) (Z f : ℝ × ℝ → ℝ) (δt dinv A : ℝ),
        1 ≤ N → 0 < lam → KindOK d₀ k →
        (∀ d : ℝ, k = some d → 1 / d ≤ dinv) → 0 ≤ dinv →
        PerX N Z → 0 ≤ δt → δt ≤ ε₀ → CmLe P (m + 2) (fun p => Z (lam * p.1, p.2)) δt →
        PerX N f → 0 ≤ A → HmLe N P i f A →
        HmLe N P i (fun a => lam * (dxT ϱ k lam P Z (fun p => P.p p.2 * sobolevRep N P f p) a -
            dxT ϱ none lam P (fun _ => 0) (fun p => P.p p.2 * sobolevRep N P f p) a))
          (C * (max lam lam⁻¹) ^ m * (δt + dinv) * A) := by
  -- Instantiate `kernel_tbound`, `kernel_tbound_horizontal`, `dxT_tail_hmLe`, and `hmLe_p_mul` at `m - 1` and `m`:
  have hm1_7 : 7 ≤ m - 1 := by omega
  have hm_7 : 7 ≤ m := by omega
  obtain ⟨Ctb1, εtb1, dtb1, hεtb1, htb1⟩ := kernel_tbound ϱ P hP (m - 1) hm1_7 1 zero_lt_one
  obtain ⟨Ctb2, εtb2, dtb2, hεtb2, htb2⟩ := kernel_tbound ϱ P hP m hm_7 1 zero_lt_one
  obtain ⟨Ctbh1, εtbh1, dtbh1, hεtbh1, htbh1⟩ := kernel_tbound_horizontal ϱ P hP (m - 1) hm1_7 1 zero_lt_one
  obtain ⟨Ctbh2, εtbh2, dtbh2, hεtbh2, htbh2⟩ := kernel_tbound_horizontal ϱ P hP m hm_7 1 zero_lt_one
  obtain ⟨Ctail1, hCtail1, htail1⟩ := dxT_tail_hmLe ϱ hP (m - 1)
  obtain ⟨Ctail2, hCtail2, htail2⟩ := dxT_tail_hmLe ϱ hP m
  obtain ⟨Cp0, hCp0_pos, hCp0⟩ := hmLe_p_mul hP 0
  obtain ⟨Cp1, hCp1_pos, hCp1⟩ := hmLe_p_mul hP (m - 1)
  obtain ⟨Cp2, hCp2_pos, hCp2⟩ := hmLe_p_mul hP m
  let ε₀ : ℝ := min (stripExtSmallEps hP) (min (min εtb1 εtb2) (min εtbh1 εtbh2))
  have hε₀_pos : 0 < ε₀ := lt_min (stripExtSmallEps_pos hP) (lt_min (lt_min hεtb1 hεtb2) (lt_min hεtbh1 hεtbh2))
  let d₀ : ℝ := max (max (4 * (P.hi + 1)) 12) (max (max dtb1 dtb2) (max dtbh1 dtbh2))
  have hd₀_hi : 4 * (P.hi + 1) ≤ d₀ := (le_max_left _ _).trans (le_max_left _ _)
  let C_tb := max (max |Ctb1| |Ctb2|) 1
  let C_p := max (max Cp1 Cp2) Cp0
  let C_tail := max Ctail1 Ctail2
  let C : ℝ := C_tb * C_p * ((m : ℝ) + 1) + C_tail * C_p
  have hC_pos : 0 < C := by
    have h1 : 0 < C_tb := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have h2 : 0 < C_p := lt_of_lt_of_le hCp0_pos (le_max_right _ _)
    have h3 : 0 < C_tail := lt_of_lt_of_le hCtail1 (le_max_left _ _)
    positivity
  refine ⟨C, ε₀, d₀, hC_pos, hε₀_pos, hd₀_hi, fun i hi N lam k Z f δt dinv A hN hlam hk hdinv hdinv_nn
      hZ_per hδt_nn hδt_le hZt_Cm hf_per hA hf_hm => ?_⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hi_ge7 : 7 ≤ i := by omega
  have hi_le_m : i ≤ m := by omega
  -- Rescaling multiplier `K₀ := max 1 ⌈lam⌉` so `N' = K₀ * (N / lam) ≥ 1`:
  let K₀ : ℕ := max 1 (Nat.ceil lam)
  have hK₀ : 1 ≤ K₀ := le_max_left _ _
  have hK₀_pos : (0 : ℝ) < (K₀ : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hK₀)
  have hK₀_ge_lam : lam ≤ (K₀ : ℝ) := (Nat.le_ceil lam).trans (by exact_mod_cast (le_max_right 1 (Nat.ceil lam)))
  set N' : ℝ := (K₀ : ℝ) * ((N : ℝ) / lam)
  have hN'_ge1 : 1 ≤ N' := by
    dsimp only [N']
    have h1 : lam * (1 / lam) ≤ (K₀ : ℝ) * ((N : ℝ) / lam) :=
      mul_le_mul hK₀_ge_lam (div_le_div_of_nonneg_right hN1 hlam.le) (by positivity) hK₀_pos.le
    rwa [mul_one_div_cancel hlam.ne'] at h1
  have hN'_pos : 0 < N' := lt_of_lt_of_le zero_lt_one hN'_ge1
  let Zt : ℝ × ℝ → ℝ := fun p => Z (lam * p.1, p.2)
  have hZt_per : PerX N' Zt := fun p => by
    dsimp only [Zt, N']
    have harg : lam * (p.1 + 2 * π * ((K₀ : ℝ) * ((N : ℝ) / lam))) =
        lam * p.1 + ((K₀ : ℤ) : ℝ) * (2 * π * (N : ℝ)) := by push_cast; field_simp [hlam.ne']
    rw [harg]
    have hp : Function.Periodic (fun t => Z (t, p.2)) (2 * π * (N : ℝ)) := fun t => hZ_per (t, p.2)
    exact hp.int_mul (K₀ : ℤ) (lam * p.1)
  have hZt_Cm2 : CmLe P 2 Zt (stripExtSmallEps hP) :=
    cmLe_mono_C (hδt_le.trans (min_le_left _ _)) (cmLe_mono_order (by omega) hZt_Cm)
  have hZt_Cmi : CmLe P (i + 2) Zt δt := cmLe_mono_order (by omega) hZt_Cm
  have h0_Cm2 : CmLe P 2 (fun p => (fun _ : ℝ × ℝ => (0 : ℝ)) (lam * p.1, p.2)) (stripExtSmallEps hP) :=
    cmLe_zero (stripExtSmallEps_pos hP).le
  -- Canonical `C¹` representative `g = sobolevRep N P f` and `q = P.p * g`:
  let g := sobolevRep N P f
  have hf_hm2 : HmLe N P 2 f A := Nonlinear.HmLe_mono_m (by omega) hf_hm
  have hf_hm3 : HmLe N P 3 f A := Nonlinear.HmLe_mono_m (by omega) hf_hm
  have hg_per : PerX N g := (sobolevRep_spec hN hP hA hf_hm2).1
  have hg_cd1 : ContDiffOn ℝ (1 : ℕ) g (univ ×ˢ P.E) := sobolevRep_contDiffOn_one hN (by omega) hP hA hf_hm3
  have hg_hm : HmLe N P i g A := sobolevRep_hmLe hN hP (by omega) hA hf_hm
  let q : ℝ × ℝ → ℝ := fun p => P.p p.2 * g p
  have hq_per : PerX N q := fun p => by dsimp only [q]; rw [hg_per p]
  have hq_cd1 : ContDiffOn ℝ (1 : ℕ) q (univ ×ˢ P.E) :=
    ((profile_p_smooth hP).of_le (by simp) |>.comp contDiff_snd).contDiffOn.mul hg_cd1
  let qt : ℝ × ℝ → ℝ := fun p => q (lam * p.1, p.2)
  have hqt_per_base : PerX ((N : ℝ) / lam) qt := fun p => by
    dsimp only [qt]
    rw [show lam * (p.1 + 2 * π * ((N : ℝ) / lam)) = lam * p.1 + 2 * π * (N : ℝ) by field_simp [hlam.ne']]
    exact hq_per (lam * p.1, p.2)
  have hqt_per : PerX N' qt := fun p => by
    dsimp only [N']
    have harg : p.1 + 2 * π * ((K₀ : ℝ) * ((N : ℝ) / lam)) = p.1 + ((K₀ : ℤ) : ℝ) * (2 * π * ((N : ℝ) / lam)) := by
      push_cast; ring
    rw [harg]
    have hp : Function.Periodic (fun t => qt (t, p.2)) (2 * π * ((N : ℝ) / lam)) := fun t => hqt_per_base (t, p.2)
    exact hp.int_mul (K₀ : ℤ) p.1
  have hqt_cd1 : ContDiffOn ℝ (1 : ℕ) qt (univ ×ˢ P.E) :=
    hq_cd1.comp ((contDiff_const.mul contDiff_fst).prodMk contDiff_snd).contDiffOn fun p hp => ⟨trivial, hp.2⟩
  -- Step 1: Rescaling factors `s_i` and `r_i`, whose product is `≤ (max lam lam⁻¹) ^ m`!
  set s_i : ℝ := √(K₀ : ℝ) * max (lam ^ i / √lam) (1 / √lam)
  set r_i : ℝ := (√(K₀ : ℝ))⁻¹ * max (√lam) (√lam / lam ^ i)
  have hsr_le : r_i * s_i ≤ (max lam lam⁻¹) ^ m := by
    have hsqrtK : (√(K₀ : ℝ))⁻¹ * √(K₀ : ℝ) = 1 := inv_mul_cancel₀ (Real.sqrt_pos.2 hK₀_pos).ne'
    have hprod_eq : r_i * s_i = max (√lam) (√lam / lam ^ i) * max (lam ^ i / √lam) (1 / √lam) := by
      dsimp only [r_i, s_i]
      calc (√(K₀ : ℝ))⁻¹ * max (√lam) (√lam / lam ^ i) * (√(K₀ : ℝ) * max (lam ^ i / √lam) (1 / √lam))
          = ((√(K₀ : ℝ))⁻¹ * √(K₀ : ℝ)) * (max (√lam) (√lam / lam ^ i) * max (lam ^ i / √lam) (1 / √lam)) := by ring
        _ = _ := by rw [hsqrtK, one_mul]
    rw [hprod_eq]
    have hge1 : 1 ≤ max lam lam⁻¹ := by
      rcases le_total lam 1 with hle | hge
      · exact (one_le_inv₀ hlam |>.2 hle).trans (le_max_right _ _)
      · exact hge.trans (le_max_left _ _)
    have hpow_le : (max lam lam⁻¹) ^ i ≤ (max lam lam⁻¹) ^ m := pow_le_pow_right₀ hge1 hi_le_m
    refine le_trans ?_ hpow_le
    rcases le_total lam 1 with hle | hge
    · have hpow1 : lam ^ i ≤ 1 := pow_le_one₀ hlam.le hle
      have hmax1 : max (√lam) (√lam / lam ^ i) = √lam / lam ^ i :=
        max_eq_right (le_div_iff₀ (pow_pos hlam i) |>.2 (by nlinarith [Real.sqrt_nonneg lam]))
      have hmax2 : max (lam ^ i / √lam) (1 / √lam) = 1 / √lam :=
        max_eq_right (div_le_div_of_nonneg_right hpow1 (Real.sqrt_nonneg lam))
      rw [hmax1, hmax2]
      have heq : √lam / lam ^ i * (1 / √lam) = lam⁻¹ ^ i := by
        rw [inv_pow]; field_simp [(Real.sqrt_pos.2 hlam).ne', (pow_pos hlam i).ne']
      rw [heq]
      exact pow_le_pow_left₀ (by positivity) (le_max_right lam lam⁻¹) i
    · have hpow1 : 1 ≤ lam ^ i := one_le_pow₀ hge
      have hmax1 : max (√lam) (√lam / lam ^ i) = √lam :=
        max_eq_left (div_le_self (Real.sqrt_nonneg lam) hpow1)
      have hmax2 : max (lam ^ i / √lam) (1 / √lam) = lam ^ i / √lam :=
        max_eq_left (div_le_div_of_nonneg_right hpow1 (Real.sqrt_nonneg lam))
      rw [hmax1, hmax2]
      have heq : √lam * (lam ^ i / √lam) = lam ^ i := by field_simp [(Real.sqrt_pos.2 hlam).ne']
      rw [heq]
      exact pow_le_pow_left₀ hlam.le (le_max_left lam lam⁻¹) i
  -- Step 2: `HmLe N' P i` for Term 1 (`dxT k 1 P Zt qt - dxT k 1 P 0 qt`) via `fourierTrunc` + `kernel_tbound` + `kernel_tbound_horizontal`!
  let F1 : ℝ × ℝ → ℝ := fun a => dxT ϱ k 1 P Zt qt a - dxT ϱ k 1 P (fun _ => 0) qt a
  have hF1_per : PerX ((N : ℝ) / lam) F1 := fun a => by
    dsimp only [F1]
    have hZt_per_base : PerX ((N : ℝ) / lam) Zt := fun p => by
      dsimp only [Zt]
      rw [show lam * (p.1 + 2 * π * ((N : ℝ) / lam)) = lam * p.1 + 2 * π * (N : ℝ) by field_simp [hlam.ne']]
      exact hZ_per (lam * p.1, p.2)
    rw [dxT_perX ϱ k 1 ((N : ℝ) / lam) P hZt_per_base hqt_per_base a,
      dxT_perX ϱ k 1 ((N : ℝ) / lam) P (fun _ => rfl) hqt_per_base a]
  have hF1_hm : HmLe N' P i F1 (C_tb * δt * (s_i * (C_p * ((m : ℝ) + 1) * A))) := by
    have hF1_cont : ContinuousOn F1 (univ ×ˢ P.E) := by
      have hk4 : KindOK (4 * (P.hi + 1)) k := by
        cases k with
        | none => trivial
        | some d => exact hd₀_hi.trans hk
      have h1 := dxT_continuousOn_of_c1 ϱ hP hN'_pos zero_lt_one (Z := Zt)
        (by simpa only [one_mul, Prod.mk.eta] using hZt_Cm2) hqt_per hqt_cd1 hk4
      have h2 := dxT_continuousOn_of_c1 ϱ hP hN'_pos zero_lt_one (Z := fun _ => 0)
        (cmLe_zero (stripExtSmallEps_pos hP).le) hqt_per hqt_cd1 hk4
      exact h1.sub h2
    have hF1_int : Integrable F1 (cylMeasure N' P) := by
      have hK : IsCompact (Icc (0 : ℝ) (2 * π * N') ×ˢ P.E) := by
        rw [profile_E_eq_symE]; exact isCompact_Icc.prod (isCompact_symE hP.lo_pos)
      have hmeq : cylMeasure N' P = volume.restrict (Ioc (0 : ℝ) (2 * π * N') ×ˢ P.E) := by
        rw [cylMeasure, Measure.prod_restrict, Measure.volume_eq_prod]
      rw [hmeq]
      exact (hF1_cont.mono (prod_mono (subset_univ _) subset_rfl)).integrableOn_compact hK
        |>.mono_set (prod_mono Ioc_subset_Icc_self subset_rfl)
    -- Fourier-truncate `g`: `gK = fourierTrunc N P K f`, `qK = P.p * gK`, `qtK(X, y) = qK(lam * X, y)`!
    let qK : ℕ → ℝ × ℝ → ℝ := fun K p => P.p p.2 * fourierTrunc N P K f p
    let qtK : ℕ → ℝ × ℝ → ℝ := fun K p => qK K (lam * p.1, p.2)
    let fn : ℕ → ℝ × ℝ → ℝ := fun K a => dxT ϱ k 1 P Zt (qtK K) a - dxT ϱ k 1 P (fun _ => 0) (qtK K) a
    have hfn_bd : ∀ K : ℕ, HmLe N' P i (fn K) (C_tb * δt * (s_i * (C_p * ((m : ℝ) + 1) * A))) := fun K => by
      have hft := fourierTrunc_props hN (by omega) hP K hA hf_hm
      have hqK_per : PerX N (qK K) := fun p => by dsimp only [qK]; rw [hft.1 p]
      have hqK_ze : ZeroExt P i (qK K) := zeroExt_p_mul hP i hft.2.1
      have hs_nn : 0 ≤ s_i := mul_nonneg (Real.sqrt_nonneg _) (le_trans (by positivity) (le_max_right _ _))
      have hCp_nn : 0 ≤ C_p := le_trans hCp0_pos.le (le_max_right _ _)
      have hqK_hm : HmLe N P i (qK K) (C_p * ((m : ℝ) + 1) * A) := by
        cases hi with
        | inl hi_eq =>
          subst hi_eq
          refine Nonlinear.HmLe_mono_C (by positivity) ?_ (hCp1 N (fourierTrunc N P K f) (((m - 1 + 1 : ℕ) : ℝ) * A) hN_pos (by positivity) hft.2.2.1)
          have h1 : Cp1 ≤ C_p := (le_max_left Cp1 Cp2).trans (le_max_left _ _)
          have h2 : ((m - 1 + 1 : ℕ) : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast (by omega : m - 1 + 1 ≤ m + 1)
          have h3 : Cp1 * (((m - 1 + 1 : ℕ) : ℝ) * A) ≤ C_p * (((m : ℝ) + 1) * A) :=
            mul_le_mul h1 (mul_le_mul_of_nonneg_right h2 hA) (by positivity) (le_trans hCp1_pos.le h1)
          linarith
        | inr hi_eq =>
          subst hi_eq
          refine Nonlinear.HmLe_mono_C (by positivity) ?_ (hCp2 N (fourierTrunc N P K f) (((i + 1 : ℕ) : ℝ) * A) hN_pos (by positivity) hft.2.2.1)
          have h1 : Cp2 ≤ C_p := (le_max_right Cp1 Cp2).trans (le_max_left _ _)
          have h2 : ((i + 1 : ℕ) : ℝ) = (i : ℝ) + 1 := by push_cast; ring
          rw [h2]
          calc Cp2 * (((i : ℝ) + 1) * A) ≤ C_p * (((i : ℝ) + 1) * A) :=
                mul_le_mul_of_nonneg_right h1 (by positivity)
            _ = C_p * ((i : ℝ) + 1) * A := by ring
      have hqtK_per : PerX N' (qtK K) := fun p => by
        dsimp only [qtK, N']
        have harg : lam * (p.1 + 2 * π * ((K₀ : ℝ) * ((N : ℝ) / lam))) =
            lam * p.1 + ((K₀ : ℤ) : ℝ) * (2 * π * (N : ℝ)) := by push_cast; field_simp [hlam.ne']
        rw [harg]
        have hp : Function.Periodic (fun t => qK K (t, p.2)) (2 * π * (N : ℝ)) := fun t => hqK_per (t, p.2)
        exact hp.int_mul (K₀ : ℤ) (lam * p.1)
      have hqtK_ze : ZeroExt P i (qtK K) := zeroExt_scaleX hP lam hqK_ze
      have hqtK_hm : HmLe N' P i (qtK K) (s_i * (C_p * ((m : ℝ) + 1) * A)) :=
        hmLeJ_rescale_up hP hN_pos hlam hK₀ hqK_per hqK_hm
      cases hi with
      | inl hi_eq =>
        subst hi_eq
        have hkb := htb1 N' k hN'_ge1 (by cases k <;> [trivial; exact ((le_max_left _ _).trans (le_max_left _ _)).trans ((le_max_right _ _).trans hk)])
          Zt (qtK K) δt (s_i * (C_p * ((m : ℝ) + 1) * A)) (m - 1) hZt_per
          (hδt_le.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))) hZt_Cmi
          hqtK_per hqtK_ze le_rfl hqtK_hm
        refine Nonlinear.HmLe_mono_sq ?_ hkb
        have h1' : |Ctb1| ≤ C_tb := (le_max_left |Ctb1| |Ctb2|).trans (le_max_left _ _)
        have h2 : 0 ≤ δt * (s_i * (C_p * ((m : ℝ) + 1) * A)) := by positivity
        rw [mul_assoc Ctb1, mul_assoc C_tb, ← sq_abs (Ctb1 * _)]
        exact pow_le_pow_left₀ (abs_nonneg _) (by rw [abs_mul, abs_of_nonneg h2]; exact mul_le_mul_of_nonneg_right h1' h2) 2
      | inr hi_eq =>
        subst hi_eq
        have hkb := htb2 N' k hN'_ge1 (by cases k <;> [trivial; exact ((le_max_right _ _).trans (le_max_left _ _)).trans ((le_max_right _ _).trans hk)])
          Zt (qtK K) δt (s_i * (C_p * ((i : ℝ) + 1) * A)) i hZt_per
          (hδt_le.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))) hZt_Cmi
          hqtK_per hqtK_ze le_rfl hqtK_hm
        refine Nonlinear.HmLe_mono_sq ?_ hkb
        have h1' : |Ctb2| ≤ C_tb := (le_max_right |Ctb1| |Ctb2|).trans (le_max_left _ _)
        have h2 : 0 ≤ δt * (s_i * (C_p * ((i : ℝ) + 1) * A)) := by positivity
        rw [mul_assoc Ctb2, mul_assoc C_tb, ← sq_abs (Ctb2 * _)]
        exact pow_le_pow_left₀ (abs_nonneg _) (by rw [abs_mul, abs_of_nonneg h2]; exact mul_le_mul_of_nonneg_right h1' h2) 2
    -- `H^0` convergence `fn K - F1 → 0` via `kernel_tbound_horizontal` at order `0`!
    set C_tbh := max (max |Ctbh1| |Ctbh2|) 1
    set s_0 : ℝ := √(K₀ : ℝ) * max (lam ^ 0 / √lam) (1 / √lam)
    let ε_seq : ℕ → ℝ := fun K => C_tbh * δt * (s_0 * (Cp0 * ((N : ℝ) / ((K : ℝ) + 1) * A)))
    have hε_nn : ∀ K, 0 ≤ ε_seq K := fun K => by
      have h1 : 0 < C_tbh := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
      have h2 : 0 ≤ s_0 := mul_nonneg (Real.sqrt_nonneg _) (le_trans (by positivity) (le_max_right _ _))
      dsimp only [ε_seq]; positivity
    have hε_lim : Tendsto ε_seq atTop (𝓝 0) := by
      have h1 : Tendsto (fun K : ℕ => ((K : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have heq : ε_seq = fun K : ℕ => (C_tbh * δt * s_0 * Cp0 * (N : ℝ) * A) * ((K : ℝ) + 1)⁻¹ := by
        ext K; dsimp only [ε_seq]; ring
      rw [heq]; simpa only [mul_zero] using h1.const_mul (C_tbh * δt * s_0 * Cp0 * (N : ℝ) * A)
    refine Nonlinear.HmLe_of_HmLe0_tendsto hF1_int hfn_bd hε_nn hε_lim fun K => ?_
    have hft := fourierTrunc_props hN (by omega) hP K hA hf_hm
    have hdiff_q_per : PerX N (fun p => qK K p - q p) := fun p => by
      dsimp only [qK, q]; rw [hft.1 p, hg_per p]
    have hdiff_q_hm0 : HmLe N P 0 (fun p => qK K p - q p) (Cp0 * ((N : ℝ) / ((K : ℝ) + 1) * A)) := by
      have heq : (fun p => qK K p - q p) = fun p => P.p p.2 * (fourierTrunc N P K f p - g p) := by
        ext p; dsimp only [qK, q]; ring
      rw [heq]
      have hfg0 : HmLe N P 0 (fun p => fourierTrunc N P K f p - g p) ((N : ℝ) / ((K : ℝ) + 1) * A) := by
        refine hmLeJ_congr_ae ?_ hft.2.2.2
        filter_upwards [(sobolevRep_spec hN hP hA hf_hm2).2.2.2] with p hp
        dsimp only [g]; rw [hp]
      exact hCp0 N _ _ hN_pos (by positivity) hfg0
    have hdiff_qt_per : PerX N' (fun p => qtK K p - qt p) := fun p => by
      dsimp only [qtK, qt, N']
      have harg : lam * (p.1 + 2 * π * ((K₀ : ℝ) * ((N : ℝ) / lam))) =
          lam * p.1 + ((K₀ : ℤ) : ℝ) * (2 * π * (N : ℝ)) := by push_cast; field_simp [hlam.ne']
      rw [harg]
      have hp : Function.Periodic (fun t => qK K (t, p.2) - q (t, p.2)) (2 * π * (N : ℝ)) := fun t => hdiff_q_per (t, p.2)
      exact hp.int_mul (K₀ : ℤ) (lam * p.1)
    have hdiff_qt_hm0 : HmLe N' P 0 (fun p => qtK K p - qt p) (s_0 * (Cp0 * ((N : ℝ) / ((K : ℝ) + 1) * A))) :=
      hmLeJ_rescale_up hP hN_pos hlam hK₀ hdiff_q_per hdiff_q_hm0
    have hqtK_cd1 : ContDiffOn ℝ (1 : ℕ) (qtK K) (univ ×ˢ P.E) := by
      have hqK_cd1 : ContDiffOn ℝ (1 : ℕ) (qK K) (univ ×ˢ P.E) :=
        ((profile_p_smooth hP).of_le (by simp) |>.comp contDiff_snd).contDiffOn.mul (hft.2.1.of_le (by exact_mod_cast (by omega : 1 ≤ i - 1)))
      exact hqK_cd1.comp ((contDiff_const.mul contDiff_fst).prodMk contDiff_snd).contDiffOn fun p hp => ⟨trivial, hp.2⟩
    have hqtK_per : PerX N' (qtK K) := fun p => by
      dsimp only [qtK, N']
      have harg : lam * (p.1 + 2 * π * ((K₀ : ℝ) * ((N : ℝ) / lam))) =
          lam * p.1 + ((K₀ : ℤ) : ℝ) * (2 * π * (N : ℝ)) := by push_cast; field_simp [hlam.ne']
      rw [harg]
      have hp : Function.Periodic (fun t => qK K (t, p.2)) (2 * π * (N : ℝ)) := fun t => by dsimp only [qK]; rw [hft.1 (t, p.2)]
      exact hp.int_mul (K₀ : ℤ) (lam * p.1)
    have hlin_diff : ∀ a : ℝ × ℝ, a.2 ∈ P.E →
        fn K a - F1 a =
          dxT ϱ k 1 P Zt (fun p => qtK K p - qt p) a -
          dxT ϱ k 1 P (fun _ => 0) (fun p => qtK K p - qt p) a := fun a haE => by
      have hk4 : KindOK (4 * (P.hi + 1)) k := by cases k <;> [trivial; exact hd₀_hi.trans hk]
      have hsub_eq : (fun p => qtK K p - qt p) = fun p => qtK K p + (-1 : ℝ) * qt p := funext fun _ => by ring
      rw [hsub_eq]
      have h1 := (dxT_props_of_c1 ϱ hP hN'_pos zero_lt_one (Z := Zt) (by simpa only [one_mul, Prod.mk.eta] using hZt_Cm2)).2
        hqtK_per hqtK_cd1 hqt_per hqt_cd1 k hk4 (-1) haE
      have h2 := (dxT_props_of_c1 ϱ hP hN'_pos zero_lt_one (Z := fun _ => 0) (cmLe_zero (stripExtSmallEps_pos hP).le)).2
        hqtK_per hqtK_cd1 hqt_per hqt_cd1 k hk4 (-1) haE
      dsimp only [fn, F1]; linarith
    have hkb0 : HmLe N' P 0 (fun a => dxT ϱ k 1 P Zt (fun p => qtK K p - qt p) a -
        dxT ϱ k 1 P (fun _ => 0) (fun p => qtK K p - qt p) a) (ε_seq K) := by
      have hs0_nn : 0 ≤ s_0 := mul_nonneg (Real.sqrt_nonneg _) (le_trans (by positivity) (le_max_right _ _))
      have h2 : 0 ≤ δt * (s_0 * (Cp0 * ((N : ℝ) / ((K : ℝ) + 1) * A))) := by positivity
      cases hi with
      | inl hi_eq =>
        subst hi_eq
        have hkb := htbh1 N' k hN'_ge1 (by cases k <;> [trivial; exact ((le_max_left _ _).trans (le_max_right _ _)).trans ((le_max_right _ _).trans hk)])
          Zt (fun p => qtK K p - qt p) δt (s_0 * (Cp0 * ((N : ℝ) / ((K : ℝ) + 1) * A))) 0 hZt_per
          (hδt_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))) hZt_Cmi
          hdiff_qt_per (Nat.zero_le _) hdiff_qt_hm0
        refine Nonlinear.HmLe_mono_sq ?_ hkb
        have h1 : |Ctbh1| ≤ C_tbh := (le_max_left |Ctbh1| |Ctbh2|).trans (le_max_left _ _)
        dsimp only [ε_seq]
        rw [mul_assoc Ctbh1, mul_assoc C_tbh, ← sq_abs (Ctbh1 * _)]
        exact pow_le_pow_left₀ (abs_nonneg _) (by rw [abs_mul, abs_of_nonneg h2]; exact mul_le_mul_of_nonneg_right h1 h2) 2
      | inr hi_eq =>
        subst hi_eq
        have hkb := htbh2 N' k hN'_ge1 (by cases k <;> [trivial; exact ((le_max_right _ _).trans (le_max_right _ _)).trans ((le_max_right _ _).trans hk)])
          Zt (fun p => qtK K p - qt p) δt (s_0 * (Cp0 * ((N : ℝ) / ((K : ℝ) + 1) * A))) 0 hZt_per
          (hδt_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))) hZt_Cmi
          hdiff_qt_per (Nat.zero_le _) hdiff_qt_hm0
        refine Nonlinear.HmLe_mono_sq ?_ hkb
        have h1 : |Ctbh2| ≤ C_tbh := (le_max_right |Ctbh1| |Ctbh2|).trans (le_max_left _ _)
        dsimp only [ε_seq]
        rw [mul_assoc Ctbh2, mul_assoc C_tbh, ← sq_abs (Ctbh2 * _)]
        exact pow_le_pow_left₀ (abs_nonneg _) (by rw [abs_mul, abs_of_nonneg h2]; exact mul_le_mul_of_nonneg_right h1 h2) 2
    exact Nonlinear.HmLe_congr_E (fun a ha => (hlin_diff a ha).symm) hkb0
  -- Step 3: `HmLe N' P i` for Term 2 (`dxT k 1 P 0 qt - dxT none 1 P 0 qt`) via `dxT_tail_hmLe`!
  let F2 : ℝ × ℝ → ℝ := fun a => dxT ϱ k 1 P (fun _ => 0) qt a - dxT ϱ none 1 P (fun _ => 0) qt a
  have hF2_per : PerX ((N : ℝ) / lam) F2 := fun a => by
    dsimp only [F2]
    rw [dxT_perX ϱ k 1 ((N : ℝ) / lam) P (fun _ => rfl) hqt_per_base a,
      dxT_perX ϱ none 1 ((N : ℝ) / lam) P (fun _ => rfl) hqt_per_base a]
  have hF2_hm : HmLe N' P i F2 (C_tail * (s_i * (C_p * A)) * dinv) := by
    cases k with
    | none =>
      have h0 : F2 = fun _ => 0 := funext fun a => sub_self _
      rw [h0]; exact Nonlinear.HmLe_zero_fun N' P i _
    | some d =>
      have hd_max : max (4 * (P.hi + 1)) 12 ≤ d := (le_max_left _ _).trans hk
      have hq_hm0 : HmLe N P 0 q (C_p * A) := by
        refine Nonlinear.HmLe_mono_C (by positivity) ?_ (hCp0 N g A hN_pos hA (Nonlinear.HmLe_mono_m (Nat.zero_le i) hg_hm))
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) hA
      have hqt_hm0 : HmLe N' P 0 qt (s_i * (C_p * A)) := by
        have hup := hmLeJ_rescale_up hP hN_pos hlam hK₀ hq_per hq_hm0
        have hCpA : 0 ≤ C_p * A := mul_nonneg (le_trans hCp0_pos.le (le_max_right _ _)) hA
        refine Nonlinear.HmLe_mono_C (by
          have : 0 ≤ max (lam ^ 0 / √lam) (1 / √lam) := le_trans (by positivity) (le_max_right _ _)
          positivity) ?_ hup
        have h1 : max (lam ^ 0 / √lam) (1 / √lam) ≤ max (lam ^ i / √lam) (1 / √lam) := by
          simp only [pow_zero]; exact max_le (le_max_right _ _) (le_max_right _ _)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)) hCpA
      have hs_nn : 0 ≤ s_i := mul_nonneg (Real.sqrt_nonneg _) (le_trans (by positivity) (le_max_right _ _))
      have hCpA : 0 ≤ C_p * A := mul_nonneg (le_trans hCp0_pos.le (le_max_right _ _)) hA
      have hd_inv : 1 / d ≤ dinv := hdinv d rfl
      have hd_pos : 0 < d := lt_of_lt_of_le (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 12) (le_max_right _ _)) hd_max
      cases hi with
      | inl hi_eq =>
        subst hi_eq
        have ht := htail1 hN'_pos hd_max (mul_nonneg hs_nn hCpA) hqt_per hqt_cd1 hqt_hm0
        refine Nonlinear.HmLe_mono_C (by positivity) ?_ ht
        have h1 : Ctail1 ≤ C_tail := le_max_left _ _
        have h2 : Ctail1 * (s_i * (C_p * A)) / d = Ctail1 * (s_i * (C_p * A)) * (1 / d) := by ring
        rw [h2]
        exact mul_le_mul (mul_le_mul_of_nonneg_right h1 (mul_nonneg hs_nn hCpA)) hd_inv
          (by positivity) (mul_nonneg (le_trans hCtail1.le h1) (mul_nonneg hs_nn hCpA))
      | inr hi_eq =>
        subst hi_eq
        have ht := htail2 hN'_pos hd_max (mul_nonneg hs_nn hCpA) hqt_per hqt_cd1 hqt_hm0
        refine Nonlinear.HmLe_mono_C (by positivity) ?_ ht
        have h1 : Ctail2 ≤ C_tail := le_max_right _ _
        have h2 : Ctail2 * (s_i * (C_p * A)) / d = Ctail2 * (s_i * (C_p * A)) * (1 / d) := by ring
        rw [h2]
        exact mul_le_mul (mul_le_mul_of_nonneg_right h1 (mul_nonneg hs_nn hCpA)) hd_inv
          (by positivity) (mul_nonneg (le_trans hCtail2.le h1) (mul_nonneg hs_nn hCpA))
  -- Step 4: Add `F1 + F2`, rescale down from `N'` to `N`, and simplify constants!
  have hF12_hm : HmLe N' P i (fun a => F1 a + F2 a)
      (s_i * (C * (δt + dinv) * A)) := by
    have hs_nn : 0 ≤ s_i := mul_nonneg (Real.sqrt_nonneg _) (le_trans (by positivity) (le_max_right _ _))
    have hCtb_nn : 0 ≤ C_tb := le_trans zero_le_one (le_max_right _ _)
    have hCp_nn : 0 ≤ C_p := le_trans hCp0_pos.le (le_max_right _ _)
    have hCt_nn : 0 ≤ C_tail := le_trans hCtail1.le (le_max_left _ _)
    have hadd := Nonlinear.HmLe_add (by positivity) (by positivity) hF1_hm hF2_hm
    refine Nonlinear.HmLe_mono_C (by positivity) ?_ hadd
    have hC_eq : C = C_tb * C_p * ((m : ℝ) + 1) + C_tail * C_p := rfl
    rw [hC_eq]
    have h1 : C_tb * δt * (s_i * (C_p * ((m : ℝ) + 1) * A)) + C_tail * (s_i * (C_p * A)) * dinv =
        s_i * (C_tb * C_p * ((m : ℝ) + 1) * δt * A + C_tail * C_p * dinv * A) := by ring
    rw [h1]
    refine mul_le_mul_of_nonneg_left ?_ hs_nn
    have hrem : 0 ≤ C_tb * C_p * ((m : ℝ) + 1) * dinv * A + C_tail * C_p * δt * A := by positivity
    linarith
  have hdown := hmLeJ_rescale_down hP hN_pos hlam hK₀ (fun a => by rw [hF1_per a, hF2_per a]) hF12_hm
  have hdown_bd : HmLe N P i (fun a => (F1 (a.1 / lam, a.2) + F2 (a.1 / lam, a.2)))
      (C * (max lam lam⁻¹) ^ m * (δt + dinv) * A) := by
    have hr_nn : 0 ≤ r_i := mul_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)) (le_trans (Real.sqrt_nonneg _) (le_max_left _ _))
    have hs_nn : 0 ≤ s_i := mul_nonneg (Real.sqrt_nonneg _) (le_trans (by positivity) (le_max_right _ _))
    refine Nonlinear.HmLe_mono_C (by positivity) ?_ hdown
    have hnn : 0 ≤ C * (δt + dinv) * A := by positivity
    calc r_i * (s_i * (C * (δt + dinv) * A))
        = (r_i * s_i) * (C * (δt + dinv) * A) := by ring
      _ ≤ (max lam lam⁻¹) ^ m * (C * (δt + dinv) * A) := mul_le_mul_of_nonneg_right hsr_le hnn
      _ = C * (max lam lam⁻¹) ^ m * (δt + dinv) * A := by ring
  have hscale_eq : ∀ a : ℝ × ℝ, a.2 ∈ P.E →
      lam * (dxT ϱ k lam P Z q a - dxT ϱ none lam P (fun _ => 0) q a) =
        F1 (a.1 / lam, a.2) + F2 (a.1 / lam, a.2) := fun a haE => by
    have h1 := ((dxT_props_of_c1 ϱ hP hN_pos hlam hZt_Cm2).1 hq_per hq_cd1 haE).2.2 k
    have h2 := ((dxT_props_of_c1 ϱ hP hN_pos hlam (Z := fun _ => 0) h0_Cm2).1 hq_per hq_cd1 haE).2.2 none
    dsimp only [F1, F2, Zt, qt]
    linarith
  exact Nonlinear.HmLe_congr_E (fun a ha => (hscale_eq a ha).symm) hdown_bd

/-! ### 3. Main theorem: `SQG.NonlinClose.linF_early_core` -/

private lemma divΦ_perX {N lam : ℝ} {Φ : ℝ × ℝ → ℝ × ℝ} {Z : ℝ × ℝ → ℝ}
    (hΦ_d : Differentiable ℝ Φ) (hΦ_per : PerX N Φ) (hZ_per : PerX N Z) :
    PerX N (fun p => divΦ lam Φ (p.1, p.2 + Z p)) := fun p => by
  dsimp only [divΦ]
  rw [hZ_per p]
  have hshift : Φ ∘ (fun q : ℝ × ℝ => (q.1 + 2 * π * N, q.2)) = Φ := funext fun q => hΦ_per q
  have hd1 := (hΦ_d (p.1 + 2 * π * N, p.2 + Z p)).hasFDerivAt.comp (p.1, p.2 + Z p)
    (((hasFDerivAt_fst (𝕜 := ℝ)).add_const (2 * π * N)).prodMk (hasFDerivAt_snd (𝕜 := ℝ)))
  have hL : (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ) =
      ContinuousLinearMap.id ℝ (ℝ × ℝ) := by ext <;> simp
  rw [hL, ContinuousLinearMap.comp_id, hshift] at hd1
  rw [← hd1.fderiv]

private lemma graphOK_of_cmLe_small {P : Profile} (hP : P.IsStrip) {m : ℕ} (hm : 1 ≤ m)
    {Z : ℝ × ℝ → ℝ} {ε : ℝ} (hε : 0 ≤ ε) (hε_lo : ε ≤ P.lo / 2) (hε_half : ε ≤ 1 / 2)
    (hCm : CmLe P m Z ε) : GraphOK P Z := by
  refine ⟨fun x y hy => ?_, fun x y hy y' hy' hprod => ?_⟩
  · have := hCm.2 0 (Nat.zero_le _) (x, y) ⟨trivial, hy⟩
    rw [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs] at this
    exact this.trans hε_lo
  · by_cases hyeq : y = y'
    · subst hyeq; simp
    have hlt : min y y' < max y y' := by
      rcases lt_or_gt_of_ne hyeq with h | h
      · rw [min_eq_left h.le, max_eq_right h.le]; exact h
      · rw [min_eq_right h.le, max_eq_left h.le]; exact h
    have hE_eq := profile_E_eq_union hP
    have hseg : Icc (min y y') (max y y') ⊆ P.E := by
      rw [hE_eq] at hy hy' ⊢
      rcases hy with hy1 | hy2 <;> rcases hy' with hy1' | hy2'
      · exact (Icc_subset_Icc (le_min hy1.1 hy1'.1) (max_le hy1.2 hy1'.2)).trans subset_union_left
      · exfalso; have : y * y' < 0 := mul_neg_of_neg_of_pos (by linarith [hy1.2, hP.lo_pos]) (by linarith [hy2'.1, hP.lo_pos]); linarith
      · exfalso; have : y * y' < 0 := mul_neg_of_pos_of_neg (by linarith [hy2.1, hP.lo_pos]) (by linarith [hy1'.2, hP.lo_pos]); linarith
      · exact (Icc_subset_Icc (le_min hy2.1 hy2'.1) (max_le hy2.2 hy2'.2)).trans subset_union_right
    have hZ_y_cd : ContDiffOn ℝ (1 : ℕ) (fun t => Z (x, t)) (Icc (min y y') (max y y')) :=
      (hCm.1.of_le (by exact_mod_cast hm)).comp
        (contDiff_const.prodMk contDiff_id).contDiffOn fun t ht => ⟨trivial, hseg ht⟩
    have hmv := Convex.norm_image_sub_le_of_norm_fderivWithin_le (𝕜 := ℝ)
      (f := fun t => Z (x, t)) (s := Icc (min y y') (max y y')) (C := 1 / 2)
      (fun t ht => hZ_y_cd.differentiableOn (by simp) t ht)
      (fun t ht => by
        have hdiff := (hCm.1.differentiableOn (by exact_mod_cast (show m ≠ 0 by omega)) (x, t) ⟨trivial, hseg ht⟩).hasFDerivWithinAt
        have hline : HasFDerivWithinAt (fun u : ℝ => (x, u))
            ((0 : ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ ℝ)) (Icc (min y y') (max y y')) t :=
          (hasFDerivWithinAt_const x t _).prodMk (hasFDerivWithinAt_id t _)
        have hcomp : HasFDerivWithinAt (fun u : ℝ => Z (x, u))
            ((fderivWithin ℝ Z (univ ×ˢ P.E) (x, t)).comp ((0 : ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ ℝ)))
            (Icc (min y y') (max y y')) t :=
          hdiff.comp t hline (fun u hu => ⟨trivial, hseg hu⟩)
        rw [hcomp.fderivWithin (uniqueDiffOn_Icc hlt t ht)]
        have hU := uniqueDiffOn_univ_prod_E hP
        have h1 := hCm.2 1 hm (x, t) ⟨trivial, hseg ht⟩
        rw [norm_iteratedFDerivWithin_one Z (hU (x, t) ⟨trivial, hseg ht⟩)] at h1
        have hL_n : ‖(0 : ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ ℝ)‖ ≤ 1 :=
          ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by simp [Prod.norm_def]
        calc ‖(fderivWithin ℝ Z (univ ×ˢ P.E) (x, t)).comp ((0 : ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ ℝ))‖
            ≤ ‖fderivWithin ℝ Z (univ ×ˢ P.E) (x, t)‖ * ‖(0 : ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ ℝ)‖ :=
              ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ ε * 1 := mul_le_mul h1 hL_n (norm_nonneg _) hε
          _ ≤ 1 / 2 := by linarith)
      (convex_Icc _ _) ⟨min_le_right y y', le_max_right y y'⟩ ⟨min_le_left y y', le_max_left y y'⟩
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmv
    linarith

private lemma graphVel_tendsto_of_cut_vs_full (ϱ : GevreyBump) {P : Profile} (hP : P.IsStrip)
    {m : ℕ} {Ccf εcf dcf : ℝ}
    (hCF : ∀ (N d : ℝ), 1 ≤ N → dcf ≤ d →
      (∀ i ≤ m + 1, ∀ z : ℝ × ℝ, |z.2| ≤ P.hi + 1 →
        ‖iteratedFDeriv ℝ i (fun w => Kd ϱ d (fun v => P.b v.2) w - (stripU P w.2, (0 : ℝ))) z‖ ≤ Ccf / d) ∧
      ∀ (Z : ℝ × ℝ → ℝ) (δ : ℝ), PerX N Z → δ ≤ εcf → CmLe P (m + 1 + 2) Z δ →
        CmLe2 P (m + 1 + 1) (fun q => (graphVel ϱ (some d) P 1 Z q - graphVel ϱ (some d) P 1 (fun _ => 0) q) -
          (graphVel ϱ none P 1 Z q - graphVel ϱ none P 1 (fun _ => 0) q)) (Ccf * δ / d) ∧
        ∀ (q : ℝ × ℝ → ℝ) (A : ℝ), PerX N q → ZeroExt P (m + 1) q → HmLe N P (m + 1) q A →
          HmLe N P (m + 1) (fun a => dxT ϱ (some d) 1 P Z q a - dxT ϱ none 1 P Z q a) (Ccf * A / d))
    {N : ℕ} (hN : 1 ≤ N) {lam δt : ℝ} (hlam_pos : 0 < lam) (hδt_nn : 0 ≤ δt) (hδt_le : δt ≤ εcf)
    {Z : ℝ × ℝ → ℝ} (hZ_per : PerX N Z) (hZt_Cm : CmLe P (m + 3) (fun r => Z (lam * r.1, r.2)) δt)
    {q : ℝ × ℝ} (hqE : q.2 ∈ P.E) :
    ∃ L : ℝ × ℝ, Tendsto (fun d : ℝ => graphVel ϱ (some d) P lam Z q) atTop (𝓝 L) := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  let Zt : ℝ × ℝ → ℝ := fun r => Z (lam * r.1, r.2)
  let K₀ : ℕ := max 1 (Nat.ceil lam)
  set N' : ℝ := (K₀ : ℝ) * ((N : ℝ) / lam)
  have hN'_ge1 : 1 ≤ N' := by
    dsimp only [N']
    have hK_ge : lam ≤ (K₀ : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 (Nat.ceil lam))
    have h1 : lam * (1 / lam) ≤ (K₀ : ℝ) * ((N : ℝ) / lam) :=
      mul_le_mul hK_ge (div_le_div_of_nonneg_right hN1 hlam_pos.le) (by positivity) (by linarith)
    rwa [mul_one_div_cancel hlam_pos.ne'] at h1
  have hZt_per : PerX N' Zt := fun r => by
    dsimp only [Zt, N']
    have harg : lam * (r.1 + 2 * π * ((K₀ : ℝ) * ((N : ℝ) / lam))) =
        lam * r.1 + ((K₀ : ℤ) : ℝ) * (2 * π * (N : ℝ)) := by push_cast; field_simp [hlam_pos.ne']
    rw [harg]
    exact (show Function.Periodic (fun t => Z (t, r.2)) (2 * π * (N : ℝ)) from fun t => hZ_per (t, r.2)).int_mul K₀ (lam * r.1)
  let w : ℝ × ℝ := (q.1 / lam, q.2)
  refine ⟨(graphVel ϱ none P 1 Zt w - graphVel ϱ none P 1 (fun _ => 0) w) + (stripU P q.2, 0), ?_⟩
  rw [Metric.tendsto_atTop]
  intro η hη
  let M : ℝ := max Ccf 0 * (2 * δt + 1)
  refine ⟨max dcf (max 1 ((M + 1) / η)), fun d hd => ?_⟩
  have hd_cf : dcf ≤ d := (le_max_left _ _).trans hd
  have hd_1 : 1 ≤ d := ((le_max_left _ _).trans (le_max_right _ _)).trans hd
  have hd_pos : 0 < d := by linarith
  have hd_η : (M + 1) / η ≤ d := ((le_max_right _ _).trans (le_max_right _ _)).trans hd
  have hcf_d := hCF N' d hN'_ge1 hd_cf
  have hpart1 : ‖graphVel ϱ (some d) P 1 (fun _ => 0) w - (stripU P q.2, (0 : ℝ))‖ ≤ Ccf / d := by
    have hgv0 : graphVel ϱ (some d) P 1 (fun _ => 0) w = Kd ϱ d (fun v => P.b v.2) w := by
      have hth : physScalar P 1 (fun _ => 0) = fun v => P.b v.2 := by
        ext v; dsimp only [physScalar]; simpa only [one_mul] using graphScalar_flat P hP (v.1, v.2)
      dsimp only [graphVel, selfVel]; rw [hth, div_one, add_zero]
    rw [hgv0]
    have h0 := hcf_d.1 0 (Nat.zero_le _) w (by dsimp only [w]; linarith [hqE.2])
    rwa [norm_iteratedFDeriv_zero] at h0
  have hpart2_cm := (hcf_d.2 Zt δt hZt_per hδt_le hZt_Cm).1
  have hpart2_1 : ‖((graphVel ϱ (some d) P 1 Zt w - graphVel ϱ (some d) P 1 (fun _ => 0) w) -
      (graphVel ϱ none P 1 Zt w - graphVel ϱ none P 1 (fun _ => 0) w)).1‖ ≤ Ccf * δt / d := by
    have h0 := hpart2_cm.1.2 0 (Nat.zero_le _) w ⟨trivial, hqE⟩
    rwa [norm_iteratedFDerivWithin_zero] at h0
  have hpart2_2 : ‖((graphVel ϱ (some d) P 1 Zt w - graphVel ϱ (some d) P 1 (fun _ => 0) w) -
      (graphVel ϱ none P 1 Zt w - graphVel ϱ none P 1 (fun _ => 0) w)).2‖ ≤ Ccf * δt / d := by
    have h0 := hpart2_cm.2.2 0 (Nat.zero_le _) w ⟨trivial, hqE⟩
    rwa [norm_iteratedFDerivWithin_zero] at h0
  have hpart2 : ‖(graphVel ϱ (some d) P 1 Zt w - graphVel ϱ (some d) P 1 (fun _ => 0) w) -
      (graphVel ϱ none P 1 Zt w - graphVel ϱ none P 1 (fun _ => 0) w)‖ ≤ Ccf * δt / d := by
    rw [Prod.norm_def]; exact max_le hpart2_1 hpart2_2
  rw [dist_eq_norm, graphVel_scaleX ϱ (some d) P hlam_pos.ne' Z q]
  have hsplit : graphVel ϱ (some d) P 1 Zt w -
      ((graphVel ϱ none P 1 Zt w - graphVel ϱ none P 1 (fun _ => 0) w) + (stripU P q.2, (0 : ℝ))) =
      ((graphVel ϱ (some d) P 1 Zt w - graphVel ϱ (some d) P 1 (fun _ => 0) w) -
        (graphVel ϱ none P 1 Zt w - graphVel ϱ none P 1 (fun _ => 0) w)) +
      (graphVel ϱ (some d) P 1 (fun _ => 0) w - (stripU P q.2, (0 : ℝ))) := by abel
  rw [hsplit]
  have htri := norm_add_le
    ((graphVel ϱ (some d) P 1 Zt w - graphVel ϱ (some d) P 1 (fun _ => 0) w) -
      (graphVel ϱ none P 1 Zt w - graphVel ϱ none P 1 (fun _ => 0) w))
    (graphVel ϱ (some d) P 1 (fun _ => 0) w - (stripU P q.2, (0 : ℝ)))
  have hM_le : (Ccf * δt + Ccf) / d ≤ M / d := by
    refine div_le_div_of_nonneg_right ?_ hd_pos.le
    have h1 : Ccf ≤ max Ccf 0 := le_max_left _ _
    dsimp only [M]; nlinarith [le_max_right Ccf 0]
  have hM_lt : M / d < η := by
    rw [div_lt_iff₀ hd_pos]
    have h1 : M + 1 ≤ η * d := by rwa [div_le_iff₀ hη, mul_comm] at hd_η
    linarith
  calc ‖_‖ ≤ Ccf * δt / d + Ccf / d := htri.trans (add_le_add hpart2 hpart1)
    _ = (Ccf * δt + Ccf) / d := by ring
    _ ≤ M / d := hM_le
    _ < η := hM_lt

set_option maxHeartbeats 400000 in
/-- **Explicit-`csm` version of `linF_early_core` (`sqg.tex` line 2161):**
Exposes the canonical formula `pt.csm = λ (A_Z - (U + B y))`, from which `EarlyPertReflSymm`
and `EarlyPertTendsto` follow directly for `IterJoined` and `PureWave`. -/
theorem linF_early_explicit (ϱ : GevreyBump) {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    (cr Cr : ℝ) (hcr : 0 < cr) (m : ℕ) (hm : 8 ≤ m) (P₁ : ℝ) :
    ∃ P₂ L₀ : ℝ, ∀ (lv : Level) (lamf : ℝ) (N : ℕ) (cf : Coeffs) (k : Option ℝ)
      (Φ : ℝ → ℝ × ℝ → ℝ × ℝ) (Z : ℝ → ℝ × ℝ → ℝ),
      L₀ ≤ lv.L → LevelOK lv → S.lamC / 2 ≤ lamf → lamf < S.lamC → 1 ≤ N →
      cf.OK cr Cr lv lamf →
      (∀ s ∈ Icc cf.s0 (lv.se lamf), PerX N (Z s) ∧ CmLe S.P (m + 2) (Z s) (lv.Q ^ (-P₂))) →
      (∀ s ∈ Icc cf.s0 (lv.se lamf), PerX N (Φ s) ∧ FieldCmLe (m + 2) (Φ s) (lv.Q ^ (-P₂))) →
      (∀ s ∈ Icc cf.s0 (lv.se lamf), |cf.Bhat s - cf.B s| ≤ lv.Q ^ (-P₂)) →
      KindOK (1 / lv.Q ^ (-P₂)) k →
      (∀ p : ℝ × ℝ, AEStronglyMeasurable (fun s => Z s p)
          (volume.restrict (Icc cf.s0 (lv.se lamf))) ∧
        AEStronglyMeasurable (fun s => Φ s p) (volume.restrict (Icc cf.s0 (lv.se lamf)))) →
      ∃ pt : EarlyPert,
        (∀ s p, pt.csm s p = cf.lam s * (graphAZ ϱ k S.P (cf.lam s) (cf.Bhat s) (Φ s) (Z s) p -
          (stripU S.P p.2 + cf.B s * p.2))) ∧
        (∀ s p, pt.cr s p = 0) ∧
        pt.OK N S.P m (Icc cf.s0 (lv.se lamf)) (lv.Q ^ (-P₁)) ∧
        ∀ s ∈ Icc cf.s0 (lv.se lamf), ∀ (f : ℝ × ℝ → ℝ) (A : ℝ), HmGraph N S.P (m - 1) f A →
          ∀ p : ℝ × ℝ, p.2 ∈ S.P.E →
            linF ϱ k S.P (cf.lam s) (cf.Bhat s) (Φ s) (Z s) f p =
              flatL ϱ S.P (cf.lam s) (cf.B s) f p - pt.csm s p * dx f p + pt.R s f p := by
  have hP := hS.strip
  -- Collect all fixed-order constants independent of `L, N, lam, k, Φ, Z`:
  obtain ⟨Csv, εsv, dsv, hεsv, hSV⟩ := kernel_smoothV ϱ S.P hP m (by omega) 1 zero_lt_one
  obtain ⟨Ccf, εcf, dcf, hεcf, hCF⟩ := kernel_cut_vs_full ϱ S.P hP m (by omega) 1 zero_lt_one
  obtain ⟨Cfl, dfl, hCfl_pos, hdfl_pos, hFlat⟩ := SQG.RefClose.flatVel_diff_CmLe2 ϱ hP (m + 1) (by omega)
  obtain ⟨CdxT, εdxT, ddxT, hCdxT, hεdxT, hddxT, hDxT⟩ := dxT_diff_hmLe ϱ hP m hm
  obtain ⟨Ccomp1, hCcomp1, hComp1⟩ := cmLe_comp_graph hP (m + 1)
  obtain ⟨Cdiv, hCdiv, hDiv⟩ := cmLe_divΦ hP m
  obtain ⟨Cmul1, hCmul1, hMul1⟩ := cmLe_mul_hmLe hP (m - 1)
  obtain ⟨Cmul2, hCmul2, hMul2⟩ := cmLe_mul_hmLe hP m
  -- Fixed polynomial exponent `C_exp` and constant `K_tot` absorbing all powers of `Q`:
  -- On `Icc cf.s0 0`, `lam_lo ≤ lam ≤ Q ^ 3000`, so `max 1 lam ≤ Q ^ 3000`, `max 1 lam⁻¹ ≤ M_lam`!
  -- Here `lam_lo = S.lamC / 2`; note `S.lamC > 0` will follow from `S.lamC / 2 ≤ lamf < S.lamC`,
  -- so we define `M_lam := max 1 (2 / |S.lamC| + 1)` unconditionally!
  let M_lam : ℝ := max 1 (2 / |S.lamC| + 1)
  have hMlam_ge1 : 1 ≤ M_lam := le_max_left _ _
  let ε_req : ℝ := min 1 (min (S.P.lo / 2) (min (1 / 2) (min (stripExtSmallEps hP) (min εsv (min εcf εdxT)))))
  have hε_req_pos : 0 < ε_req :=
    lt_min zero_lt_one (lt_min (by linarith [hP.lo_pos]) (lt_min (by norm_num)
      (lt_min (stripExtSmallEps_pos hP) (lt_min hεsv (lt_min hεcf hεdxT)))))
  let d_req : ℝ := max (max (4 * (S.P.hi + 1)) 12) (max dsv (max dcf (max dfl ddxT)))
  have hd_req_pos : 0 < d_req := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 12) ((le_max_right _ _).trans (le_max_left _ _))
  -- Total fixed constant `K_csm` and `K_R` (with `Q`-exponent `E_pow := 6000 * (m + 3)`):
  let E_pow : ℝ := 6000 * ((m : ℝ) + 3)
  let K_csm : ℝ := M_lam ^ (m + 1) * max Csv 0 + Cfl + max S.P.hi 1 + (max Cr 0 + 1) + Ccomp1
  let K_R : ℝ := max Cmul1 Cmul2 * (K_csm + 2 * Cdiv) + 2 * CdxT * M_lam ^ m
  let K_all : ℝ := max (max K_csm K_R) (max (1 / ε_req) d_req) + 1
  have hK_all_pos : 0 < K_all := by
    have h1 : 0 < d_req := hd_req_pos
    have h2 : d_req ≤ max (max K_csm K_R) (max (1 / ε_req) d_req) := (le_max_right _ _).trans (le_max_right _ _)
    linarith
  -- Choose `P₂` and `L₀` so `Q ≥ max (exp 1) K_all` and `K_all * Q ^ E_pow * Q ^ (-P₂) ≤ Q ^ (-P₁)`!
  let P₂ : ℝ := max P₁ 0 + E_pow + 3
  let L₀ : ℝ := max (exp 2) (exp (√(max 1 (log K_all + 1))))
  refine ⟨P₂, L₀, fun lv lamf N cf k Φ Z hL hlv hlamf_lo hlamf_hi hN hcf hZ_bd hΦ_bd hB_bd hkind hmeas_ZΦ => ?_⟩
  have hlamC_pos : 0 < S.lamC := by linarith
  have hlamf_pos : 0 < lamf := by linarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hL_ge_e2 : exp 2 ≤ lv.L := (le_max_left _ _).trans hL
  have hL_pos : 0 < lv.L := lt_of_lt_of_le (exp_pos 2) hL_ge_e2
  have hlogL_ge2 : 2 ≤ log lv.L := by
    have := log_le_log (exp_pos 2) hL_ge_e2; rwa [log_exp] at this
  have hQ_ge_K : K_all ≤ lv.Q := by
    rw [hlv.Q_eq]
    have h1 : exp (√(max 1 (log K_all + 1))) ≤ lv.L := (le_max_right _ _).trans hL
    have h2 : √(max 1 (log K_all + 1)) ≤ log lv.L := by
      have := log_le_log (exp_pos _) h1; rwa [log_exp] at this
    have h3 : max 1 (log K_all + 1) ≤ log lv.L ^ 2 := by
      have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) h2 2
      rwa [Real.sq_sqrt (by positivity)] at hsq
    calc K_all = exp (log K_all) := (exp_log hK_all_pos).symm
      _ ≤ exp (log lv.L ^ 2) := exp_le_exp.2 (by linarith [le_max_right 1 (log K_all + 1)])
  have hQ_ge_e4 : exp 4 ≤ lv.Q := by
    rw [hlv.Q_eq]; exact exp_le_exp.2 (by nlinarith)
  have hQ1 : 1 ≤ lv.Q := (one_le_exp (by norm_num)).trans hQ_ge_e4
  have hQ_pos : 0 < lv.Q := by linarith
  -- Key exponent inequalities for `ε := lv.Q ^ (-P₂)`:
  set ε : ℝ := lv.Q ^ (-P₂)
  have hε_pos : 0 < ε := Real.rpow_pos_of_pos hQ_pos (-P₂)
  have hK_Q_le : K_all * lv.Q ^ E_pow * ε ≤ lv.Q ^ (-P₁) := by
    have h1 : K_all ≤ lv.Q ^ (1 : ℝ) := by rwa [Real.rpow_one]
    calc K_all * lv.Q ^ E_pow * lv.Q ^ (-P₂)
        ≤ lv.Q ^ (1 : ℝ) * lv.Q ^ E_pow * lv.Q ^ (-P₂) := by
          gcongr
      _ = lv.Q ^ (1 + E_pow + -P₂) := by rw [← Real.rpow_add hQ_pos, ← Real.rpow_add hQ_pos]
      _ ≤ lv.Q ^ (-P₁) := Real.rpow_le_rpow_of_exponent_le hQ1 (by dsimp only [P₂]; linarith [le_max_left P₁ 0, le_max_right P₁ 0])
  have hQ_Ep_ε_le_eps : lv.Q ^ E_pow * ε ≤ ε_req := by
    have hK_ge : 1 / ε_req ≤ K_all := by
      have : 1 / ε_req ≤ max (max K_csm K_R) (max (1 / ε_req) d_req) := (le_max_left _ _).trans (le_max_right _ _)
      linarith
    have h1 : (1 / ε_req) * (lv.Q ^ E_pow * ε) ≤ lv.Q ^ (-P₁) := by
      have : (1 / ε_req) * (lv.Q ^ E_pow * ε) ≤ K_all * lv.Q ^ E_pow * ε := by
        have hnn : 0 ≤ lv.Q ^ E_pow * ε := by positivity
        nlinarith
      exact this.trans hK_Q_le
    -- Actually `K_all * lv.Q ^ E_pow * ε ≤ 1` directly since `1 + E_pow - P₂ ≤ 0`!
    have hle1 : K_all * lv.Q ^ E_pow * ε ≤ 1 := by
      have h1' : K_all ≤ lv.Q ^ (1 : ℝ) := by rwa [Real.rpow_one]
      calc K_all * lv.Q ^ E_pow * lv.Q ^ (-P₂)
          ≤ lv.Q ^ (1 : ℝ) * lv.Q ^ E_pow * lv.Q ^ (-P₂) := by gcongr
        _ = lv.Q ^ (1 + E_pow + -P₂) := by rw [← Real.rpow_add hQ_pos, ← Real.rpow_add hQ_pos]
        _ ≤ lv.Q ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le hQ1 (by dsimp only [P₂]; linarith [le_max_right P₁ 0])
        _ = 1 := Real.rpow_zero _
    have hmul : (1 / ε_req) * (lv.Q ^ E_pow * ε) ≤ 1 := by
      have hnn : 0 ≤ lv.Q ^ E_pow * ε := by positivity
      nlinarith
    rwa [one_div, inv_mul_le_iff₀ hε_req_pos, mul_one] at hmul
  have hε_le_req : ε ≤ ε_req := by
    have hge1 : 1 ≤ lv.Q ^ E_pow := Real.one_le_rpow hQ1 (by dsimp only [E_pow]; positivity)
    have : ε ≤ lv.Q ^ E_pow * ε := by nlinarith
    exact this.trans hQ_Ep_ε_le_eps
  have hd_ge_req : d_req ≤ 1 / ε := by
    have h1 : d_req ≤ K_all := by
      have : d_req ≤ max (max K_csm K_R) (max (1 / ε_req) d_req) := (le_max_right _ _).trans (le_max_right _ _)
      linarith
    have hle1 : K_all * ε ≤ 1 := by
      have hge1 : 1 ≤ lv.Q ^ E_pow := Real.one_le_rpow hQ1 (by dsimp only [E_pow]; positivity)
      have hK1 : K_all * lv.Q ^ E_pow * ε ≤ 1 := by
        have h1' : K_all ≤ lv.Q ^ (1 : ℝ) := by rwa [Real.rpow_one]
        calc K_all * lv.Q ^ E_pow * lv.Q ^ (-P₂)
            ≤ lv.Q ^ (1 : ℝ) * lv.Q ^ E_pow * lv.Q ^ (-P₂) := by gcongr
          _ = lv.Q ^ (1 + E_pow + -P₂) := by rw [← Real.rpow_add hQ_pos, ← Real.rpow_add hQ_pos]
          _ ≤ lv.Q ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le hQ1 (by dsimp only [P₂]; linarith [le_max_right P₁ 0])
          _ = 1 := Real.rpow_zero _
      nlinarith [mul_pos hK_all_pos hε_pos]
    rw [le_div_iff₀ hε_pos]; nlinarith
  have hk_req : KindOK d_req k := by
    cases k with
    | none => trivial
    | some d => exact hd_ge_req.trans hkind
  -- Interval inclusion `Icc cf.s0 (lv.se lamf) ⊆ Icc cf.s0 0` and `cf.lam` bounds:
  set I : Set ℝ := Icc cf.s0 (lv.se lamf)
  have hse_le0 : lv.se lamf ≤ 0 := by
    dsimp only [Level.se, Level.S, Level.h]
    have h1 : 0 ≤ log lv.Q ^ 2 / (lamf / lv.L ^ 12) := by positivity
    linarith
  have hI_sub : I ⊆ Icc cf.s0 0 := Icc_subset_Icc le_rfl hse_le0
  obtain ⟨hs0_le0, hlam_cont0, hlam_bd0⟩ := coeffs_lam_bounds hcr hlamf_pos hL_pos hlv hcf
  have hlam_inv_le : ∀ s ∈ I, (cf.lam s)⁻¹ ≤ M_lam := fun s hs => by
    have h1 := (hlam_bd0 s (hI_sub hs)).1
    have h2 : (cf.lam s)⁻¹ ≤ lamf⁻¹ := inv_anti₀ hlamf_pos h1
    have h3 : lamf⁻¹ ≤ 2 / S.lamC := by
      rw [inv_eq_one_div, div_le_div_iff₀ hlamf_pos hlamC_pos]; linarith
    have h4 : 2 / S.lamC ≤ M_lam := by
      rw [← abs_of_pos hlamC_pos]; exact (by linarith : 2 / |S.lamC| ≤ 2 / |S.lamC| + 1).trans (le_max_right _ _)
    exact h2.trans (h3.trans h4)
  have hmax_lam_le : ∀ s ∈ I, max 1 (cf.lam s) ≤ lv.Q ^ (3000 : ℝ) := fun s hs => by
    have h1 : (1 : ℝ) ≤ lv.Q ^ (3000 : ℝ) := Real.one_le_rpow hQ1 (by norm_num)
    have h2 : cf.lam s ≤ lv.Q ^ (3000 : ℝ) := le_rpow_3000 (hlam_bd0 s (hI_sub hs)).2
    exact max_le h1 h2
  have hmax_laminv_le : ∀ s ∈ I, max 1 (cf.lam s)⁻¹ ≤ M_lam := fun s hs =>
    max_le hMlam_ge1 (hlam_inv_le s hs)
  have hmax_both_le : ∀ s ∈ I, max (cf.lam s) (cf.lam s)⁻¹ ≤ M_lam * lv.Q ^ (3000 : ℝ) := fun s hs => by
    have h1 : cf.lam s ≤ lv.Q ^ (3000 : ℝ) := le_rpow_3000 (hlam_bd0 s (hI_sub hs)).2
    have hQ3000 : 1 ≤ lv.Q ^ (3000 : ℝ) := Real.one_le_rpow hQ1 (by norm_num)
    have h2 : cf.lam s ≤ M_lam * lv.Q ^ (3000 : ℝ) :=
      h1.trans (le_mul_of_one_le_left (by positivity) hMlam_ge1)
    have h3 : (cf.lam s)⁻¹ ≤ M_lam * lv.Q ^ (3000 : ℝ) :=
      (hlam_inv_le s hs).trans (le_mul_of_one_le_right (by positivity) hQ3000)
    exact max_le h2 h3
  -- Submodule `V = {f | PerX N f ∧ ∃ A ≥ 0, HmLe N S.P (m - 1) f A}` and linear projection `projV`:
  let V : Submodule ℝ (ℝ × ℝ → ℝ) :=
    { carrier := {f | PerX N f ∧ ∃ A ≥ 0, HmLe N S.P (m - 1) f A}
      zero_mem' := ⟨fun _ => rfl, 0, le_rfl, Nonlinear.HmLe_zero_fun N S.P (m - 1) 0⟩
      add_mem' := fun {f g} ⟨hf_p, Af, hAf, hf_h⟩ ⟨hg_p, Ag, hAg, hg_h⟩ =>
        ⟨fun p => by simp only [Pi.add_apply, hf_p p, hg_p p], Af + Ag, add_nonneg hAf hAg,
          Nonlinear.HmLe_add hAf hAg hf_h hg_h⟩
      smul_mem' := fun t {f} ⟨hf_p, Af, hAf, hf_h⟩ =>
        ⟨fun p => by simp only [Pi.smul_apply, smul_eq_mul, hf_p p], |t| * Af,
          mul_nonneg (abs_nonneg t) hAf, Nonlinear.HmLe_smul t hf_h⟩ }
  obtain ⟨W, hVW⟩ := Submodule.exists_isCompl V
  let eVW := Submodule.prodEquivOfIsCompl V W hVW
  let projV : (ℝ × ℝ → ℝ) →ₗ[ℝ] (ℝ × ℝ → ℝ) := V.subtype.comp ((LinearMap.fst ℝ V W).comp eVW.symm.toLinearMap)
  have hprojV_mem : ∀ f, projV f ∈ V := fun f => (eVW.symm f).1.2
  have hprojV_eq : ∀ {f}, f ∈ V → projV f = f := fun {f} hf => by
    have he : eVW (⟨f, hf⟩, 0) = f := by simp [eVW]
    have hsym : eVW.symm f = (⟨f, hf⟩, 0) := eVW.injective (by rw [eVW.apply_symm_apply, he])
    change ((eVW.symm f).1 : ℝ × ℝ → ℝ) = f
    rw [hsym]
  let repV : (ℝ × ℝ → ℝ) → ℝ × ℝ → ℝ := fun f => sobolevRep N S.P (projV f)
  have hrepV_per : ∀ f, PerX N (repV f) := fun f => by
    obtain ⟨_, A, hA, hh⟩ := hprojV_mem f
    exact (sobolevRep_spec hN hP hA (Nonlinear.HmLe_mono_m (by omega) hh)).1
  have hrepV_cd1 : ∀ f, ContDiffOn ℝ (1 : ℕ) (repV f) (univ ×ˢ S.P.E) := fun f => by
    obtain ⟨_, A, hA, hh⟩ := hprojV_mem f
    exact sobolevRep_contDiffOn_one hN (le_rfl : 3 ≤ 3) hP hA (Nonlinear.HmLe_mono_m (show 3 ≤ m - 1 by omega) hh)
  have hrepV_lin : ∀ (f g : ℝ × ℝ → ℝ) (t : ℝ),
      repV (fun a => f a + t * g a) = fun a => repV f a + t * repV g a := fun f g t => by
    have hfun : (fun a => f a + t * g a) = f + t • g := rfl
    rw [hfun]
    dsimp only [repV]
    rw [map_add, map_smul]
    obtain ⟨_, Af, hAf, hf_h⟩ := hprojV_mem f
    obtain ⟨_, Ag, hAg, hg_h⟩ := hprojV_mem g
    have htg_h2 : HmLe N S.P 2 (fun q => t * projV g q) (|t| * Ag) :=
      Nonlinear.HmLe_smul t (Nonlinear.HmLe_mono_m (by omega) hg_h)
    have h1 := sobolevRep_add hN hP hAf (mul_nonneg (abs_nonneg t) hAg)
      (Nonlinear.HmLe_mono_m (by omega) hf_h) htg_h2
    have h2 := sobolevRep_smul hN hP t hAg (Nonlinear.HmLe_mono_m (by omega) hg_h)
    ext a
    change sobolevRep N S.P (fun q => projV f q + t * projV g q) a = _
    rw [h1, h2]
  have hrepV_eq_of_cont : ∀ {f : ℝ × ℝ → ℝ} {i : ℕ} {A : ℝ}, (i = m - 1 ∨ i = m) →
      PerX N f → ContinuousOn f (univ ×ˢ S.P.E) → HmLe N S.P i f A →
      ∀ p ∈ (univ : Set ℝ) ×ˢ S.P.E, repV f p = f p := fun {f i A} hi hf_per hf_cont hf_hm p hp => by
    have hf_hm_m1 : HmLe N S.P (m - 1) f |A| :=
      hmLe_abs (Nonlinear.HmLe_mono_m (by omega) hf_hm)
    have hfV : f ∈ V := ⟨hf_per, |A|, abs_nonneg A, hf_hm_m1⟩
    dsimp only [repV]; rw [hprojV_eq hfV]
    exact sobolevRep_eq_of_continuousOn hN hP (abs_nonneg A) hf_per hf_cont (Nonlinear.HmLe_mono_m (by omega) hf_hm_m1) hp
  -- Define `pt : EarlyPert`:
  let pt : EarlyPert :=
    { csm := fun s p => cf.lam s * (graphAZ ϱ k S.P (cf.lam s) (cf.Bhat s) (Φ s) (Z s) p -
        (stripU S.P p.2 + cf.B s * p.2))
      cr := fun _ _ => 0
      R := fun s f p =>
        (-(cf.lam s * deriv (fun x => graphAZ ϱ k S.P (cf.lam s) (cf.Bhat s) (Φ s) (Z s) (x, p.2)) p.1) +
          divΦ (cf.lam s) (Φ s) (p.1, p.2 + Z s p)) * f p +
        cf.lam s * (dxT ϱ k (cf.lam s) S.P (Z s) (fun q => S.P.p q.2 * repV f q) p -
          dxT ϱ none (cf.lam s) S.P (fun _ => 0) (fun q => S.P.p q.2 * repV f q) p) }
  -- Helper bounds on `s ∈ I`:
  have hZt_Cm : ∀ s ∈ I,
      CmLe S.P (m + 2) (fun p => Z s (cf.lam s * p.1, p.2)) (lv.Q ^ (3000 * ((m : ℝ) + 2)) * ε) := fun s hs => by
    have h1 := cmLe_scaleX hP (c := cf.lam s) (hZ_bd s hs).2
    refine cmLe_mono_C ?_ h1
    have hlam_pos : 0 < cf.lam s := lt_of_lt_of_le hlamf_pos (hlam_bd0 s (hI_sub hs)).1
    rw [abs_of_pos hlam_pos]
    have h2 : (max 1 (cf.lam s)) ^ (m + 2) ≤ (lv.Q ^ (3000 : ℝ)) ^ (m + 2) :=
      pow_le_pow_left₀ (by positivity) (hmax_lam_le s hs) (m + 2)
    have h3 : (lv.Q ^ (3000 : ℝ)) ^ (m + 2) = lv.Q ^ (3000 * ((m : ℝ) + 2)) := by
      rw [← Real.rpow_natCast (lv.Q ^ (3000 : ℝ)) (m + 2), ← Real.rpow_mul hQ_pos.le]; push_cast; ring_nf
    rw [h3] at h2
    exact mul_le_mul_of_nonneg_right h2 hε_pos.le
  have hZt_le_req : lv.Q ^ (3000 * ((m : ℝ) + 2)) * ε ≤ ε_req := by
    have h1 : lv.Q ^ (3000 * ((m : ℝ) + 2)) ≤ lv.Q ^ E_pow :=
      Real.rpow_le_rpow_of_exponent_le hQ1 (by dsimp only [E_pow]; linarith)
    exact (mul_le_mul_of_nonneg_right h1 hε_pos.le).trans hQ_Ep_ε_le_eps
  have hZ_ok : ∀ s ∈ I, GraphOK S.P (Z s) := fun s hs =>
    graphOK_of_cmLe_small hP (by omega) hε_pos.le
      (hε_le_req.trans ((min_le_right _ _).trans (min_le_left _ _)))
      (hε_le_req.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
      (hZ_bd s hs).2
  -- Prove `pt.csm` satisfies `PerX N` and `CmLe S.P (m + 1) (pt.csm s) (K_csm * Q ^ E_pow * ε)`!
  have hcsm_props : ∀ s ∈ I, PerX N (pt.csm s) ∧ CmLe S.P (m + 1) (pt.csm s) (K_csm * lv.Q ^ E_pow * ε) := fun s hs => by
    have hlam_pos : 0 < cf.lam s := lt_of_lt_of_le hlamf_pos (hlam_bd0 s (hI_sub hs)).1
    have hlam_le : cf.lam s ≤ lv.Q ^ (3000 : ℝ) := le_rpow_3000 (hlam_bd0 s (hI_sub hs)).2
    have hZ_per := (hZ_bd s hs).1
    have hΦ_per := (hΦ_bd s hs).1
    have hZ_cm := (hZ_bd s hs).2
    have hΦ_cm := (hΦ_bd s hs).2
    have hcsm_per : PerX N (pt.csm s) := fun p => by
      dsimp only [pt, graphAZ, graphA]
      have hgv := graphVel_perX ϱ k S.P N (lam := cf.lam s) hZ_per p
      dsimp only [graphVel] at hgv
      rw [hgv, hZ_per p, hΦ_per (p.1, p.2 + Z s p)]
    refine ⟨hcsm_per, ?_⟩
    -- Decompose `graphAZ - (stripU + B * y) = T1 + T2 + T3 + T4`:
    let Zt : ℝ × ℝ → ℝ := fun p => Z s (cf.lam s * p.1, p.2)
    set δt : ℝ := lv.Q ^ (3000 * ((m : ℝ) + 2)) * ε
    have hδt_nn : 0 ≤ δt := by positivity
    let K₀ : ℕ := max 1 (Nat.ceil (cf.lam s))
    have hK₀ : 1 ≤ K₀ := le_max_left _ _
    set N' : ℝ := (K₀ : ℝ) * ((N : ℝ) / cf.lam s)
    have hN'_ge1 : 1 ≤ N' := by
      dsimp only [N']
      have hK_ge : cf.lam s ≤ (K₀ : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 (Nat.ceil (cf.lam s)))
      have h1 : cf.lam s * (1 / cf.lam s) ≤ (K₀ : ℝ) * ((N : ℝ) / cf.lam s) :=
        mul_le_mul hK_ge (div_le_div_of_nonneg_right hN1 hlam_pos.le) (by positivity) (by linarith)
      rwa [mul_one_div_cancel hlam_pos.ne'] at h1
    have hZt_per : PerX N' Zt := fun p => by
      dsimp only [Zt, N']
      have harg : cf.lam s * (p.1 + 2 * π * ((K₀ : ℝ) * ((N : ℝ) / cf.lam s))) =
          cf.lam s * p.1 + ((K₀ : ℤ) : ℝ) * (2 * π * (N : ℝ)) := by push_cast; field_simp [hlam_pos.ne']
      rw [harg]
      exact (show Function.Periodic (fun t => Z s (t, p.2)) (2 * π * (N : ℝ)) from fun t => hZ_per (t, p.2)).int_mul K₀ (cf.lam s * p.1)
    -- Term 1: `(graphVel k lam Z - graphVel k lam 0).1`
    have hT1 : CmLe S.P (m + 1) (fun p => (graphVel ϱ k S.P (cf.lam s) (Z s) p).1 -
        (graphVel ϱ k S.P (cf.lam s) (fun _ => 0) p).1)
        (M_lam ^ (m + 1) * max Csv 0 * δt) := by
      have hsv := (hSV N' k hN'_ge1 (by cases k <;> [trivial; exact ((le_max_left _ _).trans (le_max_right _ _)).trans hk_req])
        Zt δt hZt_per (hZt_le_req.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))))
        (hZt_Cm s hs)).1
      have hsc := cmLe_scaleX hP (c := (cf.lam s)⁻¹) hsv
      have hcongr : ∀ p ∈ (univ : Set ℝ) ×ˢ S.P.E,
          ((graphVel ϱ k S.P 1 Zt - graphVel ϱ k S.P 1 (fun _ => 0)) ((cf.lam s)⁻¹ * p.1, p.2)).1 =
            (graphVel ϱ k S.P (cf.lam s) (Z s) p).1 - (graphVel ϱ k S.P (cf.lam s) (fun _ => 0) p).1 := fun p _ => by
        dsimp only [Pi.sub_apply, Prod.fst_sub, Zt]
        rw [graphVel_scaleX ϱ k S.P hlam_pos.ne' (Z s) p, graphVel_scaleX ϱ k S.P hlam_pos.ne' (fun _ => 0) p, div_eq_inv_mul]
      refine cmLe_mono_C ?_ (cmLe_congr hP hcongr hsc)
      rw [abs_of_pos (inv_pos.2 hlam_pos)]
      have h1 : (max 1 (cf.lam s)⁻¹) ^ (m + 1) ≤ M_lam ^ (m + 1) :=
        pow_le_pow_left₀ (by positivity) (hmax_laminv_le s hs) (m + 1)
      have h2 : Csv * δt ≤ max Csv 0 * δt := mul_le_mul_of_nonneg_right (le_max_left _ _) hδt_nn
      calc (max 1 (cf.lam s)⁻¹) ^ (m + 1) * (Csv * δt)
          ≤ M_lam ^ (m + 1) * (max Csv 0 * δt) :=
            mul_le_mul h1 h2 (cmLe_nonneg hP hsv) (by positivity)
        _ = M_lam ^ (m + 1) * max Csv 0 * δt := by ring
    -- Term 2: `(graphVel k lam 0).1 - stripU S.P p.2`
    have hT2 : CmLe S.P (m + 1) (fun p => (graphVel ϱ k S.P (cf.lam s) (fun _ => 0) p).1 - stripU S.P p.2)
        (Cfl * ε) := by
      have hnone_eq : ∀ p : ℝ × ℝ, (graphVel ϱ none S.P (cf.lam s) (fun _ => 0) p).1 = stripU S.P p.2 := fun p => by
        have hth : physScalar S.P (cf.lam s) (fun _ => 0) = fun v => S.P.b v.2 := by
          ext v; exact graphScalar_flat S.P hP (cf.lam s * v.1, v.2)
        dsimp only [graphVel, selfVel, fullVel]
        rw [hth, add_zero, (fullVel_flat ϱ S.P hP _).limUnder_eq]
      cases k with
      | none =>
        have h0 : ∀ p ∈ (univ : Set ℝ) ×ˢ S.P.E,
            (graphVel ϱ none S.P (cf.lam s) (fun _ => 0) p).1 - stripU S.P p.2 = 0 := fun p _ => by
          rw [hnone_eq p, sub_self]
        exact cmLe_congr hP (fun p hp => (h0 p hp).symm) (cmLe_zero (by positivity))
      | some d =>
        have hd_fl : dfl ≤ d := ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans hk_req
        have hd_pos : 0 < d := lt_of_lt_of_le hdfl_pos hd_fl
        have h1 : CmLe S.P (m + 1)
            (fun q => (graphVel ϱ (some d) S.P (cf.lam s) (fun _ => 0) q - graphVel ϱ none S.P (cf.lam s) (fun _ => 0) q).1)
            (Cfl / d) := (hFlat d (cf.lam s) hd_fl hlam_pos).1
        have hcongr : ∀ p ∈ (univ : Set ℝ) ×ˢ S.P.E,
            (graphVel ϱ (some d) S.P (cf.lam s) (fun _ => 0) p - graphVel ϱ none S.P (cf.lam s) (fun _ => 0) p).1 =
              (graphVel ϱ (some d) S.P (cf.lam s) (fun _ => 0) p).1 - stripU S.P p.2 := fun p _ => by
          simp only [Prod.fst_sub, hnone_eq p]
        have hinv : 1 / d ≤ ε := by
          have hdk : 1 / ε ≤ d := hkind
          rw [one_div, inv_le_comm₀ hd_pos hε_pos]
          rwa [one_div] at hdk
        refine cmLe_mono_C ?_ (cmLe_congr hP hcongr h1)
        calc Cfl / d = Cfl * (1 / d) := by ring
          _ ≤ Cfl * ε := mul_le_mul_of_nonneg_left hinv hCfl_pos.le
    -- Term 3: `(Bhat s - B s) * p.2 + Bhat s * Z s p`
    have hT3 : CmLe S.P (m + 1) (fun p => (cf.Bhat s - cf.B s) * p.2 + cf.Bhat s * Z s p)
        ((max S.P.hi 1 + (max Cr 0 + 1) * lv.Q ^ (1500 : ℝ)) * ε) := by
      have hB1 : CmLe S.P (m + 1) (fun p => (cf.Bhat s - cf.B s) * p.2) (max S.P.hi 1 * ε) := by
        refine cmLe_mono_C ?_ (cmLe_snd_mul hP (cf.Bhat s - cf.B s))
        calc |cf.Bhat s - cf.B s| * max S.P.hi 1 ≤ ε * max S.P.hi 1 :=
              mul_le_mul_of_nonneg_right (hB_bd s hs) (by positivity)
          _ = max S.P.hi 1 * ε := by ring
      have hBhat_bd : |cf.Bhat s| ≤ (max Cr 0 + 1) * lv.Q ^ (1500 : ℝ) := by
        have hB_s := hcf.B_bd s (hI_sub hs)
        have hB_nn : 0 ≤ cf.B s := le_trans (by positivity) hB_s.1
        have hsqrt_lam : √(cf.lam s) ≤ lv.Q ^ (1500 : ℝ) := by
          have h1 : cf.lam s ≤ (lv.Q ^ (1500 : ℝ)) ^ 2 := by
            rw [← Real.rpow_natCast (lv.Q ^ (1500 : ℝ)) 2, ← Real.rpow_mul hQ_pos.le,
              show (1500 : ℝ) * ((2 : ℕ) : ℝ) = 3000 by norm_num]
            exact hlam_le
          have := Real.sqrt_le_sqrt h1
          rwa [Real.sqrt_sq (by positivity)] at this
        have hB_le : cf.B s ≤ max Cr 0 * lv.Q ^ (1500 : ℝ) := by
          have h1 : cf.B s ≤ Cr * √(cf.lam s) / lv.Q := hB_s.2
          have h2 : Cr * √(cf.lam s) / lv.Q ≤ max Cr 0 * √(cf.lam s) / 1 := by
            calc Cr * √(cf.lam s) / lv.Q ≤ max Cr 0 * √(cf.lam s) / lv.Q :=
                  div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)) hQ_pos.le
              _ ≤ max Cr 0 * √(cf.lam s) / 1 :=
                  div_le_div_of_nonneg_left (mul_nonneg (le_max_right _ _) (Real.sqrt_nonneg _)) zero_lt_one hQ1
          rw [div_one] at h2
          exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left hsqrt_lam (le_max_right _ _)))
        have hQ1500 : 1 ≤ lv.Q ^ (1500 : ℝ) := Real.one_le_rpow hQ1 (by norm_num)
        have hε1 : ε ≤ 1 := hε_le_req.trans (min_le_left _ _)
        have hε_Q1500 : ε ≤ 1 * lv.Q ^ (1500 : ℝ) := by rw [one_mul]; exact hε1.trans hQ1500
        calc |cf.Bhat s| = |cf.B s + (cf.Bhat s - cf.B s)| := by ring_nf
          _ ≤ |cf.B s| + |cf.Bhat s - cf.B s| := abs_add_le _ _
          _ ≤ max Cr 0 * lv.Q ^ (1500 : ℝ) + ε := by rw [abs_of_nonneg hB_nn]; exact add_le_add hB_le (hB_bd s hs)
          _ ≤ max Cr 0 * lv.Q ^ (1500 : ℝ) + 1 * lv.Q ^ (1500 : ℝ) := add_le_add le_rfl hε_Q1500
          _ = (max Cr 0 + 1) * lv.Q ^ (1500 : ℝ) := by ring
      have hB2 : CmLe S.P (m + 1) (fun p => cf.Bhat s * Z s p) ((max Cr 0 + 1) * lv.Q ^ (1500 : ℝ) * ε) :=
        cmLe_mono_C (mul_le_mul_of_nonneg_right hBhat_bd hε_pos.le)
          (cmLe_const_mul hP (cmLe_mono_order (by omega) hZ_cm))
      simpa only [add_mul] using cmLe_add hP hB1 hB2
    -- Term 4: `(Φ s (p.1, p.2 + Z s p)).1`
    have hT4 : CmLe S.P (m + 1) (fun p => (Φ s (p.1, p.2 + Z s p)).1) (Ccomp1 * ε) := by
      let fstL : ℝ × ℝ →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ
      have hfst_n : ‖fstL‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by rw [one_mul]; exact norm_fst_le v
      have hG_cd : ContDiff ℝ (m + 1 : ℕ) (fun z => (Φ s z).1) := fstL.contDiff.comp (hΦ_cm.1.of_le (by norm_cast; omega))
      have hG_bd : ∀ i ≤ m + 1, ∀ z, ‖iteratedFDeriv ℝ i (fun z => (Φ s z).1) z‖ ≤ ε := fun i hi z => by
        change ‖iteratedFDeriv ℝ i (fstL ∘ Φ s) z‖ ≤ ε
        rw [fstL.iteratedFDeriv_comp_left ((hΦ_cm.1.of_le (by exact_mod_cast (by omega : i ≤ m + 2))).contDiffAt) le_rfl]
        calc ‖fstL.compContinuousMultilinearMap _‖
            ≤ ‖fstL‖ * ‖iteratedFDeriv ℝ i (Φ s) z‖ := fstL.norm_compContinuousMultilinearMap_le _
          _ ≤ 1 * ε := mul_le_mul hfst_n (hΦ_cm.2 i (by omega) z) (norm_nonneg _) zero_le_one
          _ = ε := one_mul _
      exact hComp1 (fun z => (Φ s z).1) (Z s) ε hε_pos.le hG_cd hG_bd
        (cmLe_mono_C (hε_le_req.trans (min_le_left _ _)) (cmLe_mono_order (by omega) hZ_cm))
    -- Combine `lam s * (T1 + T2 + T3 + T4)`!
    have hsum12 := cmLe_add hP hT1 hT2
    have hsum34 := cmLe_add hP hT3 hT4
    have hsum1234 := cmLe_add hP hsum12 hsum34
    have hpt_eq : ∀ p ∈ (univ : Set ℝ) ×ˢ S.P.E,
        cf.lam s * (((graphVel ϱ k S.P (cf.lam s) (Z s) p).1 - (graphVel ϱ k S.P (cf.lam s) (fun _ => 0) p).1) +
          ((graphVel ϱ k S.P (cf.lam s) (fun _ => 0) p).1 - stripU S.P p.2) +
          (((cf.Bhat s - cf.B s) * p.2 + cf.Bhat s * Z s p) + (Φ s (p.1, p.2 + Z s p)).1)) = pt.csm s p := fun p _ => by
      dsimp only [pt, graphAZ, graphA, graphVel]; ring
    refine cmLe_mono_C ?_ (cmLe_congr hP hpt_eq (cmLe_const_mul hP hsum1234))
    rw [abs_of_pos hlam_pos]
    have hQ1500_le : lv.Q ^ (1500 : ℝ) ≤ lv.Q ^ (3000 * ((m : ℝ) + 2)) :=
      Real.rpow_le_rpow_of_exponent_le hQ1 (by linarith)
    have h1_le_Q : (1 : ℝ) ≤ lv.Q ^ (3000 * ((m : ℝ) + 2)) :=
      Real.one_le_rpow hQ1 (by positivity)
    have hQ_prod : lv.Q ^ (3000 : ℝ) * lv.Q ^ (3000 * ((m : ℝ) + 2)) ≤ lv.Q ^ E_pow := by
      rw [← Real.rpow_add hQ_pos]
      exact Real.rpow_le_rpow_of_exponent_le hQ1 (by dsimp only [E_pow]; linarith)
    have hinner :
        (M_lam ^ (m + 1) * max Csv 0 * δt + Cfl * ε) +
        ((max S.P.hi 1 + (max Cr 0 + 1) * lv.Q ^ (1500 : ℝ)) * ε + Ccomp1 * ε) ≤
        K_csm * lv.Q ^ (3000 * ((m : ℝ) + 2)) * ε := by
      set Qm : ℝ := lv.Q ^ (3000 * ((m : ℝ) + 2))
      have hCr_nn : 0 ≤ max Cr 0 + 1 := by linarith [le_max_right Cr 0]
      have hhi_nn : 0 ≤ max S.P.hi 1 := by positivity
      have h1 : Cfl * ε ≤ Cfl * Qm * ε :=
        mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hCfl_pos.le h1_le_Q) hε_pos.le
      have h2 : max S.P.hi 1 * ε ≤ max S.P.hi 1 * Qm * ε :=
        mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hhi_nn h1_le_Q) hε_pos.le
      have h3 : (max Cr 0 + 1) * lv.Q ^ (1500 : ℝ) * ε ≤ (max Cr 0 + 1) * Qm * ε :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hQ1500_le hCr_nn) hε_pos.le
      have h4 : Ccomp1 * ε ≤ Ccomp1 * Qm * ε :=
        mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hCcomp1.le h1_le_Q) hε_pos.le
      dsimp only [δt, K_csm]
      linarith
    have hK_csm_nn : 0 ≤ K_csm := by
      dsimp only [K_csm]
      have : 0 ≤ max Cr 0 + 1 := by linarith [le_max_right Cr 0]
      have : 0 ≤ max S.P.hi 1 := by positivity
      have : 0 ≤ M_lam ^ (m + 1) * max Csv 0 := by positivity
      linarith [hCfl_pos, hCcomp1]
    calc cf.lam s * _ ≤ lv.Q ^ (3000 : ℝ) * (K_csm * lv.Q ^ (3000 * ((m : ℝ) + 2)) * ε) :=
          mul_le_mul hlam_le hinner (by positivity) (by positivity)
      _ = K_csm * (lv.Q ^ (3000 : ℝ) * lv.Q ^ (3000 * ((m : ℝ) + 2))) * ε := by ring
      _ ≤ K_csm * lv.Q ^ E_pow * ε :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hQ_prod hK_csm_nn) hε_pos.le
  -- Assemble `pt`, `pt.cr = 0`, `pt.OK`, and the pointwise linearization identity!
  have hK_csm_le : K_csm ≤ K_all := by
    have : K_csm ≤ max (max K_csm K_R) (max (1 / ε_req) d_req) := (le_max_left _ _).trans (le_max_left _ _)
    linarith
  have hK_R_le : K_R ≤ K_all := by
    have : K_R ≤ max (max K_csm K_R) (max (1 / ε_req) d_req) := (le_max_right _ _).trans (le_max_left _ _)
    linarith
  refine ⟨pt, fun _ _ => rfl, fun _ _ => rfl, ?_, ?_⟩
  · -- Prove `pt.OK N S.P m I (lv.Q ^ (-P₁))`!
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · -- 1. `csm_bd`
      intro s hs
      refine ⟨(hcsm_props s hs).1, cmLe_mono_C ?_ (hcsm_props s hs).2⟩
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK_csm_le (by positivity)) hε_pos.le).trans hK_Q_le
    · -- 2. `cr_bd`
      intro s _
      exact ⟨fun _ => rfl, contDiffOn_const, Nonlinear.HmLe_zero_fun N S.P m (lv.Q ^ (-P₁))⟩
    · -- 3. `R_lin`
      intro s hs f g t p hpE
      have hlam_pos : 0 < cf.lam s := lt_of_lt_of_le hlamf_pos (hlam_bd0 s (hI_sub hs)).1
      have hZt_eps : CmLe S.P 2 (fun q => Z s (cf.lam s * q.1, q.2)) (stripExtSmallEps hP) :=
        cmLe_mono_C (hZt_le_req.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
          (cmLe_mono_order (by omega) (hZt_Cm s hs))
      have h0_eps : CmLe S.P 2 (fun _ => (0 : ℝ)) (stripExtSmallEps hP) := cmLe_zero (stripExtSmallEps_pos hP).le
      have hk4 : KindOK (4 * (S.P.hi + 1)) k := by
        cases k with
        | none => trivial
        | some d => exact ((le_max_left _ _).trans (le_max_left _ _)).trans hk_req
      have hqf_per : PerX N (fun q => S.P.p q.2 * repV f q) := fun q => by dsimp only; rw [hrepV_per f q]
      have hqg_per : PerX N (fun q => S.P.p q.2 * repV g q) := fun q => by dsimp only; rw [hrepV_per g q]
      have hqf_cd1 : ContDiffOn ℝ (1 : ℕ) (fun q => S.P.p q.2 * repV f q) (univ ×ˢ S.P.E) :=
        ((profile_p_smooth hP).of_le (by simp) |>.comp contDiff_snd).contDiffOn.mul (hrepV_cd1 f)
      have hqg_cd1 : ContDiffOn ℝ (1 : ℕ) (fun q => S.P.p q.2 * repV g q) (univ ×ˢ S.P.E) :=
        ((profile_p_smooth hP).of_le (by simp) |>.comp contDiff_snd).contDiffOn.mul (hrepV_cd1 g)
      have hlin_q : (fun q => S.P.p q.2 * repV (fun a => f a + t * g a) q) =
          fun q => (S.P.p q.2 * repV f q) + t * (S.P.p q.2 * repV g q) := by
        ext q; rw [hrepV_lin f g t]; ring
      dsimp only [pt]
      rw [hlin_q]
      have h1 := (dxT_props_of_c1 ϱ hP hN_pos hlam_pos hZt_eps).2 hqf_per hqf_cd1 hqg_per hqg_cd1 k hk4 t hpE
      have h2 := (dxT_props_of_c1 ϱ hP hN_pos hlam_pos (Z := fun _ => 0) h0_eps).2 hqf_per hqf_cd1 hqg_per hqg_cd1 none trivial t hpE
      rw [h1, h2]; ring
    · -- 4. `R_bd`
      intro s hs i hi f A hf_per hf_cont hf_hm
      have hlam_pos : 0 < cf.lam s := lt_of_lt_of_le hlamf_pos (hlam_bd0 s (hI_sub hs)).1
      have hlam_le : cf.lam s ≤ lv.Q ^ (3000 : ℝ) := le_rpow_3000 (hlam_bd0 s (hI_sub hs)).2
      have hZ_per := (hZ_bd s hs).1
      have hΦ_per := (hΦ_bd s hs).1
      have hZ_cm := (hZ_bd s hs).2
      have hΦ_cm := (hΦ_bd s hs).2
      have hZt_eps : CmLe S.P 2 (fun q => Z s (cf.lam s * q.1, q.2)) (stripExtSmallEps hP) :=
        cmLe_mono_C (hZt_le_req.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
          (cmLe_mono_order (by omega) (hZt_Cm s hs))
      have h0_eps : CmLe S.P 2 (fun _ => (0 : ℝ)) (stripExtSmallEps hP) := cmLe_zero (stripExtSmallEps_pos hP).le
      have hk4 : KindOK (4 * (S.P.hi + 1)) k := by
        cases k with
        | none => trivial
        | some d => exact ((le_max_left _ _).trans (le_max_left _ _)).trans hk_req
      -- Express `-lam * ∂_x graphAZ` as `-dx (pt.csm s)` since `stripU y + B * y` is `x`-independent!
      have hcsm_dx_eq : ∀ p : ℝ × ℝ,
          deriv (fun x => pt.csm s (x, p.2)) p.1 =
            cf.lam s * deriv (fun x => graphAZ ϱ k S.P (cf.lam s) (cf.Bhat s) (Φ s) (Z s) (x, p.2)) p.1 := fun p => by
        have hfun : (fun x => pt.csm s (x, p.2)) =
            fun x => cf.lam s * (graphAZ ϱ k S.P (cf.lam s) (cf.Bhat s) (Φ s) (Z s) (x, p.2) -
              (stripU S.P p.2 + cf.B s * p.2)) := rfl
        rw [hfun, deriv_const_mul_field, deriv_sub_const]
      have hterm_az_cm : CmLe S.P m
          (fun p => -(cf.lam s * deriv (fun x => graphAZ ϱ k S.P (cf.lam s) (cf.Bhat s) (Φ s) (Z s) (x, p.2)) p.1))
          (K_csm * lv.Q ^ E_pow * ε) := by
        have h1 := cmLe_neg hP (cmLe_dx hP (hcsm_props s hs).2)
        exact cmLe_congr hP (fun p _ => by dsimp only [dx]; rw [hcsm_dx_eq p]) h1
      have hterm_div_cm : CmLe S.P m
          (fun p => divΦ (cf.lam s) (Φ s) (p.1, p.2 + Z s p))
          (2 * Cdiv * lv.Q ^ E_pow * ε) := by
        have h1 := hDiv (cf.lam s) (Φ s) (Z s) ε hε_pos.le hΦ_cm
          (cmLe_mono_C (hε_le_req.trans (min_le_left _ _)) (cmLe_mono_order (by omega) hZ_cm))
        refine cmLe_mono_C ?_ h1
        rw [abs_of_pos hlam_pos]
        have h2 : max 1 (cf.lam s) ≤ lv.Q ^ E_pow :=
          (hmax_lam_le s hs).trans (Real.rpow_le_rpow_of_exponent_le hQ1 (by dsimp only [E_pow]; linarith))
        have h3 : cf.lam s + 1 ≤ 2 * lv.Q ^ E_pow := by
          have hge1 : 1 ≤ lv.Q ^ E_pow := Real.one_le_rpow hQ1 (by dsimp only [E_pow]; positivity)
          have hlam_le' : cf.lam s ≤ lv.Q ^ E_pow := (le_max_right 1 _).trans h2
          linarith
        calc Cdiv * (cf.lam s + 1) * ε ≤ Cdiv * (2 * lv.Q ^ E_pow) * ε :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 hCdiv.le) hε_pos.le
          _ = 2 * Cdiv * lv.Q ^ E_pow * ε := by ring
      have hcoef_cm : CmLe S.P m
          (fun p => -(cf.lam s * deriv (fun x => graphAZ ϱ k S.P (cf.lam s) (cf.Bhat s) (Φ s) (Z s) (x, p.2)) p.1) +
            divΦ (cf.lam s) (Φ s) (p.1, p.2 + Z s p))
          ((K_csm + 2 * Cdiv) * lv.Q ^ E_pow * ε) := by
        simpa only [add_mul] using cmLe_add hP hterm_az_cm hterm_div_cm
      have hderiv_per : ∀ p : ℝ × ℝ,
          deriv (fun x => graphAZ ϱ k S.P (cf.lam s) (cf.Bhat s) (Φ s) (Z s) (x, p.2)) (p.1 + 2 * π * N) =
          deriv (fun x => graphAZ ϱ k S.P (cf.lam s) (cf.Bhat s) (Φ s) (Z s) (x, p.2)) p.1 := fun p => by
        have hsh : deriv (fun x => pt.csm s (x, p.2)) (p.1 + 2 * π * N) = deriv (fun x => pt.csm s (x, p.2)) p.1 := by
          have hcomp := deriv_comp_add_const (fun x => pt.csm s (x, p.2)) (2 * π * (N : ℝ)) p.1
          have hper_fn : (fun x => pt.csm s (x + 2 * π * (N : ℝ), p.2)) = fun x => pt.csm s (x, p.2) :=
            funext fun x => (hcsm_props s hs).1 (x, p.2)
          rw [hper_fn] at hcomp; exact hcomp.symm
        have h1 := hcsm_dx_eq (p.1 + 2 * π * (N : ℝ), p.2)
        have h2 := hcsm_dx_eq p
        exact mul_left_cancel₀ hlam_pos.ne' (h1.symm.trans (hsh.trans h2))
      have hdiv_per : ∀ p : ℝ × ℝ,
          divΦ (cf.lam s) (Φ s) (p.1 + 2 * π * N, p.2 + Z s (p.1 + 2 * π * N, p.2)) =
          divΦ (cf.lam s) (Φ s) (p.1, p.2 + Z s p) :=
        divΦ_perX ((hΦ_cm.1.of_le (show ((1 : ℕ) : WithTop ℕ∞) ≤ ((m + 2 : ℕ) : WithTop ℕ∞) from by
          exact_mod_cast (by omega : 1 ≤ m + 2))).differentiable (by simp)) hΦ_per hZ_per
      have hcoef_per : PerX N (fun p => -(cf.lam s * deriv (fun x => graphAZ ϱ k S.P (cf.lam s) (cf.Bhat s) (Φ s) (Z s) (x, p.2)) p.1) +
          divΦ (cf.lam s) (Φ s) (p.1, p.2 + Z s p)) := fun p => by
        dsimp only; rw [hderiv_per p, hdiv_per p]
      -- Periodicity of `pt.R s f`:
      have hR_per : PerX N (pt.R s f) := fun p => by
        dsimp only [pt]
        have hq_per : PerX N (fun q => S.P.p q.2 * repV f q) := fun q => by dsimp only; rw [hrepV_per f q]
        rw [hderiv_per p, hdiv_per p, hf_per p,
          dxT_perX ϱ k (cf.lam s) N S.P hZ_per hq_per p,
          dxT_perX ϱ none (cf.lam s) N S.P (fun _ => rfl) hq_per p]
      -- Continuity of `pt.R s f` on `univ ×ˢ S.P.E`:
      have hR_cont : ContinuousOn (pt.R s f) (univ ×ˢ S.P.E) := by
        have hq_per : PerX N (fun q => S.P.p q.2 * repV f q) := fun q => by dsimp only; rw [hrepV_per f q]
        have hq_cd1 : ContDiffOn ℝ (1 : ℕ) (fun q => S.P.p q.2 * repV f q) (univ ×ˢ S.P.E) :=
          ((profile_p_smooth hP).of_le (by simp) |>.comp contDiff_snd).contDiffOn.mul (hrepV_cd1 f)
        have h1 : ContinuousOn (fun p =>
            (-(cf.lam s * deriv (fun x => graphAZ ϱ k S.P (cf.lam s) (cf.Bhat s) (Φ s) (Z s) (x, p.2)) p.1) +
              divΦ (cf.lam s) (Φ s) (p.1, p.2 + Z s p)) * f p) (univ ×ˢ S.P.E) :=
          hcoef_cm.1.continuousOn.mul hf_cont
        have h2 : ContinuousOn (dxT ϱ k (cf.lam s) S.P (Z s) (fun q => S.P.p q.2 * repV f q)) (univ ×ˢ S.P.E) :=
          dxT_continuousOn_of_c1 ϱ hP hN_pos hlam_pos hZt_eps hq_per hq_cd1 hk4
        have h3 : ContinuousOn (dxT ϱ none (cf.lam s) S.P (fun _ => 0) (fun q => S.P.p q.2 * repV f q)) (univ ×ˢ S.P.E) :=
          dxT_continuousOn_of_c1 ϱ hP hN_pos hlam_pos (Z := fun _ => 0) h0_eps hq_per hq_cd1 trivial
        exact h1.add (continuousOn_const.mul (h2.sub h3))
      -- `HmLe N S.P i` bound on `pt.R s f`:
      have hK_csm_nn : 0 ≤ K_csm := by
        dsimp only [K_csm]
        have : 0 ≤ max Cr 0 + 1 := by linarith [le_max_right Cr 0]
        have : 0 ≤ max S.P.hi 1 := by positivity
        have : 0 ≤ M_lam ^ (m + 1) * max Csv 0 := by positivity
        linarith [hCfl_pos, hCcomp1]
      have hf_hm_abs : HmLe N S.P i f |A| := hmLe_abs hf_hm
      have hterm1_hm : HmLe N S.P i
          (fun p => (-(cf.lam s * deriv (fun x => graphAZ ϱ k S.P (cf.lam s) (cf.Bhat s) (Φ s) (Z s) (x, p.2)) p.1) +
            divΦ (cf.lam s) (Φ s) (p.1, p.2 + Z s p)) * f p)
          (max Cmul1 Cmul2 * (K_csm + 2 * Cdiv) * lv.Q ^ E_pow * ε * |A|) := by
        have hB_nn : 0 ≤ (K_csm + 2 * Cdiv) * lv.Q ^ E_pow * ε := by positivity
        cases hi with
        | inl hi_eq =>
          subst hi_eq
          have hmul := hMul1 N _ f _ |A| hN_pos hB_nn (abs_nonneg A) hcoef_per (cmLe_mono_order (by omega) hcoef_cm) hf_hm_abs
          refine Nonlinear.HmLe_mono_C (by positivity) ?_ hmul
          have h1 : Cmul1 ≤ max Cmul1 Cmul2 := le_max_left _ _
          have h2 : 0 ≤ (K_csm + 2 * Cdiv) * lv.Q ^ E_pow * ε * |A| := by positivity
          calc Cmul1 * ((K_csm + 2 * Cdiv) * lv.Q ^ E_pow * ε) * |A|
              = Cmul1 * ((K_csm + 2 * Cdiv) * lv.Q ^ E_pow * ε * |A|) := by ring
            _ ≤ max Cmul1 Cmul2 * ((K_csm + 2 * Cdiv) * lv.Q ^ E_pow * ε * |A|) := mul_le_mul_of_nonneg_right h1 h2
            _ = max Cmul1 Cmul2 * (K_csm + 2 * Cdiv) * lv.Q ^ E_pow * ε * |A| := by ring
        | inr hi_eq =>
          subst hi_eq
          have hmul := hMul2 N _ f _ |A| hN_pos hB_nn (abs_nonneg A) hcoef_per hcoef_cm hf_hm_abs
          refine Nonlinear.HmLe_mono_C (by positivity) ?_ hmul
          have h1 : Cmul2 ≤ max Cmul1 Cmul2 := le_max_right _ _
          have h2 : 0 ≤ (K_csm + 2 * Cdiv) * lv.Q ^ E_pow * ε * |A| := by positivity
          calc Cmul2 * ((K_csm + 2 * Cdiv) * lv.Q ^ E_pow * ε) * |A|
              = Cmul2 * ((K_csm + 2 * Cdiv) * lv.Q ^ E_pow * ε * |A|) := by ring
            _ ≤ max Cmul1 Cmul2 * ((K_csm + 2 * Cdiv) * lv.Q ^ E_pow * ε * |A|) := mul_le_mul_of_nonneg_right h1 h2
            _ = max Cmul1 Cmul2 * (K_csm + 2 * Cdiv) * lv.Q ^ E_pow * ε * |A| := by ring
      have hterm2_hm : HmLe N S.P i
          (fun p => cf.lam s * (dxT ϱ k (cf.lam s) S.P (Z s) (fun q => S.P.p q.2 * repV f q) p -
            dxT ϱ none (cf.lam s) S.P (fun _ => 0) (fun q => S.P.p q.2 * repV f q) p))
          (2 * CdxT * M_lam ^ m * lv.Q ^ E_pow * ε * |A|) := by
        have hrep_eq : ∀ q : ℝ × ℝ, q.2 ∈ S.P.E → repV f q = sobolevRep N S.P f q := fun q _ => by
          have hfV : f ∈ V := ⟨hf_per, |A|, abs_nonneg A, Nonlinear.HmLe_mono_m (by omega) hf_hm_abs⟩
          dsimp only [repV]; rw [hprojV_eq hfV]
        have hdxT_eq : ∀ p : ℝ × ℝ, p.2 ∈ S.P.E →
            cf.lam s * (dxT ϱ k (cf.lam s) S.P (Z s) (fun q => S.P.p q.2 * sobolevRep N S.P f q) p -
              dxT ϱ none (cf.lam s) S.P (fun _ => 0) (fun q => S.P.p q.2 * sobolevRep N S.P f q) p) =
            cf.lam s * (dxT ϱ k (cf.lam s) S.P (Z s) (fun q => S.P.p q.2 * repV f q) p -
              dxT ϱ none (cf.lam s) S.P (fun _ => 0) (fun q => S.P.p q.2 * repV f q) p) := fun p _ => by
          have hq_eq : ∀ q : ℝ × ℝ, q.2 ∈ S.P.E → S.P.p q.2 * sobolevRep N S.P f q = S.P.p q.2 * repV f q :=
            fun q hq => by rw [hrep_eq q hq]
          rw [dxT_congr_E ϱ k (cf.lam s) hP (Z s) hq_eq,
            dxT_congr_E ϱ none (cf.lam s) hP (fun _ => 0) hq_eq]
        set δt : ℝ := lv.Q ^ (3000 * ((m : ℝ) + 2)) * ε
        have hdx_raw := hDxT i hi N (cf.lam s) k (Z s) f δt ε |A| hN hlam_pos
          (by cases k <;> [trivial; exact ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans hk_req])
          (fun d hd => by
            subst hd
            have hdk : 1 / ε ≤ d := hkind
            have hd_pos : 0 < d := lt_of_lt_of_le hd_req_pos hk_req
            rw [one_div, inv_le_comm₀ hd_pos hε_pos]
            rwa [one_div] at hdk)
          hε_pos.le hZ_per (by positivity)
          (hZt_le_req.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))))))
          (hZt_Cm s hs) hf_per (abs_nonneg A) hf_hm_abs
        have hdx_congr : HmLe N S.P i
            (fun p => cf.lam s * (dxT ϱ k (cf.lam s) S.P (Z s) (fun q => S.P.p q.2 * repV f q) p -
              dxT ϱ none (cf.lam s) S.P (fun _ => 0) (fun q => S.P.p q.2 * repV f q) p))
            (CdxT * (max (cf.lam s) (cf.lam s)⁻¹) ^ m * (δt + ε) * |A|) :=
          Nonlinear.HmLe_congr_E hdxT_eq hdx_raw
        have hmax_nn : 0 ≤ max (cf.lam s) (cf.lam s)⁻¹ := le_trans hlam_pos.le (le_max_left _ _)
        have hδt_nn : 0 ≤ δt := mul_nonneg (Real.rpow_nonneg hQ_pos.le _) hε_pos.le
        refine Nonlinear.HmLe_mono_C (mul_nonneg (mul_nonneg (mul_nonneg hCdxT.le (pow_nonneg hmax_nn m)) (add_nonneg hδt_nn hε_pos.le)) (abs_nonneg A)) ?_ hdx_congr
        have hmax_pow : (max (cf.lam s) (cf.lam s)⁻¹) ^ m ≤ M_lam ^ m * lv.Q ^ (3000 * (m : ℝ)) := by
          calc (max (cf.lam s) (cf.lam s)⁻¹) ^ m
              ≤ (M_lam * lv.Q ^ (3000 : ℝ)) ^ m := pow_le_pow_left₀ hmax_nn (hmax_both_le s hs) m
            _ = M_lam ^ m * (lv.Q ^ (3000 : ℝ)) ^ m := mul_pow _ _ _
            _ = M_lam ^ m * lv.Q ^ (3000 * (m : ℝ)) := by
                rw [← Real.rpow_natCast (lv.Q ^ (3000 : ℝ)) m, ← Real.rpow_mul hQ_pos.le]
        have h1_le_Q : (1 : ℝ) ≤ lv.Q ^ (3000 * ((m : ℝ) + 2)) := Real.one_le_rpow hQ1 (by positivity)
        have hδ_add : δt + ε ≤ 2 * lv.Q ^ (3000 * ((m : ℝ) + 2)) * ε := by
          have h1 : ε ≤ lv.Q ^ (3000 * ((m : ℝ) + 2)) * ε := le_mul_of_one_le_left hε_pos.le h1_le_Q
          dsimp only [δt]; linarith
        have hQ_exp_le : lv.Q ^ (3000 * (m : ℝ)) * lv.Q ^ (3000 * ((m : ℝ) + 2)) ≤ lv.Q ^ E_pow := by
          rw [← Real.rpow_add hQ_pos]
          exact Real.rpow_le_rpow_of_exponent_le hQ1 (by dsimp only [E_pow]; linarith)
        calc CdxT * (max (cf.lam s) (cf.lam s)⁻¹) ^ m * (δt + ε) * |A|
            ≤ CdxT * (M_lam ^ m * lv.Q ^ (3000 * (m : ℝ))) * (2 * lv.Q ^ (3000 * ((m : ℝ) + 2)) * ε) * |A| := by
              have h1 : CdxT * (max (cf.lam s) (cf.lam s)⁻¹) ^ m ≤ CdxT * (M_lam ^ m * lv.Q ^ (3000 * (m : ℝ))) :=
                mul_le_mul_of_nonneg_left hmax_pow hCdxT.le
              exact mul_le_mul_of_nonneg_right (mul_le_mul h1 hδ_add (by positivity) (by positivity)) (abs_nonneg A)
          _ = 2 * CdxT * M_lam ^ m * (lv.Q ^ (3000 * (m : ℝ)) * lv.Q ^ (3000 * ((m : ℝ) + 2))) * ε * |A| := by ring
          _ ≤ 2 * CdxT * M_lam ^ m * lv.Q ^ E_pow * ε * |A| := by
              have h1 : 0 ≤ 2 * CdxT * M_lam ^ m := by positivity
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hQ_exp_le h1) hε_pos.le) (abs_nonneg A)
      have hsum_hm := Nonlinear.HmLe_add
        (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (le_trans hCmul1.le (le_max_left _ _)) (add_nonneg hK_csm_nn (mul_nonneg zero_le_two hCdiv.le))) (Real.rpow_nonneg hQ_pos.le _)) hε_pos.le) (abs_nonneg A))
        (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hCdxT.le) (pow_nonneg (le_trans zero_le_one hMlam_ge1) m)) (Real.rpow_nonneg hQ_pos.le _)) hε_pos.le) (abs_nonneg A))
        hterm1_hm hterm2_hm
      have hsum_bd : HmLe N S.P i (pt.R s f) (lv.Q ^ (-P₁) * |A|) := by
        have h1 : max Cmul1 Cmul2 * (K_csm + 2 * Cdiv) * lv.Q ^ E_pow * ε * |A| +
            2 * CdxT * M_lam ^ m * lv.Q ^ E_pow * ε * |A| =
            K_R * lv.Q ^ E_pow * ε * |A| := by dsimp only [K_R]; ring
        have hKR_nn : 0 ≤ K_R := by
          dsimp only [K_R]
          exact add_nonneg (mul_nonneg (le_trans hCmul1.le (le_max_left _ _)) (add_nonneg hK_csm_nn (mul_nonneg zero_le_two hCdiv.le)))
            (mul_nonneg (mul_nonneg zero_le_two hCdxT.le) (pow_nonneg (le_trans zero_le_one hMlam_ge1) m))
        refine Nonlinear.HmLe_mono_C (by rw [h1]; exact mul_nonneg (mul_nonneg (mul_nonneg hKR_nn (Real.rpow_nonneg hQ_pos.le _)) hε_pos.le) (abs_nonneg A)) ?_ hsum_hm
        rw [h1]
        have h2 : K_R * lv.Q ^ E_pow * ε ≤ lv.Q ^ (-P₁) :=
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK_R_le (by positivity)) hε_pos.le).trans hK_Q_le
        exact mul_le_mul_of_nonneg_right h2 (abs_nonneg A)
      have hsq_eq : (lv.Q ^ (-P₁) * |A|) ^ 2 = (lv.Q ^ (-P₁) * A) ^ 2 := by
        rw [mul_pow, sq_abs, ← mul_pow]
      exact ⟨hR_per, hR_cont, Nonlinear.HmLe_mono_sq hsq_eq.le hsum_bd⟩
    · -- 5. `meas`
      intro p hpE
      have hlam_meas : AEStronglyMeasurable cf.lam (volume.restrict I) :=
        (hlam_cont0.mono hI_sub).aestronglyMeasurable measurableSet_Icc
      have hB_meas : AEStronglyMeasurable cf.B (volume.restrict I) :=
        (hcf.B_cont.mono hI_sub).aestronglyMeasurable measurableSet_Icc
      have hBhat_meas : AEStronglyMeasurable cf.Bhat (volume.restrict I) :=
        (hcf.Bhat_cont.mono hI_sub).aestronglyMeasurable measurableSet_Icc
      have hae_I : ∀ᵐ s ∂(volume.restrict I), s ∈ I := ae_restrict_mem measurableSet_Icc
      have hlam_pos_ae : ∀ᵐ s ∂(volume.restrict I), 0 < cf.lam s :=
        hae_I.mono fun s hs => lt_of_lt_of_le hlamf_pos (hlam_bd0 s (hI_sub hs)).1
      have hlam_bd_ae : ∀ᵐ s ∂(volume.restrict I), 0 < cf.lam s ∧ cf.lam s ≤ lv.Q ^ (3000 : ℝ) :=
        hae_I.mono fun s hs => ⟨lt_of_lt_of_le hlamf_pos (hlam_bd0 s (hI_sub hs)).1,
          le_rpow_3000 (hlam_bd0 s (hI_sub hs)).2⟩
      have hZ_per_ae : ∀ᵐ s ∂(volume.restrict I), PerX N (Z s) := hae_I.mono fun s hs => (hZ_bd s hs).1
      have hZ_cd_ae : ∀ᵐ s ∂(volume.restrict I), ContDiffOn ℝ (1 : ℕ) (Z s) (univ ×ˢ S.P.E) :=
        hae_I.mono fun s hs => (hZ_bd s hs).2.1.of_le (by exact_mod_cast (by omega : 1 ≤ m + 2))
      have hZ_ok_ae : ∀ᵐ s ∂(volume.restrict I), GraphOK S.P (Z s) := hae_I.mono hZ_ok
      have hΦ_cd_ae : ∀ᵐ s ∂(volume.restrict I), ContDiff ℝ (2 : ℕ) (Φ s) :=
        hae_I.mono fun s hs => (hΦ_bd s hs).2.1.of_le (by exact_mod_cast (by omega : 2 ≤ m + 2))
      have hZt_eps_ae : ∀ᵐ s ∂(volume.restrict I),
          CmLe S.P 2 (fun q => Z s (cf.lam s * q.1, q.2)) (stripExtSmallEps hP) :=
        hae_I.mono fun s hs =>
          cmLe_mono_C (hZt_le_req.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
            (cmLe_mono_order (by omega) (hZt_Cm s hs))
      have hfull_conv : k = none → ∀ q : ℝ × ℝ, q.2 ∈ S.P.E →
          ∀ᵐ s ∂(volume.restrict I), ∃ L : ℝ × ℝ, Tendsto (fun d : ℝ => graphVel ϱ (some d) S.P (cf.lam s) (Z s) q) atTop (𝓝 L) := by
        intro _ q hqE
        filter_upwards [hae_I] with s hs
        exact graphVel_tendsto_of_cut_vs_full ϱ hP (m := m - 1) (by
          simpa only [show m - 1 + 1 = m by omega] using hCF) hN
          (lt_of_lt_of_le hlamf_pos (hlam_bd0 s (hI_sub hs)).1) (by positivity)
          (hZt_le_req.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))))
          (hZ_bd s hs).1 (by simpa only [show m - 1 + 3 = m + 2 by omega] using hZt_Cm s hs) hqE
      have hAZ_diff_ae : ∀ q : ℝ × ℝ, q.2 ∈ S.P.E →
          ∀ᵐ s ∂(volume.restrict I), DifferentiableAt ℝ (fun x => graphAZ ϱ k S.P (cf.lam s) (cf.Bhat s) (Φ s) (Z s) (x, q.2)) q.1 := by
        intro q hqE
        filter_upwards [hae_I] with s hs
        have hlam_pos : 0 < cf.lam s := lt_of_lt_of_le hlamf_pos (hlam_bd0 s (hI_sub hs)).1
        have hcd1 := (hcsm_props s hs).2.1.of_le (show ((1 : ℕ) : WithTop ℕ∞) ≤ ((m + 1 : ℕ) : WithTop ℕ∞) from by
          exact_mod_cast (by omega : 1 ≤ m + 1))
        have hdiff_csm : DifferentiableAt ℝ (fun x => pt.csm s (x, q.2)) q.1 := by
          have hcomp : ContDiffOn ℝ (1 : ℕ) (fun x : ℝ => pt.csm s (x, q.2)) univ :=
            hcd1.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun x _ => ⟨trivial, hqE⟩
          exact (hcomp.differentiableOn (by simp)).differentiableAt Filter.univ_mem
        have hfun : (fun x => graphAZ ϱ k S.P (cf.lam s) (cf.Bhat s) (Φ s) (Z s) (x, q.2)) =
            fun x => (cf.lam s)⁻¹ * pt.csm s (x, q.2) + (stripU S.P q.2 + cf.B s * q.2) := by
          ext x; dsimp only [pt]; field_simp [hlam_pos.ne']; ring
        rw [hfun]
        exact (hdiff_csm.const_mul (cf.lam s)⁻¹).add_const _
      have hmeas_pack := aestronglyMeasurable_graphAZ_dx_divΦ ϱ hP hN_pos hlam_meas hBhat_meas
        hlam_pos_ae hZ_per_ae hZ_cd_ae hZ_ok_ae hΦ_cd_ae
        (fun q _ => (hmeas_ZΦ q).1) (fun z => (hmeas_ZΦ z).2)
        (fun d hd => by subst hd; exact lt_of_lt_of_le hd_req_pos hk_req)
        hfull_conv hAZ_diff_ae hpE
      refine ⟨?_, aestronglyMeasurable_const, fun f => ?_⟩
      · -- `AEStronglyMeasurable (fun s => pt.csm s p)`
        exact hlam_meas.mul (hmeas_pack.1.sub (aestronglyMeasurable_const.add (hB_meas.mul aestronglyMeasurable_const)))
      · -- `AEStronglyMeasurable (fun s => pt.R s f p)`
        have hq_per : PerX N (fun q => S.P.p q.2 * repV f q) := fun q => by dsimp only; rw [hrepV_per f q]
        have hq_cd1 : ContDiffOn ℝ (1 : ℕ) (fun q => S.P.p q.2 * repV f q) (univ ×ˢ S.P.E) :=
          ((profile_p_smooth hP).of_le (by simp) |>.comp contDiff_snd).contDiffOn.mul (hrepV_cd1 f)
        have hk4 : KindOK (4 * (S.P.hi + 1)) k := by
          cases k with
          | none => trivial
          | some d => exact ((le_max_left _ _).trans (le_max_left _ _)).trans hk_req
        have hdx1 := aestronglyMeasurable_dxT ϱ hP hN_pos (by positivity : 0 < lv.Q ^ (3000 : ℝ)) hk4
          hlam_meas hlam_bd_ae hZt_eps_ae (fun q _ => (hmeas_ZΦ q).1) hq_per hq_cd1 hpE
        have hdx2 := aestronglyMeasurable_dxT ϱ (k := none) hP hN_pos (by positivity : 0 < lv.Q ^ (3000 : ℝ))
          (Z := fun _ _ => 0) trivial
          hlam_meas hlam_bd_ae (Eventually.of_forall fun _ => cmLe_zero (stripExtSmallEps_pos hP).le)
          (fun _ _ => aestronglyMeasurable_const) hq_per hq_cd1 hpE
        exact (((hlam_meas.mul hmeas_pack.2.1).neg.add hmeas_pack.2.2).mul aestronglyMeasurable_const).add
          (hlam_meas.mul (hdx1.sub hdx2))
  · -- Pointwise linearization identity for `HmGraph N S.P (m - 1) f A`!
    intro s hs f A hf p hpE
    have hlam_pos : 0 < cf.lam s := lt_of_lt_of_le hlamf_pos (hlam_bd0 s (hI_sub hs)).1
    have hAZ_diff : DifferentiableAt ℝ (fun x => graphAZ ϱ k S.P (cf.lam s) (cf.Bhat s) (Φ s) (Z s) (x, p.2)) p.1 := by
      have hcd1 := (hcsm_props s hs).2.1.of_le (show ((1 : ℕ) : WithTop ℕ∞) ≤ ((m + 1 : ℕ) : WithTop ℕ∞) from by
        exact_mod_cast (by omega : 1 ≤ m + 1))
      have hdiff_csm : DifferentiableAt ℝ (fun x => pt.csm s (x, p.2)) p.1 := by
        have hcomp : ContDiffOn ℝ (1 : ℕ) (fun x : ℝ => pt.csm s (x, p.2)) univ :=
          hcd1.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun x _ => ⟨trivial, hpE⟩
        exact (hcomp.differentiableOn (by simp)).differentiableAt Filter.univ_mem
      have hfun : (fun x => graphAZ ϱ k S.P (cf.lam s) (cf.Bhat s) (Φ s) (Z s) (x, p.2)) =
          fun x => (cf.lam s)⁻¹ * pt.csm s (x, p.2) + (stripU S.P p.2 + cf.B s * p.2) := by
        ext x; dsimp only [pt]; field_simp [hlam_pos.ne']; ring
      rw [hfun]
      exact (hdiff_csm.const_mul (cf.lam s)⁻¹).add_const _
    have hf_diff : DifferentiableAt ℝ (fun x => f (x, p.2)) p.1 := by
      have hcomp : ContDiffOn ℝ (1 : ℕ) (fun x : ℝ => f (x, p.2)) univ :=
        hf.c1.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun x _ => ⟨trivial, hpE⟩
      exact (hcomp.differentiableOn (by simp)).differentiableAt Filter.univ_mem
    have hflat_AZ : ∀ x : ℝ, graphAZ ϱ none S.P (cf.lam s) (cf.B s) (fun _ => 0) (fun _ => 0) (x, p.2) =
        stripU S.P p.2 + cf.B s * p.2 := fun x => by
      have hth : physScalar S.P (cf.lam s) (fun _ => 0) = fun v => S.P.b v.2 := by
        ext v; exact graphScalar_flat S.P hP (cf.lam s * v.1, v.2)
      dsimp only [graphAZ, graphA, selfVel, fullVel]
      rw [hth, add_zero, (fullVel_flat ϱ S.P hP _).limUnder_eq]; simp
    have hdecomp := Nonlinear.linF_early_pointwise_decomp ϱ k S.P (cf.lam s) (cf.B s) (cf.Bhat s) (Φ s) (Z s) f p
      hAZ_diff hf_diff hflat_AZ
    have hrep_eq : ∀ q : ℝ × ℝ, q.2 ∈ S.P.E → S.P.p q.2 * repV f q = S.P.p q.2 * f q := fun q hq => by
      rw [hrepV_eq_of_cont (Or.inl rfl) hf.per hf.c1.continuousOn hf.bound q ⟨trivial, hq⟩]
    have hdx1 := dxT_congr_E ϱ k (cf.lam s) hP (Z s) hrep_eq
    have hdx2 := dxT_congr_E ϱ none (cf.lam s) hP (fun _ => 0) hrep_eq
    rw [hdecomp]; dsimp only [pt, dx]; rw [hdx1, hdx2]; ring

/-- **Unpacked core of `SQG.linF_early` (`sqg.tex` line 2161):**
Directly imported by `Sqg/Strip/Nonlinear.lean` to prove `SQG.linF_early` in one line. -/
theorem linF_early_core (ϱ : GevreyBump) {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    (cr Cr : ℝ) (hcr : 0 < cr) (m : ℕ) (hm : 8 ≤ m) (P₁ : ℝ) :
    ∃ P₂ L₀ : ℝ, ∀ (lv : Level) (lamf : ℝ) (N : ℕ) (cf : Coeffs) (k : Option ℝ)
      (Φ : ℝ → ℝ × ℝ → ℝ × ℝ) (Z : ℝ → ℝ × ℝ → ℝ),
      L₀ ≤ lv.L → LevelOK lv → S.lamC / 2 ≤ lamf → lamf < S.lamC → 1 ≤ N →
      cf.OK cr Cr lv lamf →
      (∀ s ∈ Icc cf.s0 (lv.se lamf), PerX N (Z s) ∧ CmLe S.P (m + 2) (Z s) (lv.Q ^ (-P₂))) →
      (∀ s ∈ Icc cf.s0 (lv.se lamf), PerX N (Φ s) ∧ FieldCmLe (m + 2) (Φ s) (lv.Q ^ (-P₂))) →
      (∀ s ∈ Icc cf.s0 (lv.se lamf), |cf.Bhat s - cf.B s| ≤ lv.Q ^ (-P₂)) →
      KindOK (1 / lv.Q ^ (-P₂)) k →
      (∀ p : ℝ × ℝ, AEStronglyMeasurable (fun s => Z s p)
          (volume.restrict (Icc cf.s0 (lv.se lamf))) ∧
        AEStronglyMeasurable (fun s => Φ s p) (volume.restrict (Icc cf.s0 (lv.se lamf)))) →
      ∃ pt : EarlyPert, (∀ s p, pt.cr s p = 0) ∧
        pt.OK N S.P m (Icc cf.s0 (lv.se lamf)) (lv.Q ^ (-P₁)) ∧
        ∀ s ∈ Icc cf.s0 (lv.se lamf), ∀ (f : ℝ × ℝ → ℝ) (A : ℝ), HmGraph N S.P (m - 1) f A →
          ∀ p : ℝ × ℝ, p.2 ∈ S.P.E →
            linF ϱ k S.P (cf.lam s) (cf.Bhat s) (Φ s) (Z s) f p =
              flatL ϱ S.P (cf.lam s) (cf.B s) f p - pt.csm s p * dx f p + pt.R s f p := by
  obtain ⟨P₂, L₀, h⟩ := linF_early_explicit ϱ hS cr Cr hcr m hm P₁
  exact ⟨P₂, L₀, fun lv lamf N cf k Φ Z hL hlv h1 h2 hN hcf hZ hΦ hB hk hm =>
    let ⟨pt, _, hcr0, hok, heq⟩ := h lv lamf N cf k Φ Z hL hlv h1 h2 hN hcf hZ hΦ hB hk hm
    ⟨pt, hcr0, hok, heq⟩⟩

end SQG.NonlinClose
