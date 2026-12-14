/-
Quantitative `CmLe2 P (m - 1)` continuity of the SQG graph velocity `graphVel ϱ k P lam Z`
in `(lam, Z)` (`7 ≤ m`):
- `graphVel_cont_Cm`: uniform `CmLe2 P (m - 1)` continuity of
  `graphVel ϱ k P lam₁ Z₁ - graphVel ϱ k P lam₂ Z₂` on small `C^{m+2}` graphs
  (with smallness radius `ε_in` and `d_min` completely independent of the period `N ≥ N₀` and `k`).
- Also exports translation invariance (`graphVel_translateX`), flat-velocity independence
  (`graphVel_zero_indep`), `shiftedPerMod`, `dilateX_sub_Cm_local`, and `velCut_perX_of_perX`
  used downstream by `GraphVelContHm.lean` (`graphVel_cont_Hm`).

Architecture (3-way split `k = (k - d_eff) + (d_eff - d_fixed) + d_fixed`):
- Tail (`k - d_eff`): `SQG.kernel_cut_vs_full`.
- Smooth Mid (`d_eff - d_fixed`): `GraphVelMid.graphVel_mid_diff_CmLe`.
- Local Near (`d_fixed`): `GraphVelMid.graphVel_cut_local_eq`, `shiftedPerMod`,
  `MultiVel.velCut_diff_and_quad_diff_Hm`, `CylSobolev.contDiffOn_and_CmLe_of_Hm`,
  and `SmoothVel.velCut_contDiff_and_bound`.

All results are 100% unconditional (`[propext, Classical.choice, Quot.sound]`, zero `sorry`)
and stay strictly upstream of `Sqg/Strip/Nonlinear.lean`.
-/
import Sqg.Strip.NonlinClose.GraphVelMid
import Sqg.Strip.Graphs

set_option maxSynthPendingDepth 3

open Real Set MeasureTheory Filter
open scoped ContDiff Topology ENNReal BigOperators Classical Pointwise

noncomputable section

namespace SQG.NonlinClose

open SQG SQG.Legendre SQG.SmoothVel SQG.CylWeak SQG.CylSobolev SQG.CylAlgebra SQG.MultiVel

/-! ### Section 1: Translation, Flat-Velocity Independence, `CmLe2`/`HmLe2`, `shiftedPerMod`, and Dilation Helpers -/

lemma nearPotential_translate (ϱ : GevreyBump) (d : ℝ) (f : ℝ × ℝ → ℝ) (v z : ℝ × ℝ) :
    nearPotential ϱ d (fun w => f (w + v)) z = nearPotential ϱ d f (z + v) := by
  dsimp only [nearPotential]
  have h := MeasureTheory.integral_add_right_eq_self (μ := volume)
    (fun z' : ℝ × ℝ => Gcut ϱ d (z + v - z') * f z') v
  simpa only [add_sub_add_right_eq_sub] using h

lemma Kd_translate (ϱ : GevreyBump) (d : ℝ) (f : ℝ × ℝ → ℝ) (v z : ℝ × ℝ) :
    Kd ϱ d (fun w => f (w + v)) z = Kd ϱ d f (z + v) := by
  have hfn : nearPotential ϱ d (fun w => f (w + v)) = fun w => nearPotential ϱ d f (w + v) :=
    funext fun w => nearPotential_translate ϱ d f v w
  have hfd : fderiv ℝ (nearPotential ϱ d (fun w => f (w + v))) z =
      fderiv ℝ (nearPotential ϱ d f) (z + v) := by
    rw [hfn, fderiv_comp_add_right]
  dsimp only [Kd]; rw [hfd]

/-- Horizontal translation invariance of `graphVel` for any `lam ≠ 0` and any `k : Option ℝ`. -/
lemma graphVel_translateX (ϱ : GevreyBump) (k : Option ℝ) (P : Profile)
    {lam : ℝ} (hlam : lam ≠ 0) (Z : ℝ × ℝ → ℝ) (x₀ : ℝ) (q : ℝ × ℝ) :
    graphVel ϱ k P lam (fun p => Z (p.1 + x₀, p.2)) q = graphVel ϱ k P lam Z (q.1 + x₀, q.2) := by
  have hsc : physScalar P lam (fun p => Z (p.1 + x₀, p.2)) =
      fun w => physScalar P lam Z (w + (x₀ / lam, 0)) := by
    ext w
    dsimp only [physScalar, graphScalar, Prod.fst_add, Prod.snd_add]
    have hmul : lam * (w.1 + x₀ / lam) = lam * w.1 + x₀ := by field_simp [hlam]
    simp only [hmul, add_zero]
  have hpt : (q.1 / lam, q.2 + Z (q.1 + x₀, q.2)) + (x₀ / lam, (0 : ℝ)) =
      ((q.1 + x₀) / lam, q.2 + Z (q.1 + x₀, q.2)) := by
    apply Prod.ext
    · dsimp only [Prod.fst_add]; ring
    · dsimp only [Prod.snd_add]; ring
  cases k with
  | some d =>
    change Kd ϱ d (physScalar P lam (fun p => Z (p.1 + x₀, p.2))) (q.1 / lam, q.2 + Z (q.1 + x₀, q.2)) =
      Kd ϱ d (physScalar P lam Z) ((q.1 + x₀) / lam, q.2 + Z (q.1 + x₀, q.2))
    rw [hsc, Kd_translate, hpt]
  | none =>
    change limUnder atTop (fun d => Kd ϱ d (physScalar P lam (fun p => Z (p.1 + x₀, p.2)))
        (q.1 / lam, q.2 + Z (q.1 + x₀, q.2))) =
      limUnder atTop (fun d => Kd ϱ d (physScalar P lam Z) ((q.1 + x₀) / lam, q.2 + Z (q.1 + x₀, q.2)))
    congr 1; funext d
    rw [hsc, Kd_translate, hpt]

/-- Flat graph velocity `graphVel ϱ k P lam 0 (x, y)` is independent of both `lam > 0` and `x ∈ ℝ`! -/
lemma graphVel_zero_indep (ϱ : GevreyBump) (k : Option ℝ) {P : Profile} (hP : P.IsStrip)
    {lam : ℝ} (_hlam : 0 < lam) (x y : ℝ) :
    graphVel ϱ k P lam (fun _ => 0) (x, y) = graphVel ϱ k P 1 (fun _ => 0) (0, y) := by
  have hsc : ∀ l : ℝ, physScalar P l (fun _ => 0) = fun w => P.b w.2 := fun l => by
    ext w; dsimp only [physScalar]; exact graphScalar_flat P hP (l * w.1, w.2)
  have hkd : ∀ d : ℝ, Kd ϱ d (fun w => P.b w.2) (x / lam, y) = Kd ϱ d (fun w => P.b w.2) (0, y) := fun d => by
    have h := Kd_translate ϱ d (fun w => P.b w.2) (x / lam, 0) (0, y)
    have hfn : (fun w : ℝ × ℝ => P.b (w + (x / lam, 0)).2) = fun w => P.b w.2 := by
      ext w; simp
    rw [hfn] at h
    simpa only [Prod.mk_add_mk, zero_add, add_zero] using h.symm
  cases k with
  | some d =>
    change Kd ϱ d (physScalar P lam (fun _ => 0)) (x / lam, y + 0) =
      Kd ϱ d (physScalar P 1 (fun _ => 0)) (0 / 1, y + 0)
    rw [hsc lam, hsc 1, add_zero, zero_div, hkd d]
  | none =>
    change limUnder atTop (fun d => Kd ϱ d (physScalar P lam (fun _ => 0)) (x / lam, y + 0)) =
      limUnder atTop (fun d => Kd ϱ d (physScalar P 1 (fun _ => 0)) (0 / 1, y + 0))
    congr 1; funext d
    rw [hsc lam, hsc 1, add_zero, zero_div, hkd d]

lemma cmLe2_add {P : Profile} (hP : P.IsStrip) {m : ℕ} {F G : ℝ × ℝ → ℝ × ℝ} {A B : ℝ}
    (hF : CmLe2 P m F A) (hG : CmLe2 P m G B) :
    CmLe2 P m (fun q => F q + G q) (A + B) :=
  ⟨cmLe_add hP hF.1 hG.1, cmLe_add hP hF.2 hG.2⟩

lemma cmLe2_sub {P : Profile} (hP : P.IsStrip) {m : ℕ} {F G : ℝ × ℝ → ℝ × ℝ} {A B : ℝ}
    (hF : CmLe2 P m F A) (hG : CmLe2 P m G B) :
    CmLe2 P m (fun q => F q - G q) (A + B) :=
  ⟨cmLe_sub hP hF.1 hG.1, cmLe_sub hP hF.2 hG.2⟩

lemma cmLe2_mono_C {P : Profile} {m : ℕ} {F : ℝ × ℝ → ℝ × ℝ} {A B : ℝ}
    (hAB : A ≤ B) (hF : CmLe2 P m F A) : CmLe2 P m F B :=
  ⟨cmLe_mono_C hAB hF.1, cmLe_mono_C hAB hF.2⟩

lemma cmLe2_mono_order {P : Profile} {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) {F : ℝ × ℝ → ℝ × ℝ} {A : ℝ}
    (hF : CmLe2 P m₂ F A) : CmLe2 P m₁ F A :=
  ⟨cmLe_mono_order hm hF.1, cmLe_mono_order hm hF.2⟩

lemma cmLe2_zero {P : Profile} {m : ℕ} {A : ℝ} (hA : 0 ≤ A) :
    CmLe2 P m (fun _ : ℝ × ℝ => ((0 : ℝ), (0 : ℝ))) A :=
  ⟨cmLe_zero hA, cmLe_zero hA⟩

lemma cmLe2_congr {P : Profile} (hP : P.IsStrip) {m : ℕ} {F G : ℝ × ℝ → ℝ × ℝ} {A : ℝ}
    (heq : ∀ q : ℝ × ℝ, q.2 ∈ P.E → F q = G q) (hF : CmLe2 P m F A) :
    CmLe2 P m G A :=
  ⟨cmLe_congr hP (fun q hq => congrArg Prod.fst (heq q hq.2)) hF.1,
   cmLe_congr hP (fun q hq => congrArg Prod.snd (heq q hq.2)) hF.2⟩

lemma cmLe2_scaleX {P : Profile} (hP : P.IsStrip) {m : ℕ} {F : ℝ × ℝ → ℝ × ℝ} {A c : ℝ}
    (hF : CmLe2 P m F A) :
    CmLe2 P m (fun q => F (c * q.1, q.2)) ((max 1 |c|) ^ m * A) :=
  ⟨cmLe_scaleX hP hF.1, cmLe_scaleX hP hF.2⟩

lemma hmLe_add' {N : ℝ} (hN : 0 < N) {P : Profile} (hP : P.IsStrip) {m : ℕ}
    {f g : ℝ × ℝ → ℝ} {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hf : HmLe N P m f A) (hg : HmLe N P m g B) :
    HmLe N P m (fun q => f q + g q) (A + B) := by
  rw [hmLe_iff_hmCylJ N hP] at hf hg ⊢
  exact HmCylJ_add (by positivity) hP.lo_pos hP.lo_lt_hi m m hA hB hf hg

lemma hmLe_sub' {N : ℝ} (hN : 0 < N) {P : Profile} (hP : P.IsStrip) {m : ℕ}
    {f g : ℝ × ℝ → ℝ} {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hf : HmLe N P m f A) (hg : HmLe N P m g B) :
    HmLe N P m (fun q => f q - g q) (A + B) := by
  rw [hmLe_iff_hmCylJ N hP] at hf hg ⊢
  exact HmCylJ_sub (by positivity) hP.lo_pos hP.lo_lt_hi m m hA hB hf hg

lemma hmLe_mono_C' {N : ℝ} {P : Profile} (hP : P.IsStrip) {m : ℕ}
    {f : ℝ × ℝ → ℝ} {A B : ℝ} (hA : 0 ≤ A) (hAB : A ≤ B) (hf : HmLe N P m f A) :
    HmLe N P m f B := by
  rw [hmLe_iff_hmCylJ N hP] at hf ⊢
  exact HmCylJ_mono_A hA hAB hf

lemma hmLe_congr_E' {N : ℝ} (_hN : 0 < N) {P : Profile} (hP : P.IsStrip) {m : ℕ}
    {f g : ℝ × ℝ → ℝ} {A : ℝ}
    (heq : ∀ q : ℝ × ℝ, q.2 ∈ P.E → f q = g q) (hf : HmLe N P m f A) :
    HmLe N P m g A := by
  have hE_eq : P.E = cylE P.lo P.hi := profile_E_eq_union hP
  have hae : f =ᵐ[cylμ (2 * π * N) P.lo P.hi] g := by
    rw [cylμ_eq_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (cylE_measurableSet P.lo P.hi))] with q hq
    exact heq q (by rw [hE_eq]; exact hq.2)
  rw [hmLe_iff_hmCylJ N hP] at hf ⊢
  exact HmCylJ_congr_ae hae hf

lemma hmLe2_add {N : ℝ} (hN : 0 < N) {P : Profile} (hP : P.IsStrip) {m : ℕ}
    {F G : ℝ × ℝ → ℝ × ℝ} {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hF : HmLe2 N P m F A) (hG : HmLe2 N P m G B) :
    HmLe2 N P m (fun q => F q + G q) (A + B) :=
  ⟨hmLe_add' hN hP hA hB hF.1 hG.1, hmLe_add' hN hP hA hB hF.2 hG.2⟩

lemma hmLe2_sub {N : ℝ} (hN : 0 < N) {P : Profile} (hP : P.IsStrip) {m : ℕ}
    {F G : ℝ × ℝ → ℝ × ℝ} {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hF : HmLe2 N P m F A) (hG : HmLe2 N P m G B) :
    HmLe2 N P m (fun q => F q - G q) (A + B) :=
  ⟨hmLe_sub' hN hP hA hB hF.1 hG.1, hmLe_sub' hN hP hA hB hF.2 hG.2⟩

lemma hmLe2_mono_C {N : ℝ} {P : Profile} (hP : P.IsStrip) {m : ℕ}
    {F : ℝ × ℝ → ℝ × ℝ} {A B : ℝ} (hA : 0 ≤ A) (hAB : A ≤ B) (hF : HmLe2 N P m F A) :
    HmLe2 N P m F B :=
  ⟨hmLe_mono_C' hP hA hAB hF.1, hmLe_mono_C' hP hA hAB hF.2⟩

lemma hmLe2_congr_E {N : ℝ} (hN : 0 < N) {P : Profile} (hP : P.IsStrip) {m : ℕ}
    {F G : ℝ × ℝ → ℝ × ℝ} {A : ℝ}
    (heq : ∀ q : ℝ × ℝ, q.2 ∈ P.E → F q = G q) (hF : HmLe2 N P m F A) :
    HmLe2 N P m G A :=
  ⟨hmLe_congr_E' hN hP (fun q hq => congrArg Prod.fst (heq q hq)) hF.1,
   hmLe_congr_E' hN hP (fun q hq => congrArg Prod.snd (heq q hq)) hF.2⟩

lemma hmLe2_zero {N : ℝ} {P : Profile} (hP : P.IsStrip) {m : ℕ} {A : ℝ} (hA : 0 ≤ A) :
    HmLe2 N P m (fun _ : ℝ × ℝ => ((0 : ℝ), (0 : ℝ))) A := by
  have hz : HmLe N P m (fun _ : ℝ × ℝ => (0 : ℝ)) 0 := by
    rw [hmLe_iff_hmCylJ N hP]; exact HmCylJ_zero m m
  exact ⟨hmLe_mono_C' hP le_rfl hA hz, hmLe_mono_C' hP le_rfl hA hz⟩

/-- Shifted cutoff-periodization: multiplies `f` by `unitPlateau b c (x + s₀)` and periodizes
with period `2πM`. Agrees with `f` whenever `x + s₀ ∈ Icc b c` (`1 < b < c < 2πM - 2`). -/
def shiftedPerMod (M b c s₀ : ℝ) (f : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  perMod (2 * π * M) (fun p => unitPlateau b c p.1 * f (p.1 - s₀, p.2)) (q.1 + s₀, q.2)

lemma shiftedPerMod_periodic {M : ℝ} (hM : 0 < M) (b c s₀ : ℝ) (f : ℝ × ℝ → ℝ) (x y : ℝ) :
    shiftedPerMod M b c s₀ f (x + 2 * π * M, y) = shiftedPerMod M b c s₀ f (x, y) := by
  dsimp only [shiftedPerMod]
  rw [show x + 2 * π * M + s₀ = (x + s₀) + 2 * π * M by ring]
  exact perMod_periodic (by positivity) _ (x + s₀) y

lemma shiftedPerMod_eq_of_mem {M b c s₀ : ℝ} (hM : 0 < M) (hb : 1 < b) (hc : c + 2 < 2 * π * M)
    (f : ℝ × ℝ → ℝ) {q : ℝ × ℝ} (hq : q.1 + s₀ ∈ Icc b c) :
    shiftedPerMod M b c s₀ f q = f q := by
  dsimp only [shiftedPerMod]
  have h1 : 0 ≤ q.1 + s₀ := by linarith [hq.1]
  have h2 : q.1 + s₀ < 2 * π * M := by linarith [hq.2]
  rw [perMod_eq_of_mem (by positivity) _ h1 h2]
  dsimp only
  rw [unitPlateau_eq_one hq.1 hq.2, one_mul, add_sub_cancel_right]

lemma shiftedPerMod_sub (M b c s₀ : ℝ) (f g : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    shiftedPerMod M b c s₀ (fun p => f p - g p) q =
      shiftedPerMod M b c s₀ f q - shiftedPerMod M b c s₀ g q := by
  dsimp only [shiftedPerMod, perMod]; ring

/-- Uniform `C^k` bound for `shiftedPerMod`: the constant `C_ψ` depends ONLY on `k`
(completely independent of `M, b, c, s₀`!), and only requires the `C^k` bound on `f`
on the support strip `q.1 ∈ Icc (b - 1 - s₀) (c + 1 - s₀)`. -/
lemma shiftedPerMod_contDiff_and_bd (k : ℕ) :
    ∃ C_ψ : ℝ, 0 < C_ψ ∧ ∀ {M b c s₀ B : ℝ} {f : ℝ × ℝ → ℝ},
      0 < M → 2 ≤ b → b < c → c + 2 < 2 * π * M → 0 ≤ B →
      ContDiff ℝ (k : ℕ) f →
      (∀ i ≤ k, ∀ q : ℝ × ℝ, q.1 ∈ Icc (b - 1 - s₀) (c + 1 - s₀) → ‖iteratedFDeriv ℝ i f q‖ ≤ B) →
      ContDiff ℝ (k : ℕ) (shiftedPerMod M b c s₀ f) ∧
      PerX M (shiftedPerMod M b c s₀ f) ∧
      (∀ i ≤ k, ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ i (shiftedPerMod M b c s₀ f) q‖ ≤ C_ψ * B) := by
  have hψ_bdd : ∀ i : ℕ, ∃ M_i : ℝ, 0 < M_i ∧ ∀ b c x : ℝ, |iteratedDeriv i (unitPlateau b c) x| ≤ M_i := fun i => by
    obtain ⟨Mi, hMi_nn, hMi⟩ := unitPlateau_iteratedDeriv_bdd i
    exact ⟨Mi + 1, by linarith, fun b c x => (hMi b c i le_rfl x).trans (by linarith)⟩
  choose M_i hMi_pos hMi_bd using hψ_bdd
  obtain ⟨Mψ, hMψ_def⟩ : ∃ x : ℝ, x = ∑ i ∈ Finset.range (k + 1), M_i i + 1 := ⟨_, rfl⟩
  have hMψ_pos : 0 < Mψ := by
    rw [hMψ_def]; linarith [Finset.sum_nonneg (s := Finset.range (k + 1)) fun i _ => (hMi_pos i).le]
  have hMψ_bd : ∀ i ≤ k, ∀ b c x : ℝ, |iteratedDeriv i (unitPlateau b c) x| ≤ Mψ := fun i hi b c x => by
    rw [hMψ_def]
    exact (hMi_bd i b c x).trans ((Finset.single_le_sum (f := M_i) (s := Finset.range (k + 1))
      (fun j _ => (hMi_pos j).le) (Finset.mem_range.2 (by omega))).trans (by linarith))
  obtain ⟨C_ψ, hCψ_def⟩ : ∃ x : ℝ, x = (2 : ℝ) ^ k * Mψ := ⟨_, rfl⟩
  refine ⟨C_ψ, by rw [hCψ_def]; positivity, fun {M b c s₀ B f} hM hb hbc hc hB hf_cd hf_bd => ?_⟩
  have hP_pos : 0 < 2 * π * M := by positivity
  let g : ℝ × ℝ → ℝ := fun p => unitPlateau b c p.1 * f (p.1 - s₀, p.2)
  have hg_cd : ContDiff ℝ (k : ℕ) g :=
    ((unitPlateau_smooth b c).of_le (by simp) |>.comp contDiff_fst).mul
      (hf_cd.comp ((contDiff_fst.sub contDiff_const).prodMk contDiff_snd))
  have hg_supp : ∀ p : ℝ × ℝ, p.1 ∉ Icc (b - 1) (c + 1) → g p = 0 := fun p hp => by
    dsimp only [g]; rw [unitPlateau_supp hp, zero_mul]
  have hpm_cd : ContDiff ℝ (k : ℕ) (perMod (2 * π * M) g) :=
    perMod_contDiff hP_pos (by linarith) (by linarith) (by linarith) hg_cd hg_supp
  have hsh_cd : ContDiff ℝ (k : ℕ) (shiftedPerMod M b c s₀ f) :=
    hpm_cd.comp ((contDiff_fst.add contDiff_const).prodMk contDiff_snd)
  refine ⟨hsh_cd, fun q => shiftedPerMod_periodic hM b c s₀ f q.1 q.2, fun i hi q => ?_⟩
  -- Shift by `-(⌊(q.1 + s₀)/(2πM)⌋ * 2πM)`: locally `shiftedPerMod = g (p + v)` or `= 0`!
  let n : ℤ := ⌊(q.1 + s₀) / (2 * π * M)⌋
  let x₀ : ℝ := q.1 + s₀ - (n : ℝ) * (2 * π * M)
  have hx0_lo : 0 ≤ x₀ := by
    have := (le_div_iff₀ hP_pos).1 (Int.floor_le ((q.1 + s₀) / (2 * π * M))); dsimp only [x₀, n]; linarith
  have hx0_hi : x₀ < 2 * π * M := by
    have := (div_lt_iff₀ hP_pos).1 (Int.lt_floor_add_one ((q.1 + s₀) / (2 * π * M))); dsimp only [x₀, n]; linarith
  by_cases hmid : (b - 1) / 2 < x₀ ∧ x₀ < (c + 1 + 2 * π * M) / 2
  · have hnhd : shiftedPerMod M b c s₀ f =ᶠ[𝓝 q]
        (fun p : ℝ × ℝ => g (p + (s₀ - (n : ℝ) * (2 * π * M), 0))) := by
      have hopen : IsOpen {p : ℝ × ℝ | (n : ℝ) * (2 * π * M) < p.1 + s₀ ∧ p.1 + s₀ < ((n : ℝ) + 1) * (2 * π * M)} :=
        (isOpen_lt continuous_const (continuous_fst.add continuous_const)).inter
          (isOpen_lt (continuous_fst.add continuous_const) continuous_const)
      have hmem : q ∈ {p : ℝ × ℝ | (n : ℝ) * (2 * π * M) < p.1 + s₀ ∧ p.1 + s₀ < ((n : ℝ) + 1) * (2 * π * M)} :=
        ⟨by dsimp only [x₀] at hmid; linarith, by dsimp only [x₀] at hx0_hi; linarith⟩
      filter_upwards [hopen.mem_nhds hmem] with p hp
      have hfl : ⌊(p.1 + s₀) / (2 * π * M)⌋ = n :=
        Int.floor_eq_iff.2 ⟨(le_div_iff₀ hP_pos).2 hp.1.le, (div_lt_iff₀ hP_pos).2 hp.2⟩
      change g ((p.1 + s₀) - (⌊(p.1 + s₀) / (2 * π * M)⌋ : ℝ) * (2 * π * M), p.2) =
        g (p + (s₀ - (n : ℝ) * (2 * π * M), 0))
      rw [hfl]; congr 1; apply Prod.ext <;> dsimp only [Prod.fst_add, Prod.snd_add] <;> ring
    rw [(hnhd.iteratedFDeriv ℝ i).self_of_nhds, iteratedFDeriv_comp_add_right]
    set a : ℝ × ℝ := q + (s₀ - (n : ℝ) * (2 * π * M), 0)
    by_cases ha_in : a.1 ∈ Icc (b - 1) (c + 1)
    · have hψ_cd : ContDiff ℝ (i : ℕ) (fun p : ℝ × ℝ => unitPlateau b c p.1) :=
        (unitPlateau_smooth b c).of_le (by simp) |>.comp contDiff_fst
      have hf_sh_cd : ContDiff ℝ (i : ℕ) (fun p : ℝ × ℝ => f (p.1 - s₀, p.2)) :=
        (hf_cd.of_le (Nat.cast_le.2 hi)).comp ((contDiff_fst.sub contDiff_const).prodMk contDiff_snd)
      have hψ_norm : ∀ l ≤ i, ‖iteratedFDeriv ℝ l (fun p : ℝ × ℝ => unitPlateau b c p.1) a‖ ≤ Mψ := fun l hl => by
        let fstL : (ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ
        have hfst : ‖fstL‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
          rw [one_mul]; exact le_max_left _ _
        have heq : (fun p : ℝ × ℝ => unitPlateau b c p.1) = unitPlateau b c ∘ fstL := rfl
        rw [heq, fstL.iteratedFDeriv_comp_right ((unitPlateau_smooth b c).of_le (show ((l : ℕ) : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)) a (by exact_mod_cast le_rfl)]
        calc ‖(iteratedFDeriv ℝ l (unitPlateau b c) (fstL a)).compContinuousLinearMap fun _ => fstL‖
            ≤ ‖iteratedFDeriv ℝ l (unitPlateau b c) (fstL a)‖ * ∏ _j : Fin l, ‖fstL‖ :=
              ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
          _ ≤ |iteratedDeriv l (unitPlateau b c) a.1| * 1 := by
              rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs,
                Finset.prod_const, Finset.card_univ, Fintype.card_fin]
              exact mul_le_mul le_rfl (pow_le_one₀ (norm_nonneg _) hfst) (pow_nonneg (norm_nonneg _) l) (abs_nonneg _)
          _ ≤ Mψ := by rw [mul_one]; exact hMψ_bd l (hl.trans hi) b c a.1
      have hf_norm : ∀ l ≤ i, ‖iteratedFDeriv ℝ l (fun p : ℝ × ℝ => f (p.1 - s₀, p.2)) a‖ ≤ B := fun l hl => by
        have hfn : (fun p : ℝ × ℝ => f (p.1 - s₀, p.2)) = fun p => f (p + (-s₀, 0)) := by
          ext p; congr 1; ext <;> [simp [sub_eq_add_neg]; simp]
        rw [hfn, iteratedFDeriv_comp_add_right]
        exact hf_bd l (hl.trans hi) (a + (-s₀, 0)) ⟨by simp; linarith [ha_in.1], by simp; linarith [ha_in.2]⟩
      have hleib := norm_iteratedFDeriv_mul_le (n := i) hψ_cd hf_sh_cd a le_rfl
      have hsum_le : ∑ l ∈ Finset.range (i + 1),
          (i.choose l : ℝ) * ‖iteratedFDeriv ℝ l (fun p : ℝ × ℝ => unitPlateau b c p.1) a‖ *
            ‖iteratedFDeriv ℝ (i - l) (fun p : ℝ × ℝ => f (p.1 - s₀, p.2)) a‖ ≤ (2 : ℝ) ^ i * Mψ * B := by
        calc ∑ l ∈ Finset.range (i + 1),
              (i.choose l : ℝ) * ‖iteratedFDeriv ℝ l (fun p : ℝ × ℝ => unitPlateau b c p.1) a‖ *
                ‖iteratedFDeriv ℝ (i - l) (fun p : ℝ × ℝ => f (p.1 - s₀, p.2)) a‖
            ≤ ∑ l ∈ Finset.range (i + 1), (i.choose l : ℝ) * Mψ * B := by
              refine Finset.sum_le_sum fun l hl => ?_
              have hli : l ≤ i := Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)
              exact mul_le_mul (mul_le_mul_of_nonneg_left (hψ_norm l hli) (Nat.cast_nonneg _))
                (hf_norm (i - l) (Nat.sub_le i l)) (norm_nonneg _) (by positivity)
          _ = (∑ l ∈ Finset.range (i + 1), (i.choose l : ℝ)) * (Mψ * B) := by
              simp_rw [mul_assoc, ← Finset.sum_mul]
          _ = (2 : ℝ) ^ i * Mψ * B := by
              have hbin : (∑ l ∈ Finset.range (i + 1), (i.choose l : ℝ)) = (2 : ℝ) ^ i := by
                exact_mod_cast Nat.sum_range_choose i
              rw [hbin]; ring
      have hpow : (2 : ℝ) ^ i ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hi
      calc ‖iteratedFDeriv ℝ i g a‖
          ≤ (2 : ℝ) ^ i * Mψ * B := hleib.trans hsum_le
        _ ≤ (2 : ℝ) ^ k * Mψ * B := by gcongr
        _ = C_ψ * B := by rw [hCψ_def]
    · have hg0 : g =ᶠ[𝓝 a] (fun _ : ℝ × ℝ => (0 : ℝ)) := by
        have hopen : IsOpen ((Prod.fst ⁻¹' (Icc (b - 1) (c + 1))ᶜ) : Set (ℝ × ℝ)) :=
          isClosed_Icc.isOpen_compl.preimage continuous_fst
        filter_upwards [hopen.mem_nhds ha_in] with p hp
        exact hg_supp p hp
      rw [(hg0.iteratedFDeriv ℝ i).self_of_nhds]
      rcases Nat.eq_zero_or_pos i with rfl | hpos
      · simp only [norm_iteratedFDeriv_zero, norm_zero]; rw [hCψ_def]; positivity
      · rw [iteratedFDeriv_const_of_ne hpos.ne', Pi.zero_apply, norm_zero]; rw [hCψ_def]; positivity
  · -- Near period boundary: `shiftedPerMod = 0` on a neighborhood of `q`!
    have hnhd0 : shiftedPerMod M b c s₀ f =ᶠ[𝓝 q] (fun _ : ℝ × ℝ => (0 : ℝ)) := by
      let δ : ℝ := min ((b - 1) / 4) ((2 * π * M - (c + 1)) / 4)
      have hδ : 0 < δ := lt_min (by linarith) (by linarith)
      filter_upwards [Metric.ball_mem_nhds q hδ] with p hp
      have hdist : |p.1 - q.1| < δ := by
        rw [Metric.mem_ball, Prod.dist_eq] at hp
        rw [← Real.dist_eq]; exact lt_of_le_of_lt (le_max_left _ _) hp
      have hnot : (p.1 + s₀) - (⌊(p.1 + s₀) / (2 * π * M)⌋ : ℝ) * (2 * π * M) ∉ Icc (b - 1) (c + 1) := by
        intro hmem
        let xp : ℝ := (p.1 + s₀) - (⌊(p.1 + s₀) / (2 * π * M)⌋ : ℝ) * (2 * π * M)
        have hdiff : p.1 - q.1 = ((⌊(p.1 + s₀) / (2 * π * M)⌋ - n : ℤ) : ℝ) * (2 * π * M) + (xp - x₀) := by
          push_cast; dsimp only [xp, x₀]; ring
        have hcases : x₀ ≤ (b - 1) / 2 ∨ (c + 1 + 2 * π * M) / 2 ≤ x₀ := by
          by_contra h; push Not at h; exact hmid ⟨h.1, h.2⟩
        have hd1 : δ ≤ (b - 1) / 4 := min_le_left _ _
        have hd2 : δ ≤ (2 * π * M - (c + 1)) / 4 := min_le_right _ _
        rcases le_or_gt (⌊(p.1 + s₀) / (2 * π * M)⌋ - n) (-1) with hneg | hgt
        · have : ((⌊(p.1 + s₀) / (2 * π * M)⌋ - n : ℤ) : ℝ) ≤ -1 := by exact_mod_cast hneg
          have h1 : p.1 - q.1 ≤ -(2 * π * M) + (c + 1) := by nlinarith [hmem.2]
          linarith [(abs_lt.1 hdist).1]
        · rcases eq_or_lt_of_le (Int.add_one_le_iff.2 hgt) with heq | hpos
          · have h0 : ((⌊(p.1 + s₀) / (2 * π * M)⌋ - n : ℤ) : ℝ) = 0 := by exact_mod_cast heq.symm
            rw [h0, zero_mul, zero_add] at hdiff
            rcases hcases with h1 | h2
            · linarith [(abs_lt.1 hdist).2, hmem.1]
            · linarith [(abs_lt.1 hdist).1, hmem.2]
          · have : (1 : ℝ) ≤ ((⌊(p.1 + s₀) / (2 * π * M)⌋ - n : ℤ) : ℝ) := by exact_mod_cast (Int.add_one_le_iff.2 hpos)
            have h1 : (b - 1) ≤ p.1 - q.1 := by nlinarith [hmem.1]
            linarith [(abs_lt.1 hdist).2]
      exact hg_supp _ hnot
    rw [(hnhd0.iteratedFDeriv ℝ i).self_of_nhds]
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · simp only [norm_iteratedFDeriv_zero, norm_zero]; rw [hCψ_def]; positivity
    · rw [iteratedFDeriv_const_of_ne hpos.ne', Pi.zero_apply, norm_zero]; rw [hCψ_def]; positivity

private lemma continuous_iteratedFDeriv_fst_of_contDiff_prod' {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k : ℕ} {G : E × F → ℝ} (hG : ContDiff ℝ k G) (i : ℕ) (hi : i ≤ k) (a : E) :
    Continuous (fun w : F => iteratedFDeriv ℝ i (fun x => G (x, w)) a) := by
  let inlL : E →L[ℝ] E × F := ContinuousLinearMap.inl ℝ E F
  have hrew : (fun w : F => iteratedFDeriv ℝ i (fun x => G (x, w)) a) =
      fun w => (iteratedFDeriv ℝ i G (a, w)).compContinuousLinearMap (fun _ => inlL) := by
    ext w m
    have hsh : ContDiff ℝ k (fun p : E × F => G (p + (0, w))) :=
      hG.comp (contDiff_id.add contDiff_const)
    have hfn : (fun x : E => G (x, w)) = (fun p : E × F => G (p + (0, w))) ∘ inlL := by
      ext x; simp [inlL, Prod.mk_add_mk]
    rw [hfn, inlL.iteratedFDeriv_comp_right hsh a (i := i) (by exact_mod_cast hi),
      iteratedFDeriv_comp_add_right]
    simp [inlL, Prod.mk_add_mk]
  rw [hrew]
  exact (ContinuousMultilinearMap.compContinuousLinearMapL (fun _ : Fin i => inlL)).continuous.comp
    ((hG.continuous_iteratedFDeriv (by exact_mod_cast hi)).comp (continuous_const.prodMk continuous_id))

/-- Local 1D dilation difference `f (q.1 * c, q.2) - f q` in `C^k` on `|q.1| ≤ R`
for any `ContDiff ℝ (k + 1) f` with global `C^{k+1}` bound `B` (`c ∈ [1/2, 2]`). -/
lemma dilateX_sub_Cm_local (k : ℕ) :
    ∃ C_d : ℝ, 0 < C_d ∧ ∀ {R c B : ℝ} {f : ℝ × ℝ → ℝ},
      0 ≤ R → 1 / 2 ≤ c → c ≤ 2 → 0 ≤ B →
      ContDiff ℝ (k + 1 : ℕ) f →
      (∀ i ≤ k + 1, ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ i f q‖ ≤ B) →
      ∀ i ≤ k, ∀ q : ℝ × ℝ, |q.1| ≤ R →
        ‖iteratedFDeriv ℝ i (fun p : ℝ × ℝ => f (c * p.1, p.2) - f p) q‖ ≤
          C_d * (R + 1) * |c - 1| * B := by
  obtain ⟨C_d, hCd_def⟩ : ∃ x : ℝ, x = (2 : ℝ) ^ (k + 1) * ((k : ℝ) + 2) := ⟨_, rfl⟩
  refine ⟨C_d, by rw [hCd_def]; positivity, fun {R c B f} hR hc_lo hc_hi hB hf_cd hf_bd i hi q hqR => ?_⟩
  -- FTC Hadamard representation: `f (c * p.1, p.2) - f p = (c - 1) * p.1 * ∫ t in 0..1, f_x ((1 + t*(c-1)) * p.1, p.2)`!
  obtain ⟨fx, hfx_def⟩ : ∃ g : ℝ × ℝ → ℝ, g = fun p => fderiv ℝ f p (1, 0) := ⟨_, rfl⟩
  have hfx_cd : ContDiff ℝ (k : ℕ) fx := by
    rw [hfx_def]
    have h1 : ContDiff ℝ (k : ℕ) (fderiv ℝ f) :=
      (contDiff_succ_iff_fderiv.1 (hf_cd.of_le (by exact_mod_cast le_rfl))).2.2
    exact (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).contDiff.comp h1
  have hfx_bd : ∀ l ≤ k, ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ l fx p‖ ≤ B := fun l hl p => by
    rw [hfx_def]
    let evL : ((ℝ × ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))
    have hev : ‖evL‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun L => by
      rw [one_mul]
      exact (L.le_opNorm ((1 : ℝ), (0 : ℝ))).trans (by simp [Prod.norm_def])
    have hcd_fd : ContDiff ℝ (l : ℕ) (fderiv ℝ f) :=
      ((contDiff_succ_iff_fderiv.1 (hf_cd.of_le (by exact_mod_cast le_rfl))).2.2).of_le (Nat.cast_le.2 hl)
    have hcomp : (fun q => fderiv ℝ f q (1, 0)) = evL ∘ fderiv ℝ f := rfl
    rw [hcomp, evL.iteratedFDeriv_comp_left hcd_fd.contDiffAt le_rfl]
    calc ‖evL.compContinuousMultilinearMap (iteratedFDeriv ℝ l (fderiv ℝ f) p)‖
        ≤ ‖evL‖ * ‖iteratedFDeriv ℝ l (fderiv ℝ f) p‖ := evL.norm_compContinuousMultilinearMap_le _
      _ ≤ 1 * ‖iteratedFDeriv ℝ (l + 1) f p‖ := by
          rw [norm_iteratedFDeriv_fderiv]
          exact mul_le_mul_of_nonneg_right hev (norm_nonneg _)
      _ ≤ B := by rw [one_mul]; exact hf_bd (l + 1) (by omega) p
  let H : ℝ × ℝ → ℝ → ℝ := fun p t => fx ((1 + t * (c - 1)) * p.1, p.2)
  have hrep : (fun p : ℝ × ℝ => f (c * p.1, p.2) - f p) =
      fun p => (c - 1) * (p.1 * ∫ t in Icc (0 : ℝ) 1, H p t) := by
    ext p
    let γ : ℝ → ℝ := fun t => f ((1 + t * (c - 1)) * p.1, p.2)
    have hγ_deriv : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt γ ((c - 1) * p.1 * H p t) t := fun t _ => by
      have hfd := (hf_cd.differentiable (by norm_num) ((1 + t * (c - 1)) * p.1, p.2)).hasFDerivAt
      have harg : HasDerivAt (fun s : ℝ => ((1 + s * (c - 1)) * p.1, p.2)) ((c - 1) * p.1, (0 : ℝ)) t := by
        have h1 : HasDerivAt (fun s : ℝ => (1 + s * (c - 1)) * p.1) ((c - 1) * p.1) t := by
          have := ((hasDerivAt_id t).mul_const (c - 1)).const_add 1 |>.mul_const p.1
          simpa only [one_mul, id_eq] using this
        exact h1.prodMk (hasDerivAt_const t p.2)
      have hcomp := hfd.comp_hasDerivAt t harg
      have hsmul : (((c - 1) * p.1), (0 : ℝ)) = ((c - 1) * p.1) • ((1 : ℝ), (0 : ℝ)) := by ext <;> simp
      rw [hsmul, map_smul, smul_eq_mul] at hcomp
      change HasDerivAt (f ∘ fun s => ((1 + s * (c - 1)) * p.1, p.2)) ((c - 1) * p.1 * fx ((1 + t * (c - 1)) * p.1, p.2)) t
      rw [hfx_def]; exact hcomp
    have hγ_int : IntervalIntegrable (fun t => (c - 1) * p.1 * H p t) volume 0 1 := by
      have hcont : Continuous (fun t : ℝ => (c - 1) * p.1 * H p t) :=
        continuous_const.mul (hfx_cd.continuous.comp
          ((((continuous_const.add (continuous_id.mul continuous_const)).mul continuous_const)).prodMk continuous_const))
      exact hcont.intervalIntegrable 0 1
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hγ_deriv hγ_int
    have hγ1 : γ 1 = f (c * p.1, p.2) := by dsimp only [γ]; congr 1; ext <;> [ring; rfl]
    have hγ0 : γ 0 = f p := by dsimp only [γ]; congr 1; ext <;> [ring; rfl]
    rw [hγ1, hγ0] at hftc
    rw [← hftc, intervalIntegral.integral_of_le zero_le_one,
      MeasureTheory.integral_Icc_eq_integral_Ioc, MeasureTheory.integral_const_mul]; ring
  -- Differentiate `G(p) = ∫ t in Icc 0 1, H p t` via `SmoothVel.contDiff_integral_of_dominated`:
  have hH_joint : ContDiff ℝ (k : ℕ) (fun z : (ℝ × ℝ) × ℝ => H z.1 z.2) :=
    hfx_cd.comp ((((contDiff_const.add (contDiff_snd.mul contDiff_const)).mul
      (contDiff_fst.comp contDiff_fst)).prodMk (contDiff_snd.comp contDiff_fst)))
  have hH_bd : ∀ t ∈ Icc (0 : ℝ) 1, ∀ l ≤ k, ∀ p : ℝ × ℝ,
      ‖iteratedFDeriv ℝ l (fun x => H x t) p‖ ≤ (2 : ℝ) ^ k * B := fun t ht l hl p => by
    let α : ℝ := 1 + t * (c - 1)
    have hα_abs : |α| ≤ 2 := by
      dsimp only [α]
      rw [abs_le]; constructor <;> nlinarith [ht.1, ht.2]
    let L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
      (α • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)
    have hL_norm : ‖L‖ ≤ 2 := ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v => by
      change ‖(α * v.1, v.2)‖ ≤ 2 * ‖v‖
      rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
      refine max_le ?_ ?_
      · rw [abs_mul]; exact (mul_le_mul hα_abs (le_max_left _ _) (abs_nonneg _) (by norm_num))
      · have hnn : 0 ≤ max |v.1| |v.2| := le_max_of_le_left (abs_nonneg v.1)
        linarith [le_max_right |v.1| |v.2|]
    have heq : (fun x : ℝ × ℝ => H x t) = fx ∘ L := rfl
    rw [heq, L.iteratedFDeriv_comp_right (hfx_cd.of_le (Nat.cast_le.2 hl)) p (by exact_mod_cast le_rfl)]
    calc ‖(iteratedFDeriv ℝ l fx (L p)).compContinuousLinearMap fun _ => L‖
        ≤ ‖iteratedFDeriv ℝ l fx (L p)‖ * ∏ _j : Fin l, ‖L‖ :=
          ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
      _ ≤ B * (2 : ℝ) ^ l := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          exact mul_le_mul (hfx_bd l hl (L p)) (pow_le_pow_left₀ (norm_nonneg _) hL_norm l)
            (pow_nonneg (norm_nonneg _) l) hB
      _ ≤ (2 : ℝ) ^ k * B := by
          rw [mul_comm B]; exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hl) hB
  let S2 : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1
  have hS2_meas : MeasurableSet S2 := measurableSet_Icc.prod measurableSet_Icc
  have hS2_vol : volume S2 = 1 := by
    dsimp only [S2]; rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]; norm_num
  have : IsFiniteMeasure (volume.restrict S2) := ⟨by simp [hS2_vol]⟩
  let H2 : (ℝ × ℝ) → (ℝ × ℝ) → ℝ := fun p w => H p w.1
  have hH2_joint : ContDiff ℝ (k : ℕ) (fun z : (ℝ × ℝ) × (ℝ × ℝ) => H2 z.1 z.2) :=
    hH_joint.comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))
  have hdom := SmoothVel.contDiff_integral_of_dominated
    (integrable_const (μ := volume.restrict S2) ((2 : ℝ) ^ k * B))
    (fun _ => mul_nonneg (by positivity) hB) k H2
    (fun w => hH2_joint.comp (f := fun x : ℝ × ℝ => (x, w)) (contDiff_id.prodMk contDiff_const))
    (fun l hl p => (continuous_iteratedFDeriv_fst_of_contDiff_prod' hH2_joint l hl p).aestronglyMeasurable)
    (fun l hl => by
      filter_upwards [ae_restrict_mem hS2_meas] with w hw p
      exact hH_bd w.1 hw.1 l hl p)
  obtain ⟨G, hG_def⟩ : ∃ g : ℝ × ℝ → ℝ, g = fun p => ∫ t in Icc (0 : ℝ) 1, H p t := ⟨_, rfl⟩
  have hG_eq : G = fun p => ∫ w in S2, H2 p w := by
    rw [hG_def]; ext p; dsimp only [S2, H2]
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    have hpm := MeasureTheory.integral_prod_mul (μ := volume.restrict (Icc (0 : ℝ) 1))
      (ν := volume.restrict (Icc (0 : ℝ) 1)) (f := fun t : ℝ => H p t) (g := fun _ : ℝ => (1 : ℝ))
    simpa [Real.volume_Icc] using hpm.symm
  have hG_cd : ContDiff ℝ (k : ℕ) G := by rw [hG_eq]; exact hdom.1
  have hG_bd : ∀ l ≤ k, ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ l G p‖ ≤ (2 : ℝ) ^ k * B := fun l hl p => by
    rw [hG_eq]
    calc ‖iteratedFDeriv ℝ l (fun x => ∫ w in S2, H2 x w) p‖
        ≤ ∫ _w in S2, (2 : ℝ) ^ k * B := hdom.2 l hl p
      _ = (volume S2).toReal * ((2 : ℝ) ^ k * B) := by rw [setIntegral_const, smul_eq_mul, Measure.real]
      _ = (2 : ℝ) ^ k * B := by rw [hS2_vol]; simp
  -- Product rule on `p ↦ p.1 * G p`, then multiply by `c - 1`:
  have hrepG : (fun p : ℝ × ℝ => f (c * p.1, p.2) - f p) = fun p => (c - 1) * (p.1 * G p) := by
    rw [hrep, hG_def]
  rw [hrepG]
  have hmul_cd : ContDiff ℝ (i : ℕ) (fun p : ℝ × ℝ => p.1 * G p) :=
    contDiff_fst.mul (hG_cd.of_le (Nat.cast_le.2 hi))
  have hsmul_fn : (fun p : ℝ × ℝ => (c - 1) * (p.1 * G p)) = (c - 1) • (fun p : ℝ × ℝ => p.1 * G p) := rfl
  rw [hsmul_fn, iteratedFDeriv_const_smul_apply (hmul_cd.contDiffAt), norm_smul, Real.norm_eq_abs]
  have hleib := norm_iteratedFDeriv_mul_le (n := i) (contDiff_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (n := (i : ℕ)))
    (hG_cd.of_le (Nat.cast_le.2 hi)) q le_rfl
  have hfst_ge2 : ∀ l : ℕ, 2 ≤ l → ‖iteratedFDeriv ℝ l (fun p : ℝ × ℝ => p.1) q‖ = 0 := fun l hl => by
    obtain ⟨l', rfl⟩ := Nat.exists_eq_add_of_le' hl
    rw [show l' + 2 = (l' + 1) + 1 by omega, ← norm_iteratedFDeriv_fderiv]
    have hfd : fderiv ℝ (fun p : ℝ × ℝ => p.1) = fun _ => ContinuousLinearMap.fst ℝ ℝ ℝ :=
      funext fun _ => (ContinuousLinearMap.fst ℝ ℝ ℝ).fderiv
    rw [hfd, iteratedFDeriv_const_of_ne (by omega : l' + 1 ≠ 0), Pi.zero_apply, norm_zero]
  have hfst_bd : ∀ l ≤ i, ‖iteratedFDeriv ℝ l (fun p : ℝ × ℝ => p.1) q‖ ≤ R + 1 := fun l _ => by
    rcases l with _ | _ | l'
    · rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]; linarith
    · rw [norm_iteratedFDeriv_one]
      have hfd : fderiv ℝ (fun p : ℝ × ℝ => p.1) q = ContinuousLinearMap.fst ℝ ℝ ℝ :=
        (ContinuousLinearMap.fst ℝ ℝ ℝ).fderiv
      rw [hfd]
      have h1 : ‖ContinuousLinearMap.fst ℝ ℝ ℝ‖ ≤ 1 :=
        ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by rw [one_mul]; exact le_max_left _ _
      linarith
    · rw [hfst_ge2 (l' + 2) (by omega)]; linarith
  have hprod_le : ‖iteratedFDeriv ℝ i (fun p : ℝ × ℝ => p.1 * G p) q‖ ≤
      (R + 1) * ((i : ℝ) + 1) * ((2 : ℝ) ^ k * B) := by
    refine hleib.trans ?_
    have hsplit : ∑ l ∈ Finset.range (i + 1),
        (i.choose l : ℝ) * ‖iteratedFDeriv ℝ l (fun p : ℝ × ℝ => p.1) q‖ *
          ‖iteratedFDeriv ℝ (i - l) G q‖ ≤
        ∑ l ∈ Finset.range (i + 1), (if l ≤ 1 then (i.choose l : ℝ) * (R + 1) * ((2 : ℝ) ^ k * B) else 0) := by
      refine Finset.sum_le_sum fun l hl => ?_
      have hli : l ≤ i := Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)
      split_ifs with hl1
      · exact mul_le_mul (mul_le_mul_of_nonneg_left (hfst_bd l hli) (Nat.cast_nonneg _))
          (hG_bd (i - l) (by omega) q) (norm_nonneg _) (by positivity)
      · rw [hfst_ge2 l (by omega), mul_zero, zero_mul]
    refine hsplit.trans ?_
    have hchoose : ∑ l ∈ Finset.range (i + 1), (if l ≤ 1 then (i.choose l : ℝ) else 0) ≤ (i : ℝ) + 1 := by
      rcases i with _ | i'
      · simp
      · rw [Finset.sum_range_succ', Finset.sum_range_succ']
        have hrest : ∑ x ∈ Finset.range i', (if x + 1 + 1 ≤ 1 then ((i' + 1).choose (x + 1 + 1) : ℝ) else 0) = 0 :=
          Finset.sum_eq_zero fun x _ => ite_eq_right (by omega)
        simp only [Nat.zero_le, ↓reduceIte, le_rfl, Nat.choose_zero_right, Nat.choose_one_right,
          Nat.cast_one, Nat.cast_add, hrest, zero_add]
    have hfact : ∑ l ∈ Finset.range (i + 1), (if l ≤ 1 then (i.choose l : ℝ) * (R + 1) * ((2 : ℝ) ^ k * B) else 0) =
        (∑ l ∈ Finset.range (i + 1), (if l ≤ 1 then (i.choose l : ℝ) else 0)) * ((R + 1) * ((2 : ℝ) ^ k * B)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ => ?_
      split_ifs <;> ring
    rw [hfact]
    calc _ ≤ ((i : ℝ) + 1) * ((R + 1) * ((2 : ℝ) ^ k * B)) :=
          mul_le_mul_of_nonneg_right hchoose (by positivity)
      _ = (R + 1) * ((i : ℝ) + 1) * ((2 : ℝ) ^ k * B) := by ring
  calc |c - 1| * ‖iteratedFDeriv ℝ i (fun p : ℝ × ℝ => p.1 * G p) q‖
      ≤ |c - 1| * ((R + 1) * ((i : ℝ) + 1) * ((2 : ℝ) ^ k * B)) :=
        mul_le_mul_of_nonneg_left hprod_le (abs_nonneg _)
    _ ≤ C_d * (R + 1) * |c - 1| * B := by
        rw [hCd_def]
        have hi_le : (i : ℝ) + 1 ≤ (k : ℝ) + 2 := by exact_mod_cast (show i + 1 ≤ k + 2 by omega)
        have h2 : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (k + 1) := pow_le_pow_right₀ (by norm_num) (Nat.le_succ k)
        have hcore : ((i : ℝ) + 1) * (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (k + 1) * ((k : ℝ) + 2) := by
          rw [mul_comm ((2 : ℝ) ^ (k + 1))]
          exact mul_le_mul hi_le h2 (by positivity) (by positivity)
        have h1 : |c - 1| * ((R + 1) * ((i : ℝ) + 1) * ((2 : ℝ) ^ k * B)) =
            (((i : ℝ) + 1) * (2 : ℝ) ^ k) * ((R + 1) * |c - 1| * B) := by ring
        have h2' : (2 : ℝ) ^ (k + 1) * ((k : ℝ) + 2) * (R + 1) * |c - 1| * B =
            ((2 : ℝ) ^ (k + 1) * ((k : ℝ) + 2)) * ((R + 1) * |c - 1| * B) := by ring
        rw [h1, h2']
        exact mul_le_mul_of_nonneg_right hcore (by positivity)

/-! ### Section 2: Quantitative `CmLe2 P (m - 1)` Continuity `graphVel_cont_Cm` (`7 ≤ m`) -/

/-- Step 1 (Tail): `CmLe2 P (m + 1)` `O(ε / d_0)` bound on
`(graphVel k lam₁ Z₁ - graphVel (some d_eff) lam₁ Z₁) - (graphVel k lam₂ Z₂ - graphVel (some d_eff) lam₂ Z₂)`
where `d_eff = match k with | none => d_0 | some d => min d d_0`. -/
private lemma graphVel_tail_diff_CmLe2 (ϱ : GevreyBump) {P : Profile} (hP : P.IsStrip)
    (m : ℕ) (hm : 7 ≤ m) {N₀ lam_lo lam_hi : ℝ}
    (hN₀ : 0 < N₀) (hlam_lo : 0 < lam_lo) (hlam_hi : lam_lo ≤ lam_hi) :
    ∃ C_t ε_t d_t : ℝ, 0 < C_t ∧ 0 < ε_t ∧ 0 < d_t ∧
      ∀ {N d₀ lam₁ lam₂ : ℝ} {k : Option ℝ} {Z₁ Z₂ : ℝ × ℝ → ℝ},
        N₀ ≤ N → d_t ≤ d₀ → KindOK d_t k →
        lam_lo ≤ lam₁ → lam₁ ≤ lam_hi → lam_lo ≤ lam₂ → lam₂ ≤ lam_hi →
        PerX N Z₁ → PerX N Z₂ →
        CmLe P (m + 2) Z₁ ε_t → CmLe P (m + 2) Z₂ ε_t →
        let d_eff : ℝ := Option.elim k d₀ (fun d => min d d₀)
        CmLe2 P (m + 1) (fun q =>
          (graphVel ϱ k P lam₁ Z₁ q - graphVel ϱ (some d_eff) P lam₁ Z₁ q) -
          (graphVel ϱ k P lam₂ Z₂ q - graphVel ϱ (some d_eff) P lam₂ Z₂ q)) (C_t / d₀) := by
  have hlam_hi_pos : 0 < lam_hi := lt_of_lt_of_le hlam_lo hlam_hi
  have hN₀' : 0 < N₀ / lam_hi := div_pos hN₀ hlam_hi_pos
  obtain ⟨C_cf, ε_cf, d₀_cf, hεcf_pos, hCF⟩ := SQG.kernel_cut_vs_full ϱ P hP m hm (N₀ / lam_hi) hN₀'
  obtain ⟨S_up, hSup_def⟩ : ∃ x : ℝ, x = (max 1 lam_hi) ^ (m + 2) := ⟨_, rfl⟩
  have hSup_pos : 0 < S_up := by rw [hSup_def]; positivity
  obtain ⟨S_dn, hSdn_def⟩ : ∃ x : ℝ, x = (max 1 (lam_lo⁻¹)) ^ (m + 1) := ⟨_, rfl⟩
  have hSdn_pos : 0 < S_dn := by rw [hSdn_def]; positivity
  obtain ⟨ε_t, hεt_def⟩ : ∃ x : ℝ, x = ε_cf / S_up := ⟨_, rfl⟩
  have hεt_pos : 0 < ε_t := by rw [hεt_def]; exact div_pos hεcf_pos hSup_pos
  obtain ⟨d_t, hdt_def⟩ : ∃ x : ℝ, x = max d₀_cf (max (4 * (P.hi + 2) + 2) 12) := ⟨_, rfl⟩
  have hdt_pos : 0 < d_t := by rw [hdt_def]; exact lt_of_lt_of_le (by norm_num) ((le_max_right _ _).trans (le_max_right _ _))
  obtain ⟨C_t, hCt_def⟩ : ∃ x : ℝ, x = 4 * S_dn * max C_cf 1 * ε_cf := ⟨_, rfl⟩
  refine ⟨C_t, ε_t, d_t, by rw [hCt_def]; positivity, hεt_pos, hdt_pos, ?_⟩
  intro N d₀ lam₁ lam₂ k Z₁ Z₂ hN hd₀ hk hlam₁_lo hlam₁_hi hlam₂_lo hlam₂_hi hZ₁_per hZ₂_per hZ₁_cm hZ₂_cm d_eff
  have hd₀_pos : 0 < d₀ := lt_of_lt_of_le hdt_pos hd₀
  have hlam₁ : 0 < lam₁ := lt_of_lt_of_le hlam_lo hlam₁_lo
  have hlam₂ : 0 < lam₂ := lt_of_lt_of_le hlam_lo hlam₂_lo
  -- Single-graph `(some d - none)` bound at any `lam ∈ [lam_lo, lam_hi]` and `d ≥ d₀`:
  have hsingle : ∀ {lam d : ℝ} {Z : ℝ × ℝ → ℝ}, lam_lo ≤ lam → lam ≤ lam_hi → d₀ ≤ d →
      PerX N Z → CmLe P (m + 2) Z ε_t →
      CmLe2 P (m + 1) (fun q =>
        (graphVel ϱ (some d) P lam Z q - graphVel ϱ (some d) P lam (fun _ => 0) q) -
        (graphVel ϱ none P lam Z q - graphVel ϱ none P lam (fun _ => 0) q))
        (S_dn * max C_cf 1 * ε_cf / d₀) := by
    intro lam d Z hl_lo hl_hi hd hZ_per hZ_cm
    have hlam : 0 < lam := lt_of_lt_of_le hlam_lo hl_lo
    have hN_lam : N₀ / lam_hi ≤ N / lam :=
      div_le_div₀ (by linarith) hN hlam hl_hi
    have hd_cf : d₀_cf ≤ d := ((le_max_left _ _).trans (by rw [← hdt_def]; exact hd₀)).trans hd
    let Zt : ℝ × ℝ → ℝ := fun p => Z (lam * p.1, p.2)
    have hZt_per : PerX (N / lam) Zt := fun p => by
      dsimp only [Zt]
      have : lam * (p.1 + 2 * π * (N / lam)) = lam * p.1 + 2 * π * N := by field_simp [hlam.ne']
      rw [this]; exact hZ_per (lam * p.1, p.2)
    have hZt_cm : CmLe P (m + 2) Zt ε_cf := by
      have h1 := cmLe_scaleX hP (c := lam) hZ_cm
      refine cmLe_mono_C ?_ h1
      have hml : (max 1 |lam|) ^ (m + 2) ≤ S_up := by
        rw [hSup_def, abs_of_pos hlam]
        exact pow_le_pow_left₀ (by positivity) (max_le_max_left 1 hl_hi) (m + 2)
      calc (max 1 |lam|) ^ (m + 2) * ε_t ≤ S_up * ε_t := mul_le_mul_of_nonneg_right hml hεt_pos.le
        _ = ε_cf := by rw [hεt_def]; field_simp [hSup_pos.ne']
    have hbd1 := (hCF (N / lam) d hN_lam hd_cf).2 Zt ε_cf hZt_per le_rfl hZt_cm |>.1
    have hbd_sc := cmLe2_scaleX hP (c := lam⁻¹) hbd1
    have heq_sc : ∀ q : ℝ × ℝ, q.2 ∈ P.E →
        ((graphVel ϱ (some d) P 1 Zt (lam⁻¹ * q.1, q.2) - graphVel ϱ (some d) P 1 (fun _ => 0) (lam⁻¹ * q.1, q.2)) -
         (graphVel ϱ none P 1 Zt (lam⁻¹ * q.1, q.2) - graphVel ϱ none P 1 (fun _ => 0) (lam⁻¹ * q.1, q.2))) =
        ((graphVel ϱ (some d) P lam Z q - graphVel ϱ (some d) P lam (fun _ => 0) q) -
         (graphVel ϱ none P lam Z q - graphVel ϱ none P lam (fun _ => 0) q)) := fun q _ => by
      have hdiv : lam⁻¹ * q.1 = q.1 / lam := by ring
      rw [hdiv]
      have h1 := graphVel_scaleX ϱ (some d) P hlam.ne' Z q
      have h2 := graphVel_scaleX ϱ (some d) P hlam.ne' (fun _ => 0) q
      have h3 := graphVel_scaleX ϱ none P hlam.ne' Z q
      have h4 := graphVel_scaleX ϱ none P hlam.ne' (fun _ => 0) q
      dsimp only [Zt]; rw [← h1, ← h2, ← h3, ← h4]
    refine cmLe2_mono_C ?_ (cmLe2_congr hP heq_sc hbd_sc)
    have hinv_le : (max 1 |lam⁻¹|) ^ (m + 1) ≤ S_dn := by
      rw [hSdn_def, abs_of_pos (inv_pos.2 hlam)]
      exact pow_le_pow_left₀ (by positivity) (max_le_max_left 1 (inv_anti₀ hlam_lo hl_lo)) (m + 1)
    have hCcf_le : C_cf * ε_cf / d ≤ max C_cf 1 * ε_cf / d₀ := by
      have h1 : C_cf * ε_cf / d ≤ max C_cf 1 * ε_cf / d :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hεcf_pos.le) (lt_of_lt_of_le hd₀_pos hd).le
      exact h1.trans (div_le_div_of_nonneg_left (by positivity) hd₀_pos hd)
    calc (max 1 |lam⁻¹|) ^ (m + 1) * (C_cf * ε_cf / d)
        ≤ S_dn * (max C_cf 1 * ε_cf / d₀) :=
          mul_le_mul hinv_le hCcf_le (by
            have hnn : 0 ≤ C_cf * ε_cf / d := by
              have hmem : ((0 : ℝ), P.hi) ∈ (univ : Set ℝ) ×ˢ P.E := ⟨trivial, by rw [profile_E_eq_union hP]; exact Or.inr ⟨hP.lo_lt_hi.le, le_rfl⟩⟩
              exact (norm_nonneg _).trans (hbd1.1.2 0 (Nat.zero_le _) _ hmem)
            exact hnn) hSdn_pos.le
      _ = S_dn * max C_cf 1 * ε_cf / d₀ := by ring
  -- Flat velocity cancellation between `lam₁` and `lam₂`:
  have hflat_cancel : ∀ (k₁ k₂ : Option ℝ) (q : ℝ × ℝ),
      (graphVel ϱ k₁ P lam₁ Z₁ q - graphVel ϱ k₂ P lam₁ Z₁ q) -
      (graphVel ϱ k₁ P lam₂ Z₂ q - graphVel ϱ k₂ P lam₂ Z₂ q) =
      ((graphVel ϱ k₁ P lam₁ Z₁ q - graphVel ϱ k₁ P lam₁ (fun _ => 0) q) -
       (graphVel ϱ k₂ P lam₁ Z₁ q - graphVel ϱ k₂ P lam₁ (fun _ => 0) q)) -
      ((graphVel ϱ k₁ P lam₂ Z₂ q - graphVel ϱ k₁ P lam₂ (fun _ => 0) q) -
       (graphVel ϱ k₂ P lam₂ Z₂ q - graphVel ϱ k₂ P lam₂ (fun _ => 0) q)) := fun k₁ k₂ q => by
    have h01 : graphVel ϱ k₁ P lam₁ (fun _ => 0) q = graphVel ϱ k₁ P lam₂ (fun _ => 0) q := by
      rw [graphVel_zero_indep ϱ k₁ hP hlam₁ q.1 q.2, graphVel_zero_indep ϱ k₁ hP hlam₂ q.1 q.2]
    have h02 : graphVel ϱ k₂ P lam₁ (fun _ => 0) q = graphVel ϱ k₂ P lam₂ (fun _ => 0) q := by
      rw [graphVel_zero_indep ϱ k₂ hP hlam₁ q.1 q.2, graphVel_zero_indep ϱ k₂ hP hlam₂ q.1 q.2]
    ext <;> simp only [Prod.fst_sub, Prod.snd_sub, h01, h02] <;> ring
  cases k with
  | none =>
    have hdeff : d_eff = d₀ := rfl
    rw [hdeff]
    have h1 := hsingle hlam₁_lo hlam₁_hi le_rfl hZ₁_per hZ₁_cm
    have h2 := hsingle hlam₂_lo hlam₂_hi le_rfl hZ₂_per hZ₂_cm
    have hsub := cmLe2_sub hP h2 h1
    refine cmLe2_mono_C ?_ (cmLe2_congr hP (fun q _ => ?_) hsub)
    · rw [hCt_def]
      have hnn : 0 ≤ S_dn * max C_cf 1 * ε_cf / d₀ := by positivity
      have heq : 4 * S_dn * max C_cf 1 * ε_cf / d₀ = 4 * (S_dn * max C_cf 1 * ε_cf / d₀) := by ring
      rw [heq]; linarith
    · rw [hflat_cancel none (some d₀) q]
      ext <;> simp only [Prod.fst_sub, Prod.snd_sub] <;> ring
  | some d =>
    have hdeff : d_eff = min d d₀ := rfl
    rw [hdeff]
    rcases le_or_gt d d₀ with hle | hgt
    · rw [min_eq_left hle]
      refine cmLe2_congr hP (fun q _ => ?_) (cmLe2_zero (A := C_t / d₀) (by rw [hCt_def]; positivity))
      simp
    · rw [min_eq_right hgt.le]
      have h1d := hsingle hlam₁_lo hlam₁_hi hgt.le hZ₁_per hZ₁_cm
      have h10 := hsingle hlam₁_lo hlam₁_hi le_rfl hZ₁_per hZ₁_cm
      have h2d := hsingle hlam₂_lo hlam₂_hi hgt.le hZ₂_per hZ₂_cm
      have h20 := hsingle hlam₂_lo hlam₂_hi le_rfl hZ₂_per hZ₂_cm
      have hcomb := cmLe2_sub hP (cmLe2_sub hP h1d h10) (cmLe2_sub hP h2d h20)
      refine cmLe2_mono_C ?_ (cmLe2_congr hP (fun q _ => ?_) hcomb)
      · rw [hCt_def]; ring_nf; rfl
      · rw [hflat_cancel (some d) (some d₀) q]
        ext <;> simp only [Prod.fst_sub, Prod.snd_sub] <;> ring

lemma velCut_perX_of_perX (ϱ : GevreyBump) {P : Profile} {d M : ℝ} {W : ℝ × ℝ → ℝ}
    (hWper : PerX M W) :
    (∀ x y, vel1Cut ϱ d P.hi P.p W (x + 2 * π * M, y) = vel1Cut ϱ d P.hi P.p W (x, y)) ∧
    (∀ x y, vel2Cut ϱ d P.hi P.p W (x + 2 * π * M, y) = vel2Cut ϱ d P.hi P.p W (x, y)) := by
  have hshift_W : ∀ x y : ℝ, W (x + 2 * π * M, y) = W (x, y) := fun x y => hWper (x, y)
  constructor
  · intro x y
    dsimp only [vel1Cut, velTerm1]
    refine tsum_congr fun n => ?_
    congr 2; ext z
    have h1 : W (x + 2 * π * M, y) = W (x, y) := hshift_W x y
    have h2 : W ((x + 2 * π * M, y) - z) = W ((x, y) - z) := by
      have : (x + 2 * π * M, y) - z = ((x - z.1) + 2 * π * M, y - z.2) := by
        apply Prod.ext
        · dsimp only [Prod.fst_sub]; ring
        · dsimp only [Prod.snd_sub]
      rw [this, hshift_W (x - z.1) (y - z.2)]; rfl
    rw [h1, h2]
  · intro x y
    dsimp only [vel2Cut, velTerm2]
    refine tsum_congr fun n => ?_
    congr 2; ext z
    have h1 : W (x + 2 * π * M, y) = W (x, y) := hshift_W x y
    have h2 : W ((x + 2 * π * M, y) - z) = W ((x, y) - z) := by
      have : (x + 2 * π * M, y) - z = ((x - z.1) + 2 * π * M, y - z.2) := by
        apply Prod.ext
        · dsimp only [Prod.fst_sub]; ring
        · dsimp only [Prod.snd_sub]
      rw [this, hshift_W (x - z.1) (y - z.2)]; rfl
    rw [h1, h2]

private lemma graphVel_near_comp_bd {P : Profile} (hP : P.IsStrip) (m : ℕ) (hm : 7 ≤ m)
    {c₀ x₀ r lam_lo C_sob C_mv C_hm M_near C_wdiff C_d2 C_V2 C_loc Δ : ℝ}
    (hc₀_pos : 0 < c₀) (_hlam_lo : 0 < lam_lo) (hr_pos : 0 < r)
    (hrinv_lo : 1 / 2 ≤ r⁻¹) (hrinv_hi : r⁻¹ ≤ 2) (hrinv_sub : |r⁻¹ - 1| ≤ 2 * lam_lo⁻¹ * Δ)
    (hCsob : 0 < C_sob) (hCmv : 0 < C_mv) (hChm : 0 < C_hm) (hMnear : 0 < M_near)
    (hCwdiff : 0 < C_wdiff) (hCd2 : 0 < C_d2) (hCV2 : 0 < C_V2) (hΔ : 0 ≤ Δ)
    (hCloc_def : C_loc = (2 : ℝ) ^ (m - 1) * (C_sob * C_mv * (C_hm * √M_near * C_wdiff)) +
      C_d2 * (c₀ + 2) * (2 * lam_lo⁻¹) * C_V2)
    (hDil2 : ∀ {R c B : ℝ} {f : ℝ × ℝ → ℝ}, 0 ≤ R → 1 / 2 ≤ c → c ≤ 2 → 0 ≤ B →
      ContDiff ℝ (m - 1 + 1 : ℕ) f → (∀ l ≤ m - 1 + 1, ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ l f q‖ ≤ B) →
      ∀ l ≤ m - 1, ∀ q : ℝ × ℝ, |q.1| ≤ R →
        ‖iteratedFDeriv ℝ l (fun p : ℝ × ℝ => f (c * p.1, p.2) - f p) q‖ ≤ C_d2 * (R + 1) * |c - 1| * B)
    {comp v1 v2 : ℝ × ℝ → ℝ} {i : ℕ} (hi : i ≤ m - 1) {a : ℝ × ℝ} (ha : a ∈ (univ : Set ℝ) ×ˢ P.E)
    (hx₀ : x₀ = a.1 - c₀)
    (hloc : ∀ p : ℝ × ℝ, p.1 ∈ Ioo (c₀ - 1) (c₀ + 1) → p.2 ∈ P.E →
      comp (p.1 + x₀, p.2) = (v1 (p.1 / r, p.2) - v2 (p.1 / r, p.2)) + (v2 (p.1 / r, p.2) - v2 p))
    (hvdiff : CmLe P (m - 1) (fun p => v1 p - v2 p) (C_sob * (C_mv * (C_hm * √M_near * (C_wdiff * Δ)))))
    (hv2_cd : ContDiff ℝ (m + 1 : ℕ) v2)
    (hv2_bd : ∀ j ≤ m + 1, ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ j v2 p‖ ≤ C_V2) :
    ‖iteratedFDerivWithin ℝ i comp ((univ : Set ℝ) ×ˢ P.E) a‖ ≤ C_loc * Δ := by
  have hU : UniqueDiffOn ℝ ((univ : Set ℝ) ×ˢ P.E) := uniqueDiffOn_univ_prod_E hP
  have hvadd : ((x₀, (0 : ℝ)) +ᵥ ((univ : Set ℝ) ×ˢ P.E)) = (univ : Set ℝ) ×ˢ P.E := by
    ext q; simp only [Set.mem_vadd_set, mem_prod, mem_univ, true_and, Prod.exists]
    constructor
    · rintro ⟨a1, a2, ha2, hq⟩; have : a2 = q.2 := by simpa using congrArg Prod.snd hq
      rwa [← this]
    · intro hq2; exact ⟨q.1 - x₀, q.2, hq2, by ext <;> [simp [add_sub_cancel]; simp]⟩
  have ha_eq : (c₀, a.2) + (x₀, 0) = a := by ext <;> [simp [hx₀]; simp]
  have htr : iteratedFDerivWithin ℝ i (fun p : ℝ × ℝ => comp (p.1 + x₀, p.2)) ((univ : Set ℝ) ×ˢ P.E) (c₀, a.2) =
      iteratedFDerivWithin ℝ i comp ((univ : Set ℝ) ×ˢ P.E) a := by
    have hfn : (fun p : ℝ × ℝ => comp (p.1 + x₀, p.2)) = fun p => comp (p + (x₀, 0)) :=
      funext fun p => by congr 1; apply Prod.ext <;> simp
    rw [hfn, iteratedFDerivWithin_comp_add_right, hvadd, ha_eq]
  rw [← htr]
  let fA : ℝ × ℝ → ℝ := fun p => v1 (p.1 / r, p.2) - v2 (p.1 / r, p.2)
  let fB : ℝ × ℝ → ℝ := fun p => v2 (r⁻¹ * p.1, p.2) - v2 p
  have hnhd_eq : (fun p : ℝ × ℝ => comp (p.1 + x₀, p.2)) =ᶠ[𝓝[(univ : Set ℝ) ×ˢ P.E] (c₀, a.2)]
      (fun p => fA p + fB p) := by
    have hopen : IsOpen ((Prod.fst ⁻¹' Ioo (c₀ - 1) (c₀ + 1)) : Set (ℝ × ℝ)) :=
      isOpen_Ioo.preimage continuous_fst
    have hmem : (c₀, a.2) ∈ Prod.fst ⁻¹' Ioo (c₀ - 1) (c₀ + 1) := ⟨by linarith, by linarith⟩
    filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds hmem), self_mem_nhdsWithin] with p hp1 hp2
    dsimp only [fA, fB]
    rw [show r⁻¹ * p.1 = p.1 / r by ring]
    exact hloc p hp1 hp2.2
  have hc₀_mem : (c₀, a.2) ∈ (univ : Set ℝ) ×ˢ P.E := ⟨trivial, ha.2⟩
  rw [hnhd_eq.iteratedFDerivWithin_eq (by
    dsimp only [fA, fB]; rw [show r⁻¹ * c₀ = c₀ / r by ring]
    exact hloc (c₀, a.2) ⟨by linarith, by linarith⟩ ha.2)]
  have hfA_cm : CmLe P (m - 1) fA ((2 : ℝ) ^ (m - 1) * (C_sob * (C_mv * (C_hm * √M_near * (C_wdiff * Δ))))) := by
    have hsc := cmLe_scaleX hP (c := r⁻¹) hvdiff
    have hfn : (fun p : ℝ × ℝ => v1 (r⁻¹ * p.1, p.2) - v2 (r⁻¹ * p.1, p.2)) = fA := by
      ext p; dsimp only [fA]; rw [show r⁻¹ * p.1 = p.1 / r by ring]
    rw [hfn] at hsc
    refine cmLe_mono_C ?_ hsc
    have hmax : (max 1 |r⁻¹|) ^ (m - 1) ≤ (2 : ℝ) ^ (m - 1) := by
      rw [abs_of_pos (inv_pos.2 hr_pos)]
      exact pow_le_pow_left₀ (by positivity) (max_le (by norm_num) hrinv_hi) (m - 1)
    exact mul_le_mul_of_nonneg_right hmax (by positivity)
  have hfB_cd : ContDiff ℝ (m - 1 : ℕ) fB :=
    ((hv2_cd.comp ((contDiff_const.mul contDiff_fst).prodMk contDiff_snd)).sub hv2_cd).of_le
      (Nat.cast_le.2 (by omega))
  have hadd := iteratedFDerivWithin_add_apply (f := fA) (g := fB) (i := i)
    ((hfA_cm.1.of_le (Nat.cast_le.2 hi)).contDiffWithinAt hc₀_mem)
    ((hfB_cd.of_le (Nat.cast_le.2 hi)).contDiffOn.contDiffWithinAt hc₀_mem)
    hU hc₀_mem
  change ‖iteratedFDerivWithin ℝ i (fA + fB) ((univ : Set ℝ) ×ˢ P.E) (c₀, a.2)‖ ≤ C_loc * Δ
  rw [hadd]
  have hA_bd : ‖iteratedFDerivWithin ℝ i fA ((univ : Set ℝ) ×ˢ P.E) (c₀, a.2)‖ ≤
      (2 : ℝ) ^ (m - 1) * (C_sob * (C_mv * (C_hm * √M_near * (C_wdiff * Δ)))) :=
    hfA_cm.2 i hi (c₀, a.2) hc₀_mem
  have hB_bd : ‖iteratedFDerivWithin ℝ i fB ((univ : Set ℝ) ×ˢ P.E) (c₀, a.2)‖ ≤
      C_d2 * (c₀ + 2) * (2 * lam_lo⁻¹ * Δ) * C_V2 := by
    rw [iteratedFDerivWithin_eq_iteratedFDeriv hU (hfB_cd.of_le (Nat.cast_le.2 hi)).contDiffAt hc₀_mem]
    have hd2 := hDil2 (R := c₀ + 1) (c := r⁻¹) (B := C_V2) (by linarith) hrinv_lo hrinv_hi hCV2.le
      (hv2_cd.of_le (Nat.cast_le.2 (by omega)))
      (fun l hl p => hv2_bd l (by omega) p)
      i hi (c₀, a.2) (by rw [abs_of_pos hc₀_pos]; linarith)
    refine hd2.trans ?_
    rw [show c₀ + 1 + 1 = c₀ + 2 by ring]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrinv_sub (by positivity)) hCV2.le
  calc ‖iteratedFDerivWithin ℝ i fA ((univ : Set ℝ) ×ˢ P.E) (c₀, a.2) +
        iteratedFDerivWithin ℝ i fB ((univ : Set ℝ) ×ˢ P.E) (c₀, a.2)‖
      ≤ ‖iteratedFDerivWithin ℝ i fA ((univ : Set ℝ) ×ˢ P.E) (c₀, a.2)‖ +
        ‖iteratedFDerivWithin ℝ i fB ((univ : Set ℝ) ×ˢ P.E) (c₀, a.2)‖ := norm_add_le _ _
    _ ≤ (2 : ℝ) ^ (m - 1) * (C_sob * (C_mv * (C_hm * √M_near * (C_wdiff * Δ)))) +
        C_d2 * (c₀ + 2) * (2 * lam_lo⁻¹ * Δ) * C_V2 := add_le_add hA_bd hB_bd
    _ = C_loc * Δ := by rw [hCloc_def]; ring

/-- Step 3 (Local Near, `CmLe2 P (m - 1)`): for fixed `d_fixed` and `lam₁, lam₂ ∈ [lam_lo, lam_hi]`,
`graphVel ϱ (some d_fixed) P lam₁ Z₁ - graphVel ϱ (some d_fixed) P lam₂ Z₂` is bounded in `CmLe2 P (m - 1)`
by `C_near * Δ`, with `ε_near` and `C_near` **completely independent of `N`**! -/
private lemma graphVel_near_diff_CmLe2 (ϱ : GevreyBump) {P : Profile} (hP : P.IsStrip)
    (m : ℕ) (hm : 7 ≤ m) {d_fixed lam_lo lam_hi : ℝ}
    (hd_fix : 4 * (P.hi + 2) + 2 ≤ d_fixed)
    (hlam_lo : 0 < lam_lo) (hlam_hi : lam_lo ≤ lam_hi) :
    ∃ C_n ε_n : ℝ, 0 < C_n ∧ 0 < ε_n ∧
      ∀ {N lam₁ lam₂ Δ : ℝ} {Z₁ Z₂ : ℝ × ℝ → ℝ},
        0 < N → lam_lo ≤ lam₁ → lam₁ ≤ lam_hi → lam_lo ≤ lam₂ → lam₂ ≤ lam_hi →
        0 ≤ Δ → |lam₁ - lam₂| ≤ Δ → Δ ≤ lam_lo / 4 →
        PerX N Z₁ → PerX N Z₂ →
        CmLe P (m + 2) Z₁ ε_n → CmLe P (m + 2) Z₂ ε_n →
        CmLe P (m + 2) (fun q => Z₁ q - Z₂ q) Δ →
        CmLe2 P (m - 1) (fun q =>
          graphVel ϱ (some d_fixed) P lam₁ Z₁ q - graphVel ϱ (some d_fixed) P lam₂ Z₂ q)
          (C_n * Δ) := by
  have hhi_pos : 0 < P.hi := hP.lo_pos.trans hP.lo_lt_hi
  have hd_pos : 0 < d_fixed := by linarith
  have hd_4 : 4 * (P.hi + 1) ≤ d_fixed := by linarith
  have hlam_hi_pos : 0 < lam_hi := lt_of_lt_of_le hlam_lo hlam_hi
  have hp_zero : ∀ y : ℝ, |y| ∉ Ioo P.lo P.hi → P.p y = 0 := fun y hy => by
    have h1 := hP.φ_zero |y| (abs_nonneg y) hy
    rcases le_total 0 y with h | h
    · rw [abs_of_nonneg h] at h1; simp [Profile.p, h1]
    · rw [abs_of_nonpos h, hP.φ_even] at h1; simp [Profile.p, h1]
  -- Fixed window geometry independent of `N`:
  obtain ⟨c₀, hc₀_def⟩ : ∃ x : ℝ, x = 2 * d_fixed + 16 := ⟨_, rfl⟩
  have hc₀_pos : 0 < c₀ := by rw [hc₀_def]; linarith
  obtain ⟨b_w, hbw_def⟩ : ∃ x : ℝ, x = 3 := ⟨_, rfl⟩
  obtain ⟨c_w, hcw_def⟩ : ∃ x : ℝ, x = 4 * c₀ + 2 * d_fixed + 16 := ⟨_, rfl⟩
  obtain ⟨M_near, hMnear_def⟩ : ∃ x : ℝ, x = (⌈(c_w + 4) / (2 * π)⌉₊ : ℝ) + 4 := ⟨_, rfl⟩
  have hMnear_ge1 : 1 ≤ M_near := by rw [hMnear_def]; linarith [Nat.cast_nonneg (α := ℝ) ⌈(c_w + 4) / (2 * π)⌉₊]
  have hMnear_pos : 0 < M_near := lt_of_lt_of_le zero_lt_one hMnear_ge1
  have hcw_lt : c_w + 2 < 2 * π * M_near := by
    rw [hMnear_def]
    have hceil := Nat.le_ceil ((c_w + 4) / (2 * π))
    have hmul : c_w + 4 ≤ (⌈(c_w + 4) / (2 * π)⌉₊ : ℝ) * (2 * π) :=
      (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * π)).1 hceil
    nlinarith [Real.pi_gt_three]
  -- Gather all fixed constants (all independent of `N`!):
  obtain ⟨C_ext, hCext_pos, hExt⟩ := StripExt.stripExtOp_contDiff_and_bound hP.lo_pos hP.lo_lt_hi (m + 2)
  obtain ⟨C_ψ, hCψ_pos, hShift⟩ := shiftedPerMod_contDiff_and_bd (m + 2)
  obtain ⟨C_ψ1, hCψ1_pos, hShift1⟩ := shiftedPerMod_contDiff_and_bd (m + 1)
  obtain ⟨C_hm, hChm_pos, hHmCm⟩ := hmLe_of_cmLe hP (m + 1)
  obtain ⟨C_mv, ε_mv, hCmv_pos, hεmv_pos, hεmv_16, hMV⟩ :=
    MultiVel.velCut_diff_and_quad_diff_Hm ϱ hP.lo_pos hP.lo_lt_hi zero_lt_one
      (profile_p_smooth hP) hp_zero (m + 1) (by omega)
  obtain ⟨C_sob, hCsob_pos, hSob⟩ :=
    CylSobolev.contDiffOn_and_CmLe_of_Hm (P₀ := 2 * π * 1) (by positivity) hP.lo_pos hP.lo_lt_hi (m + 1) (by omega)
  obtain ⟨C_v, ε_v, hCv_pos, hεv_pos, hεv_le, hVel⟩ :=
    SmoothVel.velCut_contDiff_and_bound ϱ hP.lo_pos hP.lo_lt_hi (profile_p_smooth hP) hp_zero m
  obtain ⟨C_d1, hCd1_pos, hDil1⟩ := dilateX_sub_Cm_local (m + 1)
  obtain ⟨C_d2, hCd2_pos, hDil2⟩ := dilateX_sub_Cm_local (m - 1)
  -- Rescaling constants:
  obtain ⟨S_up, hSup_def⟩ : ∃ x : ℝ, x = (max 1 lam_hi) ^ (m + 2) := ⟨_, rfl⟩
  have hSup_pos : 0 < S_up := by rw [hSup_def]; positivity
  obtain ⟨S_dn, hSdn_def⟩ : ∃ x : ℝ, x = (max 1 (lam_lo⁻¹)) ^ (m - 1) := ⟨_, rfl⟩
  have hSdn_pos : 0 < S_dn := by rw [hSdn_def]; positivity
  obtain ⟨S_r2, hSr2_def⟩ : ∃ x : ℝ, x = (2 : ℝ) ^ (m + 2) := ⟨_, rfl⟩
  have hSr2_pos : 0 < S_r2 := by rw [hSr2_def]; positivity
  -- Smallness radius `ε_n` (100% independent of `N`!):
  obtain ⟨K_w, hKw_def⟩ : ∃ x : ℝ, x = C_ψ * S_r2 * C_ext * S_up := ⟨_, rfl⟩
  have hKw_pos : 0 < K_w := by rw [hKw_def]; positivity
  obtain ⟨ε_base, hεb_def⟩ : ∃ x : ℝ, x = min (min ε_mv ε_v) (min (P.lo / 2) (1 / 4)) := ⟨_, rfl⟩
  have hεb_pos : 0 < ε_base := by
    rw [hεb_def]; exact lt_min (lt_min hεmv_pos hεv_pos) (lt_min (by linarith [hP.lo_pos]) (by norm_num))
  obtain ⟨ε_n, hεn_def⟩ : ∃ x : ℝ, x =
      min (min (ε_base / (K_w * (C_hm * √M_near + 1))) (ε_v / (C_ext * S_up + 1)))
          (min (P.lo / (2 * S_up + 1)) (1 / (4 * S_up + 1))) := ⟨_, rfl⟩
  have hεn_pos : 0 < ε_n := by
    rw [hεn_def]
    refine lt_min (lt_min (div_pos hεb_pos (by positivity)) (div_pos hεv_pos (by positivity)))
      (lt_min (div_pos hP.lo_pos (by positivity)) (div_pos zero_lt_one (by positivity)))
  -- Final Lipschitz constant `C_n` (100% independent of `N`!):
  have hcw_pos : 0 < c_w := by rw [hcw_def, hc₀_def]; linarith
  obtain ⟨C_wdiff, hCwdiff_def⟩ : ∃ x : ℝ, x =
      C_ψ * (S_r2 * C_ext * S_up) + C_ψ1 * (C_d1 * (c_w + 2) * lam_lo⁻¹ * C_ext * S_up * ε_n) := ⟨_, rfl⟩
  have hCwdiff_pos : 0 < C_wdiff := by rw [hCwdiff_def]; positivity
  obtain ⟨C_V2, hCV2_def⟩ : ∃ x : ℝ, x = C_v * K_w * ε_n := ⟨_, rfl⟩
  have hCV2_pos : 0 < C_V2 := by rw [hCV2_def]; exact mul_pos (mul_pos hCv_pos hKw_pos) hεn_pos
  obtain ⟨C_loc, hCloc_def⟩ : ∃ x : ℝ, x =
      (2 : ℝ) ^ (m - 1) * (C_sob * C_mv * (C_hm * √M_near * C_wdiff)) +
      C_d2 * (c₀ + 2) * (2 * lam_lo⁻¹) * C_V2 := ⟨_, rfl⟩
  have hCloc_pos : 0 < C_loc := by rw [hCloc_def]; positivity
  obtain ⟨C_n, hCn_def⟩ : ∃ x : ℝ, x = S_dn * C_loc := ⟨_, rfl⟩
  refine ⟨C_n, ε_n, by rw [hCn_def]; positivity, hεn_pos, ?_⟩
  intro N lam₁ lam₂ Δ Z₁ Z₂ hN hlam₁_lo hlam₁_hi hlam₂_lo hlam₂_hi hΔ hlam_diff hΔ_lo
    hZ₁_per hZ₂_per hZ₁_cm hZ₂_cm hdiff_cm
  have hlam₁ : 0 < lam₁ := lt_of_lt_of_le hlam_lo hlam₁_lo
  have hlam₂ : 0 < lam₂ := lt_of_lt_of_le hlam_lo hlam₂_lo
  set r : ℝ := lam₁ / lam₂
  have hr_sub : |r - 1| ≤ lam_lo⁻¹ * Δ := by
    have heq : r - 1 = (lam₁ - lam₂) / lam₂ := by dsimp only [r]; field_simp [hlam₂.ne']
    rw [heq, abs_div, abs_of_pos hlam₂, div_eq_inv_mul]
    exact mul_le_mul (inv_anti₀ hlam_lo hlam₂_lo) hlam_diff (abs_nonneg _) (inv_nonneg.2 hlam_lo.le)
  have hr_sub_4 : |r - 1| ≤ 1 / 4 :=
    hr_sub.trans ((mul_le_mul_of_nonneg_left hΔ_lo (inv_nonneg.2 hlam_lo.le)).trans_eq (by field_simp [hlam_lo.ne']))
  have hr_lo : 3 / 4 ≤ r := by linarith [(abs_le.1 hr_sub_4).1]
  have hr_hi : r ≤ 5 / 4 := by linarith [(abs_le.1 hr_sub_4).2]
  have hr_pos : 0 < r := by linarith
  have hrinv_lo : 1 / 2 ≤ r⁻¹ := by
    rw [one_div]; exact inv_anti₀ hr_pos (by linarith)
  have hrinv_hi : r⁻¹ ≤ 2 := by
    have : (1 / 2 : ℝ) ≤ r := by linarith
    simpa only [one_div, inv_inv] using inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) this
  have hrinv_sub : |r⁻¹ - 1| ≤ 2 * lam_lo⁻¹ * Δ := by
    have heq : r⁻¹ - 1 = -(r - 1) / r := by field_simp [hr_pos.ne']; ring
    rw [heq, abs_div, abs_neg, abs_of_pos hr_pos, div_le_iff₀ hr_pos]
    have hnn : 0 ≤ lam_lo⁻¹ * Δ := by positivity
    calc |r - 1| ≤ lam_lo⁻¹ * Δ := hr_sub
      _ ≤ (3 / 2) * (lam_lo⁻¹ * Δ) := by linarith
      _ = (2 * lam_lo⁻¹ * Δ) * (3 / 4) := by ring
      _ ≤ (2 * lam_lo⁻¹ * Δ) * r := mul_le_mul_of_nonneg_left hr_lo (by positivity)
  -- Rescale `Z₁, Z₂` by `lam₂`:
  let Y₁ : ℝ × ℝ → ℝ := fun p => Z₁ (lam₂ * p.1, p.2)
  let Y₂ : ℝ × ℝ → ℝ := fun p => Z₂ (lam₂ * p.1, p.2)
  have hN' : 0 < N / lam₂ := div_pos hN hlam₂
  have hY₁_per : PerX (N / lam₂) Y₁ := fun p => by
    dsimp only [Y₁]
    rw [show lam₂ * (p.1 + 2 * π * (N / lam₂)) = lam₂ * p.1 + 2 * π * N by field_simp [hlam₂.ne']]
    exact hZ₁_per (lam₂ * p.1, p.2)
  have hY₂_per : PerX (N / lam₂) Y₂ := fun p => by
    dsimp only [Y₂]
    rw [show lam₂ * (p.1 + 2 * π * (N / lam₂)) = lam₂ * p.1 + 2 * π * N by field_simp [hlam₂.ne']]
    exact hZ₂_per (lam₂ * p.1, p.2)
  have hS_lam₂ : (max 1 |lam₂|) ^ (m + 2) ≤ S_up := by
    rw [hSup_def, abs_of_pos hlam₂]; exact pow_le_pow_left₀ (by positivity) (max_le_max_left 1 hlam₂_hi) (m + 2)
  have hY₁_cm : CmLe P (m + 2) Y₁ (S_up * ε_n) :=
    cmLe_mono_C (mul_le_mul_of_nonneg_right hS_lam₂ hεn_pos.le) (cmLe_scaleX hP (c := lam₂) hZ₁_cm)
  have hY₂_cm : CmLe P (m + 2) Y₂ (S_up * ε_n) :=
    cmLe_mono_C (mul_le_mul_of_nonneg_right hS_lam₂ hεn_pos.le) (cmLe_scaleX hP (c := lam₂) hZ₂_cm)
  have hYdiff_cm : CmLe P (m + 2) (fun p => Y₁ p - Y₂ p) (S_up * Δ) :=
    cmLe_mono_C (mul_le_mul_of_nonneg_right hS_lam₂ hΔ) (cmLe_scaleX hP (c := lam₂) hdiff_cm)
  -- Show `G(p) = graphVel (some d_fixed) r Y₁ p - graphVel (some d_fixed) 1 Y₂ p` is `CmLe2 P (m - 1) G (C_loc * Δ)`:
  let G : ℝ × ℝ → ℝ × ℝ := fun p =>
    graphVel ϱ (some d_fixed) P r Y₁ p - graphVel ϱ (some d_fixed) P 1 Y₂ p
  have hE_eq : P.E = Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi := profile_E_eq_union hP
  have hU : UniqueDiffOn ℝ ((univ : Set ℝ) ×ˢ P.E) := uniqueDiffOn_univ_prod_E hP
  -- First, `G` is `ContDiffOn ℝ (m - 1)` globally on `univ ×ˢ P.E` (from `velCut_contDiff_and_bound`!):
  have hSε_lo : S_up * ε_n ≤ P.lo / 2 := by
    have h1 : ε_n ≤ P.lo / (2 * S_up + 1) := by rw [hεn_def]; exact (min_le_right _ _).trans (min_le_left _ _)
    have h2 : ε_n * (2 * S_up + 1) ≤ P.lo := (le_div_iff₀ (by positivity)).1 h1
    have h3 : 2 * (S_up * ε_n) + ε_n = ε_n * (2 * S_up + 1) := by ring
    linarith [hεn_pos]
  have hSε_4 : S_up * ε_n ≤ 1 / 4 := by
    have h1 : ε_n ≤ 1 / (4 * S_up + 1) := by rw [hεn_def]; exact (min_le_right _ _).trans (min_le_right _ _)
    have h2 : ε_n * (4 * S_up + 1) ≤ 1 := (le_div_iff₀ (by positivity)).1 h1
    have h3 : 4 * (S_up * ε_n) + ε_n = ε_n * (4 * S_up + 1) := by ring
    linarith [hεn_pos]
  have hCSε_v : C_ext * (S_up * ε_n) ≤ ε_v := by
    have h1 : ε_n ≤ ε_v / (C_ext * S_up + 1) := by rw [hεn_def]; exact (min_le_left _ _).trans (min_le_right _ _)
    have h2 : ε_n * (C_ext * S_up + 1) ≤ ε_v := (le_div_iff₀ (by positivity)).1 h1
    have h3 : C_ext * (S_up * ε_n) + ε_n = ε_n * (C_ext * S_up + 1) := by ring
    linarith [hεn_pos]
  have hsmooth_one : ∀ {N_loc : ℝ} {Z_loc : ℝ × ℝ → ℝ}, 0 < N_loc → PerX N_loc Z_loc →
      CmLe P (m + 2) Z_loc (S_up * ε_n) →
      ContDiffOn ℝ (m + 1 : ℕ) (fun q => (graphVel ϱ (some d_fixed) P 1 Z_loc q -
        graphVel ϱ (some d_fixed) P 1 (fun _ => 0) q).1) ((univ : Set ℝ) ×ˢ P.E) ∧
      ContDiffOn ℝ (m + 1 : ℕ) (fun q => (graphVel ϱ (some d_fixed) P 1 Z_loc q -
        graphVel ϱ (some d_fixed) P 1 (fun _ => 0) q).2) ((univ : Set ℝ) ×ˢ P.E) := by
    intro N_loc Z_loc hNloc hZloc_per hZloc_cm
    let Ze := StripExt.stripExtOp P.lo P.hi hP.lo_pos hP.lo_lt_hi (m + 2) Z_loc
    have hZe_res := hExt Z_loc (S_up * ε_n) (by positivity) (by rw [← hE_eq]; exact hZloc_cm.1)
      (by rw [← hE_eq]; exact hZloc_cm.2)
    have hZe_eq : ∀ q ∈ (univ : Set ℝ) ×ˢ P.E, Ze q = Z_loc q := fun q hq =>
      StripExt.stripExtOp_eq_of_mem hP.lo_pos hP.lo_lt_hi (m + 2) Z_loc (by rw [← hE_eq]; exact hq.2)
    have hok := graphOK_of_cmLe_small' hP (by omega) (by positivity) hSε_lo (by linarith) hZloc_cm
    have hv := hVel d_fixed hd_4 Ze (C_ext * (S_up * ε_n)) (by positivity) hCSε_v hZe_res.1 hZe_res.2
    have hident : ∀ q ∈ (univ : Set ℝ) ×ˢ P.E,
        graphVel ϱ (some d_fixed) P 1 Z_loc q - graphVel ϱ (some d_fixed) P 1 (fun _ => 0) q =
        (vel1Cut ϱ d_fixed P.hi P.p Ze q, vel2Cut ϱ d_fixed P.hi P.p Ze q) := fun q hq =>
      graphVel_cut_sub_zero_eq_velCut ϱ hP hNloc hd_4 hZloc_per (cmLe_mono_order (by omega) hZloc_cm)
        hok (by positivity) (hCSε_v.trans hεv_le) (hZe_res.1.of_le (Nat.cast_le.2 (by omega)))
        (fun i hi => hZe_res.2 i (by omega)) hZe_eq hq.2
    exact ⟨hv.1.1.contDiffOn.congr fun q hq => congrArg Prod.fst (hident q hq),
           hv.2.1.contDiffOn.congr fun q hq => congrArg Prod.snd (hident q hq)⟩
  have hG_cd : ContDiffOn ℝ (m - 1 : ℕ) (fun q => (G q).1) ((univ : Set ℝ) ×ˢ P.E) ∧
      ContDiffOn ℝ (m - 1 : ℕ) (fun q => (G q).2) ((univ : Set ℝ) ×ˢ P.E) := by
    have hZ1_sc : PerX (N / lam₁) (fun p => Z₁ (lam₁ * p.1, p.2)) := fun p => by
      dsimp only
      rw [show lam₁ * (p.1 + 2 * π * (N / lam₁)) = lam₁ * p.1 + 2 * π * N by field_simp [hlam₁.ne']]
      exact hZ₁_per (lam₁ * p.1, p.2)
    have hZ1_cm_sc : CmLe P (m + 2) (fun p => Z₁ (lam₁ * p.1, p.2)) (S_up * ε_n) := by
      have hS1 : (max 1 |lam₁|) ^ (m + 2) ≤ S_up := by
        rw [hSup_def, abs_of_pos hlam₁]; exact pow_le_pow_left₀ (by positivity) (max_le_max_left 1 hlam₁_hi) (m + 2)
      exact cmLe_mono_C (mul_le_mul_of_nonneg_right hS1 hεn_pos.le) (cmLe_scaleX hP (c := lam₁) hZ₁_cm)
    have hs1 := hsmooth_one (div_pos hN hlam₁) hZ1_sc hZ1_cm_sc
    have hs2 := hsmooth_one hN' hY₂_per hY₂_cm
    have hsc_map : ContDiffOn ℝ (m + 1 : ℕ) (fun q : ℝ × ℝ => (q.1 / r, q.2)) ((univ : Set ℝ) ×ˢ P.E) :=
      ((contDiff_fst.div_const r).prodMk contDiff_snd).contDiffOn
    have h1_eq : ∀ q ∈ (univ : Set ℝ) ×ˢ P.E,
        (graphVel ϱ (some d_fixed) P r Y₁ q - graphVel ϱ (some d_fixed) P r (fun _ => 0) q) =
        (graphVel ϱ (some d_fixed) P 1 (fun p => Z₁ (lam₁ * p.1, p.2)) (q.1 / r, q.2) -
         graphVel ϱ (some d_fixed) P 1 (fun _ => 0) (q.1 / r, q.2)) := fun q _ => by
      have h1a := graphVel_scaleX ϱ (some d_fixed) P hr_pos.ne' Y₁ q
      have h1b := graphVel_scaleX ϱ (some d_fixed) P hr_pos.ne' (fun _ => 0) q
      have hY1r : (fun p : ℝ × ℝ => Y₁ (r * p.1, p.2)) = fun p => Z₁ (lam₁ * p.1, p.2) := by
        ext p; dsimp only [Y₁, r]; congr 1; ext <;> [field_simp [hlam₂.ne']; rfl]
      rw [h1a, h1b, hY1r]
    have hG_eq : ∀ q ∈ (univ : Set ℝ) ×ˢ P.E,
        G q = (graphVel ϱ (some d_fixed) P 1 (fun p => Z₁ (lam₁ * p.1, p.2)) (q.1 / r, q.2) -
               graphVel ϱ (some d_fixed) P 1 (fun _ => 0) (q.1 / r, q.2)) -
              (graphVel ϱ (some d_fixed) P 1 Y₂ q - graphVel ϱ (some d_fixed) P 1 (fun _ => 0) q) := fun q hq => by
      dsimp only [G]
      rw [← h1_eq q hq]
      have h0 : graphVel ϱ (some d_fixed) P r (fun _ => 0) q = graphVel ϱ (some d_fixed) P 1 (fun _ => 0) q := by
        rw [graphVel_zero_indep ϱ (some d_fixed) hP hr_pos q.1 q.2,
            graphVel_zero_indep ϱ (some d_fixed) hP one_pos q.1 q.2]
      ext <;> simp only [Prod.fst_sub, Prod.snd_sub, h0] <;> ring
    have hcd1 : ContDiffOn ℝ (m + 1 : ℕ) (fun q => (G q).1) ((univ : Set ℝ) ×ˢ P.E) :=
      ((hs1.1.comp hsc_map fun q hq => ⟨trivial, hq.2⟩).sub hs2.1).congr fun q hq => congrArg Prod.fst (hG_eq q hq)
    have hcd2 : ContDiffOn ℝ (m + 1 : ℕ) (fun q => (G q).2) ((univ : Set ℝ) ×ˢ P.E) :=
      ((hs1.2.comp hsc_map fun q hq => ⟨trivial, hq.2⟩).sub hs2.2).congr fun q hq => congrArg Prod.snd (hG_eq q hq)
    exact ⟨hcd1.of_le (Nat.cast_le.2 (by omega)), hcd2.of_le (Nat.cast_le.2 (by omega))⟩
  -- Pointwise derivative bound at ANY `a ∈ univ ×ˢ P.E` via horizontal translation to `(c₀, a.2)` + `graphVel_cut_local_eq`:
  have hG_bd : ∀ i ≤ m - 1, ∀ a ∈ (univ : Set ℝ) ×ˢ P.E,
      ‖iteratedFDerivWithin ℝ i (fun q => (G q).1) ((univ : Set ℝ) ×ˢ P.E) a‖ ≤ C_loc * Δ ∧
      ‖iteratedFDerivWithin ℝ i (fun q => (G q).2) ((univ : Set ℝ) ×ˢ P.E) a‖ ≤ C_loc * Δ := by
    intro i hi a ha
    let x₀ : ℝ := a.1 - c₀
    let Y1t : ℝ × ℝ → ℝ := fun p => Y₁ (p.1 + x₀, p.2)
    let Y2t : ℝ × ℝ → ℝ := fun p => Y₂ (p.1 + x₀, p.2)
    have hY1t_per : PerX (N / lam₂) Y1t := fun p => by
      dsimp only [Y1t]; rw [show p.1 + 2 * π * (N / lam₂) + x₀ = (p.1 + x₀) + 2 * π * (N / lam₂) by ring]
      exact hY₁_per (p.1 + x₀, p.2)
    have hY2t_per : PerX (N / lam₂) Y2t := fun p => by
      dsimp only [Y2t]; rw [show p.1 + 2 * π * (N / lam₂) + x₀ = (p.1 + x₀) + 2 * π * (N / lam₂) by ring]
      exact hY₂_per (p.1 + x₀, p.2)
    have hvadd : ((x₀, (0 : ℝ)) +ᵥ ((univ : Set ℝ) ×ˢ P.E)) = (univ : Set ℝ) ×ˢ P.E := by
      ext q; simp only [Set.mem_vadd_set, mem_prod, mem_univ, true_and, Prod.exists]
      constructor
      · rintro ⟨a1, a2, ha2, hq⟩; have : a2 = q.2 := by simpa using congrArg Prod.snd hq
        rwa [← this]
      · intro hq2; exact ⟨q.1 - x₀, q.2, hq2, by ext <;> [simp [add_sub_cancel]; simp]⟩
    have htrans_cm : ∀ {f : ℝ × ℝ → ℝ} {B : ℝ}, CmLe P (m + 2) f B →
        CmLe P (m + 2) (fun p => f (p.1 + x₀, p.2)) B := fun {f B} hf => by
      refine ⟨hf.1.comp ((contDiff_fst.add contDiff_const).prodMk contDiff_snd).contDiffOn
        (fun p hp => ⟨trivial, hp.2⟩), fun j hj p hp => ?_⟩
      have hfn : (fun q : ℝ × ℝ => f (q.1 + x₀, q.2)) = fun q => f (q + (x₀, 0)) :=
        funext fun q => by congr 1; apply Prod.ext <;> simp
      rw [hfn, iteratedFDerivWithin_comp_add_right, hvadd]
      exact hf.2 j hj (p + (x₀, 0)) ⟨trivial, by simpa using hp.2⟩
    have hY1t_cm : CmLe P (m + 2) Y1t (S_up * ε_n) := htrans_cm hY₁_cm
    have hY2t_cm : CmLe P (m + 2) Y2t (S_up * ε_n) := htrans_cm hY₂_cm
    have hYtdiff_cm : CmLe P (m + 2) (fun p => Y1t p - Y2t p) (S_up * Δ) := htrans_cm hYdiff_cm
    -- Global strip extensions `Y1e, Y2e` (opaque local variables for fast `isDefEq`):
    obtain ⟨Y1e, hY1e_def⟩ : ∃ f : ℝ × ℝ → ℝ, f = StripExt.stripExtOp P.lo P.hi hP.lo_pos hP.lo_lt_hi (m + 2) Y1t := ⟨_, rfl⟩
    obtain ⟨Y2e, hY2e_def⟩ : ∃ f : ℝ × ℝ → ℝ, f = StripExt.stripExtOp P.lo P.hi hP.lo_pos hP.lo_lt_hi (m + 2) Y2t := ⟨_, rfl⟩
    have hY1e_eq : ∀ q : ℝ × ℝ, q.2 ∈ P.E → Y1e q = Y1t q := fun q hq => by
      rw [hY1e_def]; exact StripExt.stripExtOp_eq_of_mem hP.lo_pos hP.lo_lt_hi (m + 2) Y1t (by rwa [← hE_eq])
    have hY2e_eq : ∀ q : ℝ × ℝ, q.2 ∈ P.E → Y2e q = Y2t q := fun q hq => by
      rw [hY2e_def]; exact StripExt.stripExtOp_eq_of_mem hP.lo_pos hP.lo_lt_hi (m + 2) Y2t (by rwa [← hE_eq])
    have hY1e_props : ContDiff ℝ (m + 2 : ℕ) Y1e ∧ ∀ j ≤ m + 2, ∀ q, ‖iteratedFDeriv ℝ j Y1e q‖ ≤ C_ext * (S_up * ε_n) := by
      rw [hY1e_def]
      exact hExt Y1t (S_up * ε_n) (by positivity) (by rw [← hE_eq]; exact hY1t_cm.1) (by rw [← hE_eq]; exact hY1t_cm.2)
    have hY2e_props : ContDiff ℝ (m + 2 : ℕ) Y2e ∧ ∀ j ≤ m + 2, ∀ q, ‖iteratedFDeriv ℝ j Y2e q‖ ≤ C_ext * (S_up * ε_n) := by
      rw [hY2e_def]
      exact hExt Y2t (S_up * ε_n) (by positivity) (by rw [← hE_eq]; exact hY2t_cm.1) (by rw [← hE_eq]; exact hY2t_cm.2)
    have hYediff_props : ContDiff ℝ (m + 2 : ℕ) (fun q => Y1e q - Y2e q) ∧
        ∀ j ≤ m + 2, ∀ q, ‖iteratedFDeriv ℝ j (fun q => Y1e q - Y2e q) q‖ ≤ C_ext * (S_up * Δ) := by
      have hlin : (fun q => Y1e q - Y2e q) =
          StripExt.stripExtOp P.lo P.hi hP.lo_pos hP.lo_lt_hi (m + 2) (fun q => Y1t q - Y2t q) := by
        ext q
        have hsub : (fun p => Y1t p - Y2t p) = fun p => Y1t p + (-1 : ℝ) * Y2t p := funext fun _ => by ring
        rw [hsub, StripExt.stripExtOp_add, StripExt.stripExtOp_smul, ← hY1e_def, ← hY2e_def]; ring
      rw [hlin]
      exact hExt _ (S_up * Δ) (by positivity) (by rw [← hE_eq]; exact hYtdiff_cm.1) (by rw [← hE_eq]; exact hYtdiff_cm.2)
    -- Define `W₁ := shiftedPerMod M_near b_w c_w 0 (fun p => Y1e (r * p.1, p.2))`, `W₂ := shiftedPerMod M_near b_w c_w 0 Y2e`:
    let W₁ : ℝ × ℝ → ℝ := shiftedPerMod M_near b_w c_w 0 (fun p => Y1e (r * p.1, p.2))
    let W₂ : ℝ × ℝ → ℝ := shiftedPerMod M_near b_w c_w 0 Y2e
    have hY1er_props : ContDiff ℝ (m + 2 : ℕ) (fun p : ℝ × ℝ => Y1e (r * p.1, p.2)) ∧
        ∀ j ≤ m + 2, ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ j (fun q : ℝ × ℝ => Y1e (r * q.1, q.2)) p‖ ≤ S_r2 * (C_ext * (S_up * ε_n)) := by
      refine ⟨hY1e_props.1.comp ((contDiff_const.mul contDiff_fst).prodMk contDiff_snd), fun j hj p => ?_⟩
      let L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := (r • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)
      have hL : ‖L‖ ≤ 2 := ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v => by
        change ‖(r * v.1, v.2)‖ ≤ 2 * ‖v‖
        rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
        refine max_le ?_ ?_
        · rw [abs_mul, abs_of_pos hr_pos]
          exact mul_le_mul (by linarith) (le_max_left _ _) (abs_nonneg _) (by norm_num)
        · have hnn : 0 ≤ max |v.1| |v.2| := le_max_of_le_left (abs_nonneg v.1)
          linarith [le_max_right |v.1| |v.2|]
      rw [show (fun q : ℝ × ℝ => Y1e (r * q.1, q.2)) = Y1e ∘ L from rfl,
        L.iteratedFDeriv_comp_right (hY1e_props.1.of_le (Nat.cast_le.2 hj)) p (by exact_mod_cast le_rfl)]
      calc ‖(iteratedFDeriv ℝ j Y1e (L p)).compContinuousLinearMap fun _ => L‖
          ≤ ‖iteratedFDeriv ℝ j Y1e (L p)‖ * ∏ _l : Fin j, ‖L‖ :=
            ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
        _ ≤ (C_ext * (S_up * ε_n)) * (2 : ℝ) ^ j := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
            exact mul_le_mul (hY1e_props.2 j hj (L p)) (pow_le_pow_left₀ (norm_nonneg _) hL j)
              (pow_nonneg (norm_nonneg _) j) (by positivity)
        _ ≤ S_r2 * (C_ext * (S_up * ε_n)) := by
            rw [mul_comm, hSr2_def]; exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hj) (by positivity)
    have hbw2 : 2 ≤ b_w := by rw [hbw_def]; norm_num
    have hbwc : b_w < c_w := by rw [hbw_def, hcw_def, hc₀_def]; linarith
    have hW₁_props := hShift (s₀ := 0) (B := S_r2 * (C_ext * (S_up * ε_n))) hMnear_pos hbw2 hbwc hcw_lt
      (by positivity) hY1er_props.1 (fun j hj p _ => hY1er_props.2 j hj p)
    have hW₂_props := hShift (s₀ := 0) (B := S_r2 * (C_ext * (S_up * ε_n))) hMnear_pos hbw2 hbwc hcw_lt
      (by positivity) hY2e_props.1 (fun j hj p _ => (hY2e_props.2 j hj p).trans (by
        have h1 : (1 : ℝ) ≤ S_r2 := by rw [hSr2_def]; exact one_le_pow₀ (by norm_num)
        simpa only [one_mul] using mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ C_ext * (S_up * ε_n))))
    have hKwε_le_base : K_w * ε_n ≤ ε_base := by
      have h1 : ε_n ≤ ε_base / (K_w * (C_hm * √M_near + 1)) := by
        rw [hεn_def]; exact (min_le_left _ _).trans (min_le_left _ _)
      have h2 := (le_div_iff₀ (by positivity : 0 < K_w * (C_hm * √M_near + 1))).1 h1
      have h3 : 0 ≤ C_hm * √M_near * (K_w * ε_n) := by positivity
      have h4 : C_hm * √M_near * (K_w * ε_n) + K_w * ε_n = ε_n * (K_w * (C_hm * √M_near + 1)) := by ring
      linarith
    have hKwε_hm_le : C_hm * √M_near * (K_w * ε_n) ≤ ε_mv := by
      have h1 : ε_n ≤ ε_base / (K_w * (C_hm * √M_near + 1)) := by
        rw [hεn_def]; exact (min_le_left _ _).trans (min_le_left _ _)
      have h2 := (le_div_iff₀ (by positivity : 0 < K_w * (C_hm * √M_near + 1))).1 h1
      have h3 : ε_base ≤ ε_mv := by rw [hεb_def]; exact (min_le_left _ _).trans (min_le_left _ _)
      have h4 : C_hm * √M_near * (K_w * ε_n) + K_w * ε_n = ε_n * (K_w * (C_hm * √M_near + 1)) := by ring
      have h5 : 0 ≤ K_w * ε_n := by positivity
      linarith
    have hKwε_mv : K_w * ε_n ≤ ε_mv := hKwε_le_base.trans (by rw [hεb_def]; exact (min_le_left _ _).trans (min_le_left _ _))
    have hKwε_v : K_w * ε_n ≤ ε_v := hKwε_le_base.trans (by rw [hεb_def]; exact (min_le_left _ _).trans (min_le_right _ _))
    have hKwε_lo : K_w * ε_n ≤ P.lo / 2 := hKwε_le_base.trans (by rw [hεb_def]; exact (min_le_right _ _).trans (min_le_left _ _))
    have hKwε_4 : K_w * ε_n ≤ 1 / 4 := hKwε_le_base.trans (by rw [hεb_def]; exact (min_le_right _ _).trans (min_le_right _ _))
    have hW_bd_eq : C_ψ * (S_r2 * (C_ext * (S_up * ε_n))) = K_w * ε_n := by rw [hKw_def]; ring
    have hW₁_bd' : ∀ j ≤ m + 2, ∀ p, ‖iteratedFDeriv ℝ j W₁ p‖ ≤ K_w * ε_n := fun j hj p =>
      (hW₁_props.2.2 j hj p).trans_eq hW_bd_eq
    have hW₂_bd' : ∀ j ≤ m + 2, ∀ p, ‖iteratedFDeriv ℝ j W₂ p‖ ≤ K_w * ε_n := fun j hj p =>
      (hW₂_props.2.2 j hj p).trans_eq hW_bd_eq
    have hW₁_cm : CmLe P (m + 1) W₁ (K_w * ε_n) :=
      cmLe_of_contDiff hP (hW₁_props.1.of_le (Nat.cast_le.2 (by omega))) (fun j hj p _ => hW₁_bd' j (by omega) p)
    have hW₂_cm : CmLe P (m + 1) W₂ (K_w * ε_n) :=
      cmLe_of_contDiff hP (hW₂_props.1.of_le (Nat.cast_le.2 (by omega))) (fun j hj p _ => hW₂_bd' j (by omega) p)
    have hW₁_hm : HmCylJ (2 * π * M_near) P.lo P.hi (m + 1) (m + 1) W₁ (C_hm * √M_near * (K_w * ε_n)) :=
      (hmLe_iff_hmCylJ M_near hP _ _ _).1 (hHmCm hMnear_pos (by positivity) hW₁_props.2.1 hW₁_cm)
    have hW₂_hm : HmCylJ (2 * π * M_near) P.lo P.hi (m + 1) (m + 1) W₂ (C_hm * √M_near * (K_w * ε_n)) :=
      (hmLe_iff_hmCylJ M_near hP _ _ _).1 (hHmCm hMnear_pos (by positivity) hW₂_props.2.1 hW₂_cm)
    -- Bound `W₁ - W₂` in `C^{m+1}` (hence `H^{m+1}(M_near)`):
    have hWdiff_cm : CmLe P (m + 1) (fun p => W₁ p - W₂ p) (C_wdiff * Δ) := by
      have hP1_props : ContDiff ℝ (m + 2 : ℕ) (fun p : ℝ × ℝ => Y1e (r * p.1, p.2) - Y2e (r * p.1, p.2)) ∧
          ∀ j ≤ m + 2, ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ j (fun q : ℝ × ℝ => Y1e (r * q.1, q.2) - Y2e (r * q.1, q.2)) p‖ ≤
            S_r2 * (C_ext * (S_up * Δ)) := by
        refine ⟨hYediff_props.1.comp ((contDiff_const.mul contDiff_fst).prodMk contDiff_snd), fun j hj p => ?_⟩
        let L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := (r • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)
        have hL : ‖L‖ ≤ 2 := ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v => by
          change ‖(r * v.1, v.2)‖ ≤ 2 * ‖v‖
          rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
          refine max_le ?_ ?_
          · rw [abs_mul, abs_of_pos hr_pos]
            exact mul_le_mul (by linarith) (le_max_left _ _) (abs_nonneg _) (by norm_num)
          · have hnn : 0 ≤ max |v.1| |v.2| := le_max_of_le_left (abs_nonneg v.1)
            linarith [le_max_right |v.1| |v.2|]
        rw [show (fun q : ℝ × ℝ => Y1e (r * q.1, q.2) - Y2e (r * q.1, q.2)) = (fun q => Y1e q - Y2e q) ∘ L from rfl,
          L.iteratedFDeriv_comp_right (hYediff_props.1.of_le (Nat.cast_le.2 hj)) p (by exact_mod_cast le_rfl)]
        calc ‖(iteratedFDeriv ℝ j (fun q => Y1e q - Y2e q) (L p)).compContinuousLinearMap fun _ => L‖
            ≤ ‖iteratedFDeriv ℝ j (fun q => Y1e q - Y2e q) (L p)‖ * ∏ _l : Fin j, ‖L‖ :=
              ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
          _ ≤ (C_ext * (S_up * Δ)) * (2 : ℝ) ^ j := by
              rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
              exact mul_le_mul (hYediff_props.2 j hj (L p)) (pow_le_pow_left₀ (norm_nonneg _) hL j)
                (pow_nonneg (norm_nonneg _) j) (by positivity)
          _ ≤ S_r2 * (C_ext * (S_up * Δ)) := by
              rw [mul_comm, hSr2_def]; exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hj) (by positivity)
      have hSh1 := hShift (s₀ := 0) hMnear_pos hbw2 hbwc hcw_lt (by positivity) hP1_props.1
        (fun j hj p _ => hP1_props.2 j hj p)
      have hP2_cd : ContDiff ℝ (m + 1 : ℕ) (fun p : ℝ × ℝ => Y2e (r * p.1, p.2) - Y2e p) :=
        ((hY2e_props.1.comp ((contDiff_const.mul contDiff_fst).prodMk contDiff_snd)).sub hY2e_props.1).of_le
          (Nat.cast_le.2 (by omega))
      have hSh2 := hShift1 (s₀ := 0) hMnear_pos hbw2 hbwc hcw_lt
        (B := C_d1 * (c_w + 2) * (lam_lo⁻¹ * Δ) * (C_ext * (S_up * ε_n))) (by positivity) hP2_cd
        (fun j hj p hp => by
          have hp_abs : |p.1| ≤ c_w + 1 := abs_le.2 ⟨by linarith [hp.1, hbw_def, hcw_def, hc₀_def], by linarith [hp.2]⟩
          have hd1 := hDil1 (R := c_w + 1) (c := r) (B := C_ext * (S_up * ε_n))
            (by rw [hcw_def, hc₀_def]; linarith) (by linarith) (by linarith) (by positivity)
            hY2e_props.1 hY2e_props.2 j hj p hp_abs
          refine hd1.trans ?_
          rw [show c_w + 1 + 1 = c_w + 2 by ring]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr_sub (by positivity)) (by positivity))
      have hcm1 : CmLe P (m + 1) (shiftedPerMod M_near b_w c_w 0 (fun p => Y1e (r * p.1, p.2) - Y2e (r * p.1, p.2)))
          (C_ψ * (S_r2 * (C_ext * (S_up * Δ)))) :=
        cmLe_of_contDiff hP (hSh1.1.of_le (Nat.cast_le.2 (by omega))) (fun j hj p _ => hSh1.2.2 j (by omega) p)
      have hcm2 : CmLe P (m + 1) (shiftedPerMod M_near b_w c_w 0 (fun p => Y2e (r * p.1, p.2) - Y2e p))
          (C_ψ1 * (C_d1 * (c_w + 2) * (lam_lo⁻¹ * Δ) * (C_ext * (S_up * ε_n)))) :=
        cmLe_of_contDiff hP hSh2.1 (fun j hj p _ => hSh2.2.2 j hj p)
      have hsum_eq : ∀ p : ℝ × ℝ, p.2 ∈ P.E →
          shiftedPerMod M_near b_w c_w 0 (fun q => Y1e (r * q.1, q.2) - Y2e (r * q.1, q.2)) p +
          shiftedPerMod M_near b_w c_w 0 (fun q => Y2e (r * q.1, q.2) - Y2e q) p = W₁ p - W₂ p := fun p _ => by
        dsimp only [W₁, W₂, shiftedPerMod, perMod]; ring
      refine cmLe_mono_C (by rw [hCwdiff_def]; ring_nf; rfl)
        (cmLe_congr hP (fun p hp => hsum_eq p hp.2) (cmLe_add hP hcm1 hcm2))
    have hWdiff_hm : HmCylJ (2 * π * M_near) P.lo P.hi (m + 1) (m + 1) (fun p => W₁ p - W₂ p)
        (C_hm * √M_near * (C_wdiff * Δ)) :=
      (hmLe_iff_hmCylJ M_near hP _ _ _).1
        (hHmCm hMnear_pos (by positivity) (fun p => by dsimp only [W₁, W₂]; rw [hW₁_props.2.1 p, hW₂_props.2.1 p]) hWdiff_cm)
    -- Apply `MultiVel.velCut_diff_and_quad_diff_Hm` at `k = m + 1` with `Z = 0`, `f = W₁`, `g = W₂`:
    have h0_bd : ∀ l ≤ (m + 1) + 2, ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ l (fun _ : ℝ × ℝ => (0 : ℝ)) p‖ ≤ 0 := fun l _ p => by
      rcases Nat.eq_zero_or_pos l with rfl | hpos
      · simp
      · rw [congrFun (iteratedFDeriv_const_of_ne hpos.ne' (0 : ℝ)) p, Pi.zero_apply, norm_zero]
    have hMV_res := hMV M_near d_fixed hMnear_ge1 hd_4 (fun _ => 0) W₁ W₂
      0 (K_w * ε_n) (C_hm * √M_near * (K_w * ε_n)) (C_hm * √M_near * (C_wdiff * Δ))
      le_rfl hεmv_pos.le (by positivity) hKwε_mv (by positivity) hKwε_hm_le (by positivity)
      contDiff_const (fun _ _ => rfl) h0_bd
      (hW₁_props.1.of_le (Nat.cast_le.2 (by omega))) (fun x y => hW₁_props.2.1 (x, y))
      (fun l hl p => hW₁_bd' l (by omega) p) hW₁_hm
      (hW₂_props.1.of_le (Nat.cast_le.2 (by omega))) (fun x y => hW₂_props.2.1 (x, y))
      (fun l hl p => hW₂_bd' l (by omega) p) hW₂_hm
      hWdiff_hm
    -- Smoothness of `vel1Cut`/`vel2Cut` for `W₁`, `W₂` (from `SmoothVel.velCut_contDiff_and_bound`):
    have hV1_sm := hVel d_fixed hd_4 W₁ (K_w * ε_n) (by positivity) hKwε_v hW₁_props.1 hW₁_bd'
    have hV2_sm := hVel d_fixed hd_4 W₂ (K_w * ε_n) (by positivity) hKwε_v hW₂_props.1 hW₂_bd'
    -- Use `CylSobolev.contDiffOn_and_CmLe_of_Hm` at `m + 1` to get `CmLe P (m - 1)` for `velCut W₁ - velCut W₂`!
    have hV12_cm : ∀ (v1 v2 : ℝ × ℝ → ℝ),
        ContDiff ℝ (m + 1 : ℕ) v1 → ContDiff ℝ (m + 1 : ℕ) v2 →
        (∀ x y, v1 (x + 2 * π * M_near, y) = v1 (x, y)) →
        (∀ x y, v2 (x + 2 * π * M_near, y) = v2 (x, y)) →
        HmCylJ (2 * π * M_near) P.lo P.hi (m + 1) (m + 1) (fun p => v1 p - v2 p)
          (C_mv * (C_hm * √M_near * (C_wdiff * Δ))) →
        CmLe P (m - 1) (fun p => v1 p - v2 p) (C_sob * (C_mv * (C_hm * √M_near * (C_wdiff * Δ)))) := by
      intro v1 v2 hv1 hv2 hp1 hp2 hhm
      have hA_nn : 0 ≤ C_mv * (C_hm * √M_near * (C_wdiff * Δ)) := by positivity
      have hP_ge : 2 * π * 1 ≤ 2 * π * M_near := mul_le_mul_of_nonneg_left hMnear_ge1 (by positivity)
      rw [HmCylJ_iff_exists_weakDeriv (by positivity) hP.lo_pos hP.lo_lt_hi (m + 1) (m + 1) hA_nn] at hhm
      obtain ⟨hint, g, hg_mem, hg_weak, hsum⟩ := hhm
      have hsob := hSob (2 * π * M_near) hP_ge (fun p => v1 p - v2 p) _ hA_nn
        (fun x y => by rw [hp1 x y, hp2 x y]) (hv1.sub hv2).continuous.continuousOn hint g
        (fun l hl j hj => hg_mem l hl j (le_min (by omega) hj))
        (fun l hl j hj => hg_weak l hl j (le_min (by omega) hj))
        (by
          refine le_trans ?_ hsum
          refine Finset.sum_le_sum fun l hl => ?_
          have hle_m : m + 1 - l ≤ min (m + 1) (m + 1 - l) := le_min (Nat.sub_le _ _) le_rfl
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ hle_m))
            (fun _ _ _ => integral_nonneg fun _ => sq_nonneg _))
      have hm_eq : m + 1 - 2 = m - 1 := by omega
      unfold cylE at hsob
      rw [hm_eq, ← hE_eq] at hsob
      exact ⟨hsob.1, hsob.2.1⟩
    -- Periodicity of `vel1Cut`/`vel2Cut` on `W₁, W₂` (via `graphVel_cut_sub_zero_eq_velCut` + `graphVel_perX`!):
    have hW1_ok := graphOK_of_cmLe_small' hP (by omega) (by positivity) hKwε_lo (by linarith) hW₁_cm
    have hW2_ok := graphOK_of_cmLe_small' hP (by omega) (by positivity) hKwε_lo (by linarith) hW₂_cm
    have hW1_vcut : ∀ p : ℝ × ℝ, p.2 ∈ P.E →
        graphVel ϱ (some d_fixed) P 1 W₁ p - graphVel ϱ (some d_fixed) P 1 (fun _ => 0) p =
        (vel1Cut ϱ d_fixed P.hi P.p W₁ p, vel2Cut ϱ d_fixed P.hi P.p W₁ p) := fun p hp =>
      graphVel_cut_sub_zero_eq_velCut ϱ hP hMnear_pos hd_4 hW₁_props.2.1 (cmLe_mono_order (by omega) hW₁_cm)
        hW1_ok (by positivity) hKwε_4 (hW₁_props.1.of_le (Nat.cast_le.2 (by omega)))
        (fun l hl => hW₁_bd' l (by omega)) (fun _ _ => rfl) hp
    have hW2_vcut : ∀ p : ℝ × ℝ, p.2 ∈ P.E →
        graphVel ϱ (some d_fixed) P 1 W₂ p - graphVel ϱ (some d_fixed) P 1 (fun _ => 0) p =
        (vel1Cut ϱ d_fixed P.hi P.p W₂ p, vel2Cut ϱ d_fixed P.hi P.p W₂ p) := fun p hp =>
      graphVel_cut_sub_zero_eq_velCut ϱ hP hMnear_pos hd_4 hW₂_props.2.1 (cmLe_mono_order (by omega) hW₂_cm)
        hW2_ok (by positivity) hKwε_4 (hW₂_props.1.of_le (Nat.cast_le.2 (by omega)))
        (fun l hl => hW₂_bd' l (by omega)) (fun _ _ => rfl) hp
    have hpW1 := velCut_perX_of_perX ϱ (P := P) (d := d_fixed) hW₁_props.2.1
    have hpW2 := velCut_perX_of_perX ϱ (P := P) (d := d_fixed) hW₂_props.2.1
    have hVdiff_cm1 := hV12_cm (vel1Cut ϱ d_fixed P.hi P.p W₁) (vel1Cut ϱ d_fixed P.hi P.p W₂)
      hV1_sm.1.1 hV2_sm.1.1 hpW1.1 hpW2.1 (by simpa only [zero_add] using hMV_res.1)
    have hVdiff_cm2 := hV12_cm (vel2Cut ϱ d_fixed P.hi P.p W₁) (vel2Cut ϱ d_fixed P.hi P.p W₂)
      hV1_sm.2.1 hV2_sm.2.1 hpW1.2 hpW2.2 (by simpa only [zero_add] using hMV_res.2.1)
    -- Local exact equality of `G(p + (x₀, 0))` with `(velCut W₁ (p.1/r, p.2) - velCut W₂ (p.1/r, p.2)) + (velCut W₂ (p.1/r, p.2) - velCut W₂ p)`
    -- on the open-in-strip neighborhood `p ∈ Ioo (c₀ - 1) (c₀ + 1) ×ˢ P.E` of `(c₀, a.2)`!
    have hloc_eq : ∀ p : ℝ × ℝ, p.1 ∈ Ioo (c₀ - 1) (c₀ + 1) → p.2 ∈ P.E →
        G (p.1 + x₀, p.2) =
        ((vel1Cut ϱ d_fixed P.hi P.p W₁ (p.1 / r, p.2) - vel1Cut ϱ d_fixed P.hi P.p W₂ (p.1 / r, p.2)) +
         (vel1Cut ϱ d_fixed P.hi P.p W₂ (p.1 / r, p.2) - vel1Cut ϱ d_fixed P.hi P.p W₂ p),
         (vel2Cut ϱ d_fixed P.hi P.p W₁ (p.1 / r, p.2) - vel2Cut ϱ d_fixed P.hi P.p W₂ (p.1 / r, p.2)) +
         (vel2Cut ϱ d_fixed P.hi P.p W₂ (p.1 / r, p.2) - vel2Cut ϱ d_fixed P.hi P.p W₂ p)) := by
      intro p hp1 hp2
      have hG_tr : G (p.1 + x₀, p.2) =
          graphVel ϱ (some d_fixed) P r Y1t p - graphVel ϱ (some d_fixed) P 1 Y2t p := by
        dsimp only [G, Y1t, Y2t]
        rw [graphVel_translateX ϱ (some d_fixed) P hr_pos.ne' Y₁ x₀ p,
            graphVel_translateX ϱ (some d_fixed) P one_ne_zero Y₂ x₀ p]
      have hY1t_ok := graphOK_of_cmLe_small' hP (by omega) (by positivity) hSε_lo (by linarith) hY1t_cm
      have hY2t_ok := graphOK_of_cmLe_small' hP (by omega) (by positivity) hSε_lo (by linarith) hY2t_cm
      have hloc1 := graphVel_cut_local_eq ϱ hP hN' hMnear_pos hd_pos hr_pos
        hY1t_per (cmLe_mono_order (by omega) hY1t_cm) hY1t_ok
        hW₁_props.2.1 (cmLe_mono_order (by omega) hW₁_cm) hW1_ok hp2 (fun x' hx' y' hy' => by
          have hpr_lo : (c₀ - 1) / (5 / 4) ≤ p.1 / r :=
            div_le_div₀ (by rw [hc₀_def] at hp1; linarith [hp1.1]) hp1.1.le hr_pos hr_hi
          have hpr_hi : p.1 / r ≤ (c₀ + 1) / (3 / 4) :=
            div_le_div₀ (by rw [hc₀_def]; linarith) hp1.2.le (by norm_num) hr_lo
          have hx'_in : x' + 0 ∈ Icc b_w c_w := by
            rw [add_zero]
            have h1 := (abs_le.1 hx').1
            have h2 := (abs_le.1 hx').2
            refine ⟨?_, ?_⟩
            · rw [hbw_def]; rw [hc₀_def] at hpr_lo; linarith
            · rw [hcw_def]; rw [hc₀_def] at hpr_hi ⊢; linarith
          change shiftedPerMod M_near b_w c_w 0 (fun p => Y1e (r * p.1, p.2)) (x', y') = _
          rw [shiftedPerMod_eq_of_mem hMnear_pos (by rw [hbw_def]; norm_num) hcw_lt _ hx'_in]
          exact hY1e_eq (r * x', y') hy')
      have hloc2 := graphVel_cut_local_eq ϱ hP hN' hMnear_pos hd_pos one_pos
        hY2t_per (cmLe_mono_order (by omega) hY2t_cm) hY2t_ok
        hW₂_props.2.1 (cmLe_mono_order (by omega) hW₂_cm) hW2_ok hp2 (fun x' hx' y' hy' => by
          rw [div_one] at hx'; rw [one_mul]
          have hx'_in : x' + 0 ∈ Icc b_w c_w := by
            rw [add_zero]
            have h1 := (abs_le.1 hx').1
            have h2 := (abs_le.1 hx').2
            refine ⟨?_, ?_⟩
            · rw [hbw_def]; rw [hc₀_def] at hp1; linarith [hp1.1]
            · rw [hcw_def]; rw [hc₀_def] at hp1 ⊢; linarith [hp1.2]
          change shiftedPerMod M_near b_w c_w 0 Y2e (x', y') = _
          rw [shiftedPerMod_eq_of_mem hMnear_pos (by rw [hbw_def]; norm_num) hcw_lt _ hx'_in]
          exact hY2e_eq (x', y') hy')
      rw [hG_tr, hloc1, hloc2, div_one]
      have h0_eq : graphVel ϱ (some d_fixed) P 1 (fun _ => 0) (p.1 / r, p.2) =
          graphVel ϱ (some d_fixed) P 1 (fun _ => 0) p := by
        rw [graphVel_zero_indep ϱ (some d_fixed) hP one_pos (p.1 / r) p.2,
            graphVel_zero_indep ϱ (some d_fixed) hP one_pos p.1 p.2]
      have hv1 := hW1_vcut (p.1 / r, p.2) hp2
      have hv2 := hW2_vcut p hp2
      have hsub_eq : graphVel ϱ (some d_fixed) P 1 W₁ (p.1 / r, p.2) - graphVel ϱ (some d_fixed) P 1 W₂ p =
          (graphVel ϱ (some d_fixed) P 1 W₁ (p.1 / r, p.2) - graphVel ϱ (some d_fixed) P 1 (fun _ => 0) (p.1 / r, p.2)) -
          (graphVel ϱ (some d_fixed) P 1 W₂ p - graphVel ϱ (some d_fixed) P 1 (fun _ => 0) p) := by
        rw [h0_eq]; ext <;> simp only [Prod.fst_sub, Prod.snd_sub] <;> ring
      rw [hsub_eq, hv1, hv2]
      ext <;> simp only [Prod.fst_sub, Prod.snd_sub] <;> ring
    -- Transfer `iteratedFDerivWithin` at `a` to `(c₀, a.2)` and bound both components!
    exact ⟨graphVel_near_comp_bd hP m hm hc₀_pos hlam_lo hr_pos hrinv_lo hrinv_hi hrinv_sub
        hCsob_pos hCmv_pos hChm_pos hMnear_pos hCwdiff_pos hCd2_pos hCV2_pos hΔ hCloc_def hDil2 hi ha rfl
        (fun p hp1 hp2 => congrArg Prod.fst (hloc_eq p hp1 hp2)) hVdiff_cm1 hV2_sm.1.1
        (fun j hj p => (hV2_sm.1.2 j hj p).trans_eq (by rw [hCV2_def]; ring)),
      graphVel_near_comp_bd hP m hm hc₀_pos hlam_lo hr_pos hrinv_lo hrinv_hi hrinv_sub
        hCsob_pos hCmv_pos hChm_pos hMnear_pos hCwdiff_pos hCd2_pos hCV2_pos hΔ hCloc_def hDil2 hi ha rfl
        (fun p hp1 hp2 => congrArg Prod.snd (hloc_eq p hp1 hp2)) hVdiff_cm2 hV2_sm.2.1
        (fun j hj p => (hV2_sm.2.2 j hj p).trans_eq (by rw [hCV2_def]; ring))⟩
  -- Assemble `CmLe2 P (m - 1) G (C_loc * Δ)` and rescale back by `lam₂⁻¹`:
  have hG_cm : CmLe2 P (m - 1) G (C_loc * Δ) :=
    ⟨⟨hG_cd.1, fun i hi a ha => (hG_bd i hi a ha).1⟩,
     ⟨hG_cd.2, fun i hi a ha => (hG_bd i hi a ha).2⟩⟩
  have hsc_back := cmLe2_scaleX hP (c := lam₂⁻¹) hG_cm
  have heq_back : ∀ q : ℝ × ℝ, q.2 ∈ P.E →
      G (lam₂⁻¹ * q.1, q.2) =
        graphVel ϱ (some d_fixed) P lam₁ Z₁ q - graphVel ϱ (some d_fixed) P lam₂ Z₂ q := fun q _ => by
    dsimp only [G]
    have hdiv : lam₂⁻¹ * q.1 = q.1 / lam₂ := by ring
    rw [hdiv]
    have h1 := graphVel_scaleX ϱ (some d_fixed) P hlam₁.ne' Z₁ q
    have h1' := graphVel_scaleX ϱ (some d_fixed) P hr_pos.ne' Y₁ (q.1 / lam₂, q.2)
    have hY1r : (fun p : ℝ × ℝ => Y₁ (r * p.1, p.2)) = fun p => Z₁ (lam₁ * p.1, p.2) := by
      ext p; dsimp only [Y₁, r]; congr 1; ext <;> [field_simp [hlam₂.ne']; rfl]
    have harg : (q.1 / lam₂) / r = q.1 / lam₁ := by dsimp only [r]; field_simp [hlam₁.ne', hlam₂.ne']
    rw [h1', hY1r, harg, ← h1]
    have h2 := graphVel_scaleX ϱ (some d_fixed) P hlam₂.ne' Z₂ q
    dsimp only [Y₂]; rw [← h2]
  refine cmLe2_mono_C ?_ (cmLe2_congr hP heq_back hsc_back)
  have hinv_le : (max 1 |lam₂⁻¹|) ^ (m - 1) ≤ S_dn := by
    rw [hSdn_def, abs_of_pos (inv_pos.2 hlam₂)]
    exact pow_le_pow_left₀ (by positivity) (max_le_max_left 1 (inv_anti₀ hlam_lo hlam₂_lo)) (m - 1)
  calc (max 1 |lam₂⁻¹|) ^ (m - 1) * (C_loc * Δ)
      ≤ S_dn * (C_loc * Δ) := mul_le_mul_of_nonneg_right hinv_le (by positivity)
    _ = C_n * Δ := by rw [hCn_def]; ring

/-- **Master `CmLe2 P (m - 1)` Continuity of `graphVel` (`7 ≤ m`):**
On any strip profile `P`, for small `C^{m+2}` periodic graphs `Z₁, Z₂` (`CmLe P (m + 2) Z_i ε_in`)
and `lam₁, lam₂ ∈ [lam_lo, lam_hi]`, `graphVel ϱ k P lam Z` is uniformly continuous into `CmLe2 P (m - 1)`.
Crucially, `ε_in` and `d_min` are **independent of the period `N ≥ N₀` and `k`**! -/
theorem graphVel_cont_Cm (ϱ : GevreyBump) {P : Profile} (hP : P.IsStrip)
    (m : ℕ) (hm : 7 ≤ m) {N₀ lam_lo lam_hi : ℝ}
    (hN₀ : 0 < N₀) (hlam_lo : 0 < lam_lo) (hlam_hi : lam_lo ≤ lam_hi) :
    ∃ ε_in d_min : ℝ, 0 < ε_in ∧ 0 < d_min ∧
      ∀ {N : ℝ} {k : Option ℝ}, N₀ ≤ N → KindOK d_min k →
        ∀ ε > 0, ∃ Δ > 0,
          ∀ {lam₁ lam₂ : ℝ} {Z₁ Z₂ : ℝ × ℝ → ℝ},
            lam_lo ≤ lam₁ → lam₁ ≤ lam_hi → lam_lo ≤ lam₂ → lam₂ ≤ lam_hi →
            PerX N Z₁ → PerX N Z₂ →
            CmLe P (m + 2) Z₁ ε_in → CmLe P (m + 2) Z₂ ε_in →
            CmLe P (m + 2) (fun q => Z₁ q - Z₂ q) Δ → |lam₁ - lam₂| ≤ Δ →
            CmLe2 P (m - 1) (fun q => graphVel ϱ k P lam₁ Z₁ q - graphVel ϱ k P lam₂ Z₂ q) ε := by
  obtain ⟨C_t, ε_t, d_t, hCt_pos, hεt_pos, hdt_pos, hTail⟩ :=
    graphVel_tail_diff_CmLe2 ϱ hP m hm hN₀ hlam_lo hlam_hi
  obtain ⟨d_fixed, hdfix_def⟩ : ∃ x : ℝ, x = max d_t (max (4 * (P.hi + 2) + 2) 12) := ⟨_, rfl⟩
  have hdfix_pos : 0 < d_fixed := by
    rw [hdfix_def]; exact lt_of_lt_of_le (by norm_num) ((le_max_right _ _).trans (le_max_right _ _))
  have hdfix_4 : 4 * (P.hi + 2) + 2 ≤ d_fixed := by
    rw [hdfix_def]; exact (le_max_left _ _).trans (le_max_right _ _)
  have hdfix_dt : d_t ≤ d_fixed := by rw [hdfix_def]; exact le_max_left _ _
  obtain ⟨C_n, ε_n, hCn_pos, hεn_pos, hNear⟩ :=
    graphVel_near_diff_CmLe2 ϱ hP m hm hdfix_4 hlam_lo hlam_hi
  obtain ⟨ε_in, hεin_def⟩ : ∃ x : ℝ, x = min (min ε_t ε_n) (min (P.lo / 2) (1 / 2)) := ⟨_, rfl⟩
  have hεin_pos : 0 < ε_in := by
    rw [hεin_def]; exact lt_min (lt_min hεt_pos hεn_pos) (lt_min (by linarith [hP.lo_pos]) (by norm_num))
  refine ⟨ε_in, d_fixed, hεin_pos, hdfix_pos, ?_⟩
  intro N k hN hk ε hε
  have hN_pos : 0 < N := lt_of_lt_of_le hN₀ hN
  -- Choose `d₀ ≥ d_fixed` large enough so `C_t / d₀ ≤ ε / 3`:
  obtain ⟨d₀, hd₀_def⟩ : ∃ x : ℝ, x = max d_fixed (3 * C_t / ε) := ⟨_, rfl⟩
  have hd₀_fix : d_fixed ≤ d₀ := by rw [hd₀_def]; exact le_max_left _ _
  have hd₀_pos : 0 < d₀ := lt_of_lt_of_le hdfix_pos hd₀_fix
  -- Effective cutoff `d_eff ∈ [d_fixed, d₀]` (opaque local variable for fast `isDefEq`!):
  obtain ⟨d_eff, hdeff_def⟩ : ∃ x : ℝ, x = Option.elim k d₀ (fun d => min d d₀) := ⟨_, rfl⟩
  have hdeff_lo : d_fixed ≤ d_eff := by
    rw [hdeff_def]
    cases k with
    | none => exact hd₀_fix
    | some d => exact le_min hk hd₀_fix
  -- Obtain mid-range Lipschitz constant `C_mid` for `[d_fixed, d_eff]`:
  obtain ⟨C_mid, hCmid_pos, hMid⟩ :=
    graphVel_mid_diff_CmLe ϱ hP hdfix_pos hdeff_lo hlam_lo hlam_hi hεin_pos.le (m - 1)
  -- Choose `Δ > 0` small enough for BOTH mid and near pieces:
  obtain ⟨Δ, hΔ_def⟩ : ∃ x : ℝ, x = min (min (ε / (3 * C_mid)) (ε / (3 * C_n))) (lam_lo / 4) := ⟨_, rfl⟩
  have hΔ_pos : 0 < Δ := by
    rw [hΔ_def]; exact lt_min (lt_min (div_pos hε (by positivity)) (div_pos hε (by positivity))) (by positivity)
  refine ⟨Δ, hΔ_pos, fun {lam₁ lam₂ Z₁ Z₂} hlam₁_lo hlam₁_hi hlam₂_lo hlam₂_hi
      hZ₁_per hZ₂_per hZ₁_cm hZ₂_cm hdiff_cm hlam_diff => ?_⟩
  have hε_t : ε_in ≤ ε_t := by rw [hεin_def]; exact (min_le_left _ _).trans (min_le_left _ _)
  have hε_n : ε_in ≤ ε_n := by rw [hεin_def]; exact (min_le_left _ _).trans (min_le_right _ _)
  have hε_lo : ε_in ≤ P.lo / 2 := by rw [hεin_def]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hε_half : ε_in ≤ 1 / 2 := by rw [hεin_def]; exact (min_le_right _ _).trans (min_le_right _ _)
  -- (A) Tail `k - some d_eff`:
  have hk_dt : KindOK d_t k := by
    cases k with
    | none => trivial
    | some d => exact hdfix_dt.trans hk
  have hA_raw0 := hTail hN (hdfix_dt.trans hd₀_fix) hk_dt hlam₁_lo hlam₁_hi hlam₂_lo hlam₂_hi
    hZ₁_per hZ₂_per (cmLe_mono_C hε_t hZ₁_cm) (cmLe_mono_C hε_t hZ₂_cm)
  dsimp only at hA_raw0
  rw [← hdeff_def] at hA_raw0
  have hA : CmLe2 P (m - 1) (fun q =>
      (graphVel ϱ k P lam₁ Z₁ q - graphVel ϱ (some d_eff) P lam₁ Z₁ q) -
      (graphVel ϱ k P lam₂ Z₂ q - graphVel ϱ (some d_eff) P lam₂ Z₂ q)) (ε / 3) := by
    refine cmLe2_mono_C ?_ (cmLe2_mono_order (m₁ := m - 1) (m₂ := m + 1) (by omega) hA_raw0)
    have h1 : 3 * C_t / ε ≤ d₀ := by rw [hd₀_def]; exact le_max_right _ _
    have h2 : 3 * C_t ≤ d₀ * ε := (div_le_iff₀ hε).1 h1
    rw [div_le_div_iff₀ hd₀_pos (by norm_num)]; linarith
  -- (B) Smooth Mid `some d_eff - some d_fixed`:
  have hZ₁_ok := graphOK_of_cmLe_small' hP (by omega) hεin_pos.le hε_lo hε_half hZ₁_cm
  have hZ₂_ok := graphOK_of_cmLe_small' hP (by omega) hεin_pos.le hε_lo hε_half hZ₂_cm
  have hB_raw := hMid hN_pos hlam₁_lo hlam₁_hi hlam₂_lo hlam₂_hi hΔ_pos.le
    hZ₁_per hZ₂_per hZ₁_ok hZ₂_ok
    (cmLe_mono_order (by omega) hZ₁_cm) (cmLe_mono_order (by omega) hZ₂_cm)
    (cmLe_mono_order (by omega) hdiff_cm) hlam_diff
  have hB : CmLe2 P (m - 1) (fun q =>
      (graphVel ϱ (some d_eff) P lam₁ Z₁ q - graphVel ϱ (some d_fixed) P lam₁ Z₁ q) -
      (graphVel ϱ (some d_eff) P lam₂ Z₂ q - graphVel ϱ (some d_fixed) P lam₂ Z₂ q)) (ε / 3) := by
    refine cmLe2_mono_C ?_ hB_raw
    have h1 : Δ ≤ ε / (3 * C_mid) := by rw [hΔ_def]; exact (min_le_left _ _).trans (min_le_left _ _)
    have h2 : Δ * (3 * C_mid) ≤ ε := (le_div_iff₀ (by positivity)).1 h1
    linarith
  -- (C) Local Near `some d_fixed`:
  have hΔ_lo : Δ ≤ lam_lo / 4 := by rw [hΔ_def]; exact min_le_right _ _
  have hC_raw := hNear hN_pos hlam₁_lo hlam₁_hi hlam₂_lo hlam₂_hi hΔ_pos.le hlam_diff hΔ_lo
    hZ₁_per hZ₂_per (cmLe_mono_C hε_n hZ₁_cm) (cmLe_mono_C hε_n hZ₂_cm) hdiff_cm
  have hC : CmLe2 P (m - 1) (fun q =>
      graphVel ϱ (some d_fixed) P lam₁ Z₁ q - graphVel ϱ (some d_fixed) P lam₂ Z₂ q) (ε / 3) := by
    refine cmLe2_mono_C ?_ hC_raw
    have h1 : Δ ≤ ε / (3 * C_n) := by rw [hΔ_def]; exact (min_le_left _ _).trans (min_le_right _ _)
    have h2 : Δ * (3 * C_n) ≤ ε := (le_div_iff₀ (by positivity)).1 h1
    linarith
  -- Combine `(A) + (B) + (C) = ε`:
  have hsum := cmLe2_add hP (cmLe2_add hP hA hB) hC
  refine cmLe2_mono_C (by linarith) (cmLe2_congr hP (fun q _ => ?_) hsum)
  ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub] <;> ring

end SQG.NonlinClose

