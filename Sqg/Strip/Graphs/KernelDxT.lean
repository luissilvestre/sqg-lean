import Sqg.Strip.Graphs.MultiVel
import Sqg.Strip.Graphs.TailDxT

/-!
# Singular-Integral `∂_x (T_Z - T_0) q` Estimates (`SQG.kernel_tbound`, `SQG.kernel_tbound_horizontal`)

Proves the `H^{m, J}` (`ZeroExt`) and horizontal `H^{i, 0}` (`0 ≤ i ≤ m`, no boundary condition)
estimates for `∂_x (T_Z - T_0) q` (`sqg.tex` Lemma `l:kernel`, `(e:tbound)`), uniformly in the
period `N ≥ N₀ > 0` and cutoff `d ≥ d₀` (and transferring to the full operator `k = none`).
-/

open MeasureTheory Set Filter Topology Real
open scoped ContDiff ENNReal

noncomputable section

namespace SQG.KernelDxT

open SQG.NearPot SQG.Legendre SQG.OddSI SQG.TailDxT SQG.CylWeak SQG.CylSobolev SQG.CylAlgebra SQG.MultiVel

/-! ### Section 1: Pure Odd CZ `L²(cyl)` Bound with `t` Lipschitz Factors -/

private lemma ae_rad_ne (r : ℝ) : ∀ᵐ z : ℝ × ℝ ∂volume, rad z ≠ r := by
  have hzero : volume {z : ℝ × ℝ | rad z = r} = 0 := by
    by_cases hr : r < 0
    · have hempty : {z : ℝ × ℝ | rad z = r} = ∅ := by
        ext z; simp only [Set.mem_ofPred_eq, mem_empty_iff_false, iff_false]
        linarith [rad_nonneg z]
      rw [hempty, measure_empty]
    · push Not at hr
      have hsub : {z : ℝ × ℝ | rad z = r} ⊆ {z : ℝ × ℝ | z.2 = √(r ^ 2 - z.1 ^ 2)} ∪
          {z : ℝ × ℝ | z.2 = -√(r ^ 2 - z.1 ^ 2)} := by
        intro z hz
        simp only [Set.mem_ofPred_eq, Set.mem_union] at hz ⊢
        have hsq : z.1 ^ 2 + z.2 ^ 2 = r ^ 2 := by
          have h1 : rad z ^ 2 = r ^ 2 := congrArg (· ^ 2) hz
          dsimp only [rad] at h1
          rwa [Real.sq_sqrt (by positivity)] at h1
        have hz2sq : z.2 ^ 2 = r ^ 2 - z.1 ^ 2 := by linarith
        have habs : |z.2| = √(r ^ 2 - z.1 ^ 2) := by
          rw [← hz2sq, Real.sqrt_sq_eq_abs]
        rcases le_total 0 z.2 with h | h
        · left; rwa [abs_of_nonneg h] at habs
        · right; rw [abs_of_nonpos h] at habs; linarith
      have hmeas_graph : ∀ f : ℝ → ℝ, Measurable f → volume {z : ℝ × ℝ | z.2 = f z.1} = 0 := by
        intro f hf
        have hms : MeasurableSet {z : ℝ × ℝ | z.2 = f z.1} :=
          measurableSet_eq_fun measurable_snd (hf.comp measurable_fst)
        rw [Measure.volume_eq_prod, Measure.prod_apply hms]
        have hsec : ∀ x : ℝ, volume (Prod.mk x ⁻¹' {z : ℝ × ℝ | z.2 = f z.1}) = 0 := fun x => by
          have : Prod.mk x ⁻¹' {z : ℝ × ℝ | z.2 = f z.1} = {f x} := by ext y; simp
          rw [this, measure_singleton]
        simp_rw [hsec]; simp
      have hf1 : Measurable (fun x : ℝ => √(r ^ 2 - x ^ 2)) :=
        (Real.continuous_sqrt.comp (continuous_const.sub (continuous_id.pow 2))).measurable
      exact measure_mono_null hsub (measure_union_null (hmeas_graph _ hf1) (hmeas_graph _ hf1.neg))
  exact mem_ae_iff.2 (by simpa [Set.compl_ofPred] using hzero)

/-- Elementary `L²(μ)` triangle inequality for a pair of functions `f + g`. -/
private lemma integral_sq_add_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hf_m : AEStronglyMeasurable f μ) (hg_m : AEStronglyMeasurable g μ)
    (hf_sq : Integrable (fun a => f a ^ 2) μ) (hg_sq : Integrable (fun a => g a ^ 2) μ)
    (hf_le : ∫ a, f a ^ 2 ∂μ ≤ A ^ 2) (hg_le : ∫ a, g a ^ 2 ∂μ ≤ B ^ 2) :
    Integrable (fun a => (f a + g a) ^ 2) μ ∧
    ∫ a, (f a + g a) ^ 2 ∂μ ≤ (A + B) ^ 2 := by
  have hfg_int : Integrable (fun a => f a * g a) μ := by
    have hdom : Integrable (fun a => (1 / 2 : ℝ) * (f a ^ 2 + g a ^ 2)) μ := (hf_sq.add hg_sq).const_mul (1 / 2 : ℝ)
    refine hdom.mono' (hf_m.mul hg_m) (Eventually.of_forall fun a => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    nlinarith [sq_nonneg (|f a| - |g a|), sq_abs (f a), sq_abs (g a)]
  have h12 : Integrable (fun a => f a ^ 2 + 2 * (f a * g a)) μ := hf_sq.add (hfg_int.const_mul 2)
  have hadd_sq : Integrable (fun a => (f a + g a) ^ 2) μ := by
    have heq : (fun a => (f a + g a) ^ 2) = fun a => (f a ^ 2 + 2 * (f a * g a)) + g a ^ 2 := by ext a; ring
    rw [heq]; exact h12.add hg_sq
  refine ⟨hadd_sq, ?_⟩
  have hcs : ∫ a, f a * g a ∂μ ≤ A * B := by
    by_cases hA0 : A = 0
    · subst hA0
      have hf0 : ∫ a, f a ^ 2 ∂μ = 0 := le_antisymm (by simpa using hf_le) (integral_nonneg fun _ => sq_nonneg _)
      have hae0 : ∀ᵐ a ∂μ, f a = 0 := by
        have h1 := (integral_eq_zero_iff_of_nonneg (fun a => sq_nonneg (f a)) hf_sq).1 hf0
        filter_upwards [h1] with a ha; exact sq_eq_zero_iff.1 ha
      have h0 : ∫ a, f a * g a ∂μ = 0 := by
        rw [integral_congr_ae (g := fun _ => (0 : ℝ)) (hae0.mono fun a ha => by simp [ha]), integral_zero]
      simp [h0]
    · by_cases hB0 : B = 0
      · subst hB0
        have hg0 : ∫ a, g a ^ 2 ∂μ = 0 := le_antisymm (by simpa using hg_le) (integral_nonneg fun _ => sq_nonneg _)
        have hae0 : ∀ᵐ a ∂μ, g a = 0 := by
          have h1 := (integral_eq_zero_iff_of_nonneg (fun a => sq_nonneg (g a)) hg_sq).1 hg0
          filter_upwards [h1] with a ha; exact sq_eq_zero_iff.1 ha
        have h0 : ∫ a, f a * g a ∂μ = 0 := by
          rw [integral_congr_ae (g := fun _ => (0 : ℝ)) (hae0.mono fun a ha => by simp [ha]), integral_zero]
        simp [h0]
      · have hAp : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
        have hBp : 0 < B := lt_of_le_of_ne hB (Ne.symm hB0)
        have hpt : ∀ a, f a * g a ≤ (B / (2 * A)) * f a ^ 2 + (A / (2 * B)) * g a ^ 2 := fun a => by
          have h0 : 0 ≤ (√(B / A) * f a - √(A / B) * g a) ^ 2 := sq_nonneg _
          have h1 : √(B / A) * √(A / B) = 1 := by
            rw [← Real.sqrt_mul (by positivity), show (B / A) * (A / B) = 1 by field_simp [hAp.ne', hBp.ne'], Real.sqrt_one]
          have h2 : √(B / A) ^ 2 = B / A := Real.sq_sqrt (by positivity)
          have h3 : √(A / B) ^ 2 = A / B := Real.sq_sqrt (by positivity)
          have hexp : (√(B / A) * f a - √(A / B) * g a) ^ 2 =
              (B / A) * f a ^ 2 - 2 * (f a * g a) + (A / B) * g a ^ 2 := by
            calc (√(B / A) * f a - √(A / B) * g a) ^ 2
                = √(B / A) ^ 2 * f a ^ 2 - 2 * (√(B / A) * √(A / B)) * (f a * g a) + √(A / B) ^ 2 * g a ^ 2 := by ring
              _ = _ := by rw [h1, h2, h3]; ring
          have hd1 : B / (2 * A) = (B / A) / 2 := by ring
          have hd2 : A / (2 * B) = (A / B) / 2 := by ring
          rw [hd1, hd2]; linarith
        calc ∫ a, f a * g a ∂μ
            ≤ ∫ a, ((B / (2 * A)) * f a ^ 2 + (A / (2 * B)) * g a ^ 2) ∂μ :=
              integral_mono hfg_int ((hf_sq.const_mul _).add (hg_sq.const_mul _)) hpt
          _ = (B / (2 * A)) * ∫ a, f a ^ 2 ∂μ + (A / (2 * B)) * ∫ a, g a ^ 2 ∂μ := by
              rw [integral_add (hf_sq.const_mul _) (hg_sq.const_mul _), integral_const_mul, integral_const_mul]
          _ ≤ (B / (2 * A)) * A ^ 2 + (A / (2 * B)) * B ^ 2 := by gcongr
          _ = A * B := by field_simp [hAp.ne', hBp.ne']; ring
  have hexp : (fun a => (f a + g a) ^ 2) = fun a => (f a ^ 2 + 2 * (f a * g a)) + g a ^ 2 := by ext a; ring
  rw [hexp, integral_add h12 hg_sq, integral_add hf_sq (hfg_int.const_mul 2), integral_const_mul]
  nlinarith

private lemma aestronglyMeasurable_finset_sum_aux {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {F : ι → α → ℝ} (hF : ∀ b ∈ s, AEStronglyMeasurable (F b) μ) :
    AEStronglyMeasurable (fun a => ∑ b ∈ s, F b a) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using aestronglyMeasurable_const
  | @insert b₀ s hb₀ ih =>
    have hfun : (fun a => ∑ b ∈ insert b₀ s, F b a) = fun a => F b₀ a + ∑ b ∈ s, F b a := by
      ext a; exact Finset.sum_insert hb₀
    rw [hfun]
    exact (hF b₀ (Finset.mem_insert_self b₀ s)).add
      (ih fun b hb => hF b (Finset.mem_insert_of_mem hb))

private lemma integrable_finset_sum_aux {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {F : ι → α → ℝ} (hF : ∀ b ∈ s, Integrable (F b) μ) :
    Integrable (fun a => ∑ b ∈ s, F b a) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert b₀ s hb₀ ih =>
    have hfun : (fun a => ∑ b ∈ insert b₀ s, F b a) = fun a => F b₀ a + ∑ b ∈ s, F b a := by
      ext a; exact Finset.sum_insert hb₀
    rw [hfun]
    exact (hF b₀ (Finset.mem_insert_self b₀ s)).add
      (ih fun b hb => hF b (Finset.mem_insert_of_mem hb))

private lemma continuous_finset_prod_aux {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) {F : ι → α → ℝ} (hF : ∀ b ∈ s, Continuous (F b)) :
    Continuous (fun a => ∏ b ∈ s, F b a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert b₀ s hb₀ ih =>
    have hfun : (fun a => ∏ b ∈ insert b₀ s, F b a) = fun a => F b₀ a * ∏ b ∈ s, F b a := by
      ext a; exact Finset.prod_insert hb₀
    rw [hfun]
    exact (hF b₀ (Finset.mem_insert_self b₀ s)).mul
      (ih fun b hb => hF b (Finset.mem_insert_of_mem hb))

/-- Elementary `L²(μ)` bound for a finite sum `∑ b ∈ s, F b` via induction + `integral_sq_add_le`. -/
private lemma integral_sq_finset_sum_le {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {F : ι → α → ℝ} {B : ι → ℝ} (hB : ∀ b ∈ s, 0 ≤ B b)
    (hInt : ∀ b ∈ s, Integrable (fun a => F b a ^ 2) μ)
    (hMeas : ∀ b ∈ s, AEStronglyMeasurable (F b) μ)
    (hL2 : ∀ b ∈ s, ∫ a, F b a ^ 2 ∂μ ≤ B b ^ 2) :
    Integrable (fun a => (∑ b ∈ s, F b a) ^ 2) μ ∧
    ∫ a, (∑ b ∈ s, F b a) ^ 2 ∂μ ≤ (∑ b ∈ s, B b) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert b₀ s hb₀ ih =>
    have hih := ih (fun b hb => hB b (Finset.mem_insert_of_mem hb))
      (fun b hb => hInt b (Finset.mem_insert_of_mem hb))
      (fun b hb => hMeas b (Finset.mem_insert_of_mem hb))
      (fun b hb => hL2 b (Finset.mem_insert_of_mem hb))
    have hfun2 : (fun a => (∑ b ∈ insert b₀ s, F b a) ^ 2) = fun a => (F b₀ a + ∑ b ∈ s, F b a) ^ 2 := by
      ext a; rw [Finset.sum_insert hb₀]
    have hsum_m : AEStronglyMeasurable (fun a => ∑ b ∈ s, F b a) μ :=
      aestronglyMeasurable_finset_sum_aux s fun b hb => hMeas b (Finset.mem_insert_of_mem hb)
    have hstep := integral_sq_add_le (hB b₀ (Finset.mem_insert_self b₀ s))
      (Finset.sum_nonneg fun b hb => hB b (Finset.mem_insert_of_mem hb))
      (hMeas b₀ (Finset.mem_insert_self b₀ s)) hsum_m
      (hInt b₀ (Finset.mem_insert_self b₀ s)) hih.1
      (hL2 b₀ (Finset.mem_insert_self b₀ s)) hih.2
    rw [hfun2, Finset.sum_insert hb₀]
    exact hstep

private lemma measurable_toIocMod_zero_aux {L : ℝ} (hL : 0 < L) :
    Measurable (fun x : ℝ => toIocMod hL 0 x) := by
  have heq : (fun x : ℝ => toIocMod hL 0 x) = fun x => x - ((⌈x / L⌉ - 1 : ℤ) : ℝ) * L := by
    ext x
    have h1 : x - ((⌈x / L⌉ - 1 : ℤ) : ℝ) * L ∈ Ioc 0 (0 + L) := by
      rw [zero_add]; constructor
      · have hlt : (⌈x / L⌉ : ℝ) - 1 < x / L := by have := Int.ceil_lt_add_one (x / L); linarith
        push_cast; have := (lt_div_iff₀ hL).1 hlt; linarith
      · have hle : x / L ≤ (⌈x / L⌉ : ℝ) := Int.le_ceil _
        push_cast; have := (div_le_iff₀ hL).1 hle; linarith
    have h2 : toIocMod hL 0 (x - ((⌈x / L⌉ - 1 : ℤ) : ℝ) * L) = toIocMod hL 0 x := by
      rw [show x - ((⌈x / L⌉ - 1 : ℤ) : ℝ) * L = x + (-(⌈x / L⌉ - 1)) • L by simp [zsmul_eq_mul]; ring,
        toIocMod_add_zsmul]
    rw [← h2, (toIocMod_eq_self hL).2 h1]
  rw [heq]
  have hm_int : Measurable (fun x : ℝ => (⌈x / L⌉ - 1 : ℤ)) :=
    (Int.measurable_ceil.comp (measurable_id.div_const L)).sub measurable_const
  exact measurable_id.sub (((measurable_from_top (f := fun z : ℤ => (z : ℝ))).comp hm_int).mul measurable_const)

/-- Measurable `2πN`-periodic modification of an `AEStronglyMeasurable` `2πN`-periodic function
on `cylμ (2πN) lo hi`, agreeing a.e. on the entire strip `ℝ × E` and everywhere after indicator. -/
private lemma periodic_ae_measurable_rep {N lo hi : ℝ} (hN : 0 < N)
    {w : ℝ × ℝ → ℝ} (hw_per : ∀ a : ℝ × ℝ, w (a.1 + 2 * π * N, a.2) = w a)
    (hw_meas : AEStronglyMeasurable w (cylμ (2 * π * N) lo hi)) :
    ∃ w₂ : ℝ × ℝ → ℝ, Measurable w₂ ∧
      ∀ᵐ p : ℝ × ℝ ∂volume,
        Set.indicator ((univ : Set ℝ) ×ˢ cylE lo hi) w p =
          Set.indicator ((univ : Set ℝ) ×ˢ cylE lo hi) w₂ p := by
  have hP_pos : 0 < 2 * π * N := by positivity
  let E : Set ℝ := cylE lo hi
  have hE_meas : MeasurableSet E := measurableSet_Icc.union measurableSet_Icc
  let μ : Measure (ℝ × ℝ) := cylμ (2 * π * N) lo hi
  let w₁ : ℝ × ℝ → ℝ := hw_meas.mk w
  have hw₁_meas : Measurable w₁ := hw_meas.stronglyMeasurable_mk.measurable
  have hw₁_eq : ∀ᵐ a ∂μ, w a = w₁ a := hw_meas.ae_eq_mk
  let w₂ : ℝ × ℝ → ℝ := fun p => w₁ (toIocMod hP_pos 0 p.1, p.2)
  have hw₂_meas : Measurable w₂ :=
    hw₁_meas.comp (((measurable_toIocMod_zero_aux hP_pos).comp measurable_fst).prodMk measurable_snd)
  refine ⟨w₂, hw₂_meas, ?_⟩
  have hw₂_ae_strip : ∀ᵐ p : ℝ × ℝ ∂(volume.restrict ((univ : Set ℝ) ×ˢ E)), w p = w₂ p := by
    have hcover : ((univ : Set ℝ) ×ˢ E) = ⋃ k : ℤ, Ioc ((k : ℝ) * (2 * π * N)) (((k : ℝ) + 1) * (2 * π * N)) ×ˢ E := by
      ext p; simp only [Set.mem_prod, mem_univ, true_and, mem_iUnion, mem_Ioc]
      constructor
      · intro hpE
        refine ⟨⌈p.1 / (2 * π * N)⌉ - 1, ⟨?_, ?_⟩, hpE⟩
        · have h1 : (⌈p.1 / (2 * π * N)⌉ : ℝ) - 1 < p.1 / (2 * π * N) := by
            have := Int.ceil_lt_add_one (p.1 / (2 * π * N)); linarith
          push_cast; exact (lt_div_iff₀ hP_pos).1 h1
        · have h2 : p.1 / (2 * π * N) ≤ (⌈p.1 / (2 * π * N)⌉ : ℝ) := Int.le_ceil _
          push_cast; rw [sub_add_cancel]; exact (div_le_iff₀ hP_pos).1 h2
      · rintro ⟨_, _, hpE⟩; exact hpE
    rw [hcover, ae_restrict_iUnion_iff]
    intro k
    let Sk : ℝ × ℝ → ℝ × ℝ := fun p => (p.1 - (k : ℝ) * (2 * π * N), p.2)
    have hSk_mp : MeasurePreserving Sk (volume.restrict (Ioc ((k : ℝ) * (2 * π * N)) (((k : ℝ) + 1) * (2 * π * N)) ×ˢ E)) μ := by
      have h1 : MeasurePreserving (fun x : ℝ => x - (k : ℝ) * (2 * π * N))
          (volume.restrict (Ioc ((k : ℝ) * (2 * π * N)) (((k : ℝ) + 1) * (2 * π * N))))
          (volume.restrict (Ioc 0 (2 * π * N))) := by
        have hsub := measurePreserving_sub_right volume ((k : ℝ) * (2 * π * N))
        have himg : (fun x : ℝ => x - (k : ℝ) * (2 * π * N)) ⁻¹' Ioc 0 (2 * π * N) =
            Ioc ((k : ℝ) * (2 * π * N)) (((k : ℝ) + 1) * (2 * π * N)) := by
          ext x; simp only [mem_preimage, mem_Ioc]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
        have hres := hsub.restrict_preimage (s := Ioc 0 (2 * π * N)) measurableSet_Ioc
        rwa [himg] at hres
      have h2 := h1.prod (MeasurePreserving.id (volume.restrict E))
      rwa [Measure.prod_restrict, ← Measure.volume_eq_prod] at h2
    have hEq_μ : ∀ᵐ p ∂μ, w p = w₁ p ∧ p.1 ∈ Ioc 0 (2 * π * N) :=
      hw₁_eq.and (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc))
    filter_upwards [hSk_mp.quasiMeasurePreserving.ae hEq_μ] with p ⟨hp, hp1⟩
    have hper_k : w p = w (Sk p) := by
      have hpf : Function.Periodic (fun x => w (x, p.2)) (2 * π * N) := fun x => hw_per (x, p.2)
      have := hpf.int_mul k (p.1 - (k : ℝ) * (2 * π * N))
      simpa [Sk, zsmul_eq_mul, sub_add_cancel] using this
    have hmod_k : toIocMod hP_pos 0 p.1 = p.1 - (k : ℝ) * (2 * π * N) := by
      have h1 : p.1 = (p.1 - (k : ℝ) * (2 * π * N)) + k • (2 * π * N) := by simp [zsmul_eq_mul]
      conv_lhs => rw [h1]
      rw [toIocMod_add_zsmul, (toIocMod_eq_self hP_pos).2 (by simpa [Sk] using hp1)]
    dsimp only [w₂]; rw [hper_k, hp, hmod_k]
  have h1 := (ae_restrict_iff' (MeasurableSet.univ.prod hE_meas)).1 hw₂_ae_strip
  filter_upwards [h1] with p hp
  by_cases hmem : p ∈ (univ : Set ℝ) ×ˢ E
  · rw [indicator_of_mem hmem, indicator_of_mem hmem, hp hmem]
  · rw [indicator_of_notMem hmem, indicator_of_notMem hmem]

private lemma finset_prod_le_prod_of_nonneg {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hga : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
    have hps : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
    exact mul_le_mul hga
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)) (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
      hps (hfa.trans hga)

/-- Pointwise decomposition of the truncated multilinear CZ operator at a fixed point `a` with `a.2 ∈ cylE lo hi`. -/
private lemma odd_cz_multilin_pt_bound {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi)
    (t : ℕ) {K Φ : ℝ × ℝ → ℝ} {M_K : ℝ} (hMK : 0 ≤ M_K)
    (hK_meas : Measurable K) (hΦ_meas : Measurable Φ) (hΦ_bd : ∀ u : ℝ × ℝ, |Φ u| ≤ M_K)
    (hΦ_hom : ∀ {c : ℝ}, 0 < c → ∀ u : ℝ × ℝ, Φ (c • u) = Φ u)
    (hK_near : ∀ z : ℝ × ℝ, 0 < rad z → rad z < bandRad lo → K z = (rad z)⁻¹ ^ (t + 2) * Φ z)
    {g : Fin t → ℝ × ℝ → ℝ} {B : Fin t → ℝ} (hB : ∀ r, 0 ≤ B r)
    (hg_cd : ∀ r, ContDiff ℝ (2 : ℕ) (g r))
    (hg_bd : ∀ r, ∀ l ≤ 2, ∀ q ∈ (univ : Set ℝ) ×ˢ cylE lo hi, ‖iteratedFDeriv ℝ l (g r) q‖ ≤ B r)
    {w w₂ : ℝ × ℝ → ℝ} (hw₂_meas : Measurable w₂)
    (hw₀_ae : ∀ᵐ p : ℝ × ℝ ∂volume,
      Set.indicator ((univ : Set ℝ) ×ˢ cylE lo hi) w p =
        Set.indicator ((univ : Set ℝ) ×ˢ cylE lo hi) w₂ p)
    {ε : ℝ} (hε0 : 0 < ε) (hε_lt : ε < bandRad lo)
    {a : ℝ × ℝ} (haE : a.2 ∈ cylE lo hi)
    (hfar_int : Integrable (fun z : ℝ × ℝ =>
      Set.indicator (((univ : Set ℝ) ×ˢ Icc (-(2 * hi)) (2 * hi)) ∩ {z | bandRad lo ≤ rad z}) (fun z => |K z|) z *
        Set.indicator ((univ : Set ℝ) ×ˢ cylE lo hi) (fun b => |w b|) (a - z)) volume)
    (hrem_int : Integrable (fun z : ℝ × ℝ =>
      (if √(z.1 ^ 2 + z.2 ^ 2) ≤ 1 then 1 / √(z.1 ^ 2 + z.2 ^ 2) else 0) *
        Set.indicator ((univ : Set ℝ) ×ˢ cylE lo hi) (fun b => |w b|) (a - z)) volume) :
    let r₀ := bandRad lo
    let E := cylE lo hi
    let S : Set (ℝ × ℝ) := (univ : Set ℝ) ×ˢ Icc (-(2 * hi)) (2 * hi)
    let w₀ := Set.indicator ((univ : Set ℝ) ×ˢ E) w
    let Ω : (Fin t → Bool) → ℝ × ℝ → ℝ := fun b z =>
      if z = 0 then 0 else Φ z * ∏ r : Fin t, ((if b r then z.2 else z.1) / rad z)
    let c_g : (Fin t → Bool) → ℝ × ℝ → ℝ := fun b q =>
      ∏ r : Fin t, if b r then dxyAux 0 1 (g r) q else dxyAux 1 0 (g r) q
    |∫ z in S ∩ {z | ε ≤ rad z}, K z * (∏ r : Fin t, (g r a - g r (a - z))) * w₀ (a - z)| ≤
      |∑ b : Fin t → Bool, c_g b a *
        ((∫ z : ℝ × ℝ, oddKernel (Ω b) ε z * w₀ (a - z)) - (∫ z : ℝ × ℝ, oddKernel (Ω b) r₀ z * w₀ (a - z)))| +
      M_K * ((t : ℝ) * (2 : ℝ) ^ t * (∏ r : Fin t, B r)) *
        (∫ z : ℝ × ℝ, (if √(z.1 ^ 2 + z.2 ^ 2) ≤ 1 then 1 / √(z.1 ^ 2 + z.2 ^ 2) else 0) *
          Set.indicator ((univ : Set ℝ) ×ˢ E) (fun b => |w b|) (a - z)) +
      (2 : ℝ) ^ t * (∏ r : Fin t, B r) *
        (∫ z : ℝ × ℝ, Set.indicator (S ∩ {z | r₀ ≤ rad z}) (fun z => |K z|) z *
          Set.indicator ((univ : Set ℝ) ×ˢ E) (fun b => |w b|) (a - z)) := by
  intro r₀ E S w₀ Ω c_g
  have hr₀_pos : 0 < r₀ := bandRad_pos hlo
  have hr₀_lt1 : r₀ < 1 := bandRad_lt_one
  have hε_lt1 : ε < 1 := hε_lt.trans hr₀_lt1
  have hE_meas : MeasurableSet E := measurableSet_Icc.union measurableSet_Icc
  have hS_meas : MeasurableSet S := MeasurableSet.univ.prod measurableSet_Icc
  have hrad_meas : Measurable rad :=
    (Real.continuous_sqrt.comp ((continuous_fst.pow 2).add (continuous_snd.pow 2))).measurable
  have hS_near_meas : MeasurableSet (S ∩ {z : ℝ × ℝ | ε ≤ rad z ∧ rad z < r₀}) :=
    hS_meas.inter ((measurableSet_le measurable_const hrad_meas).inter (measurableSet_lt hrad_meas measurable_const))
  have hS_far_meas : MeasurableSet (S ∩ {z : ℝ × ℝ | r₀ ≤ rad z}) :=
    hS_meas.inter (measurableSet_le measurable_const hrad_meas)
  have hB_prod_nn : 0 ≤ ∏ r : Fin t, B r := Finset.prod_nonneg fun r _ => hB r
  let K_far : ℝ × ℝ → ℝ := Set.indicator (S ∩ {z | r₀ ≤ rad z}) (fun z => |K z|)
  let K_rem : ℝ × ℝ → ℝ := fun z => if √(z.1 ^ 2 + z.2 ^ 2) ≤ 1 then 1 / √(z.1 ^ 2 + z.2 ^ 2) else 0
  have hKfar_nn : ∀ z, 0 ≤ K_far z := fun z => indicator_nonneg (fun _ _ => abs_nonneg _) z
  have hKrem_nn : ∀ z, 0 ≤ K_rem z := integrable_inv_rad_unitBall.2.1
  have hg_val : ∀ r (q : ℝ × ℝ), q.2 ∈ E → |g r q| ≤ B r := fun r q hq => by
    simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hg_bd r 0 (Nat.zero_le 2) q ⟨trivial, hq⟩
  have hΩ_meas : ∀ b, Measurable (Ω b) := fun b =>
    Measurable.ite (measurableSet_singleton 0) measurable_const
      (hΦ_meas.mul (Finset.measurable_prod _ fun r _ =>
        (by cases b r <;> [exact measurable_fst; exact measurable_snd] : Measurable (fun z : ℝ × ℝ => if b r then z.2 else z.1)).div
          hrad_meas))
  have hΩ_bd : ∀ b u, |Ω b u| ≤ M_K := fun b u => by
    dsimp only [Ω]; split_ifs with hu
    · simpa using hMK
    · rw [abs_mul, Finset.abs_prod]
      have hprod1 : ∏ r ∈ (Finset.univ : Finset (Fin t)), |(if b r then u.2 else u.1) / rad u| ≤ 1 := by
        calc ∏ r ∈ (Finset.univ : Finset (Fin t)), |(if b r then u.2 else u.1) / rad u|
            ≤ ∏ _r ∈ (Finset.univ : Finset (Fin t)), (1 : ℝ) :=
              finset_prod_le_prod_of_nonneg Finset.univ (fun r _ => abs_nonneg _) (fun r _ => by
                rw [abs_div, abs_of_pos (rad_pos hu), div_le_one (rad_pos hu)]
                cases b r
                · simp only [Bool.false_eq_true, ↓reduceIte]
                  exact Real.le_sqrt_of_sq_le (by rw [sq_abs]; linarith [sq_nonneg u.2])
                · simp only [↓reduceIte]
                  exact Real.le_sqrt_of_sq_le (by rw [sq_abs]; linarith [sq_nonneg u.1]))
          _ = 1 := by simp
      exact (mul_le_mul (hΦ_bd u) hprod1 (Finset.prod_nonneg fun _ _ => abs_nonneg _) hMK).trans_eq (mul_one M_K)
  have hsplit_set : S ∩ {z : ℝ × ℝ | ε ≤ rad z} =
      (S ∩ {z : ℝ × ℝ | ε ≤ rad z ∧ rad z < r₀}) ∪ (S ∩ {z : ℝ × ℝ | r₀ ≤ rad z}) := by
    ext z; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_union]
    constructor
    · intro ⟨hS, hεz⟩
      by_cases hr : rad z < r₀
      · left; exact ⟨hS, hεz, hr⟩
      · right; exact ⟨hS, not_lt.1 hr⟩
    · rintro (⟨hS, hεz, _⟩ | ⟨hS, hrz⟩)
      · exact ⟨hS, hεz⟩
      · exact ⟨hS, hε_lt.le.trans hrz⟩
  have hdisj : Disjoint (S ∩ {z : ℝ × ℝ | ε ≤ rad z ∧ rad z < r₀}) (S ∩ {z : ℝ × ℝ | r₀ ≤ rad z}) :=
    Set.disjoint_left.2 fun z h1 h2 => not_lt.2 h2.2 h1.2.2
  let f_int : ℝ × ℝ → ℝ := fun z => K z * (∏ r : Fin t, (g r a - g r (a - z))) * w₀ (a - z)
  have hf_meas_z : AEStronglyMeasurable f_int volume := by
    have hmp : MeasurePreserving (fun z : ℝ × ℝ => a - z) volume volume := Measure.measurePreserving_sub_left volume a
    have hm2 : Measurable (fun z : ℝ × ℝ => K z * (∏ r : Fin t, (g r a - g r (a - z))) *
        Set.indicator ((univ : Set ℝ) ×ˢ E) w₂ (a - z)) :=
      (hK_meas.mul (Finset.measurable_prod _ fun r _ =>
        measurable_const.sub ((hg_cd r).continuous.comp (continuous_const.sub continuous_id)).measurable)).mul
        ((hw₂_meas.indicator (MeasurableSet.univ.prod hE_meas)).comp (measurable_const.sub measurable_id))
    exact hm2.aestronglyMeasurable.congr ((hmp.quasiMeasurePreserving.ae hw₀_ae).mono fun z hz => by
      dsimp only [f_int, w₀]; rw [hz])
  have hfar_f_int : IntegrableOn f_int (S ∩ {z : ℝ × ℝ | r₀ ≤ rad z}) volume := by
    refine ((hfar_int.const_mul ((2 : ℝ) ^ t * ∏ r : Fin t, B r)).integrableOn).mono' hf_meas_z.restrict ?_
    filter_upwards [ae_restrict_mem hS_far_meas] with z hz
    dsimp only [f_int, w₀]
    by_cases haz : (a - z) ∈ (univ : Set ℝ) ×ˢ E
    · rw [indicator_of_mem haz, indicator_of_mem haz, indicator_of_mem hz,
        Real.norm_eq_abs, abs_mul, abs_mul, Finset.abs_prod]
      have hprod_le : ∏ r ∈ (Finset.univ : Finset (Fin t)), |g r a - g r (a - z)| ≤ (2 : ℝ) ^ t * ∏ r : Fin t, B r := by
        calc ∏ r ∈ (Finset.univ : Finset (Fin t)), |g r a - g r (a - z)|
            ≤ ∏ r ∈ (Finset.univ : Finset (Fin t)), (2 * B r) :=
              finset_prod_le_prod_of_nonneg Finset.univ (fun _ _ => abs_nonneg _) (fun r _ =>
                (abs_sub _ _).trans (by linarith [hg_val r a haE, hg_val r (a - z) haz.2]))
          _ = (2 : ℝ) ^ t * ∏ r : Fin t, B r := by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have h1 := mul_le_mul_of_nonneg_left hprod_le (abs_nonneg (K z))
      have h2 := mul_le_mul_of_nonneg_right h1 (abs_nonneg (w (a - z)))
      linarith
    · rw [indicator_of_notMem haz, indicator_of_notMem haz]; simp
  let f_lead : ℝ × ℝ → ℝ := fun z =>
    ∑ b : Fin t → Bool, c_g b a * ((oddKernel (Ω b) ε z - oddKernel (Ω b) r₀ z) * w₀ (a - z))
  have hlead_int_b : ∀ b : Fin t → Bool,
      Integrable (fun z : ℝ × ℝ => oddKernel (Ω b) ε z * w₀ (a - z)) volume ∧
      Integrable (fun z : ℝ × ℝ => oddKernel (Ω b) r₀ z * w₀ (a - z)) volume := fun b => by
    have hdom_ok : ∀ {r' : ℝ}, 0 < r' → r' ≤ 1 →
        Integrable (fun z : ℝ × ℝ => oddKernel (Ω b) r' z * w₀ (a - z)) volume := by
      intro r' hr'0 _
      have hmp : MeasurePreserving (fun z : ℝ × ℝ => a - z) volume volume := Measure.measurePreserving_sub_left volume a
      have hm : AEStronglyMeasurable (fun z : ℝ × ℝ => oddKernel (Ω b) r' z * w₀ (a - z)) volume := by
        have hunit_m : Measurable (fun z : ℝ × ℝ => (z.1 / √(z.1 ^ 2 + z.2 ^ 2), z.2 / √(z.1 ^ 2 + z.2 ^ 2))) :=
          (measurable_fst.div hrad_meas).prodMk (measurable_snd.div hrad_meas)
        have hmK : Measurable (oddKernel (Ω b) r') :=
          Measurable.ite ((measurableSet_lt measurable_const hrad_meas).inter (measurableSet_lt hrad_meas measurable_const))
            ((((measurable_fst.pow_const 2).add (measurable_snd.pow_const 2)).inv).mul ((hΩ_meas b).comp hunit_m))
            measurable_const
        have hmul_m : Measurable (fun z : ℝ × ℝ => oddKernel (Ω b) r' z *
            Set.indicator ((univ : Set ℝ) ×ˢ E) w₂ (a - z)) :=
          hmK.mul ((hw₂_meas.indicator (MeasurableSet.univ.prod hE_meas)).comp (measurable_const.sub measurable_id))
        exact hmul_m.aestronglyMeasurable.congr
          ((hmp.quasiMeasurePreserving.ae hw₀_ae).mono fun z hz => by dsimp only [w₀]; rw [hz])
      refine (hrem_int.const_mul (M_K / r')).mono' hm (Eventually.of_forall fun z => ?_)
      dsimp only [oddKernel, w₀]
      by_cases hmem : r' < √(z.1 ^ 2 + z.2 ^ 2) ∧ √(z.1 ^ 2 + z.2 ^ 2) < 1
      · simp only [hmem.1, hmem.2, hmem.2.le, and_self, ↓reduceIte]
        by_cases haz : (a - z) ∈ (univ : Set ℝ) ×ˢ E
        · rw [indicator_of_mem haz, indicator_of_mem haz, Real.norm_eq_abs, abs_mul, abs_mul,
            abs_of_nonneg (inv_nonneg.2 (by positivity : 0 ≤ z.1 ^ 2 + z.2 ^ 2)), one_div]
          have hr_sq : z.1 ^ 2 + z.2 ^ 2 = rad z ^ 2 := (Real.sq_sqrt (by positivity)).symm
          have hinv_le : (z.1 ^ 2 + z.2 ^ 2)⁻¹ ≤ r'⁻¹ * (rad z)⁻¹ := by
            rw [hr_sq, sq, mul_inv, mul_comm (rad z)⁻¹]
            exact mul_le_mul_of_nonneg_right (inv_anti₀ hr'0 hmem.1.le) (inv_nonneg.2 (rad_nonneg z))
          have hΩu := hΩ_bd b (z.1 / √(z.1 ^ 2 + z.2 ^ 2), z.2 / √(z.1 ^ 2 + z.2 ^ 2))
          change (z.1 ^ 2 + z.2 ^ 2)⁻¹ * |Ω b (z.1 / √(z.1 ^ 2 + z.2 ^ 2), z.2 / √(z.1 ^ 2 + z.2 ^ 2))| * |w (a - z)| ≤
            M_K / r' * ((rad z)⁻¹ * |w (a - z)|)
          calc (z.1 ^ 2 + z.2 ^ 2)⁻¹ * |Ω b (z.1 / √(z.1 ^ 2 + z.2 ^ 2), z.2 / √(z.1 ^ 2 + z.2 ^ 2))| * |w (a - z)|
              ≤ (r'⁻¹ * (rad z)⁻¹) * M_K * |w (a - z)| :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul hinv_le hΩu (abs_nonneg _) (mul_nonneg (inv_nonneg.2 hr'0.le) (inv_nonneg.2 (rad_nonneg z))))
                  (abs_nonneg _)
            _ = M_K / r' * ((rad z)⁻¹ * |w (a - z)|) := by rw [div_eq_mul_inv]; ring
        · rw [indicator_of_notMem haz, indicator_of_notMem haz]; simp
      · simp only [hmem, ↓reduceIte, zero_mul, norm_zero]
        exact mul_nonneg (div_nonneg hMK hr'0.le)
          (mul_nonneg (hKrem_nn z) (indicator_nonneg (fun _ _ => abs_nonneg _) _))
    exact ⟨hdom_ok hε0 hε_lt1.le, hdom_ok hr₀_pos hr₀_lt1.le⟩
  have hdiff_near_ae : ∀ᵐ z : ℝ × ℝ ∂volume,
      |Set.indicator (S ∩ {z : ℝ × ℝ | ε ≤ rad z ∧ rad z < r₀}) f_int z - f_lead z| ≤
        M_K * ((t : ℝ) * (2 : ℝ) ^ t * (∏ r : Fin t, B r)) *
          (K_rem z * Set.indicator ((univ : Set ℝ) ×ˢ E) (fun b => |w b|) (a - z)) := by
    filter_upwards [ae_rad_ne ε, ae_rad_ne r₀] with z hzε hzr0
    by_cases haz : (a - z) ∈ (univ : Set ℝ) ×ˢ E
    · have hzS : z ∈ S := by
        refine ⟨trivial, ?_⟩
        have ha_abs : |a.2| ≤ hi := by
          rcases haE with h1 | h2
          · exact abs_le.2 ⟨h1.1, by linarith [h1.2, hlo, hlt]⟩
          · exact abs_le.2 ⟨by linarith [h2.1, hlo, hlt], h2.2⟩
        have haz_abs : |a.2 - z.2| ≤ hi := by
          rcases haz.2 with h1 | h2
          · change a.2 - z.2 ∈ Icc (-hi) (-lo) at h1
            exact abs_le.2 ⟨h1.1, by linarith [h1.2, hlo, hlt]⟩
          · change a.2 - z.2 ∈ Icc lo hi at h2
            exact abs_le.2 ⟨by linarith [h2.1, hlo, hlt], h2.2⟩
        have htri : |z.2| ≤ 2 * hi := by
          have h1 := abs_sub_le a.2 0 (a.2 - z.2)
          rw [sub_zero, zero_sub, abs_neg, sub_sub_cancel] at h1; linarith
        exact abs_le.1 htri
      by_cases hnear : ε ≤ rad z ∧ rad z < r₀
      · have hz_ne : z ≠ 0 := by
          intro h0
          have : rad z = 0 := by simp [h0, rad]
          linarith [hnear.1]
        have hr_pos : 0 < rad z := rad_pos hz_ne
        have hε_strict : ε < rad z := lt_of_le_of_ne hnear.1 hzε.symm
        have hlt1 : √(z.1 ^ 2 + z.2 ^ 2) < 1 := hnear.2.trans hr₀_lt1
        have hle1 : √(z.1 ^ 2 + z.2 ^ 2) ≤ 1 := hlt1.le
        rw [indicator_of_mem (show z ∈ S ∩ {z | ε ≤ rad z ∧ rad z < r₀} from ⟨hzS, hnear⟩)]
        have hok_eq : ∀ b : Fin t → Bool,
            oddKernel (Ω b) ε z - oddKernel (Ω b) r₀ z =
              K z * (∏ r : Fin t, if b r then z.2 else z.1) := fun b => by
          have h1 : ε < √(z.1 ^ 2 + z.2 ^ 2) ∧ √(z.1 ^ 2 + z.2 ^ 2) < 1 := ⟨hε_strict, hlt1⟩
          have h2' : ¬(r₀ < √(z.1 ^ 2 + z.2 ^ 2)) := not_lt.2 hnear.2.le
          let u : ℝ × ℝ := (rad z)⁻¹ • z
          have hu_eq : (z.1 / √(z.1 ^ 2 + z.2 ^ 2), z.2 / √(z.1 ^ 2 + z.2 ^ 2)) = u := by
            ext <;> simp [u, rad, div_eq_mul_inv, mul_comm]
          have hu_rad : rad u = 1 := by
            rw [rad_smul (inv_nonneg.2 hr_pos.le), inv_mul_cancel₀ hr_pos.ne']
          have hu_ne : u ≠ 0 := fun h0 => by rw [h0] at hu_rad; simp [rad] at hu_rad
          have hΩ_u : Ω b u = Ω b z := by
            dsimp only [Ω]
            simp only [hu_ne, hz_ne, ↓reduceIte, hu_rad, div_one]
            rw [hΦ_hom (inv_pos.2 hr_pos) z]
            congr 1; refine Finset.prod_congr rfl fun r _ => ?_
            cases b r <;> simp [u, div_eq_mul_inv, mul_comm]
          dsimp only [oddKernel]
          simp only [h1.1, h1.2, h2', false_and, and_self, ↓reduceIte, sub_zero]
          rw [hu_eq, hΩ_u]
          dsimp only [Ω]
          simp only [hz_ne, ↓reduceIte]
          rw [hK_near z hr_pos hnear.2]
          have hprod_div : ∏ r : Fin t, ((if b r then z.2 else z.1) / rad z) =
              (∏ r : Fin t, if b r then z.2 else z.1) * (rad z)⁻¹ ^ t := by
            simp_rw [div_eq_mul_inv, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          rw [hprod_div, show z.1 ^ 2 + z.2 ^ 2 = rad z ^ 2 from (Real.sq_sqrt (by positivity)).symm,
            show (rad z ^ 2)⁻¹ = (rad z)⁻¹ ^ 2 by rw [inv_pow], pow_add]
          ring
        have hflead_eq : f_lead z = K z *
            (∑ b : Fin t → Bool, c_g b a * (∏ r : Fin t, if b r then z.2 else z.1)) * w₀ (a - z) := by
          dsimp only [f_lead]
          simp_rw [hok_eq]
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun b _ => by ring
        rw [hflead_eq]
        have hsub_eq : f_int z - K z * (∑ b : Fin t → Bool, c_g b a * (∏ r : Fin t, if b r then z.2 else z.1)) * w₀ (a - z) =
            K z * ((∏ r : Fin t, (g r a - g r (a - z))) - ∑ b : Fin t → Bool, c_g b a * (∏ r : Fin t, if b r then z.2 else z.1)) * w₀ (a - z) := by
          dsimp only [f_int]; ring
        rw [hsub_eq, abs_mul, abs_mul]
        dsimp only [w₀, K_rem]
        rw [indicator_of_mem haz, indicator_of_mem haz, ite_eq_left_iff.2 (fun h => absurd hle1 h), one_div]
        have hK_bd : |K z| ≤ M_K * (rad z)⁻¹ ^ (t + 2) := by
          rw [hK_near z hr_pos hnear.2, abs_mul, abs_of_nonneg (pow_nonneg (inv_nonneg.2 hr_pos.le) _)]
          exact (mul_le_mul_of_nonneg_left (hΦ_bd z) (pow_nonneg (inv_nonneg.2 hr_pos.le) _)).trans_eq (mul_comm _ _)
        have htay := prod_diff_taylor_cylE hlo t hB hg_cd hg_bd haE haz.2 hnear.2
        have hpow_cancel : (rad z)⁻¹ ^ (t + 2) * rad z ^ (t + 1) = (rad z)⁻¹ := by
          rw [inv_pow, show t + 2 = (t + 1) + 1 by omega, pow_succ, mul_inv, mul_assoc,
            mul_comm (rad z)⁻¹, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hr_pos.ne'), one_mul]
        change |K z| * |(∏ r : Fin t, (g r a - g r (a - z))) - ∑ b : Fin t → Bool, c_g b a * (∏ r : Fin t, if b r then z.2 else z.1)| * |w (a - z)| ≤
          M_K * ((t : ℝ) * (2 : ℝ) ^ t * (∏ r : Fin t, B r)) * ((rad z)⁻¹ * |w (a - z)|)
        calc |K z| * |(∏ r : Fin t, (g r a - g r (a - z))) - ∑ b : Fin t → Bool, c_g b a * (∏ r : Fin t, if b r then z.2 else z.1)| * |w (a - z)|
            ≤ (M_K * (rad z)⁻¹ ^ (t + 2)) * ((t : ℝ) * (2 : ℝ) ^ t * (∏ r : Fin t, B r) * rad z ^ (t + 1)) * |w (a - z)| :=
              mul_le_mul_of_nonneg_right (mul_le_mul hK_bd htay (abs_nonneg _) (by positivity)) (abs_nonneg _)
          _ = M_K * ((t : ℝ) * (2 : ℝ) ^ t * (∏ r : Fin t, B r)) * (((rad z)⁻¹ ^ (t + 2) * rad z ^ (t + 1)) * |w (a - z)|) := by ring
          _ = M_K * ((t : ℝ) * (2 : ℝ) ^ t * (∏ r : Fin t, B r)) * ((rad z)⁻¹ * |w (a - z)|) := by rw [hpow_cancel]
      · rw [indicator_of_notMem (show z ∉ S ∩ {z | ε ≤ rad z ∧ rad z < r₀} from fun h => hnear h.2)]
        have hflead_zero : f_lead z = 0 := by
          dsimp only [f_lead]
          refine Finset.sum_eq_zero fun b _ => ?_
          have h0 : oddKernel (Ω b) ε z - oddKernel (Ω b) r₀ z = 0 := by
            dsimp only [oddKernel]
            by_cases hlt_e : rad z < ε
            · have h1 : ¬(ε < √(z.1 ^ 2 + z.2 ^ 2) ∧ √(z.1 ^ 2 + z.2 ^ 2) < 1) := fun h => not_lt.2 hlt_e.le h.1
              have h2 : ¬(r₀ < √(z.1 ^ 2 + z.2 ^ 2) ∧ √(z.1 ^ 2 + z.2 ^ 2) < 1) := fun h => not_lt.2 (hlt_e.trans hε_lt).le h.1
              simp [h1, h2]
            · push Not at hlt_e
              have hgt_r0 : r₀ < rad z := lt_of_le_of_ne (by by_contra hlt'; push Not at hlt'; exact hnear ⟨hlt_e, hlt'⟩) hzr0.symm
              have hgt_e : ε < rad z := hε_lt.trans hgt_r0
              by_cases hlt1 : rad z < 1
              · have h1 : ε < √(z.1 ^ 2 + z.2 ^ 2) ∧ √(z.1 ^ 2 + z.2 ^ 2) < 1 := ⟨hgt_e, hlt1⟩
                have h2 : r₀ < √(z.1 ^ 2 + z.2 ^ 2) ∧ √(z.1 ^ 2 + z.2 ^ 2) < 1 := ⟨hgt_r0, hlt1⟩
                simp [h1, h2]
              · have h1 : ¬(ε < √(z.1 ^ 2 + z.2 ^ 2) ∧ √(z.1 ^ 2 + z.2 ^ 2) < 1) := fun h => hlt1 h.2
                have h2 : ¬(r₀ < √(z.1 ^ 2 + z.2 ^ 2) ∧ √(z.1 ^ 2 + z.2 ^ 2) < 1) := fun h => hlt1 h.2
                simp [h1, h2]
          rw [h0, zero_mul, mul_zero]
        rw [hflead_zero, sub_self, abs_zero]
        exact mul_nonneg (by positivity) (mul_nonneg (hKrem_nn z) (indicator_nonneg (fun _ _ => abs_nonneg _) _))
    · have hw0_zero : w₀ (a - z) = 0 := indicator_of_notMem haz w
      have hfint0 : f_int z = 0 := by dsimp only [f_int]; rw [hw0_zero, mul_zero]
      have hflead0 : f_lead z = 0 := by dsimp only [f_lead]; simp [hw0_zero]
      have hind0 : Set.indicator (S ∩ {z : ℝ × ℝ | ε ≤ rad z ∧ rad z < r₀}) f_int z = 0 := by
        by_cases hmem : z ∈ S ∩ {z : ℝ × ℝ | ε ≤ rad z ∧ rad z < r₀}
        · rw [indicator_of_mem hmem, hfint0]
        · exact indicator_of_notMem hmem _
      rw [hind0, hflead0, sub_self, abs_zero]
      exact mul_nonneg (by positivity) (mul_nonneg (hKrem_nn z) (indicator_nonneg (fun _ _ => abs_nonneg _) _))
  have hterm_int : ∀ b : Fin t → Bool,
      Integrable (fun z => c_g b a * ((oddKernel (Ω b) ε z - oddKernel (Ω b) r₀ z) * w₀ (a - z))) volume := fun b => by
    have hsub_eq : (fun z => (oddKernel (Ω b) ε z - oddKernel (Ω b) r₀ z) * w₀ (a - z)) =
        fun z => oddKernel (Ω b) ε z * w₀ (a - z) - oddKernel (Ω b) r₀ z * w₀ (a - z) := by ext z; ring
    have hsub : Integrable (fun z => (oddKernel (Ω b) ε z - oddKernel (Ω b) r₀ z) * w₀ (a - z)) volume := by
      rw [hsub_eq]; exact (hlead_int_b b).1.sub (hlead_int_b b).2
    exact hsub.const_mul (c_g b a)
  have hflead_int : Integrable f_lead volume := integrable_finset_sum_aux Finset.univ fun b _ => hterm_int b
  have hflead_eq_int : ∫ z : ℝ × ℝ, f_lead z =
      ∑ b : Fin t → Bool, c_g b a * ((∫ z, oddKernel (Ω b) ε z * w₀ (a - z)) - (∫ z, oddKernel (Ω b) r₀ z * w₀ (a - z))) := by
    dsimp only [f_lead]
    rw [MeasureTheory.integral_finsetSum _ fun b _ => hterm_int b]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [integral_const_mul]
    have hsub_eq : (fun z => (oddKernel (Ω b) ε z - oddKernel (Ω b) r₀ z) * w₀ (a - z)) =
        fun z => oddKernel (Ω b) ε z * w₀ (a - z) - oddKernel (Ω b) r₀ z * w₀ (a - z) := by ext z; ring
    rw [hsub_eq, integral_sub (hlead_int_b b).1 (hlead_int_b b).2]
  have hdiff_int : Integrable (fun z => Set.indicator (S ∩ {z : ℝ × ℝ | ε ≤ rad z ∧ rad z < r₀}) f_int z - f_lead z) volume :=
    (hrem_int.const_mul _).mono' ((hf_meas_z.indicator hS_near_meas).sub hflead_int.aestronglyMeasurable)
      (hdiff_near_ae.mono fun z hz => by rw [Real.norm_eq_abs]; exact hz)
  have hnear_f_int : IntegrableOn f_int (S ∩ {z : ℝ × ℝ | ε ≤ rad z ∧ rad z < r₀}) volume := by
    rw [← integrable_indicator_iff hS_near_meas]
    have hrew : Set.indicator (S ∩ {z : ℝ × ℝ | ε ≤ rad z ∧ rad z < r₀}) f_int =
        fun z => (Set.indicator (S ∩ {z : ℝ × ℝ | ε ≤ rad z ∧ rad z < r₀}) f_int z - f_lead z) + f_lead z := by ext z; ring
    rw [hrew]; exact hdiff_int.add hflead_int
  have hT_split : (∫ z in S ∩ {z : ℝ × ℝ | ε ≤ rad z}, f_int z) =
      (∫ z in S ∩ {z : ℝ × ℝ | ε ≤ rad z ∧ rad z < r₀}, f_int z) +
      (∫ z in S ∩ {z : ℝ × ℝ | r₀ ≤ rad z}, f_int z) := by
    rw [hsplit_set, setIntegral_union hdisj hS_far_meas hnear_f_int hfar_f_int]
  have hnear_bd : |∫ z in S ∩ {z : ℝ × ℝ | ε ≤ rad z ∧ rad z < r₀}, f_int z| ≤
      |∑ b : Fin t → Bool, c_g b a * ((∫ z, oddKernel (Ω b) ε z * w₀ (a - z)) - (∫ z, oddKernel (Ω b) r₀ z * w₀ (a - z)))| +
      M_K * ((t : ℝ) * (2 : ℝ) ^ t * (∏ r : Fin t, B r)) *
        ∫ z, K_rem z * Set.indicator ((univ : Set ℝ) ×ˢ E) (fun b => |w b|) (a - z) := by
    rw [← integral_indicator hS_near_meas]
    have hsub : (∫ z, Set.indicator (S ∩ {z : ℝ × ℝ | ε ≤ rad z ∧ rad z < r₀}) f_int z) - (∫ z, f_lead z) =
        ∫ z, (Set.indicator (S ∩ {z : ℝ × ℝ | ε ≤ rad z ∧ rad z < r₀}) f_int z - f_lead z) :=
      (integral_sub ((integrable_indicator_iff hS_near_meas).2 hnear_f_int) hflead_int).symm
    have h1 : |(∫ z, Set.indicator (S ∩ {z : ℝ × ℝ | ε ≤ rad z ∧ rad z < r₀}) f_int z) - (∫ z, f_lead z)| ≤
        M_K * ((t : ℝ) * (2 : ℝ) ^ t * (∏ r : Fin t, B r)) *
          ∫ z, K_rem z * Set.indicator ((univ : Set ℝ) ×ˢ E) (fun b => |w b|) (a - z) := by
      rw [hsub]
      calc |∫ z, (Set.indicator (S ∩ {z : ℝ × ℝ | ε ≤ rad z ∧ rad z < r₀}) f_int z - f_lead z)|
          ≤ ∫ z, |Set.indicator (S ∩ {z : ℝ × ℝ | ε ≤ rad z ∧ rad z < r₀}) f_int z - f_lead z| := abs_integral_le_integral_abs
        _ ≤ ∫ z, M_K * ((t : ℝ) * (2 : ℝ) ^ t * (∏ r : Fin t, B r)) *
              (K_rem z * Set.indicator ((univ : Set ℝ) ×ˢ E) (fun b => |w b|) (a - z)) :=
            integral_mono_ae hdiff_int.abs (hrem_int.const_mul _) hdiff_near_ae
        _ = _ := integral_const_mul _ _
    rw [hflead_eq_int] at h1
    have h2 := abs_sub_abs_le_abs_sub (∫ z, Set.indicator (S ∩ {z : ℝ × ℝ | ε ≤ rad z ∧ rad z < r₀}) f_int z)
      (∑ b : Fin t → Bool, c_g b a * ((∫ z, oddKernel (Ω b) ε z * w₀ (a - z)) - (∫ z, oddKernel (Ω b) r₀ z * w₀ (a - z))))
    linarith
  have hfar_bd : |∫ z in S ∩ {z : ℝ × ℝ | r₀ ≤ rad z}, f_int z| ≤
      (2 : ℝ) ^ t * (∏ r : Fin t, B r) *
        ∫ z, K_far z * Set.indicator ((univ : Set ℝ) ×ˢ E) (fun b => |w b|) (a - z) := by
    calc |∫ z in S ∩ {z : ℝ × ℝ | r₀ ≤ rad z}, f_int z|
        ≤ ∫ z in S ∩ {z : ℝ × ℝ | r₀ ≤ rad z}, |f_int z| := abs_integral_le_integral_abs
      _ ≤ ∫ z in S ∩ {z : ℝ × ℝ | r₀ ≤ rad z},
            (2 : ℝ) ^ t * (∏ r : Fin t, B r) * (K_far z * Set.indicator ((univ : Set ℝ) ×ˢ E) (fun b => |w b|) (a - z)) := by
          refine integral_mono_ae hfar_f_int.abs (hfar_int.const_mul _).integrableOn ?_
          filter_upwards [ae_restrict_mem hS_far_meas] with z hz
          dsimp only [f_int, w₀, K_far]
          by_cases haz : (a - z) ∈ (univ : Set ℝ) ×ˢ E
          · rw [indicator_of_mem haz, indicator_of_mem haz, indicator_of_mem hz, abs_mul, abs_mul, Finset.abs_prod]
            have hprod_le : ∏ r ∈ (Finset.univ : Finset (Fin t)), |g r a - g r (a - z)| ≤ (2 : ℝ) ^ t * ∏ r : Fin t, B r := by
              calc ∏ r ∈ (Finset.univ : Finset (Fin t)), |g r a - g r (a - z)|
                  ≤ ∏ r ∈ (Finset.univ : Finset (Fin t)), (2 * B r) :=
                    finset_prod_le_prod_of_nonneg Finset.univ (fun _ _ => abs_nonneg _) (fun r _ =>
                      (abs_sub _ _).trans (by linarith [hg_val r a haE, hg_val r (a - z) haz.2]))
                _ = (2 : ℝ) ^ t * ∏ r : Fin t, B r := by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
            have h1 := mul_le_mul_of_nonneg_left hprod_le (abs_nonneg (K z))
            have h2 := mul_le_mul_of_nonneg_right h1 (abs_nonneg (w (a - z)))
            linarith
          · rw [indicator_of_notMem haz, indicator_of_notMem haz]; simp
      _ ≤ ∫ z : ℝ × ℝ, (2 : ℝ) ^ t * (∏ r : Fin t, B r) * (K_far z * Set.indicator ((univ : Set ℝ) ×ˢ E) (fun b => |w b|) (a - z)) :=
          setIntegral_le_integral (hfar_int.const_mul _)
            (Eventually.of_forall fun z => mul_nonneg (by positivity) (mul_nonneg (hKfar_nn z) (indicator_nonneg (fun _ _ => abs_nonneg _) _)))
      _ = _ := integral_const_mul _ _
  change |∫ z in S ∩ {z : ℝ × ℝ | ε ≤ rad z}, f_int z| ≤ _
  rw [hT_split]
  exact (abs_add_le _ _).trans (by linarith)

/-- Period-uniform `L²(cyl)` bound for truncated odd Calderón–Zygmund operators with `t` Lipschitz
factors `∏_{r : Fin t} (g r a - g r (a - z))`, uniform in `N ≥ N₀ > 0` and `0 < ε < bandRad lo`. -/
theorem odd_cz_multilin_L2 {lo hi N₀ : ℝ} (hlo : 0 < lo) (hlt : lo < hi) (hN₀ : 0 < N₀) :
    ∃ C_cz : ℝ, 0 < C_cz ∧
      ∀ (N : ℝ), N₀ ≤ N →
      ∀ (t : ℕ) (K Φ : ℝ × ℝ → ℝ) (M_K M_far : ℝ),
        0 ≤ M_K → 0 ≤ M_far →
        Measurable K → Measurable Φ →
        (∀ u : ℝ × ℝ, |Φ u| ≤ M_K) →
        (∀ u : ℝ × ℝ, Φ (-u) = (-1 : ℝ) ^ (t + 1) * Φ u) →
        (∀ {c : ℝ}, 0 < c → ∀ u : ℝ × ℝ, Φ (c • u) = Φ u) →
        (∀ z : ℝ × ℝ, 0 < rad z → rad z < bandRad lo → K z = (rad z)⁻¹ ^ (t + 2) * Φ z) →
        IntegrableOn K (((univ : Set ℝ) ×ˢ Icc (-(2 * hi)) (2 * hi)) ∩ {z | bandRad lo ≤ rad z}) volume →
        (∫ z in (((univ : Set ℝ) ×ˢ Icc (-(2 * hi)) (2 * hi)) ∩ {z | bandRad lo ≤ rad z}), |K z|) ≤ M_far →
        ∀ (g : Fin t → ℝ × ℝ → ℝ) (B : Fin t → ℝ),
          (∀ r, 0 ≤ B r) →
          (∀ r, ContDiff ℝ (2 : ℕ) (g r)) →
          (∀ r, ∀ l ≤ 2, ∀ q ∈ (univ : Set ℝ) ×ˢ cylE lo hi, ‖iteratedFDeriv ℝ l (g r) q‖ ≤ B r) →
        ∀ (w : ℝ × ℝ → ℝ) (W : ℝ), 0 ≤ W →
          (∀ a : ℝ × ℝ, w (a.1 + 2 * π * N, a.2) = w a) →
          AEStronglyMeasurable w (cylμ (2 * π * N) lo hi) →
          (∫ a, w a ^ 2 ∂(cylμ (2 * π * N) lo hi)) ≤ W ^ 2 →
          Integrable (fun a => w a ^ 2) (cylμ (2 * π * N) lo hi) →
        ∀ (ε : ℝ), 0 < ε → ε < bandRad lo →
          let T_ε : ℝ × ℝ → ℝ := fun a =>
            ∫ z in (((univ : Set ℝ) ×ˢ Icc (-(2 * hi)) (2 * hi)) ∩ {z | ε ≤ rad z}),
              K z * (∏ r : Fin t, (g r a - g r (a - z))) *
                Set.indicator ((univ : Set ℝ) ×ˢ cylE lo hi) w (a - z)
          AEStronglyMeasurable T_ε (cylμ (2 * π * N) lo hi) ∧
          Integrable (fun a => T_ε a ^ 2) (cylμ (2 * π * N) lo hi) ∧
          ∫ a, T_ε a ^ 2 ∂(cylμ (2 * π * N) lo hi) ≤
            (C_cz * (M_K + M_far) * (4 : ℝ) ^ t * (∏ r : Fin t, B r) * W) ^ 2 := by
  let r₀ : ℝ := bandRad lo
  have hr₀_pos : 0 < r₀ := bandRad_pos hlo
  have hr₀_lt1 : r₀ < 1 := bandRad_lt_one
  let C_odd : ℝ := 8 * π * √(2 * (Nat.ceil (1 / (2 * π * N₀)) : ℝ) + 1)
  have hCodd_pos : 0 < C_odd := by
    dsimp only [C_odd]
    have : (0 : ℝ) < 2 * (Nat.ceil (1 / (2 * π * N₀)) : ℝ) + 1 := by positivity
    positivity
  let C_cz : ℝ := 1 + 2 * C_odd + 2 * π
  have hCcz_pos : 0 < C_cz := by dsimp only [C_cz]; positivity
  refine ⟨C_cz, hCcz_pos, ?_⟩
  intro N hN_ge t K Φ M_K M_far hMK hMfar hK_meas hΦ_meas hΦ_bd hΦ_par hΦ_hom hK_near
    hK_far_int hK_far_le g B hB hg_cd hg_bd w W hW hw_per hw_meas hw_L2 hw_sq ε hε0 hε_lt T_ε
  have hN_pos : 0 < N := lt_of_lt_of_le hN₀ hN_ge
  let E : Set ℝ := cylE lo hi
  have hE_meas : MeasurableSet E := measurableSet_Icc.union measurableSet_Icc
  let μ : Measure (ℝ × ℝ) := cylμ (2 * π * N) lo hi
  let S : Set (ℝ × ℝ) := (univ : Set ℝ) ×ˢ Icc (-(2 * hi)) (2 * hi)
  have hS_meas : MeasurableSet S := MeasurableSet.univ.prod measurableSet_Icc
  let w₀ : ℝ × ℝ → ℝ := Set.indicator ((univ : Set ℝ) ×ˢ E) w
  have hε_lt1 : ε < 1 := hε_lt.trans hr₀_lt1
  have hB_prod_nn : 0 ≤ ∏ r : Fin t, B r := Finset.prod_nonneg fun r _ => hB r
  have hrad_meas : Measurable rad :=
    (Real.continuous_sqrt.comp ((continuous_fst.pow 2).add (continuous_snd.pow 2))).measurable
  obtain ⟨w₂, hw₂_meas, hw₀_ae_all⟩ := periodic_ae_measurable_rep hN_pos hw_per hw_meas
  have hg_dxy1 : ∀ r (c : Bool) (a : ℝ × ℝ), a.2 ∈ E →
      |if c then dxyAux 0 1 (g r) a else dxyAux 1 0 (g r) a| ≤ B r := fun r c a ha => by
    have hd1 : ∀ (i j : ℕ), i + j = 1 → |dxyAux i j (g r) a| ≤ B r := fun i j hij => by
      dsimp only [dxyAux]; rw [← Real.norm_eq_abs]
      have h1 := (iteratedFDeriv ℝ (i + j) (g r) a).le_opNorm
        (fun l : Fin (i + j) => if (l : ℕ) < i then (1, 0) else (0, 1))
      have hp1 : ∏ l : Fin (i + j), ‖if (l : ℕ) < i then ((1 : ℝ), (0 : ℝ)) else (0, 1)‖ = 1 := by
        refine Finset.prod_eq_one fun l _ => ?_; split_ifs <;> simp [Prod.norm_def]
      rw [hp1, mul_one] at h1
      exact h1.trans (hg_bd r (i + j) (by omega) a ⟨trivial, ha⟩)
    cases c
    · simpa using hd1 1 0 rfl
    · simpa using hd1 0 1 rfl
  -- Part 1: Far kernel via `schur_L1_cyl`
  have hS_far_meas : MeasurableSet (S ∩ {z : ℝ × ℝ | r₀ ≤ rad z}) :=
    hS_meas.inter (measurableSet_le measurable_const hrad_meas)
  let K_far : ℝ × ℝ → ℝ := Set.indicator (S ∩ {z | r₀ ≤ rad z}) (fun z => |K z|)
  have hKfar_meas : Measurable K_far := hK_meas.abs.indicator hS_far_meas
  have hKfar_nn : ∀ z, 0 ≤ K_far z := fun z => indicator_nonneg (fun _ _ => abs_nonneg _) z
  have hKfar_int : Integrable K_far volume := (integrable_indicator_iff hS_far_meas).2 hK_far_int.norm
  have hKfar_le : ∫ z, K_far z ≤ M_far := by rw [integral_indicator hS_far_meas]; exact hK_far_le
  have hSchur_far := schur_L1_cyl hKfar_meas hKfar_nn hKfar_int hMfar hKfar_le hN_pos hE_meas hw_per hw_meas hw_sq
  let F_far : ℝ × ℝ → ℝ := fun a =>
    (2 : ℝ) ^ t * (∏ r : Fin t, B r) * ∫ z : ℝ × ℝ, K_far z * Set.indicator ((univ : Set ℝ) ×ˢ E) (fun b => |w b|) (a - z)
  -- Part 2: Near remainder kernel via `OddSI.integrable_inv_rad_unitBall` + `schur_L1_cyl`
  let K_rem : ℝ × ℝ → ℝ := fun z => if √(z.1 ^ 2 + z.2 ^ 2) ≤ 1 then 1 / √(z.1 ^ 2 + z.2 ^ 2) else 0
  have hKrem_p := integrable_inv_rad_unitBall
  have hSchur_rem := schur_L1_cyl hKrem_p.1 hKrem_p.2.1 hKrem_p.2.2.1 (by positivity) hKrem_p.2.2.2
    hN_pos hE_meas hw_per hw_meas hw_sq
  let F_rem : ℝ × ℝ → ℝ := fun a =>
    M_K * ((t : ℝ) * (2 : ℝ) ^ t * (∏ r : Fin t, B r)) *
      ∫ z : ℝ × ℝ, K_rem z * Set.indicator ((univ : Set ℝ) ×ˢ E) (fun b => |w b|) (a - z)
  -- Part 3: Leading odd CZ sum via `conv_oddKernel_L2_cyl`
  let Ω : (Fin t → Bool) → ℝ × ℝ → ℝ := fun b z =>
    if z = 0 then 0 else Φ z * ∏ r : Fin t, ((if b r then z.2 else z.1) / rad z)
  have hΩ_meas : ∀ b, Measurable (Ω b) := fun b =>
    Measurable.ite (measurableSet_singleton 0) measurable_const
      (hΦ_meas.mul (Finset.measurable_prod _ fun r _ =>
        (by cases b r <;> [exact measurable_fst; exact measurable_snd] : Measurable (fun z : ℝ × ℝ => if b r then z.2 else z.1)).div
          hrad_meas))
  have hΩ_odd : ∀ b u, Ω b (-u) = -Ω b u := fun b u => by
    dsimp only [Ω]; by_cases hu : u = 0
    · simp [hu]
    · have hnu : -u ≠ 0 := neg_ne_zero.2 hu
      simp only [hu, hnu, ↓reduceIte, hΦ_par u, rad_neg]
      have hprod : ∏ r : Fin t, ((if b r then (-u).2 else (-u).1) / rad u) =
          (-1 : ℝ) ^ t * ∏ r : Fin t, ((if b r then u.2 else u.1) / rad u) := by
        have hstep : ∀ r : Fin t, (if b r then (-u).2 else (-u).1) / rad u =
            (-1 : ℝ) * ((if b r then u.2 else u.1) / rad u) := fun r => by cases b r <;> simp [neg_div]
        simp_rw [hstep, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [hprod]
      have hsign : (-1 : ℝ) ^ (t + 1) * (-1 : ℝ) ^ t = -1 := by
        rw [← pow_add, show t + 1 + t = 2 * t + 1 by omega, pow_succ, pow_mul]; norm_num
      calc (-1 : ℝ) ^ (t + 1) * Φ u * ((-1 : ℝ) ^ t * ∏ r : Fin t, (if b r then u.2 else u.1) / rad u)
          = ((-1 : ℝ) ^ (t + 1) * (-1 : ℝ) ^ t) * (Φ u * ∏ r : Fin t, (if b r then u.2 else u.1) / rad u) := by ring
        _ = -(Φ u * ∏ r : Fin t, (if b r then u.2 else u.1) / rad u) := by rw [hsign]; ring
  have hΩ_bd : ∀ b u, |Ω b u| ≤ M_K := fun b u => by
    dsimp only [Ω]; split_ifs with hu
    · simpa using hMK
    · rw [abs_mul, Finset.abs_prod]
      have hprod1 : ∏ r ∈ (Finset.univ : Finset (Fin t)), |(if b r then u.2 else u.1) / rad u| ≤ 1 := by
        calc ∏ r ∈ (Finset.univ : Finset (Fin t)), |(if b r then u.2 else u.1) / rad u|
            ≤ ∏ _r ∈ (Finset.univ : Finset (Fin t)), (1 : ℝ) :=
              finset_prod_le_prod_of_nonneg Finset.univ (fun r _ => abs_nonneg _) (fun r _ => by
                rw [abs_div, abs_of_pos (rad_pos hu), div_le_one (rad_pos hu)]
                cases b r
                · simp only [Bool.false_eq_true, ↓reduceIte]
                  exact Real.le_sqrt_of_sq_le (by rw [sq_abs]; linarith [sq_nonneg u.2])
                · simp only [↓reduceIte]
                  exact Real.le_sqrt_of_sq_le (by rw [sq_abs]; linarith [sq_nonneg u.1]))
          _ = 1 := by simp
      exact (mul_le_mul (hΦ_bd u) hprod1 (Finset.prod_nonneg fun _ _ => abs_nonneg _) hMK).trans_eq (mul_one M_K)
  let c_g : (Fin t → Bool) → ℝ × ℝ → ℝ := fun b a =>
    ∏ r : Fin t, if b r then dxyAux 0 1 (g r) a else dxyAux 1 0 (g r) a
  let L_ε : (Fin t → Bool) → ℝ × ℝ → ℝ := fun b a => ∫ z : ℝ × ℝ, oddKernel (Ω b) ε z * w₀ (a - z)
  let L_r0 : (Fin t → Bool) → ℝ × ℝ → ℝ := fun b a => ∫ z : ℝ × ℝ, oddKernel (Ω b) r₀ z * w₀ (a - z)
  let F_lead : ℝ × ℝ → ℝ := fun a => ∑ b : Fin t → Bool, c_g b a * (L_ε b a - L_r0 b a)
  have hLead_b : ∀ b : Fin t → Bool,
      AEStronglyMeasurable (fun a => c_g b a * (L_ε b a - L_r0 b a)) μ ∧
      Integrable (fun a => (c_g b a * (L_ε b a - L_r0 b a)) ^ 2) μ ∧
      ∫ a, (c_g b a * (L_ε b a - L_r0 b a)) ^ 2 ∂μ ≤ (2 * C_odd * M_K * (∏ r : Fin t, B r) * W) ^ 2 := by
    intro b
    have h1 := conv_oddKernel_L2_cyl (hΩ_meas b) (hΩ_odd b) hMK (hΩ_bd b) hε0 hε_lt1.le hN₀ hN_ge hE_meas hw_per hw_meas hw_sq
    have h2 := conv_oddKernel_L2_cyl (hΩ_meas b) (hΩ_odd b) hMK (hΩ_bd b) hr₀_pos hr₀_lt1.le hN₀ hN_ge hE_meas hw_per hw_meas hw_sq
    have hcg_cont : Continuous (c_g b) :=
      continuous_finset_prod_aux Finset.univ fun r _ => by
        cases b r
        · exact (dxyAux_contDiff (m := 2) (by omega) (hg_cd r)).continuous
        · exact (dxyAux_contDiff (m := 2) (by omega) (hg_cd r)).continuous
    have hprod_meas : AEStronglyMeasurable (fun a => c_g b a * (L_ε b a - L_r0 b a)) μ :=
      hcg_cont.aestronglyMeasurable.mul (h1.1.sub h2.1)
    have hL1_le : ∫ a, L_ε b a ^ 2 ∂μ ≤ (C_odd * M_K * W) ^ 2 := by
      calc ∫ a, L_ε b a ^ 2 ∂μ
          ≤ (8 * π * M_K) ^ 2 * (2 * (Nat.ceil (1 / (2 * π * N₀)) : ℝ) + 1) * ∫ a, w a ^ 2 ∂μ := h1.2.2
        _ ≤ (8 * π * M_K) ^ 2 * (2 * (Nat.ceil (1 / (2 * π * N₀)) : ℝ) + 1) * W ^ 2 :=
            mul_le_mul_of_nonneg_left hw_L2 (by positivity)
        _ = (C_odd * M_K * W) ^ 2 := by
            dsimp only [C_odd]
            have hsq : √(2 * (Nat.ceil (1 / (2 * π * N₀)) : ℝ) + 1) ^ 2 =
                2 * (Nat.ceil (1 / (2 * π * N₀)) : ℝ) + 1 := Real.sq_sqrt (by positivity)
            calc (8 * π * M_K) ^ 2 * (2 * (Nat.ceil (1 / (2 * π * N₀)) : ℝ) + 1) * W ^ 2
                = (8 * π * M_K) ^ 2 * (√(2 * (Nat.ceil (1 / (2 * π * N₀)) : ℝ) + 1) ^ 2) * W ^ 2 := by rw [hsq]
              _ = _ := by ring
    have hL2_le : ∫ a, L_r0 b a ^ 2 ∂μ ≤ (C_odd * M_K * W) ^ 2 := by
      calc ∫ a, L_r0 b a ^ 2 ∂μ
          ≤ (8 * π * M_K) ^ 2 * (2 * (Nat.ceil (1 / (2 * π * N₀)) : ℝ) + 1) * ∫ a, w a ^ 2 ∂μ := h2.2.2
        _ ≤ (8 * π * M_K) ^ 2 * (2 * (Nat.ceil (1 / (2 * π * N₀)) : ℝ) + 1) * W ^ 2 :=
            mul_le_mul_of_nonneg_left hw_L2 (by positivity)
        _ = (C_odd * M_K * W) ^ 2 := by
            dsimp only [C_odd]
            have hsq : √(2 * (Nat.ceil (1 / (2 * π * N₀)) : ℝ) + 1) ^ 2 =
                2 * (Nat.ceil (1 / (2 * π * N₀)) : ℝ) + 1 := Real.sq_sqrt (by positivity)
            calc (8 * π * M_K) ^ 2 * (2 * (Nat.ceil (1 / (2 * π * N₀)) : ℝ) + 1) * W ^ 2
                = (8 * π * M_K) ^ 2 * (√(2 * (Nat.ceil (1 / (2 * π * N₀)) : ℝ) + 1) ^ 2) * W ^ 2 := by rw [hsq]
              _ = _ := by ring
    have hdiff_sq : Integrable (fun a => (L_ε b a - L_r0 b a) ^ 2) μ ∧
        ∫ a, (L_ε b a - L_r0 b a) ^ 2 ∂μ ≤ (2 * C_odd * M_K * W) ^ 2 := by
      have hneg_m : AEStronglyMeasurable (fun a => -L_r0 b a) μ := h2.1.neg
      have hneg_sq : Integrable (fun a => (-L_r0 b a) ^ 2) μ := by
        have h2sq : Integrable (fun a => L_r0 b a ^ 2) μ := h2.2.1
        simpa [neg_sq] using h2sq
      have hneg_le : ∫ a, (-L_r0 b a) ^ 2 ∂μ ≤ (C_odd * M_K * W) ^ 2 := by simpa [neg_sq] using hL2_le
      have hadd := integral_sq_add_le (f := L_ε b) (g := fun a => -L_r0 b a)
        (by positivity : 0 ≤ C_odd * M_K * W) (by positivity : 0 ≤ C_odd * M_K * W)
        h1.1 hneg_m h1.2.1 hneg_sq hL1_le hneg_le
      have hrew : (fun a => (L_ε b a + -L_r0 b a) ^ 2) = fun a => (L_ε b a - L_r0 b a) ^ 2 := by ext a; ring
      rw [hrew] at hadd
      exact ⟨hadd.1, hadd.2.trans_eq (by ring)⟩
    have haeE : ∀ᵐ a : ℝ × ℝ ∂μ, a.2 ∈ E :=
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hE_meas)
    have hcg_bd : ∀ᵐ a : ℝ × ℝ ∂μ, |c_g b a| ≤ ∏ r : Fin t, B r := by
      filter_upwards [haeE] with a haE
      dsimp only [c_g]; rw [Finset.abs_prod]
      exact finset_prod_le_prod_of_nonneg Finset.univ (fun _ _ => abs_nonneg _) (fun r _ => hg_dxy1 r (b r) a haE)
    have hprod_int : Integrable (fun a => (c_g b a * (L_ε b a - L_r0 b a)) ^ 2) μ := by
      refine (hdiff_sq.1.const_mul ((∏ r : Fin t, B r) ^ 2)).mono' (hprod_meas.pow 2) ?_
      filter_upwards [hcg_bd] with a hca
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), mul_pow, ← sq_abs (c_g b a)]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hca 2) (sq_nonneg _)
    refine ⟨hprod_meas, hprod_int, ?_⟩
    calc ∫ a, (c_g b a * (L_ε b a - L_r0 b a)) ^ 2 ∂μ
        ≤ ∫ a, (∏ r : Fin t, B r) ^ 2 * (L_ε b a - L_r0 b a) ^ 2 ∂μ := by
          refine integral_mono_ae hprod_int (hdiff_sq.1.const_mul _) ?_
          filter_upwards [hcg_bd] with a hca
          rw [mul_pow, ← sq_abs (c_g b a)]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hca 2) (sq_nonneg _)
      _ = (∏ r : Fin t, B r) ^ 2 * ∫ a, (L_ε b a - L_r0 b a) ^ 2 ∂μ := integral_const_mul _ _
      _ ≤ (∏ r : Fin t, B r) ^ 2 * (2 * C_odd * M_K * W) ^ 2 := mul_le_mul_of_nonneg_left hdiff_sq.2 (sq_nonneg _)
      _ = (2 * C_odd * M_K * (∏ r : Fin t, B r) * W) ^ 2 := by ring
  have hFlead := integral_sq_finset_sum_le (Finset.univ : Finset (Fin t → Bool))
    (F := fun b a => c_g b a * (L_ε b a - L_r0 b a))
    (B := fun _ => 2 * C_odd * M_K * (∏ r : Fin t, B r) * W)
    (fun _ _ => by positivity)
    (fun b _ => (hLead_b b).2.1) (fun b _ => (hLead_b b).1) (fun b _ => (hLead_b b).2.2)
  have hFlead_le : ∫ a, F_lead a ^ 2 ∂μ ≤ ((2 : ℝ) ^ t * (2 * C_odd * M_K * (∏ r : Fin t, B r) * W)) ^ 2 := by
    refine hFlead.2.trans_eq ?_
    simp [Finset.sum_const, Fintype.card_bool, Fintype.card_fin]
  have hT_meas : AEStronglyMeasurable T_ε μ := by
    have hset : MeasurableSet (S ∩ {z : ℝ × ℝ | ε ≤ rad z}) :=
      hS_meas.inter (measurableSet_le measurable_const hrad_meas)
    let F_m : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := (univ ×ˢ (S ∩ {z : ℝ × ℝ | ε ≤ rad z})).indicator
      (fun az => K az.2 * (∏ r : Fin t, (g r az.1 - g r (az.1 - az.2))) *
        Set.indicator ((univ : Set ℝ) ×ˢ E) w₂ (az.1 - az.2))
    have hF_meas : Measurable F_m :=
      (((hK_meas.comp measurable_snd).mul
        (Finset.measurable_prod _ fun r _ =>
          ((hg_cd r).continuous.comp continuous_fst).measurable.sub
            ((hg_cd r).continuous.comp (continuous_fst.sub continuous_snd)).measurable)).mul
        ((hw₂_meas.indicator (MeasurableSet.univ.prod hE_meas)).comp (measurable_fst.sub measurable_snd))).indicator
        (MeasurableSet.univ.prod hset)
    have hT_eq : T_ε = fun a => ∫ z : ℝ × ℝ, F_m (a, z) := by
      ext a; dsimp only [T_ε, F_m]
      rw [← integral_indicator hset]
      refine integral_congr_ae ?_
      have hmp : MeasurePreserving (fun z : ℝ × ℝ => a - z) volume volume := Measure.measurePreserving_sub_left volume a
      filter_upwards [hmp.quasiMeasurePreserving.ae hw₀_ae_all] with z hz
      by_cases hmem : z ∈ S ∩ {z : ℝ × ℝ | ε ≤ rad z}
      · rw [indicator_of_mem hmem, indicator_of_mem (show (a, z) ∈ univ ×ˢ (S ∩ {z | ε ≤ rad z}) from ⟨trivial, hmem⟩), hz]
      · rw [indicator_of_notMem hmem, indicator_of_notMem (show (a, z) ∉ univ ×ˢ (S ∩ {z | ε ≤ rad z}) from fun h => hmem h.2)]
    rw [hT_eq]
    have hsm : StronglyMeasurable (Function.uncurry fun a z => F_m (a, z)) := hF_meas.stronglyMeasurable
    exact hsm.integral_prod_right.aestronglyMeasurable
  have hconv_meas : ∀ {K' : ℝ × ℝ → ℝ}, Measurable K' →
      AEStronglyMeasurable (fun a => ∫ z : ℝ × ℝ, K' z * Set.indicator ((univ : Set ℝ) ×ˢ E) (fun b => |w b|) (a - z)) μ := by
    intro K' hK'
    let G_m : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun az =>
      K' az.2 * Set.indicator ((univ : Set ℝ) ×ˢ E) (fun b => |w₂ b|) (az.1 - az.2)
    have hF : Measurable G_m :=
      (hK'.comp measurable_snd).mul
        ((hw₂_meas.abs.indicator (MeasurableSet.univ.prod hE_meas)).comp (measurable_fst.sub measurable_snd))
    have hge : (fun a => ∫ z : ℝ × ℝ, K' z * Set.indicator ((univ : Set ℝ) ×ˢ E) (fun b => |w b|) (a - z)) =
        fun a => ∫ z : ℝ × ℝ, G_m (a, z) := by
      ext a; dsimp only [G_m]; refine integral_congr_ae ?_
      have hmp : MeasurePreserving (fun z : ℝ × ℝ => a - z) volume volume := Measure.measurePreserving_sub_left volume a
      filter_upwards [hmp.quasiMeasurePreserving.ae hw₀_ae_all] with z hz
      have habs_eq : Set.indicator ((univ : Set ℝ) ×ˢ E) (fun b => |w b|) (a - z) =
          Set.indicator ((univ : Set ℝ) ×ˢ E) (fun b => |w₂ b|) (a - z) := by
        by_cases hmem : (a - z) ∈ (univ : Set ℝ) ×ˢ E
        · rw [indicator_of_mem hmem, indicator_of_mem hmem]
          rw [indicator_of_mem hmem, indicator_of_mem hmem] at hz; rw [hz]
        · rw [indicator_of_notMem hmem, indicator_of_notMem hmem]
      rw [habs_eq]
    rw [hge]
    have hsm : StronglyMeasurable (Function.uncurry fun a z => G_m (a, z)) := hF.stronglyMeasurable
    exact hsm.integral_prod_right.aestronglyMeasurable
  have hFfar_meas : AEStronglyMeasurable F_far μ := (hconv_meas hKfar_meas).const_mul _
  have hFrem_meas : AEStronglyMeasurable F_rem μ := (hconv_meas hKrem_p.1).const_mul _
  have hFlead_meas : AEStronglyMeasurable F_lead μ :=
    aestronglyMeasurable_finset_sum_aux Finset.univ fun b _ => (hLead_b b).1
  have hFfar_sq : Integrable (fun a => F_far a ^ 2) μ ∧
      ∫ a, F_far a ^ 2 ∂μ ≤ ((2 : ℝ) ^ t * M_far * (∏ r : Fin t, B r) * W) ^ 2 := by
    have hrew : (fun a => F_far a ^ 2) = fun a => ((2 : ℝ) ^ t * (∏ r : Fin t, B r)) ^ 2 *
        (∫ z : ℝ × ℝ, K_far z * Set.indicator ((univ : Set ℝ) ×ˢ E) (fun b => |w b|) (a - z)) ^ 2 := by
      ext a; dsimp only [F_far]; ring
    rw [hrew]; refine ⟨hSchur_far.2.1.const_mul _, ?_⟩
    rw [integral_const_mul]
    calc ((2 : ℝ) ^ t * (∏ r : Fin t, B r)) ^ 2 * ∫ a, (∫ z, K_far z * Set.indicator ((univ : Set ℝ) ×ˢ E) (fun b => |w b|) (a - z)) ^ 2 ∂μ
        ≤ ((2 : ℝ) ^ t * (∏ r : Fin t, B r)) ^ 2 * (M_far ^ 2 * ∫ a, w a ^ 2 ∂μ) :=
          mul_le_mul_of_nonneg_left hSchur_far.2.2 (sq_nonneg _)
      _ ≤ ((2 : ℝ) ^ t * (∏ r : Fin t, B r)) ^ 2 * (M_far ^ 2 * W ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw_L2 (sq_nonneg _)) (sq_nonneg _)
      _ = ((2 : ℝ) ^ t * M_far * (∏ r : Fin t, B r) * W) ^ 2 := by ring
  have hFrem_sq : Integrable (fun a => F_rem a ^ 2) μ ∧
      ∫ a, F_rem a ^ 2 ∂μ ≤ (2 * π * M_K * ((t : ℝ) * (2 : ℝ) ^ t) * (∏ r : Fin t, B r) * W) ^ 2 := by
    have hrew : (fun a => F_rem a ^ 2) = fun a => (M_K * ((t : ℝ) * (2 : ℝ) ^ t * (∏ r : Fin t, B r))) ^ 2 *
        (∫ z : ℝ × ℝ, K_rem z * Set.indicator ((univ : Set ℝ) ×ˢ E) (fun b => |w b|) (a - z)) ^ 2 := by
      ext a; dsimp only [F_rem]; ring
    rw [hrew]; refine ⟨hSchur_rem.2.1.const_mul _, ?_⟩
    rw [integral_const_mul]
    calc (M_K * ((t : ℝ) * (2 : ℝ) ^ t * (∏ r : Fin t, B r))) ^ 2 * ∫ a, (∫ z, K_rem z * Set.indicator ((univ : Set ℝ) ×ˢ E) (fun b => |w b|) (a - z)) ^ 2 ∂μ
        ≤ (M_K * ((t : ℝ) * (2 : ℝ) ^ t * (∏ r : Fin t, B r))) ^ 2 * ((2 * π) ^ 2 * ∫ a, w a ^ 2 ∂μ) :=
          mul_le_mul_of_nonneg_left hSchur_rem.2.2 (sq_nonneg _)
      _ ≤ (M_K * ((t : ℝ) * (2 : ℝ) ^ t * (∏ r : Fin t, B r))) ^ 2 * ((2 * π) ^ 2 * W ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw_L2 (sq_nonneg _)) (sq_nonneg _)
      _ = (2 * π * M_K * ((t : ℝ) * (2 : ℝ) ^ t) * (∏ r : Fin t, B r) * W) ^ 2 := by ring
  have hFlead_abs_m : AEStronglyMeasurable (fun a => |F_lead a|) μ := hFlead_meas.norm
  have hFlead_abs_sq : Integrable (fun a => |F_lead a| ^ 2) μ := by simpa [sq_abs] using hFlead.1
  have hFlead_abs_le : ∫ a, |F_lead a| ^ 2 ∂μ ≤ ((2 : ℝ) ^ t * (2 * C_odd * M_K * (∏ r : Fin t, B r) * W)) ^ 2 := by
    simpa [sq_abs] using hFlead_le
  have hTot1 := integral_sq_add_le (by positivity) (by positivity)
    hFlead_abs_m hFrem_meas hFlead_abs_sq hFrem_sq.1 hFlead_abs_le hFrem_sq.2
  have hTot := integral_sq_add_le (by positivity) (by positivity)
    (hFlead_abs_m.add hFrem_meas) hFfar_meas hTot1.1 hFfar_sq.1 hTot1.2 hFfar_sq.2
  have hae_E : ∀ᵐ a : ℝ × ℝ ∂μ, a.2 ∈ E :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hE_meas)
  have hpt_bound : ∀ᵐ a : ℝ × ℝ ∂μ, |T_ε a| ≤ |F_lead a| + F_rem a + F_far a := by
    filter_upwards [hae_E, hSchur_far.1, hSchur_rem.1] with a haE hfar_i hrem_i
    exact odd_cz_multilin_pt_bound hlo hlt t hMK hK_meas hΦ_meas hΦ_bd hΦ_hom hK_near hB hg_cd hg_bd
      hw₂_meas hw₀_ae_all hε0 hε_lt haE hfar_i hrem_i
  have hT_sq_int : Integrable (fun a => T_ε a ^ 2) μ := by
    refine hTot.1.mono' (hT_meas.pow 2) ?_
    filter_upwards [hpt_bound] with a ha
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs (T_ε a)]
    exact pow_le_pow_left₀ (abs_nonneg _) ha 2
  refine ⟨hT_meas, hT_sq_int, ?_⟩
  have hB3_le : ((2 : ℝ) ^ t * (2 * C_odd * M_K * (∏ r : Fin t, B r) * W) +
        2 * π * M_K * ((t : ℝ) * (2 : ℝ) ^ t) * (∏ r : Fin t, B r) * W) +
        (2 : ℝ) ^ t * M_far * (∏ r : Fin t, B r) * W ≤
      C_cz * (M_K + M_far) * (4 : ℝ) ^ t * (∏ r : Fin t, B r) * W := by
    have h2_le_4 : (2 : ℝ) ^ t ≤ (4 : ℝ) ^ t := pow_le_pow_left₀ (by norm_num) (by norm_num) t
    have ht2_le_4 : (t : ℝ) * (2 : ℝ) ^ t ≤ (4 : ℝ) ^ t := by
      have ht_le_2 : (t : ℝ) ≤ (2 : ℝ) ^ t := by exact_mod_cast Nat.le_of_lt (Nat.lt_two_pow_self (n := t))
      calc (t : ℝ) * (2 : ℝ) ^ t ≤ (2 : ℝ) ^ t * (2 : ℝ) ^ t := mul_le_mul_of_nonneg_right ht_le_2 (by positivity)
        _ = (4 : ℝ) ^ t := by rw [← mul_pow]; norm_num
    dsimp only [C_cz]
    calc ((2 : ℝ) ^ t * (2 * C_odd * M_K * (∏ r : Fin t, B r) * W) +
            2 * π * M_K * ((t : ℝ) * (2 : ℝ) ^ t) * (∏ r : Fin t, B r) * W) +
            (2 : ℝ) ^ t * M_far * (∏ r : Fin t, B r) * W
        ≤ ((4 : ℝ) ^ t * (2 * C_odd * M_K * (∏ r : Fin t, B r) * W) +
            2 * π * M_K * (4 : ℝ) ^ t * (∏ r : Fin t, B r) * W) +
            (4 : ℝ) ^ t * M_far * (∏ r : Fin t, B r) * W := by gcongr
      _ ≤ (1 + 2 * C_odd + 2 * π) * (M_K + M_far) * (4 : ℝ) ^ t * (∏ r : Fin t, B r) * W := by
          have h1 : 0 ≤ M_K * (4 : ℝ) ^ t * (∏ r : Fin t, B r) * W := by positivity
          have h2 : 0 ≤ 2 * C_odd * M_far * (4 : ℝ) ^ t * (∏ r : Fin t, B r) * W := by positivity
          have h3 : 0 ≤ 2 * π * M_far * (4 : ℝ) ^ t * (∏ r : Fin t, B r) * W := by positivity
          nlinarith
  calc ∫ a, T_ε a ^ 2 ∂μ
      ≤ ∫ a, (|F_lead a| + F_rem a + F_far a) ^ 2 ∂μ := by
        refine integral_mono_ae hT_sq_int hTot.1 ?_
        filter_upwards [hpt_bound] with a ha
        rw [← sq_abs (T_ε a)]; exact pow_le_pow_left₀ (abs_nonneg _) ha 2
    _ ≤ (((2 : ℝ) ^ t * (2 * C_odd * M_K * (∏ r : Fin t, B r) * W) +
          2 * π * M_K * ((t : ℝ) * (2 : ℝ) ^ t) * (∏ r : Fin t, B r) * W) +
          (2 : ℝ) ^ t * M_far * (∏ r : Fin t, B r) * W) ^ 2 := hTot.2
    _ ≤ (C_cz * (M_K + M_far) * (4 : ℝ) ^ t * (∏ r : Fin t, B r) * W) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hB3_le 2

/-- Fatou lemma for `L²(μ)`: if `F_k → F` a.e. and `∫ F_k² ≤ M²` uniformly, then `∫ F² ≤ M²`. -/
private lemma integral_sq_le_of_tendsto_ae {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {F_seq : ℕ → α → ℝ} {F : α → ℝ} {M : ℝ} (_hM : 0 ≤ M)
    (hInt : ∀ k, Integrable (fun a => F_seq k a ^ 2) μ)
    (hL2 : ∀ k, ∫ a, F_seq k a ^ 2 ∂μ ≤ M ^ 2)
    (hF_meas : AEStronglyMeasurable F μ)
    (hTend : ∀ᵐ a ∂μ, Tendsto (fun k => F_seq k a) atTop (𝓝 (F a))) :
    Integrable (fun a => F a ^ 2) μ ∧ ∫ a, F a ^ 2 ∂μ ≤ M ^ 2 := by
  have hfatou : ∫⁻ a, ENNReal.ofReal (F a ^ 2) ∂μ ≤ ENNReal.ofReal (M ^ 2) := by
    have hlim_ae : ∀ᵐ a ∂μ, ENNReal.ofReal (F a ^ 2) =
        Filter.liminf (fun k => ENNReal.ofReal (F_seq k a ^ 2)) atTop := by
      filter_upwards [hTend] with a ha
      exact ((ENNReal.continuous_ofReal.comp (continuous_pow 2)).continuousAt.tendsto.comp ha).liminf_eq.symm
    calc ∫⁻ a, ENNReal.ofReal (F a ^ 2) ∂μ
        = ∫⁻ a, Filter.liminf (fun k => ENNReal.ofReal (F_seq k a ^ 2)) atTop ∂μ := lintegral_congr_ae hlim_ae
      _ ≤ Filter.liminf (fun k => ∫⁻ a, ENNReal.ofReal (F_seq k a ^ 2) ∂μ) atTop :=
          lintegral_liminf_le' fun k => (ENNReal.continuous_ofReal.comp_aestronglyMeasurable
            (hInt k).aestronglyMeasurable).aemeasurable
      _ ≤ ENNReal.ofReal (M ^ 2) := by
          refine Filter.liminf_le_of_le (by isBoundedDefault) (fun b hb => ?_)
          rcases Filter.eventually_atTop.1 hb with ⟨k, hk⟩
          have hlk : ∫⁻ a, ENNReal.ofReal (F_seq k a ^ 2) ∂μ = ENNReal.ofReal (∫ a, F_seq k a ^ 2 ∂μ) :=
            (ofReal_integral_eq_lintegral_ofReal (hInt k) (Eventually.of_forall fun _ => sq_nonneg _)).symm
          exact (hk k le_rfl).trans (hlk.le.trans (ENNReal.ofReal_le_ofReal (hL2 k)))
  have hF_sq_int : Integrable (fun a => F a ^ 2) μ := by
    refine ⟨hF_meas.pow 2, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => sq_nonneg _)]
    exact lt_of_le_of_lt hfatou ENNReal.ofReal_lt_top
  refine ⟨hF_sq_int, ?_⟩
  have hEq := ofReal_integral_eq_lintegral_ofReal hF_sq_int (Eventually.of_forall fun _ => sq_nonneg _)
  rw [← ENNReal.ofReal_le_ofReal_iff (sq_nonneg M), hEq]
  exact hfatou

/-! ### Section 2: Multilinear Potential Kernel, 1D IBP in `z.1`, and Uniform Smooth Bounds -/

/-- Multilinear kernel integral (degree `t : ℕ`; `t = 0` is the `Z = 0` operator `2π Tcut d 0 w`,
`t = n + 1` with `g _ = Z` is `2π` times the `n`-th Legendre series term of `Tcut d Z w - Tcut d 0 w`). -/
def multilinKern (ϱ : GevreyBump) (d lo hi : ℝ) {t : ℕ}
    (g : Fin t → ℝ × ℝ → ℝ) (w : ℝ × ℝ → ℝ) (a : ℝ × ℝ) : ℝ :=
  ∫ z in (univ : Set ℝ) ×ˢ Icc (-(2 * hi)) (2 * hi),
    (ϱ.toFun (z.1 / d) * K1 t z) * (∏ r : Fin t, (g r a - g r (a - z))) *
      Set.indicator ((univ : Set ℝ) ×ˢ cylE lo hi) w (a - z)

private lemma gevreyBump_zero_of_ge_one (ϱ : GevreyBump) {s : ℝ} (hs : 1 ≤ |s|) :
    ϱ.toFun s = 0 := by
  obtain ⟨r, hr, hsupp⟩ := ϱ.support
  exact hsupp s (hr.le.trans hs)

private lemma gevreyBump_deriv_props_aux (ϱ : GevreyBump) :
    (∀ s : ℝ, |s| < 1 / 2 → deriv ϱ.toFun s = 0) ∧
    (∀ s : ℝ, 1 ≤ |s| → deriv ϱ.toFun s = 0) ∧
    ∃ M ≥ 0, ∀ s : ℝ, |deriv ϱ.toFun s| ≤ M := by
  have h1 : ∀ s : ℝ, |s| < 1 / 2 → deriv ϱ.toFun s = 0 := fun s hs => by
    have hev : ϱ.toFun =ᶠ[𝓝 s] fun _ => (1 : ℝ) := by
      have hopen : IsOpen {t : ℝ | |t| < 1 / 2} := isOpen_lt continuous_abs continuous_const
      filter_upwards [hopen.mem_nhds hs] with t ht using ϱ.one t ht.le
    rw [hev.deriv_eq, deriv_const]
  have h2 : ∀ s : ℝ, 1 ≤ |s| → deriv ϱ.toFun s = 0 := fun s hs => by
    obtain ⟨r, hr, hsupp⟩ := ϱ.support
    have hev : ϱ.toFun =ᶠ[𝓝 s] fun _ => (0 : ℝ) := by
      have hopen : IsOpen {t : ℝ | r < |t|} := isOpen_lt continuous_const continuous_abs
      filter_upwards [hopen.mem_nhds (lt_of_lt_of_le hr hs)] with t ht using hsupp t ht.le
    rw [hev.deriv_eq, deriv_const]
  obtain ⟨M0, hM0⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (-1) 1) (ϱ.smooth.continuous_deriv (by simp)).continuousOn
  refine ⟨h1, h2, max M0 0, le_max_right _ _, fun s => ?_⟩
  by_cases hs : |s| ≤ 1
  · have hmem : s ∈ Icc (-1) 1 := abs_le.1 hs
    have hbd := hM0 s hmem
    rw [Real.norm_eq_abs] at hbd
    exact hbd.trans (le_max_left _ _)
  · push Not at hs; rw [h2 s hs.le, abs_zero]; exact le_max_right _ _

private lemma velKern2_far_bound_aux (ϱ : GevreyBump) {lo hi d Mϱ' : ℝ}
    (hlo : 0 < lo) (hlt : lo < hi) (hd : 4 * (hi + 1) ≤ d)
    (hϱ'_lt : ∀ s, |s| < 1 / 2 → deriv ϱ.toFun s = 0)
    (hϱ'_ge : ∀ s, 1 ≤ |s| → deriv ϱ.toFun s = 0)
    (hMϱ'_nn : 0 ≤ Mϱ') (hMϱ' : ∀ s, |deriv ϱ.toFun s| ≤ Mϱ') (t : ℕ) :
    let r₀ := bandRad lo
    let S : Set (ℝ × ℝ) := (univ : Set ℝ) ×ˢ Icc (-(2 * hi)) (2 * hi)
    let K : ℝ × ℝ → ℝ := fun z =>
      (d⁻¹ * deriv ϱ.toFun (z.1 / d)) * K1 t z + ϱ.toFun (z.1 / d) * K2 t z
    ∫ z in S ∩ {z | r₀ ≤ rad z}, |K z| ≤
      16 * Mϱ' * hi + (3 * (t : ℝ) + 1) * r₀⁻¹ ^ t * (8 * hi / r₀ ^ 2 + 8 * hi) := by
  intro r₀ S K
  have hhi_pos : 0 < hi := hlo.trans hlt
  have hr₀_pos : 0 < r₀ := bandRad_pos hlo
  have hd_pos : 0 < d := by linarith
  have hd_ge2 : 2 ≤ d := by linarith
  have hrad_m : Measurable rad :=
    (Real.continuous_sqrt.comp ((continuous_fst.pow 2).add (continuous_snd.pow 2))).measurable
  have hSf_m : MeasurableSet (S ∩ {z | r₀ ≤ rad z}) :=
    (MeasurableSet.univ.prod measurableSet_Icc).inter (measurableSet_le measurable_const hrad_m)
  obtain ⟨_, _, hK2_p⟩ := velKern2_props ϱ hlo hlt hd t
  have hfar := integrable_inv_rad_sq_far hr₀_pos hhi_pos
  -- Term 1: `|(d⁻¹ * ϱ'(z.1/d)) * K1 t z| ≤ 1_{|z.1| ≤ d} * (2 * Mϱ' / d)` on `S ∩ {r₀ ≤ rad z}`!
  let B1 : ℝ × ℝ → ℝ := Set.indicator (Icc (-d) d ×ˢ Icc (-(2 * hi)) (2 * hi)) (fun _ => 2 * Mϱ' / d)
  have hB1_vol : volume (Icc (-d) d ×ˢ Icc (-(2 * hi)) (2 * hi)) < ⊤ := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_lt_top measure_Icc_lt_top measure_Icc_lt_top
  have hB1_int : Integrable B1 volume :=
    (integrable_indicator_iff (measurableSet_Icc.prod measurableSet_Icc)).2
      (integrableOn_const (hs := hB1_vol.ne))
  have hB1_le : ∫ z in S ∩ {z | r₀ ≤ rad z}, B1 z ≤ 16 * Mϱ' * hi := by
    calc ∫ z in S ∩ {z | r₀ ≤ rad z}, B1 z
        ≤ ∫ z, B1 z := setIntegral_le_integral hB1_int (Eventually.of_forall fun z =>
            indicator_nonneg (fun _ _ => by positivity) z)
      _ = (volume (Icc (-d) d ×ˢ Icc (-(2 * hi)) (2 * hi))).toReal * (2 * Mϱ' / d) := by
          dsimp only [B1]; rw [integral_indicator (measurableSet_Icc.prod measurableSet_Icc),
            setIntegral_const, smul_eq_mul, Measure.real_def]
      _ = (2 * d * (4 * hi)) * (2 * Mϱ' / d) := by
          rw [Measure.volume_eq_prod, Measure.prod_prod, ENNReal.toReal_mul, Real.volume_Icc, Real.volume_Icc,
            ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal (by linarith)]; ring
      _ = 16 * Mϱ' * hi := by field_simp [hd_pos.ne']; ring
  have hdom : ∀ z ∈ S ∩ {z | r₀ ≤ rad z},
      |K z| ≤ B1 z + (3 * (t : ℝ) + 1) * r₀⁻¹ ^ t * (rad z)⁻¹ ^ 2 := fun z hz => by
    have hz_ne : z ≠ 0 := by intro h0; subst h0; simp [rad] at hz; linarith [hz.2]
    have hK_tri : |K z| ≤ |(d⁻¹ * deriv ϱ.toFun (z.1 / d)) * K1 t z| + |ϱ.toFun (z.1 / d) * K2 t z| :=
      abs_add_le _ _
    have ht1 : |(d⁻¹ * deriv ϱ.toFun (z.1 / d)) * K1 t z| ≤ B1 z := by
      by_cases h1 : |z.1 / d| < 1 / 2
      · rw [hϱ'_lt _ h1, mul_zero, zero_mul, abs_zero]
        exact indicator_nonneg (fun _ _ => by positivity) z
      · by_cases h2 : 1 ≤ |z.1 / d|
        · rw [hϱ'_ge _ h2, mul_zero, zero_mul, abs_zero]
          exact indicator_nonneg (fun _ _ => by positivity) z
        · push Not at h1 h2
          have hz1_ge : d / 2 ≤ |z.1| := by
            rw [abs_div, abs_of_pos hd_pos, le_div_iff₀ hd_pos] at h1; linarith
          have hz1_le : |z.1| ≤ d := by
            rw [abs_div, abs_of_pos hd_pos, div_lt_iff₀ hd_pos] at h2; linarith
          have hrad_ge1 : 1 ≤ rad z := by
            have hz1_rad : |z.1| ≤ rad z := Real.le_sqrt_of_sq_le (by rw [sq_abs]; linarith [sq_nonneg z.2])
            linarith
          have hrad_inv_le1 : (rad z)⁻¹ ≤ 1 := (inv_le_one₀ (by linarith)).2 hrad_ge1
          have hK1_le : |K1 t z| ≤ 1 := by
            calc |K1 t z| ≤ (rad z)⁻¹ ^ (t + 1) := abs_K1_le t hz_ne
              _ ≤ 1 ^ (t + 1) := pow_le_pow_left₀ (inv_nonneg.2 (rad_nonneg z)) hrad_inv_le1 _
              _ = 1 := one_pow _
          have hmem : z ∈ Icc (-d) d ×ˢ Icc (-(2 * hi)) (2 * hi) := ⟨abs_le.1 hz1_le, hz.1.2⟩
          dsimp only [B1]; rw [indicator_of_mem hmem, abs_mul, abs_mul, abs_of_pos (inv_pos.2 hd_pos)]
          calc d⁻¹ * |deriv ϱ.toFun (z.1 / d)| * |K1 t z|
              ≤ d⁻¹ * Mϱ' * 1 := mul_le_mul (mul_le_mul_of_nonneg_left (hMϱ' _) (inv_nonneg.2 hd_pos.le)) hK1_le (abs_nonneg _) (by positivity)
            _ = Mϱ' / d := by rw [div_eq_mul_inv]; ring
            _ ≤ 2 * Mϱ' / d := by
                have hnn : 0 ≤ Mϱ' / d := by positivity
                rw [show 2 * Mϱ' / d = 2 * (Mϱ' / d) by ring]; linarith
    have ht2 : |ϱ.toFun (z.1 / d) * K2 t z| ≤ (3 * (t : ℝ) + 1) * r₀⁻¹ ^ t * (rad z)⁻¹ ^ 2 := by
      rw [abs_mul, abs_of_nonneg (ϱ.range _).1]
      have hK2 := abs_K2_le t hz_ne
      have hpow : (rad z)⁻¹ ^ (t + 2) ≤ r₀⁻¹ ^ t * (rad z)⁻¹ ^ 2 := by
        rw [pow_add]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (inv_nonneg.2 (rad_nonneg z)) (inv_anti₀ hr₀_pos hz.2) t) (sq_nonneg _)
      calc ϱ.toFun (z.1 / d) * |K2 t z| ≤ 1 * ((3 * (t : ℝ) + 1) * (rad z)⁻¹ ^ (t + 2)) :=
            mul_le_mul (ϱ.range _).2 hK2 (abs_nonneg _) zero_le_one
        _ ≤ (3 * (t : ℝ) + 1) * (r₀⁻¹ ^ t * (rad z)⁻¹ ^ 2) := by
            rw [one_mul]; exact mul_le_mul_of_nonneg_left hpow (by positivity)
        _ = (3 * (t : ℝ) + 1) * r₀⁻¹ ^ t * (rad z)⁻¹ ^ 2 := by ring
    linarith
  have hsum_int : IntegrableOn (fun z => B1 z + (3 * (t : ℝ) + 1) * r₀⁻¹ ^ t * (rad z)⁻¹ ^ 2)
      (S ∩ {z | r₀ ≤ rad z}) volume :=
    hB1_int.integrableOn.add (hfar.1.const_mul _)
  calc ∫ z in S ∩ {z | r₀ ≤ rad z}, |K z|
      ≤ ∫ z in S ∩ {z | r₀ ≤ rad z}, (B1 z + (3 * (t : ℝ) + 1) * r₀⁻¹ ^ t * (rad z)⁻¹ ^ 2) :=
        integral_mono_ae hK2_p.2.2.2.2.2.2.2.2.1.norm hsum_int
          (by filter_upwards [ae_restrict_mem hSf_m] with z hz using hdom z hz)
    _ = (∫ z in S ∩ {z | r₀ ≤ rad z}, B1 z) +
          (3 * (t : ℝ) + 1) * r₀⁻¹ ^ t * ∫ z in S ∩ {z | r₀ ≤ rad z}, (rad z)⁻¹ ^ 2 := by
        rw [integral_add hB1_int.integrableOn (hfar.1.const_mul _), integral_const_mul]
    _ ≤ 16 * Mϱ' * hi + (3 * (t : ℝ) + 1) * r₀⁻¹ ^ t * (8 * hi / r₀ ^ 2 + 8 * hi) :=
        add_le_add hB1_le (mul_le_mul_of_nonneg_left hfar.2 (by positivity))

private lemma hasDerivAt_fst_of_contDiff {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ (1 : ℕ) f) (a : ℝ × ℝ) :
    HasDerivAt (fun x : ℝ => f (x, a.2)) (dxyAux 1 0 f a) a.1 := by
  have h1 : HasDerivAt (fun x : ℝ => f (x, a.2)) (fderiv ℝ f a (1, 0)) a.1 := by
    simpa [Function.comp_def] using
      (hf.differentiable (by simp) a).hasFDerivAt.comp_hasDerivAt a.1
        ((hasDerivAt_id a.1).prodMk (hasDerivAt_const a.1 a.2))
  have h2 : dxyAux 1 0 f a = fderiv ℝ f a (1, 0) := by
    dsimp only [dxyAux]; rw [iteratedFDeriv_one_apply]
    congr 1
  rwa [h2]

private lemma abs_dxyAux10_le {f : ℝ × ℝ → ℝ} {B : ℝ}
    (hf : ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ 1 f q‖ ≤ B) (a : ℝ × ℝ) :
    |dxyAux 1 0 f a| ≤ B := by
  dsimp only [dxyAux]; rw [← Real.norm_eq_abs]
  have h1 := (iteratedFDeriv ℝ 1 f a).le_opNorm (fun _ : Fin 1 => ((1 : ℝ), (0 : ℝ)))
  have h2 : (∏ _l : Fin 1, ‖((1 : ℝ), (0 : ℝ))‖) = 1 := by simp [Prod.norm_def]
  have h3 : (fun l : Fin (1 + 0) => if (l : ℕ) < 1 then ((1 : ℝ), (0 : ℝ)) else (0, 1)) =
      fun _ => ((1 : ℝ), (0 : ℝ)) := by ext l <;> simp
  rw [h3]; exact (h1.trans (by rw [h2, mul_one])).trans (hf a)

private lemma abs_sub_le_global {g : ℝ × ℝ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hg_cd : ContDiff ℝ (2 : ℕ) g) (hg_bd : ∀ l ≤ 2, ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ l g q‖ ≤ B)
    (a z : ℝ × ℝ) :
    |g a - g (a - z)| ≤ 2 * B * min 1 (rad z) := by
  have h0 : ∀ q, |g q| ≤ B := fun q => by
    simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hg_bd 0 (Nat.zero_le 2) q
  have h1 : |g a - g (a - z)| ≤ 2 * B := (abs_sub _ _).trans (by linarith [h0 a, h0 (a - z)])
  have h2 : |g a - g (a - z)| ≤ B * ‖z‖ := by
    have hdiff : ∀ q, ‖fderiv ℝ g q‖ ≤ B := fun q => by
      simpa [norm_iteratedFDeriv_one] using hg_bd 1 (by norm_num) q
    have hlip := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (s := univ)
      (fun q _ => (hg_cd.differentiable (by simp) q)) (fun q _ => hdiff q) convex_univ (mem_univ (a - z)) (mem_univ a)
    simpa [Real.norm_eq_abs, sub_sub_cancel] using hlip
  have hnorm_le_rad : ‖z‖ ≤ rad z := by
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    exact max_le (Real.le_sqrt_of_sq_le (by rw [sq_abs]; linarith [sq_nonneg z.2]))
      (Real.le_sqrt_of_sq_le (by rw [sq_abs]; linarith [sq_nonneg z.1]))
  rcases le_total 1 (rad z) with hge | hle
  · rw [min_eq_left hge, mul_one]; exact h1
  · rw [min_eq_right hle]
    calc |g a - g (a - z)| ≤ B * ‖z‖ := h2
      _ ≤ B * rad z := mul_le_mul_of_nonneg_left hnorm_le_rad hB
      _ ≤ 2 * B * rad z := by nlinarith [rad_nonneg z]

private lemma abs_dxy10_sub_le_global {g : ℝ × ℝ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hg_cd : ContDiff ℝ (2 : ℕ) g) (hg_bd : ∀ l ≤ 2, ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ l g q‖ ≤ B)
    (a z : ℝ × ℝ) :
    |dxyAux 1 0 g a - dxyAux 1 0 g (a - z)| ≤ 2 * B * min 1 (rad z) := by
  have h0 : ∀ q, |dxyAux 1 0 g q| ≤ B := fun q => abs_dxyAux10_le (hg_bd 1 (by norm_num)) q
  have h1 : |dxyAux 1 0 g a - dxyAux 1 0 g (a - z)| ≤ 2 * B :=
    (abs_sub _ _).trans (by linarith [h0 a, h0 (a - z)])
  have hcd1 : ContDiff ℝ (1 : ℕ) (dxyAux 1 0 g) := by
    simpa using dxyAux_contDiff (i := 1) (j := 0) (m := 2) (by norm_num) hg_cd
  have hfd_bd : ∀ q : ℝ × ℝ, ‖fderiv ℝ (dxyAux 1 0 g) q‖ ≤ B := fun q => by
    have hcomp : dxyAux 1 0 g = (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 => ℝ × ℝ) ℝ (fun _ => (1, 0))) ∘
        (iteratedFDeriv ℝ 1 g) := by
      ext p; dsimp only [dxyAux, Function.comp_apply, ContinuousMultilinearMap.apply_apply]
      congr 1; ext l <;> simp
    rw [hcomp]
    have hL_norm : ‖ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 => ℝ × ℝ) ℝ (fun _ => ((1 : ℝ), (0 : ℝ)))‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun m => ?_
      simpa [Prod.norm_def] using m.le_opNorm (fun _ : Fin 1 => ((1 : ℝ), (0 : ℝ)))
    have hdiff_it : DifferentiableAt ℝ (iteratedFDeriv ℝ 1 g) q :=
      (hg_cd.differentiable_iteratedFDeriv (by norm_num : (1 : WithTop ℕ∞) < (2 : ℕ))) q
    rw [fderiv_comp q (ContinuousLinearMap.differentiableAt _) hdiff_it, ContinuousLinearMap.fderiv]
    calc ‖(ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 => ℝ × ℝ) ℝ (fun _ => ((1 : ℝ), (0 : ℝ)))).comp
            (fderiv ℝ (iteratedFDeriv ℝ 1 g) q)‖
        ≤ ‖ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 => ℝ × ℝ) ℝ (fun _ => ((1 : ℝ), (0 : ℝ)))‖ *
            ‖fderiv ℝ (iteratedFDeriv ℝ 1 g) q‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * ‖iteratedFDeriv ℝ 2 g q‖ := by
          rw [← norm_fderiv_iteratedFDeriv]
          exact mul_le_mul hL_norm le_rfl (norm_nonneg _) zero_le_one
      _ ≤ B := by rw [one_mul]; exact hg_bd 2 le_rfl q
  have h2 : |dxyAux 1 0 g a - dxyAux 1 0 g (a - z)| ≤ B * ‖z‖ := by
    have hlip := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (s := univ)
      (fun q _ => hcd1.differentiable (by simp) q) (fun q _ => hfd_bd q) convex_univ (mem_univ (a - z)) (mem_univ a)
    simpa [Real.norm_eq_abs, sub_sub_cancel] using hlip
  have hnorm_le_rad : ‖z‖ ≤ rad z := by
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    exact max_le (Real.le_sqrt_of_sq_le (by rw [sq_abs]; linarith [sq_nonneg z.2]))
      (Real.le_sqrt_of_sq_le (by rw [sq_abs]; linarith [sq_nonneg z.1]))
  rcases le_total 1 (rad z) with hge | hle
  · rw [min_eq_left hge, mul_one]; exact h1
  · rw [min_eq_right hle]
    calc |dxyAux 1 0 g a - dxyAux 1 0 g (a - z)| ≤ B * ‖z‖ := h2
      _ ≤ B * rad z := mul_le_mul_of_nonneg_left hnorm_le_rad hB
      _ ≤ 2 * B * rad z := by nlinarith [rad_nonneg z]

private lemma integrable_inv_rad_compact_strip {d hi : ℝ} (_hd : 0 < d) (_hhi : 0 < hi) :
    IntegrableOn (fun z : ℝ × ℝ => (rad z)⁻¹) (Icc (-d) d ×ˢ Icc (-(2 * hi)) (2 * hi)) volume := by
  let R : ℝ := max 1 (max d (2 * hi))
  have hR1 : 1 ≤ R := le_max_left _ _
  have hdom := (SmoothVel.integrable_strip_env (R := R) hR1).1
  let Bbox : Set (ℝ × ℝ) := Icc (-d) d ×ˢ Icc (-(2 * hi)) (2 * hi)
  have hsub : Bbox ⊆ (univ : Set ℝ) ×ˢ Icc (-R) R :=
    Set.prod_mono (subset_univ _) (Icc_subset_Icc (by linarith [le_max_right d (2 * hi), le_max_right 1 (max d (2 * hi))])
      ((le_max_right d (2 * hi)).trans (le_max_right 1 (max d (2 * hi)))))
  have hdom_box : IntegrableOn (fun z : ℝ × ℝ => if rad z ≤ 1 then (rad z)⁻¹ else if |z.1| ≤ 1 then 1 else (|z.1| ^ 2)⁻¹)
      Bbox volume := hdom.mono_set hsub
  have hconst_box : IntegrableOn (fun _ : ℝ × ℝ => (1 : ℝ)) Bbox volume :=
    integrableOn_const (hs := by
      rw [Measure.volume_eq_prod, Measure.prod_prod]
      exact (ENNReal.mul_lt_top measure_Icc_lt_top measure_Icc_lt_top).ne)
  have hrad_m : Measurable rad :=
    (Real.continuous_sqrt.comp ((continuous_fst.pow 2).add (continuous_snd.pow 2))).measurable
  refine (hdom_box.add hconst_box).mono' hrad_m.inv.aestronglyMeasurable.restrict (Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.2 (rad_nonneg z))]
  simp only [Pi.add_apply]
  by_cases h1 : rad z ≤ 1
  · simp only [h1, ↓reduceIte]; linarith
  · push Not at h1
    have hinv1 : (rad z)⁻¹ ≤ 1 := (inv_le_one₀ (by linarith)).2 h1.le
    have hnn : 0 ≤ (if rad z ≤ 1 then (rad z)⁻¹ else if |z.1| ≤ 1 then 1 else (|z.1| ^ 2)⁻¹) := by
      split_ifs
      · exact inv_nonneg.2 (rad_nonneg z)
      · exact zero_le_one
      · positivity
    linarith

private lemma hasDerivAt_finset_prod_aux {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {f : ι → ℝ → ℝ} {f' : ι → ℝ} {x : ℝ} (hf : ∀ r ∈ s, HasDerivAt (f r) (f' r) x) :
    HasDerivAt (fun x' => ∏ r ∈ s, f r x') (∑ r ∈ s, f' r * ∏ j ∈ s.erase r, f j x) x := by
  induction s using Finset.induction_on with
  | empty => simp [hasDerivAt_const]
  | @insert a s ha ih =>
    have hfun : (fun x' => ∏ r ∈ insert a s, f r x') = fun x' => f a x' * ∏ r ∈ s, f r x' := by
      ext x'; exact Finset.prod_insert ha
    rw [hfun]
    have hd := (hf a (Finset.mem_insert_self a s)).mul (ih fun r hr => hf r (Finset.mem_insert_of_mem hr))
    refine hd.congr_deriv ?_
    rw [Finset.sum_insert ha, Finset.erase_insert ha, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun r hr => ?_
    have hne : a ≠ r := fun h => ha (h ▸ hr)
    rw [Finset.erase_insert_of_ne hne, Finset.prod_insert (by simp [ha])]; ring

/-- Direct `x`-differentiation under the integral sign for `multilinKern` when `w` is `C¹` and bounded
with bounded `x`-derivative on `ℝ × Icc (-hi) hi`. Valid for EVERY `a ∈ ℝ × ℝ`! -/
private lemma hasDerivAt_multilinKern_direct (ϱ : GevreyBump) {lo hi d : ℝ}
    (hlo : 0 < lo) (hlt : lo < hi) (hd : 4 * (hi + 1) ≤ d)
    {t : ℕ} {g : Fin t → ℝ × ℝ → ℝ} {B : Fin t → ℝ} (hB : ∀ r, 0 ≤ B r)
    (hg_cd : ∀ r, ContDiff ℝ (2 : ℕ) (g r))
    (hg_bd : ∀ r, ∀ l ≤ 2, ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ l (g r) q‖ ≤ B r)
    {w : ℝ × ℝ → ℝ} {Mw : ℝ} (hMw : 0 ≤ Mw) (hw_cd : ContDiff ℝ (1 : ℕ) w)
    (hw_bd : ∀ q : ℝ × ℝ, |w q| ≤ Mw ∧ |dxyAux 1 0 w q| ≤ Mw) (a : ℝ × ℝ) :
    let S : Set (ℝ × ℝ) := (univ : Set ℝ) ×ˢ Icc (-(2 * hi)) (2 * hi)
    let E : Set ℝ := cylE lo hi
    HasDerivAt (fun x : ℝ => multilinKern ϱ d lo hi g w (x, a.2))
      (∫ z in S, (ϱ.toFun (z.1 / d) * K1 t z) *
        ((∑ s : Fin t, (dxyAux 1 0 (g s) a - dxyAux 1 0 (g s) (a - z)) *
            ∏ r ∈ Finset.univ.erase s, (g r a - g r (a - z))) *
            Set.indicator ((univ : Set ℝ) ×ˢ E) w (a - z) +
          (∏ r : Fin t, (g r a - g r (a - z))) *
            Set.indicator ((univ : Set ℝ) ×ˢ E) (dxyAux 1 0 w) (a - z))) a.1 := by
  intro S E
  have hhi_pos : 0 < hi := hlo.trans hlt
  have hd_pos : 0 < d := by linarith
  have hE_meas : MeasurableSet E := measurableSet_Icc.union measurableSet_Icc
  have hS_meas : MeasurableSet S := MeasurableSet.univ.prod measurableSet_Icc
  have hrad_m : Measurable rad :=
    (Real.continuous_sqrt.comp ((continuous_fst.pow 2).add (continuous_snd.pow 2))).measurable
  have hae0 : ∀ᵐ z : ℝ × ℝ ∂(volume.restrict S), z ≠ (0, 0) :=
    ae_restrict_of_ae (mem_ae_iff.2 (by simp [Set.compl_ofPred, measure_singleton]))
  have hK1_m : Measurable (fun z : ℝ × ℝ => ϱ.toFun (z.1 / d) * K1 t z) := by
    have hunit_m : Measurable unitDir := by
      unfold unitDir
      exact ((Complex.continuous_ofReal.comp continuous_snd.neg).add
        (continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst))).measurable.div
        (Complex.continuous_ofReal.measurable.comp hrad_m)
    have hL_m : Measurable (Lpoly t) := by
      unfold Lpoly
      refine Finset.measurable_sum _ fun j _ => measurable_const.mul ?_
      exact Complex.continuous_re.measurable.comp
        ((hunit_m.pow_const j).mul ((Complex.continuous_conj.measurable.comp hunit_m).pow_const (t - j)))
    exact (ϱ.smooth.continuous.measurable.comp (measurable_fst.div_const d)).mul
      ((hrad_m.inv.pow_const (t + 1)).mul hL_m)
  let F : ℝ → ℝ × ℝ → ℝ := fun x z =>
    (ϱ.toFun (z.1 / d) * K1 t z) * (∏ r : Fin t, (g r (x, a.2) - g r (x - z.1, a.2 - z.2))) *
      Set.indicator ((univ : Set ℝ) ×ˢ E) w (x - z.1, a.2 - z.2)
  let F' : ℝ → ℝ × ℝ → ℝ := fun x z =>
    (ϱ.toFun (z.1 / d) * K1 t z) *
      ((∑ s : Fin t, (dxyAux 1 0 (g s) (x, a.2) - dxyAux 1 0 (g s) (x - z.1, a.2 - z.2)) *
          ∏ r ∈ Finset.univ.erase s, (g r (x, a.2) - g r (x - z.1, a.2 - z.2))) *
          Set.indicator ((univ : Set ℝ) ×ˢ E) w (x - z.1, a.2 - z.2) +
        (∏ r : Fin t, (g r (x, a.2) - g r (x - z.1, a.2 - z.2))) *
          Set.indicator ((univ : Set ℝ) ×ˢ E) (dxyAux 1 0 w) (x - z.1, a.2 - z.2))
  let C_b : ℝ := ((t : ℝ) + 1) * (2 : ℝ) ^ t * (∏ r : Fin t, B r) * Mw
  have hCb_nn : 0 ≤ C_b := by
    dsimp only [C_b]; have : 0 ≤ ∏ r : Fin t, B r := Finset.prod_nonneg fun r _ => hB r; positivity
  let bound : ℝ × ℝ → ℝ := Set.indicator (Icc (-d) d ×ˢ Icc (-(2 * hi)) (2 * hi)) (fun z => C_b * (rad z)⁻¹)
  have hbound_int : IntegrableOn bound S volume := by
    have h1 := ((integrable_inv_rad_compact_strip hd_pos hhi_pos).const_mul C_b)
    exact ((integrable_indicator_iff (measurableSet_Icc.prod measurableSet_Icc)).2 h1).integrableOn
  have hF_meas : ∀ x : ℝ, AEStronglyMeasurable (F x) (volume.restrict S) := fun x => by
    have hm : Measurable (F x) :=
      ((hK1_m.mul (Finset.measurable_prod _ fun r _ =>
        measurable_const.sub ((hg_cd r).continuous.comp ((continuous_const.sub continuous_fst).prodMk (continuous_const.sub continuous_snd))).measurable)).mul
        ((hw_cd.continuous.measurable.indicator (MeasurableSet.univ.prod hE_meas)).comp
          ((measurable_const.sub measurable_fst).prodMk (measurable_const.sub measurable_snd))))
    exact hm.aestronglyMeasurable
  have hF'_meas : AEStronglyMeasurable (F' a.1) (volume.restrict S) := by
    have hdxy_w_cont : Continuous (dxyAux 1 0 w) := (dxyAux_contDiff (m := 1) le_rfl hw_cd).continuous
    have hm : Measurable (F' a.1) :=
      hK1_m.mul
        (((Finset.measurable_sum _ fun s _ =>
            (measurable_const.sub ((dxyAux_contDiff (m := 2) (by norm_num) (hg_cd s)).continuous.comp
              ((continuous_const.sub continuous_fst).prodMk (continuous_const.sub continuous_snd))).measurable).mul
            (Finset.measurable_prod _ fun r _ =>
              measurable_const.sub ((hg_cd r).continuous.comp
                ((continuous_const.sub continuous_fst).prodMk (continuous_const.sub continuous_snd))).measurable)).mul
          ((hw_cd.continuous.measurable.indicator (MeasurableSet.univ.prod hE_meas)).comp
            ((measurable_const.sub measurable_fst).prodMk (measurable_const.sub measurable_snd)))).add
        ((Finset.measurable_prod _ fun r _ =>
            measurable_const.sub ((hg_cd r).continuous.comp
              ((continuous_const.sub continuous_fst).prodMk (continuous_const.sub continuous_snd))).measurable).mul
          ((hdxy_w_cont.measurable.indicator (MeasurableSet.univ.prod hE_meas)).comp
            ((measurable_const.sub measurable_fst).prodMk (measurable_const.sub measurable_snd)))))
    exact hm.aestronglyMeasurable
  have hK1_bound : ∀ z : ℝ × ℝ, z ≠ 0 → |ϱ.toFun (z.1 / d) * K1 t z| * (min 1 (rad z)) ^ t ≤
      (if z.1 ∈ Icc (-d) d then (rad z)⁻¹ else 0) := fun z hne => by
    by_cases hz1 : z.1 ∈ Icc (-d) d
    · simp only [hz1, ↓reduceIte]
      rw [abs_mul, abs_of_nonneg (ϱ.range _).1]
      have h1 : ϱ.toFun (z.1 / d) * |K1 t z| ≤ (rad z)⁻¹ ^ (t + 1) :=
        (mul_le_mul (ϱ.range _).2 (abs_K1_le t hne) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
      have h2 : (min 1 (rad z)) ^ t ≤ rad z ^ t :=
        pow_le_pow_left₀ (le_min zero_le_one (rad_nonneg z)) (min_le_right _ _) t
      calc ϱ.toFun (z.1 / d) * |K1 t z| * min 1 (rad z) ^ t
          ≤ (rad z)⁻¹ ^ (t + 1) * rad z ^ t :=
            mul_le_mul h1 h2 (pow_nonneg (le_min zero_le_one (rad_nonneg z)) t)
              (pow_nonneg (inv_nonneg.2 (rad_nonneg z)) (t + 1))
        _ = (rad z)⁻¹ := by
            rw [pow_succ', mul_assoc, ← mul_pow, inv_mul_cancel₀ (rad_pos hne).ne', one_pow, mul_one]
    · simp only [hz1, ↓reduceIte]
      have hge1 : 1 ≤ |z.1 / d| := by
        rw [abs_div, abs_of_pos hd_pos, one_le_div hd_pos]
        by_contra hlt'; push Not at hlt'; exact hz1 (abs_le.1 hlt'.le)
      rw [gevreyBump_zero_of_ge_one ϱ hge1, zero_mul, abs_zero, zero_mul]
  have hF_int : IntegrableOn (F a.1) S volume := by
    refine hbound_int.mono' (hF_meas a.1) ?_
    filter_upwards [hae0, ae_restrict_mem hS_meas] with z hne hzS
    dsimp only [F, bound]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, Finset.abs_prod]
    have hprod : ∏ r ∈ (Finset.univ : Finset (Fin t)), |g r (a.1, a.2) - g r (a.1 - z.1, a.2 - z.2)| ≤
        (2 : ℝ) ^ t * (∏ r : Fin t, B r) * min 1 (rad z) ^ t := by
      calc ∏ r ∈ (Finset.univ : Finset (Fin t)), |g r (a.1, a.2) - g r (a.1 - z.1, a.2 - z.2)|
          ≤ ∏ r ∈ (Finset.univ : Finset (Fin t)), (2 * B r * min 1 (rad z)) :=
            finset_prod_le_prod_of_nonneg Finset.univ (fun _ _ => abs_nonneg _) (fun r _ => by
              simpa [Prod.sub_def] using abs_sub_le_global (hB r) (hg_cd r) (hg_bd r) (a.1, a.2) z)
        _ = (2 : ℝ) ^ t * (∏ r : Fin t, B r) * min 1 (rad z) ^ t := by
            simp_rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hw_le : |Set.indicator ((univ : Set ℝ) ×ˢ E) w (a.1 - z.1, a.2 - z.2)| ≤ Mw := by
      by_cases hm : (a.1 - z.1, a.2 - z.2) ∈ (univ : Set ℝ) ×ˢ E
      · rw [indicator_of_mem hm]; exact (hw_bd _).1
      · rw [indicator_of_notMem hm, abs_zero]; exact hMw
    have hK := hK1_bound z hne
    by_cases hz1 : z.1 ∈ Icc (-d) d
    · rw [indicator_of_mem (show z ∈ Icc (-d) d ×ˢ Icc (-(2 * hi)) (2 * hi) from ⟨hz1, hzS.2⟩)]
      simp only [hz1, ↓reduceIte] at hK
      have h1le : (1 : ℝ) ≤ (t : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) t]
      calc |ϱ.toFun (z.1 / d) * K1 t z| * (∏ r : Fin t, |g r (a.1, a.2) - g r (a.1 - z.1, a.2 - z.2)|) *
              |Set.indicator ((univ : Set ℝ) ×ˢ E) w (a.1 - z.1, a.2 - z.2)|
          ≤ |ϱ.toFun (z.1 / d) * K1 t z| * ((2 : ℝ) ^ t * (∏ r : Fin t, B r) * min 1 (rad z) ^ t) * Mw :=
            mul_le_mul (mul_le_mul_of_nonneg_left hprod (abs_nonneg _)) hw_le (abs_nonneg _) (by
              have : 0 ≤ ∏ r : Fin t, B r := Finset.prod_nonneg fun r _ => hB r
              have : 0 ≤ min 1 (rad z) := le_min zero_le_one (rad_nonneg z); positivity)
        _ = (2 : ℝ) ^ t * (∏ r : Fin t, B r) * Mw * (|ϱ.toFun (z.1 / d) * K1 t z| * min 1 (rad z) ^ t) := by ring
        _ ≤ (2 : ℝ) ^ t * (∏ r : Fin t, B r) * Mw * (rad z)⁻¹ :=
            mul_le_mul_of_nonneg_left hK (by have : 0 ≤ ∏ r : Fin t, B r := Finset.prod_nonneg fun r _ => hB r; positivity)
        _ ≤ C_b * (rad z)⁻¹ := by
            dsimp only [C_b]
            have : 0 ≤ (2 : ℝ) ^ t * (∏ r : Fin t, B r) * Mw * (rad z)⁻¹ := by
              have : 0 ≤ ∏ r : Fin t, B r := Finset.prod_nonneg fun r _ => hB r
              exact mul_nonneg (by positivity) (inv_nonneg.2 (rad_nonneg z))
            nlinarith
    · rw [indicator_of_notMem (show z ∉ Icc (-d) d ×ˢ Icc (-(2 * hi)) (2 * hi) from fun h => hz1 h.1)]
      have hge1 : 1 ≤ |z.1 / d| := by
        rw [abs_div, abs_of_pos hd_pos, one_le_div hd_pos]
        by_contra hlt'; push Not at hlt'; exact hz1 (abs_le.1 hlt'.le)
      rw [gevreyBump_zero_of_ge_one ϱ hge1, zero_mul, abs_zero, zero_mul, zero_mul]
  have hF'_bound : ∀ᵐ z : ℝ × ℝ ∂(volume.restrict S), ∀ x ∈ Metric.ball a.1 1, ‖F' x z‖ ≤ bound z := by
    filter_upwards [hae0, ae_restrict_mem hS_meas] with z hne hzS x _
    dsimp only [F', bound]
    rw [Real.norm_eq_abs, abs_mul]
    have hK := hK1_bound z hne
    by_cases hz1 : z.1 ∈ Icc (-d) d
    · rw [indicator_of_mem (show z ∈ Icc (-d) d ×ˢ Icc (-(2 * hi)) (2 * hi) from ⟨hz1, hzS.2⟩)]
      simp only [hz1, ↓reduceIte] at hK
      have hprod_all : |∏ r : Fin t, (g r (x, a.2) - g r (x - z.1, a.2 - z.2))| ≤
          (2 : ℝ) ^ t * (∏ r : Fin t, B r) * min 1 (rad z) ^ t := by
        rw [Finset.abs_prod]
        calc ∏ r ∈ (Finset.univ : Finset (Fin t)), |g r (x, a.2) - g r (x - z.1, a.2 - z.2)|
            ≤ ∏ r ∈ (Finset.univ : Finset (Fin t)), (2 * B r * min 1 (rad z)) :=
              finset_prod_le_prod_of_nonneg Finset.univ (fun _ _ => abs_nonneg _) (fun r _ => by
                simpa [Prod.sub_def] using abs_sub_le_global (hB r) (hg_cd r) (hg_bd r) (x, a.2) z)
          _ = (2 : ℝ) ^ t * (∏ r : Fin t, B r) * min 1 (rad z) ^ t := by
              simp_rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have hsum_le : |∑ s : Fin t, (dxyAux 1 0 (g s) (x, a.2) - dxyAux 1 0 (g s) (x - z.1, a.2 - z.2)) *
            ∏ r ∈ Finset.univ.erase s, (g r (x, a.2) - g r (x - z.1, a.2 - z.2))| ≤
          (t : ℝ) * (2 : ℝ) ^ t * (∏ r : Fin t, B r) * min 1 (rad z) ^ t := by
        calc |∑ s : Fin t, (dxyAux 1 0 (g s) (x, a.2) - dxyAux 1 0 (g s) (x - z.1, a.2 - z.2)) *
                ∏ r ∈ Finset.univ.erase s, (g r (x, a.2) - g r (x - z.1, a.2 - z.2))|
            ≤ ∑ s : Fin t, |(dxyAux 1 0 (g s) (x, a.2) - dxyAux 1 0 (g s) (x - z.1, a.2 - z.2)) *
                ∏ r ∈ Finset.univ.erase s, (g r (x, a.2) - g r (x - z.1, a.2 - z.2))| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _s : Fin t, ((2 : ℝ) ^ t * (∏ r : Fin t, B r) * min 1 (rad z) ^ t) := by
              refine Finset.sum_le_sum fun s _ => ?_
              rw [abs_mul, Finset.abs_prod]
              have hs_d : |dxyAux 1 0 (g s) (x, a.2) - dxyAux 1 0 (g s) (x - z.1, a.2 - z.2)| ≤
                  2 * B s * min 1 (rad z) := by
                simpa [Prod.sub_def] using abs_dxy10_sub_le_global (hB s) (hg_cd s) (hg_bd s) (x, a.2) z
              have herase : ∏ r ∈ Finset.univ.erase s, |g r (x, a.2) - g r (x - z.1, a.2 - z.2)| ≤
                  ∏ r ∈ Finset.univ.erase s, (2 * B r * min 1 (rad z)) :=
                finset_prod_le_prod_of_nonneg _ (fun _ _ => abs_nonneg _) (fun r _ => by
                  simpa [Prod.sub_def] using abs_sub_le_global (hB r) (hg_cd r) (hg_bd r) (x, a.2) z)
              calc |dxyAux 1 0 (g s) (x, a.2) - dxyAux 1 0 (g s) (x - z.1, a.2 - z.2)| *
                      ∏ r ∈ Finset.univ.erase s, |g r (x, a.2) - g r (x - z.1, a.2 - z.2)|
                  ≤ (2 * B s * min 1 (rad z)) * ∏ r ∈ Finset.univ.erase s, (2 * B r * min 1 (rad z)) :=
                    mul_le_mul hs_d herase (Finset.prod_nonneg fun _ _ => abs_nonneg _) (by
                      have := le_min zero_le_one (rad_nonneg z); have := hB s; positivity)
                _ = ∏ r : Fin t, (2 * B r * min 1 (rad z)) := Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s)
                _ = (2 : ℝ) ^ t * (∏ r : Fin t, B r) * min 1 (rad z) ^ t := by
                    simp_rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          _ = (t : ℝ) * (2 : ℝ) ^ t * (∏ r : Fin t, B r) * min 1 (rad z) ^ t := by
              simp [Finset.sum_const, Fintype.card_fin]; ring
      have hw1 : |Set.indicator ((univ : Set ℝ) ×ˢ E) w (x - z.1, a.2 - z.2)| ≤ Mw := by
        by_cases hm : (x - z.1, a.2 - z.2) ∈ (univ : Set ℝ) ×ˢ E
        · rw [indicator_of_mem hm]; exact (hw_bd _).1
        · rw [indicator_of_notMem hm, abs_zero]; exact hMw
      have hw2 : |Set.indicator ((univ : Set ℝ) ×ˢ E) (dxyAux 1 0 w) (x - z.1, a.2 - z.2)| ≤ Mw := by
        by_cases hm : (x - z.1, a.2 - z.2) ∈ (univ : Set ℝ) ×ˢ E
        · rw [indicator_of_mem hm]; exact (hw_bd _).2
        · rw [indicator_of_notMem hm, abs_zero]; exact hMw
      have hinner : |(∑ s : Fin t, (dxyAux 1 0 (g s) (x, a.2) - dxyAux 1 0 (g s) (x - z.1, a.2 - z.2)) *
              ∏ r ∈ Finset.univ.erase s, (g r (x, a.2) - g r (x - z.1, a.2 - z.2))) *
              Set.indicator ((univ : Set ℝ) ×ˢ E) w (x - z.1, a.2 - z.2) +
            (∏ r : Fin t, (g r (x, a.2) - g r (x - z.1, a.2 - z.2))) *
              Set.indicator ((univ : Set ℝ) ×ˢ E) (dxyAux 1 0 w) (x - z.1, a.2 - z.2)| ≤
          C_b * min 1 (rad z) ^ t := by
        have hBprod : 0 ≤ ∏ r : Fin t, B r := Finset.prod_nonneg fun r _ => hB r
        have hmn : 0 ≤ min 1 (rad z) ^ t := pow_nonneg (le_min zero_le_one (rad_nonneg z)) t
        have htri := abs_add_le
          ((∑ s : Fin t, (dxyAux 1 0 (g s) (x, a.2) - dxyAux 1 0 (g s) (x - z.1, a.2 - z.2)) *
              ∏ r ∈ Finset.univ.erase s, (g r (x, a.2) - g r (x - z.1, a.2 - z.2))) *
              Set.indicator ((univ : Set ℝ) ×ˢ E) w (x - z.1, a.2 - z.2))
          ((∏ r : Fin t, (g r (x, a.2) - g r (x - z.1, a.2 - z.2))) *
              Set.indicator ((univ : Set ℝ) ×ˢ E) (dxyAux 1 0 w) (x - z.1, a.2 - z.2))
        rw [abs_mul, abs_mul] at htri
        have hA := mul_le_mul hsum_le hw1 (abs_nonneg _) (by positivity)
        have hB' := mul_le_mul hprod_all hw2 (abs_nonneg _) (by positivity)
        dsimp only [C_b]; linarith
      calc |ϱ.toFun (z.1 / d) * K1 t z| * _
          ≤ |ϱ.toFun (z.1 / d) * K1 t z| * (C_b * min 1 (rad z) ^ t) :=
            mul_le_mul_of_nonneg_left hinner (abs_nonneg _)
        _ = C_b * (|ϱ.toFun (z.1 / d) * K1 t z| * min 1 (rad z) ^ t) := by ring
        _ ≤ C_b * (rad z)⁻¹ := mul_le_mul_of_nonneg_left hK hCb_nn
    · rw [indicator_of_notMem (show z ∉ Icc (-d) d ×ˢ Icc (-(2 * hi)) (2 * hi) from fun h => hz1 h.1)]
      have hge1 : 1 ≤ |z.1 / d| := by
        rw [abs_div, abs_of_pos hd_pos, one_le_div hd_pos]
        by_contra hlt'; push Not at hlt'; exact hz1 (abs_le.1 hlt'.le)
      rw [gevreyBump_zero_of_ge_one ϱ hge1, zero_mul, abs_zero, zero_mul]
  have hF_diff : ∀ᵐ z : ℝ × ℝ ∂(volume.restrict S), ∀ x ∈ Metric.ball a.1 1, HasDerivAt (fun x' => F x' z) (F' x z) x := by
    refine Eventually.of_forall fun z x _ => ?_
    have hprod_d : HasDerivAt (fun x' => ∏ r : Fin t, (g r (x', a.2) - g r (x' - z.1, a.2 - z.2)))
        (∑ s : Fin t, (dxyAux 1 0 (g s) (x, a.2) - dxyAux 1 0 (g s) (x - z.1, a.2 - z.2)) *
          ∏ r ∈ Finset.univ.erase s, (g r (x, a.2) - g r (x - z.1, a.2 - z.2))) x := by
      have hfac : ∀ r ∈ (Finset.univ : Finset (Fin t)),
          HasDerivAt (fun x' => g r (x', a.2) - g r (x' - z.1, a.2 - z.2))
            (dxyAux 1 0 (g r) (x, a.2) - dxyAux 1 0 (g r) (x - z.1, a.2 - z.2)) x := fun r _ => by
        have h1 := hasDerivAt_fst_of_contDiff ((hg_cd r).of_le (by norm_num)) (x, a.2)
        have h2 : HasDerivAt (fun x' => g r (x' - z.1, a.2 - z.2)) (dxyAux 1 0 (g r) (x - z.1, a.2 - z.2)) x := by
          simpa [Function.comp_def] using
            (hasDerivAt_fst_of_contDiff ((hg_cd r).of_le (by norm_num)) (x - z.1, a.2 - z.2)).comp x
              ((hasDerivAt_id x).sub_const z.1)
        exact h1.sub h2
      exact hasDerivAt_finset_prod_aux Finset.univ hfac
    have hw_d : HasDerivAt (fun x' => Set.indicator ((univ : Set ℝ) ×ˢ E) w (x' - z.1, a.2 - z.2))
        (Set.indicator ((univ : Set ℝ) ×ˢ E) (dxyAux 1 0 w) (x - z.1, a.2 - z.2)) x := by
      by_cases hyE : a.2 - z.2 ∈ E
      · have heq1 : (fun x' => Set.indicator ((univ : Set ℝ) ×ˢ E) w (x' - z.1, a.2 - z.2)) =
            fun x' => w (x' - z.1, a.2 - z.2) := by
          ext x'; exact indicator_of_mem (show (x' - z.1, a.2 - z.2) ∈ (univ : Set ℝ) ×ˢ E from ⟨trivial, hyE⟩) w
        rw [heq1, indicator_of_mem (show (x - z.1, a.2 - z.2) ∈ (univ : Set ℝ) ×ˢ E from ⟨trivial, hyE⟩)]
        simpa [Function.comp_def] using
          (hasDerivAt_fst_of_contDiff hw_cd (x - z.1, a.2 - z.2)).comp x ((hasDerivAt_id x).sub_const z.1)
      · have heq1 : (fun x' => Set.indicator ((univ : Set ℝ) ×ˢ E) w (x' - z.1, a.2 - z.2)) = fun _ => (0 : ℝ) := by
          ext x'; exact indicator_of_notMem (show (x' - z.1, a.2 - z.2) ∉ (univ : Set ℝ) ×ˢ E from fun h => hyE h.2) w
        rw [heq1, indicator_of_notMem (show (x - z.1, a.2 - z.2) ∉ (univ : Set ℝ) ×ˢ E from fun h => hyE h.2)]
        exact hasDerivAt_const x 0
    have hmul := (hprod_d.mul hw_d).const_mul (ϱ.toFun (z.1 / d) * K1 t z)
    exact (hmul.congr_of_eventuallyEq (Eventually.of_forall fun x' => by dsimp only [F, Pi.mul_apply]; ring)).congr_deriv
      (by dsimp only [F'])
  have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds a.1 zero_lt_one)
    (Eventually.of_forall hF_meas) hF_int hF'_meas hF'_bound hbound_int hF_diff
  exact hmain.2

/-- Generic 1D FTC evaluation over the punctured strip `S ∩ {ε ≤ rad z}` for any function `G`
vanishing for `|z.1| ≥ d` with continuous horizontal derivative `dG` away from `0`. -/
private lemma integral_annulus_deriv_x {hi d ε : ℝ} (hε0 : 0 < ε) (hε_hi : ε < 2 * hi) (hε_d : ε < d)
    {G dG : ℝ × ℝ → ℝ}
    (hdG_int : IntegrableOn dG (((univ : Set ℝ) ×ˢ Icc (-(2 * hi)) (2 * hi)) ∩ {z | ε ≤ rad z}) volume)
    (hdG_zero : ∀ x y : ℝ, x ∉ Icc (-d) d → dG (x, y) = 0)
    (hG_at_d : ∀ y : ℝ, G (d, y) = 0 ∧ G (-d, y) = 0)
    (h1d_deriv : ∀ u v : ℝ, (u, v) ≠ (0, 0) → HasDerivAt (fun x : ℝ => G (x, v)) (dG (u, v)) u)
    (hdG_cont : ∀ u v : ℝ, (u, v) ≠ (0, 0) → ContinuousAt (fun x : ℝ => dG (x, v)) u) :
    ∫ z in (((univ : Set ℝ) ×ˢ Icc (-(2 * hi)) (2 * hi)) ∩ {z | ε ≤ rad z}), dG z =
      ∫ y in (-ε)..ε, (G (-√(ε ^ 2 - y ^ 2), y) - G (√(ε ^ 2 - y ^ 2), y)) := by
  let S : Set (ℝ × ℝ) := (univ : Set ℝ) ×ˢ Icc (-(2 * hi)) (2 * hi)
  have hS_meas : MeasurableSet S := MeasurableSet.univ.prod measurableSet_Icc
  have hrad_m : Measurable rad :=
    (Real.continuous_sqrt.comp ((continuous_fst.pow 2).add (continuous_snd.pow 2))).measurable
  have hA_meas : MeasurableSet (S ∩ {z : ℝ × ℝ | ε ≤ rad z}) :=
    hS_meas.inter (measurableSet_le measurable_const hrad_m)
  have hind_int : Integrable (Set.indicator (S ∩ {z : ℝ × ℝ | ε ≤ rad z}) dG) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]; exact (integrable_indicator_iff hA_meas).2 hdG_int
  rw [← integral_indicator hA_meas, Measure.volume_eq_prod, integral_prod_symm _ hind_int]
  have hinner : ∀ y : ℝ, (∫ x : ℝ, Set.indicator (S ∩ {z : ℝ × ℝ | ε ≤ rad z}) dG (x, y)) =
      Set.indicator (Ioo (-ε) ε) (fun y => G (-√(ε ^ 2 - y ^ 2), y) - G (√(ε ^ 2 - y ^ 2), y)) y := by
    intro y
    by_cases hy_in : y ∈ Ioo (-ε) ε
    · have hyS : y ∈ Icc (-(2 * hi)) (2 * hi) := ⟨by linarith [hy_in.1], by linarith [hy_in.2]⟩
      rw [indicator_of_mem hy_in]
      let s : ℝ := √(ε ^ 2 - y ^ 2)
      have hs_pos : 0 < s := Real.sqrt_pos.2 (by nlinarith [hy_in.1, hy_in.2])
      have hs_sq : s ^ 2 = ε ^ 2 - y ^ 2 := Real.sq_sqrt (by nlinarith [hy_in.1, hy_in.2])
      have hs_lt_d : s < d := by
        have hs_le_ε : s ≤ ε := Real.sqrt_le_iff.2 ⟨hε0.le, by nlinarith [sq_nonneg y]⟩
        linarith
      have hae_eq : (fun x : ℝ => Set.indicator (S ∩ {z : ℝ × ℝ | ε ≤ rad z}) dG (x, y)) =ᵐ[volume]
          fun x => Set.indicator (Ioc (-d) (-s)) (fun x => dG (x, y)) x +
            Set.indicator (Ioc s d) (fun x => dG (x, y)) x := by
        have hne_pts : ∀ᵐ x : ℝ ∂volume, x ≠ -d ∧ x ≠ s := by
          have h1 : ∀ᵐ x : ℝ ∂volume, x ≠ -d := by rw [ae_iff]; simp
          have h2 : ∀ᵐ x : ℝ ∂volume, x ≠ s := by rw [ae_iff]; simp
          exact h1.and h2
        filter_upwards [hne_pts] with x ⟨hxd, hxs⟩
        have hrad_iff : ε ≤ rad (x, y) ↔ s ≤ |x| := by
          dsimp only [rad]
          rw [Real.le_sqrt hε0.le (by positivity)]
          constructor
          · intro h
            have h1 : s ^ 2 ≤ x ^ 2 := by linarith
            rw [← sq_abs x, ← sq_abs s, sq_le_sq, abs_abs, abs_abs, abs_of_pos hs_pos] at h1
            exact h1
          · intro h
            have h1 : s ^ 2 ≤ x ^ 2 := by rw [← sq_abs x]; exact pow_le_pow_left₀ hs_pos.le h 2
            linarith
        by_cases hx1 : x ∈ Ioc (-d) (-s)
        · have hx_abs : s ≤ |x| := by rw [abs_of_neg (by linarith [hx1.2])]; linarith [hx1.2]
          have hx2 : x ∉ Ioc s d := fun h => by linarith [hx1.2, h.1, hs_pos]
          rw [indicator_of_mem (show (x, y) ∈ S ∩ {z | ε ≤ rad z} from ⟨⟨trivial, hyS⟩, hrad_iff.2 hx_abs⟩),
            indicator_of_mem hx1, indicator_of_notMem hx2, add_zero]
        · by_cases hx2 : x ∈ Ioc s d
          · have hx_abs : s ≤ |x| := by rw [abs_of_pos (by linarith [hx2.1, hs_pos])]; linarith [hx2.1]
            rw [indicator_of_mem (show (x, y) ∈ S ∩ {z | ε ≤ rad z} from ⟨⟨trivial, hyS⟩, hrad_iff.2 hx_abs⟩),
              indicator_of_notMem hx1, indicator_of_mem hx2, zero_add]
          · rw [indicator_of_notMem hx1, indicator_of_notMem hx2, add_zero]
            by_cases hrad : ε ≤ rad (x, y)
            · rw [indicator_of_mem (show (x, y) ∈ S ∩ {z | ε ≤ rad z} from ⟨⟨trivial, hyS⟩, hrad⟩)]
              have hx_abs : s ≤ |x| := hrad_iff.1 hrad
              have hx_out : x ∉ Icc (-d) d := by
                intro hmem
                rcases le_total 0 x with hx0 | hx0
                · rw [abs_of_nonneg hx0] at hx_abs
                  exact hx2 ⟨lt_of_le_of_ne hx_abs hxs.symm, hmem.2⟩
                · rw [abs_of_nonpos hx0] at hx_abs
                  exact hx1 ⟨lt_of_le_of_ne hmem.1 hxd.symm, by linarith⟩
              exact hdG_zero x y hx_out
            · rw [indicator_of_notMem (show (x, y) ∉ S ∩ {z | ε ≤ rad z} from fun h => hrad h.2)]
      have hne_L : ∀ x ∈ uIcc (-d) (-s), (x, y) ≠ (0, 0) := fun x hx h0 => by
        rw [Set.uIcc_of_le (by linarith : -d ≤ -s)] at hx
        have : x = 0 := congrArg Prod.fst h0; linarith [hx.2, hs_pos]
      have hne_R : ∀ x ∈ uIcc s d, (x, y) ≠ (0, 0) := fun x hx h0 => by
        rw [Set.uIcc_of_le (by linarith : s ≤ d)] at hx
        have : x = 0 := congrArg Prod.fst h0; linarith [hx.1, hs_pos]
      have hci_L : ContinuousOn (fun x => dG (x, y)) (uIcc (-d) (-s)) := fun x hx =>
        (hdG_cont x y (hne_L x hx)).continuousWithinAt
      have hci_R : ContinuousOn (fun x => dG (x, y)) (uIcc s d) := fun x hx =>
        (hdG_cont x y (hne_R x hx)).continuousWithinAt
      have hint_L : Integrable (Set.indicator (Ioc (-d) (-s)) (fun x => dG (x, y))) volume :=
        (integrable_indicator_iff measurableSet_Ioc).2
          (hci_L.integrableOn_Icc.mono_set (by rw [min_eq_left (by linarith), max_eq_right (by linarith)]; exact Ioc_subset_Icc_self))
      have hint_R : Integrable (Set.indicator (Ioc s d) (fun x => dG (x, y))) volume :=
        (integrable_indicator_iff measurableSet_Ioc).2
          (hci_R.integrableOn_Icc.mono_set (by rw [min_eq_left (by linarith), max_eq_right (by linarith)]; exact Ioc_subset_Icc_self))
      rw [integral_congr_ae hae_eq, integral_add hint_L hint_R,
        integral_indicator measurableSet_Ioc, integral_indicator measurableSet_Ioc,
        ← intervalIntegral.integral_of_le (by linarith : -d ≤ -s),
        ← intervalIntegral.integral_of_le (by linarith : s ≤ d),
        intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => G (x, y))
          (fun x hx => h1d_deriv x y (hne_L x hx)) hci_L.intervalIntegrable,
        intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => G (x, y))
          (fun x hx => h1d_deriv x y (hne_R x hx)) hci_R.intervalIntegrable,
        (hG_at_d y).1, (hG_at_d y).2]
      ring
    · rw [indicator_of_notMem hy_in]
      by_cases hyS : y ∈ Icc (-(2 * hi)) (2 * hi)
      · have hy_ge : ε ≤ |y| := by
          by_contra hlt'; push Not at hlt'; exact hy_in (abs_lt.1 hlt')
        have hrad_ge : ∀ x : ℝ, ε ≤ rad (x, y) := fun x =>
          hy_ge.trans (Real.le_sqrt_of_sq_le (by rw [sq_abs]; linarith [sq_nonneg x]))
        have hne_all : ∀ x : ℝ, (x, y) ≠ (0, 0) := fun x h0 => by
          have h0r : rad (0, 0) = 0 := by simp [rad]
          rw [← h0] at h0r
          linarith [hrad_ge x]
        have hae_eq : (fun x : ℝ => Set.indicator (S ∩ {z : ℝ × ℝ | ε ≤ rad z}) dG (x, y)) =ᵐ[volume]
            Set.indicator (Ioc (-d) d) (fun x => dG (x, y)) := by
          have hne_end : ∀ᵐ x : ℝ ∂volume, x ≠ -d := by rw [ae_iff]; simp
          filter_upwards [hne_end] with x hxd
          rw [indicator_of_mem (show (x, y) ∈ S ∩ {z | ε ≤ rad z} from ⟨⟨trivial, hyS⟩, hrad_ge x⟩)]
          by_cases hx : x ∈ Ioc (-d) d
          · rw [indicator_of_mem hx]
          · rw [indicator_of_notMem hx]
            have hx_out : x ∉ Icc (-d) d := fun h => hx ⟨lt_of_le_of_ne h.1 hxd.symm, h.2⟩
            exact hdG_zero x y hx_out
        rw [integral_congr_ae hae_eq, integral_indicator measurableSet_Ioc,
          ← intervalIntegral.integral_of_le (by linarith : -d ≤ d)]
        have hci : ContinuousOn (fun x => dG (x, y)) (uIcc (-d) d) := fun x _ =>
          (hdG_cont x y (hne_all x)).continuousWithinAt
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => G (x, y))
          (fun x _ => h1d_deriv x y (hne_all x)) hci.intervalIntegrable, (hG_at_d y).1, (hG_at_d y).2, sub_self]
      · have hzero : (fun x : ℝ => Set.indicator (S ∩ {z : ℝ × ℝ | ε ≤ rad z}) dG (x, y)) = fun _ => 0 := by
          ext x; exact indicator_of_notMem (show (x, y) ∉ S ∩ {z | ε ≤ rad z} from fun h => hyS h.1.2) _
        rw [hzero, integral_zero]
  simp_rw [hinner]
  rw [integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith : -ε ≤ ε)]

private lemma continuous_finset_sum_aux {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) {F : ι → α → ℝ} (hF : ∀ b ∈ s, Continuous (F b)) :
    Continuous (fun a => ∑ b ∈ s, F b a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert b₀ s hb₀ ih =>
    have hfun : (fun a => ∑ b ∈ insert b₀ s, F b a) = fun a => F b₀ a + ∑ b ∈ s, F b a := by
      ext a; exact Finset.sum_insert hb₀
    rw [hfun]
    exact (hF b₀ (Finset.mem_insert_self b₀ s)).add
      (ih fun b hb => hF b (Finset.mem_insert_of_mem hb))

private lemma continuousAt_dG_x_aux (ϱ : GevreyBump) {lo hi d : ℝ} {t : ℕ}
    {g : Fin t → ℝ × ℝ → ℝ} (hg_cd : ∀ r, ContDiff ℝ (2 : ℕ) (g r))
    {w : ℝ × ℝ → ℝ} (hw_cd : ContDiff ℝ (1 : ℕ) w) (a : ℝ × ℝ) {u y : ℝ} (huy : (u, y) ≠ (0, 0)) :
    let E : Set ℝ := cylE lo hi
    let w₀ : ℝ × ℝ → ℝ := Set.indicator ((univ : Set ℝ) ×ˢ E) w
    let K1_d : ℝ × ℝ → ℝ := fun z => ϱ.toFun (z.1 / d) * K1 t z
    let K2_d : ℝ × ℝ → ℝ := fun z => (d⁻¹ * deriv ϱ.toFun (z.1 / d)) * K1 t z + ϱ.toFun (z.1 / d) * K2 t z
    ContinuousAt (fun x : ℝ =>
      K2_d (x, y) * (∏ r : Fin t, (g r a - g r (a - (x, y)))) * w₀ (a - (x, y)) +
      K1_d (x, y) * ((∑ s : Fin t, dxyAux 1 0 (g s) (a - (x, y)) *
          ∏ r ∈ Finset.univ.erase s, (g r a - g r (a - (x, y)))) * w₀ (a - (x, y))) -
      K1_d (x, y) * ((∏ r : Fin t, (g r a - g r (a - (x, y)))) *
        Set.indicator ((univ : Set ℝ) ×ˢ E) (dxyAux 1 0 w) (a - (x, y)))) u := by
  intro E w₀ K1_d K2_d
  have hK1_c : ContinuousAt (fun x : ℝ => K1 t (x, y)) u :=
    ((continuousOn_K1 t (u, y) huy).continuousAt (isOpen_compl_singleton.mem_nhds huy)).comp
      (f := fun x : ℝ => (x, y)) (continuous_id.prodMk continuous_const).continuousAt
  have hK2_c : ContinuousAt (fun x : ℝ => K2 t (x, y)) u :=
    ((continuousOn_K2 t (u, y) huy).continuousAt (isOpen_compl_singleton.mem_nhds huy)).comp
      (f := fun x : ℝ => (x, y)) (continuous_id.prodMk continuous_const).continuousAt
  have hK1d_c : ContinuousAt (fun x : ℝ => K1_d (x, y)) u :=
    (ϱ.smooth.continuous.comp (continuous_id.div_const d)).continuousAt.mul hK1_c
  have hK2d_c : ContinuousAt (fun x : ℝ => K2_d (x, y)) u :=
    ((continuous_const.mul ((ϱ.smooth.continuous_deriv (by simp)).comp (continuous_id.div_const d))).continuousAt.mul hK1_c).add
      ((ϱ.smooth.continuous.comp (continuous_id.div_const d)).continuousAt.mul hK2_c)
  have hP_c : ContinuousAt (fun x : ℝ => ∏ r : Fin t, (g r a - g r (a - (x, y)))) u :=
    (continuous_finset_prod_aux Finset.univ fun r _ =>
      continuous_const.sub ((hg_cd r).continuous.comp (continuous_const.sub (continuous_id.prodMk continuous_const)))).continuousAt
  have hS_c : ContinuousAt (fun x : ℝ => ∑ s : Fin t, dxyAux 1 0 (g s) (a - (x, y)) *
      ∏ r ∈ Finset.univ.erase s, (g r a - g r (a - (x, y)))) u := by
    refine Continuous.continuousAt (continuous_finset_sum_aux Finset.univ fun s _ => ?_)
    exact ((dxyAux_contDiff (m := 2) (by norm_num) (hg_cd s)).continuous.comp
      (continuous_const.sub (continuous_id.prodMk continuous_const))).mul
      (continuous_finset_prod_aux _ fun r _ =>
        continuous_const.sub ((hg_cd r).continuous.comp (continuous_const.sub (continuous_id.prodMk continuous_const))))
  have hW_c : ContinuousAt (fun x : ℝ => w₀ (a - (x, y))) u := by
    by_cases hyE : a.2 - y ∈ E
    · have heq : (fun x : ℝ => w₀ (a - (x, y))) = fun x => w (a - (x, y)) := by
        ext x; exact indicator_of_mem (show a - (x, y) ∈ (univ : Set ℝ) ×ˢ E from ⟨trivial, hyE⟩) w
      rw [heq]; exact (hw_cd.continuous.comp (continuous_const.sub (continuous_id.prodMk continuous_const))).continuousAt
    · have heq : (fun x : ℝ => w₀ (a - (x, y))) = fun _ => (0 : ℝ) := by
        ext x; exact indicator_of_notMem (show a - (x, y) ∉ (univ : Set ℝ) ×ˢ E from fun h => hyE h.2) w
      rw [heq]; exact continuousAt_const
  have hdW_c : ContinuousAt (fun x : ℝ => Set.indicator ((univ : Set ℝ) ×ˢ E) (dxyAux 1 0 w) (a - (x, y))) u := by
    by_cases hyE : a.2 - y ∈ E
    · have heq : (fun x : ℝ => Set.indicator ((univ : Set ℝ) ×ˢ E) (dxyAux 1 0 w) (a - (x, y))) =
          fun x => dxyAux 1 0 w (a - (x, y)) := by
        ext x; exact indicator_of_mem (show a - (x, y) ∈ (univ : Set ℝ) ×ˢ E from ⟨trivial, hyE⟩) _
      rw [heq]; exact ((dxyAux_contDiff (m := 1) le_rfl hw_cd).continuous.comp
        (continuous_const.sub (continuous_id.prodMk continuous_const))).continuousAt
    · have heq : (fun x : ℝ => Set.indicator ((univ : Set ℝ) ×ˢ E) (dxyAux 1 0 w) (a - (x, y))) = fun _ => (0 : ℝ) := by
        ext x; exact indicator_of_notMem (show a - (x, y) ∉ (univ : Set ℝ) ×ˢ E from fun h => hyE h.2) _
      rw [heq]; exact continuousAt_const
  exact (((hK2d_c.mul hP_c).mul hW_c).add (hK1d_c.mul (hS_c.mul hW_c))).sub (hK1d_c.mul (hP_c.mul hdW_c))

/-- 1D integration by parts in `z.1` on the punctured strip `S ∩ {ε ≤ rad z}` for `F'_direct`. -/
private lemma ibp_1d_annulus (ϱ : GevreyBump) {lo hi d : ℝ}
    (hlo : 0 < lo) (hlt : lo < hi) (hd : 4 * (hi + 1) ≤ d)
    {t : ℕ} {g : Fin t → ℝ × ℝ → ℝ} {B : Fin t → ℝ} (hB : ∀ r, 0 ≤ B r)
    (hg_cd : ∀ r, ContDiff ℝ (2 : ℕ) (g r))
    (hg_bd : ∀ r, ∀ l ≤ 2, ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ l (g r) q‖ ≤ B r)
    {w : ℝ × ℝ → ℝ} {Mw : ℝ} (hMw : 0 ≤ Mw) (hw_cd : ContDiff ℝ (1 : ℕ) w)
    (hw_bd : ∀ q : ℝ × ℝ, |w q| ≤ Mw ∧ |dxyAux 1 0 w q| ≤ Mw)
    {a : ℝ × ℝ} {ε : ℝ} (hε0 : 0 < ε) (hε_lt : ε < bandRad lo) :
    let S : Set (ℝ × ℝ) := (univ : Set ℝ) ×ˢ Icc (-(2 * hi)) (2 * hi)
    let E : Set ℝ := cylE lo hi
    let w₀ : ℝ × ℝ → ℝ := Set.indicator ((univ : Set ℝ) ×ˢ E) w
    let K1_d : ℝ × ℝ → ℝ := fun z => ϱ.toFun (z.1 / d) * K1 t z
    let K2_d : ℝ × ℝ → ℝ := fun z => (d⁻¹ * deriv ϱ.toFun (z.1 / d)) * K1 t z + ϱ.toFun (z.1 / d) * K2 t z
    let G : ℝ × ℝ → ℝ := fun z => K1_d z * (∏ r : Fin t, (g r a - g r (a - z))) * w₀ (a - z)
    (∫ z in S ∩ {z | ε ≤ rad z},
      K1_d z *
        ((∑ s : Fin t, (dxyAux 1 0 (g s) a - dxyAux 1 0 (g s) (a - z)) *
            ∏ r ∈ Finset.univ.erase s, (g r a - g r (a - z))) * w₀ (a - z) +
          (∏ r : Fin t, (g r a - g r (a - z))) * Set.indicator ((univ : Set ℝ) ×ˢ E) (dxyAux 1 0 w) (a - z))) =
      (∫ z in S ∩ {z | ε ≤ rad z}, K2_d z * (∏ r : Fin t, (g r a - g r (a - z))) * w₀ (a - z)) +
      (∑ s : Fin t, dxyAux 1 0 (g s) a *
        ∫ z in S ∩ {z | ε ≤ rad z}, K1_d z * (∏ r ∈ Finset.univ.erase s, (g r a - g r (a - z))) * w₀ (a - z)) -
      ∫ y in (-ε)..ε, (G (-√(ε ^ 2 - y ^ 2), y) - G (√(ε ^ 2 - y ^ 2), y)) := by
  intro S E w₀ K1_d K2_d G
  have hhi_pos : 0 < hi := hlo.trans hlt
  have hd_pos : 0 < d := by linarith
  have hε_lt_hi : ε < 2 * hi := by
    have : bandRad lo ≤ lo / 2 := min_le_right _ _
    linarith
  have hε_lt_d : ε < d := by
    have : bandRad lo < 1 := bandRad_lt_one
    linarith
  have hE_meas : MeasurableSet E := measurableSet_Icc.union measurableSet_Icc
  have hS_meas : MeasurableSet S := MeasurableSet.univ.prod measurableSet_Icc
  have hrad_m : Measurable rad :=
    (Real.continuous_sqrt.comp ((continuous_fst.pow 2).add (continuous_snd.pow 2))).measurable
  have hA_meas : MeasurableSet (S ∩ {z : ℝ × ℝ | ε ≤ rad z}) :=
    hS_meas.inter (measurableSet_le measurable_const hrad_m)
  obtain ⟨_, _, Mϱ', hMϱ'_nn, hMϱ'⟩ := gevreyBump_deriv_props_aux ϱ
  -- Define `dG z := ∂_{z.1} G(z)` and verify `F' + dG = T_A + ∑ (∂_x g_s a) * T_{B,s}` pointwise!
  let F' : ℝ × ℝ → ℝ := fun z => K1_d z *
    ((∑ s : Fin t, (dxyAux 1 0 (g s) a - dxyAux 1 0 (g s) (a - z)) *
        ∏ r ∈ Finset.univ.erase s, (g r a - g r (a - z))) * w₀ (a - z) +
      (∏ r : Fin t, (g r a - g r (a - z))) * Set.indicator ((univ : Set ℝ) ×ˢ E) (dxyAux 1 0 w) (a - z))
  let dG : ℝ × ℝ → ℝ := fun z =>
    K2_d z * (∏ r : Fin t, (g r a - g r (a - z))) * w₀ (a - z) +
    K1_d z * ((∑ s : Fin t, dxyAux 1 0 (g s) (a - z) *
        ∏ r ∈ Finset.univ.erase s, (g r a - g r (a - z))) * w₀ (a - z)) -
    K1_d z * ((∏ r : Fin t, (g r a - g r (a - z))) *
      Set.indicator ((univ : Set ℝ) ×ˢ E) (dxyAux 1 0 w) (a - z))
  let T_A : ℝ × ℝ → ℝ := fun z => K2_d z * (∏ r : Fin t, (g r a - g r (a - z))) * w₀ (a - z)
  let T_B : Fin t → ℝ × ℝ → ℝ := fun s z =>
    K1_d z * (∏ r ∈ Finset.univ.erase s, (g r a - g r (a - z))) * w₀ (a - z)
  have h_alg : ∀ z : ℝ × ℝ, F' z = (T_A z + ∑ s : Fin t, dxyAux 1 0 (g s) a * T_B s z) - dG z := fun z => by
    dsimp only [F', T_A, T_B, dG]
    have hsum_diff : (∑ s : Fin t, (dxyAux 1 0 (g s) a - dxyAux 1 0 (g s) (a - z)) *
          ∏ r ∈ Finset.univ.erase s, (g r a - g r (a - z))) =
        (∑ s : Fin t, dxyAux 1 0 (g s) a * ∏ r ∈ Finset.univ.erase s, (g r a - g r (a - z))) -
        (∑ s : Fin t, dxyAux 1 0 (g s) (a - z) * ∏ r ∈ Finset.univ.erase s, (g r a - g r (a - z))) := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun s _ => by ring
    have hsum_pull : ∑ s : Fin t, dxyAux 1 0 (g s) a *
          (K1_d z * (∏ r ∈ Finset.univ.erase s, (g r a - g r (a - z))) * w₀ (a - z)) =
        K1_d z * ((∑ s : Fin t, dxyAux 1 0 (g s) a *
          ∏ r ∈ Finset.univ.erase s, (g r a - g r (a - z))) * w₀ (a - z)) := by
      rw [Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => by ring
    rw [hsum_diff, hsum_pull]; ring
  -- Compact box `Icc (-d) d ×ˢ Icc (-(2 * hi)) (2 * hi)` on which all integrands are bounded (since `rad z ≥ ε`)!
  let Bbox : Set (ℝ × ℝ) := Icc (-d) d ×ˢ Icc (-(2 * hi)) (2 * hi)
  have hBbox_vol : volume Bbox < ⊤ := by
    dsimp only [Bbox]; rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_lt_top measure_Icc_lt_top measure_Icc_lt_top
  have hBbox_int : ∀ C : ℝ, IntegrableOn (Set.indicator Bbox (fun _ : ℝ × ℝ => C)) (S ∩ {z | ε ≤ rad z}) volume :=
    fun C => ((integrable_indicator_iff (measurableSet_Icc.prod measurableSet_Icc)).2
      (integrableOn_const (hs := hBbox_vol.ne))).integrableOn
  -- Pointwise uniform bounds on `K1_d` and `K2_d` on `S ∩ {ε ≤ rad z}` (vanishing outside `Bbox`)
  have hK1_zero : ∀ z : ℝ × ℝ, z.1 ∉ Icc (-d) d → K1_d z = 0 := fun z hz1 => by
    have hge1 : 1 ≤ |z.1 / d| := by
      rw [abs_div, abs_of_pos hd_pos, one_le_div hd_pos]
      by_contra hlt'; push Not at hlt'; exact hz1 (abs_le.1 hlt'.le)
    dsimp only [K1_d]; rw [gevreyBump_zero_of_ge_one ϱ hge1, zero_mul]
  have hK2_zero : ∀ z : ℝ × ℝ, z.1 ∉ Icc (-d) d → K2_d z = 0 := fun z hz1 => by
    have hge1 : 1 ≤ |z.1 / d| := by
      rw [abs_div, abs_of_pos hd_pos, one_le_div hd_pos]
      by_contra hlt'; push Not at hlt'; exact hz1 (abs_le.1 hlt'.le)
    obtain ⟨_, hϱ'_ge, _, _, _⟩ := gevreyBump_deriv_props_aux ϱ
    dsimp only [K2_d]; rw [gevreyBump_zero_of_ge_one ϱ hge1, hϱ'_ge _ hge1]; ring
  have hK1_bd_ann : ∀ z ∈ S ∩ {z : ℝ × ℝ | ε ≤ rad z}, |K1_d z| ≤ ε⁻¹ ^ (t + 1) := fun z hz => by
    have hne : z ≠ 0 := by intro h0; subst h0; simp [rad] at hz; linarith [hz.2]
    dsimp only [K1_d]; rw [abs_mul, abs_of_nonneg (ϱ.range _).1]
    calc ϱ.toFun (z.1 / d) * |K1 t z| ≤ 1 * (rad z)⁻¹ ^ (t + 1) :=
          mul_le_mul (ϱ.range _).2 (abs_K1_le t hne) (abs_nonneg _) zero_le_one
      _ ≤ ε⁻¹ ^ (t + 1) := by rw [one_mul]; exact pow_le_pow_left₀ (inv_nonneg.2 (rad_nonneg z)) (inv_anti₀ hε0 hz.2) _
  have hK2_bd_ann : ∀ z ∈ S ∩ {z : ℝ × ℝ | ε ≤ rad z},
      |K2_d z| ≤ d⁻¹ * Mϱ' * ε⁻¹ ^ (t + 1) + (3 * (t : ℝ) + 1) * ε⁻¹ ^ (t + 2) := fun z hz => by
    have hne : z ≠ 0 := by intro h0; subst h0; simp [rad] at hz; linarith [hz.2]
    dsimp only [K2_d]
    have h1 := abs_add_le ((d⁻¹ * deriv ϱ.toFun (z.1 / d)) * K1 t z) (ϱ.toFun (z.1 / d) * K2 t z)
    have ht1 : |(d⁻¹ * deriv ϱ.toFun (z.1 / d)) * K1 t z| ≤ d⁻¹ * Mϱ' * ε⁻¹ ^ (t + 1) := by
      rw [abs_mul, abs_mul, abs_of_pos (inv_pos.2 hd_pos)]
      have hK1' : |K1 t z| ≤ ε⁻¹ ^ (t + 1) :=
        (abs_K1_le t hne).trans (pow_le_pow_left₀ (inv_nonneg.2 (rad_nonneg z)) (inv_anti₀ hε0 hz.2) _)
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hMϱ' _) (inv_nonneg.2 hd_pos.le)) hK1' (abs_nonneg _) (by positivity)
    have ht2 : |ϱ.toFun (z.1 / d) * K2 t z| ≤ (3 * (t : ℝ) + 1) * ε⁻¹ ^ (t + 2) := by
      rw [abs_mul, abs_of_nonneg (ϱ.range _).1]
      have hK2' : |K2 t z| ≤ (3 * (t : ℝ) + 1) * ε⁻¹ ^ (t + 2) :=
        (abs_K2_le t hne).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (inv_nonneg.2 (rad_nonneg z)) (inv_anti₀ hε0 hz.2) _) (by positivity))
      exact (mul_le_mul (ϱ.range _).2 hK2' (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    linarith
  have hK1_m : Measurable K1_d := by
    have hunit_m : Measurable unitDir := by
      unfold unitDir
      exact ((Complex.continuous_ofReal.comp continuous_snd.neg).add
        (continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst))).measurable.div
        (Complex.continuous_ofReal.measurable.comp hrad_m)
    have hL_m : Measurable (Lpoly t) := by
      unfold Lpoly; refine Finset.measurable_sum _ fun j _ => measurable_const.mul ?_
      exact Complex.continuous_re.measurable.comp
        ((hunit_m.pow_const j).mul ((Complex.continuous_conj.measurable.comp hunit_m).pow_const (t - j)))
    exact (ϱ.smooth.continuous.measurable.comp (measurable_fst.div_const d)).mul ((hrad_m.inv.pow_const (t + 1)).mul hL_m)
  obtain ⟨_, _, hK2_p⟩ := velKern2_props ϱ hlo hlt hd t
  have hK2_m : Measurable K2_d := hK2_p.2.2.1
  have hw₀_m : Measurable (fun z : ℝ × ℝ => w₀ (a - z)) :=
    (hw_cd.continuous.measurable.indicator (MeasurableSet.univ.prod hE_meas)).comp (measurable_const.sub measurable_id)
  have hdw₀_m : Measurable (fun z : ℝ × ℝ => Set.indicator ((univ : Set ℝ) ×ˢ E) (dxyAux 1 0 w) (a - z)) :=
    ((dxyAux_contDiff (m := 1) le_rfl hw_cd).continuous.measurable.indicator (MeasurableSet.univ.prod hE_meas)).comp
      (measurable_const.sub measurable_id)
  have hg_val : ∀ r (q : ℝ × ℝ), |g r q| ≤ B r := fun r q => by
    simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hg_bd r 0 (Nat.zero_le 2) q
  have hprod_le : ∀ (s : Finset (Fin t)) (z : ℝ × ℝ),
      |∏ r ∈ s, (g r a - g r (a - z))| ≤ ∏ r ∈ s, (2 * B r) := fun s z => by
    rw [Finset.abs_prod]
    exact finset_prod_le_prod_of_nonneg s (fun _ _ => abs_nonneg _) (fun r _ =>
      (abs_sub _ _).trans (by linarith [hg_val r a, hg_val r (a - z)]))
  have hw₀_bd : ∀ z : ℝ × ℝ, |w₀ (a - z)| ≤ Mw := fun z => by
    dsimp only [w₀]; by_cases hm : (a - z) ∈ (univ : Set ℝ) ×ˢ E
    · rw [indicator_of_mem hm]; exact (hw_bd _).1
    · rw [indicator_of_notMem hm, abs_zero]; exact hMw
  have hdw₀_bd : ∀ z : ℝ × ℝ, |Set.indicator ((univ : Set ℝ) ×ˢ E) (dxyAux 1 0 w) (a - z)| ≤ Mw := fun z => by
    by_cases hm : (a - z) ∈ (univ : Set ℝ) ×ˢ E
    · rw [indicator_of_mem hm]; exact (hw_bd _).2
    · rw [indicator_of_notMem hm, abs_zero]; exact hMw
  have hTA_int : IntegrableOn T_A (S ∩ {z | ε ≤ rad z}) volume := by
    have hm : Measurable T_A :=
      (hK2_m.mul (Finset.measurable_prod _ fun r _ =>
        measurable_const.sub ((hg_cd r).continuous.comp (continuous_const.sub continuous_id)).measurable)).mul hw₀_m
    let M : ℝ := (d⁻¹ * Mϱ' * ε⁻¹ ^ (t + 1) + (3 * (t : ℝ) + 1) * ε⁻¹ ^ (t + 2)) * (∏ r : Fin t, (2 * B r)) * Mw
    refine (hBbox_int M).mono' hm.aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem hA_meas] with z hz
    dsimp only [T_A]
    by_cases hz1 : z.1 ∈ Icc (-d) d
    · rw [indicator_of_mem (show z ∈ Bbox from ⟨hz1, hz.1.2⟩), Real.norm_eq_abs, abs_mul, abs_mul]
      exact mul_le_mul (mul_le_mul (hK2_bd_ann z hz) (hprod_le Finset.univ z) (abs_nonneg _) (by positivity))
        (hw₀_bd z) (abs_nonneg _) (mul_nonneg (by positivity) (Finset.prod_nonneg fun r _ => by have := hB r; positivity))
    · rw [indicator_of_notMem (show z ∉ Bbox from fun h => hz1 h.1), hK2_zero z hz1, zero_mul, zero_mul, norm_zero]
  have hTB_int : ∀ s : Fin t, IntegrableOn (T_B s) (S ∩ {z | ε ≤ rad z}) volume := fun s => by
    have hm : Measurable (T_B s) :=
      (hK1_m.mul (Finset.measurable_prod _ fun r _ =>
        measurable_const.sub ((hg_cd r).continuous.comp (continuous_const.sub continuous_id)).measurable)).mul hw₀_m
    let M : ℝ := ε⁻¹ ^ (t + 1) * (∏ r ∈ Finset.univ.erase s, (2 * B r)) * Mw
    refine (hBbox_int M).mono' hm.aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem hA_meas] with z hz
    dsimp only [T_B]
    by_cases hz1 : z.1 ∈ Icc (-d) d
    · rw [indicator_of_mem (show z ∈ Bbox from ⟨hz1, hz.1.2⟩), Real.norm_eq_abs, abs_mul, abs_mul]
      exact mul_le_mul (mul_le_mul (hK1_bd_ann z hz) (hprod_le _ z) (abs_nonneg _) (by positivity))
        (hw₀_bd z) (abs_nonneg _) (mul_nonneg (by positivity) (Finset.prod_nonneg fun r _ => by have := hB r; positivity))
    · rw [indicator_of_notMem (show z ∉ Bbox from fun h => hz1 h.1), hK1_zero z hz1, zero_mul, zero_mul, norm_zero]
  have hdG_int : IntegrableOn dG (S ∩ {z | ε ≤ rad z}) volume := by
    have hm1 : Measurable (fun z => K1_d z * ((∑ s : Fin t, dxyAux 1 0 (g s) (a - z) *
          ∏ r ∈ Finset.univ.erase s, (g r a - g r (a - z))) * w₀ (a - z))) :=
      hK1_m.mul ((Finset.measurable_sum _ fun s _ =>
        ((dxyAux_contDiff (m := 2) (by norm_num) (hg_cd s)).continuous.comp (continuous_const.sub continuous_id)).measurable.mul
        (Finset.measurable_prod _ fun r _ =>
          measurable_const.sub ((hg_cd r).continuous.comp (continuous_const.sub continuous_id)).measurable)).mul hw₀_m)
    have hm2 : Measurable (fun z => K1_d z * ((∏ r : Fin t, (g r a - g r (a - z))) *
          Set.indicator ((univ : Set ℝ) ×ˢ E) (dxyAux 1 0 w) (a - z))) :=
      hK1_m.mul ((Finset.measurable_prod _ fun r _ =>
        measurable_const.sub ((hg_cd r).continuous.comp (continuous_const.sub continuous_id)).measurable).mul hdw₀_m)
    have h1 : IntegrableOn (fun z => K1_d z * ((∑ s : Fin t, dxyAux 1 0 (g s) (a - z) *
          ∏ r ∈ Finset.univ.erase s, (g r a - g r (a - z))) * w₀ (a - z))) (S ∩ {z | ε ≤ rad z}) volume := by
      let M : ℝ := ε⁻¹ ^ (t + 1) * ((∑ s : Fin t, B s * ∏ r ∈ Finset.univ.erase s, (2 * B r)) * Mw)
      refine (hBbox_int M).mono' hm1.aestronglyMeasurable.restrict ?_
      filter_upwards [ae_restrict_mem hA_meas] with z hz
      by_cases hz1 : z.1 ∈ Icc (-d) d
      · rw [indicator_of_mem (show z ∈ Bbox from ⟨hz1, hz.1.2⟩), Real.norm_eq_abs, abs_mul]
        have hs_bd : |∑ s : Fin t, dxyAux 1 0 (g s) (a - z) * ∏ r ∈ Finset.univ.erase s, (g r a - g r (a - z))| ≤
            ∑ s : Fin t, B s * ∏ r ∈ Finset.univ.erase s, (2 * B r) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ => ?_)
          rw [abs_mul]
          exact mul_le_mul (abs_dxyAux10_le (hg_bd s 1 (by norm_num)) (a - z)) (hprod_le _ z) (abs_nonneg _) (hB s)
        have hsum_nn : 0 ≤ ∑ s : Fin t, B s * ∏ r ∈ Finset.univ.erase s, (2 * B r) :=
          Finset.sum_nonneg fun s _ => mul_nonneg (hB s) (Finset.prod_nonneg fun r _ => by have := hB r; positivity)
        have hmul_abs : |(∑ s : Fin t, dxyAux 1 0 (g s) (a - z) * ∏ r ∈ Finset.univ.erase s, (g r a - g r (a - z))) * w₀ (a - z)| ≤
            (∑ s : Fin t, B s * ∏ r ∈ Finset.univ.erase s, (2 * B r)) * Mw := by
          rw [abs_mul]; exact mul_le_mul hs_bd (hw₀_bd z) (abs_nonneg _) hsum_nn
        exact mul_le_mul (hK1_bd_ann z hz) hmul_abs (abs_nonneg _) (by positivity)
      · rw [indicator_of_notMem (show z ∉ Bbox from fun h => hz1 h.1), hK1_zero z hz1, zero_mul, norm_zero]
    have h2 : IntegrableOn (fun z => K1_d z * ((∏ r : Fin t, (g r a - g r (a - z))) *
          Set.indicator ((univ : Set ℝ) ×ˢ E) (dxyAux 1 0 w) (a - z))) (S ∩ {z | ε ≤ rad z}) volume := by
      let M : ℝ := ε⁻¹ ^ (t + 1) * ((∏ r : Fin t, (2 * B r)) * Mw)
      refine (hBbox_int M).mono' hm2.aestronglyMeasurable.restrict ?_
      filter_upwards [ae_restrict_mem hA_meas] with z hz
      by_cases hz1 : z.1 ∈ Icc (-d) d
      · rw [indicator_of_mem (show z ∈ Bbox from ⟨hz1, hz.1.2⟩), Real.norm_eq_abs, abs_mul]
        have hmul_abs : |(∏ r : Fin t, (g r a - g r (a - z))) * Set.indicator ((univ : Set ℝ) ×ˢ E) (dxyAux 1 0 w) (a - z)| ≤
            (∏ r : Fin t, (2 * B r)) * Mw := by
          rw [abs_mul]
          exact mul_le_mul (hprod_le Finset.univ z) (hdw₀_bd z) (abs_nonneg _) (Finset.prod_nonneg fun r _ => by have := hB r; positivity)
        exact mul_le_mul (hK1_bd_ann z hz) hmul_abs (abs_nonneg _) (by positivity)
      · rw [indicator_of_notMem (show z ∉ Bbox from fun h => hz1 h.1), hK1_zero z hz1, zero_mul, norm_zero]
    exact (hTA_int.add h1).sub h2
  -- Key step: evaluate `∫ z in S ∩ {ε ≤ rad z}, dG z` via `integral_annulus_deriv_x`!
  have hdG_eval : ∫ z in S ∩ {z : ℝ × ℝ | ε ≤ rad z}, dG z =
      ∫ y in (-ε)..ε, (G (-√(ε ^ 2 - y ^ 2), y) - G (√(ε ^ 2 - y ^ 2), y)) := by
    refine integral_annulus_deriv_x hε0 hε_lt_hi hε_lt_d hdG_int
      (fun x y hx => by dsimp only [dG]; rw [hK1_zero (x, y) hx, hK2_zero (x, y) hx]; ring)
      (fun y => by
        have h1 : 1 ≤ |d / d| := by rw [div_self hd_pos.ne', abs_one]
        have h2 : 1 ≤ |(-d) / d| := by rw [neg_div, div_self hd_pos.ne', abs_neg, abs_one]
        exact ⟨by dsimp only [G, K1_d]; rw [gevreyBump_zero_of_ge_one ϱ h1]; ring,
          by dsimp only [G, K1_d]; rw [gevreyBump_zero_of_ge_one ϱ h2]; ring⟩)
      (fun u v huv => ?_) (fun u y huy => ?_)
    · have hK_d : HasDerivAt (fun x : ℝ => K1_d (x, v)) (K2_d (u, v)) u := by
        have hϱ_d : HasDerivAt (fun x : ℝ => ϱ.toFun (x / d)) (d⁻¹ * deriv ϱ.toFun (u / d)) u :=
          (((ϱ.smooth.differentiable (by simp) (u / d)).hasDerivAt).comp u ((hasDerivAt_id u).div_const d)).congr_deriv (by ring)
        exact (hϱ_d.mul (hasDerivAt_K1_fst t huv)).congr_deriv rfl
      have hP_d : HasDerivAt (fun x : ℝ => ∏ r : Fin t, (g r a - g r (a.1 - x, a.2 - v)))
          (∑ s : Fin t, dxyAux 1 0 (g s) (a.1 - u, a.2 - v) *
            ∏ r ∈ Finset.univ.erase s, (g r a - g r (a.1 - u, a.2 - v))) u := by
        have hfac : ∀ r ∈ (Finset.univ : Finset (Fin t)),
            HasDerivAt (fun x : ℝ => g r a - g r (a.1 - x, a.2 - v)) (dxyAux 1 0 (g r) (a.1 - u, a.2 - v)) u := fun r _ => by
          have h1 : HasDerivAt (fun x : ℝ => g r (a.1 - x, a.2 - v)) (dxyAux 1 0 (g r) (a.1 - u, a.2 - v) * (-1)) u := by
            simpa [Function.comp_def] using
              (hasDerivAt_fst_of_contDiff ((hg_cd r).of_le (by norm_num)) (a.1 - u, a.2 - v)).comp u
                ((hasDerivAt_const u a.1).sub (hasDerivAt_id u))
          exact ((hasDerivAt_const u (g r a)).sub h1).congr_deriv (by ring)
        exact hasDerivAt_finset_prod_aux Finset.univ hfac
      have hW_d : HasDerivAt (fun x : ℝ => w₀ (a.1 - x, a.2 - v))
          (-(Set.indicator ((univ : Set ℝ) ×ˢ E) (dxyAux 1 0 w) (a.1 - u, a.2 - v))) u := by
        by_cases hyE : a.2 - v ∈ E
        · have heq : (fun x : ℝ => w₀ (a.1 - x, a.2 - v)) = fun x => w (a.1 - x, a.2 - v) := by
            ext x; exact indicator_of_mem (show (a.1 - x, a.2 - v) ∈ (univ : Set ℝ) ×ˢ E from ⟨trivial, hyE⟩) w
          rw [heq, indicator_of_mem (show (a.1 - u, a.2 - v) ∈ (univ : Set ℝ) ×ˢ E from ⟨trivial, hyE⟩)]
          have h1 : HasDerivAt (fun x : ℝ => w (a.1 - x, a.2 - v)) (dxyAux 1 0 w (a.1 - u, a.2 - v) * (-1)) u := by
            simpa [Function.comp_def] using
              (hasDerivAt_fst_of_contDiff hw_cd (a.1 - u, a.2 - v)).comp u
                ((hasDerivAt_const u a.1).sub (hasDerivAt_id u))
          exact h1.congr_deriv (by ring)
        · have heq : (fun x : ℝ => w₀ (a.1 - x, a.2 - v)) = fun _ => (0 : ℝ) := by
            ext x; exact indicator_of_notMem (show (a.1 - x, a.2 - v) ∉ (univ : Set ℝ) ×ˢ E from fun h => hyE h.2) w
          rw [heq, indicator_of_notMem (show (a.1 - u, a.2 - v) ∉ (univ : Set ℝ) ×ˢ E from fun h => hyE h.2), neg_zero]
          exact hasDerivAt_const u 0
      have hmul := (hK_d.mul hP_d).mul hW_d
      exact (hmul.congr_of_eventuallyEq (Eventually.of_forall fun x => by dsimp only [G, Pi.mul_apply, Prod.sub_def])).congr_deriv
        (by dsimp only [dG, Pi.mul_apply, Prod.sub_def]; ring)
    · exact continuousAt_dG_x_aux ϱ hg_cd hw_cd a huy
  -- Combine `h_alg`, linearity of integral, and `hdG_eval`!
  have hsum_int : IntegrableOn (fun z => ∑ s : Fin t, dxyAux 1 0 (g s) a * T_B s z) (S ∩ {z | ε ≤ rad z}) volume :=
    integrable_finset_sum_aux Finset.univ fun s _ => (hTB_int s).const_mul _
  have hadd_int : IntegrableOn (fun z => T_A z + ∑ s : Fin t, dxyAux 1 0 (g s) a * T_B s z) (S ∩ {z | ε ≤ rad z}) volume :=
    hTA_int.add hsum_int
  have hF_eq : ∫ z in S ∩ {z | ε ≤ rad z}, F' z =
      (∫ z in S ∩ {z | ε ≤ rad z}, T_A z) +
      (∑ s : Fin t, dxyAux 1 0 (g s) a * ∫ z in S ∩ {z | ε ≤ rad z}, T_B s z) -
      ∫ z in S ∩ {z | ε ≤ rad z}, dG z := by
    have h1 : (fun z => F' z) = fun z => (T_A z + ∑ s : Fin t, dxyAux 1 0 (g s) a * T_B s z) - dG z := funext h_alg
    rw [h1, integral_sub hadd_int hdG_int, integral_add hTA_int hsum_int,
      MeasureTheory.integral_finsetSum _ fun s _ => (hTB_int s).const_mul _]
    congr 2; refine Finset.sum_congr rfl fun s _ => integral_const_mul _ _
  rw [hF_eq, hdG_eval]

/-- Vanishing of the `rad z = ε` boundary integral as `ε → 0⁺` for every interior point `lo < |a.2| < hi`,
by `y ↦ -y` substitution and evenness of `K1 t z * ∏ (∇g_r(a) · z)`. -/
private lemma boundary_term_le_mul_eps (ϱ : GevreyBump) {lo hi d : ℝ}
    (hlo : 0 < lo) (hlt : lo < hi) (hd : 4 * (hi + 1) ≤ d)
    {t : ℕ} {g : Fin t → ℝ × ℝ → ℝ} {B : Fin t → ℝ} (hB : ∀ r, 0 ≤ B r)
    (hg_cd : ∀ r, ContDiff ℝ (2 : ℕ) (g r))
    (hg_bd : ∀ r, ∀ l ≤ 2, ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ l (g r) q‖ ≤ B r)
    {w : ℝ × ℝ → ℝ} {Mw : ℝ} (hMw : 0 ≤ Mw) (hw_cd : ContDiff ℝ (1 : ℕ) w)
    (hw_bd : ∀ q : ℝ × ℝ, |w q| ≤ Mw ∧ ‖fderiv ℝ w q‖ ≤ Mw)
    {a : ℝ × ℝ} (ha_lo : lo < |a.2|) (ha_hi : |a.2| < hi)
    {ε : ℝ} (hε0 : 0 < ε) (hε_lt : ε < bandRad lo)
    (hε_lo : ε < |a.2| - lo) (hε_hi : ε < hi - |a.2|) :
    let E : Set ℝ := cylE lo hi
    let G : ℝ × ℝ → ℝ := fun z =>
      (ϱ.toFun (z.1 / d) * K1 t z) * (∏ r : Fin t, (g r a - g r (a - z))) *
        Set.indicator ((univ : Set ℝ) ×ˢ E) w (a - z)
    |∫ y in (-ε)..ε, (G (-√(ε ^ 2 - y ^ 2), y) - G (√(ε ^ 2 - y ^ 2), y))| ≤
      2 * ε * (((2 * (t : ℝ) + 4) * (2 : ℝ) ^ t * (∏ r : Fin t, B r) * Mw)) := by
  intro E G
  have hhi_pos : 0 < hi := hlo.trans hlt
  have hd_pos : 0 < d := by linarith
  have hB_prod_nn : 0 ≤ ∏ r : Fin t, B r := Finset.prod_nonneg fun r _ => hB r
  have haE : a.2 ∈ E := by
    rcases le_total 0 a.2 with h | h
    · right; rw [abs_of_nonneg h] at ha_lo ha_hi; exact ⟨ha_lo.le, ha_hi.le⟩
    · left; rw [abs_of_nonpos h] at ha_lo ha_hi; exact ⟨by linarith, by linarith⟩
  -- For `y ∈ Icc (-ε) ε`, both `a.2 - y` and `a.2 + y` lie in `E`!
  have hy_mem_E : ∀ y ∈ Icc (-ε) ε, a.2 - y ∈ E ∧ a.2 + y ∈ E := fun y hy => by
    have hy_abs : |y| ≤ ε := abs_le.2 hy
    have h1 : lo < |a.2 - y| ∧ |a.2 - y| < hi := by
      have htri1 := abs_sub_abs_le_abs_sub a.2 y
      have htri2 := abs_sub a.2 y
      exact ⟨by linarith, by linarith⟩
    have h2 : lo < |a.2 + y| ∧ |a.2 + y| < hi := by
      have htri1 := abs_sub_abs_le_abs_sub a.2 (-y)
      rw [sub_neg_eq_add, abs_neg] at htri1
      have htri2 := abs_add_le a.2 y
      exact ⟨by linarith, by linarith⟩
    have hof : ∀ v : ℝ, lo < |v| → |v| < hi → v ∈ E := fun v h1' h2' => by
      rcases le_total 0 v with hv | hv
      · right; rw [abs_of_nonneg hv] at h1' h2'; exact ⟨h1'.le, h2'.le⟩
      · left; rw [abs_of_nonpos hv] at h1' h2'; exact ⟨by linarith, by linarith⟩
    exact ⟨hof (a.2 - y) h1.1 h1.2, hof (a.2 + y) h2.1 h2.2⟩
  -- Substitute `y ↦ -y` in the first half so we pair `G(-z_+(y)) - G(z_+(y))`!
  let z_p : ℝ → ℝ × ℝ := fun y => (√(ε ^ 2 - y ^ 2), y)
  have hzp_rad : ∀ y ∈ Icc (-ε) ε, rad (z_p y) = ε := fun y hy => by
    dsimp only [z_p, rad]
    have hnn : 0 ≤ ε ^ 2 - y ^ 2 := by nlinarith [hy.1, hy.2]
    rw [Real.sq_sqrt hnn, sub_add_cancel, Real.sqrt_sq hε0.le]
  have hzp_ne : ∀ y ∈ Icc (-ε) ε, z_p y ≠ 0 := fun y hy h0 => by
    have := hzp_rad y hy; rw [h0] at this; simp [rad] at this; linarith
  have hG_cont : ∀ sign : ℝ, (sign = 1 ∨ sign = -1) →
      ContinuousOn (fun y : ℝ => G (sign * √(ε ^ 2 - y ^ 2), y)) (Icc (-ε) ε) := fun sign hsign => by
    have hpath : ContinuousOn (fun y : ℝ => (sign * √(ε ^ 2 - y ^ 2), y)) (Icc (-ε) ε) :=
      (continuous_const.mul (Real.continuous_sqrt.comp (continuous_const.sub (continuous_id.pow 2)))).prodMk continuous_id
        |>.continuousOn
    have hpath_ne : ∀ y ∈ Icc (-ε) ε, (sign * √(ε ^ 2 - y ^ 2), y) ≠ (0, 0) := fun y hy h0 => by
      have hsq : (sign * √(ε ^ 2 - y ^ 2)) ^ 2 + y ^ 2 = ε ^ 2 := by
        have hs2 : sign ^ 2 = 1 := by rcases hsign with rfl | rfl <;> norm_num
        rw [mul_pow, hs2, one_mul, Real.sq_sqrt (by nlinarith [hy.1, hy.2])]; ring
      have h0' : (sign * √(ε ^ 2 - y ^ 2)) ^ 2 + y ^ 2 = 0 := by
        have h1 : sign * √(ε ^ 2 - y ^ 2) = 0 := congrArg Prod.fst h0
        have h2 : y = 0 := congrArg Prod.snd h0
        rw [h1, h2]; ring
      nlinarith
    have hcongr : EqOn (fun y : ℝ => G (sign * √(ε ^ 2 - y ^ 2), y))
        (fun y : ℝ => (ϱ.toFun (sign * √(ε ^ 2 - y ^ 2) / d) * K1 t (sign * √(ε ^ 2 - y ^ 2), y)) *
          (∏ r : Fin t, (g r a - g r (a - (sign * √(ε ^ 2 - y ^ 2), y)))) *
          w (a - (sign * √(ε ^ 2 - y ^ 2), y))) (Icc (-ε) ε) := fun y hy => by
      dsimp only [G]
      rw [indicator_of_mem (show a - (sign * √(ε ^ 2 - y ^ 2), y) ∈ (univ : Set ℝ) ×ˢ E from ⟨trivial, (hy_mem_E y hy).1⟩)]
    refine ContinuousOn.congr ?_ hcongr
    have hK1_c : ContinuousOn (fun y : ℝ => K1 t (sign * √(ε ^ 2 - y ^ 2), y)) (Icc (-ε) ε) :=
      (continuousOn_K1 t).comp hpath (fun y hy => hpath_ne y hy)
    have hϱ_c : ContinuousOn (fun y : ℝ => ϱ.toFun (sign * √(ε ^ 2 - y ^ 2) / d)) (Icc (-ε) ε) :=
      (ϱ.smooth.continuous.comp ((continuous_const.mul
        (Real.continuous_sqrt.comp (continuous_const.sub (continuous_id.pow 2)))).div_const d)).continuousOn
    have hP_c : ContinuousOn (fun y : ℝ => ∏ r : Fin t, (g r a - g r (a - (sign * √(ε ^ 2 - y ^ 2), y)))) (Icc (-ε) ε) :=
      (continuous_finset_prod_aux Finset.univ fun r _ =>
        continuous_const.sub ((hg_cd r).continuous.comp (continuous_const.sub
          ((continuous_const.mul (Real.continuous_sqrt.comp (continuous_const.sub (continuous_id.pow 2)))).prodMk continuous_id)))).continuousOn
    have hW_c : ContinuousOn (fun y : ℝ => w (a - (sign * √(ε ^ 2 - y ^ 2), y))) (Icc (-ε) ε) :=
      (hw_cd.continuous.comp (continuous_const.sub
        ((continuous_const.mul (Real.continuous_sqrt.comp (continuous_const.sub (continuous_id.pow 2)))).prodMk continuous_id))).continuousOn
    exact ((hϱ_c.mul hK1_c).mul hP_c).mul hW_c
  have hint_neg : IntervalIntegrable (fun y => G (-√(ε ^ 2 - y ^ 2), y)) volume (-ε) ε := by
    have h1 := hG_cont (-1) (Or.inr rfl)
    rw [← Set.uIcc_of_le (by linarith : -ε ≤ ε)] at h1
    simpa using h1.intervalIntegrable
  have hint_pos : IntervalIntegrable (fun y => G (√(ε ^ 2 - y ^ 2), y)) volume (-ε) ε := by
    have h1 := hG_cont 1 (Or.inl rfl)
    rw [← Set.uIcc_of_le (by linarith : -ε ≤ ε)] at h1
    simpa using h1.intervalIntegrable
  have hsymm : (∫ y in (-ε)..ε, (G (-√(ε ^ 2 - y ^ 2), y) - G (√(ε ^ 2 - y ^ 2), y))) =
      ∫ y in (-ε)..ε, (G (-z_p y) - G (z_p y)) := by
    rw [intervalIntegral.integral_sub hint_neg hint_pos]
    have hcomp := intervalIntegral.integral_comp_neg (a := -ε) (b := ε) (f := fun y => G (-√(ε ^ 2 - y ^ 2), y))
    have hpt_neg : ∀ y : ℝ, G (-√(ε ^ 2 - (-y) ^ 2), -y) = G (-z_p y) := fun y => by
      congr 1; ext <;> simp [z_p]
    have hrew : (∫ y in (-ε)..ε, G (-√(ε ^ 2 - y ^ 2), y)) = ∫ y in (-ε)..ε, G (-z_p y) := by
      have h1 : (∫ y in (-ε)..ε, G (-√(ε ^ 2 - (-y) ^ 2), -y)) = ∫ y in (-ε)..ε, G (-√(ε ^ 2 - y ^ 2), y) := by
        simpa [neg_neg] using hcomp
      rw [← h1]
      exact intervalIntegral.integral_congr fun y _ => hpt_neg y
    have hint_neg' : IntervalIntegrable (fun y => G (-z_p y)) volume (-ε) ε := by
      have hc : ContinuousOn (fun y => G (-z_p y)) (Icc (-ε) ε) := by
        have h1 := (hG_cont (-1) (Or.inr rfl)).comp continuous_neg.continuousOn
          (fun y (hy : y ∈ Icc (-ε) ε) => show -y ∈ Icc (-ε) ε from ⟨by linarith [hy.2], by linarith [hy.1]⟩)
        refine h1.congr fun y _ => ?_
        change G (-z_p y) = G (-1 * √(ε ^ 2 - (-y) ^ 2), -y)
        congr 1; ext <;> simp [z_p]
      rw [← Set.uIcc_of_le (by linarith : -ε ≤ ε)] at hc
      exact hc.intervalIntegrable
    rw [hrew, ← intervalIntegral.integral_sub hint_neg' hint_pos]
  rw [hsymm]
  -- Pointwise bound `|G(-z_p y) - G(z_p y)| ≤ (2t + 4) * 2^t * (∏ B_r) * Mw` for all `y ∈ Icc (-ε) ε`!
  have hpt : ∀ y ∈ Icc (-ε) ε,
      |G (-z_p y) - G (z_p y)| ≤ (2 * (t : ℝ) + 4) * (2 : ℝ) ^ t * (∏ r : Fin t, B r) * Mw := by
    intro y hy
    let z := z_p y
    have hrz : rad z = ε := hzp_rad y hy
    have hz_ne : z ≠ 0 := hzp_ne y hy
    have hnz_ne : -z ≠ 0 := neg_ne_zero.2 hz_ne
    have hϱ_pos : ϱ.toFun (z.1 / d) = 1 := by
      apply ϱ.one; rw [abs_div, abs_of_pos hd_pos, div_le_iff₀ hd_pos]
      have hz1 : |z.1| ≤ ε := by
        have := Real.le_sqrt_of_sq_le (by rw [sq_abs]; linarith [sq_nonneg z.2] : |z.1| ^ 2 ≤ z.1 ^ 2 + z.2 ^ 2)
        change |z.1| ≤ rad z at this; linarith
      have : bandRad lo < 1 := bandRad_lt_one; linarith
    have hϱ_neg : ϱ.toFun ((-z).1 / d) = 1 := by
      apply ϱ.one; rw [Prod.fst_neg, neg_div, abs_neg, abs_div, abs_of_pos hd_pos, div_le_iff₀ hd_pos]
      have hz1 : |z.1| ≤ ε := by
        have := Real.le_sqrt_of_sq_le (by rw [sq_abs]; linarith [sq_nonneg z.2] : |z.1| ^ 2 ≤ z.1 ^ 2 + z.2 ^ 2)
        change |z.1| ≤ rad z at this; linarith
      have : bandRad lo < 1 := bandRad_lt_one; linarith
    have hmem_m : a - z ∈ (univ : Set ℝ) ×ˢ E := ⟨trivial, (hy_mem_E y hy).1⟩
    have hmem_p : a - (-z) ∈ (univ : Set ℝ) ×ˢ E := ⟨trivial, by simpa [z, z_p, sub_neg_eq_add] using (hy_mem_E y hy).2⟩
    let L : ℝ × ℝ → ℝ := fun u =>
      ∑ b : Fin t → Bool, (∏ r : Fin t, if b r then dxyAux 0 1 (g r) a else dxyAux 1 0 (g r) a) *
        (∏ r : Fin t, if b r then u.2 else u.1)
    let P : ℝ × ℝ → ℝ := fun u => ∏ r : Fin t, (g r a - g r (a - u))
    have hG_p : G z = K1 t z * P z * w (a - z) := by
      dsimp only [G, P]; rw [hϱ_pos, one_mul, indicator_of_mem hmem_m]
    have hG_m : G (-z) = K1 t (-z) * P (-z) * w (a + z) := by
      dsimp only [G, P]; rw [hϱ_neg, one_mul, indicator_of_mem hmem_p, sub_neg_eq_add]
    have hL_neg : L (-z) = (-1 : ℝ) ^ t * L z := by
      dsimp only [L]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => ?_
      have hprod_n : ∏ r : Fin t, (if b r then (-z).2 else (-z).1) = (-1 : ℝ) ^ t * ∏ r : Fin t, (if b r then z.2 else z.1) := by
        have hstep : ∀ r : Fin t, (if b r then (-z).2 else (-z).1) = (-1 : ℝ) * (if b r then z.2 else z.1) := fun r => by
          cases b r <;> simp
        simp_rw [hstep, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [hprod_n]; ring
    have hK1L_even : K1 t (-z) * L (-z) = K1 t z * L z := by
      rw [K1_neg, hL_neg]
      have hsq : (-1 : ℝ) ^ t * (-1 : ℝ) ^ t = 1 := by rw [← pow_add, ← two_mul, pow_mul]; norm_num
      calc (-1 : ℝ) ^ t * K1 t z * ((-1 : ℝ) ^ t * L z) = ((-1 : ℝ) ^ t * (-1 : ℝ) ^ t) * (K1 t z * L z) := by ring
        _ = K1 t z * L z := by rw [hsq, one_mul]
    have hK1_bd : |K1 t z| ≤ ε⁻¹ ^ (t + 1) := by rw [← hrz]; exact abs_K1_le t hz_ne
    have hK1n_bd : |K1 t (-z)| ≤ ε⁻¹ ^ (t + 1) := by rw [K1_neg, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]; exact hK1_bd
    have hP_tay : |P z - L z| ≤ (t : ℝ) * (2 : ℝ) ^ t * (∏ r : Fin t, B r) * ε ^ (t + 1) := by
      rw [← hrz]
      exact prod_diff_taylor_cylE hlo t hB hg_cd (fun r l hl q _ => hg_bd r l hl q) haE hmem_m.2 (hrz.symm ▸ hε_lt)
    have hPn_tay : |P (-z) - L (-z)| ≤ (t : ℝ) * (2 : ℝ) ^ t * (∏ r : Fin t, B r) * ε ^ (t + 1) := by
      have hrz' : rad (-z) = ε := by rw [rad_neg, hrz]
      rw [← hrz']
      exact prod_diff_taylor_cylE hlo t hB hg_cd (fun r l hl q _ => hg_bd r l hl q) haE hmem_p.2 (hrz'.symm ▸ hε_lt)
    have hL_bd : |L z| ≤ (2 : ℝ) ^ t * (∏ r : Fin t, B r) * ε ^ t := by
      have hL_eq : L z = ∏ r : Fin t, (dxyAux 1 0 (g r) a * z.1 + dxyAux 0 1 (g r) a * z.2) := by
        have h1 : ∀ r : Fin t, (dxyAux 1 0 (g r) a * z.1 + dxyAux 0 1 (g r) a * z.2) =
            ∑ c : Bool, (if c then dxyAux 0 1 (g r) a else dxyAux 1 0 (g r) a) * (if c then z.2 else z.1) := fun r => by
          simp [add_comm]
        dsimp only [L]
        simp_rw [h1, Fintype.prod_sum, Finset.prod_mul_distrib]
      rw [hL_eq, Finset.abs_prod]
      have hd1 : ∀ r (i j : ℕ), i + j = 1 → |dxyAux i j (g r) a| ≤ B r := fun r i j hij => by
        dsimp only [dxyAux]; rw [← Real.norm_eq_abs]
        have h1 := (iteratedFDeriv ℝ (i + j) (g r) a).le_opNorm
          (fun l : Fin (i + j) => if (l : ℕ) < i then (1, 0) else (0, 1))
        have hp1 : ∏ l : Fin (i + j), ‖if (l : ℕ) < i then ((1 : ℝ), (0 : ℝ)) else (0, 1)‖ = 1 := by
          refine Finset.prod_eq_one fun l _ => ?_; split_ifs <;> simp [Prod.norm_def]
        rw [hp1, mul_one] at h1; exact h1.trans (hg_bd r (i + j) (by omega) a)
      have hz1 : |z.1| ≤ ε := by
        have := Real.le_sqrt_of_sq_le (by rw [sq_abs]; linarith [sq_nonneg z.2] : |z.1| ^ 2 ≤ z.1 ^ 2 + z.2 ^ 2)
        change |z.1| ≤ rad z at this; linarith
      have hz2 : |z.2| ≤ ε := by
        have := Real.le_sqrt_of_sq_le (by rw [sq_abs]; linarith [sq_nonneg z.1] : |z.2| ^ 2 ≤ z.1 ^ 2 + z.2 ^ 2)
        change |z.2| ≤ rad z at this; linarith
      calc ∏ r ∈ (Finset.univ : Finset (Fin t)), |dxyAux 1 0 (g r) a * z.1 + dxyAux 0 1 (g r) a * z.2|
          ≤ ∏ r ∈ (Finset.univ : Finset (Fin t)), (2 * B r * ε) :=
            finset_prod_le_prod_of_nonneg Finset.univ (fun _ _ => abs_nonneg _) (fun r _ => by
              have h1 := abs_add_le (dxyAux 1 0 (g r) a * z.1) (dxyAux 0 1 (g r) a * z.2)
              rw [abs_mul, abs_mul] at h1
              have ha1 := mul_le_mul (hd1 r 1 0 rfl) hz1 (abs_nonneg _) (hB r)
              have ha2 := mul_le_mul (hd1 r 0 1 rfl) hz2 (abs_nonneg _) (hB r)
              linarith)
        _ = (2 : ℝ) ^ t * (∏ r : Fin t, B r) * ε ^ t := by
            simp_rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hw_diff : |w (a + z) - w (a - z)| ≤ 2 * Mw * ε := by
      have hlip := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (s := univ)
        (fun q _ => hw_cd.differentiable (by simp) q) (fun q _ => (hw_bd q).2) convex_univ
        (mem_univ (a - z)) (mem_univ (a + z))
      have hnorm : ‖(a + z) - (a - z)‖ ≤ 2 * ε := by
        rw [show (a + z) - (a - z) = (2 : ℝ) • z by ext <;> simp <;> ring, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
        have hnz : ‖z‖ ≤ rad z := by
          rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
          exact max_le (Real.le_sqrt_of_sq_le (by rw [sq_abs]; linarith [sq_nonneg z.2]))
            (Real.le_sqrt_of_sq_le (by rw [sq_abs]; linarith [sq_nonneg z.1]))
        linarith
      rw [Real.norm_eq_abs] at hlip
      calc |w (a + z) - w (a - z)| ≤ Mw * ‖(a + z) - (a - z)‖ := hlip
        _ ≤ Mw * (2 * ε) := mul_le_mul_of_nonneg_left hnorm hMw
        _ = 2 * Mw * ε := by ring
    -- Split `G(-z) - G(z) = K1(-z)(P(-z)-L(-z))w(a+z) - K1(z)(P(z)-L(z))w(a-z) + K1(z)L(z)(w(a+z)-w(a-z))`!
    have hdecomp : G (-z) - G z =
        K1 t (-z) * (P (-z) - L (-z)) * w (a + z) -
        K1 t z * (P z - L z) * w (a - z) +
        (K1 t z * L z) * (w (a + z) - w (a - z)) := by
      rw [hG_m, hG_p]
      calc K1 t (-z) * P (-z) * w (a + z) - K1 t z * P z * w (a - z)
          = K1 t (-z) * (P (-z) - L (-z)) * w (a + z) - K1 t z * (P z - L z) * w (a - z) +
              (K1 t (-z) * L (-z)) * w (a + z) - (K1 t z * L z) * w (a - z) := by ring
        _ = _ := by rw [hK1L_even]; ring
    have hε_cancel : ε⁻¹ ^ (t + 1) * ε ^ (t + 1) = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ hε0.ne', one_pow]
    have hε_cancel2 : ε⁻¹ ^ (t + 1) * ε ^ t * ε = 1 := by
      rw [mul_assoc, ← pow_succ, hε_cancel]
    have hT1 : |K1 t (-z) * (P (-z) - L (-z)) * w (a + z)| ≤ (t : ℝ) * (2 : ℝ) ^ t * (∏ r : Fin t, B r) * Mw := by
      rw [abs_mul, abs_mul]
      calc |K1 t (-z)| * |P (-z) - L (-z)| * |w (a + z)|
          ≤ ε⁻¹ ^ (t + 1) * ((t : ℝ) * (2 : ℝ) ^ t * (∏ r : Fin t, B r) * ε ^ (t + 1)) * Mw :=
            mul_le_mul (mul_le_mul hK1n_bd hPn_tay (abs_nonneg _) (by positivity)) (hw_bd _).1 (abs_nonneg _) (by positivity)
        _ = (t : ℝ) * (2 : ℝ) ^ t * (∏ r : Fin t, B r) * Mw * (ε⁻¹ ^ (t + 1) * ε ^ (t + 1)) := by ring
        _ = _ := by rw [hε_cancel, mul_one]
    have hT2 : |K1 t z * (P z - L z) * w (a - z)| ≤ (t : ℝ) * (2 : ℝ) ^ t * (∏ r : Fin t, B r) * Mw := by
      rw [abs_mul, abs_mul]
      calc |K1 t z| * |P z - L z| * |w (a - z)|
          ≤ ε⁻¹ ^ (t + 1) * ((t : ℝ) * (2 : ℝ) ^ t * (∏ r : Fin t, B r) * ε ^ (t + 1)) * Mw :=
            mul_le_mul (mul_le_mul hK1_bd hP_tay (abs_nonneg _) (by positivity)) (hw_bd _).1 (abs_nonneg _) (by positivity)
        _ = (t : ℝ) * (2 : ℝ) ^ t * (∏ r : Fin t, B r) * Mw * (ε⁻¹ ^ (t + 1) * ε ^ (t + 1)) := by ring
        _ = _ := by rw [hε_cancel, mul_one]
    have hT3 : |(K1 t z * L z) * (w (a + z) - w (a - z))| ≤ 2 * (2 : ℝ) ^ t * (∏ r : Fin t, B r) * Mw := by
      rw [abs_mul, abs_mul]
      calc |K1 t z| * |L z| * |w (a + z) - w (a - z)|
          ≤ ε⁻¹ ^ (t + 1) * ((2 : ℝ) ^ t * (∏ r : Fin t, B r) * ε ^ t) * (2 * Mw * ε) :=
            mul_le_mul (mul_le_mul hK1_bd hL_bd (abs_nonneg _) (by positivity)) hw_diff (abs_nonneg _) (by positivity)
        _ = 2 * (2 : ℝ) ^ t * (∏ r : Fin t, B r) * Mw * (ε⁻¹ ^ (t + 1) * ε ^ t * ε) := by ring
        _ = _ := by rw [hε_cancel2, mul_one]
    rw [hdecomp]
    have htri1 := abs_add_le (K1 t (-z) * (P (-z) - L (-z)) * w (a + z) - K1 t z * (P z - L z) * w (a - z))
      ((K1 t z * L z) * (w (a + z) - w (a - z)))
    have htri2 := abs_sub (K1 t (-z) * (P (-z) - L (-z)) * w (a + z)) (K1 t z * (P z - L z) * w (a - z))
    have hnn : 0 ≤ (2 : ℝ) ^ t * (∏ r : Fin t, B r) * Mw := by positivity
    linarith
  have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := -ε) (b := ε)
    (C := (2 * (t : ℝ) + 4) * (2 : ℝ) ^ t * (∏ r : Fin t, B r) * Mw)
    (fun y hy => by
      rw [Set.uIoc_of_le (by linarith : -ε ≤ ε)] at hy
      rw [Real.norm_eq_abs]; exact hpt y ⟨hy.1.le, hy.2⟩)
  rw [Real.norm_eq_abs, show |ε - (-ε)| = 2 * ε by rw [sub_neg_eq_add, abs_of_pos (by linarith)]; ring] at hbd
  linarith

/-- **Master `L²(cyl)` bound for `∂_x (multilinKern ϱ d lo hi g w)` (valid for ALL `t : ℕ`,
including `t = 0` for `Z = 0` and `t = n + 1` for the Legendre series!), uniform in `N ≥ N₀` and `d ≥ 4 * (hi + 1)`.** -/
theorem dx_multilinKern_ibp_L2 (ϱ : GevreyBump) {lo hi N₀ : ℝ}
    (hlo : 0 < lo) (hlt : lo < hi) (hN₀ : 0 < N₀) :
    ∃ C_ibp : ℝ, 0 < C_ibp ∧
      ∀ (N d : ℝ), N₀ ≤ N → 4 * (hi + 1) ≤ d →
      ∀ (t : ℕ) (g : Fin t → ℝ × ℝ → ℝ) (B : Fin t → ℝ),
        (∀ r, 0 ≤ B r) →
        (∀ r, ContDiff ℝ (2 : ℕ) (g r)) →
        (∀ r, ∀ l ≤ 2, ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ l (g r) q‖ ≤ B r) →
      ∀ (w : ℝ × ℝ → ℝ) (W Mw : ℝ), 0 ≤ W → 0 ≤ Mw →
        (∀ a : ℝ × ℝ, w (a.1 + 2 * π * N, a.2) = w a) →
        ContDiff ℝ (1 : ℕ) w →
        (∀ q : ℝ × ℝ, |w q| ≤ Mw ∧ ‖fderiv ℝ w q‖ ≤ Mw) →
        (∫ a, w a ^ 2 ∂(cylμ (2 * π * N) lo hi)) ≤ W ^ 2 →
        AEStronglyMeasurable (fun a => deriv (fun x => multilinKern ϱ d lo hi g w (x, a.2)) a.1) (cylμ (2 * π * N) lo hi) ∧
        Integrable (fun a => (deriv (fun x => multilinKern ϱ d lo hi g w (x, a.2)) a.1) ^ 2) (cylμ (2 * π * N) lo hi) ∧
        ∫ a, (deriv (fun x => multilinKern ϱ d lo hi g w (x, a.2)) a.1) ^ 2 ∂(cylμ (2 * π * N) lo hi) ≤
          (C_ibp * ((t : ℝ) + 1) * (4 * (bandRad lo)⁻¹) ^ t * (∏ r : Fin t, B r) * W) ^ 2 := by
  have hhi_pos : 0 < hi := hlo.trans hlt
  let r₀ : ℝ := bandRad lo
  have hr₀_pos : 0 < r₀ := bandRad_pos hlo
  have hr₀_lt1 : r₀ < 1 := bandRad_lt_one
  have hr₀_inv_gt1 : 1 ≤ r₀⁻¹ := (one_le_inv₀ hr₀_pos).2 hr₀_lt1.le
  obtain ⟨C_cz, hCcz_pos, hCZ⟩ := odd_cz_multilin_L2 hlo hlt hN₀
  obtain ⟨hϱ'_lt, hϱ'_ge, Mϱ', hMϱ'_nn, hMϱ'⟩ := gevreyBump_deriv_props_aux ϱ
  let M_fb : ℝ := 8 * hi / r₀ ^ 2 + 8 * hi
  let C_K : ℝ := 4 + 16 * Mϱ' * hi + 4 * M_fb
  have hCK_pos : 0 < C_K := by dsimp only [C_K, M_fb]; positivity
  let C_ibp : ℝ := 2 * C_cz * C_K
  refine ⟨C_ibp, by dsimp only [C_ibp]; positivity, ?_⟩
  intro N d hN_ge hd t g B hB hg_cd hg_bd w W Mw hW hMw hw_per hw_cd hw_bd hw_L2
  have hN_pos : 0 < N := lt_of_lt_of_le hN₀ hN_ge
  have hP_pos : 0 < 2 * π * N := by positivity
  let E : Set ℝ := cylE lo hi
  have hE_meas : MeasurableSet E := measurableSet_Icc.union measurableSet_Icc
  let μ : Measure (ℝ × ℝ) := cylμ (2 * π * N) lo hi
  let S : Set (ℝ × ℝ) := (univ : Set ℝ) ×ˢ Icc (-(2 * hi)) (2 * hi)
  have hS_meas : MeasurableSet S := MeasurableSet.univ.prod measurableSet_Icc
  have hB_prod_nn : 0 ≤ ∏ r : Fin t, B r := Finset.prod_nonneg fun r _ => hB r
  have hw_dxy_bd : ∀ q : ℝ × ℝ, |w q| ≤ Mw ∧ |dxyAux 1 0 w q| ≤ Mw := fun q =>
    ⟨(hw_bd q).1, by
      have h1 : dxyAux 1 0 w q = fderiv ℝ w q (1, 0) := by
        dsimp only [dxyAux]; rw [iteratedFDeriv_one_apply]; congr 1
      rw [h1, ← Real.norm_eq_abs]
      calc ‖fderiv ℝ w q (1, 0)‖ ≤ ‖fderiv ℝ w q‖ * ‖((1 : ℝ), (0 : ℝ))‖ := (fderiv ℝ w q).le_opNorm _
        _ ≤ Mw * 1 := by rw [show ‖((1 : ℝ), (0 : ℝ))‖ = 1 by simp [Prod.norm_def]]; exact mul_le_mul_of_nonneg_right (hw_bd q).2 zero_le_one
        _ = Mw := mul_one Mw⟩
  have hw_meas : AEStronglyMeasurable w μ := hw_cd.continuous.aestronglyMeasurable
  have hw_sq_int : Integrable (fun a => w a ^ 2) μ := by
    have : IsFiniteMeasure μ := isFiniteMeasure_cylμ hP_pos hlo hlt
    exact Integrable.of_bound (hw_meas.pow 2) (Mw ^ 2) (Eventually.of_forall fun a => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hw_bd a).1 2)
  -- Sequence `εseq k = r₀ / (k + 2)` in `(0, r₀)` converging to `0`!
  let εseq : ℕ → ℝ := fun k => r₀ / ((k : ℝ) + 2)
  have hεseq : ∀ k, 0 < εseq k ∧ εseq k < r₀ := fun k =>
    ⟨by dsimp only [εseq]; positivity,
     by dsimp only [εseq]; rw [div_lt_iff₀ (by positivity)]; nlinarith [Nat.cast_nonneg (α := ℝ) k]⟩
  have hε_tend : Tendsto εseq atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  -- Define `K2_d` and `K1_d` and the truncated CZ sum `H k a := T_A(ε_k, a) + ∑ s, (∂_x g_s a) * T_{B,s}(ε_k, a)`!
  let K1_d : ℝ × ℝ → ℝ := fun z => ϱ.toFun (z.1 / d) * K1 t z
  let K2_d : ℝ × ℝ → ℝ := fun z => (d⁻¹ * deriv ϱ.toFun (z.1 / d)) * K1 t z + ϱ.toFun (z.1 / d) * K2 t z
  let T_A : ℕ → ℝ × ℝ → ℝ := fun k a =>
    ∫ z in S ∩ {z | εseq k ≤ rad z}, K2_d z * (∏ r : Fin t, (g r a - g r (a - z))) *
      Set.indicator ((univ : Set ℝ) ×ˢ E) w (a - z)
  let T_B : ℕ → Fin t → ℝ × ℝ → ℝ := fun k s a =>
    ∫ z in S ∩ {z | εseq k ≤ rad z}, K1_d z * (∏ r ∈ Finset.univ.erase s, (g r a - g r (a - z))) *
      Set.indicator ((univ : Set ℝ) ×ˢ E) w (a - z)
  let H : ℕ → ℝ × ℝ → ℝ := fun k a => T_A k a + ∑ s : Fin t, dxyAux 1 0 (g s) a * T_B k s a
  -- Step 1: Uniform `L²(μ)` bound on `T_A k` via `odd_cz_multilin_L2` + `velKern2_props` + `velKern2_far_bound_aux`!
  obtain ⟨_, _, hK2_p⟩ := velKern2_props ϱ hlo hlt hd t
  have hK2_far_M := velKern2_far_bound_aux ϱ hlo hlt hd hϱ'_lt hϱ'_ge hMϱ'_nn hMϱ' t
  have hTA_L2 : ∀ k, AEStronglyMeasurable (T_A k) μ ∧ Integrable (fun a => T_A k a ^ 2) μ ∧
      ∫ a, T_A k a ^ 2 ∂μ ≤ (C_cz * C_K * ((t : ℝ) + 1) * (4 * r₀⁻¹) ^ t * (∏ r : Fin t, B r) * W) ^ 2 := by
    intro k
    have hraw := hCZ N hN_ge t K2_d (fun z => if z = 0 then 0 else rad z ^ (t + 2) * K2 t z)
      (3 * (t : ℝ) + 1) (16 * Mϱ' * hi + (3 * (t : ℝ) + 1) * r₀⁻¹ ^ t * M_fb)
      (by positivity) (by dsimp only [M_fb]; positivity)
      hK2_p.2.2.1 hK2_p.2.2.2.1 hK2_p.2.2.2.2.1 hK2_p.2.2.2.2.2.1
      (fun {c} hc u => hK2_p.2.2.2.2.2.2.1 hc u) hK2_p.2.2.2.2.2.2.2.1
      hK2_p.2.2.2.2.2.2.2.2.1 hK2_far_M
      g B hB hg_cd (fun r l hl q _ => hg_bd r l hl q) w W hW hw_per hw_meas hw_L2 hw_sq_int
      (εseq k) (hεseq k).1 (hεseq k).2
    refine ⟨hraw.1, hraw.2.1, hraw.2.2.trans ?_⟩
    have hM_le : (3 * (t : ℝ) + 1) + (16 * Mϱ' * hi + (3 * (t : ℝ) + 1) * r₀⁻¹ ^ t * M_fb) ≤
        C_K * ((t : ℝ) + 1) * r₀⁻¹ ^ t := by
      have h1pow : (1 : ℝ) ≤ r₀⁻¹ ^ t := one_le_pow₀ hr₀_inv_gt1
      have h1le : (1 : ℝ) ≤ (t : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) t]
      have h3le : 3 * (t : ℝ) + 1 ≤ 4 * ((t : ℝ) + 1) := by linarith
      have h16_nn : 0 ≤ 16 * Mϱ' * hi := by positivity
      have hfb_nn : 0 ≤ r₀⁻¹ ^ t * M_fb := by dsimp only [M_fb]; positivity
      have h1_tr : (1 : ℝ) ≤ ((t : ℝ) + 1) * r₀⁻¹ ^ t :=
        h1pow.trans (le_mul_of_one_le_left (zero_le_one.trans h1pow) h1le)
      dsimp only [C_K]
      nlinarith [mul_le_mul_of_nonneg_right h3le (zero_le_one.trans h1pow),
        mul_le_mul_of_nonneg_right h3le hfb_nn,
        mul_le_mul_of_nonneg_left h1_tr h16_nn]
    have hbd : C_cz * ((3 * (t : ℝ) + 1) + (16 * Mϱ' * hi + (3 * (t : ℝ) + 1) * r₀⁻¹ ^ t * M_fb)) *
          (4 : ℝ) ^ t * (∏ r : Fin t, B r) * W ≤
        C_cz * C_K * ((t : ℝ) + 1) * (4 * r₀⁻¹) ^ t * (∏ r : Fin t, B r) * W := by
      rw [mul_pow]
      calc C_cz * ((3 * (t : ℝ) + 1) + (16 * Mϱ' * hi + (3 * (t : ℝ) + 1) * r₀⁻¹ ^ t * M_fb)) *
              (4 : ℝ) ^ t * (∏ r : Fin t, B r) * W
          ≤ C_cz * (C_K * ((t : ℝ) + 1) * r₀⁻¹ ^ t) * (4 : ℝ) ^ t * (∏ r : Fin t, B r) * W := by gcongr
        _ = _ := by ring
    exact pow_le_pow_left₀ (by dsimp only [M_fb]; positivity) hbd 2
  -- Step 2: Uniform `L²(μ)` bound on `∑ s, (∂_x g_s) * T_B k s` via `odd_cz_multilin_L2` + `velKern1_props`!
  have hTB_sum_L2 : ∀ k,
      AEStronglyMeasurable (fun a => ∑ s : Fin t, dxyAux 1 0 (g s) a * T_B k s a) μ ∧
      Integrable (fun a => (∑ s : Fin t, dxyAux 1 0 (g s) a * T_B k s a) ^ 2) μ ∧
      ∫ a, (∑ s : Fin t, dxyAux 1 0 (g s) a * T_B k s a) ^ 2 ∂μ ≤
        (C_cz * C_K * ((t : ℝ) + 1) * (4 * r₀⁻¹) ^ t * (∏ r : Fin t, B r) * W) ^ 2 := by
    intro k
    cases t with
    | zero =>
      simp only [Finset.univ_eq_empty, Finset.sum_empty]
      exact ⟨aestronglyMeasurable_const, by simp, by simp; positivity⟩
    | succ m =>
      have hK1_p := velKern1_props ϱ hlo hlt hd m
      have hterm : ∀ s : Fin (m + 1),
          AEStronglyMeasurable (fun a => dxyAux 1 0 (g s) a * T_B k s a) μ ∧
          Integrable (fun a => (dxyAux 1 0 (g s) a * T_B k s a) ^ 2) μ ∧
          ∫ a, (dxyAux 1 0 (g s) a * T_B k s a) ^ 2 ∂μ ≤
            (C_cz * C_K * (4 * r₀⁻¹) ^ (m + 1) * (∏ r : Fin (m + 1), B r) * W) ^ 2 := by
        intro s
        -- Reindex `Finset.univ.erase s` via `s.succAbove : Fin m → Fin (m + 1)`!
        let g' : Fin m → ℝ × ℝ → ℝ := fun r => g (s.succAbove r)
        let B' : Fin m → ℝ := fun r => B (s.succAbove r)
        have hTB_eq : ∀ a : ℝ × ℝ, T_B k s a =
            ∫ z in S ∩ {z | εseq k ≤ rad z}, K1_d z * (∏ r : Fin m, (g' r a - g' r (a - z))) *
              Set.indicator ((univ : Set ℝ) ×ˢ E) w (a - z) := fun a => by
          dsimp only [T_B, g']
          refine setIntegral_congr_ae (hS_meas.inter (measurableSet_le measurable_const
            (Real.continuous_sqrt.comp ((continuous_fst.pow 2).add (continuous_snd.pow 2))).measurable))
            (Eventually.of_forall fun z _ => ?_)
          congr 2
          have himg : Finset.image s.succAbove Finset.univ = Finset.univ.erase s := by
            ext r; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
            constructor
            · rintro ⟨j, rfl⟩; exact Fin.succAbove_ne s j
            · intro hne; exact Fin.exists_succAbove_eq hne
          rw [← himg, Finset.prod_image (fun i _ j _ hij => s.succAbove_right_injective hij)]
        have hB'_prod : B s * ∏ r : Fin m, B' r = ∏ r : Fin (m + 1), B r := by
          dsimp only [B']; exact (Fin.prod_univ_succAbove B s).symm
        have hraw := hCZ N hN_ge m K1_d (Lpoly (m + 1)) 1 (r₀⁻¹ ^ m * M_fb)
          zero_le_one hK1_p.1 hK1_p.2.1 hK1_p.2.2.1 hK1_p.2.2.2.1 hK1_p.2.2.2.2.1
          (fun {c} hc u => hK1_p.2.2.2.2.2.1 hc u) hK1_p.2.2.2.2.2.2.1
          hK1_p.2.2.2.2.2.2.2.1 hK1_p.2.2.2.2.2.2.2.2
          g' B' (fun r => hB _) (fun r => hg_cd _) (fun r l hl q _ => hg_bd _ l hl q)
          w W hW hw_per hw_meas hw_L2 hw_sq_int (εseq k) (hεseq k).1 (hεseq k).2
        have hTB_eq_fn : T_B k s = fun a => ∫ z in S ∩ {z | εseq k ≤ rad z},
            K1_d z * (∏ r : Fin m, (g' r a - g' r (a - z))) * Set.indicator ((univ : Set ℝ) ×ˢ E) w (a - z) :=
          funext hTB_eq
        rw [← hTB_eq_fn] at hraw
        have hdgs_cont : Continuous (dxyAux 1 0 (g s)) := (dxyAux_contDiff (m := 2) (by norm_num) (hg_cd s)).continuous
        have hm_p : AEStronglyMeasurable (fun a => dxyAux 1 0 (g s) a * T_B k s a) μ :=
          hdgs_cont.aestronglyMeasurable.mul hraw.1
        have hsq_p : Integrable (fun a => (dxyAux 1 0 (g s) a * T_B k s a) ^ 2) μ := by
          refine (hraw.2.1.const_mul (B s ^ 2)).mono' (hm_p.pow 2) (Eventually.of_forall fun a => ?_)
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), mul_pow, ← sq_abs (dxyAux 1 0 (g s) a)]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (abs_dxyAux10_le (hg_bd s 1 (by norm_num)) a) 2) (sq_nonneg _)
        refine ⟨hm_p, hsq_p, ?_⟩
        have hM1_le : 1 + r₀⁻¹ ^ m * M_fb ≤ C_K * r₀⁻¹ ^ m := by
          have h1pow : (1 : ℝ) ≤ r₀⁻¹ ^ m := one_le_pow₀ hr₀_inv_gt1
          have h16_nn : 0 ≤ 16 * Mϱ' * hi := by positivity
          have hfb_nn : 0 ≤ r₀⁻¹ ^ m * M_fb := by dsimp only [M_fb]; positivity
          dsimp only [C_K]; nlinarith
        have hbd_s : B s * (C_cz * (1 + r₀⁻¹ ^ m * M_fb) * (4 : ℝ) ^ m * (∏ r : Fin m, B' r) * W) ≤
            C_cz * C_K * (4 * r₀⁻¹) ^ (m + 1) * (∏ r : Fin (m + 1), B r) * W := by
          have h4r_ge1 : (1 : ℝ) ≤ 4 * r₀⁻¹ := by linarith
          calc B s * (C_cz * (1 + r₀⁻¹ ^ m * M_fb) * (4 : ℝ) ^ m * (∏ r : Fin m, B' r) * W)
              = C_cz * (1 + r₀⁻¹ ^ m * M_fb) * (4 : ℝ) ^ m * (B s * ∏ r : Fin m, B' r) * W := by ring
            _ = C_cz * (1 + r₀⁻¹ ^ m * M_fb) * (4 : ℝ) ^ m * (∏ r : Fin (m + 1), B r) * W := by rw [hB'_prod]
            _ ≤ C_cz * (C_K * r₀⁻¹ ^ m) * (4 : ℝ) ^ m * (∏ r : Fin (m + 1), B r) * W := by gcongr
            _ = C_cz * C_K * ((4 * r₀⁻¹) ^ m * 1) * (∏ r : Fin (m + 1), B r) * W := by rw [mul_pow]; ring
            _ ≤ C_cz * C_K * ((4 * r₀⁻¹) ^ m * (4 * r₀⁻¹)) * (∏ r : Fin (m + 1), B r) * W := by gcongr
            _ = _ := by rw [← pow_succ]
        calc ∫ a, (dxyAux 1 0 (g s) a * T_B k s a) ^ 2 ∂μ
            ≤ ∫ a, B s ^ 2 * T_B k s a ^ 2 ∂μ := by
              refine integral_mono hsq_p (hraw.2.1.const_mul _) fun a => ?_
              rw [mul_pow, ← sq_abs (dxyAux 1 0 (g s) a)]
              exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (abs_dxyAux10_le (hg_bd s 1 (by norm_num)) a) 2) (sq_nonneg _)
          _ = B s ^ 2 * ∫ a, T_B k s a ^ 2 ∂μ := integral_const_mul _ _
          _ ≤ B s ^ 2 * (C_cz * (1 + r₀⁻¹ ^ m * M_fb) * (4 : ℝ) ^ m * (∏ r : Fin m, B' r) * W) ^ 2 :=
              mul_le_mul_of_nonneg_left hraw.2.2 (sq_nonneg _)
          _ = (B s * (C_cz * (1 + r₀⁻¹ ^ m * M_fb) * (4 : ℝ) ^ m * (∏ r : Fin m, B' r) * W)) ^ 2 := by ring
          _ ≤ (C_cz * C_K * (4 * r₀⁻¹) ^ (m + 1) * (∏ r : Fin (m + 1), B r) * W) ^ 2 := by
              have hBs : 0 ≤ B s := hB s
              have hB'nn : 0 ≤ ∏ r : Fin m, B' r := Finset.prod_nonneg fun r _ => hB _
              exact pow_le_pow_left₀ (by dsimp only [M_fb]; positivity) hbd_s 2
      have hBnn_m : 0 ≤ ∏ r : Fin (m + 1), B r := Finset.prod_nonneg fun r _ => hB r
      have hsum := integral_sq_finset_sum_le (Finset.univ : Finset (Fin (m + 1)))
        (F := fun s a => dxyAux 1 0 (g s) a * T_B k s a)
        (B := fun _ => C_cz * C_K * (4 * r₀⁻¹) ^ (m + 1) * (∏ r : Fin (m + 1), B r) * W)
        (fun _ _ => by positivity)
        (fun s _ => (hterm s).2.1) (fun s _ => (hterm s).1) (fun s _ => (hterm s).2.2)
      refine ⟨aestronglyMeasurable_finset_sum_aux Finset.univ fun s _ => (hterm s).1, hsum.1, ?_⟩
      refine hsum.2.trans ?_
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have h1 : ((m + 1 : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) + 1 := by linarith
      have h2 : ((m + 1 : ℕ) : ℝ) * (C_cz * C_K * (4 * r₀⁻¹) ^ (m + 1) * (∏ r : Fin (m + 1), B r) * W) ≤
          C_cz * C_K * (((m + 1 : ℕ) : ℝ) + 1) * (4 * r₀⁻¹) ^ (m + 1) * (∏ r : Fin (m + 1), B r) * W := by
        calc ((m + 1 : ℕ) : ℝ) * (C_cz * C_K * (4 * r₀⁻¹) ^ (m + 1) * (∏ r : Fin (m + 1), B r) * W)
            ≤ (((m + 1 : ℕ) : ℝ) + 1) * (C_cz * C_K * (4 * r₀⁻¹) ^ (m + 1) * (∏ r : Fin (m + 1), B r) * W) :=
              mul_le_mul_of_nonneg_right h1 (by positivity)
          _ = _ := by ring
      exact pow_le_pow_left₀ (by positivity) h2 2
  -- Step 3: Combine `T_A k` and `∑ s, (∂_x g_s) * T_B k s` into `H k`!
  have hH_L2 : ∀ k, AEStronglyMeasurable (H k) μ ∧ Integrable (fun a => H k a ^ 2) μ ∧
      ∫ a, H k a ^ 2 ∂μ ≤ (C_ibp * ((t : ℝ) + 1) * (4 * r₀⁻¹) ^ t * (∏ r : Fin t, B r) * W) ^ 2 := by
    intro k
    have h1 := hTA_L2 k; have h2 := hTB_sum_L2 k
    have hadd := integral_sq_add_le (by positivity) (by positivity) h1.1 h2.1 h1.2.1 h2.2.1 h1.2.2 h2.2.2
    refine ⟨h1.1.add h2.1, hadd.1, hadd.2.trans_eq (by dsimp only [C_ibp]; ring)⟩
  -- Step 4: For a.e. `a ∂μ` (specifically `lo < |a.2| < hi`), `H k a → deriv_x (multilinKern ...) a`!
  have hae_int : ∀ᵐ a : ℝ × ℝ ∂μ, lo < |a.2| ∧ |a.2| < hi := by
    have hbd_null : volume ({-hi, -lo, lo, hi} : Set ℝ) = 0 :=
      (Set.toFinite _).measure_zero volume
    have haeE : ∀ᵐ a : ℝ × ℝ ∂μ, a.2 ∈ E := Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hE_meas)
    have hae_not_bd : ∀ᵐ a : ℝ × ℝ ∂μ, a.2 ∉ ({-hi, -lo, lo, hi} : Set ℝ) := by
      have h1 : ∀ᵐ y : ℝ ∂(volume.restrict E), y ∉ ({-hi, -lo, lo, hi} : Set ℝ) :=
        ae_restrict_of_ae (mem_ae_iff.2 (by rw [show {y : ℝ | y ∉ ({-hi, -lo, lo, hi} : Set ℝ)}ᶜ = {-hi, -lo, lo, hi} by ext y; simp; tauto]; exact hbd_null))
      exact Measure.quasiMeasurePreserving_snd.ae h1
    filter_upwards [haeE, hae_not_bd] with a haE hnot
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hnot
    rcases haE with h1 | h2
    · have hneg : a.2 < 0 := by linarith [h1.2]
      rw [abs_of_neg hneg]
      exact ⟨lt_of_le_of_ne (by linarith [h1.2]) (fun h => hnot.2.1 (by linarith)),
        lt_of_le_of_ne (by linarith [h1.1]) (fun h => hnot.1 (by linarith))⟩
    · have hpos : 0 < a.2 := by linarith [h2.1]
      rw [abs_of_pos hpos]
      exact ⟨lt_of_le_of_ne h2.1 (Ne.symm hnot.2.2.1), lt_of_le_of_ne h2.2 hnot.2.2.2⟩
  have hTend_ae : ∀ᵐ a : ℝ × ℝ ∂μ,
      Tendsto (fun k => H k a) atTop (𝓝 (deriv (fun x => multilinKern ϱ d lo hi g w (x, a.2)) a.1)) := by
    filter_upwards [hae_int] with a ⟨ha_lo, ha_hi⟩
    have hdir := hasDerivAt_multilinKern_direct ϱ hlo hlt hd hB hg_cd hg_bd hMw hw_cd hw_dxy_bd a
    rw [hdir.deriv]
    -- Let `F' a z` be the direct derivative integrand; `∫_{S ∩ {ε_k ≤ rad z}} F' a z → ∫_S F' a z` by DCT!
    let F'_a : ℝ × ℝ → ℝ := fun z => (ϱ.toFun (z.1 / d) * K1 t z) *
      ((∑ s : Fin t, (dxyAux 1 0 (g s) a - dxyAux 1 0 (g s) (a - z)) *
          ∏ r ∈ Finset.univ.erase s, (g r a - g r (a - z))) *
          Set.indicator ((univ : Set ℝ) ×ˢ E) w (a - z) +
        (∏ r : Fin t, (g r a - g r (a - z))) *
          Set.indicator ((univ : Set ℝ) ×ˢ E) (dxyAux 1 0 w) (a - z))
    have hrad_m : Measurable rad :=
      (Real.continuous_sqrt.comp ((continuous_fst.pow 2).add (continuous_snd.pow 2))).measurable
    have hF'_intS : IntegrableOn F'_a S volume := by
      -- Same dominating bound `C_b * (rad z)⁻¹` on `Icc (-d) d ×ˢ Icc (-(2 * hi)) (2 * hi)` as in `hasDerivAt_multilinKern_direct`!
      have hd_pos : 0 < d := by linarith
      let C_b : ℝ := ((t : ℝ) + 1) * (2 : ℝ) ^ t * (∏ r : Fin t, B r) * Mw
      let bound : ℝ × ℝ → ℝ := Set.indicator (Icc (-d) d ×ˢ Icc (-(2 * hi)) (2 * hi)) (fun z => C_b * (rad z)⁻¹)
      have hbound_int : IntegrableOn bound S volume :=
        ((integrable_indicator_iff (measurableSet_Icc.prod measurableSet_Icc)).2
          ((integrable_inv_rad_compact_strip hd_pos hhi_pos).const_mul C_b)).integrableOn
      have hK1_m : Measurable K1_d := by
        have hunit_m : Measurable unitDir := by
          unfold unitDir
          exact ((Complex.continuous_ofReal.comp continuous_snd.neg).add
            (continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst))).measurable.div
            (Complex.continuous_ofReal.measurable.comp hrad_m)
        have hL_m : Measurable (Lpoly t) := by
          unfold Lpoly; refine Finset.measurable_sum _ fun j _ => measurable_const.mul ?_
          exact Complex.continuous_re.measurable.comp
            ((hunit_m.pow_const j).mul ((Complex.continuous_conj.measurable.comp hunit_m).pow_const (t - j)))
        exact (ϱ.smooth.continuous.measurable.comp (measurable_fst.div_const d)).mul ((hrad_m.inv.pow_const (t + 1)).mul hL_m)
      have hm : Measurable F'_a :=
        hK1_m.mul
          (((Finset.measurable_sum _ fun s _ =>
              (measurable_const.sub ((dxyAux_contDiff (m := 2) (by norm_num) (hg_cd s)).continuous.comp
                (continuous_const.sub continuous_id)).measurable).mul
              (Finset.measurable_prod _ fun r _ =>
                measurable_const.sub ((hg_cd r).continuous.comp (continuous_const.sub continuous_id)).measurable)).mul
            ((hw_cd.continuous.measurable.indicator (MeasurableSet.univ.prod hE_meas)).comp (measurable_const.sub measurable_id))).add
          ((Finset.measurable_prod _ fun r _ =>
              measurable_const.sub ((hg_cd r).continuous.comp (continuous_const.sub continuous_id)).measurable).mul
            (((dxyAux_contDiff (m := 1) le_rfl hw_cd).continuous.measurable.indicator (MeasurableSet.univ.prod hE_meas)).comp
              (measurable_const.sub measurable_id))))
      have hae0 : ∀ᵐ z : ℝ × ℝ ∂(volume.restrict S), z ≠ (0, 0) :=
        ae_restrict_of_ae (mem_ae_iff.2 (by simp [Set.compl_ofPred, measure_singleton]))
      refine hbound_int.mono' hm.aestronglyMeasurable.restrict ?_
      filter_upwards [hae0, ae_restrict_mem hS_meas] with z hne hzS
      dsimp only [F'_a, bound]
      rw [Real.norm_eq_abs, abs_mul]
      by_cases hz1 : z.1 ∈ Icc (-d) d
      · rw [indicator_of_mem (show z ∈ Icc (-d) d ×ˢ Icc (-(2 * hi)) (2 * hi) from ⟨hz1, hzS.2⟩)]
        have hK1_le : |ϱ.toFun (z.1 / d) * K1 t z| * min 1 (rad z) ^ t ≤ (rad z)⁻¹ := by
          rw [abs_mul, abs_of_nonneg (ϱ.range _).1]
          have h1 : ϱ.toFun (z.1 / d) * |K1 t z| ≤ (rad z)⁻¹ ^ (t + 1) :=
            (mul_le_mul (ϱ.range _).2 (abs_K1_le t hne) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
          have h2 : min 1 (rad z) ^ t ≤ rad z ^ t := pow_le_pow_left₀ (le_min zero_le_one (rad_nonneg z)) (min_le_right _ _) t
          calc ϱ.toFun (z.1 / d) * |K1 t z| * min 1 (rad z) ^ t
              ≤ (rad z)⁻¹ ^ (t + 1) * rad z ^ t :=
                mul_le_mul h1 h2 (pow_nonneg (le_min zero_le_one (rad_nonneg z)) t) (pow_nonneg (inv_nonneg.2 (rad_nonneg z)) _)
            _ = (rad z)⁻¹ := by rw [pow_succ', mul_assoc, ← mul_pow, inv_mul_cancel₀ (rad_pos hne).ne', one_pow, mul_one]
        have hprod_all : |∏ r : Fin t, (g r a - g r (a - z))| ≤ (2 : ℝ) ^ t * (∏ r : Fin t, B r) * min 1 (rad z) ^ t := by
          rw [Finset.abs_prod]
          calc ∏ r ∈ (Finset.univ : Finset (Fin t)), |g r a - g r (a - z)|
              ≤ ∏ r ∈ (Finset.univ : Finset (Fin t)), (2 * B r * min 1 (rad z)) :=
                finset_prod_le_prod_of_nonneg Finset.univ (fun _ _ => abs_nonneg _) (fun r _ => abs_sub_le_global (hB r) (hg_cd r) (hg_bd r) a z)
            _ = (2 : ℝ) ^ t * (∏ r : Fin t, B r) * min 1 (rad z) ^ t := by
                simp_rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        have hsum_le : |∑ s : Fin t, (dxyAux 1 0 (g s) a - dxyAux 1 0 (g s) (a - z)) *
              ∏ r ∈ Finset.univ.erase s, (g r a - g r (a - z))| ≤
            (t : ℝ) * (2 : ℝ) ^ t * (∏ r : Fin t, B r) * min 1 (rad z) ^ t := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          calc ∑ s : Fin t, |(dxyAux 1 0 (g s) a - dxyAux 1 0 (g s) (a - z)) * ∏ r ∈ Finset.univ.erase s, (g r a - g r (a - z))|
              ≤ ∑ _s : Fin t, ((2 : ℝ) ^ t * (∏ r : Fin t, B r) * min 1 (rad z) ^ t) := by
                refine Finset.sum_le_sum fun s _ => ?_
                rw [abs_mul, Finset.abs_prod]
                have hmn : 0 ≤ min 1 (rad z) := le_min zero_le_one (rad_nonneg z)
                calc |dxyAux 1 0 (g s) a - dxyAux 1 0 (g s) (a - z)| * ∏ r ∈ Finset.univ.erase s, |g r a - g r (a - z)|
                    ≤ (2 * B s * min 1 (rad z)) * ∏ r ∈ Finset.univ.erase s, (2 * B r * min 1 (rad z)) :=
                      mul_le_mul (abs_dxy10_sub_le_global (hB s) (hg_cd s) (hg_bd s) a z)
                        (finset_prod_le_prod_of_nonneg _ (fun _ _ => abs_nonneg _) fun r _ => abs_sub_le_global (hB r) (hg_cd r) (hg_bd r) a z)
                        (Finset.prod_nonneg fun _ _ => abs_nonneg _) (by have := hB s; positivity)
                  _ = ∏ r : Fin t, (2 * B r * min 1 (rad z)) := Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s)
                  _ = _ := by simp_rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
            _ = _ := by simp [Finset.sum_const, Fintype.card_fin]; ring
        have hw1 : |Set.indicator ((univ : Set ℝ) ×ˢ E) w (a - z)| ≤ Mw := by
          by_cases hmem : a - z ∈ (univ : Set ℝ) ×ˢ E
          · rw [indicator_of_mem hmem]; exact (hw_dxy_bd _).1
          · rw [indicator_of_notMem hmem, abs_zero]; exact hMw
        have hw2 : |Set.indicator ((univ : Set ℝ) ×ˢ E) (dxyAux 1 0 w) (a - z)| ≤ Mw := by
          by_cases hmem : a - z ∈ (univ : Set ℝ) ×ˢ E
          · rw [indicator_of_mem hmem]; exact (hw_dxy_bd _).2
          · rw [indicator_of_notMem hmem, abs_zero]; exact hMw
        have hmn : 0 ≤ min 1 (rad z) ^ t := pow_nonneg (le_min zero_le_one (rad_nonneg z)) t
        have hinner : |(∑ s : Fin t, (dxyAux 1 0 (g s) a - dxyAux 1 0 (g s) (a - z)) *
                ∏ r ∈ Finset.univ.erase s, (g r a - g r (a - z))) * Set.indicator ((univ : Set ℝ) ×ˢ E) w (a - z) +
              (∏ r : Fin t, (g r a - g r (a - z))) * Set.indicator ((univ : Set ℝ) ×ˢ E) (dxyAux 1 0 w) (a - z)| ≤
            C_b * min 1 (rad z) ^ t := by
          have htri := abs_add_le
            ((∑ s : Fin t, (dxyAux 1 0 (g s) a - dxyAux 1 0 (g s) (a - z)) *
                ∏ r ∈ Finset.univ.erase s, (g r a - g r (a - z))) * Set.indicator ((univ : Set ℝ) ×ˢ E) w (a - z))
            ((∏ r : Fin t, (g r a - g r (a - z))) * Set.indicator ((univ : Set ℝ) ×ˢ E) (dxyAux 1 0 w) (a - z))
          rw [abs_mul, abs_mul] at htri
          have hA := mul_le_mul hsum_le hw1 (abs_nonneg _) (by positivity)
          have hB' := mul_le_mul hprod_all hw2 (abs_nonneg _) (by positivity)
          dsimp only [C_b]; linarith
        calc |ϱ.toFun (z.1 / d) * K1 t z| * _ ≤ |ϱ.toFun (z.1 / d) * K1 t z| * (C_b * min 1 (rad z) ^ t) :=
              mul_le_mul_of_nonneg_left hinner (abs_nonneg _)
          _ = C_b * (|ϱ.toFun (z.1 / d) * K1 t z| * min 1 (rad z) ^ t) := by ring
          _ ≤ C_b * (rad z)⁻¹ := mul_le_mul_of_nonneg_left hK1_le (by dsimp only [C_b]; positivity)
      · rw [indicator_of_notMem (show z ∉ Icc (-d) d ×ˢ Icc (-(2 * hi)) (2 * hi) from fun h => hz1 h.1)]
        have hge1 : 1 ≤ |z.1 / d| := by
          rw [abs_div, abs_of_pos hd_pos, one_le_div hd_pos]
          by_contra hlt'; push Not at hlt'; exact hz1 (abs_le.1 hlt'.le)
        rw [gevreyBump_zero_of_ge_one ϱ hge1, zero_mul, abs_zero, zero_mul]
    -- DCT: `∫_{S ∩ {ε_k ≤ rad z}} F'_a z → ∫_S F'_a z`!
    have hdct : Tendsto (fun k => ∫ z in S ∩ {z | εseq k ≤ rad z}, F'_a z) atTop (𝓝 (∫ z in S, F'_a z)) := by
      have hrew : ∀ k, ∫ z in S ∩ {z | εseq k ≤ rad z}, F'_a z =
          ∫ z in S, Set.indicator {z : ℝ × ℝ | εseq k ≤ rad z} F'_a z := fun k => by
        rw [MeasureTheory.setIntegral_indicator (measurableSet_le measurable_const hrad_m)]
      simp_rw [hrew]
      refine tendsto_integral_of_dominated_convergence (fun z => ‖F'_a z‖)
        (fun k => hF'_intS.aestronglyMeasurable.indicator (measurableSet_le measurable_const hrad_m))
        hF'_intS.norm
        (fun k => Eventually.of_forall fun z => by
          by_cases h : εseq k ≤ rad z
          · rw [indicator_of_mem h]
          · rw [indicator_of_notMem h, norm_zero]; exact norm_nonneg _)
        ?_
      have hae0 : ∀ᵐ z : ℝ × ℝ ∂(volume.restrict S), z ≠ (0, 0) :=
        ae_restrict_of_ae (mem_ae_iff.2 (by simp [Set.compl_ofPred, measure_singleton]))
      filter_upwards [hae0] with z hne
      have hrp : 0 < rad z := rad_pos hne
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [(tendsto_order.1 hε_tend).2 (rad z) hrp] with k hk
      rw [indicator_of_mem (show εseq k ≤ rad z from hk.le)]
    -- Boundary term goes to `0` as `k → ∞`!
    let G_a : ℝ × ℝ → ℝ := fun z => K1_d z * (∏ r : Fin t, (g r a - g r (a - z))) * Set.indicator ((univ : Set ℝ) ×ˢ E) w (a - z)
    let Bnd : ℕ → ℝ := fun k => ∫ y in (-(εseq k))..(εseq k),
      (G_a (-√(εseq k ^ 2 - y ^ 2), y) - G_a (√(εseq k ^ 2 - y ^ 2), y))
    have hBnd_tend : Tendsto Bnd atTop (𝓝 0) := by
      let C_bd : ℝ := (2 * (t : ℝ) + 4) * (2 : ℝ) ^ t * (∏ r : Fin t, B r) * Mw
      have h1 : Tendsto (fun k => 2 * εseq k * C_bd) atTop (𝓝 0) := by
        simpa using (hε_tend.const_mul 2).mul_const C_bd
      refine squeeze_zero_norm' ?_ h1
      have hmin_pos : 0 < min (|a.2| - lo) (hi - |a.2|) := lt_min (by linarith) (by linarith)
      filter_upwards [(tendsto_order.1 hε_tend).2 _ hmin_pos] with k hk
      rw [Real.norm_eq_abs]
      exact boundary_term_le_mul_eps ϱ hlo hlt hd hB hg_cd hg_bd hMw hw_cd hw_bd ha_lo ha_hi
        (hεseq k).1 (hεseq k).2 (lt_of_lt_of_le hk (min_le_left _ _)) (lt_of_lt_of_le hk (min_le_right _ _))
    -- By `ibp_1d_annulus`, `H k a = (∫_{S ∩ {ε_k ≤ rad z}} F'_a z) + Bnd k → (∫_S F'_a z) + 0`!
    have hH_eq : ∀ k, H k a = (∫ z in S ∩ {z | εseq k ≤ rad z}, F'_a z) + Bnd k := fun k => by
      have hibp := ibp_1d_annulus ϱ hlo hlt hd hB hg_cd hg_bd hMw hw_cd hw_dxy_bd (a := a) (hεseq k).1 (hεseq k).2
      dsimp only [H, T_A, T_B, F'_a, Bnd, G_a, K1_d, K2_d, S, E] at hibp ⊢
      linarith
    simp_rw [hH_eq]
    simpa using hdct.add hBnd_tend
  -- Step 5: Apply `aestronglyMeasurable_of_tendsto_ae` + `integral_sq_le_of_tendsto_ae`!
  have hD_meas : AEStronglyMeasurable (fun a => deriv (fun x => multilinKern ϱ d lo hi g w (x, a.2)) a.1) μ :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun k => (hH_L2 k).1) hTend_ae
  have hD_L2 := integral_sq_le_of_tendsto_ae (by positivity) (fun k => (hH_L2 k).2.1) (fun k => (hH_L2 k).2.2) hD_meas hTend_ae
  exact ⟨hD_meas, hD_L2.1, hD_L2.2⟩

/-! ### Section 2C: `TcutRaw`, Legendre Series, Weak Derivatives of `∂_x multilinKern`, and Smooth `H^{m, J}` / `H^{i, 0}` Bounds -/

/-- Raw `λ = 1` cut-off potential operator `T_Z` matching `SQG.Tcut ϱ d 1 P Z q`. -/
def TcutRaw (ϱ : GevreyBump) (d lo hi : ℝ) (Z q : ℝ × ℝ → ℝ) (a : ℝ × ℝ) : ℝ :=
  ∫ x', ∫ y' in cylE lo hi,
    Gcut ϱ d (a.1 - x', a.2 - y' + Z a - Z (x', y')) * q (x', y')

private lemma Gcut_eq_no_y_bump (ϱ : GevreyBump) {lo hi d : ℝ} (hlo : 0 < lo) (hlt : lo < hi)
    (hd : 4 * (hi + 1) ≤ d) {u v Δ : ℝ} (hv : |v| ≤ 2 * hi) (hΔ : |Δ| ≤ 1 / 2) :
    Gcut ϱ d (u, v + Δ) = (2 * π)⁻¹ * ϱ.toFun (u / d) * (1 / √(u ^ 2 + (v + Δ) ^ 2)) := by
  have hhi_pos : 0 < hi := hlo.trans hlt
  have hd_pos : 0 < d := by linarith
  have hy_small : |(v + Δ) / d| ≤ 1 / 2 := by
    rw [abs_div, abs_of_pos hd_pos, div_le_iff₀ hd_pos]
    calc |v + Δ| ≤ |v| + |Δ| := abs_add_le v Δ
      _ ≤ 2 * hi + 1 / 2 := add_le_add hv hΔ
      _ ≤ 1 / 2 * d := by linarith
  unfold Gcut
  rw [ϱ.one _ hy_small, mul_one]
  ring

private lemma rad_perturb_ge_half {u v Δ : ℝ} (hΔ : |Δ| ≤ (1 / 2) * rad (u, v)) :
    (1 / 2) * rad (u, v) ≤ √(u ^ 2 + (v + Δ) ^ 2) := by
  have hr : 0 ≤ rad (u, v) := rad_nonneg (u, v)
  have hsq : ((1 / 2) * rad (u, v)) ^ 2 ≤ u ^ 2 + (v + Δ) ^ 2 := by
    have h1 : rad (u, v) ^ 2 = u ^ 2 + v ^ 2 := Real.sq_sqrt (by positivity)
    have h2 : |v| ≤ rad (u, v) := by
      have : v ^ 2 ≤ u ^ 2 + v ^ 2 := by nlinarith
      calc |v| = √(v ^ 2) := (Real.sqrt_sq_eq_abs v).symm
        _ ≤ √(u ^ 2 + v ^ 2) := Real.sqrt_le_sqrt this
    have h3 : -(2 * |v| * |Δ|) ≤ 2 * v * Δ := by
      have := neg_abs_le (2 * v * Δ)
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at this
      exact this
    have h4 : |v| * |Δ| ≤ (1 / 2) * rad (u, v) ^ 2 := by
      calc |v| * |Δ| ≤ rad (u, v) * ((1 / 2) * rad (u, v)) :=
            mul_le_mul h2 hΔ (abs_nonneg Δ) hr
        _ = (1 / 2) * rad (u, v) ^ 2 := by ring
    have h5 : |Δ| ^ 2 = Δ ^ 2 := sq_abs Δ
    nlinarith [sq_nonneg Δ]
  calc (1 / 2) * rad (u, v) = √(((1 / 2) * rad (u, v)) ^ 2) := (Real.sqrt_sq (by positivity)).symm
    _ ≤ √(u ^ 2 + (v + Δ) ^ 2) := Real.sqrt_le_sqrt hsq

/-- Rewrites `TcutRaw ϱ d lo hi Z q a` (iterated integral in `(x', y')`) as the shifted 2D integral
in `z = a - (x', y')` over `univ ×ˢ Icc (-(2 * hi)) (2 * hi)`, for bounded continuous `q`. -/
private lemma TcutRaw_eq_integral_shift (ϱ : GevreyBump) {lo hi d : ℝ}
    (hlo : 0 < lo) (hlt : lo < hi) (hd : 4 * (hi + 1) ≤ d)
    {Z q : ℝ × ℝ → ℝ} {Mq : ℝ} (hMq : 0 ≤ Mq)
    (hZ_cont : Continuous Z) (hZ_val : ∀ p, |Z p| ≤ 1 / 4)
    (hZ_lip : ∀ p z, |Z p - Z (p - z)| ≤ (1 / 2) * rad z)
    (hq_cont : Continuous q) (hq_bd : ∀ p, |q p| ≤ Mq)
    {a : ℝ × ℝ} (ha : a.2 ∈ cylE lo hi) :
    TcutRaw ϱ d lo hi Z q a =
      ∫ z in (univ : Set ℝ) ×ˢ Icc (-(2 * hi)) (2 * hi),
        (2 * π)⁻¹ * ϱ.toFun (z.1 / d) *
          (1 / √(z.1 ^ 2 + (z.2 + (Z a - Z (a - z))) ^ 2)) *
          Set.indicator ((univ : Set ℝ) ×ˢ cylE lo hi) q (a - z) := by
  have hhi_pos : 0 < hi := hlo.trans hlt
  have hd_pos : 0 < d := by linarith
  let E : Set ℝ := cylE lo hi
  have hE_meas : MeasurableSet E := measurableSet_Icc.union measurableSet_Icc
  let S : Set (ℝ × ℝ) := (univ : Set ℝ) ×ˢ Icc (-(2 * hi)) (2 * hi)
  have hS_meas : MeasurableSet S := MeasurableSet.univ.prod measurableSet_Icc
  have ha_abs : |a.2| ≤ hi := by
    rcases ha with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact abs_le.2 ⟨by linarith, by linarith⟩
  let F : ℝ × ℝ → ℝ := fun p =>
    Gcut ϱ d (a.1 - p.1, a.2 - p.2 + Z a - Z p) * Set.indicator ((univ : Set ℝ) ×ˢ E) q p
  let H : ℝ × ℝ → ℝ := fun z =>
    (2 * π)⁻¹ * ϱ.toFun (z.1 / d) *
      (1 / √(z.1 ^ 2 + (z.2 + (Z a - Z (a - z))) ^ 2)) *
      Set.indicator ((univ : Set ℝ) ×ˢ E) q (a - z)
  have hF_eq_H : ∀ z : ℝ × ℝ, F (a - z) = H z := fun z => by
    dsimp only [F, H]
    by_cases hmem : a - z ∈ (univ : Set ℝ) ×ˢ E
    · rw [indicator_of_mem hmem]
      have hz2_abs : |z.2| ≤ 2 * hi := by
        have hy' : |a.2 - z.2| ≤ hi := by
          rcases hmem.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
            (simp only [Prod.snd_sub] at h1 h2; exact abs_le.2 ⟨by linarith, by linarith⟩)
        have : z.2 = a.2 - (a.2 - z.2) := by ring
        rw [this]; exact (abs_sub _ _).trans (by linarith)
      have hΔ : |Z a - Z (a - z)| ≤ 1 / 2 :=
        (abs_sub _ _).trans (by linarith [hZ_val a, hZ_val (a - z)])
      have hsub1 : a.1 - (a - z).1 = z.1 := by simp
      have hsub2 : a.2 - (a - z).2 + Z a - Z (a - z) = z.2 + (Z a - Z (a - z)) := by simp; ring
      rw [hsub1, hsub2, Gcut_eq_no_y_bump ϱ hlo hlt hd hz2_abs hΔ]
    · rw [indicator_of_notMem hmem, mul_zero, mul_zero]
  have hH_zero_offS : ∀ z : ℝ × ℝ, z ∉ S → H z = 0 := fun z hzS => by
    dsimp only [H]
    have hnot : a - z ∉ (univ : Set ℝ) ×ˢ E := fun hmem => by
      apply hzS; refine ⟨trivial, ?_⟩
      have hy' : |a.2 - z.2| ≤ hi := by
        rcases hmem.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          (simp only [Prod.snd_sub] at h1 h2; exact abs_le.2 ⟨by linarith, by linarith⟩)
      have : z.2 = a.2 - (a.2 - z.2) := by ring
      exact abs_le.1 (by rw [this]; exact (abs_sub _ _).trans (by linarith))
    rw [indicator_of_notMem hnot, mul_zero]
  -- Integrability of `H` on `ℝ²` via `integrable_inv_rad_compact_strip`!
  have hH_meas : Measurable H := by
    dsimp only [H]
    refine (((measurable_const.mul (ϱ.smooth.continuous.measurable.comp (measurable_fst.div_const d))).mul
      (measurable_const.div (Real.continuous_sqrt.measurable.comp
        ((measurable_fst.pow_const 2).add
          ((measurable_snd.add (measurable_const.sub
            (hZ_cont.measurable.comp (measurable_const.sub measurable_id)))).pow_const 2))))).mul
      ((hq_cont.measurable.indicator (MeasurableSet.univ.prod hE_meas)).comp
        (measurable_const.sub measurable_id)))
  have hH_int : Integrable H volume := by
    let Bbox : Set (ℝ × ℝ) := Icc (-d) d ×ˢ Icc (-(2 * hi)) (2 * hi)
    let C_b : ℝ := (2 * π)⁻¹ * 2 * Mq
    have hdom : Integrable (Set.indicator Bbox (fun z => C_b * (rad z)⁻¹)) volume :=
      (integrable_indicator_iff (measurableSet_Icc.prod measurableSet_Icc)).2
        ((integrable_inv_rad_compact_strip hd_pos hhi_pos).const_mul C_b)
    have hae0 : ∀ᵐ z : ℝ × ℝ ∂volume, z ≠ (0, 0) :=
      mem_ae_iff.2 (by simp [Set.compl_ofPred, measure_singleton])
    refine hdom.mono' hH_meas.aestronglyMeasurable ?_
    filter_upwards [hae0] with z hne
    by_cases hzB : z ∈ Bbox
    · rw [indicator_of_mem hzB, Real.norm_eq_abs]
      dsimp only [H, C_b]
      have hhalf : (1 / 2) * rad z ≤ √(z.1 ^ 2 + (z.2 + (Z a - Z (a - z))) ^ 2) :=
        rad_perturb_ge_half (hZ_lip a z)
      have hrp : 0 < rad z := rad_pos hne
      have hsq_pos : 0 < √(z.1 ^ 2 + (z.2 + (Z a - Z (a - z))) ^ 2) := lt_of_lt_of_le (by positivity) hhalf
      have hinv : 1 / √(z.1 ^ 2 + (z.2 + (Z a - Z (a - z))) ^ 2) ≤ 2 * (rad z)⁻¹ := by
        rw [one_div, inv_le_iff_one_le_mul₀ hsq_pos]
        calc (1 : ℝ) = (rad z)⁻¹ * rad z := (inv_mul_cancel₀ hrp.ne').symm
          _ = 2 * (rad z)⁻¹ * ((1 / 2) * rad z) := by ring
          _ ≤ 2 * (rad z)⁻¹ * √(z.1 ^ 2 + (z.2 + (Z a - Z (a - z))) ^ 2) :=
              mul_le_mul_of_nonneg_left hhalf (by positivity)
      have hq_ind : |Set.indicator ((univ : Set ℝ) ×ˢ E) q (a - z)| ≤ Mq := by
        by_cases hm : a - z ∈ (univ : Set ℝ) ×ˢ E
        · rw [indicator_of_mem hm]; exact hq_bd _
        · rw [indicator_of_notMem hm, abs_zero]; exact hMq
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 * π)⁻¹),
        abs_of_nonneg (ϱ.range _).1, abs_of_nonneg (by positivity)]
      calc (2 * π)⁻¹ * ϱ.toFun (z.1 / d) * (1 / √(z.1 ^ 2 + (z.2 + (Z a - Z (a - z))) ^ 2)) *
              |Set.indicator ((univ : Set ℝ) ×ˢ E) q (a - z)|
          ≤ (2 * π)⁻¹ * 1 * (2 * (rad z)⁻¹) * Mq := by
            have h1 : (2 * π)⁻¹ * ϱ.toFun (z.1 / d) ≤ (2 * π)⁻¹ * 1 :=
              mul_le_mul_of_nonneg_left (ϱ.range _).2 (by positivity)
            have h2 := mul_le_mul h1 hinv (by positivity) (by positivity)
            exact mul_le_mul h2 hq_ind (abs_nonneg _) (by positivity)
        _ = (2 * π)⁻¹ * 2 * Mq * (rad z)⁻¹ := by ring
    · rw [indicator_of_notMem hzB, Real.norm_eq_abs]
      by_cases hz2 : z.2 ∈ Icc (-(2 * hi)) (2 * hi)
      · have hz1 : z.1 ∉ Icc (-d) d := fun h1 => hzB ⟨h1, hz2⟩
        have hge1 : 1 ≤ |z.1 / d| := by
          rw [abs_div, abs_of_pos hd_pos, one_le_div hd_pos]
          by_contra hlt'; push Not at hlt'; exact hz1 (abs_le.1 hlt'.le)
        dsimp only [H]; rw [gevreyBump_zero_of_ge_one ϱ hge1]; simp
      · rw [hH_zero_offS z (fun h => hz2 h.2), abs_zero]
  -- Change of variable `p = a - z` gives `Integrable F volume` and `∫ p, F p = ∫ z, H z = ∫ z in S, H z`!
  have hmp : MeasurePreserving (fun z : ℝ × ℝ => a - z) volume volume :=
    Measure.measurePreserving_sub_left volume a
  have hF_int : Integrable F volume := by
    have h1 : Integrable (F ∘ fun z => a - z) volume := by
      simpa only [Function.comp_def, hF_eq_H] using hH_int
    exact (hmp.integrable_comp_emb (Homeomorph.subLeft a).isClosedEmbedding.measurableEmbedding).1 h1
  have hstep1 : TcutRaw ϱ d lo hi Z q a = ∫ p : ℝ × ℝ, F p := by
    rw [Measure.volume_eq_prod, MeasureTheory.integral_prod F (by rwa [← Measure.volume_eq_prod])]
    unfold TcutRaw
    refine integral_congr_ae (Eventually.of_forall fun x' => ?_)
    dsimp only
    rw [← MeasureTheory.integral_indicator hE_meas]
    refine integral_congr_ae (Eventually.of_forall fun y' => ?_)
    by_cases hy' : y' ∈ E
    · dsimp only [F]; rw [indicator_of_mem hy', indicator_of_mem (show (x', y') ∈ (univ : Set ℝ) ×ˢ E from ⟨trivial, hy'⟩)]
    · dsimp only [F]; rw [indicator_of_notMem hy', indicator_of_notMem (show (x', y') ∉ (univ : Set ℝ) ×ˢ E from fun h => hy' h.2), mul_zero]
  have hstep2 : ∫ p : ℝ × ℝ, F p = ∫ z : ℝ × ℝ, H z := by
    have hch := hmp.integral_comp (Homeomorph.subLeft a).isClosedEmbedding.measurableEmbedding F
    rw [← hch]; exact integral_congr_ae (Eventually.of_forall hF_eq_H)
  have hstep3 : ∫ z : ℝ × ℝ, H z = ∫ z in S, H z := by
    rw [← MeasureTheory.integral_indicator hS_meas]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    by_cases hzS : z ∈ S
    · rw [indicator_of_mem hzS]
    · rw [indicator_of_notMem hzS, hH_zero_offS z hzS]
  rw [hstep1, hstep2, hstep3]

/-- At `Z = 0`, `TcutRaw ϱ d lo hi 0 q a = (2π)⁻¹ * multilinKern ϱ d lo hi (t := 0) Fin.elim0 q a`. -/
private lemma TcutRaw_zero_eq_multilinKern (ϱ : GevreyBump) {lo hi d : ℝ}
    (hlo : 0 < lo) (hlt : lo < hi) (hd : 4 * (hi + 1) ≤ d)
    {q : ℝ × ℝ → ℝ} {Mq : ℝ} (hMq : 0 ≤ Mq)
    (hq_cont : Continuous q) (hq_bd : ∀ p, |q p| ≤ Mq)
    {a : ℝ × ℝ} (ha : a.2 ∈ cylE lo hi) :
    TcutRaw ϱ d lo hi (fun _ => 0) q a =
      (2 * π)⁻¹ * multilinKern ϱ d lo hi (t := 0) Fin.elim0 q a := by
  rw [TcutRaw_eq_integral_shift ϱ hlo hlt hd hMq continuous_const
    (fun _ => by norm_num) (fun _ z => by simp [rad_nonneg]) hq_cont hq_bd ha]
  unfold multilinKern
  rw [← MeasureTheory.integral_const_mul]
  refine setIntegral_congr_fun (MeasurableSet.univ.prod measurableSet_Icc) fun z _ => ?_
  simp only [sub_self, add_zero, Finset.univ_eq_empty, Finset.prod_empty, mul_one, K1, Lpoly_zero_deg,
    one_div]
  unfold rad; ring

/-- Legendre series identity for `TcutRaw ϱ d lo hi Z q - TcutRaw ϱ d lo hi 0 q` on `a.2 ∈ cylE lo hi`. -/
private lemma TcutRaw_sub_zero_eq_tsum (ϱ : GevreyBump) {lo hi d : ℝ}
    (hlo : 0 < lo) (hlt : lo < hi) (hd : 4 * (hi + 1) ≤ d)
    {Z : ℝ × ℝ → ℝ} {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 8)
    (hZ_cd : ContDiff ℝ (2 : ℕ) Z)
    (hZ_bd : ∀ l ≤ 2, ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ l Z p‖ ≤ δ)
    {q : ℝ × ℝ → ℝ} {Mq : ℝ} (hMq : 0 ≤ Mq)
    (hq_cont : Continuous q) (hq_bd : ∀ p, |q p| ≤ Mq)
    {a : ℝ × ℝ} (ha : a.2 ∈ cylE lo hi) :
    TcutRaw ϱ d lo hi Z q a - TcutRaw ϱ d lo hi (fun _ => 0) q a =
      ∑' n : ℕ, (2 * π)⁻¹ * multilinKern ϱ d lo hi (t := n + 1) (fun _ => Z) q a := by
  have hhi_pos : 0 < hi := hlo.trans hlt
  have hd_pos : 0 < d := by linarith
  let E : Set ℝ := cylE lo hi
  have hE_meas : MeasurableSet E := measurableSet_Icc.union measurableSet_Icc
  let S : Set (ℝ × ℝ) := (univ : Set ℝ) ×ˢ Icc (-(2 * hi)) (2 * hi)
  have hS_meas : MeasurableSet S := MeasurableSet.univ.prod measurableSet_Icc
  have hZ_val : ∀ p, |Z p| ≤ 1 / 4 := fun p => by
    have h0 := hZ_bd 0 (by norm_num) p
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h0; linarith
  have hZ_lip : ∀ p z, |Z p - Z (p - z)| ≤ (1 / 2) * rad z := fun p z => by
    have h1 := abs_sub_le_global hδ0 hZ_cd hZ_bd p z
    calc |Z p - Z (p - z)| ≤ 2 * δ * min 1 (rad z) := h1
      _ ≤ 2 * (1 / 8) * rad z := mul_le_mul (by linarith) (min_le_right _ _) (le_min zero_le_one (rad_nonneg z)) (by positivity)
      _ ≤ (1 / 2) * rad z := by nlinarith [rad_nonneg z]
  have hZ_lip_strict : ∀ z : ℝ × ℝ, z ≠ (0, 0) → |Z a - Z (a - z)| < rad z := fun z hne =>
    lt_of_le_of_lt (hZ_lip a z) (by linarith [rad_pos hne])
  rw [TcutRaw_eq_integral_shift ϱ hlo hlt hd hMq hZ_cd.continuous hZ_val hZ_lip hq_cont hq_bd ha,
    TcutRaw_eq_integral_shift ϱ hlo hlt hd hMq continuous_const (fun _ => by norm_num)
      (fun _ z => by simp [rad_nonneg]) hq_cont hq_bd ha]
  let w₀ : ℝ × ℝ → ℝ := Set.indicator ((univ : Set ℝ) ×ˢ E) q
  let F_Z : ℝ × ℝ → ℝ := fun z =>
    (2 * π)⁻¹ * ϱ.toFun (z.1 / d) * (1 / √(z.1 ^ 2 + (z.2 + (Z a - Z (a - z))) ^ 2)) * w₀ (a - z)
  let F_0 : ℝ × ℝ → ℝ := fun z =>
    (2 * π)⁻¹ * ϱ.toFun (z.1 / d) * (1 / √(z.1 ^ 2 + (z.2 + ((0 : ℝ) - 0)) ^ 2)) * w₀ (a - z)
  let term : ℕ → ℝ × ℝ → ℝ := fun n z =>
    (2 * π)⁻¹ * ((ϱ.toFun (z.1 / d) * K1 (n + 1) z) *
      (∏ _r : Fin (n + 1), (Z a - Z (a - z))) * w₀ (a - z))
  have hrad_m : Measurable rad :=
    Real.continuous_sqrt.measurable.comp ((measurable_fst.pow_const 2).add (measurable_snd.pow_const 2))
  have hK1_m : ∀ t : ℕ, Measurable (K1 t) := fun t => by
    have hunit_m : Measurable unitDir := by
      unfold unitDir
      exact ((Complex.continuous_ofReal.comp continuous_snd.neg).add
        (continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst))).measurable.div
        (Complex.continuous_ofReal.measurable.comp hrad_m)
    have hL_m : Measurable (Lpoly t) := by
      unfold Lpoly; refine Finset.measurable_sum _ fun j _ => measurable_const.mul ?_
      exact Complex.continuous_re.measurable.comp
        ((hunit_m.pow_const j).mul ((Complex.continuous_conj.measurable.comp hunit_m).pow_const (t - j)))
    exact (hrad_m.inv.pow_const (t + 1)).mul hL_m
  have hae0 : ∀ᵐ z : ℝ × ℝ ∂(volume.restrict S), z ≠ (0, 0) :=
    ae_restrict_of_ae (mem_ae_iff.2 (by simp [Set.compl_ofPred, measure_singleton]))
  -- Integrability of `term n` on `S` and summability of `∫_S ‖term n‖`!
  let Bbox : Set (ℝ × ℝ) := Icc (-d) d ×ˢ Icc (-(2 * hi)) (2 * hi)
  have hinv_int : IntegrableOn (Set.indicator Bbox (fun z => (rad z)⁻¹)) S volume :=
    ((integrable_indicator_iff (measurableSet_Icc.prod measurableSet_Icc)).2
      (integrable_inv_rad_compact_strip hd_pos hhi_pos)).integrableOn
  have hterm_pt : ∀ n : ℕ, ∀ z ∈ S, z ≠ (0, 0) →
      ‖term n z‖ ≤ (2 * π)⁻¹ * (2 * δ) ^ (n + 1) * Mq * Set.indicator Bbox (fun z => (rad z)⁻¹) z := by
    intro n z hzS hne
    rw [Real.norm_eq_abs]
    by_cases hz1 : z.1 ∈ Icc (-d) d
    · rw [indicator_of_mem (show z ∈ Bbox from ⟨hz1, hzS.2⟩)]
      dsimp only [term]
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have hK1_bd : |K1 (n + 1) z| ≤ (rad z)⁻¹ ^ (n + 2) := abs_K1_le (n + 1) hne
      have hZ_pow : |(Z a - Z (a - z)) ^ (n + 1)| ≤ (2 * δ) ^ (n + 1) * rad z ^ (n + 1) := by
        rw [abs_pow]
        calc |Z a - Z (a - z)| ^ (n + 1)
            ≤ (2 * δ * min 1 (rad z)) ^ (n + 1) :=
              pow_le_pow_left₀ (abs_nonneg _) (abs_sub_le_global hδ0 hZ_cd hZ_bd a z) _
          _ ≤ (2 * δ * rad z) ^ (n + 1) :=
              pow_le_pow_left₀ (by have := le_min zero_le_one (rad_nonneg z); positivity)
                (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)) _
          _ = (2 * δ) ^ (n + 1) * rad z ^ (n + 1) := mul_pow _ _ _
      have hw_bd : |w₀ (a - z)| ≤ Mq := by
        dsimp only [w₀]; by_cases hm : a - z ∈ (univ : Set ℝ) ×ˢ E
        · rw [indicator_of_mem hm]; exact hq_bd _
        · rw [indicator_of_notMem hm, abs_zero]; exact hMq
      rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 * π)⁻¹),
        abs_of_nonneg (ϱ.range _).1]
      have hstep : ϱ.toFun (z.1 / d) * |K1 (n + 1) z| * |(Z a - Z (a - z)) ^ (n + 1)| ≤
          (2 * δ) ^ (n + 1) * (rad z)⁻¹ := by
        have h1 : ϱ.toFun (z.1 / d) * |K1 (n + 1) z| ≤ (rad z)⁻¹ ^ (n + 2) :=
          (mul_le_mul (ϱ.range _).2 hK1_bd (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
        have hrnn : 0 ≤ rad z := rad_nonneg z
        calc ϱ.toFun (z.1 / d) * |K1 (n + 1) z| * |(Z a - Z (a - z)) ^ (n + 1)|
            ≤ (rad z)⁻¹ ^ (n + 2) * ((2 * δ) ^ (n + 1) * rad z ^ (n + 1)) :=
              mul_le_mul h1 hZ_pow (abs_nonneg _) (by positivity)
          _ = (2 * δ) ^ (n + 1) * ((rad z)⁻¹ * ((rad z)⁻¹ * rad z) ^ (n + 1)) := by
              rw [mul_pow, pow_succ']; ring
          _ = (2 * δ) ^ (n + 1) * (rad z)⁻¹ := by rw [inv_mul_cancel₀ (rad_pos hne).ne', one_pow, mul_one]
      have hrnn : 0 ≤ rad z := rad_nonneg z
      calc (2 * π)⁻¹ * (ϱ.toFun (z.1 / d) * |K1 (n + 1) z| * |(Z a - Z (a - z)) ^ (n + 1)| * |w₀ (a - z)|)
          ≤ (2 * π)⁻¹ * ((2 * δ) ^ (n + 1) * (rad z)⁻¹ * Mq) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hstep hw_bd (abs_nonneg _) (by positivity)) (by positivity)
        _ = (2 * π)⁻¹ * (2 * δ) ^ (n + 1) * Mq * (rad z)⁻¹ := by ring
    · rw [indicator_of_notMem (show z ∉ Bbox from fun h => hz1 h.1), mul_zero]
      have hge1 : 1 ≤ |z.1 / d| := by
        rw [abs_div, abs_of_pos hd_pos, one_le_div hd_pos]
        by_contra hlt'; push Not at hlt'; exact hz1 (abs_le.1 hlt'.le)
      dsimp only [term]; rw [gevreyBump_zero_of_ge_one ϱ hge1]; simp
  have hterm_int : ∀ n : ℕ, IntegrableOn (term n) S volume := fun n => by
    have hm : Measurable (term n) :=
      measurable_const.mul
        ((((ϱ.smooth.continuous.measurable.comp (measurable_fst.div_const d)).mul (hK1_m (n + 1))).mul
          (Finset.measurable_prod (Finset.univ : Finset (Fin (n + 1))) fun _ _ =>
            measurable_const.sub (hZ_cd.continuous.measurable.comp (measurable_const.sub measurable_id)))).mul
          ((hq_cont.measurable.indicator (MeasurableSet.univ.prod hE_meas)).comp
            (measurable_const.sub measurable_id)))
    refine (hinv_int.const_mul ((2 * π)⁻¹ * (2 * δ) ^ (n + 1) * Mq)).mono' hm.aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem hS_meas, hae0] with z hzS hne
    exact hterm_pt n z hzS hne
  have hsum_int_norm : Summable (fun n : ℕ => ∫ z in S, ‖term n z‖) := by
    let I0 : ℝ := ∫ z in S, Set.indicator Bbox (fun z => (rad z)⁻¹) z
    have hI0_nn : 0 ≤ I0 := integral_nonneg fun z => by
      by_cases h : z ∈ Bbox
      · rw [indicator_of_mem h]; exact inv_nonneg.2 (rad_nonneg z)
      · rw [indicator_of_notMem h]; exact le_rfl
    have hgeom : Summable (fun n : ℕ => (2 * π)⁻¹ * (2 * δ) ^ (n + 1) * Mq * I0) := by
      have h1 : Summable (fun n : ℕ => (2 * δ) ^ n) :=
        summable_geometric_of_lt_one (by positivity) (by linarith)
      have h2 : Summable (fun n : ℕ => (2 * δ) * (2 * δ) ^ n) := h1.mul_left _
      have h3 : Summable (fun n : ℕ => ((2 * π)⁻¹ * Mq * I0) * ((2 * δ) * (2 * δ) ^ n)) := h2.mul_left _
      exact h3.congr fun n => by rw [pow_succ']; ring
    refine Summable.of_nonneg_of_le (fun n => integral_nonneg fun _ => norm_nonneg _) (fun n => ?_) hgeom
    calc ∫ z in S, ‖term n z‖
        ≤ ∫ z in S, (2 * π)⁻¹ * (2 * δ) ^ (n + 1) * Mq * Set.indicator Bbox (fun z => (rad z)⁻¹) z := by
          refine integral_mono_ae (hterm_int n).norm (hinv_int.const_mul _) ?_
          filter_upwards [ae_restrict_mem hS_meas, hae0] with z hzS hne
          exact hterm_pt n z hzS hne
      _ = (2 * π)⁻¹ * (2 * δ) ^ (n + 1) * Mq * I0 := integral_const_mul _ _
  -- Integrability of `F_Z` and `F_0` on `S`, and a.e. equality `F_Z z - F_0 z = ∑' n, term n z`!
  have hF_diff_eq' : ∀ᵐ z : ℝ × ℝ ∂(volume.restrict S), F_Z z - F_0 z = ∑' n : ℕ, term n z := by
    filter_upwards [hae0] with z hne
    have hleg := hasSum_inv_sqrt_add (u := z.1) (v := z.2) (t := Z a - Z (a - z)) hne (hZ_lip_strict z hne)
    have h0 : K1 0 z * (Z a - Z (a - z)) ^ 0 = 1 / √(z.1 ^ 2 + z.2 ^ 2) := by
      simp [K1, Lpoly_zero_deg, rad]
    have htail : HasSum (fun n : ℕ => K1 (n + 1) z * (Z a - Z (a - z)) ^ (n + 1))
        (1 / √(z.1 ^ 2 + (z.2 + (Z a - Z (a - z))) ^ 2) - 1 / √(z.1 ^ 2 + z.2 ^ 2)) := by
      simpa only [Finset.sum_range_one, h0] using (hasSum_nat_add_iff' 1).2 hleg
    have hmul := (htail.mul_left ((2 * π)⁻¹ * ϱ.toFun (z.1 / d))).mul_right (w₀ (a - z))
    have hsum_eq : (∑' n : ℕ, term n z) =
        ((2 * π)⁻¹ * ϱ.toFun (z.1 / d) *
          (1 / √(z.1 ^ 2 + (z.2 + (Z a - Z (a - z))) ^ 2) - 1 / √(z.1 ^ 2 + z.2 ^ 2))) * w₀ (a - z) := by
      rw [← hmul.tsum_eq]
      refine tsum_congr fun n => ?_
      dsimp only [term]
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]; ring
    rw [hsum_eq]; dsimp only [F_Z, F_0]; simp only [sub_self, add_zero]; ring
  -- Integrability of `F_Z` and `F_0` on `S`:
  have hF_int : ∀ (Z' : ℝ × ℝ → ℝ), Continuous Z' → (∀ p z, |Z' p - Z' (p - z)| ≤ (1 / 2) * rad z) →
      IntegrableOn (fun z => (2 * π)⁻¹ * ϱ.toFun (z.1 / d) *
        (1 / √(z.1 ^ 2 + (z.2 + (Z' a - Z' (a - z))) ^ 2)) * w₀ (a - z)) S volume := fun Z' hZc hZl => by
    have hm : Measurable (fun z : ℝ × ℝ => (2 * π)⁻¹ * ϱ.toFun (z.1 / d) *
        (1 / √(z.1 ^ 2 + (z.2 + (Z' a - Z' (a - z))) ^ 2)) * w₀ (a - z)) :=
      (((measurable_const.mul (ϱ.smooth.continuous.measurable.comp (measurable_fst.div_const d))).mul
        (measurable_const.div (Real.continuous_sqrt.measurable.comp
          ((measurable_fst.pow_const 2).add
            ((measurable_snd.add (measurable_const.sub (hZc.measurable.comp (measurable_const.sub measurable_id)))).pow_const 2))))).mul
        ((hq_cont.measurable.indicator (MeasurableSet.univ.prod hE_meas)).comp (measurable_const.sub measurable_id)))
    refine (hinv_int.const_mul ((2 * π)⁻¹ * 2 * Mq)).mono' hm.aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem hS_meas, hae0] with z hzS hne
    rw [Real.norm_eq_abs]
    by_cases hz1 : z.1 ∈ Icc (-d) d
    · rw [indicator_of_mem (show z ∈ Bbox from ⟨hz1, hzS.2⟩)]
      have hhalf := rad_perturb_ge_half (hZl a z)
      have hrp := rad_pos hne
      have hsq_pos : 0 < √(z.1 ^ 2 + (z.2 + (Z' a - Z' (a - z))) ^ 2) := lt_of_lt_of_le (by positivity) hhalf
      have hinv : 1 / √(z.1 ^ 2 + (z.2 + (Z' a - Z' (a - z))) ^ 2) ≤ 2 * (rad z)⁻¹ := by
        rw [one_div, inv_le_iff_one_le_mul₀ hsq_pos]
        calc (1 : ℝ) = 2 * (rad z)⁻¹ * ((1 / 2) * rad z) := by field_simp [hrp.ne']
          _ ≤ 2 * (rad z)⁻¹ * √(z.1 ^ 2 + (z.2 + (Z' a - Z' (a - z))) ^ 2) :=
              mul_le_mul_of_nonneg_left hhalf (by positivity)
      have hw_bd : |w₀ (a - z)| ≤ Mq := by
        dsimp only [w₀]; by_cases hm' : a - z ∈ (univ : Set ℝ) ×ˢ E
        · rw [indicator_of_mem hm']; exact hq_bd _
        · rw [indicator_of_notMem hm', abs_zero]; exact hMq
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 * π)⁻¹),
        abs_of_nonneg (ϱ.range _).1, abs_of_nonneg (by positivity)]
      calc (2 * π)⁻¹ * ϱ.toFun (z.1 / d) * (1 / √(z.1 ^ 2 + (z.2 + (Z' a - Z' (a - z))) ^ 2)) * |w₀ (a - z)|
          ≤ (2 * π)⁻¹ * 1 * (2 * (rad z)⁻¹) * Mq := by
            have h1 : (2 * π)⁻¹ * ϱ.toFun (z.1 / d) ≤ (2 * π)⁻¹ * 1 :=
              mul_le_mul_of_nonneg_left (ϱ.range _).2 (by positivity)
            exact mul_le_mul (mul_le_mul h1 hinv (by positivity) (by positivity)) hw_bd (abs_nonneg _) (by positivity)
        _ = (2 * π)⁻¹ * 2 * Mq * (rad z)⁻¹ := by ring
    · rw [indicator_of_notMem (show z ∉ Bbox from fun h => hz1 h.1), mul_zero]
      have hge1 : 1 ≤ |z.1 / d| := by
        rw [abs_div, abs_of_pos hd_pos, one_le_div hd_pos]
        by_contra hlt'; push Not at hlt'; exact hz1 (abs_le.1 hlt'.le)
      rw [gevreyBump_zero_of_ge_one ϱ hge1]; simp
  have hFZ_int : IntegrableOn F_Z S volume := hF_int Z hZ_cd.continuous hZ_lip
  have hF0_int : IntegrableOn F_0 S volume := hF_int (fun _ => 0) continuous_const (fun _ z => by simp [rad_nonneg])
  rw [← MeasureTheory.integral_sub hFZ_int hF0_int, integral_congr_ae hF_diff_eq',
    ← MeasureTheory.integral_tsum_of_summable_integral_norm hterm_int hsum_int_norm]
  refine tsum_congr fun n => ?_
  dsimp only [term, multilinKern, w₀, E, S]
  rw [MeasureTheory.integral_const_mul]

/-- Termwise `x`-differentiation of `TcutRaw d Z q - TcutRaw d 0 q` (and of `TcutRaw d 0 q` and
`TcutRaw d Z q`) for `C²` small `Z` and globally bounded `C¹` `q`. -/
private lemma hasDerivAt_TcutRaw_sub_zero_eq_tsum (ϱ : GevreyBump) {lo hi d : ℝ}
    (hlo : 0 < lo) (hlt : lo < hi) (hd : 4 * (hi + 1) ≤ d)
    {Z : ℝ × ℝ → ℝ} {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 8)
    (hZ_cd : ContDiff ℝ (2 : ℕ) Z)
    (hZ_bd : ∀ l ≤ 2, ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ l Z p‖ ≤ δ)
    {q : ℝ × ℝ → ℝ} {Mq : ℝ} (hMq : 0 ≤ Mq)
    (hq_cd : ContDiff ℝ (1 : ℕ) q)
    (hq_bd : ∀ p : ℝ × ℝ, |q p| ≤ Mq ∧ |dxyAux 1 0 q p| ≤ Mq)
    {a : ℝ × ℝ} (ha : a.2 ∈ cylE lo hi) :
    HasDerivAt (fun x => TcutRaw ϱ d lo hi Z q (x, a.2) - TcutRaw ϱ d lo hi (fun _ => 0) q (x, a.2))
      (∑' n : ℕ, (2 * π)⁻¹ * deriv (fun x => multilinKern ϱ d lo hi (t := n + 1) (fun _ => Z) q (x, a.2)) a.1) a.1 ∧
    HasDerivAt (fun x => TcutRaw ϱ d lo hi (fun _ => 0) q (x, a.2))
      ((2 * π)⁻¹ * deriv (fun x => multilinKern ϱ d lo hi (t := 0) Fin.elim0 q (x, a.2)) a.1) a.1 ∧
    HasDerivAt (fun x => TcutRaw ϱ d lo hi Z q (x, a.2))
      ((2 * π)⁻¹ * deriv (fun x => multilinKern ϱ d lo hi (t := 0) Fin.elim0 q (x, a.2)) a.1 +
        ∑' n : ℕ, (2 * π)⁻¹ * deriv (fun x => multilinKern ϱ d lo hi (t := n + 1) (fun _ => Z) q (x, a.2)) a.1) a.1 := by
  have hhi_pos : 0 < hi := hlo.trans hlt
  have hd_pos : 0 < d := by linarith
  let E : Set ℝ := cylE lo hi
  let S : Set (ℝ × ℝ) := (univ : Set ℝ) ×ˢ Icc (-(2 * hi)) (2 * hi)
  have hS_meas : MeasurableSet S := MeasurableSet.univ.prod measurableSet_Icc
  let Bbox : Set (ℝ × ℝ) := Icc (-d) d ×ˢ Icc (-(2 * hi)) (2 * hi)
  have hinv_int : IntegrableOn (Set.indicator Bbox (fun z => (rad z)⁻¹)) S volume :=
    ((integrable_indicator_iff (measurableSet_Icc.prod measurableSet_Icc)).2
      (integrable_inv_rad_compact_strip hd_pos hhi_pos)).integrableOn
  let I0 : ℝ := ∫ z in S, Set.indicator Bbox (fun z => (rad z)⁻¹) z
  have hI0_nn : 0 ≤ I0 := integral_nonneg fun z => by
    by_cases h : z ∈ Bbox
    · rw [indicator_of_mem h]; exact inv_nonneg.2 (rad_nonneg z)
    · rw [indicator_of_notMem h]; exact le_rfl
  have hq_val : ∀ p, |q p| ≤ Mq := fun p => (hq_bd p).1
  -- Term `0`:
  have h0_hd : HasDerivAt (fun x => TcutRaw ϱ d lo hi (fun _ => 0) q (x, a.2))
      ((2 * π)⁻¹ * deriv (fun x => multilinKern ϱ d lo hi (t := 0) Fin.elim0 q (x, a.2)) a.1) a.1 := by
    have heq : (fun x => TcutRaw ϱ d lo hi (fun _ => 0) q (x, a.2)) =
        fun x => (2 * π)⁻¹ * multilinKern ϱ d lo hi (t := 0) Fin.elim0 q (x, a.2) :=
      funext fun x => TcutRaw_zero_eq_multilinKern ϱ hlo hlt hd hMq hq_cd.continuous hq_val ha
    rw [heq]
    have hd0 := hasDerivAt_multilinKern_direct ϱ hlo hlt hd (t := 0) (g := Fin.elim0) (B := Fin.elim0)
      (fun r => Fin.elim0 r) (fun r => Fin.elim0 r) (fun r => Fin.elim0 r) hMq hq_cd hq_bd (a := a)
    exact (hd0.const_mul (2 * π)⁻¹).congr_deriv (by rw [hd0.deriv])
  -- Series terms `n + 1`:
  let gn : ℕ → ℝ → ℝ := fun n x => (2 * π)⁻¹ * multilinKern ϱ d lo hi (t := n + 1) (fun _ => Z) q (x, a.2)
  let gn' : ℕ → ℝ → ℝ := fun n x => (2 * π)⁻¹ * deriv (fun s => multilinKern ϱ d lo hi (t := n + 1) (fun _ => Z) q (s, a.2)) x
  let un : ℕ → ℝ := fun n => (2 * π)⁻¹ * (((n + 1 : ℕ) : ℝ) + 1) * (2 * δ) ^ (n + 1) * Mq * I0
  have hgn_hd : ∀ n x, HasDerivAt (gn n) (gn' n x) x := fun n x => by
    have hdn := hasDerivAt_multilinKern_direct ϱ hlo hlt hd (t := n + 1)
      (g := fun _ => Z) (B := fun _ => δ) (fun _ => hδ0) (fun _ => hZ_cd) (fun _ => hZ_bd)
      hMq hq_cd hq_bd (a := (x, a.2))
    exact (hdn.const_mul (2 * π)⁻¹).congr_deriv (by dsimp only [gn']; rw [hdn.deriv])
  have hgn'_bd : ∀ n x, ‖gn' n x‖ ≤ un n := fun n x => by
    have hdn := hasDerivAt_multilinKern_direct ϱ hlo hlt hd (t := n + 1)
      (g := fun _ => Z) (B := fun _ => δ) (fun _ => hδ0) (fun _ => hZ_cd) (fun _ => hZ_bd)
      hMq hq_cd hq_bd (a := (x, a.2))
    dsimp only [gn', un]
    rw [hdn.deriv, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 * π)⁻¹)]
    let p : ℝ × ℝ := (x, a.2)
    let C_b : ℝ := (((n + 1 : ℕ) : ℝ) + 1) * (2 * δ) ^ (n + 1) * Mq
    have hae0 : ∀ᵐ z : ℝ × ℝ ∂(volume.restrict S), z ≠ (0, 0) :=
      ae_restrict_of_ae (mem_ae_iff.2 (by simp [Set.compl_ofPred, measure_singleton]))
    have hpt : ∀ᵐ z : ℝ × ℝ ∂(volume.restrict S),
        ‖(ϱ.toFun (z.1 / d) * K1 (n + 1) z) *
          ((∑ s : Fin (n + 1), (dxyAux 1 0 Z p - dxyAux 1 0 Z (p - z)) *
              ∏ _r ∈ Finset.univ.erase s, (Z p - Z (p - z))) * Set.indicator ((univ : Set ℝ) ×ˢ E) q (p - z) +
           (∏ _r : Fin (n + 1), (Z p - Z (p - z))) * Set.indicator ((univ : Set ℝ) ×ˢ E) (dxyAux 1 0 q) (p - z))‖ ≤
        C_b * Set.indicator Bbox (fun z => (rad z)⁻¹) z := by
      filter_upwards [ae_restrict_mem hS_meas, hae0] with z hzS hne
      rw [Real.norm_eq_abs, abs_mul]
      by_cases hz1 : z.1 ∈ Icc (-d) d
      · rw [indicator_of_mem (show z ∈ Bbox from ⟨hz1, hzS.2⟩)]
        have hK1_le : |ϱ.toFun (z.1 / d) * K1 (n + 1) z| * min 1 (rad z) ^ (n + 1) ≤ (rad z)⁻¹ := by
          rw [abs_mul, abs_of_nonneg (ϱ.range _).1]
          have h1 : ϱ.toFun (z.1 / d) * |K1 (n + 1) z| ≤ (rad z)⁻¹ ^ (n + 2) :=
            (mul_le_mul (ϱ.range _).2 (abs_K1_le (n + 1) hne) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
          have h2 : min 1 (rad z) ^ (n + 1) ≤ rad z ^ (n + 1) :=
            pow_le_pow_left₀ (le_min zero_le_one (rad_nonneg z)) (min_le_right _ _) _
          have hrnn : 0 ≤ rad z := rad_nonneg z
          calc ϱ.toFun (z.1 / d) * |K1 (n + 1) z| * min 1 (rad z) ^ (n + 1)
              ≤ (rad z)⁻¹ ^ (n + 2) * rad z ^ (n + 1) :=
                mul_le_mul h1 h2 (pow_nonneg (le_min zero_le_one (rad_nonneg z)) _) (by positivity)
            _ = (rad z)⁻¹ := by rw [pow_succ', mul_assoc, ← mul_pow, inv_mul_cancel₀ (rad_pos hne).ne', one_pow, mul_one]
        have hprod : |∏ _r : Fin (n + 1), (Z p - Z (p - z))| ≤ (2 * δ) ^ (n + 1) * min 1 (rad z) ^ (n + 1) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, abs_pow, ← mul_pow]
          exact pow_le_pow_left₀ (abs_nonneg _) (abs_sub_le_global hδ0 hZ_cd hZ_bd p z) _
        have hsum : |∑ s : Fin (n + 1), (dxyAux 1 0 Z p - dxyAux 1 0 Z (p - z)) *
              ∏ _r ∈ Finset.univ.erase s, (Z p - Z (p - z))| ≤
            ((n + 1 : ℕ) : ℝ) * (2 * δ) ^ (n + 1) * min 1 (rad z) ^ (n + 1) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          calc ∑ s : Fin (n + 1), |(dxyAux 1 0 Z p - dxyAux 1 0 Z (p - z)) *
                  ∏ _r ∈ Finset.univ.erase s, (Z p - Z (p - z))|
              ≤ ∑ _s : Fin (n + 1), ((2 * δ) ^ (n + 1) * min 1 (rad z) ^ (n + 1)) := by
                refine Finset.sum_le_sum fun s _ => ?_
                rw [abs_mul, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ s),
                  Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel, abs_pow]
                have h1 := abs_dxy10_sub_le_global hδ0 hZ_cd hZ_bd p z
                have h2 : |Z p - Z (p - z)| ^ n ≤ (2 * δ * min 1 (rad z)) ^ n :=
                  pow_le_pow_left₀ (abs_nonneg _) (abs_sub_le_global hδ0 hZ_cd hZ_bd p z) n
                calc |dxyAux 1 0 Z p - dxyAux 1 0 Z (p - z)| * |Z p - Z (p - z)| ^ n
                    ≤ (2 * δ * min 1 (rad z)) * (2 * δ * min 1 (rad z)) ^ n :=
                      mul_le_mul h1 h2 (pow_nonneg (abs_nonneg _) _) (by have := le_min zero_le_one (rad_nonneg z); positivity)
                  _ = (2 * δ * min 1 (rad z)) ^ (n + 1) := (pow_succ' _ n).symm
                  _ = (2 * δ) ^ (n + 1) * min 1 (rad z) ^ (n + 1) := mul_pow _ _ _
            _ = _ := by simp [Finset.sum_const, Fintype.card_fin]; ring
        have hw1 : |Set.indicator ((univ : Set ℝ) ×ˢ E) q (p - z)| ≤ Mq := by
          by_cases hm : p - z ∈ (univ : Set ℝ) ×ˢ E
          · rw [indicator_of_mem hm]; exact (hq_bd _).1
          · rw [indicator_of_notMem hm, abs_zero]; exact hMq
        have hw2 : |Set.indicator ((univ : Set ℝ) ×ˢ E) (dxyAux 1 0 q) (p - z)| ≤ Mq := by
          by_cases hm : p - z ∈ (univ : Set ℝ) ×ˢ E
          · rw [indicator_of_mem hm]; exact (hq_bd _).2
          · rw [indicator_of_notMem hm, abs_zero]; exact hMq
        have hmn : 0 ≤ min 1 (rad z) ^ (n + 1) := pow_nonneg (le_min zero_le_one (rad_nonneg z)) _
        have hmul1 : |(∑ s : Fin (n + 1), (dxyAux 1 0 Z p - dxyAux 1 0 Z (p - z)) *
              ∏ _r ∈ Finset.univ.erase s, (Z p - Z (p - z))) * Set.indicator ((univ : Set ℝ) ×ˢ E) q (p - z)| ≤
            ((n + 1 : ℕ) : ℝ) * (2 * δ) ^ (n + 1) * min 1 (rad z) ^ (n + 1) * Mq := by
          rw [abs_mul]; exact mul_le_mul hsum hw1 (abs_nonneg _) (by positivity)
        have hmul2 : |(∏ _r : Fin (n + 1), (Z p - Z (p - z))) *
              Set.indicator ((univ : Set ℝ) ×ˢ E) (dxyAux 1 0 q) (p - z)| ≤
            (2 * δ) ^ (n + 1) * min 1 (rad z) ^ (n + 1) * Mq := by
          rw [abs_mul]; exact mul_le_mul hprod hw2 (abs_nonneg _) (by positivity)
        have hinner := (abs_add_le _ _).trans (add_le_add hmul1 hmul2)
        calc |ϱ.toFun (z.1 / d) * K1 (n + 1) z| * _
            ≤ |ϱ.toFun (z.1 / d) * K1 (n + 1) z| * (C_b * min 1 (rad z) ^ (n + 1)) :=
              mul_le_mul_of_nonneg_left (hinner.trans_eq (by dsimp only [C_b]; ring)) (abs_nonneg _)
          _ = C_b * (|ϱ.toFun (z.1 / d) * K1 (n + 1) z| * min 1 (rad z) ^ (n + 1)) := by ring
          _ ≤ C_b * (rad z)⁻¹ := mul_le_mul_of_nonneg_left hK1_le (by dsimp only [C_b]; positivity)
      · rw [indicator_of_notMem (show z ∉ Bbox from fun h => hz1 h.1), mul_zero]
        have hge1 : 1 ≤ |z.1 / d| := by
          rw [abs_div, abs_of_pos hd_pos, one_le_div hd_pos]
          by_contra hlt'; push Not at hlt'; exact hz1 (abs_le.1 hlt'.le)
        rw [gevreyBump_zero_of_ge_one ϱ hge1]; simp
    have hint_le : |∫ z in S, (ϱ.toFun (z.1 / d) * K1 (n + 1) z) *
        ((∑ s : Fin (n + 1), (dxyAux 1 0 Z p - dxyAux 1 0 Z (p - z)) *
            ∏ _r ∈ Finset.univ.erase s, (Z p - Z (p - z))) * Set.indicator ((univ : Set ℝ) ×ˢ E) q (p - z) +
         (∏ _r : Fin (n + 1), (Z p - Z (p - z))) * Set.indicator ((univ : Set ℝ) ×ˢ E) (dxyAux 1 0 q) (p - z))| ≤
        C_b * I0 := by
      have h1 := MeasureTheory.norm_integral_le_of_norm_le (hinv_int.const_mul C_b) hpt
      rw [Real.norm_eq_abs, integral_const_mul] at h1
      exact h1
    calc (2 * π)⁻¹ * _ ≤ (2 * π)⁻¹ * (C_b * I0) := mul_le_mul_of_nonneg_left hint_le (by positivity)
      _ = (2 * π)⁻¹ * (((n + 1 : ℕ) : ℝ) + 1) * (2 * δ) ^ (n + 1) * Mq * I0 := by dsimp only [C_b]; ring
  have hun_sum : Summable un := by
    -- `((n + 1) + 1) * (2δ)^(n + 1) ≤ (2 * (1/2)^n)` since `2δ ≤ 1/4` and `(n + 2) * (1/2)^(n + 1) ≤ 2`!
    have hgeom : Summable (fun n : ℕ => (2 * π)⁻¹ * 2 * Mq * I0 * (1 / 2 : ℝ) ^ n) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    refine Summable.of_nonneg_of_le (fun n => by dsimp only [un]; positivity) (fun n => ?_) hgeom
    dsimp only [un]
    have hpow : (((n + 1 : ℕ) : ℝ) + 1) * (2 * δ) ^ (n + 1) ≤ 2 * (1 / 2 : ℝ) ^ n := by
      have h2d : 2 * δ ≤ 1 / 4 := by linarith
      have h1 : (2 * δ) ^ (n + 1) ≤ (1 / 4 : ℝ) ^ (n + 1) := pow_le_pow_left₀ (by positivity) h2d _
      have h2 : (((n + 1 : ℕ) : ℝ) + 1) * (1 / 2 : ℝ) ^ (n + 1) ≤ 2 := by
        have hnat : (n + 2 : ℝ) ≤ 2 ^ (n + 1) := by
          clear * -; induction n with
          | zero => norm_num
          | succ k ih => push_cast at ih ⊢; rw [pow_succ]; linarith [show (1 : ℝ) ≤ 2 ^ (k + 1) by exact one_le_pow₀ (by norm_num)]
        calc (((n + 1 : ℕ) : ℝ) + 1) * (1 / 2 : ℝ) ^ (n + 1)
            = (n + 2 : ℝ) / 2 ^ (n + 1) := by push_cast; rw [one_div, inv_pow, div_eq_mul_inv]; ring
          _ ≤ 1 := (div_le_one (by positivity)).2 hnat
          _ ≤ 2 := by norm_num
      calc (((n + 1 : ℕ) : ℝ) + 1) * (2 * δ) ^ (n + 1)
          ≤ (((n + 1 : ℕ) : ℝ) + 1) * (1 / 4 : ℝ) ^ (n + 1) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = ((((n + 1 : ℕ) : ℝ) + 1) * (1 / 2 : ℝ) ^ (n + 1)) * (1 / 2 : ℝ) ^ (n + 1) := by
            rw [mul_assoc, ← mul_pow]; norm_num
        _ ≤ 2 * (1 / 2 : ℝ) ^ (n + 1) := mul_le_mul_of_nonneg_right h2 (by positivity)
        _ ≤ 2 * (1 / 2 : ℝ) ^ n := by
            rw [pow_succ]; linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n by positivity]
    calc (2 * π)⁻¹ * (((n + 1 : ℕ) : ℝ) + 1) * (2 * δ) ^ (n + 1) * Mq * I0
        = (2 * π)⁻¹ * Mq * I0 * ((((n + 1 : ℕ) : ℝ) + 1) * (2 * δ) ^ (n + 1)) := by ring
      _ ≤ (2 * π)⁻¹ * Mq * I0 * (2 * (1 / 2 : ℝ) ^ n) := mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = (2 * π)⁻¹ * 2 * Mq * I0 * (1 / 2 : ℝ) ^ n := by ring
  have hgn_sum0 : Summable (fun n => gn n a.1) := by
    have hgeom : Summable (fun n : ℕ => (2 * π)⁻¹ * (2 * δ) ^ (n + 1) * Mq * I0) :=
      ((summable_geometric_of_lt_one (by positivity) (by linarith : 2 * δ < 1)).mul_left (2 * δ)).mul_left
        ((2 * π)⁻¹ * Mq * I0) |>.congr fun n => by rw [pow_succ']; ring
    refine Summable.of_norm_bounded hgeom fun n => ?_
    dsimp only [gn, multilinKern]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 * π)⁻¹)]
    have hae0 : ∀ᵐ z : ℝ × ℝ ∂(volume.restrict S), z ≠ (0, 0) :=
      ae_restrict_of_ae (mem_ae_iff.2 (by simp [Set.compl_ofPred, measure_singleton]))
    have hpt : ∀ᵐ z : ℝ × ℝ ∂(volume.restrict S),
        ‖(ϱ.toFun (z.1 / d) * K1 (n + 1) z) * (∏ _r : Fin (n + 1), (Z a - Z (a - z))) *
          Set.indicator ((univ : Set ℝ) ×ˢ E) q (a - z)‖ ≤
        (2 * δ) ^ (n + 1) * Mq * Set.indicator Bbox (fun z => (rad z)⁻¹) z := by
      filter_upwards [ae_restrict_mem hS_meas, hae0] with z hzS hne
      rw [Real.norm_eq_abs]
      by_cases hz1 : z.1 ∈ Icc (-d) d
      · rw [indicator_of_mem (show z ∈ Bbox from ⟨hz1, hzS.2⟩), Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        have h1 : ϱ.toFun (z.1 / d) * |K1 (n + 1) z| ≤ (rad z)⁻¹ ^ (n + 2) :=
          (mul_le_mul (ϱ.range _).2 (abs_K1_le (n + 1) hne) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
        have h2 : |(Z a - Z (a - z)) ^ (n + 1)| ≤ (2 * δ) ^ (n + 1) * rad z ^ (n + 1) := by
          rw [abs_pow, ← mul_pow]
          exact pow_le_pow_left₀ (abs_nonneg _)
            ((abs_sub_le_global hδ0 hZ_cd hZ_bd a z).trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity))) _
        have hw1 : |Set.indicator ((univ : Set ℝ) ×ˢ E) q (a - z)| ≤ Mq := by
          by_cases hm : a - z ∈ (univ : Set ℝ) ×ˢ E
          · rw [indicator_of_mem hm]; exact (hq_bd _).1
          · rw [indicator_of_notMem hm, abs_zero]; exact hMq
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (ϱ.range _).1]
        have hrnn : 0 ≤ rad z := rad_nonneg z
        have hstep : ϱ.toFun (z.1 / d) * |K1 (n + 1) z| * |(Z a - Z (a - z)) ^ (n + 1)| ≤ (2 * δ) ^ (n + 1) * (rad z)⁻¹ := by
          calc _ ≤ (rad z)⁻¹ ^ (n + 2) * ((2 * δ) ^ (n + 1) * rad z ^ (n + 1)) := mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
            _ = (2 * δ) ^ (n + 1) * ((rad z)⁻¹ * ((rad z)⁻¹ * rad z) ^ (n + 1)) := by rw [mul_pow, pow_succ']; ring
            _ = (2 * δ) ^ (n + 1) * (rad z)⁻¹ := by rw [inv_mul_cancel₀ (rad_pos hne).ne', one_pow, mul_one]
        calc ϱ.toFun (z.1 / d) * |K1 (n + 1) z| * |(Z a - Z (a - z)) ^ (n + 1)| * |Set.indicator ((univ : Set ℝ) ×ˢ E) q (a - z)|
            ≤ (2 * δ) ^ (n + 1) * (rad z)⁻¹ * Mq := mul_le_mul hstep hw1 (abs_nonneg _) (by positivity)
          _ = (2 * δ) ^ (n + 1) * Mq * (rad z)⁻¹ := by ring
      · rw [indicator_of_notMem (show z ∉ Bbox from fun h => hz1 h.1), mul_zero]
        have hge1 : 1 ≤ |z.1 / d| := by
          rw [abs_div, abs_of_pos hd_pos, one_le_div hd_pos]
          by_contra hlt'; push Not at hlt'; exact hz1 (abs_le.1 hlt'.le)
        rw [gevreyBump_zero_of_ge_one ϱ hge1]; simp
    have hle := MeasureTheory.norm_integral_le_of_norm_le (hinv_int.const_mul ((2 * δ) ^ (n + 1) * Mq)) hpt
    rw [Real.norm_eq_abs, integral_const_mul] at hle
    calc (2 * π)⁻¹ * _ ≤ (2 * π)⁻¹ * ((2 * δ) ^ (n + 1) * Mq * I0) := mul_le_mul_of_nonneg_left hle (by positivity)
      _ = (2 * π)⁻¹ * (2 * δ) ^ (n + 1) * Mq * I0 := by ring
  have hsub_hd : HasDerivAt (fun x => TcutRaw ϱ d lo hi Z q (x, a.2) - TcutRaw ϱ d lo hi (fun _ => 0) q (x, a.2))
      (∑' n : ℕ, gn' n a.1) a.1 := by
    have heq : (fun x => TcutRaw ϱ d lo hi Z q (x, a.2) - TcutRaw ϱ d lo hi (fun _ => 0) q (x, a.2)) =
        fun x => ∑' n : ℕ, gn n x :=
      funext fun x => TcutRaw_sub_zero_eq_tsum ϱ hlo hlt hd hδ0 hδ hZ_cd hZ_bd hMq hq_cd.continuous hq_val ha
    rw [heq]
    exact hasDerivAt_tsum hun_sum hgn_hd hgn'_bd hgn_sum0 a.1
  have hZ_hd : HasDerivAt (fun x => TcutRaw ϱ d lo hi Z q (x, a.2))
      ((2 * π)⁻¹ * deriv (fun x => multilinKern ϱ d lo hi (t := 0) Fin.elim0 q (x, a.2)) a.1 +
        ∑' n : ℕ, gn' n a.1) a.1 := by
    have heq : (fun x => TcutRaw ϱ d lo hi Z q (x, a.2)) =
        fun x => TcutRaw ϱ d lo hi (fun _ => 0) q (x, a.2) +
          (TcutRaw ϱ d lo hi Z q (x, a.2) - TcutRaw ϱ d lo hi (fun _ => 0) q (x, a.2)) :=
      funext fun x => by ring
    rw [heq]
    exact h0_hd.add hsub_hd
  exact ⟨hsub_hd, h0_hd, hZ_hd⟩

/-- Global `C^k` regularity predicate with uniform derivative bound `B` and `P`-periodicity in `x`. -/
def HasCReg (P : ℝ) (k : ℕ) (B : ℝ) (g : ℝ × ℝ → ℝ) : Prop :=
  ContDiff ℝ (k : ℕ) g ∧
  (∀ l ≤ k, ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ l g q‖ ≤ B) ∧
  (∀ q : ℝ × ℝ, g (q.1 + P, q.2) = g q)

private lemma HasCReg_dxy10 {P : ℝ} {k : ℕ} {B : ℝ} {g : ℝ × ℝ → ℝ}
    (hg : HasCReg P (k + 1) B g) : HasCReg P k B (dxyAux 1 0 g) := by
  have hcd : ContDiff ℝ (k : ℕ) (dxyAux 1 0 g) := by
    have h1 := dxyAux_contDiff (i := 1) (j := 0) (m := k + 1) (by omega) hg.1
    simpa only [Nat.add_zero, Nat.add_sub_cancel] using h1
  refine ⟨hcd, fun l hl q => ?_, fun q => ?_⟩
  · let ev : ((ℝ × ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))
    have heq : dxyAux 1 0 g = ev ∘ fderiv ℝ g := by
      ext p; dsimp only [dxyAux, ev, Function.comp_apply, ContinuousLinearMap.apply_apply]
      rw [iteratedFDeriv_one_apply]; congr 1
    have hcd1 : ContDiff ℝ (k : ℕ) (fderiv ℝ g) :=
      ((contDiff_succ_iff_fderiv (n := k)).1 hg.1).2.2
    have hcomp := ev.iteratedFDeriv_comp_left (hcd1.contDiffAt (x := q)) (i := l) (by exact_mod_cast hl)
    rw [heq, hcomp]
    have hev_norm : ‖ev‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun M => ?_
      dsimp only [ev, ContinuousLinearMap.apply_apply]
      calc ‖M (1, 0)‖ ≤ ‖M‖ * ‖((1 : ℝ), (0 : ℝ))‖ := M.le_opNorm _
        _ = 1 * ‖M‖ := by simp [Prod.norm_def]
    calc ‖ev.compContinuousMultilinearMap (iteratedFDeriv ℝ l (fderiv ℝ g) q)‖
        ≤ ‖ev‖ * ‖iteratedFDeriv ℝ l (fderiv ℝ g) q‖ :=
          ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _
      _ ≤ 1 * ‖iteratedFDeriv ℝ (l + 1) g q‖ := by
          rw [norm_iteratedFDeriv_fderiv]
          exact mul_le_mul_of_nonneg_right hev_norm (norm_nonneg _)
      _ = ‖iteratedFDeriv ℝ (l + 1) g q‖ := one_mul _
      _ ≤ B := hg.2.1 (l + 1) (by omega) q
  · dsimp only [dxyAux]
    have hshift : (fun p : ℝ × ℝ => g (p + (P, (0 : ℝ)))) = g :=
      funext fun p => by simpa [Prod.add_def] using hg.2.2 p
    have h1 := iteratedFDeriv_comp_add_right (𝕜 := ℝ) (1 + 0) (f := g) (P, (0 : ℝ)) q
    rw [hshift] at h1
    have hpair : q + (P, (0 : ℝ)) = (q.1 + P, q.2) := by ext <;> simp
    rw [hpair] at h1; rw [← h1]

private lemma HasCReg_dxy01 {P : ℝ} {k : ℕ} {B : ℝ} {g : ℝ × ℝ → ℝ}
    (hg : HasCReg P (k + 1) B g) : HasCReg P k B (dxyAux 0 1 g) := by
  have hcd : ContDiff ℝ (k : ℕ) (dxyAux 0 1 g) := by
    have h1 := dxyAux_contDiff (i := 0) (j := 1) (m := k + 1) (by omega) hg.1
    simpa only [Nat.zero_add, Nat.add_sub_cancel] using h1
  refine ⟨hcd, fun l hl q => ?_, fun q => ?_⟩
  · let ev : ((ℝ × ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))
    have heq : dxyAux 0 1 g = ev ∘ fderiv ℝ g := by
      ext p; dsimp only [dxyAux, ev, Function.comp_apply, ContinuousLinearMap.apply_apply]
      rw [iteratedFDeriv_one_apply]; congr 1
    have hcd1 : ContDiff ℝ (k : ℕ) (fderiv ℝ g) :=
      ((contDiff_succ_iff_fderiv (n := k)).1 hg.1).2.2
    have hcomp := ev.iteratedFDeriv_comp_left (hcd1.contDiffAt (x := q)) (i := l) (by exact_mod_cast hl)
    rw [heq, hcomp]
    have hev_norm : ‖ev‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun M => ?_
      dsimp only [ev, ContinuousLinearMap.apply_apply]
      calc ‖M (0, 1)‖ ≤ ‖M‖ * ‖((0 : ℝ), (1 : ℝ))‖ := M.le_opNorm _
        _ = 1 * ‖M‖ := by simp [Prod.norm_def]
    calc ‖ev.compContinuousMultilinearMap (iteratedFDeriv ℝ l (fderiv ℝ g) q)‖
        ≤ ‖ev‖ * ‖iteratedFDeriv ℝ l (fderiv ℝ g) q‖ :=
          ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _
      _ ≤ 1 * ‖iteratedFDeriv ℝ (l + 1) g q‖ := by
          rw [norm_iteratedFDeriv_fderiv]
          exact mul_le_mul_of_nonneg_right hev_norm (norm_nonneg _)
      _ = ‖iteratedFDeriv ℝ (l + 1) g q‖ := one_mul _
      _ ≤ B := hg.2.1 (l + 1) (by omega) q
  · dsimp only [dxyAux]
    have hshift : (fun p : ℝ × ℝ => g (p + (P, (0 : ℝ)))) = g :=
      funext fun p => by simpa [Prod.add_def] using hg.2.2 p
    have h1 := iteratedFDeriv_comp_add_right (𝕜 := ℝ) (0 + 1) (f := g) (P, (0 : ℝ)) q
    rw [hshift] at h1
    have hpair : q + (P, (0 : ℝ)) = (q.1 + P, q.2) := by ext <;> simp
    rw [hpair] at h1; rw [← h1]

private lemma perX_dxyAux {P : ℝ} {i j : ℕ} {f : ℝ × ℝ → ℝ}
    (hf : ∀ x y : ℝ, f (x + P, y) = f (x, y)) :
    ∀ x y : ℝ, dxyAux i j f (x + P, y) = dxyAux i j f (x, y) := fun x y => by
  dsimp only [dxyAux]
  have hshift : (fun p : ℝ × ℝ => f (p + (P, (0 : ℝ)))) = f :=
    funext fun p => by simpa [Prod.add_def] using hf p.1 p.2
  have h1 := iteratedFDeriv_comp_add_right (𝕜 := ℝ) (i + j) (f := f) (P, (0 : ℝ)) (x, y)
  rw [hshift] at h1
  have hpair : (x, y) + (P, (0 : ℝ)) = (x + P, y) := by ext <;> simp
  rw [hpair] at h1; rw [← h1]

private lemma iteratedFDeriv_zero_apply_zero (k : ℕ) (q : ℝ × ℝ) :
    iteratedFDeriv ℝ k (fun _ : ℝ × ℝ => (0 : ℝ)) q = 0 := by
  cases k with
  | zero => ext; simp
  | succ n =>
    rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero n), Pi.zero_apply]

/-- Smooth compactly supported `y`-cutoff of a `C^∞` `P`-periodic function `w`: agrees with `w`
on the open neighborhood `univ ×ˢ Ioo (-(2 * hi)) (2 * hi) ⊇ univ ×ˢ cylE lo hi`, vanishes for
`|y| ≥ 4 * hi`, and is globally `C^∞` and `P`-periodic with all derivatives globally bounded. -/
private def cutoffY (ϱ : GevreyBump) (hi : ℝ) (w : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  ϱ.toFun (q.2 / (4 * hi)) * w q

private lemma cutoffY_props (ϱ : GevreyBump) {P lo hi : ℝ} (hP : 0 < P) (hlo : 0 < lo) (hlt : lo < hi)
    {w : ℝ × ℝ → ℝ} (hw_cd : ContDiff ℝ ∞ w) (hw_per : ∀ x y, w (x + P, y) = w (x, y)) :
    ContDiff ℝ ∞ (cutoffY ϱ hi w) ∧
    (∀ x y, cutoffY ϱ hi w (x + P, y) = cutoffY ϱ hi w (x, y)) ∧
    (∀ i j, ∀ q : ℝ × ℝ, |q.2| < 2 * hi → dxyAux i j (cutoffY ϱ hi w) q = dxyAux i j w q) ∧
    (∀ q : ℝ × ℝ, 4 * hi ≤ |q.2| → cutoffY ϱ hi w q = 0) ∧
    (∀ k : ℕ, ∃ M ≥ 0, ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ k (cutoffY ϱ hi w) q‖ ≤ M) := by
  have hhi_pos : 0 < hi := hlo.trans hlt
  have hcd : ContDiff ℝ ∞ (cutoffY ϱ hi w) :=
    (ϱ.smooth.comp (contDiff_snd.div_const (4 * hi))).mul hw_cd
  have hper : ∀ x y, cutoffY ϱ hi w (x + P, y) = cutoffY ϱ hi w (x, y) := fun x y => by
    dsimp only [cutoffY]; rw [hw_per]
  have hzero : ∀ q : ℝ × ℝ, 4 * hi ≤ |q.2| → cutoffY ϱ hi w q = 0 := fun q hq => by
    dsimp only [cutoffY]
    have hge1 : 1 ≤ |q.2 / (4 * hi)| := by
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 4 * hi), one_le_div (by positivity)]
      exact hq
    rw [gevreyBump_zero_of_ge_one ϱ hge1, zero_mul]
  have heq_open : ∀ q : ℝ × ℝ, |q.2| < 2 * hi → cutoffY ϱ hi w =ᶠ[𝓝 q] w := fun q hq => by
    have hopen : IsOpen {p : ℝ × ℝ | |p.2| < 2 * hi} :=
      isOpen_lt (continuous_abs.comp continuous_snd) continuous_const
    filter_upwards [hopen.mem_nhds hq] with p hp
    dsimp only [cutoffY]
    have hle : |p.2 / (4 * hi)| ≤ 1 / 2 := by
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 4 * hi), div_le_iff₀ (by positivity)]
      linarith [hp]
    rw [ϱ.one _ hle, one_mul]
  have hdxy_eq : ∀ i j, ∀ q : ℝ × ℝ, |q.2| < 2 * hi →
      dxyAux i j (cutoffY ϱ hi w) q = dxyAux i j w q := fun i j q hq => by
    dsimp only [dxyAux]; rw [((heq_open q hq).iteratedFDeriv ℝ (i + j)).eq_of_nhds]
  have hbdd : ∀ k : ℕ, ∃ M ≥ 0, ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ k (cutoffY ϱ hi w) q‖ ≤ M := fun k => by
    have hcont : Continuous (fun q => ‖iteratedFDeriv ℝ k (cutoffY ϱ hi w) q‖) :=
      (hcd.continuous_iteratedFDeriv (by simp)).norm
    obtain ⟨M₀, hM₀⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
      (s := Icc 0 P ×ˢ Icc (-(4 * hi)) (4 * hi)) hcont.continuousOn
    refine ⟨max M₀ 0, le_max_right _ _, fun q => ?_⟩
    by_cases hy : 4 * hi < |q.2|
    · have hopen : IsOpen {p : ℝ × ℝ | 4 * hi < |p.2|} :=
        isOpen_lt continuous_const (continuous_abs.comp continuous_snd)
      have hev : cutoffY ϱ hi w =ᶠ[𝓝 q] fun _ => (0 : ℝ) := by
        filter_upwards [hopen.mem_nhds hy] with p hp; exact hzero p hp.le
      rw [(hev.iteratedFDeriv ℝ k).eq_of_nhds, iteratedFDeriv_zero_apply_zero, norm_zero]
      exact le_max_right _ _
    · push Not at hy
      let n : ℤ := ⌊q.1 / P⌋
      let x₀ : ℝ := q.1 - n * P
      have hx₀ : x₀ ∈ Icc 0 P := by
        have hfl := Int.floor_le (q.1 / P)
        have hlt' := Int.lt_floor_add_one (q.1 / P)
        exact ⟨by have := (le_div_iff₀ hP).1 hfl; dsimp only [x₀]; linarith,
               by have := (div_lt_iff₀ hP).1 hlt'; dsimp only [x₀]; linarith⟩
      have hper_int : ∀ (m : ℤ) (p : ℝ × ℝ), cutoffY ϱ hi w (p.1 + m * P, p.2) = cutoffY ϱ hi w p := by
        intro m
        induction m using Int.induction_on with
        | zero => intro p; simp
        | succ k ih =>
          intro p
          have h1 : p.1 + ((k : ℤ) + 1 : ℤ) * P = (p.1 + (k : ℤ) * P) + P := by push_cast; ring
          rw [h1, hper, ih]
        | pred k ih =>
          intro p
          have h1 : p.1 + ((-(k : ℤ) - 1 : ℤ) : ℝ) * P + P = p.1 + ((-(k : ℤ) : ℤ) : ℝ) * P := by push_cast; ring
          rw [← hper _ p.2, h1, ih]
      have hshift : (fun p : ℝ × ℝ => cutoffY ϱ hi w (p + (n * P, (0 : ℝ)))) = cutoffY ϱ hi w :=
        funext fun p => by simpa [Prod.add_def] using hper_int n p
      have h1 := iteratedFDeriv_comp_add_right (𝕜 := ℝ) k (f := cutoffY ϱ hi w) (n * P, (0 : ℝ)) (x₀, q.2)
      rw [hshift] at h1
      have hpair : (x₀, q.2) + (n * P, (0 : ℝ)) = q := by ext <;> simp [x₀]
      rw [hpair] at h1
      rw [← h1]
      have hbd := hM₀ (x₀, q.2) ⟨hx₀, abs_le.1 hy⟩
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at hbd
      exact hbd.trans (le_max_left _ _)
  exact ⟨hcd, hper, hdxy_eq, hzero, hbdd⟩

/-- For `IsTestCyl P lo hi w`, its zero extension `(univ ×ˢ cylE lo hi).indicator w` is globally `C^∞`,
`P`-periodic, vanishes outside `univ ×ˢ cylE lo hi`, and agrees with `dxyAux i j w` on `univ ×ˢ cylE lo hi`. -/
private lemma isTestCyl_zeroExt_props {P lo hi : ℝ} (hP : 0 < P) (hlo : 0 < lo) (hlt : lo < hi)
    {w : ℝ × ℝ → ℝ} (hw : IsTestCyl P lo hi w) :
    let w₀ := Set.indicator ((univ : Set ℝ) ×ˢ cylE lo hi) w
    ContDiff ℝ ∞ w₀ ∧
    (∀ x y, w₀ (x + P, y) = w₀ (x, y)) ∧
    (∀ i j, IsTestCyl P lo hi (dxyAux i j w)) ∧
    (∀ i j q, dxyAux i j w₀ q = Set.indicator ((univ : Set ℝ) ×ˢ cylE lo hi) (dxyAux i j w) q) ∧
    (∀ k : ℕ, ∃ M ≥ 0, ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ k w₀ q‖ ≤ M) := by
  obtain ⟨hw_cd, hw_per, δ, hδ, hw_zero⟩ := hw
  let E : Set ℝ := cylE lo hi
  let w₀ : ℝ × ℝ → ℝ := Set.indicator ((univ : Set ℝ) ×ˢ E) w
  have hhi_pos : 0 < hi := hlo.trans hlt
  have hopen_in : IsOpen {p : ℝ × ℝ | lo < |p.2| ∧ |p.2| < hi} :=
    (isOpen_lt continuous_const (continuous_abs.comp continuous_snd)).inter
      (isOpen_lt (continuous_abs.comp continuous_snd) continuous_const)
  have hopen_out : IsOpen {p : ℝ × ℝ | |p.2| < lo + δ ∨ hi - δ < |p.2|} :=
    (isOpen_lt (continuous_abs.comp continuous_snd) continuous_const).union
      (isOpen_lt continuous_const (continuous_abs.comp continuous_snd))
  have hw₀_eq_nhds_in : ∀ q : ℝ × ℝ, lo < |q.2| ∧ |q.2| < hi → w₀ =ᶠ[𝓝 q] w := fun q hq => by
    filter_upwards [hopen_in.mem_nhds hq] with p hp
    dsimp only [w₀]
    have hmem : p.2 ∈ E := by
      rcases le_total 0 p.2 with h0 | h0
      · rw [abs_of_nonneg h0] at hp; exact Or.inr ⟨hp.1.le, hp.2.le⟩
      · rw [abs_of_nonpos h0] at hp; exact Or.inl ⟨by linarith, by linarith⟩
    exact indicator_of_mem (show p ∈ (univ : Set ℝ) ×ˢ E from ⟨trivial, hmem⟩) w
  have hw₀_zero_nhds_out : ∀ q : ℝ × ℝ, |q.2| < lo + δ ∨ hi - δ < |q.2| → w₀ =ᶠ[𝓝 q] fun _ => (0 : ℝ) := fun q hq => by
    filter_upwards [hopen_out.mem_nhds hq] with p hp
    dsimp only [w₀]
    by_cases hmem : p ∈ (univ : Set ℝ) ×ˢ E
    · rw [indicator_of_mem hmem]
      exact hw_zero p (hp.imp le_of_lt le_of_lt)
    · exact indicator_of_notMem hmem w
  have hw₀_cd : ContDiff ℝ ∞ w₀ := by
    rw [contDiff_iff_contDiffAt]
    intro q
    by_cases hq : lo < |q.2| ∧ |q.2| < hi
    · exact hw_cd.contDiffAt.congr_of_eventuallyEq (hw₀_eq_nhds_in q hq)
    · have hq' : |q.2| < lo + δ ∨ hi - δ < |q.2| := by
        by_contra h; push Not at h; exact hq ⟨by linarith, by linarith⟩
      exact contDiffAt_const.congr_of_eventuallyEq (hw₀_zero_nhds_out q hq')
  have hw₀_per : ∀ x y, w₀ (x + P, y) = w₀ (x, y) := fun x y => by
    dsimp only [w₀]
    by_cases hy : y ∈ E
    · rw [indicator_of_mem (show (x + P, y) ∈ (univ : Set ℝ) ×ˢ E from ⟨trivial, hy⟩),
          indicator_of_mem (show (x, y) ∈ (univ : Set ℝ) ×ˢ E from ⟨trivial, hy⟩), hw_per]
    · rw [indicator_of_notMem (show (x + P, y) ∉ (univ : Set ℝ) ×ˢ E from fun h => hy h.2),
          indicator_of_notMem (show (x, y) ∉ (univ : Set ℝ) ×ˢ E from fun h => hy h.2)]
  have hdxy_test : ∀ i j, IsTestCyl P lo hi (dxyAux i j w) := fun i j => by
    refine ⟨?_, perX_dxyAux hw_per, δ / 2, by linarith, fun q hq => ?_⟩
    · let v : Fin (i + j) → ℝ × ℝ := fun l => if (l : ℕ) < i then (1, 0) else (0, 1)
      let ev : ContinuousMultilinearMap ℝ (fun _ : Fin (i + j) => ℝ × ℝ) ℝ →L[ℝ] ℝ :=
        ContinuousMultilinearMap.apply ℝ (fun _ : Fin (i + j) => ℝ × ℝ) ℝ v
      exact ev.contDiff.comp (hw_cd.iteratedFDeriv_right (by simp))
    · exact dxyAux_zero_of_abs hw_zero q (hq.imp (fun h => by linarith) (fun h => by linarith))
  have hdxy_eq : ∀ i j q, dxyAux i j w₀ q = Set.indicator ((univ : Set ℝ) ×ˢ E) (dxyAux i j w) q := fun i j q => by
    by_cases hq : lo < |q.2| ∧ |q.2| < hi
    · have hmem : q.2 ∈ E := by
        rcases le_total 0 q.2 with h0 | h0
        · rw [abs_of_nonneg h0] at hq; exact Or.inr ⟨hq.1.le, hq.2.le⟩
        · rw [abs_of_nonpos h0] at hq; exact Or.inl ⟨by linarith, by linarith⟩
      rw [indicator_of_mem (show q ∈ (univ : Set ℝ) ×ˢ E from ⟨trivial, hmem⟩)]
      dsimp only [dxyAux]; rw [((hw₀_eq_nhds_in q hq).iteratedFDeriv ℝ (i + j)).eq_of_nhds]
    · have hq' : |q.2| < lo + δ ∨ hi - δ < |q.2| := by
        by_contra h; push Not at h; exact hq ⟨by linarith, by linarith⟩
      have hlhs : dxyAux i j w₀ q = 0 := by
        dsimp only [dxyAux]; rw [((hw₀_zero_nhds_out q hq').iteratedFDeriv ℝ (i + j)).eq_of_nhds, iteratedFDeriv_zero_apply_zero]; simp
      rw [hlhs]
      by_cases hmem : q ∈ (univ : Set ℝ) ×ˢ E
      · rw [indicator_of_mem hmem]
        exact (dxyAux_zero_of_abs hw_zero q hq').symm
      · rw [indicator_of_notMem hmem]
  have hbdd : ∀ k : ℕ, ∃ M ≥ 0, ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ k w₀ q‖ ≤ M := fun k => by
    have hcont : Continuous (fun q => ‖iteratedFDeriv ℝ k w₀ q‖) :=
      (hw₀_cd.continuous_iteratedFDeriv (by simp)).norm
    obtain ⟨M₀, hM₀⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
      (s := Icc 0 P ×ˢ Icc (-hi) hi) hcont.continuousOn
    refine ⟨max M₀ 0, le_max_right _ _, fun q => ?_⟩
    by_cases hy : hi < |q.2|
    · have hev := hw₀_zero_nhds_out q (Or.inr (by linarith))
      rw [(hev.iteratedFDeriv ℝ k).eq_of_nhds, iteratedFDeriv_zero_apply_zero, norm_zero]
      exact le_max_right _ _
    · push Not at hy
      let n : ℤ := ⌊q.1 / P⌋
      let x₀ : ℝ := q.1 - n * P
      have hx₀ : x₀ ∈ Icc 0 P := by
        have hfl := Int.floor_le (q.1 / P)
        have hlt' := Int.lt_floor_add_one (q.1 / P)
        exact ⟨by have := (le_div_iff₀ hP).1 hfl; dsimp only [x₀]; linarith,
               by have := (div_lt_iff₀ hP).1 hlt'; dsimp only [x₀]; linarith⟩
      have hper_int : ∀ (m : ℤ) (p : ℝ × ℝ), w₀ (p.1 + m * P, p.2) = w₀ p := by
        intro m
        induction m using Int.induction_on with
        | zero => intro p; simp
        | succ k ih =>
          intro p
          have h1 : p.1 + ((k : ℤ) + 1 : ℤ) * P = (p.1 + (k : ℤ) * P) + P := by push_cast; ring
          rw [h1, hw₀_per, ih]
        | pred k ih =>
          intro p
          have h1 : p.1 + ((-(k : ℤ) - 1 : ℤ) : ℝ) * P + P = p.1 + ((-(k : ℤ) : ℤ) : ℝ) * P := by push_cast; ring
          rw [← hw₀_per _ p.2, h1, ih]
      have hshift : (fun p : ℝ × ℝ => w₀ (p + (n * P, (0 : ℝ)))) = w₀ :=
        funext fun p => by simpa [Prod.add_def] using hper_int n p
      have h1 := iteratedFDeriv_comp_add_right (𝕜 := ℝ) k (f := w₀) (n * P, (0 : ℝ)) (x₀, q.2)
      rw [hshift] at h1
      have hpair : (x₀, q.2) + (n * P, (0 : ℝ)) = q := by ext <;> simp [x₀]
      rw [hpair] at h1; rw [← h1]
      have hbd := hM₀ (x₀, q.2) ⟨hx₀, abs_le.1 hy⟩
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at hbd
      exact hbd.trans (le_max_left _ _)
  exact ⟨hw₀_cd, hw₀_per, hdxy_test, hdxy_eq, hbdd⟩

private lemma hasDerivAt_snd_of_contDiff {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ (1 : ℕ) f) (p : ℝ × ℝ) :
    HasDerivAt (fun y : ℝ => f (p.1, y)) (dxyAux 0 1 f p) p.2 := by
  have h1 : HasDerivAt (fun y : ℝ => f (p.1, y)) (fderiv ℝ f p (0, 1)) p.2 :=
    (hf.differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt p.2
      ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))
  have h2 : fderiv ℝ f p (0, 1) = dxyAux 0 1 f p := by
    dsimp only [dxyAux]; rw [iteratedFDeriv_one_apply]; congr 1
  rwa [h2] at h1

private lemma abs_dxy01_sub_le_global {g : ℝ × ℝ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hg_cd : ContDiff ℝ (2 : ℕ) g)
    (hg_bd : ∀ l ≤ 2, ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ l g q‖ ≤ B)
    (a z : ℝ × ℝ) :
    |dxyAux 0 1 g a - dxyAux 0 1 g (a - z)| ≤ 2 * B * min 1 (rad z) := by
  have h0 : ∀ q : ℝ × ℝ, |dxyAux 0 1 g q| ≤ B := fun q => by
    have h1 : dxyAux 0 1 g q = fderiv ℝ g q (0, 1) := by
      dsimp only [dxyAux]; rw [iteratedFDeriv_one_apply]; congr 1
    rw [h1, ← Real.norm_eq_abs]
    calc ‖fderiv ℝ g q (0, 1)‖ ≤ ‖fderiv ℝ g q‖ * ‖((0 : ℝ), (1 : ℝ))‖ := (fderiv ℝ g q).le_opNorm _
      _ ≤ B * 1 := by
          rw [show ‖((0 : ℝ), (1 : ℝ))‖ = 1 by simp [Prod.norm_def]]
          have := hg_bd 1 (by norm_num) q; rw [norm_iteratedFDeriv_one] at this
          exact mul_le_mul_of_nonneg_right this zero_le_one
      _ = B := mul_one B
  have h1 : |dxyAux 0 1 g a - dxyAux 0 1 g (a - z)| ≤ 2 * B :=
    (abs_sub _ _).trans (by linarith [h0 a, h0 (a - z)])
  have h2 : |dxyAux 0 1 g a - dxyAux 0 1 g (a - z)| ≤ 2 * B * rad z := by
    have hcd1 : ContDiff ℝ (1 : ℕ) (dxyAux 0 1 g) := by
      have := dxyAux_contDiff (i := 0) (j := 1) (m := 2) (by norm_num) hg_cd
      simpa using this
    have hlip : ∀ q : ℝ × ℝ, ‖fderiv ℝ (dxyAux 0 1 g) q‖ ≤ B := fun q => by
      let ev : ((ℝ × ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))
      have heq : dxyAux 0 1 g = ev ∘ fderiv ℝ g := by
        ext p; dsimp only [dxyAux, ev, Function.comp_apply, ContinuousLinearMap.apply_apply]
        rw [iteratedFDeriv_one_apply]; congr 1
      have hdiff1 : DifferentiableAt ℝ (fderiv ℝ g) q :=
        (((contDiff_succ_iff_fderiv (n := 1)).1 hg_cd).2.2.differentiable (by simp)) q
      have hfd : fderiv ℝ (dxyAux 0 1 g) q = ev.comp (fderiv ℝ (fderiv ℝ g) q) := by
        rw [heq]; exact (ev.hasFDerivAt.comp q hdiff1.hasFDerivAt).fderiv
      have hev_le : ‖ev‖ ≤ 1 := by
        refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun M => ?_
        dsimp only [ev, ContinuousLinearMap.apply_apply]
        calc ‖M (0, 1)‖ ≤ ‖M‖ * ‖((0 : ℝ), (1 : ℝ))‖ := M.le_opNorm _
          _ = 1 * ‖M‖ := by simp [Prod.norm_def]
      rw [hfd]
      calc ‖ev.comp (fderiv ℝ (fderiv ℝ g) q)‖
          ≤ ‖ev‖ * ‖fderiv ℝ (fderiv ℝ g) q‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ 1 * ‖iteratedFDeriv ℝ 2 g q‖ := by
            have heq2 : ‖fderiv ℝ (fderiv ℝ g) q‖ = ‖iteratedFDeriv ℝ 2 g q‖ := by
              rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
            rw [heq2]; exact mul_le_mul_of_nonneg_right hev_le (norm_nonneg _)
        _ = ‖iteratedFDeriv ℝ 2 g q‖ := one_mul _
        _ ≤ B := hg_bd 2 le_rfl q
    have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (s := univ)
      (fun q _ => hcd1.differentiable (by simp) q) (fun q _ => hlip q) convex_univ (mem_univ (a - z)) (mem_univ a)
    rw [Real.norm_eq_abs, sub_sub_cancel] at hmv
    have hnorm_le : ‖z‖ ≤ rad z := by
      rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]; exact max_le
        (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith))
        (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith))
    calc |dxyAux 0 1 g a - dxyAux 0 1 g (a - z)| ≤ B * ‖z‖ := hmv
      _ ≤ B * rad z := mul_le_mul_of_nonneg_left hnorm_le hB
      _ ≤ 2 * B * rad z := by nlinarith [rad_nonneg z]
  rcases le_total 1 (rad z) with h | h
  · rw [min_eq_left h, mul_one]; exact h1
  · rw [min_eq_right h]; exact h2

/-- Direct `y`-differentiation under the integral sign for `multilinKern ϱ d lo hi g w` when
`w` is `IsTestCyl P lo hi w` (so `w₀` is globally `C^∞` with no indicator jump in `y`!). -/
private lemma hasDerivAt_multilinKern_y_direct (ϱ : GevreyBump) {P lo hi d : ℝ}
    (hP : 0 < P) (hlo : 0 < lo) (hlt : lo < hi) (hd : 4 * (hi + 1) ≤ d)
    {t : ℕ} {g : Fin t → ℝ × ℝ → ℝ} {B : Fin t → ℝ}
    (hB : ∀ r, 0 ≤ B r) (hg_cd : ∀ r, ContDiff ℝ (2 : ℕ) (g r))
    (hg_bd : ∀ r, ∀ l ≤ 2, ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ l (g r) q‖ ≤ B r)
    {w : ℝ × ℝ → ℝ} (hw : IsTestCyl P lo hi w) (a : ℝ × ℝ) :
    HasDerivAt (fun y : ℝ => multilinKern ϱ d lo hi g w (a.1, y))
      ((∑ s : Fin t, multilinKern ϱ d lo hi (Function.update g s (dxyAux 0 1 (g s))) w a) +
       multilinKern ϱ d lo hi g (dxyAux 0 1 w) a) a.2 := by
  have hhi_pos : 0 < hi := hlo.trans hlt
  have hd_pos : 0 < d := by linarith
  let E : Set ℝ := cylE lo hi
  have hE_meas : MeasurableSet E := measurableSet_Icc.union measurableSet_Icc
  let S : Set (ℝ × ℝ) := (univ : Set ℝ) ×ˢ Icc (-(2 * hi)) (2 * hi)
  have hS_meas : MeasurableSet S := MeasurableSet.univ.prod measurableSet_Icc
  let w₀ : ℝ × ℝ → ℝ := Set.indicator ((univ : Set ℝ) ×ˢ E) w
  obtain ⟨hw₀_cd, _, _, hw₀_dxy, hw₀_bdd⟩ := isTestCyl_zeroExt_props hP hlo hlt hw
  obtain ⟨M0, hM0_nn, hM0⟩ := hw₀_bdd 0
  obtain ⟨M1, hM1_nn, hM1⟩ := hw₀_bdd 1
  let Mw : ℝ := max M0 M1
  have hMw : 0 ≤ Mw := le_trans hM0_nn (le_max_left _ _)
  have hw₀_val : ∀ p, |w₀ p| ≤ Mw := fun p => by
    have := hM0 p; rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at this; exact this.trans (le_max_left _ _)
  have hw₀_dy : ∀ p, |dxyAux 0 1 w₀ p| ≤ Mw := fun p => by
    have h1 : dxyAux 0 1 w₀ p = fderiv ℝ w₀ p (0, 1) := by
      dsimp only [dxyAux]; rw [iteratedFDeriv_one_apply]; congr 1
    rw [h1, ← Real.norm_eq_abs]
    calc ‖fderiv ℝ w₀ p (0, 1)‖ ≤ ‖fderiv ℝ w₀ p‖ * ‖((0 : ℝ), (1 : ℝ))‖ := (fderiv ℝ w₀ p).le_opNorm _
      _ ≤ M1 * 1 := by
          rw [show ‖((0 : ℝ), (1 : ℝ))‖ = 1 by simp [Prod.norm_def]]
          have := hM1 p; rw [norm_iteratedFDeriv_one] at this
          exact mul_le_mul_of_nonneg_right this zero_le_one
      _ ≤ Mw := by linarith [le_max_right M0 M1]
  have hB_prod_nn : 0 ≤ ∏ r : Fin t, B r := Finset.prod_nonneg fun r _ => hB r
  let K1_d : ℝ × ℝ → ℝ := fun z => ϱ.toFun (z.1 / d) * K1 t z
  let F : ℝ → ℝ × ℝ → ℝ := fun y z =>
    K1_d z * (∏ r : Fin t, (g r (a.1, y) - g r (a.1 - z.1, y - z.2))) * w₀ (a.1 - z.1, y - z.2)
  let F' : ℝ → ℝ × ℝ → ℝ := fun y z =>
    K1_d z *
      ((∑ s : Fin t, (dxyAux 0 1 (g s) (a.1, y) - dxyAux 0 1 (g s) (a.1 - z.1, y - z.2)) *
          ∏ r ∈ Finset.univ.erase s, (g r (a.1, y) - g r (a.1 - z.1, y - z.2))) * w₀ (a.1 - z.1, y - z.2) +
       (∏ r : Fin t, (g r (a.1, y) - g r (a.1 - z.1, y - z.2))) * dxyAux 0 1 w₀ (a.1 - z.1, y - z.2))
  let C_b : ℝ := ((t : ℝ) + 1) * (2 : ℝ) ^ t * (∏ r : Fin t, B r) * Mw
  let bound : ℝ × ℝ → ℝ := Set.indicator (Icc (-d) d ×ˢ Icc (-(2 * hi)) (2 * hi)) (fun z => C_b * (rad z)⁻¹)
  have hrad_m : Measurable rad :=
    Real.continuous_sqrt.measurable.comp ((measurable_fst.pow_const 2).add (measurable_snd.pow_const 2))
  have hK1_m : Measurable K1_d := by
    have hunit_m : Measurable unitDir := by
      unfold unitDir
      exact ((Complex.continuous_ofReal.comp continuous_snd.neg).add
        (continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst))).measurable.div
        (Complex.continuous_ofReal.measurable.comp hrad_m)
    have hL_m : Measurable (Lpoly t) := by
      unfold Lpoly; refine Finset.measurable_sum _ fun j _ => measurable_const.mul ?_
      exact Complex.continuous_re.measurable.comp
        ((hunit_m.pow_const j).mul ((Complex.continuous_conj.measurable.comp hunit_m).pow_const (t - j)))
    exact (ϱ.smooth.continuous.measurable.comp (measurable_fst.div_const d)).mul ((hrad_m.inv.pow_const (t + 1)).mul hL_m)
  have hae0 : ∀ᵐ z : ℝ × ℝ ∂(volume.restrict S), z ≠ (0, 0) :=
    ae_restrict_of_ae (mem_ae_iff.2 (by simp [Set.compl_ofPred, measure_singleton]))
  have hbound_int : IntegrableOn bound S volume :=
    ((integrable_indicator_iff (measurableSet_Icc.prod measurableSet_Icc)).2
      ((integrable_inv_rad_compact_strip hd_pos hhi_pos).const_mul C_b)).integrableOn
  have hF_meas : ∀ y : ℝ, Measurable (F y) := fun y =>
    (hK1_m.mul (Finset.measurable_prod _ fun r _ =>
      measurable_const.sub ((hg_cd r).continuous.measurable.comp
        ((measurable_const.sub measurable_fst).prodMk (measurable_const.sub measurable_snd))))).mul
      (hw₀_cd.continuous.measurable.comp ((measurable_const.sub measurable_fst).prodMk (measurable_const.sub measurable_snd)))
  have hF'_meas : ∀ y : ℝ, Measurable (F' y) := fun y =>
    hK1_m.mul
      (((Finset.measurable_sum _ fun s _ =>
          (measurable_const.sub ((dxyAux_contDiff (m := 2) (by norm_num) (hg_cd s)).continuous.measurable.comp
            ((measurable_const.sub measurable_fst).prodMk (measurable_const.sub measurable_snd)))).mul
          (Finset.measurable_prod _ fun r _ =>
            measurable_const.sub ((hg_cd r).continuous.measurable.comp
              ((measurable_const.sub measurable_fst).prodMk (measurable_const.sub measurable_snd))))).mul
        (hw₀_cd.continuous.measurable.comp ((measurable_const.sub measurable_fst).prodMk (measurable_const.sub measurable_snd)))).add
      ((Finset.measurable_prod _ fun r _ =>
          measurable_const.sub ((hg_cd r).continuous.measurable.comp
            ((measurable_const.sub measurable_fst).prodMk (measurable_const.sub measurable_snd)))).mul
        ((dxyAux_contDiff (m := 1) le_rfl (hw₀_cd.of_le (by simp))).continuous.measurable.comp
          ((measurable_const.sub measurable_fst).prodMk (measurable_const.sub measurable_snd)))))
  have hF_int : IntegrableOn (F a.2) S volume := by
    refine hbound_int.mono' (hF_meas a.2).aestronglyMeasurable.restrict ?_
    filter_upwards [hae0, ae_restrict_mem hS_meas] with z hne hzS
    dsimp only [F, bound, K1_d]
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    by_cases hz1 : z.1 ∈ Icc (-d) d
    · rw [indicator_of_mem (show z ∈ Icc (-d) d ×ˢ Icc (-(2 * hi)) (2 * hi) from ⟨hz1, hzS.2⟩)]
      have hK1_le : |ϱ.toFun (z.1 / d) * K1 t z| * min 1 (rad z) ^ t ≤ (rad z)⁻¹ := by
        rw [abs_mul, abs_of_nonneg (ϱ.range _).1]
        have h1 : ϱ.toFun (z.1 / d) * |K1 t z| ≤ (rad z)⁻¹ ^ (t + 1) :=
          (mul_le_mul (ϱ.range _).2 (abs_K1_le t hne) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
        calc _ ≤ (rad z)⁻¹ ^ (t + 1) * rad z ^ t :=
              mul_le_mul h1 (pow_le_pow_left₀ (le_min zero_le_one (rad_nonneg z)) (min_le_right _ _) t)
                (pow_nonneg (le_min zero_le_one (rad_nonneg z)) t) (pow_nonneg (inv_nonneg.2 (rad_nonneg z)) _)
          _ = (rad z)⁻¹ := by rw [pow_succ', mul_assoc, ← mul_pow, inv_mul_cancel₀ (rad_pos hne).ne', one_pow, mul_one]
      have hprod : |∏ r : Fin t, (g r (a.1, a.2) - g r (a.1 - z.1, a.2 - z.2))| ≤
          (2 : ℝ) ^ t * (∏ r : Fin t, B r) * min 1 (rad z) ^ t := by
        rw [Finset.abs_prod]
        calc ∏ r : Fin t, |g r (a.1, a.2) - g r (a.1 - z.1, a.2 - z.2)|
            ≤ ∏ r : Fin t, (2 * B r * min 1 (rad z)) :=
              finset_prod_le_prod_of_nonneg Finset.univ (fun _ _ => abs_nonneg _) fun r _ =>
                abs_sub_le_global (hB r) (hg_cd r) (hg_bd r) a z
          _ = _ := by simp_rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      calc |ϱ.toFun (z.1 / d) * K1 t z| * |∏ r, _| * |w₀ (a.1 - z.1, a.2 - z.2)|
          ≤ |ϱ.toFun (z.1 / d) * K1 t z| * ((2 : ℝ) ^ t * (∏ r, B r) * min 1 (rad z) ^ t) * Mw :=
            mul_le_mul (mul_le_mul_of_nonneg_left hprod (abs_nonneg _)) (hw₀_val _) (abs_nonneg _) (by have := le_min zero_le_one (rad_nonneg z); positivity)
        _ = ((2 : ℝ) ^ t * (∏ r, B r) * Mw) * (|ϱ.toFun (z.1 / d) * K1 t z| * min 1 (rad z) ^ t) := by ring
        _ ≤ C_b * (rad z)⁻¹ :=
            mul_le_mul (by dsimp only [C_b]; nlinarith [Nat.cast_nonneg (α := ℝ) t, show (0 : ℝ) ≤ (2 : ℝ) ^ t * (∏ r, B r) * Mw by positivity])
              hK1_le (by have := le_min zero_le_one (rad_nonneg z); positivity) (by dsimp only [C_b]; positivity)
    · rw [indicator_of_notMem (show z ∉ Icc (-d) d ×ˢ Icc (-(2 * hi)) (2 * hi) from fun h => hz1 h.1)]
      have hge1 : 1 ≤ |z.1 / d| := by
        rw [abs_div, abs_of_pos hd_pos, one_le_div hd_pos]
        by_contra hlt'; push Not at hlt'; exact hz1 (abs_le.1 hlt'.le)
      rw [gevreyBump_zero_of_ge_one ϱ hge1]; simp
  have hF'_bound : ∀ᵐ z : ℝ × ℝ ∂(volume.restrict S), ∀ y ∈ Metric.ball a.2 1, ‖F' y z‖ ≤ bound z := by
    filter_upwards [hae0, ae_restrict_mem hS_meas] with z hne hzS y _
    dsimp only [F', bound, K1_d]
    rw [Real.norm_eq_abs, abs_mul]
    by_cases hz1 : z.1 ∈ Icc (-d) d
    · rw [indicator_of_mem (show z ∈ Icc (-d) d ×ˢ Icc (-(2 * hi)) (2 * hi) from ⟨hz1, hzS.2⟩)]
      have hK1_le : |ϱ.toFun (z.1 / d) * K1 t z| * min 1 (rad z) ^ t ≤ (rad z)⁻¹ := by
        rw [abs_mul, abs_of_nonneg (ϱ.range _).1]
        have h1 : ϱ.toFun (z.1 / d) * |K1 t z| ≤ (rad z)⁻¹ ^ (t + 1) :=
          (mul_le_mul (ϱ.range _).2 (abs_K1_le t hne) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
        calc _ ≤ (rad z)⁻¹ ^ (t + 1) * rad z ^ t :=
              mul_le_mul h1 (pow_le_pow_left₀ (le_min zero_le_one (rad_nonneg z)) (min_le_right _ _) t)
                (pow_nonneg (le_min zero_le_one (rad_nonneg z)) t) (pow_nonneg (inv_nonneg.2 (rad_nonneg z)) _)
          _ = (rad z)⁻¹ := by rw [pow_succ', mul_assoc, ← mul_pow, inv_mul_cancel₀ (rad_pos hne).ne', one_pow, mul_one]
      let p : ℝ × ℝ := (a.1, y)
      have hprod : |∏ r : Fin t, (g r p - g r (p - z))| ≤ (2 : ℝ) ^ t * (∏ r : Fin t, B r) * min 1 (rad z) ^ t := by
        rw [Finset.abs_prod]
        calc ∏ r : Fin t, |g r p - g r (p - z)|
            ≤ ∏ r : Fin t, (2 * B r * min 1 (rad z)) :=
              finset_prod_le_prod_of_nonneg Finset.univ (fun _ _ => abs_nonneg _) fun r _ =>
                abs_sub_le_global (hB r) (hg_cd r) (hg_bd r) p z
          _ = _ := by simp_rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have hsum : |∑ s : Fin t, (dxyAux 0 1 (g s) p - dxyAux 0 1 (g s) (p - z)) *
            ∏ r ∈ Finset.univ.erase s, (g r p - g r (p - z))| ≤
          (t : ℝ) * (2 : ℝ) ^ t * (∏ r : Fin t, B r) * min 1 (rad z) ^ t := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc ∑ s : Fin t, |(dxyAux 0 1 (g s) p - dxyAux 0 1 (g s) (p - z)) * ∏ r ∈ Finset.univ.erase s, (g r p - g r (p - z))|
            ≤ ∑ _s : Fin t, ((2 : ℝ) ^ t * (∏ r : Fin t, B r) * min 1 (rad z) ^ t) := by
              refine Finset.sum_le_sum fun s _ => ?_
              rw [abs_mul, Finset.abs_prod]
              calc |dxyAux 0 1 (g s) p - dxyAux 0 1 (g s) (p - z)| * ∏ r ∈ Finset.univ.erase s, |g r p - g r (p - z)|
                  ≤ (2 * B s * min 1 (rad z)) * ∏ r ∈ Finset.univ.erase s, (2 * B r * min 1 (rad z)) :=
                    mul_le_mul (abs_dxy01_sub_le_global (hB s) (hg_cd s) (hg_bd s) p z)
                      (finset_prod_le_prod_of_nonneg _ (fun _ _ => abs_nonneg _) fun r _ =>
                        abs_sub_le_global (hB r) (hg_cd r) (hg_bd r) p z)
                      (Finset.prod_nonneg fun _ _ => abs_nonneg _) (by have := hB s; have := le_min zero_le_one (rad_nonneg z); positivity)
                _ = ∏ r : Fin t, (2 * B r * min 1 (rad z)) := Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s)
                _ = _ := by simp_rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          _ = _ := by simp [Finset.sum_const, Fintype.card_fin]; ring
      have hmn : 0 ≤ min 1 (rad z) ^ t := pow_nonneg (le_min zero_le_one (rad_nonneg z)) t
      have hmul1 : |(∑ s : Fin t, (dxyAux 0 1 (g s) p - dxyAux 0 1 (g s) (p - z)) *
            ∏ r ∈ Finset.univ.erase s, (g r p - g r (p - z))) * w₀ (p - z)| ≤
          (t : ℝ) * (2 : ℝ) ^ t * (∏ r : Fin t, B r) * min 1 (rad z) ^ t * Mw := by
        rw [abs_mul]; exact mul_le_mul hsum (hw₀_val _) (abs_nonneg _) (by positivity)
      have hmul2 : |(∏ r : Fin t, (g r p - g r (p - z))) * dxyAux 0 1 w₀ (p - z)| ≤
          (2 : ℝ) ^ t * (∏ r : Fin t, B r) * min 1 (rad z) ^ t * Mw := by
        rw [abs_mul]; exact mul_le_mul hprod (hw₀_dy _) (abs_nonneg _) (by positivity)
      have hinner := (abs_add_le _ _).trans (add_le_add hmul1 hmul2)
      calc |ϱ.toFun (z.1 / d) * K1 t z| * _ ≤ |ϱ.toFun (z.1 / d) * K1 t z| * (C_b * min 1 (rad z) ^ t) :=
            mul_le_mul_of_nonneg_left (hinner.trans_eq (by dsimp only [C_b]; ring)) (abs_nonneg _)
        _ = C_b * (|ϱ.toFun (z.1 / d) * K1 t z| * min 1 (rad z) ^ t) := by ring
        _ ≤ C_b * (rad z)⁻¹ := mul_le_mul_of_nonneg_left hK1_le (by dsimp only [C_b]; positivity)
    · rw [indicator_of_notMem (show z ∉ Icc (-d) d ×ˢ Icc (-(2 * hi)) (2 * hi) from fun h => hz1 h.1)]
      have hge1 : 1 ≤ |z.1 / d| := by
        rw [abs_div, abs_of_pos hd_pos, one_le_div hd_pos]
        by_contra hlt'; push Not at hlt'; exact hz1 (abs_le.1 hlt'.le)
      rw [gevreyBump_zero_of_ge_one ϱ hge1]; simp
  have hF_deriv : ∀ᵐ z : ℝ × ℝ ∂(volume.restrict S), ∀ y ∈ Metric.ball a.2 1,
      HasDerivAt (fun s => F s z) (F' y z) y := by
    refine Eventually.of_forall fun z y _ => ?_
    have hprod_hd : HasDerivAt (fun s : ℝ => ∏ r : Fin t, (g r (a.1, s) - g r (a.1 - z.1, s - z.2)))
        (∑ s' : Fin t, (dxyAux 0 1 (g s') (a.1, y) - dxyAux 0 1 (g s') (a.1 - z.1, y - z.2)) *
          ∏ r ∈ Finset.univ.erase s', (g r (a.1, y) - g r (a.1 - z.1, y - z.2))) y := by
      refine hasDerivAt_finset_prod_aux Finset.univ fun r _ => ?_
      have h1 := hasDerivAt_snd_of_contDiff ((hg_cd r).of_le (by norm_num)) (a.1, y)
      have h2 : HasDerivAt (fun s : ℝ => g r (a.1 - z.1, s - z.2)) (dxyAux 0 1 (g r) (a.1 - z.1, y - z.2)) y := by
        simpa [Function.comp_def] using
          (hasDerivAt_snd_of_contDiff ((hg_cd r).of_le (by norm_num)) (a.1 - z.1, y - z.2)).comp y
            ((hasDerivAt_id y).sub_const z.2)
      exact h1.sub h2
    have hw_hd : HasDerivAt (fun s : ℝ => w₀ (a.1 - z.1, s - z.2)) (dxyAux 0 1 w₀ (a.1 - z.1, y - z.2)) y := by
      simpa [Function.comp_def] using
        (hasDerivAt_snd_of_contDiff (hw₀_cd.of_le (by simp)) (a.1 - z.1, y - z.2)).comp y
          ((hasDerivAt_id y).sub_const z.2)
    exact ((hprod_hd.mul hw_hd).const_mul (K1_d z)).congr_of_eventuallyEq
      (Eventually.of_forall fun s => by dsimp only [F, Pi.mul_apply]; ring) |>.congr_deriv (by dsimp only [F', Pi.mul_apply])
  have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds a.2 zero_lt_one)
    (Eventually.of_forall fun y => (hF_meas y).aestronglyMeasurable.restrict)
    hF_int (hF'_meas a.2).aestronglyMeasurable.restrict hF'_bound hbound_int hF_deriv).2
  -- Rewrite `∫ z in S, F' a.2 z` as `(∑ s, multilinKern (update g s (dxyAux 0 1 (g s))) w a) + multilinKern g (dxyAux 0 1 w) a`!
  have hsplit : ∫ z in S, F' a.2 z =
      (∑ s : Fin t, multilinKern ϱ d lo hi (Function.update g s (dxyAux 0 1 (g s))) w a) +
      multilinKern ϱ d lo hi g (dxyAux 0 1 w) a := by
    let term_s : Fin t → ℝ × ℝ → ℝ := fun s z =>
      K1_d z * (∏ r : Fin t, (Function.update g s (dxyAux 0 1 (g s)) r a -
        Function.update g s (dxyAux 0 1 (g s)) r (a - z))) * w₀ (a - z)
    let term_w : ℝ × ℝ → ℝ := fun z =>
      K1_d z * (∏ r : Fin t, (g r a - g r (a - z))) * Set.indicator ((univ : Set ℝ) ×ˢ E) (dxyAux 0 1 w) (a - z)
    have hpt_eq : ∀ z : ℝ × ℝ, F' a.2 z = (∑ s : Fin t, term_s s z) + term_w z := fun z => by
      dsimp only [F', term_s, term_w]
      rw [← hw₀_dxy 0 1 (a - z), Prod.sub_def]
      rw [mul_add, Finset.sum_mul, Finset.mul_sum]
      refine congrArg₂ (· + ·) ?_ (by ring)
      refine Finset.sum_congr rfl fun s _ => ?_
      have hupd : ∏ r : Fin t, (Function.update g s (dxyAux 0 1 (g s)) r a -
            Function.update g s (dxyAux 0 1 (g s)) r (a.1 - z.1, a.2 - z.2)) =
          (dxyAux 0 1 (g s) a - dxyAux 0 1 (g s) (a.1 - z.1, a.2 - z.2)) *
            ∏ r ∈ Finset.univ.erase s, (g r a - g r (a.1 - z.1, a.2 - z.2)) := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s), Function.update_self]
        congr 1
        refine Finset.prod_congr rfl fun r hr => ?_
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hr)]
      rw [hupd]; ring
    have hts_int : ∀ s : Fin t, IntegrableOn (term_s s) S volume := fun s => by
      have hm : Measurable (term_s s) :=
        (hK1_m.mul (Finset.measurable_prod _ fun r _ => by
          by_cases hrs : r = s
          · subst hrs; simp only [Function.update_self]
            exact measurable_const.sub ((dxyAux_contDiff (i := 0) (j := 1) (m := 2) (by norm_num) (hg_cd r)).continuous.measurable.comp
              (measurable_const.sub measurable_id))
          · simp only [Function.update_of_ne hrs]
            exact measurable_const.sub ((hg_cd r).continuous.measurable.comp (measurable_const.sub measurable_id)))).mul
          (hw₀_cd.continuous.measurable.comp (measurable_const.sub measurable_id))
      refine hbound_int.mono' hm.aestronglyMeasurable.restrict ?_
      filter_upwards [hae0, ae_restrict_mem hS_meas] with z hne hzS
      dsimp only [term_s, bound, K1_d]
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      by_cases hz1 : z.1 ∈ Icc (-d) d
      · rw [indicator_of_mem (show z ∈ Icc (-d) d ×ˢ Icc (-(2 * hi)) (2 * hi) from ⟨hz1, hzS.2⟩)]
        have hK1_le : |ϱ.toFun (z.1 / d) * K1 t z| * min 1 (rad z) ^ t ≤ (rad z)⁻¹ := by
          rw [abs_mul, abs_of_nonneg (ϱ.range _).1]
          have h1 : ϱ.toFun (z.1 / d) * |K1 t z| ≤ (rad z)⁻¹ ^ (t + 1) :=
            (mul_le_mul (ϱ.range _).2 (abs_K1_le t hne) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
          calc _ ≤ (rad z)⁻¹ ^ (t + 1) * rad z ^ t :=
                mul_le_mul h1 (pow_le_pow_left₀ (le_min zero_le_one (rad_nonneg z)) (min_le_right _ _) t)
                  (pow_nonneg (le_min zero_le_one (rad_nonneg z)) t) (pow_nonneg (inv_nonneg.2 (rad_nonneg z)) _)
            _ = (rad z)⁻¹ := by rw [pow_succ', mul_assoc, ← mul_pow, inv_mul_cancel₀ (rad_pos hne).ne', one_pow, mul_one]
        have hprod : |∏ r : Fin t, (Function.update g s (dxyAux 0 1 (g s)) r a -
              Function.update g s (dxyAux 0 1 (g s)) r (a - z))| ≤
            (2 : ℝ) ^ t * (∏ r : Fin t, B r) * min 1 (rad z) ^ t := by
          rw [Finset.abs_prod]
          calc ∏ r : Fin t, |Function.update g s (dxyAux 0 1 (g s)) r a - Function.update g s (dxyAux 0 1 (g s)) r (a - z)|
              ≤ ∏ r : Fin t, (2 * B r * min 1 (rad z)) :=
                finset_prod_le_prod_of_nonneg Finset.univ (fun _ _ => abs_nonneg _) fun r _ => by
                  by_cases hrs : r = s
                  · subst hrs; simp only [Function.update_self]; exact abs_dxy01_sub_le_global (hB r) (hg_cd r) (hg_bd r) a z
                  · simp only [Function.update_of_ne hrs]; exact abs_sub_le_global (hB r) (hg_cd r) (hg_bd r) a z
            _ = _ := by simp_rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        calc |ϱ.toFun (z.1 / d) * K1 t z| * |∏ r, _| * |w₀ (a - z)|
            ≤ |ϱ.toFun (z.1 / d) * K1 t z| * ((2 : ℝ) ^ t * (∏ r, B r) * min 1 (rad z) ^ t) * Mw :=
              mul_le_mul (mul_le_mul_of_nonneg_left hprod (abs_nonneg _)) (hw₀_val _) (abs_nonneg _) (by have := le_min zero_le_one (rad_nonneg z); positivity)
          _ = ((2 : ℝ) ^ t * (∏ r, B r) * Mw) * (|ϱ.toFun (z.1 / d) * K1 t z| * min 1 (rad z) ^ t) := by ring
          _ ≤ C_b * (rad z)⁻¹ :=
              mul_le_mul (by dsimp only [C_b]; nlinarith [Nat.cast_nonneg (α := ℝ) t, show (0 : ℝ) ≤ (2 : ℝ) ^ t * (∏ r, B r) * Mw by positivity])
                hK1_le (by have := le_min zero_le_one (rad_nonneg z); positivity) (by dsimp only [C_b]; positivity)
      · rw [indicator_of_notMem (show z ∉ Icc (-d) d ×ˢ Icc (-(2 * hi)) (2 * hi) from fun h => hz1 h.1)]
        have hge1 : 1 ≤ |z.1 / d| := by
          rw [abs_div, abs_of_pos hd_pos, one_le_div hd_pos]
          by_contra hlt'; push Not at hlt'; exact hz1 (abs_le.1 hlt'.le)
        rw [gevreyBump_zero_of_ge_one ϱ hge1]; simp
    have htw_int : IntegrableOn term_w S volume := by
      have hm : Measurable term_w :=
        (hK1_m.mul (Finset.measurable_prod _ fun r _ =>
          measurable_const.sub ((hg_cd r).continuous.measurable.comp (measurable_const.sub measurable_id)))).mul
          (((dxyAux_contDiff (m := 1) le_rfl (hw.1.of_le (by simp))).continuous.measurable.indicator
            (MeasurableSet.univ.prod hE_meas)).comp (measurable_const.sub measurable_id))
      refine hbound_int.mono' hm.aestronglyMeasurable.restrict ?_
      filter_upwards [hae0, ae_restrict_mem hS_meas] with z hne hzS
      dsimp only [term_w, bound, K1_d]
      rw [← hw₀_dxy 0 1 (a - z), Real.norm_eq_abs, abs_mul, abs_mul]
      by_cases hz1 : z.1 ∈ Icc (-d) d
      · rw [indicator_of_mem (show z ∈ Icc (-d) d ×ˢ Icc (-(2 * hi)) (2 * hi) from ⟨hz1, hzS.2⟩)]
        have hK1_le : |ϱ.toFun (z.1 / d) * K1 t z| * min 1 (rad z) ^ t ≤ (rad z)⁻¹ := by
          rw [abs_mul, abs_of_nonneg (ϱ.range _).1]
          have h1 : ϱ.toFun (z.1 / d) * |K1 t z| ≤ (rad z)⁻¹ ^ (t + 1) :=
            (mul_le_mul (ϱ.range _).2 (abs_K1_le t hne) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
          calc _ ≤ (rad z)⁻¹ ^ (t + 1) * rad z ^ t :=
                mul_le_mul h1 (pow_le_pow_left₀ (le_min zero_le_one (rad_nonneg z)) (min_le_right _ _) t)
                  (pow_nonneg (le_min zero_le_one (rad_nonneg z)) t) (pow_nonneg (inv_nonneg.2 (rad_nonneg z)) _)
            _ = (rad z)⁻¹ := by rw [pow_succ', mul_assoc, ← mul_pow, inv_mul_cancel₀ (rad_pos hne).ne', one_pow, mul_one]
        have hprod : |∏ r : Fin t, (g r a - g r (a - z))| ≤ (2 : ℝ) ^ t * (∏ r : Fin t, B r) * min 1 (rad z) ^ t := by
          rw [Finset.abs_prod]
          calc ∏ r : Fin t, |g r a - g r (a - z)|
              ≤ ∏ r : Fin t, (2 * B r * min 1 (rad z)) :=
                finset_prod_le_prod_of_nonneg Finset.univ (fun _ _ => abs_nonneg _) fun r _ =>
                  abs_sub_le_global (hB r) (hg_cd r) (hg_bd r) a z
            _ = _ := by simp_rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        calc |ϱ.toFun (z.1 / d) * K1 t z| * |∏ r, _| * |dxyAux 0 1 w₀ (a - z)|
            ≤ |ϱ.toFun (z.1 / d) * K1 t z| * ((2 : ℝ) ^ t * (∏ r, B r) * min 1 (rad z) ^ t) * Mw :=
              mul_le_mul (mul_le_mul_of_nonneg_left hprod (abs_nonneg _)) (hw₀_dy _) (abs_nonneg _) (by have := le_min zero_le_one (rad_nonneg z); positivity)
          _ = ((2 : ℝ) ^ t * (∏ r, B r) * Mw) * (|ϱ.toFun (z.1 / d) * K1 t z| * min 1 (rad z) ^ t) := by ring
          _ ≤ C_b * (rad z)⁻¹ :=
              mul_le_mul (by dsimp only [C_b]; nlinarith [Nat.cast_nonneg (α := ℝ) t, show (0 : ℝ) ≤ (2 : ℝ) ^ t * (∏ r, B r) * Mw by positivity])
                hK1_le (by have := le_min zero_le_one (rad_nonneg z); positivity) (by dsimp only [C_b]; positivity)
      · rw [indicator_of_notMem (show z ∉ Icc (-d) d ×ˢ Icc (-(2 * hi)) (2 * hi) from fun h => hz1 h.1)]
        have hge1 : 1 ≤ |z.1 / d| := by
          rw [abs_div, abs_of_pos hd_pos, one_le_div hd_pos]
          by_contra hlt'; push Not at hlt'; exact hz1 (abs_le.1 hlt'.le)
        rw [gevreyBump_zero_of_ge_one ϱ hge1]; simp
    simp_rw [hpt_eq]
    rw [MeasureTheory.integral_add (integrable_finset_sum_aux Finset.univ fun s _ => hts_int s) htw_int,
      MeasureTheory.integral_finsetSum Finset.univ fun s _ => hts_int s]
    rfl
  rw [hsplit] at hmain
  exact hmain.congr_of_eventuallyEq (Eventually.of_forall fun y => by
    dsimp only [multilinKern, F, K1_d, w₀, E, S]; rfl)

/-- `hasDerivAt_multilinKern_direct` rewritten as a sum of `multilinKern`s! -/
private lemma hasDerivAt_multilinKern_sum (ϱ : GevreyBump) {lo hi d : ℝ}
    (hlo : 0 < lo) (hlt : lo < hi) (hd : 4 * (hi + 1) ≤ d)
    {t : ℕ} {g : Fin t → ℝ × ℝ → ℝ} {B : Fin t → ℝ}
    (hB : ∀ r, 0 ≤ B r) (hg_cd : ∀ r, ContDiff ℝ (2 : ℕ) (g r))
    (hg_bd : ∀ r, ∀ l ≤ 2, ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ l (g r) q‖ ≤ B r)
    {w : ℝ × ℝ → ℝ} {Mw : ℝ} (hMw : 0 ≤ Mw)
    (hw_cd : ContDiff ℝ (1 : ℕ) w)
    (hw_bd : ∀ q : ℝ × ℝ, |w q| ≤ Mw ∧ |dxyAux 1 0 w q| ≤ Mw) (a : ℝ × ℝ) :
    HasDerivAt (fun x : ℝ => multilinKern ϱ d lo hi g w (x, a.2))
      ((∑ s : Fin t, multilinKern ϱ d lo hi (Function.update g s (dxyAux 1 0 (g s))) w a) +
       multilinKern ϱ d lo hi g (dxyAux 1 0 w) a) a.1 := by
  have hhi_pos : 0 < hi := hlo.trans hlt
  have hd_pos : 0 < d := by linarith
  let E : Set ℝ := cylE lo hi
  have hE_meas : MeasurableSet E := measurableSet_Icc.union measurableSet_Icc
  let S : Set (ℝ × ℝ) := (univ : Set ℝ) ×ˢ Icc (-(2 * hi)) (2 * hi)
  have hS_meas : MeasurableSet S := MeasurableSet.univ.prod measurableSet_Icc
  let K1_d : ℝ × ℝ → ℝ := fun z => ϱ.toFun (z.1 / d) * K1 t z
  have hhd := hasDerivAt_multilinKern_direct ϱ hlo hlt hd hB hg_cd hg_bd hMw hw_cd hw_bd a
  have hB_prod_nn : 0 ≤ ∏ r : Fin t, B r := Finset.prod_nonneg fun r _ => hB r
  let C_b : ℝ := ((t : ℝ) + 1) * (2 : ℝ) ^ t * (∏ r : Fin t, B r) * Mw
  let bound : ℝ × ℝ → ℝ := Set.indicator (Icc (-d) d ×ˢ Icc (-(2 * hi)) (2 * hi)) (fun z => C_b * (rad z)⁻¹)
  have hrad_m : Measurable rad :=
    Real.continuous_sqrt.measurable.comp ((measurable_fst.pow_const 2).add (measurable_snd.pow_const 2))
  have hK1_m : Measurable K1_d := by
    have hunit_m : Measurable unitDir := by
      unfold unitDir
      exact ((Complex.continuous_ofReal.comp continuous_snd.neg).add
        (continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst))).measurable.div
        (Complex.continuous_ofReal.measurable.comp hrad_m)
    have hL_m : Measurable (Lpoly t) := by
      unfold Lpoly; refine Finset.measurable_sum _ fun j _ => measurable_const.mul ?_
      exact Complex.continuous_re.measurable.comp
        ((hunit_m.pow_const j).mul ((Complex.continuous_conj.measurable.comp hunit_m).pow_const (t - j)))
    exact (ϱ.smooth.continuous.measurable.comp (measurable_fst.div_const d)).mul ((hrad_m.inv.pow_const (t + 1)).mul hL_m)
  have hae0 : ∀ᵐ z : ℝ × ℝ ∂(volume.restrict S), z ≠ (0, 0) :=
    ae_restrict_of_ae (mem_ae_iff.2 (by simp [Set.compl_ofPred, measure_singleton]))
  have hbound_int : IntegrableOn bound S volume :=
    ((integrable_indicator_iff (measurableSet_Icc.prod measurableSet_Icc)).2
      ((integrable_inv_rad_compact_strip hd_pos hhi_pos).const_mul C_b)).integrableOn
  let term_s : Fin t → ℝ × ℝ → ℝ := fun s z =>
    K1_d z * (∏ r : Fin t, (Function.update g s (dxyAux 1 0 (g s)) r a -
      Function.update g s (dxyAux 1 0 (g s)) r (a - z))) * Set.indicator ((univ : Set ℝ) ×ˢ E) w (a - z)
  let term_w : ℝ × ℝ → ℝ := fun z =>
    K1_d z * (∏ r : Fin t, (g r a - g r (a - z))) * Set.indicator ((univ : Set ℝ) ×ˢ E) (dxyAux 1 0 w) (a - z)
  have hts_int : ∀ s : Fin t, IntegrableOn (term_s s) S volume := fun s => by
    have hm : Measurable (term_s s) :=
      (hK1_m.mul (Finset.measurable_prod _ fun r _ => by
        by_cases hrs : r = s
        · subst hrs; simp only [Function.update_self]
          exact measurable_const.sub ((dxyAux_contDiff (i := 1) (j := 0) (m := 2) (by norm_num) (hg_cd r)).continuous.measurable.comp
            (measurable_const.sub measurable_id))
        · simp only [Function.update_of_ne hrs]
          exact measurable_const.sub ((hg_cd r).continuous.measurable.comp (measurable_const.sub measurable_id)))).mul
        ((hw_cd.continuous.measurable.indicator (MeasurableSet.univ.prod hE_meas)).comp (measurable_const.sub measurable_id))
    refine hbound_int.mono' hm.aestronglyMeasurable.restrict ?_
    filter_upwards [hae0, ae_restrict_mem hS_meas] with z hne hzS
    dsimp only [term_s, bound, K1_d]
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    by_cases hz1 : z.1 ∈ Icc (-d) d
    · rw [indicator_of_mem (show z ∈ Icc (-d) d ×ˢ Icc (-(2 * hi)) (2 * hi) from ⟨hz1, hzS.2⟩)]
      have hK1_le : |ϱ.toFun (z.1 / d) * K1 t z| * min 1 (rad z) ^ t ≤ (rad z)⁻¹ := by
        rw [abs_mul, abs_of_nonneg (ϱ.range _).1]
        have h1 : ϱ.toFun (z.1 / d) * |K1 t z| ≤ (rad z)⁻¹ ^ (t + 1) :=
          (mul_le_mul (ϱ.range _).2 (abs_K1_le t hne) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
        calc _ ≤ (rad z)⁻¹ ^ (t + 1) * rad z ^ t :=
              mul_le_mul h1 (pow_le_pow_left₀ (le_min zero_le_one (rad_nonneg z)) (min_le_right _ _) t)
                (pow_nonneg (le_min zero_le_one (rad_nonneg z)) t) (pow_nonneg (inv_nonneg.2 (rad_nonneg z)) _)
          _ = (rad z)⁻¹ := by rw [pow_succ', mul_assoc, ← mul_pow, inv_mul_cancel₀ (rad_pos hne).ne', one_pow, mul_one]
      have hprod : |∏ r : Fin t, (Function.update g s (dxyAux 1 0 (g s)) r a -
            Function.update g s (dxyAux 1 0 (g s)) r (a - z))| ≤
          (2 : ℝ) ^ t * (∏ r : Fin t, B r) * min 1 (rad z) ^ t := by
        rw [Finset.abs_prod]
        calc ∏ r : Fin t, |Function.update g s (dxyAux 1 0 (g s)) r a - Function.update g s (dxyAux 1 0 (g s)) r (a - z)|
            ≤ ∏ r : Fin t, (2 * B r * min 1 (rad z)) :=
              finset_prod_le_prod_of_nonneg Finset.univ (fun _ _ => abs_nonneg _) fun r _ => by
                by_cases hrs : r = s
                · subst hrs; simp only [Function.update_self]; exact abs_dxy10_sub_le_global (hB r) (hg_cd r) (hg_bd r) a z
                · simp only [Function.update_of_ne hrs]; exact abs_sub_le_global (hB r) (hg_cd r) (hg_bd r) a z
          _ = _ := by simp_rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have hw1 : |Set.indicator ((univ : Set ℝ) ×ˢ E) w (a - z)| ≤ Mw := by
        by_cases hm' : a - z ∈ (univ : Set ℝ) ×ˢ E
        · rw [indicator_of_mem hm']; exact (hw_bd _).1
        · rw [indicator_of_notMem hm', abs_zero]; exact hMw
      calc |ϱ.toFun (z.1 / d) * K1 t z| * |∏ r, _| * |Set.indicator ((univ : Set ℝ) ×ˢ E) w (a - z)|
          ≤ |ϱ.toFun (z.1 / d) * K1 t z| * ((2 : ℝ) ^ t * (∏ r, B r) * min 1 (rad z) ^ t) * Mw :=
            mul_le_mul (mul_le_mul_of_nonneg_left hprod (abs_nonneg _)) hw1 (abs_nonneg _) (by have := le_min zero_le_one (rad_nonneg z); positivity)
        _ = ((2 : ℝ) ^ t * (∏ r, B r) * Mw) * (|ϱ.toFun (z.1 / d) * K1 t z| * min 1 (rad z) ^ t) := by ring
        _ ≤ C_b * (rad z)⁻¹ :=
            mul_le_mul (by dsimp only [C_b]; nlinarith [Nat.cast_nonneg (α := ℝ) t, show (0 : ℝ) ≤ (2 : ℝ) ^ t * (∏ r, B r) * Mw by positivity])
              hK1_le (by have := le_min zero_le_one (rad_nonneg z); positivity) (by dsimp only [C_b]; positivity)
    · rw [indicator_of_notMem (show z ∉ Icc (-d) d ×ˢ Icc (-(2 * hi)) (2 * hi) from fun h => hz1 h.1)]
      have hge1 : 1 ≤ |z.1 / d| := by
        rw [abs_div, abs_of_pos hd_pos, one_le_div hd_pos]
        by_contra hlt'; push Not at hlt'; exact hz1 (abs_le.1 hlt'.le)
      rw [gevreyBump_zero_of_ge_one ϱ hge1]; simp
  have htw_int : IntegrableOn term_w S volume := by
    have hm : Measurable term_w :=
      (hK1_m.mul (Finset.measurable_prod _ fun r _ =>
        measurable_const.sub ((hg_cd r).continuous.measurable.comp (measurable_const.sub measurable_id)))).mul
        (((dxyAux_contDiff (m := 1) le_rfl hw_cd).continuous.measurable.indicator
          (MeasurableSet.univ.prod hE_meas)).comp (measurable_const.sub measurable_id))
    refine hbound_int.mono' hm.aestronglyMeasurable.restrict ?_
    filter_upwards [hae0, ae_restrict_mem hS_meas] with z hne hzS
    dsimp only [term_w, bound, K1_d]
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    by_cases hz1 : z.1 ∈ Icc (-d) d
    · rw [indicator_of_mem (show z ∈ Icc (-d) d ×ˢ Icc (-(2 * hi)) (2 * hi) from ⟨hz1, hzS.2⟩)]
      have hK1_le : |ϱ.toFun (z.1 / d) * K1 t z| * min 1 (rad z) ^ t ≤ (rad z)⁻¹ := by
        rw [abs_mul, abs_of_nonneg (ϱ.range _).1]
        have h1 : ϱ.toFun (z.1 / d) * |K1 t z| ≤ (rad z)⁻¹ ^ (t + 1) :=
          (mul_le_mul (ϱ.range _).2 (abs_K1_le t hne) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
        calc _ ≤ (rad z)⁻¹ ^ (t + 1) * rad z ^ t :=
              mul_le_mul h1 (pow_le_pow_left₀ (le_min zero_le_one (rad_nonneg z)) (min_le_right _ _) t)
                (pow_nonneg (le_min zero_le_one (rad_nonneg z)) t) (pow_nonneg (inv_nonneg.2 (rad_nonneg z)) _)
          _ = (rad z)⁻¹ := by rw [pow_succ', mul_assoc, ← mul_pow, inv_mul_cancel₀ (rad_pos hne).ne', one_pow, mul_one]
      have hprod : |∏ r : Fin t, (g r a - g r (a - z))| ≤ (2 : ℝ) ^ t * (∏ r : Fin t, B r) * min 1 (rad z) ^ t := by
        rw [Finset.abs_prod]
        calc ∏ r : Fin t, |g r a - g r (a - z)|
            ≤ ∏ r : Fin t, (2 * B r * min 1 (rad z)) :=
              finset_prod_le_prod_of_nonneg Finset.univ (fun _ _ => abs_nonneg _) fun r _ =>
                abs_sub_le_global (hB r) (hg_cd r) (hg_bd r) a z
          _ = _ := by simp_rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have hw2 : |Set.indicator ((univ : Set ℝ) ×ˢ E) (dxyAux 1 0 w) (a - z)| ≤ Mw := by
        by_cases hm' : a - z ∈ (univ : Set ℝ) ×ˢ E
        · rw [indicator_of_mem hm']; exact (hw_bd _).2
        · rw [indicator_of_notMem hm', abs_zero]; exact hMw
      calc |ϱ.toFun (z.1 / d) * K1 t z| * |∏ r, _| * |Set.indicator ((univ : Set ℝ) ×ˢ E) (dxyAux 1 0 w) (a - z)|
          ≤ |ϱ.toFun (z.1 / d) * K1 t z| * ((2 : ℝ) ^ t * (∏ r, B r) * min 1 (rad z) ^ t) * Mw :=
            mul_le_mul (mul_le_mul_of_nonneg_left hprod (abs_nonneg _)) hw2 (abs_nonneg _) (by have := le_min zero_le_one (rad_nonneg z); positivity)
        _ = ((2 : ℝ) ^ t * (∏ r, B r) * Mw) * (|ϱ.toFun (z.1 / d) * K1 t z| * min 1 (rad z) ^ t) := by ring
        _ ≤ C_b * (rad z)⁻¹ :=
            mul_le_mul (by dsimp only [C_b]; nlinarith [Nat.cast_nonneg (α := ℝ) t, show (0 : ℝ) ≤ (2 : ℝ) ^ t * (∏ r, B r) * Mw by positivity])
              hK1_le (by have := le_min zero_le_one (rad_nonneg z); positivity) (by dsimp only [C_b]; positivity)
    · rw [indicator_of_notMem (show z ∉ Icc (-d) d ×ˢ Icc (-(2 * hi)) (2 * hi) from fun h => hz1 h.1)]
      have hge1 : 1 ≤ |z.1 / d| := by
        rw [abs_div, abs_of_pos hd_pos, one_le_div hd_pos]
        by_contra hlt'; push Not at hlt'; exact hz1 (abs_le.1 hlt'.le)
      rw [gevreyBump_zero_of_ge_one ϱ hge1]; simp
  refine hhd.congr_deriv ?_
  have hpt : ∀ z : ℝ × ℝ,
      (ϱ.toFun (z.1 / d) * K1 t z) *
        ((∑ s : Fin t, (dxyAux 1 0 (g s) a - dxyAux 1 0 (g s) (a - z)) *
            ∏ r ∈ Finset.univ.erase s, (g r a - g r (a - z))) * Set.indicator ((univ : Set ℝ) ×ˢ E) w (a - z) +
         (∏ r : Fin t, (g r a - g r (a - z))) * Set.indicator ((univ : Set ℝ) ×ˢ E) (dxyAux 1 0 w) (a - z)) =
      (∑ s : Fin t, term_s s z) + term_w z := fun z => by
    dsimp only [term_s, term_w, K1_d]
    rw [mul_add, Finset.sum_mul, Finset.mul_sum]
    refine congrArg₂ (· + ·) ?_ (by ring)
    refine Finset.sum_congr rfl fun s _ => ?_
    have hupd : ∏ r : Fin t, (Function.update g s (dxyAux 1 0 (g s)) r a -
          Function.update g s (dxyAux 1 0 (g s)) r (a - z)) =
        (dxyAux 1 0 (g s) a - dxyAux 1 0 (g s) (a - z)) *
          ∏ r ∈ Finset.univ.erase s, (g r a - g r (a - z)) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s), Function.update_self]
      congr 1; refine Finset.prod_congr rfl fun r hr => ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hr)]
    rw [hupd]; ring
  have hpt_int : ∫ z in S,
      (ϱ.toFun (z.1 / d) * K1 t z) *
        ((∑ s : Fin t, (dxyAux 1 0 (g s) a - dxyAux 1 0 (g s) (a - z)) *
            ∏ r ∈ Finset.univ.erase s, (g r a - g r (a - z))) * Set.indicator ((univ : Set ℝ) ×ˢ E) w (a - z) +
         (∏ r : Fin t, (g r a - g r (a - z))) * Set.indicator ((univ : Set ℝ) ×ˢ E) (dxyAux 1 0 w) (a - z)) =
      ∫ z in S, ((∑ s : Fin t, term_s s z) + term_w z) :=
    integral_congr_ae (Eventually.of_forall hpt)
  rw [hpt_int, MeasureTheory.integral_add (integrable_finset_sum_aux Finset.univ fun s _ => hts_int s) htw_int,
    MeasureTheory.integral_finsetSum Finset.univ fun s _ => hts_int s]
  rfl

/-- `P`-periodicity of `multilinKern`. -/
private lemma multilinKern_perX (ϱ : GevreyBump) (d lo hi P : ℝ) {t : ℕ}
    {g : Fin t → ℝ × ℝ → ℝ} {w : ℝ × ℝ → ℝ}
    (hg_per : ∀ r q, g r (q.1 + P, q.2) = g r q)
    (hw_per : ∀ x y, w (x + P, y) = w (x, y)) (a : ℝ × ℝ) :
    multilinKern ϱ d lo hi g w (a.1 + P, a.2) = multilinKern ϱ d lo hi g w a := by
  unfold multilinKern
  refine setIntegral_congr_fun (MeasurableSet.univ.prod measurableSet_Icc) fun z _ => ?_
  have hsub : (a.1 + P, a.2) - z = ((a - z).1 + P, (a - z).2) := by ext <;> simp; ring
  have hprod : ∏ r : Fin t, (g r (a.1 + P, a.2) - g r ((a.1 + P, a.2) - z)) =
      ∏ r : Fin t, (g r a - g r (a - z)) :=
    Finset.prod_congr rfl fun r _ => by rw [hsub, hg_per r a, hg_per r (a - z)]
  have hind : Set.indicator ((univ : Set ℝ) ×ˢ cylE lo hi) w ((a.1 + P, a.2) - z) =
      Set.indicator ((univ : Set ℝ) ×ˢ cylE lo hi) w (a - z) := by
    rw [hsub]
    by_cases hy : (a - z).2 ∈ cylE lo hi
    · rw [indicator_of_mem (show ((a - z).1 + P, (a - z).2) ∈ (univ : Set ℝ) ×ˢ cylE lo hi from ⟨trivial, hy⟩),
          indicator_of_mem (show (a - z) ∈ (univ : Set ℝ) ×ˢ cylE lo hi from ⟨trivial, hy⟩), hw_per]
    · rw [indicator_of_notMem (show ((a - z).1 + P, (a - z).2) ∉ (univ : Set ℝ) ×ˢ cylE lo hi from fun h => hy h.2),
          indicator_of_notMem (show (a - z) ∉ (univ : Set ℝ) ×ˢ cylE lo hi from fun h => hy h.2)]
  rw [hprod, hind]

/-- Continuity of `x ↦ deriv_x (multilinKern g w) (x, y)` and uniform boundedness of `multilinKern`
and `deriv_x (multilinKern)` on `ℝ × ℝ`. -/
private lemma multilinKern_dx_continuous_x_and_bdd (ϱ : GevreyBump) {lo hi d : ℝ}
    (hlo : 0 < lo) (hlt : lo < hi) (hd : 4 * (hi + 1) ≤ d)
    {t : ℕ} {g : Fin t → ℝ × ℝ → ℝ} {B : Fin t → ℝ}
    (hB : ∀ r, 0 ≤ B r) (hg_cd : ∀ r, ContDiff ℝ (2 : ℕ) (g r))
    (hg_bd : ∀ r, ∀ l ≤ 2, ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ l (g r) q‖ ≤ B r)
    {w : ℝ × ℝ → ℝ} {Mw : ℝ} (hMw : 0 ≤ Mw)
    (hw_cd : ContDiff ℝ (1 : ℕ) w)
    (hw_bd : ∀ q : ℝ × ℝ, |w q| ≤ Mw ∧ |dxyAux 1 0 w q| ≤ Mw) :
    (∀ y : ℝ, Continuous (fun x : ℝ => deriv (fun s => multilinKern ϱ d lo hi g w (s, y)) x)) ∧
    (∃ M ≥ 0, ∀ a : ℝ × ℝ, |multilinKern ϱ d lo hi g w a| ≤ M ∧
      |deriv (fun s => multilinKern ϱ d lo hi g w (s, a.2)) a.1| ≤ M) := by
  have hhi_pos : 0 < hi := hlo.trans hlt
  have hd_pos : 0 < d := by linarith
  let E : Set ℝ := cylE lo hi
  have hE_meas : MeasurableSet E := measurableSet_Icc.union measurableSet_Icc
  let S : Set (ℝ × ℝ) := (univ : Set ℝ) ×ˢ Icc (-(2 * hi)) (2 * hi)
  have hS_meas : MeasurableSet S := MeasurableSet.univ.prod measurableSet_Icc
  let K1_d : ℝ × ℝ → ℝ := fun z => ϱ.toFun (z.1 / d) * K1 t z
  have hB_prod_nn : 0 ≤ ∏ r : Fin t, B r := Finset.prod_nonneg fun r _ => hB r
  let C_b : ℝ := ((t : ℝ) + 1) * (2 : ℝ) ^ t * (∏ r : Fin t, B r) * Mw
  let Bbox : Set (ℝ × ℝ) := Icc (-d) d ×ˢ Icc (-(2 * hi)) (2 * hi)
  let bound : ℝ × ℝ → ℝ := Set.indicator Bbox (fun z => C_b * (rad z)⁻¹)
  have hbound_int : IntegrableOn bound S volume :=
    ((integrable_indicator_iff (measurableSet_Icc.prod measurableSet_Icc)).2
      ((integrable_inv_rad_compact_strip hd_pos hhi_pos).const_mul C_b)).integrableOn
  have hae0 : ∀ᵐ z : ℝ × ℝ ∂(volume.restrict S), z ≠ (0, 0) :=
    ae_restrict_of_ae (mem_ae_iff.2 (by simp [Set.compl_ofPred, measure_singleton]))
  have hrad_m : Measurable rad :=
    Real.continuous_sqrt.measurable.comp ((measurable_fst.pow_const 2).add (measurable_snd.pow_const 2))
  have hK1_m : Measurable K1_d := by
    have hunit_m : Measurable unitDir := by
      unfold unitDir
      exact ((Complex.continuous_ofReal.comp continuous_snd.neg).add
        (continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst))).measurable.div
        (Complex.continuous_ofReal.measurable.comp hrad_m)
    have hL_m : Measurable (Lpoly t) := by
      unfold Lpoly; refine Finset.measurable_sum _ fun j _ => measurable_const.mul ?_
      exact Complex.continuous_re.measurable.comp
        ((hunit_m.pow_const j).mul ((Complex.continuous_conj.measurable.comp hunit_m).pow_const (t - j)))
    exact (ϱ.smooth.continuous.measurable.comp (measurable_fst.div_const d)).mul ((hrad_m.inv.pow_const (t + 1)).mul hL_m)
  -- Helper: pointwise bound of `F'(x, y; z)` by `bound z` for ALL `(x, y)`!
  have hF'_le : ∀ (a : ℝ × ℝ), ∀ᵐ z : ℝ × ℝ ∂(volume.restrict S),
      ‖K1_d z * ((∑ s : Fin t, (dxyAux 1 0 (g s) a - dxyAux 1 0 (g s) (a - z)) *
          ∏ r ∈ Finset.univ.erase s, (g r a - g r (a - z))) * Set.indicator ((univ : Set ℝ) ×ˢ E) w (a - z) +
         (∏ r : Fin t, (g r a - g r (a - z))) * Set.indicator ((univ : Set ℝ) ×ˢ E) (dxyAux 1 0 w) (a - z))‖ ≤
      bound z := fun a => by
    filter_upwards [hae0, ae_restrict_mem hS_meas] with z hne hzS
    dsimp only [bound, K1_d]
    rw [Real.norm_eq_abs, abs_mul]
    by_cases hz1 : z.1 ∈ Icc (-d) d
    · rw [indicator_of_mem (show z ∈ Bbox from ⟨hz1, hzS.2⟩)]
      have hK1_le : |ϱ.toFun (z.1 / d) * K1 t z| * min 1 (rad z) ^ t ≤ (rad z)⁻¹ := by
        rw [abs_mul, abs_of_nonneg (ϱ.range _).1]
        have h1 : ϱ.toFun (z.1 / d) * |K1 t z| ≤ (rad z)⁻¹ ^ (t + 1) :=
          (mul_le_mul (ϱ.range _).2 (abs_K1_le t hne) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
        calc _ ≤ (rad z)⁻¹ ^ (t + 1) * rad z ^ t :=
              mul_le_mul h1 (pow_le_pow_left₀ (le_min zero_le_one (rad_nonneg z)) (min_le_right _ _) t)
                (pow_nonneg (le_min zero_le_one (rad_nonneg z)) t) (pow_nonneg (inv_nonneg.2 (rad_nonneg z)) _)
          _ = (rad z)⁻¹ := by rw [pow_succ', mul_assoc, ← mul_pow, inv_mul_cancel₀ (rad_pos hne).ne', one_pow, mul_one]
      have hprod : |∏ r : Fin t, (g r a - g r (a - z))| ≤ (2 : ℝ) ^ t * (∏ r : Fin t, B r) * min 1 (rad z) ^ t := by
        rw [Finset.abs_prod]
        calc ∏ r : Fin t, |g r a - g r (a - z)|
            ≤ ∏ r : Fin t, (2 * B r * min 1 (rad z)) :=
              finset_prod_le_prod_of_nonneg Finset.univ (fun _ _ => abs_nonneg _) fun r _ =>
                abs_sub_le_global (hB r) (hg_cd r) (hg_bd r) a z
          _ = _ := by simp_rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have hsum : |∑ s : Fin t, (dxyAux 1 0 (g s) a - dxyAux 1 0 (g s) (a - z)) *
            ∏ r ∈ Finset.univ.erase s, (g r a - g r (a - z))| ≤
          (t : ℝ) * (2 : ℝ) ^ t * (∏ r : Fin t, B r) * min 1 (rad z) ^ t := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc ∑ s : Fin t, |(dxyAux 1 0 (g s) a - dxyAux 1 0 (g s) (a - z)) * ∏ r ∈ Finset.univ.erase s, (g r a - g r (a - z))|
            ≤ ∑ _s : Fin t, ((2 : ℝ) ^ t * (∏ r : Fin t, B r) * min 1 (rad z) ^ t) := by
              refine Finset.sum_le_sum fun s _ => ?_
              rw [abs_mul, Finset.abs_prod]
              calc _ ≤ (2 * B s * min 1 (rad z)) * ∏ r ∈ Finset.univ.erase s, (2 * B r * min 1 (rad z)) :=
                    mul_le_mul (abs_dxy10_sub_le_global (hB s) (hg_cd s) (hg_bd s) a z)
                      (finset_prod_le_prod_of_nonneg _ (fun _ _ => abs_nonneg _) fun r _ =>
                        abs_sub_le_global (hB r) (hg_cd r) (hg_bd r) a z)
                      (Finset.prod_nonneg fun _ _ => abs_nonneg _) (by have := hB s; have := le_min zero_le_one (rad_nonneg z); positivity)
                _ = ∏ r : Fin t, (2 * B r * min 1 (rad z)) := Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s)
                _ = _ := by simp_rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          _ = _ := by simp [Finset.sum_const, Fintype.card_fin]; ring
      have hw1 : |Set.indicator ((univ : Set ℝ) ×ˢ E) w (a - z)| ≤ Mw := by
        by_cases hm' : a - z ∈ (univ : Set ℝ) ×ˢ E
        · rw [indicator_of_mem hm']; exact (hw_bd _).1
        · rw [indicator_of_notMem hm', abs_zero]; exact hMw
      have hw2 : |Set.indicator ((univ : Set ℝ) ×ˢ E) (dxyAux 1 0 w) (a - z)| ≤ Mw := by
        by_cases hm' : a - z ∈ (univ : Set ℝ) ×ˢ E
        · rw [indicator_of_mem hm']; exact (hw_bd _).2
        · rw [indicator_of_notMem hm', abs_zero]; exact hMw
      have hmn : 0 ≤ min 1 (rad z) ^ t := pow_nonneg (le_min zero_le_one (rad_nonneg z)) t
      have hmul1 : |(∑ s : Fin t, (dxyAux 1 0 (g s) a - dxyAux 1 0 (g s) (a - z)) *
            ∏ r ∈ Finset.univ.erase s, (g r a - g r (a - z))) * Set.indicator ((univ : Set ℝ) ×ˢ E) w (a - z)| ≤
          (t : ℝ) * (2 : ℝ) ^ t * (∏ r : Fin t, B r) * min 1 (rad z) ^ t * Mw := by
        rw [abs_mul]; exact mul_le_mul hsum hw1 (abs_nonneg _) (by positivity)
      have hmul2 : |(∏ r : Fin t, (g r a - g r (a - z))) * Set.indicator ((univ : Set ℝ) ×ˢ E) (dxyAux 1 0 w) (a - z)| ≤
          (2 : ℝ) ^ t * (∏ r : Fin t, B r) * min 1 (rad z) ^ t * Mw := by
        rw [abs_mul]; exact mul_le_mul hprod hw2 (abs_nonneg _) (by positivity)
      have hinner := (abs_add_le _ _).trans (add_le_add hmul1 hmul2)
      calc |ϱ.toFun (z.1 / d) * K1 t z| * _ ≤ |ϱ.toFun (z.1 / d) * K1 t z| * (C_b * min 1 (rad z) ^ t) :=
            mul_le_mul_of_nonneg_left (hinner.trans_eq (by dsimp only [C_b]; ring)) (abs_nonneg _)
        _ = C_b * (|ϱ.toFun (z.1 / d) * K1 t z| * min 1 (rad z) ^ t) := by ring
        _ ≤ C_b * (rad z)⁻¹ := mul_le_mul_of_nonneg_left hK1_le (by dsimp only [C_b]; positivity)
    · rw [indicator_of_notMem (show z ∉ Icc (-d) d ×ˢ Icc (-(2 * hi)) (2 * hi) from fun h => hz1 h.1)]
      have hge1 : 1 ≤ |z.1 / d| := by
        rw [abs_div, abs_of_pos hd_pos, one_le_div hd_pos]
        by_contra hlt'; push Not at hlt'; exact hz1 (abs_le.1 hlt'.le)
      rw [gevreyBump_zero_of_ge_one ϱ hge1]; simp
  constructor
  · intro y
    let F' : ℝ → ℝ × ℝ → ℝ := fun x z =>
      K1_d z * ((∑ s : Fin t, (dxyAux 1 0 (g s) (x, y) - dxyAux 1 0 (g s) ((x, y) - z)) *
          ∏ r ∈ Finset.univ.erase s, (g r (x, y) - g r ((x, y) - z))) * Set.indicator ((univ : Set ℝ) ×ˢ E) w ((x, y) - z) +
         (∏ r : Fin t, (g r (x, y) - g r ((x, y) - z))) * Set.indicator ((univ : Set ℝ) ×ˢ E) (dxyAux 1 0 w) ((x, y) - z))
    have heq : (fun x : ℝ => deriv (fun s => multilinKern ϱ d lo hi g w (s, y)) x) =
        fun x => ∫ z in S, F' x z :=
      funext fun x => (hasDerivAt_multilinKern_direct ϱ hlo hlt hd hB hg_cd hg_bd hMw hw_cd hw_bd (x, y)).deriv
    rw [heq]
    refine continuous_of_dominated (fun x => ?_) (fun x => hF'_le (x, y)) hbound_int ?_
    · exact (hK1_m.mul
        (((Finset.measurable_sum _ fun s _ =>
            (measurable_const.sub ((dxyAux_contDiff (m := 2) (by norm_num) (hg_cd s)).continuous.measurable.comp
              (measurable_const.sub measurable_id))).mul
            (Finset.measurable_prod _ fun r _ =>
              measurable_const.sub ((hg_cd r).continuous.measurable.comp (measurable_const.sub measurable_id)))).mul
          ((hw_cd.continuous.measurable.indicator (MeasurableSet.univ.prod hE_meas)).comp
            (measurable_const.sub measurable_id))).add
        ((Finset.measurable_prod _ fun r _ =>
            measurable_const.sub ((hg_cd r).continuous.measurable.comp (measurable_const.sub measurable_id))).mul
          (((dxyAux_contDiff (m := 1) le_rfl hw_cd).continuous.measurable.indicator
            (MeasurableSet.univ.prod hE_meas)).comp (measurable_const.sub measurable_id))))).aestronglyMeasurable.restrict
    · refine Eventually.of_forall fun z => ?_
      dsimp only [F']
      have hslice : Continuous (fun x : ℝ => (x, y)) := continuous_id.prodMk continuous_const
      have hslice_sub : Continuous (fun x : ℝ => (x, y) - z) := hslice.sub continuous_const
      have hw_x : Continuous (fun x : ℝ => Set.indicator ((univ : Set ℝ) ×ˢ E) w ((x, y) - z)) := by
        by_cases hy : y - z.2 ∈ E
        · have heq' : (fun x : ℝ => Set.indicator ((univ : Set ℝ) ×ˢ E) w ((x, y) - z)) =
              fun x => w ((x, y) - z) := funext fun x => indicator_of_mem (show (x, y) - z ∈ (univ : Set ℝ) ×ˢ E from ⟨trivial, hy⟩) w
          rw [heq']; exact hw_cd.continuous.comp hslice_sub
        · have heq' : (fun x : ℝ => Set.indicator ((univ : Set ℝ) ×ˢ E) w ((x, y) - z)) = fun _ => 0 :=
            funext fun x => indicator_of_notMem (show (x, y) - z ∉ (univ : Set ℝ) ×ˢ E from fun h => hy h.2) w
          rw [heq']; exact continuous_const
      have hdw_x : Continuous (fun x : ℝ => Set.indicator ((univ : Set ℝ) ×ˢ E) (dxyAux 1 0 w) ((x, y) - z)) := by
        by_cases hy : y - z.2 ∈ E
        · have heq' : (fun x : ℝ => Set.indicator ((univ : Set ℝ) ×ˢ E) (dxyAux 1 0 w) ((x, y) - z)) =
              fun x => dxyAux 1 0 w ((x, y) - z) := funext fun x => indicator_of_mem (show (x, y) - z ∈ (univ : Set ℝ) ×ˢ E from ⟨trivial, hy⟩) _
          rw [heq']; exact (dxyAux_contDiff (m := 1) le_rfl hw_cd).continuous.comp hslice_sub
        · have heq' : (fun x : ℝ => Set.indicator ((univ : Set ℝ) ×ˢ E) (dxyAux 1 0 w) ((x, y) - z)) = fun _ => 0 :=
            funext fun x => indicator_of_notMem (show (x, y) - z ∉ (univ : Set ℝ) ×ˢ E from fun h => hy h.2) _
          rw [heq']; exact continuous_const
      have hsum_x : Continuous (fun x : ℝ => ∑ s : Fin t, (dxyAux 1 0 (g s) (x, y) - dxyAux 1 0 (g s) ((x, y) - z)) *
          ∏ r ∈ Finset.univ.erase s, (g r (x, y) - g r ((x, y) - z))) :=
        continuous_finset_sum_aux Finset.univ fun s _ =>
          (((dxyAux_contDiff (m := 2) (by norm_num) (hg_cd s)).continuous.comp hslice).sub
            ((dxyAux_contDiff (m := 2) (by norm_num) (hg_cd s)).continuous.comp hslice_sub)).mul
            (continuous_finset_prod_aux _ fun r _ =>
              ((hg_cd r).continuous.comp hslice).sub ((hg_cd r).continuous.comp hslice_sub))
      have hprod_x : Continuous (fun x : ℝ => ∏ r : Fin t, (g r (x, y) - g r ((x, y) - z))) :=
        continuous_finset_prod_aux Finset.univ fun r _ =>
          ((hg_cd r).continuous.comp hslice).sub ((hg_cd r).continuous.comp hslice_sub)
      exact continuous_const.mul ((hsum_x.mul hw_x).add (hprod_x.mul hdw_x))
  · let M : ℝ := ∫ z in S, bound z
    have hM_nn : 0 ≤ M := integral_nonneg fun z => by
      dsimp only [bound]; by_cases h : z ∈ Bbox
      · rw [indicator_of_mem h]; have hrnn := rad_nonneg z; dsimp only [C_b]; positivity
      · rw [indicator_of_notMem h]; exact le_rfl
    refine ⟨M, hM_nn, fun a => ⟨?_, ?_⟩⟩
    · have hpt : ∀ᵐ z : ℝ × ℝ ∂(volume.restrict S),
          ‖K1_d z * (∏ r : Fin t, (g r a - g r (a - z))) * Set.indicator ((univ : Set ℝ) ×ˢ E) w (a - z)‖ ≤ bound z := by
        filter_upwards [hae0, ae_restrict_mem hS_meas] with z hne hzS
        dsimp only [bound, K1_d]
        rw [Real.norm_eq_abs, abs_mul, abs_mul]
        by_cases hz1 : z.1 ∈ Icc (-d) d
        · rw [indicator_of_mem (show z ∈ Bbox from ⟨hz1, hzS.2⟩)]
          have hK1_le : |ϱ.toFun (z.1 / d) * K1 t z| * min 1 (rad z) ^ t ≤ (rad z)⁻¹ := by
            rw [abs_mul, abs_of_nonneg (ϱ.range _).1]
            have h1 : ϱ.toFun (z.1 / d) * |K1 t z| ≤ (rad z)⁻¹ ^ (t + 1) :=
              (mul_le_mul (ϱ.range _).2 (abs_K1_le t hne) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
            calc _ ≤ (rad z)⁻¹ ^ (t + 1) * rad z ^ t :=
                  mul_le_mul h1 (pow_le_pow_left₀ (le_min zero_le_one (rad_nonneg z)) (min_le_right _ _) t)
                    (pow_nonneg (le_min zero_le_one (rad_nonneg z)) t) (pow_nonneg (inv_nonneg.2 (rad_nonneg z)) _)
              _ = (rad z)⁻¹ := by rw [pow_succ', mul_assoc, ← mul_pow, inv_mul_cancel₀ (rad_pos hne).ne', one_pow, mul_one]
          have hprod : |∏ r : Fin t, (g r a - g r (a - z))| ≤ (2 : ℝ) ^ t * (∏ r : Fin t, B r) * min 1 (rad z) ^ t := by
            rw [Finset.abs_prod]
            calc ∏ r : Fin t, |g r a - g r (a - z)|
                ≤ ∏ r : Fin t, (2 * B r * min 1 (rad z)) :=
                  finset_prod_le_prod_of_nonneg Finset.univ (fun _ _ => abs_nonneg _) fun r _ =>
                    abs_sub_le_global (hB r) (hg_cd r) (hg_bd r) a z
              _ = _ := by simp_rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          have hw1 : |Set.indicator ((univ : Set ℝ) ×ˢ E) w (a - z)| ≤ Mw := by
            by_cases hm' : a - z ∈ (univ : Set ℝ) ×ˢ E
            · rw [indicator_of_mem hm']; exact (hw_bd _).1
            · rw [indicator_of_notMem hm', abs_zero]; exact hMw
          calc _ ≤ |ϱ.toFun (z.1 / d) * K1 t z| * ((2 : ℝ) ^ t * (∏ r, B r) * min 1 (rad z) ^ t) * Mw :=
                mul_le_mul (mul_le_mul_of_nonneg_left hprod (abs_nonneg _)) hw1 (abs_nonneg _) (by have := le_min zero_le_one (rad_nonneg z); positivity)
            _ = ((2 : ℝ) ^ t * (∏ r, B r) * Mw) * (|ϱ.toFun (z.1 / d) * K1 t z| * min 1 (rad z) ^ t) := by ring
            _ ≤ C_b * (rad z)⁻¹ :=
                mul_le_mul (by dsimp only [C_b]; nlinarith [Nat.cast_nonneg (α := ℝ) t, show (0 : ℝ) ≤ (2 : ℝ) ^ t * (∏ r, B r) * Mw by positivity])
                  hK1_le (by have := le_min zero_le_one (rad_nonneg z); positivity) (by dsimp only [C_b]; positivity)
        · rw [indicator_of_notMem (show z ∉ Icc (-d) d ×ˢ Icc (-(2 * hi)) (2 * hi) from fun h => hz1 h.1)]
          have hge1 : 1 ≤ |z.1 / d| := by
            rw [abs_div, abs_of_pos hd_pos, one_le_div hd_pos]
            by_contra hlt'; push Not at hlt'; exact hz1 (abs_le.1 hlt'.le)
          rw [gevreyBump_zero_of_ge_one ϱ hge1]; simp
      simpa only [Real.norm_eq_abs, multilinKern] using MeasureTheory.norm_integral_le_of_norm_le hbound_int hpt
    · rw [(hasDerivAt_multilinKern_direct ϱ hlo hlt hd hB hg_cd hg_bd hMw hw_cd hw_bd a).deriv]
      simpa only [Real.norm_eq_abs] using MeasureTheory.norm_integral_le_of_norm_le hbound_int (hF'_le a)

/-- 1D periodic `x`-IBP on `cylμ P lo hi` requiring ONLY `C¹` in `x` (not full 2D `ContDiff`)! -/
private lemma ibp_x_cyl_1d {P lo hi : ℝ} (hP : 0 < P) (_hlo : 0 < lo) (_hlt : lo < hi)
    {f f' φ φ' : ℝ × ℝ → ℝ}
    (hf_hd : ∀ x y, HasDerivAt (fun s => f (s, y)) (f' (x, y)) x)
    (hf'_cont : ∀ y, Continuous (fun x => f' (x, y)))
    (hf_per : ∀ y, f (P, y) = f (0, y))
    (hφ_hd : ∀ x y, HasDerivAt (fun s => φ (s, y)) (φ' (x, y)) x)
    (hφ'_cont : ∀ y, Continuous (fun x => φ' (x, y)))
    (hφ_per : ∀ y, φ (P, y) = φ (0, y))
    (hint1 : Integrable (fun q => f q * φ' q) (cylμ P lo hi))
    (hint2 : Integrable (fun q => f' q * φ q) (cylμ P lo hi)) :
    ∫ q, f q * φ' q ∂(cylμ P lo hi) = -∫ q, f' q * φ q ∂(cylμ P lo hi) := by
  unfold cylμ
  rw [MeasureTheory.integral_prod_symm _ hint1, MeasureTheory.integral_prod_symm _ hint2, ← integral_neg]
  refine setIntegral_congr_fun (measurableSet_Icc.union measurableSet_Icc) fun y _ => ?_
  rw [← intervalIntegral.integral_of_le hP.le, ← intervalIntegral.integral_of_le hP.le]
  have hf_c : Continuous (fun x => f (x, y)) := continuous_iff_continuousAt.2 fun x => (hf_hd x y).continuousAt
  have hφ_c : Continuous (fun x => φ (x, y)) := continuous_iff_continuousAt.2 fun x => (hφ_hd x y).continuousAt
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x => f (x, y) * φ (x, y))
    (f' := fun x => f' (x, y) * φ (x, y) + f (x, y) * φ' (x, y))
    (a := 0) (b := P)
    (fun x _ => (hf_hd x y).mul (hφ_hd x y))
    (((hf'_cont y).mul hφ_c).add (hf_c.mul (hφ'_cont y)) |>.intervalIntegrable 0 P)
  have hadd := intervalIntegral.integral_add
    (((hf'_cont y).mul hφ_c).intervalIntegrable (μ := volume) 0 P)
    ((hf_c.mul (hφ'_cont y)).intervalIntegrable (μ := volume) 0 P)
  dsimp only [Pi.mul_apply, Pi.add_apply] at hadd
  rw [hf_per y, hφ_per y, sub_self, hadd] at hftc
  linarith

/-- 1D `y`-IBP on `cylμ P lo hi` against a function `φ` vanishing at `±lo, ±hi`, requiring ONLY `C¹` in `y`! -/
private lemma ibp_y_cyl_1d {P lo hi : ℝ} (_hP : 0 < P) (hlo : 0 < lo) (hlt : lo < hi)
    {f f' φ φ' : ℝ × ℝ → ℝ}
    (hf_hd : ∀ x y, HasDerivAt (fun s => f (x, s)) (f' (x, y)) y)
    (hf'_cont : ∀ x, Continuous (fun y => f' (x, y)))
    (hφ_hd : ∀ x y, HasDerivAt (fun s => φ (x, s)) (φ' (x, y)) y)
    (hφ'_cont : ∀ x, Continuous (fun y => φ' (x, y)))
    (hφ_bdry : ∀ x, φ (x, -hi) = 0 ∧ φ (x, -lo) = 0 ∧ φ (x, lo) = 0 ∧ φ (x, hi) = 0)
    (hint1 : Integrable (fun q => f q * φ' q) (cylμ P lo hi))
    (hint2 : Integrable (fun q => f' q * φ q) (cylμ P lo hi)) :
    ∫ q, f q * φ' q ∂(cylμ P lo hi) = -∫ q, f' q * φ q ∂(cylμ P lo hi) := by
  unfold cylμ
  rw [MeasureTheory.integral_prod _ hint1, MeasureTheory.integral_prod _ hint2, ← integral_neg]
  have hdisj : Disjoint (Icc (-hi) (-lo)) (Icc lo hi) :=
    Set.disjoint_iff.2 fun y ⟨h1, h2⟩ => by linarith [h1.2, h2.1]
  refine setIntegral_congr_fun measurableSet_Ioc fun x _ => ?_
  have hf_c : Continuous (fun y => f (x, y)) := continuous_iff_continuousAt.2 fun y => (hf_hd x y).continuousAt
  have hφ_c : Continuous (fun y => φ (x, y)) := continuous_iff_continuousAt.2 fun y => (hφ_hd x y).continuousAt
  have hseg : ∀ a b : ℝ, a ≤ b → φ (x, a) = 0 → φ (x, b) = 0 →
      ∫ y in Icc a b, f (x, y) * φ' (x, y) = -(∫ y in Icc a b, f' (x, y) * φ (x, y)) := fun a b hab ha hb => by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hab, ← intervalIntegral.integral_of_le hab]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun y => f (x, y) * φ (x, y))
      (f' := fun y => f' (x, y) * φ (x, y) + f (x, y) * φ' (x, y))
      (a := a) (b := b)
      (fun y _ => (hf_hd x y).mul (hφ_hd x y))
      (((hf'_cont x).mul hφ_c).add (hf_c.mul (hφ'_cont x)) |>.intervalIntegrable a b)
    have hadd := intervalIntegral.integral_add
      (((hf'_cont x).mul hφ_c).intervalIntegrable (μ := volume) a b)
      ((hf_c.mul (hφ'_cont x)).intervalIntegrable (μ := volume) a b)
    dsimp only [Pi.mul_apply, Pi.add_apply] at hadd
    rw [ha, hb, mul_zero, mul_zero, sub_self, hadd] at hftc
    linarith
  have h1_neg : IntegrableOn (fun y => f (x, y) * φ' (x, y)) (Icc (-hi) (-lo)) volume :=
    (hf_c.mul (hφ'_cont x)).continuousOn.integrableOn_Icc
  have h1_pos : IntegrableOn (fun y => f (x, y) * φ' (x, y)) (Icc lo hi) volume :=
    (hf_c.mul (hφ'_cont x)).continuousOn.integrableOn_Icc
  have h2_neg : IntegrableOn (fun y => f' (x, y) * φ (x, y)) (Icc (-hi) (-lo)) volume :=
    ((hf'_cont x).mul hφ_c).continuousOn.integrableOn_Icc
  have h2_pos : IntegrableOn (fun y => f' (x, y) * φ (x, y)) (Icc lo hi) volume :=
    ((hf'_cont x).mul hφ_c).continuousOn.integrableOn_Icc
  change ∫ y in Icc (-hi) (-lo) ∪ Icc lo hi, f (x, y) * φ' (x, y) =
    -(∫ y in Icc (-hi) (-lo) ∪ Icc lo hi, f' (x, y) * φ (x, y))
  rw [MeasureTheory.setIntegral_union hdisj measurableSet_Icc h1_neg h1_pos,
    MeasureTheory.setIntegral_union hdisj measurableSet_Icc h2_neg h2_pos]
  have hbd := hφ_bdry x
  linarith [hseg (-hi) (-lo) (by linarith) hbd.1 hbd.2.1, hseg lo hi hlt.le hbd.2.2.1 hbd.2.2.2]

/-- Continuity of `y ↦ deriv_y (multilinKern g w) (x, y)` for `IsTestCyl w`. -/
private lemma multilinKern_dy_continuous_y (ϱ : GevreyBump) {P lo hi d : ℝ}
    (hP : 0 < P) (hlo : 0 < lo) (hlt : lo < hi) (hd : 4 * (hi + 1) ≤ d)
    {t : ℕ} {g : Fin t → ℝ × ℝ → ℝ} {B : Fin t → ℝ}
    (hB : ∀ r, 0 ≤ B r) (hg_cd : ∀ r, ContDiff ℝ (2 : ℕ) (g r))
    (hg_bd : ∀ r, ∀ l ≤ 2, ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ l (g r) q‖ ≤ B r)
    {w : ℝ × ℝ → ℝ} (hw : IsTestCyl P lo hi w) (x : ℝ) :
    Continuous (fun y : ℝ =>
      (∑ s : Fin t, multilinKern ϱ d lo hi (Function.update g s (dxyAux 0 1 (g s))) w (x, y)) +
      multilinKern ϱ d lo hi g (dxyAux 0 1 w) (x, y)) := by
  have hhi_pos : 0 < hi := hlo.trans hlt
  have hd_pos : 0 < d := by linarith
  let E : Set ℝ := cylE lo hi
  let S : Set (ℝ × ℝ) := (univ : Set ℝ) ×ˢ Icc (-(2 * hi)) (2 * hi)
  have hS_meas : MeasurableSet S := MeasurableSet.univ.prod measurableSet_Icc
  let Bbox : Set (ℝ × ℝ) := Icc (-d) d ×ˢ Icc (-(2 * hi)) (2 * hi)
  have hrad_m : Measurable rad :=
    Real.continuous_sqrt.measurable.comp ((measurable_fst.pow_const 2).add (measurable_snd.pow_const 2))
  have hK1_m : Measurable (fun z => ϱ.toFun (z.1 / d) * K1 t z) := by
    have hunit_m : Measurable unitDir := by
      unfold unitDir
      exact ((Complex.continuous_ofReal.comp continuous_snd.neg).add
        (continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst))).measurable.div
        (Complex.continuous_ofReal.measurable.comp hrad_m)
    have hL_m : Measurable (Lpoly t) := by
      unfold Lpoly; refine Finset.measurable_sum _ fun j _ => measurable_const.mul ?_
      exact Complex.continuous_re.measurable.comp
        ((hunit_m.pow_const j).mul ((Complex.continuous_conj.measurable.comp hunit_m).pow_const (t - j)))
    exact (ϱ.smooth.continuous.measurable.comp (measurable_fst.div_const d)).mul ((hrad_m.inv.pow_const (t + 1)).mul hL_m)
  have hae0 : ∀ᵐ z : ℝ × ℝ ∂(volume.restrict S), z ≠ (0, 0) :=
    ae_restrict_of_ae (mem_ae_iff.2 (by simp [Set.compl_ofPred, measure_singleton]))
  -- Any single `multilinKern g' w'` with `w'` `IsTestCyl` and `g' r` Lipschitz (`|g' r a - g' r (a-z)| ≤ 2 B r min 1 (rad z)`) is continuous in `y`!
  have hmk_cont_y : ∀ (g' : Fin t → ℝ × ℝ → ℝ) (w' : ℝ × ℝ → ℝ),
      (∀ r, Continuous (g' r)) →
      (∀ r a z, |g' r a - g' r (a - z)| ≤ 2 * B r * min 1 (rad z)) →
      IsTestCyl P lo hi w' →
      Continuous (fun y : ℝ => multilinKern ϱ d lo hi g' w' (x, y)) := by
    intro g' w' hg'c hg'lip hw'
    obtain ⟨hw'0_cd, _, _, _, hw'0_bdd⟩ := isTestCyl_zeroExt_props hP hlo hlt hw'
    obtain ⟨Mw', hMw'_nn, hMw'⟩ := hw'0_bdd 0
    have hB_prod_nn : 0 ≤ ∏ r : Fin t, B r := Finset.prod_nonneg fun r _ => hB r
    let C_b : ℝ := (2 : ℝ) ^ t * (∏ r : Fin t, B r) * Mw'
    let bound : ℝ × ℝ → ℝ := Set.indicator Bbox (fun z => C_b * (rad z)⁻¹)
    have hbound_int : IntegrableOn bound S volume :=
      ((integrable_indicator_iff (measurableSet_Icc.prod measurableSet_Icc)).2
        ((integrable_inv_rad_compact_strip hd_pos hhi_pos).const_mul C_b)).integrableOn
    refine continuous_of_dominated (fun y => ?_) (fun y => ?_) hbound_int ?_
    · exact ((hK1_m.mul (Finset.measurable_prod _ fun r _ =>
        measurable_const.sub ((hg'c r).measurable.comp (measurable_const.sub measurable_id)))).mul
        (hw'0_cd.continuous.measurable.comp (measurable_const.sub measurable_id))).aestronglyMeasurable.restrict
    · filter_upwards [hae0, ae_restrict_mem hS_meas] with z hne hzS
      dsimp only [bound]
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      by_cases hz1 : z.1 ∈ Icc (-d) d
      · rw [indicator_of_mem (show z ∈ Bbox from ⟨hz1, hzS.2⟩)]
        have hK1_le : |ϱ.toFun (z.1 / d) * K1 t z| * min 1 (rad z) ^ t ≤ (rad z)⁻¹ := by
          rw [abs_mul, abs_of_nonneg (ϱ.range _).1]
          have h1 : ϱ.toFun (z.1 / d) * |K1 t z| ≤ (rad z)⁻¹ ^ (t + 1) :=
            (mul_le_mul (ϱ.range _).2 (abs_K1_le t hne) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
          calc _ ≤ (rad z)⁻¹ ^ (t + 1) * rad z ^ t :=
                mul_le_mul h1 (pow_le_pow_left₀ (le_min zero_le_one (rad_nonneg z)) (min_le_right _ _) t)
                  (pow_nonneg (le_min zero_le_one (rad_nonneg z)) t) (pow_nonneg (inv_nonneg.2 (rad_nonneg z)) _)
            _ = (rad z)⁻¹ := by rw [pow_succ', mul_assoc, ← mul_pow, inv_mul_cancel₀ (rad_pos hne).ne', one_pow, mul_one]
        have hprod : |∏ r : Fin t, (g' r (x, y) - g' r ((x, y) - z))| ≤
            (2 : ℝ) ^ t * (∏ r : Fin t, B r) * min 1 (rad z) ^ t := by
          rw [Finset.abs_prod]
          calc ∏ r : Fin t, |g' r (x, y) - g' r ((x, y) - z)|
              ≤ ∏ r : Fin t, (2 * B r * min 1 (rad z)) :=
                finset_prod_le_prod_of_nonneg Finset.univ (fun _ _ => abs_nonneg _) fun r _ => hg'lip r (x, y) z
            _ = _ := by simp_rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        have hw1 : |Set.indicator ((univ : Set ℝ) ×ˢ E) w' ((x, y) - z)| ≤ Mw' := by
          have := hMw' ((x, y) - z); rwa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at this
        calc _ ≤ |ϱ.toFun (z.1 / d) * K1 t z| * ((2 : ℝ) ^ t * (∏ r, B r) * min 1 (rad z) ^ t) * Mw' :=
              mul_le_mul (mul_le_mul_of_nonneg_left hprod (abs_nonneg _)) hw1 (abs_nonneg _) (by have := le_min zero_le_one (rad_nonneg z); positivity)
          _ = C_b * (|ϱ.toFun (z.1 / d) * K1 t z| * min 1 (rad z) ^ t) := by dsimp only [C_b]; ring
          _ ≤ C_b * (rad z)⁻¹ := mul_le_mul_of_nonneg_left hK1_le (by dsimp only [C_b]; positivity)
      · rw [indicator_of_notMem (show z ∉ Icc (-d) d ×ˢ Icc (-(2 * hi)) (2 * hi) from fun h => hz1 h.1)]
        have hge1 : 1 ≤ |z.1 / d| := by
          rw [abs_div, abs_of_pos hd_pos, one_le_div hd_pos]
          by_contra hlt'; push Not at hlt'; exact hz1 (abs_le.1 hlt'.le)
        rw [gevreyBump_zero_of_ge_one ϱ hge1]; simp
    · refine Eventually.of_forall fun z => ?_
      have hslice : Continuous (fun y : ℝ => (x, y)) := continuous_const.prodMk continuous_id
      have hslice_sub : Continuous (fun y : ℝ => (x, y) - z) := hslice.sub continuous_const
      exact (continuous_const.mul (continuous_finset_prod_aux Finset.univ fun r _ =>
        ((hg'c r).comp hslice).sub ((hg'c r).comp hslice_sub))).mul (hw'0_cd.continuous.comp hslice_sub)
  refine (continuous_finset_sum_aux Finset.univ fun s _ => ?_).add ?_
  · refine hmk_cont_y _ w (fun r => ?_) (fun r a z => ?_) hw
    · by_cases hrs : r = s
      · subst hrs; simp only [Function.update_self]; exact (dxyAux_contDiff (m := 2) (by norm_num) (hg_cd r)).continuous
      · simp only [Function.update_of_ne hrs]; exact (hg_cd r).continuous
    · by_cases hrs : r = s
      · subst hrs; simp only [Function.update_self]; exact abs_dxy01_sub_le_global (hB r) (hg_cd r) (hg_bd r) a z
      · simp only [Function.update_of_ne hrs]; exact abs_sub_le_global (hB r) (hg_cd r) (hg_bd r) a z
  · exact hmk_cont_y g (dxyAux 0 1 w) (fun r => (hg_cd r).continuous)
      (fun r a z => abs_sub_le_global (hB r) (hg_cd r) (hg_bd r) a z)
      ((isTestCyl_zeroExt_props hP hlo hlt hw).2.2.1 0 1)

/-- Symmetry of mixed 2nd partial derivatives on `C^∞` functions (`∂_x ∂_y φ = ∂_y ∂_x φ`). -/
private lemma deriv_x_deriv_y_eq {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (q : ℝ × ℝ) :
    deriv (fun x => deriv (fun y => φ (x, y)) q.2) q.1 =
      deriv (fun y => deriv (fun x => φ (x, y)) q.1) q.2 := by
  have h1 : (fun p : ℝ × ℝ => deriv (fun y => φ (p.1, y)) p.2) =
      (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))) ∘ fderiv ℝ φ := by
    ext p; simp only [Function.comp_apply, ContinuousLinearMap.apply_apply]
    exact ((hφ.differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt p.2
      ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))).deriv
  have h2 : (fun p : ℝ × ℝ => deriv (fun x => φ (x, p.2)) p.1) =
      (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))) ∘ fderiv ℝ φ := by
    ext p; simp only [Function.comp_apply, ContinuousLinearMap.apply_apply]
    exact ((hφ.differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt p.1
      ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))).deriv
  have hfd_diff : DifferentiableAt ℝ (fderiv ℝ φ) q :=
    (((contDiff_succ_iff_fderiv (n := 1)).1 (hφ.of_le (by simp))).2.2.differentiable (by simp)) q
  have hL : deriv (fun x => deriv (fun y => φ (x, y)) q.2) q.1 = fderiv ℝ (fderiv ℝ φ) q (1, 0) (0, 1) := by
    have heq : (fun x => deriv (fun y => φ (x, y)) q.2) =
        fun x => (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))) (fderiv ℝ φ (x, q.2)) :=
      funext fun x => congrFun h1 (x, q.2)
    rw [heq]
    exact ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp_hasDerivAt q.1
      (hfd_diff.hasFDerivAt.comp_hasDerivAt q.1 ((hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2)))).deriv
  have hR : deriv (fun y => deriv (fun x => φ (x, y)) q.1) q.2 = fderiv ℝ (fderiv ℝ φ) q (0, 1) (1, 0) := by
    have heq : (fun y => deriv (fun x => φ (x, y)) q.1) =
        fun y => (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))) (fderiv ℝ φ (q.1, y)) :=
      funext fun y => congrFun h2 (q.1, y)
    rw [heq]
    exact ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).hasFDerivAt.comp_hasDerivAt q.2
      (hfd_diff.hasFDerivAt.comp_hasDerivAt q.2 ((hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2)))).deriv
  rw [hL, hR]
  exact ((hφ.contDiffAt (x := q)).isSymmSndFDerivAt (by simp)).eq (1, 0) (0, 1)

/-- **Master horizontal (`J = 0`) weak-derivative bound for `∂_x (multilinKern g w)`:**
by pure induction on `α`, for ANY `C^∞` `(2πN)`-periodic `w` (NO boundary condition!). -/
private theorem multilinKern_dx_weakDeriv_x (ϱ : GevreyBump) {lo hi N₀ : ℝ}
    (hlo : 0 < lo) (hlt : lo < hi) (hN₀ : 0 < N₀) :
    ∃ C_ibp : ℝ, 0 < C_ibp ∧
      ∀ {N d : ℝ}, N₀ ≤ N → 4 * (hi + 1) ≤ d →
      ∀ (α t : ℕ) (g : Fin t → ℝ × ℝ → ℝ) (B : Fin t → ℝ) (w : ℝ × ℝ → ℝ) (W : ℝ),
        0 ≤ W →
        (∀ r, 0 ≤ B r) →
        (∀ r, HasCReg (2 * π * N) (α + 2) (B r) (g r)) →
        ContDiff ℝ ∞ w →
        (∀ x y, w (x + 2 * π * N, y) = w (x, y)) →
        (∀ k ≤ α, ∫ a, dxyAux k 0 w a ^ 2 ∂(cylμ (2 * π * N) lo hi) ≤ W ^ 2) →
        ∃ G : ℝ × ℝ → ℝ,
          AEStronglyMeasurable G (cylμ (2 * π * N) lo hi) ∧
          Integrable (fun a => G a ^ 2) (cylμ (2 * π * N) lo hi) ∧
          ∫ a, G a ^ 2 ∂(cylμ (2 * π * N) lo hi) ≤
            (((t : ℝ) + 1) ^ α * (C_ibp * ((t : ℝ) + 1) * (4 * (bandRad lo)⁻¹) ^ t * (∏ r : Fin t, B r) * W)) ^ 2 ∧
          ∀ ψ : ℝ × ℝ → ℝ, IsTestCyl (2 * π * N) lo hi ψ →
            ∫ q, deriv (fun x => multilinKern ϱ d lo hi g w (x, q.2)) q.1 * dxyAux α 0 ψ q ∂(cylμ (2 * π * N) lo hi) =
              (-1 : ℝ) ^ α * ∫ q, G q * ψ q ∂(cylμ (2 * π * N) lo hi) := by
  obtain ⟨C_ibp, hC_pos, hIBP⟩ := dx_multilinKern_ibp_L2 ϱ hlo hlt hN₀
  refine ⟨C_ibp, hC_pos, fun {N d} hN_ge hd α => ?_⟩
  have hN_pos : 0 < N := lt_of_lt_of_le hN₀ hN_ge
  have hP_pos : 0 < 2 * π * N := by positivity
  let P : ℝ := 2 * π * N
  let μ : Measure (ℝ × ℝ) := cylμ P lo hi
  have : IsFiniteMeasure μ := isFiniteMeasure_cylμ hP_pos hlo hlt
  have hhi_pos : 0 < hi := hlo.trans hlt
  -- Helper: replace `w` by `cutoffY ϱ hi w` without changing `multilinKern` or `L²(cylμ)` of `dxyAux k 0 w`!
  have hmk_cutoff : ∀ (t : ℕ) (g : Fin t → ℝ × ℝ → ℝ) (w : ℝ × ℝ → ℝ),
      ContDiff ℝ ∞ w → (∀ x y, w (x + P, y) = w (x, y)) →
      multilinKern ϱ d lo hi g (cutoffY ϱ hi w) = multilinKern ϱ d lo hi g w := by
    intro t g w hw_cd hw_per
    obtain ⟨_, _, hdxy_eq, _, _⟩ := cutoffY_props ϱ hP_pos hlo hlt hw_cd hw_per
    ext a; unfold multilinKern
    refine setIntegral_congr_fun (MeasurableSet.univ.prod measurableSet_Icc) fun z _ => ?_
    congr 1
    by_cases hm : a - z ∈ (univ : Set ℝ) ×ˢ cylE lo hi
    · rw [indicator_of_mem hm, indicator_of_mem hm]
      have hy_abs : |(a - z).2| < 2 * hi := by
        rcases hm.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact abs_lt.2 ⟨by linarith, by linarith⟩
      simpa only [dxyAux_zero_zero] using hdxy_eq 0 0 (a - z) hy_abs
    · rw [indicator_of_notMem hm, indicator_of_notMem hm]
  induction α with
  | zero =>
    intro t g B w W hW hB hg hw_cd hw_per hw_L2
    let wCut := cutoffY ϱ hi w
    obtain ⟨hwCut_cd, hwCut_per, hwCut_dxy, _, hwCut_bdd⟩ := cutoffY_props ϱ hP_pos hlo hlt hw_cd hw_per
    obtain ⟨M0, hM0_nn, hM0⟩ := hwCut_bdd 0
    obtain ⟨M1, hM1_nn, hM1⟩ := hwCut_bdd 1
    let Mw : ℝ := max M0 M1
    have hMw : 0 ≤ Mw := le_trans hM0_nn (le_max_left _ _)
    have hwCut_bd : ∀ q : ℝ × ℝ, |wCut q| ≤ Mw ∧ ‖fderiv ℝ wCut q‖ ≤ Mw := fun q =>
      ⟨by have := hM0 q; rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at this; exact this.trans (le_max_left _ _),
       by have := hM1 q; rw [norm_iteratedFDeriv_one] at this; exact this.trans (le_max_right _ _)⟩
    have hwCut_L2 : ∫ a, wCut a ^ 2 ∂μ ≤ W ^ 2 := by
      have heq : ∀ᵐ a ∂μ, wCut a ^ 2 = dxyAux 0 0 w a ^ 2 := by
        have hcyl : ∀ᵐ a ∂μ, a ∈ Ioc 0 P ×ˢ cylE lo hi := by
          dsimp only [μ]; rw [cylμ_eq_restrict]
          exact ae_restrict_mem (measurableSet_Ioc.prod (cylE_measurableSet lo hi))
        filter_upwards [hcyl] with a ha
        have hy_abs : |a.2| < 2 * hi := by
          rcases ha.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact abs_lt.2 ⟨by linarith, by linarith⟩
        simpa only [dxyAux_zero_zero] using congrArg (· ^ 2) (hwCut_dxy 0 0 a hy_abs)
      rw [integral_congr_ae heq]; exact hw_L2 0 le_rfl
    have hres := hIBP N d hN_ge hd t g B hB (fun r => (hg r).1) (fun r => (hg r).2.1)
      wCut W Mw hW hMw (fun a => hwCut_per a.1 a.2) (hwCut_cd.of_le (by simp)) hwCut_bd hwCut_L2
    have hmk_eq : multilinKern ϱ d lo hi g wCut = multilinKern ϱ d lo hi g w :=
      hmk_cutoff t g w hw_cd hw_per
    rw [hmk_eq] at hres
    refine ⟨fun a => deriv (fun x => multilinKern ϱ d lo hi g w (x, a.2)) a.1, hres.1, hres.2.1, ?_, fun ψ _ => ?_⟩
    · simpa only [pow_zero, one_mul] using hres.2.2
    · simp only [dxyAux_zero_zero, pow_zero, one_mul]
  | succ α ih =>
    intro t g B w W hW hB hg hw_cd hw_per hw_L2
    let wCut := cutoffY ϱ hi w
    obtain ⟨hwCut_cd, hwCut_per, hwCut_dxy, _, hwCut_bdd⟩ := cutoffY_props ϱ hP_pos hlo hlt hw_cd hw_per
    obtain ⟨M0, hM0_nn, hM0⟩ := hwCut_bdd 0
    obtain ⟨M1, hM1_nn, hM1⟩ := hwCut_bdd 1
    let Mw : ℝ := max M0 M1
    have hMw : 0 ≤ Mw := le_trans hM0_nn (le_max_left _ _)
    have hwCut_dxy_bd : ∀ q : ℝ × ℝ, |wCut q| ≤ Mw ∧ |dxyAux 1 0 wCut q| ≤ Mw := fun q =>
      ⟨by have := hM0 q; rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at this; exact this.trans (le_max_left _ _),
       by have h1 : dxyAux 1 0 wCut q = fderiv ℝ wCut q (1, 0) := by dsimp only [dxyAux]; rw [iteratedFDeriv_one_apply]; congr 1
          rw [h1, ← Real.norm_eq_abs]
          calc ‖fderiv ℝ wCut q (1, 0)‖ ≤ ‖fderiv ℝ wCut q‖ * ‖((1 : ℝ), (0 : ℝ))‖ := (fderiv ℝ wCut q).le_opNorm _
            _ ≤ M1 * 1 := by rw [show ‖((1 : ℝ), (0 : ℝ))‖ = 1 by simp [Prod.norm_def]]; have := hM1 q; rw [norm_iteratedFDeriv_one] at this; exact mul_le_mul_of_nonneg_right this zero_le_one
            _ ≤ Mw := by linarith [le_max_right M0 M1]⟩
    have hg_2 : ∀ r, ContDiff ℝ (2 : ℕ) (g r) := fun r =>
      (hg r).1.of_le (by exact_mod_cast (show 2 ≤ α + 1 + 2 by omega))
    have hg_2_bd : ∀ r, ∀ l ≤ 2, ∀ q, ‖iteratedFDeriv ℝ l (g r) q‖ ≤ B r := fun r l hl =>
      (hg r).2.1 l (by omega)
    have hmk_eq : multilinKern ϱ d lo hi g wCut = multilinKern ϱ d lo hi g w :=
      hmk_cutoff t g w hw_cd hw_per
    -- Apply IH to each of the `t` updated `g`-terms and the `dxyAux 1 0 w`-term!
    have hg_upd : ∀ s : Fin t, ∀ r : Fin t, HasCReg P (α + 2) (B r) (Function.update g s (dxyAux 1 0 (g s)) r) := by
      intro s r
      by_cases hrs : r = s
      · subst hrs; simp only [Function.update_self]; exact HasCReg_dxy10 (hg r)
      · simp only [Function.update_of_ne hrs]
        exact ⟨(hg r).1.of_le (by exact_mod_cast (show α + 2 ≤ α + 1 + 2 by omega)),
          fun l hl => (hg r).2.1 l (by omega), (hg r).2.2⟩
    have hg_drop : ∀ r : Fin t, HasCReg P (α + 2) (B r) (g r) := fun r =>
      ⟨(hg r).1.of_le (by exact_mod_cast (show α + 2 ≤ α + 1 + 2 by omega)),
        fun l hl => (hg r).2.1 l (by omega), (hg r).2.2⟩
    have hdw_cd : ContDiff ℝ ∞ (dxyAux 1 0 w) := by
      let ev : ContinuousMultilinearMap ℝ (fun _ : Fin 1 => ℝ × ℝ) ℝ →L[ℝ] ℝ :=
        ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 => ℝ × ℝ) ℝ (fun _ => (1, 0))
      have heq : dxyAux 1 0 w = ev ∘ iteratedFDeriv ℝ 1 w := by
        ext p; dsimp only [dxyAux, ev, Function.comp_apply, ContinuousMultilinearMap.apply_apply]
        congr 1; funext j; simp
      rw [heq]; exact ev.contDiff.comp (hw_cd.iteratedFDeriv_right (by simp))
    have hdw_per : ∀ x y, dxyAux 1 0 w (x + P, y) = dxyAux 1 0 w (x, y) := perX_dxyAux hw_per
    have hdw_L2 : ∀ k ≤ α, ∫ a, dxyAux k 0 (dxyAux 1 0 w) a ^ 2 ∂μ ≤ W ^ 2 := fun k hk => by
      have heq : ∀ a : ℝ × ℝ, dxyAux k 0 (dxyAux 1 0 w) a = dxyAux (k + 1) 0 w a := fun a => by
        clear * - hw_cd
        induction k generalizing a with
        | zero => simp [dxyAux_zero_zero]
        | succ m ihm =>
          rw [dxyAux_succ_left (i := m) (j := 0) (by exact (dxyAux_contDiff (m := m + 2) (by omega) (hw_cd.of_le (by simp))).of_le (by exact_mod_cast (show m + 0 + 1 ≤ m + 2 - (1 + 0) by omega))),
            dxyAux_succ_left (i := m + 1) (j := 0) (hw_cd.of_le (by simp))]
          congr 1; ext x; exact ihm (x, a.2)
      simp_rw [heq]; exact hw_L2 (k + 1) (by omega)
    have hdwCut_L2 : ∀ k ≤ α, ∫ a, dxyAux k 0 (dxyAux 1 0 wCut) a ^ 2 ∂μ ≤ W ^ 2 := fun k hk => by
      have hmk_dw : multilinKern ϱ d lo hi g (dxyAux 1 0 wCut) = multilinKern ϱ d lo hi g (dxyAux 1 0 w) := by
        ext a; unfold multilinKern
        refine setIntegral_congr_fun (MeasurableSet.univ.prod measurableSet_Icc) fun z _ => ?_
        congr 1
        by_cases hm : a - z ∈ (univ : Set ℝ) ×ˢ cylE lo hi
        · rw [indicator_of_mem hm, indicator_of_mem hm]
          have hy_abs : |(a - z).2| < 2 * hi := by
            rcases hm.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact abs_lt.2 ⟨by linarith, by linarith⟩
          exact hwCut_dxy 1 0 (a - z) hy_abs
        · rw [indicator_of_notMem hm, indicator_of_notMem hm]
      have heq : ∀ᵐ a ∂μ, dxyAux k 0 (dxyAux 1 0 wCut) a ^ 2 = dxyAux k 0 (dxyAux 1 0 w) a ^ 2 := by
        have hcyl : ∀ᵐ a ∂μ, a ∈ Ioc 0 P ×ˢ cylE lo hi := by
          dsimp only [μ]; rw [cylμ_eq_restrict]
          exact ae_restrict_mem (measurableSet_Ioc.prod (cylE_measurableSet lo hi))
        filter_upwards [hcyl] with a ha
        have hy_abs : |a.2| < 2 * hi := by
          rcases ha.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact abs_lt.2 ⟨by linarith, by linarith⟩
        have hopen : IsOpen {p : ℝ × ℝ | |p.2| < 2 * hi} :=
          isOpen_lt (continuous_abs.comp continuous_snd) continuous_const
        have hev : dxyAux 1 0 wCut =ᶠ[𝓝 a] dxyAux 1 0 w := by
          filter_upwards [hopen.mem_nhds hy_abs] with p hp; exact hwCut_dxy 1 0 p hp
        dsimp only [dxyAux]; rw [((hev.iteratedFDeriv ℝ (k + 0)).eq_of_nhds)]
      rw [integral_congr_ae heq]; exact hdw_L2 k hk
    have hIH_s : ∀ s : Fin t, ∃ G : ℝ × ℝ → ℝ,
        AEStronglyMeasurable G μ ∧ Integrable (fun a => G a ^ 2) μ ∧
        ∫ a, G a ^ 2 ∂μ ≤
          (((t : ℝ) + 1) ^ α * (C_ibp * ((t : ℝ) + 1) * (4 * (bandRad lo)⁻¹) ^ t * (∏ r : Fin t, B r) * W)) ^ 2 ∧
        ∀ ψ : ℝ × ℝ → ℝ, IsTestCyl P lo hi ψ →
          ∫ q, deriv (fun x => multilinKern ϱ d lo hi (Function.update g s (dxyAux 1 0 (g s))) wCut (x, q.2)) q.1 *
              dxyAux α 0 ψ q ∂μ =
            (-1 : ℝ) ^ α * ∫ q, G q * ψ q ∂μ := fun s =>
      ih t (Function.update g s (dxyAux 1 0 (g s))) B wCut W hW hB (hg_upd s) hwCut_cd hwCut_per (fun k hk => by
        have heq : ∀ᵐ a ∂μ, dxyAux k 0 wCut a ^ 2 = dxyAux k 0 w a ^ 2 := by
          have hcyl : ∀ᵐ a ∂μ, a ∈ Ioc 0 P ×ˢ cylE lo hi := by
            dsimp only [μ]; rw [cylμ_eq_restrict]
            exact ae_restrict_mem (measurableSet_Ioc.prod (cylE_measurableSet lo hi))
          filter_upwards [hcyl] with a ha
          have hy_abs : |a.2| < 2 * hi := by
            rcases ha.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact abs_lt.2 ⟨by linarith, by linarith⟩
          rw [hwCut_dxy k 0 a hy_abs]
        rw [integral_congr_ae heq]; exact hw_L2 k (by omega))
    choose Gs hGs_m hGs_int hGs_L2 hGs_wk using hIH_s
    have hdwCut_cd : ContDiff ℝ ∞ (dxyAux 1 0 wCut) := by
      let ev : ContinuousMultilinearMap ℝ (fun _ : Fin 1 => ℝ × ℝ) ℝ →L[ℝ] ℝ :=
        ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 => ℝ × ℝ) ℝ (fun _ => (1, 0))
      have heq : dxyAux 1 0 wCut = ev ∘ iteratedFDeriv ℝ 1 wCut := by
        ext p; dsimp only [dxyAux, ev, Function.comp_apply, ContinuousMultilinearMap.apply_apply]
        congr 1; funext j; simp
      rw [heq]; exact ev.contDiff.comp (hwCut_cd.iteratedFDeriv_right (by simp))
    obtain ⟨Gw, hGw_m, hGw_int, hGw_L2, hGw_wk⟩ :=
      ih t g B (dxyAux 1 0 wCut) W hW hB hg_drop hdwCut_cd (perX_dxyAux hwCut_per) hdwCut_L2
    let G : ℝ × ℝ → ℝ := fun a => (∑ s : Fin t, Gs s a) + Gw a
    let M0_bd : ℝ := ((t : ℝ) + 1) ^ α * (C_ibp * ((t : ℝ) + 1) * (4 * (bandRad lo)⁻¹) ^ t * (∏ r : Fin t, B r) * W)
    have hB_prod_nn : 0 ≤ ∏ r : Fin t, B r := Finset.prod_nonneg fun r _ => hB r
    have hr₀_pos : 0 < bandRad lo := bandRad_pos hlo
    have hM0_nn : 0 ≤ M0_bd := by dsimp only [M0_bd]; positivity
    have hsum_s := integral_sq_finset_sum_le (Finset.univ : Finset (Fin t)) (F := Gs) (B := fun _ => M0_bd)
      (fun _ _ => hM0_nn) (fun s _ => hGs_int s) (fun s _ => hGs_m s) (fun s _ => hGs_L2 s)
    have hsum_s_bd : ∫ a, (∑ s : Fin t, Gs s a) ^ 2 ∂μ ≤ ((t : ℝ) * M0_bd) ^ 2 := by
      simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using hsum_s.2
    have hG_add := integral_sq_add_le (mul_nonneg (Nat.cast_nonneg t) hM0_nn) hM0_nn
      (aestronglyMeasurable_finset_sum_aux Finset.univ fun s _ => hGs_m s) hGw_m hsum_s.1 hGw_int hsum_s_bd hGw_L2
    have hG_m : AEStronglyMeasurable G μ :=
      (aestronglyMeasurable_finset_sum_aux Finset.univ fun s _ => hGs_m s).add hGw_m
    refine ⟨G, hG_m, hG_add.1, hG_add.2.trans_eq (by dsimp only [M0_bd]; rw [pow_succ']; ring), fun ψ hψ => ?_⟩
    -- 1D periodic `x`-IBP on each term of `hasDerivAt_multilinKern_sum`!
    have hdx_eq : ∀ q : ℝ × ℝ, deriv (fun x => multilinKern ϱ d lo hi g w (x, q.2)) q.1 =
        (∑ s : Fin t, multilinKern ϱ d lo hi (Function.update g s (dxyAux 1 0 (g s))) wCut q) +
        multilinKern ϱ d lo hi g (dxyAux 1 0 wCut) q := fun q => by
      rw [← hmk_eq]
      exact (hasDerivAt_multilinKern_sum ϱ hlo hlt hd hB hg_2 hg_2_bd hMw (hwCut_cd.of_le (by simp)) hwCut_dxy_bd q).deriv
    -- Bounds for `dxyAux 1 0 wCut` (from `hwCut_bdd 1`, `hwCut_bdd 2`) to apply `multilinKern_dx_continuous_x_and_bdd`:
    obtain ⟨M2, hM2_nn, hM2⟩ := hwCut_bdd 2
    let Mdw : ℝ := max M1 M2
    have hMdw : 0 ≤ Mdw := le_trans hM1_nn (le_max_left _ _)
    have hdwCut_dxy_bd : ∀ q : ℝ × ℝ, |dxyAux 1 0 wCut q| ≤ Mdw ∧ |dxyAux 1 0 (dxyAux 1 0 wCut) q| ≤ Mdw := fun q =>
      ⟨by have h1 : dxyAux 1 0 wCut q = fderiv ℝ wCut q (1, 0) := by dsimp only [dxyAux]; rw [iteratedFDeriv_one_apply]; congr 1
          rw [h1, ← Real.norm_eq_abs]
          calc ‖fderiv ℝ wCut q (1, 0)‖ ≤ ‖fderiv ℝ wCut q‖ * ‖((1 : ℝ), (0 : ℝ))‖ := (fderiv ℝ wCut q).le_opNorm _
            _ ≤ M1 * 1 := by rw [show ‖((1 : ℝ), (0 : ℝ))‖ = 1 by simp [Prod.norm_def]]; have := hM1 q; rw [norm_iteratedFDeriv_one] at this; exact mul_le_mul_of_nonneg_right this zero_le_one
            _ ≤ Mdw := by linarith [le_max_left M1 M2],
       by have h1 : dxyAux 1 0 (dxyAux 1 0 wCut) q = dxyAux 2 0 wCut q := by
            rw [dxyAux_succ_left (i := 1) (j := 0) (hwCut_cd.of_le (by simp))]
            exact (hasDerivAt_fst_of_contDiff (hdwCut_cd.of_le (by simp)) q).deriv.symm
          rw [h1]; dsimp only [dxyAux]; rw [← Real.norm_eq_abs]
          calc ‖iteratedFDeriv ℝ (2 + 0) wCut q _‖
              ≤ ‖iteratedFDeriv ℝ 2 wCut q‖ * ∏ _l : Fin 2, (1 : ℝ) := by
                have := (iteratedFDeriv ℝ (2 + 0) wCut q).le_opNorm (fun l : Fin (2 + 0) => if (l : ℕ) < 2 then ((1 : ℝ), (0 : ℝ)) else (0, 1))
                refine this.trans_eq ?_
                have hpr : (∏ l : Fin (2 + 0), ‖if (l : ℕ) < 2 then ((1 : ℝ), (0 : ℝ)) else (0, 1)‖) = ∏ _l : Fin 2, (1 : ℝ) :=
                  Finset.prod_congr rfl fun l _ => by have hl : (l : ℕ) < 2 := l.isLt; simp [hl, Prod.norm_def]
                rw [hpr]
            _ ≤ M2 * 1 := by simp only [Finset.prod_const_one]; exact mul_le_mul_of_nonneg_right (hM2 q) zero_le_one
            _ ≤ Mdw := by linarith [le_max_right M1 M2]⟩
    -- Bounds on `ψ`:
    have hψ_dxy_cd : ∀ k, ContDiff ℝ ∞ (dxyAux k 0 ψ) := fun k =>
      ((isTestCyl_zeroExt_props hP_pos hlo hlt hψ).2.2.1 k 0).1
    have hψ_bdd : ∀ k, ∃ M ≥ 0, ∀ q ∈ Ioc 0 P ×ˢ cylE lo hi, |dxyAux k 0 ψ q| ≤ M := fun k => by
      obtain ⟨M₀, hM₀⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
        (s := Icc 0 P ×ˢ Icc (-hi) hi) (hψ_dxy_cd k).continuous.continuousOn
      refine ⟨max M₀ 0, le_max_right _ _, fun q hq => ?_⟩
      have hq' : q ∈ Icc 0 P ×ˢ Icc (-hi) hi := ⟨⟨hq.1.1.le, hq.1.2⟩, by
        rcases hq.2 with h | h <;> exact ⟨by linarith [h.1], by linarith [h.2]⟩⟩
      exact (by simpa [Real.norm_eq_abs] using hM₀ q hq' : |dxyAux k 0 ψ q| ≤ M₀).trans (le_max_left _ _)
    obtain ⟨Mψ0, hMψ0_nn, hMψ0⟩ := hψ_bdd 0
    obtain ⟨Mψa, hMψa_nn, hMψa⟩ := hψ_bdd α
    obtain ⟨Mψa1, hMψa1_nn, hMψa1⟩ := hψ_bdd (α + 1)
    have hae_cyl : ∀ᵐ q ∂μ, q ∈ Ioc 0 P ×ˢ cylE lo hi := by
      dsimp only [μ]; rw [cylμ_eq_restrict]
      exact ae_restrict_mem (measurableSet_Ioc.prod (cylE_measurableSet lo hi))
    -- 1D `x`-IBP helper for any `multilinKern g' w'` with `HasCReg P 2` and bounded `C¹` `w'`:
    have hibp_mk : ∀ (g' : Fin t → ℝ × ℝ → ℝ) (w' : ℝ × ℝ → ℝ) (Mw' : ℝ),
        0 ≤ Mw' →
        (∀ r, HasCReg P 2 (B r) (g' r)) →
        ContDiff ℝ (1 : ℕ) w' → (∀ x y, w' (x + P, y) = w' (x, y)) →
        (∀ q, |w' q| ≤ Mw' ∧ |dxyAux 1 0 w' q| ≤ Mw') →
        Integrable (fun q => multilinKern ϱ d lo hi g' w' q * dxyAux (α + 1) 0 ψ q) μ ∧
        ∫ q, multilinKern ϱ d lo hi g' w' q * dxyAux (α + 1) 0 ψ q ∂μ =
          -∫ q, deriv (fun x => multilinKern ϱ d lo hi g' w' (x, q.2)) q.1 * dxyAux α 0 ψ q ∂μ := by
      intro g' w' Mw' hMw' hg' hw'_cd hw'_per hw'_bd
      obtain ⟨hcont_dx, Mmk, hMmk_nn, hMmk⟩ :=
        multilinKern_dx_continuous_x_and_bdd ϱ hlo hlt hd hB (fun r => (hg' r).1) (fun r => (hg' r).2.1) hMw' hw'_cd hw'_bd
      have hmk_hd : ∀ x y, HasDerivAt (fun s => multilinKern ϱ d lo hi g' w' (s, y))
          (deriv (fun s => multilinKern ϱ d lo hi g' w' (s, y)) x) x := fun x y => by
        have h := hasDerivAt_multilinKern_direct ϱ hlo hlt hd hB (fun r => (hg' r).1) (fun r => (hg' r).2.1)
          hMw' hw'_cd hw'_bd (x, y)
        exact h.congr_deriv h.deriv.symm
      have hmk_meas : AEStronglyMeasurable (multilinKern ϱ d lo hi g' w') μ := by
        -- Measurable via `dx_multilinKern_ibp_L2`? Even simpler: Fubini/dominated!
        -- Wait: `multilinKern g' w' a` is continuous in `x` for each `y`, and measurable as a parameter integral!
        have hrad_m : Measurable rad :=
          Real.continuous_sqrt.measurable.comp ((measurable_fst.pow_const 2).add (measurable_snd.pow_const 2))
        have hK1_m : Measurable (fun z => ϱ.toFun (z.1 / d) * K1 t z) := by
          have hunit_m : Measurable unitDir := by
            unfold unitDir
            exact ((Complex.continuous_ofReal.comp continuous_snd.neg).add
              (continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst))).measurable.div
              (Complex.continuous_ofReal.measurable.comp hrad_m)
          have hL_m : Measurable (Lpoly t) := by
            unfold Lpoly; refine Finset.measurable_sum _ fun j _ => measurable_const.mul ?_
            exact Complex.continuous_re.measurable.comp
              ((hunit_m.pow_const j).mul ((Complex.continuous_conj.measurable.comp hunit_m).pow_const (t - j)))
          exact (ϱ.smooth.continuous.measurable.comp (measurable_fst.div_const d)).mul ((hrad_m.inv.pow_const (t + 1)).mul hL_m)
        have hprod_m : StronglyMeasurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
            (ϱ.toFun (p.2.1 / d) * K1 t p.2) * (∏ r : Fin t, (g' r p.1 - g' r (p.1 - p.2))) *
              Set.indicator ((univ : Set ℝ) ×ˢ cylE lo hi) w' (p.1 - p.2)) :=
          (((hK1_m.comp measurable_snd).mul (Finset.measurable_prod _ fun r _ =>
            ((hg' r).1.continuous.measurable.comp measurable_fst).sub
              ((hg' r).1.continuous.measurable.comp (measurable_fst.sub measurable_snd)))).mul
            ((hw'_cd.continuous.measurable.indicator (MeasurableSet.univ.prod (cylE_measurableSet lo hi))).comp
              (measurable_fst.sub measurable_snd))).stronglyMeasurable
        exact hprod_m.integral_prod_right.aestronglyMeasurable
      have hdx_meas : AEStronglyMeasurable (fun q => deriv (fun s => multilinKern ϱ d lo hi g' w' (s, q.2)) q.1) μ := by
        have hrad_m : Measurable rad :=
          Real.continuous_sqrt.measurable.comp ((measurable_fst.pow_const 2).add (measurable_snd.pow_const 2))
        have hK1_m : Measurable (fun z => ϱ.toFun (z.1 / d) * K1 t z) := by
          have hunit_m : Measurable unitDir := by
            unfold unitDir
            exact ((Complex.continuous_ofReal.comp continuous_snd.neg).add
              (continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst))).measurable.div
              (Complex.continuous_ofReal.measurable.comp hrad_m)
          have hL_m : Measurable (Lpoly t) := by
            unfold Lpoly; refine Finset.measurable_sum _ fun j _ => measurable_const.mul ?_
            exact Complex.continuous_re.measurable.comp
              ((hunit_m.pow_const j).mul ((Complex.continuous_conj.measurable.comp hunit_m).pow_const (t - j)))
          exact (ϱ.smooth.continuous.measurable.comp (measurable_fst.div_const d)).mul ((hrad_m.inv.pow_const (t + 1)).mul hL_m)
        have heq : (fun q : ℝ × ℝ => deriv (fun s => multilinKern ϱ d lo hi g' w' (s, q.2)) q.1) =
            fun q => ∫ z in (univ : Set ℝ) ×ˢ Icc (-(2 * hi)) (2 * hi),
              (ϱ.toFun (z.1 / d) * K1 t z) *
                ((∑ s : Fin t, (dxyAux 1 0 (g' s) q - dxyAux 1 0 (g' s) (q - z)) *
                    ∏ r ∈ Finset.univ.erase s, (g' r q - g' r (q - z))) *
                    Set.indicator ((univ : Set ℝ) ×ˢ cylE lo hi) w' (q - z) +
                 (∏ r : Fin t, (g' r q - g' r (q - z))) *
                    Set.indicator ((univ : Set ℝ) ×ˢ cylE lo hi) (dxyAux 1 0 w') (q - z)) :=
          funext fun q => (hasDerivAt_multilinKern_direct ϱ hlo hlt hd hB (fun r => (hg' r).1)
            (fun r => (hg' r).2.1) hMw' hw'_cd hw'_bd q).deriv
        rw [heq]
        have hprod_m : StronglyMeasurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
            (ϱ.toFun (p.2.1 / d) * K1 t p.2) *
              ((∑ s : Fin t, (dxyAux 1 0 (g' s) p.1 - dxyAux 1 0 (g' s) (p.1 - p.2)) *
                  ∏ r ∈ Finset.univ.erase s, (g' r p.1 - g' r (p.1 - p.2))) *
                  Set.indicator ((univ : Set ℝ) ×ˢ cylE lo hi) w' (p.1 - p.2) +
               (∏ r : Fin t, (g' r p.1 - g' r (p.1 - p.2))) *
                  Set.indicator ((univ : Set ℝ) ×ˢ cylE lo hi) (dxyAux 1 0 w') (p.1 - p.2))) :=
          ((hK1_m.comp measurable_snd).mul
            (((Finset.measurable_sum _ fun s _ =>
                (((dxyAux_contDiff (m := 2) (by norm_num) (hg' s).1).continuous.measurable.comp measurable_fst).sub
                  ((dxyAux_contDiff (m := 2) (by norm_num) (hg' s).1).continuous.measurable.comp (measurable_fst.sub measurable_snd))).mul
                (Finset.measurable_prod _ fun r _ =>
                  ((hg' r).1.continuous.measurable.comp measurable_fst).sub
                    ((hg' r).1.continuous.measurable.comp (measurable_fst.sub measurable_snd)))).mul
              ((hw'_cd.continuous.measurable.indicator (MeasurableSet.univ.prod (cylE_measurableSet lo hi))).comp
                (measurable_fst.sub measurable_snd))).add
            ((Finset.measurable_prod _ fun r _ =>
                ((hg' r).1.continuous.measurable.comp measurable_fst).sub
                  ((hg' r).1.continuous.measurable.comp (measurable_fst.sub measurable_snd))).mul
              (((dxyAux_contDiff (m := 1) le_rfl hw'_cd).continuous.measurable.indicator
                (MeasurableSet.univ.prod (cylE_measurableSet lo hi))).comp
                (measurable_fst.sub measurable_snd))))).stronglyMeasurable
        exact hprod_m.integral_prod_right.aestronglyMeasurable
      have hint1 : Integrable (fun q => multilinKern ϱ d lo hi g' w' q * dxyAux (α + 1) 0 ψ q) μ :=
        Integrable.of_bound (hmk_meas.mul (hψ_dxy_cd (α + 1)).continuous.aestronglyMeasurable) (Mmk * Mψa1) (by
          filter_upwards [hae_cyl] with q hq
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul (hMmk q).1 (hMψa1 q hq) (abs_nonneg _) hMmk_nn)
      have hint2 : Integrable (fun q => deriv (fun x => multilinKern ϱ d lo hi g' w' (x, q.2)) q.1 * dxyAux α 0 ψ q) μ :=
        Integrable.of_bound (hdx_meas.mul (hψ_dxy_cd α).continuous.aestronglyMeasurable) (Mmk * Mψa) (by
          filter_upwards [hae_cyl] with q hq
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul (hMmk q).2 (hMψa q hq) (abs_nonneg _) hMmk_nn)
      refine ⟨hint1, ibp_x_cyl_1d hP_pos hlo hlt hmk_hd hcont_dx (fun y => ?_)
        (fun x y => ?_) (fun y => (hψ_dxy_cd (α + 1)).continuous.comp (continuous_id.prodMk continuous_const))
        (fun y => by simpa only [zero_add] using perX_dxyAux (i := α) (j := 0) hψ.2.1 0 y)
        hint1 hint2⟩
      · simpa only [zero_add] using multilinKern_perX ϱ d lo hi P (fun r => (hg' r).2.2) hw'_per (0, y)
      · have hd1 := hasDerivAt_fst_of_contDiff ((hψ_dxy_cd α).of_le (by simp)) (x, y)
        have heq_d : dxyAux 1 0 (dxyAux α 0 ψ) (x, y) = dxyAux (α + 1) 0 ψ (x, y) := by
          rw [dxyAux_succ_left (i := α) (j := 0) (hψ.1.of_le (by simp))]
          exact hd1.deriv.symm
        rwa [heq_d] at hd1
    have hts_ibp : ∀ s : Fin t,
        Integrable (fun q => multilinKern ϱ d lo hi (Function.update g s (dxyAux 1 0 (g s))) wCut q * dxyAux (α + 1) 0 ψ q) μ ∧
        ∫ q, multilinKern ϱ d lo hi (Function.update g s (dxyAux 1 0 (g s))) wCut q * dxyAux (α + 1) 0 ψ q ∂μ =
          -((-1 : ℝ) ^ α * ∫ q, Gs s q * ψ q ∂μ) := fun s => by
      have h1 := hibp_mk (Function.update g s (dxyAux 1 0 (g s))) wCut Mw hMw
        (fun r => ⟨(hg_upd s r).1.of_le (by exact_mod_cast (show 2 ≤ α + 2 by omega)),
          fun l hl => (hg_upd s r).2.1 l (by omega), (hg_upd s r).2.2⟩)
        (hwCut_cd.of_le (by simp)) hwCut_per hwCut_dxy_bd
      exact ⟨h1.1, by rw [h1.2, hGs_wk s ψ hψ]⟩
    have htw_ibp := hibp_mk g (dxyAux 1 0 wCut) Mdw hMdw
      (fun r => ⟨(hg_drop r).1.of_le (by exact_mod_cast (show 2 ≤ α + 2 by omega)),
        fun l hl => (hg_drop r).2.1 l (by omega), (hg_drop r).2.2⟩)
      (hdwCut_cd.of_le (by simp)) (perX_dxyAux hwCut_per) hdwCut_dxy_bd
    have hGs_ψ_int : ∀ s : Fin t, Integrable (fun q => Gs s q * ψ q) μ := fun s => by
      have h1 : Integrable (fun q => |Gs s q| * Mψ0) μ :=
        (((memLp_two_iff_integrable_sq (hGs_m s)).2 (hGs_int s)).integrable one_le_two).norm.mul_const Mψ0
      refine h1.mono' ((hGs_m s).mul hψ.1.continuous.aestronglyMeasurable) ?_
      filter_upwards [hae_cyl] with q hq
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left (by simpa [dxyAux_zero_zero] using hMψ0 q hq) (abs_nonneg _)
    have hGw_ψ_int : Integrable (fun q => Gw q * ψ q) μ := by
      have h1 : Integrable (fun q => |Gw q| * Mψ0) μ :=
        (((memLp_two_iff_integrable_sq hGw_m).2 hGw_int).integrable one_le_two).norm.mul_const Mψ0
      refine h1.mono' (hGw_m.mul hψ.1.continuous.aestronglyMeasurable) ?_
      filter_upwards [hae_cyl] with q hq
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left (by simpa [dxyAux_zero_zero] using hMψ0 q hq) (abs_nonneg _)
    have hlhs_rew : (fun q => deriv (fun x => multilinKern ϱ d lo hi g w (x, q.2)) q.1 * dxyAux (α + 1) 0 ψ q) =
        fun q => (∑ s : Fin t, multilinKern ϱ d lo hi (Function.update g s (dxyAux 1 0 (g s))) wCut q * dxyAux (α + 1) 0 ψ q) +
          multilinKern ϱ d lo hi g (dxyAux 1 0 wCut) q * dxyAux (α + 1) 0 ψ q := by
      ext q; rw [hdx_eq q, add_mul, Finset.sum_mul]
    rw [hlhs_rew, MeasureTheory.integral_add (integrable_finset_sum_aux Finset.univ fun s _ => (hts_ibp s).1) htw_ibp.1,
      MeasureTheory.integral_finsetSum Finset.univ fun s _ => (hts_ibp s).1]
    simp_rw [fun s => (hts_ibp s).2]
    rw [htw_ibp.2, hGw_wk ψ hψ]
    have hrhs_rew : (fun q => G q * ψ q) = fun q => (∑ s : Fin t, Gs s q * ψ q) + Gw q * ψ q := by
      ext q; dsimp only [G]; rw [add_mul, Finset.sum_mul]
    rw [hrhs_rew, MeasureTheory.integral_add (integrable_finset_sum_aux Finset.univ fun s _ => hGs_ψ_int s) hGw_ψ_int,
      MeasureTheory.integral_finsetSum Finset.univ fun s _ => hGs_ψ_int s]
    simp only [Finset.sum_neg_distrib, ← Finset.mul_sum, pow_succ]
    ring

/-- **Master full `(α, β)` weak-derivative bound for `∂_x (multilinKern g w)` when `w` is `IsTestCyl`:**
by induction on `α` (using `dxyAux_succ_left` + 1D `x`-IBP) and then on `β` (using `dxyAux_succ_right` +
`deriv_x_deriv_y_eq` on `ψ` + 1D `x`/`y`-IBP + `hasDerivAt_multilinKern_y_direct`)! -/
private theorem multilinKern_dx_weakDeriv_xy (ϱ : GevreyBump) {lo hi N₀ : ℝ}
    (hlo : 0 < lo) (hlt : lo < hi) (hN₀ : 0 < N₀) :
    ∃ C_ibp : ℝ, 0 < C_ibp ∧
      ∀ {N d : ℝ}, N₀ ≤ N → 4 * (hi + 1) ≤ d →
      ∀ (α β t : ℕ) (g : Fin t → ℝ × ℝ → ℝ) (B : Fin t → ℝ) (w : ℝ × ℝ → ℝ) (W : ℝ),
        0 ≤ W →
        (∀ r, 0 ≤ B r) →
        (∀ r, HasCReg (2 * π * N) (α + β + 2) (B r) (g r)) →
        IsTestCyl (2 * π * N) lo hi w →
        (∀ i ≤ α, ∀ j ≤ β, ∫ a, dxyAux i j w a ^ 2 ∂(cylμ (2 * π * N) lo hi) ≤ W ^ 2) →
        ∃ G : ℝ × ℝ → ℝ,
          AEStronglyMeasurable G (cylμ (2 * π * N) lo hi) ∧
          Integrable (fun a => G a ^ 2) (cylμ (2 * π * N) lo hi) ∧
          ∫ a, G a ^ 2 ∂(cylμ (2 * π * N) lo hi) ≤
            (((t : ℝ) + 1) ^ (α + β) * (C_ibp * ((t : ℝ) + 1) * (4 * (bandRad lo)⁻¹) ^ t * (∏ r : Fin t, B r) * W)) ^ 2 ∧
          ∀ ψ : ℝ × ℝ → ℝ, IsTestCyl (2 * π * N) lo hi ψ →
            ∫ q, deriv (fun x => multilinKern ϱ d lo hi g w (x, q.2)) q.1 * dxyAux α β ψ q ∂(cylμ (2 * π * N) lo hi) =
              (-1 : ℝ) ^ (α + β) * ∫ q, G q * ψ q ∂(cylμ (2 * π * N) lo hi) := by
  obtain ⟨C_ibp, hC_pos, hIBP_x⟩ := multilinKern_dx_weakDeriv_x ϱ hlo hlt hN₀
  refine ⟨C_ibp, hC_pos, fun {N d} hN_ge hd => ?_⟩
  have hN_pos : 0 < N := lt_of_lt_of_le hN₀ hN_ge
  have hP_pos : 0 < 2 * π * N := by positivity
  let P : ℝ := 2 * π * N
  let μ : Measure (ℝ × ℝ) := cylμ P lo hi
  have : IsFiniteMeasure μ := isFiniteMeasure_cylμ hP_pos hlo hlt
  have hhi_pos : 0 < hi := hlo.trans hlt
  have hae_cyl : ∀ᵐ q ∂μ, q ∈ Ioc 0 P ×ˢ cylE lo hi := by
    dsimp only [μ]; rw [cylμ_eq_restrict]
    exact ae_restrict_mem (measurableSet_Ioc.prod (cylE_measurableSet lo hi))
  -- Reusable helper: 1D `x`-IBP on `multilinKern g' w'` for `IsTestCyl w'` and any `C^∞` `P`-periodic `φ`!
  have hibp_mk_x : ∀ (t : ℕ) (g' : Fin t → ℝ × ℝ → ℝ) (B : Fin t → ℝ) (w' φ : ℝ × ℝ → ℝ),
      (∀ r, 0 ≤ B r) → (∀ r, HasCReg P 2 (B r) (g' r)) →
      IsTestCyl P lo hi w' → ContDiff ℝ ∞ φ → (∀ x y, φ (x + P, y) = φ (x, y)) →
      Integrable (fun q => multilinKern ϱ d lo hi g' w' q * deriv (fun x => φ (x, q.2)) q.1) μ ∧
      Integrable (fun q => deriv (fun x => multilinKern ϱ d lo hi g' w' (x, q.2)) q.1 * φ q) μ ∧
      ∫ q, multilinKern ϱ d lo hi g' w' q * deriv (fun x => φ (x, q.2)) q.1 ∂μ =
        -∫ q, deriv (fun x => multilinKern ϱ d lo hi g' w' (x, q.2)) q.1 * φ q ∂μ := by
    intro t g' B w' φ hB hg' hw' hφ_cd hφ_per
    let w'₀ := Set.indicator ((univ : Set ℝ) ×ˢ cylE lo hi) w'
    obtain ⟨hw'₀_cd, hw'₀_per, _, hw'₀_dxy, hw'₀_bdd⟩ := isTestCyl_zeroExt_props hP_pos hlo hlt hw'
    obtain ⟨M0, hM0_nn, hM0⟩ := hw'₀_bdd 0
    obtain ⟨M1, hM1_nn, hM1⟩ := hw'₀_bdd 1
    let Mw' : ℝ := max M0 M1
    have hMw' : 0 ≤ Mw' := le_trans hM0_nn (le_max_left _ _)
    have hw'₀_bd : ∀ q : ℝ × ℝ, |w'₀ q| ≤ Mw' ∧ |dxyAux 1 0 w'₀ q| ≤ Mw' := fun q =>
      ⟨by have := hM0 q; rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at this; exact this.trans (le_max_left _ _),
       by have h1 : dxyAux 1 0 w'₀ q = fderiv ℝ w'₀ q (1, 0) := by dsimp only [dxyAux]; rw [iteratedFDeriv_one_apply]; congr 1
          rw [h1, ← Real.norm_eq_abs]
          calc ‖fderiv ℝ w'₀ q (1, 0)‖ ≤ ‖fderiv ℝ w'₀ q‖ * ‖((1 : ℝ), (0 : ℝ))‖ := (fderiv ℝ w'₀ q).le_opNorm _
            _ ≤ M1 * 1 := by rw [show ‖((1 : ℝ), (0 : ℝ))‖ = 1 by simp [Prod.norm_def]]; have := hM1 q; rw [norm_iteratedFDeriv_one] at this; exact mul_le_mul_of_nonneg_right this zero_le_one
            _ ≤ Mw' := by linarith [le_max_right M0 M1]⟩
    have hmk_eq : multilinKern ϱ d lo hi g' w'₀ = multilinKern ϱ d lo hi g' w' := by
      ext a; unfold multilinKern
      refine setIntegral_congr_fun (MeasurableSet.univ.prod measurableSet_Icc) fun z _ => ?_
      congr 1; dsimp only [w'₀]; rw [Set.indicator_indicator, Set.inter_self]
    obtain ⟨hcont_dx, Mmk, hMmk_nn, hMmk⟩ :=
      multilinKern_dx_continuous_x_and_bdd ϱ hlo hlt hd hB (fun r => (hg' r).1) (fun r => (hg' r).2.1)
        hMw' (hw'₀_cd.of_le (by simp)) hw'₀_bd
    rw [hmk_eq] at hcont_dx hMmk
    have hmk_hd : ∀ x y, HasDerivAt (fun s => multilinKern ϱ d lo hi g' w' (s, y))
        (deriv (fun s => multilinKern ϱ d lo hi g' w' (s, y)) x) x := fun x y => by
      have h := hasDerivAt_multilinKern_direct ϱ hlo hlt hd hB (fun r => (hg' r).1) (fun r => (hg' r).2.1)
        hMw' (hw'₀_cd.of_le (by simp)) hw'₀_bd (x, y)
      rw [hmk_eq] at h; exact h.congr_deriv h.deriv.symm
    have hrad_m : Measurable rad :=
      Real.continuous_sqrt.measurable.comp ((measurable_fst.pow_const 2).add (measurable_snd.pow_const 2))
    have hK1_m : Measurable (fun z => ϱ.toFun (z.1 / d) * K1 t z) := by
      have hunit_m : Measurable unitDir := by
        unfold unitDir
        exact ((Complex.continuous_ofReal.comp continuous_snd.neg).add
          (continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst))).measurable.div
          (Complex.continuous_ofReal.measurable.comp hrad_m)
      have hL_m : Measurable (Lpoly t) := by
        unfold Lpoly; refine Finset.measurable_sum _ fun j _ => measurable_const.mul ?_
        exact Complex.continuous_re.measurable.comp
          ((hunit_m.pow_const j).mul ((Complex.continuous_conj.measurable.comp hunit_m).pow_const (t - j)))
      exact (ϱ.smooth.continuous.measurable.comp (measurable_fst.div_const d)).mul ((hrad_m.inv.pow_const (t + 1)).mul hL_m)
    have hmk_meas : AEStronglyMeasurable (multilinKern ϱ d lo hi g' w') μ := by
      rw [← hmk_eq]
      exact ((((hK1_m.comp measurable_snd).mul (Finset.measurable_prod _ fun r _ =>
        ((hg' r).1.continuous.measurable.comp measurable_fst).sub
          ((hg' r).1.continuous.measurable.comp (measurable_fst.sub measurable_snd)))).mul
        ((hw'₀_cd.continuous.measurable.indicator (MeasurableSet.univ.prod (cylE_measurableSet lo hi))).comp
          (measurable_fst.sub measurable_snd))).stronglyMeasurable).integral_prod_right.aestronglyMeasurable
    have hdx_meas : AEStronglyMeasurable (fun q => deriv (fun s => multilinKern ϱ d lo hi g' w' (s, q.2)) q.1) μ := by
      have heq : (fun q : ℝ × ℝ => deriv (fun s => multilinKern ϱ d lo hi g' w' (s, q.2)) q.1) =
          fun q => ∫ z in (univ : Set ℝ) ×ˢ Icc (-(2 * hi)) (2 * hi),
            (ϱ.toFun (z.1 / d) * K1 t z) *
              ((∑ s : Fin t, (dxyAux 1 0 (g' s) q - dxyAux 1 0 (g' s) (q - z)) *
                  ∏ r ∈ Finset.univ.erase s, (g' r q - g' r (q - z))) *
                  Set.indicator ((univ : Set ℝ) ×ˢ cylE lo hi) w'₀ (q - z) +
               (∏ r : Fin t, (g' r q - g' r (q - z))) *
                  Set.indicator ((univ : Set ℝ) ×ˢ cylE lo hi) (dxyAux 1 0 w'₀) (q - z)) :=
        funext fun q => by
          rw [← hmk_eq]
          exact (hasDerivAt_multilinKern_direct ϱ hlo hlt hd hB (fun r => (hg' r).1)
            (fun r => (hg' r).2.1) hMw' (hw'₀_cd.of_le (by simp)) hw'₀_bd q).deriv
      rw [heq]
      exact (((hK1_m.comp measurable_snd).mul
        (((Finset.measurable_sum _ fun s _ =>
            (((dxyAux_contDiff (m := 2) (by norm_num) (hg' s).1).continuous.measurable.comp measurable_fst).sub
              ((dxyAux_contDiff (m := 2) (by norm_num) (hg' s).1).continuous.measurable.comp (measurable_fst.sub measurable_snd))).mul
            (Finset.measurable_prod _ fun r _ =>
              ((hg' r).1.continuous.measurable.comp measurable_fst).sub
                ((hg' r).1.continuous.measurable.comp (measurable_fst.sub measurable_snd)))).mul
          ((hw'₀_cd.continuous.measurable.indicator (MeasurableSet.univ.prod (cylE_measurableSet lo hi))).comp
            (measurable_fst.sub measurable_snd))).add
        ((Finset.measurable_prod _ fun r _ =>
            ((hg' r).1.continuous.measurable.comp measurable_fst).sub
              ((hg' r).1.continuous.measurable.comp (measurable_fst.sub measurable_snd))).mul
          (((dxyAux_contDiff (m := 1) le_rfl (hw'₀_cd.of_le (by simp))).continuous.measurable.indicator
            (MeasurableSet.univ.prod (cylE_measurableSet lo hi))).comp
            (measurable_fst.sub measurable_snd))))).stronglyMeasurable).integral_prod_right.aestronglyMeasurable
    have hφ'_eq : (fun q : ℝ × ℝ => deriv (fun x => φ (x, q.2)) q.1) = dxyAux 1 0 φ :=
      funext fun q => (hasDerivAt_fst_of_contDiff (hφ_cd.of_le (by simp)) q).deriv
    have hφ'_cd : ContDiff ℝ ∞ (fun q : ℝ × ℝ => deriv (fun x => φ (x, q.2)) q.1) := by
      rw [hφ'_eq]
      let ev : ContinuousMultilinearMap ℝ (fun _ : Fin 1 => ℝ × ℝ) ℝ →L[ℝ] ℝ :=
        ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 => ℝ × ℝ) ℝ (fun _ => (1, 0))
      have heq : dxyAux 1 0 φ = ev ∘ iteratedFDeriv ℝ 1 φ := by
        ext p; dsimp only [dxyAux, ev, Function.comp_apply, ContinuousMultilinearMap.apply_apply]
        congr 1; funext j; simp
      rw [heq]; exact ev.contDiff.comp (hφ_cd.iteratedFDeriv_right (by simp))
    obtain ⟨Mφ, hMφ⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
      (s := Icc 0 P ×ˢ Icc (-hi) hi) hφ_cd.continuous.continuousOn
    obtain ⟨Mφ', hMφ'⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
      (s := Icc 0 P ×ˢ Icc (-hi) hi) hφ'_cd.continuous.continuousOn
    have hint1 : Integrable (fun q => multilinKern ϱ d lo hi g' w' q * deriv (fun x => φ (x, q.2)) q.1) μ :=
      Integrable.of_bound (hmk_meas.mul hφ'_cd.continuous.aestronglyMeasurable) (Mmk * max Mφ' 0) (by
        filter_upwards [hae_cyl] with q hq
        have hq' : q ∈ Icc 0 P ×ˢ Icc (-hi) hi := ⟨⟨hq.1.1.le, hq.1.2⟩, by
          rcases hq.2 with h | h <;> exact ⟨by linarith [h.1], by linarith [h.2]⟩⟩
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hMmk q).1 ((by simpa [Real.norm_eq_abs] using hMφ' q hq' : |deriv (fun x => φ (x, q.2)) q.1| ≤ Mφ').trans (le_max_left _ _))
          (abs_nonneg _) hMmk_nn)
    have hint2 : Integrable (fun q => deriv (fun x => multilinKern ϱ d lo hi g' w' (x, q.2)) q.1 * φ q) μ :=
      Integrable.of_bound (hdx_meas.mul hφ_cd.continuous.aestronglyMeasurable) (Mmk * max Mφ 0) (by
        filter_upwards [hae_cyl] with q hq
        have hq' : q ∈ Icc 0 P ×ˢ Icc (-hi) hi := ⟨⟨hq.1.1.le, hq.1.2⟩, by
          rcases hq.2 with h | h <;> exact ⟨by linarith [h.1], by linarith [h.2]⟩⟩
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hMmk q).2 ((by simpa [Real.norm_eq_abs] using hMφ q hq' : |φ q| ≤ Mφ).trans (le_max_left _ _))
          (abs_nonneg _) hMmk_nn)
    refine ⟨hint1, hint2, ibp_x_cyl_1d hP_pos hlo hlt hmk_hd hcont_dx (fun y => ?_)
      (fun x y => by
        have h := hasDerivAt_fst_of_contDiff (hφ_cd.of_le (by simp)) (x, y)
        exact h.congr_deriv h.deriv.symm)
      (fun y => hφ'_cd.continuous.comp (continuous_id.prodMk continuous_const))
      (fun y => by simpa only [zero_add] using hφ_per 0 y)
      hint1 hint2⟩
    simpa only [zero_add] using multilinKern_perX ϱ d lo hi P (fun r => (hg' r).2.2) hw'.2.1 (0, y)
  -- First prove the `α = 0` case by induction on `β`!
  have hbase_beta : ∀ (β t : ℕ) (g : Fin t → ℝ × ℝ → ℝ) (B : Fin t → ℝ) (w : ℝ × ℝ → ℝ) (W : ℝ),
      0 ≤ W → (∀ r, 0 ≤ B r) → (∀ r, HasCReg P (β + 2) (B r) (g r)) →
      IsTestCyl P lo hi w →
      (∀ j ≤ β, ∫ a, dxyAux 0 j w a ^ 2 ∂μ ≤ W ^ 2) →
      ∃ G : ℝ × ℝ → ℝ,
        AEStronglyMeasurable G μ ∧ Integrable (fun a => G a ^ 2) μ ∧
        ∫ a, G a ^ 2 ∂μ ≤
          (((t : ℝ) + 1) ^ β * (C_ibp * ((t : ℝ) + 1) * (4 * (bandRad lo)⁻¹) ^ t * (∏ r : Fin t, B r) * W)) ^ 2 ∧
        ∀ ψ : ℝ × ℝ → ℝ, IsTestCyl P lo hi ψ →
          ∫ q, deriv (fun x => multilinKern ϱ d lo hi g w (x, q.2)) q.1 * dxyAux 0 β ψ q ∂μ =
            (-1 : ℝ) ^ β * ∫ q, G q * ψ q ∂μ := by
    intro β
    induction β with
    | zero =>
      intro t g B w W hW hB hg hw hw_L2
      exact hIBP_x hN_ge hd 0 t g B w W hW hB hg hw.1 hw.2.1 (fun k hk => by
        have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
        subst hk0; exact hw_L2 0 le_rfl)
    | succ β ihb =>
      intro t g B w W hW hB hg hw hw_L2
      have hg_upd : ∀ s : Fin t, ∀ r : Fin t, HasCReg P (β + 2) (B r) (Function.update g s (dxyAux 0 1 (g s)) r) := by
        intro s r
        by_cases hrs : r = s
        · subst hrs; simp only [Function.update_self]; exact HasCReg_dxy01 (hg r)
        · simp only [Function.update_of_ne hrs]
          exact ⟨(hg r).1.of_le (by exact_mod_cast (show β + 2 ≤ β + 1 + 2 by omega)),
            fun l hl => (hg r).2.1 l (by omega), (hg r).2.2⟩
      have hg_drop : ∀ r : Fin t, HasCReg P (β + 2) (B r) (g r) := fun r =>
        ⟨(hg r).1.of_le (by exact_mod_cast (show β + 2 ≤ β + 1 + 2 by omega)),
          fun l hl => (hg r).2.1 l (by omega), (hg r).2.2⟩
      have hdw_test : IsTestCyl P lo hi (dxyAux 0 1 w) := (isTestCyl_zeroExt_props hP_pos hlo hlt hw).2.2.1 0 1
      have hdw_L2 : ∀ j ≤ β, ∫ a, dxyAux 0 j (dxyAux 0 1 w) a ^ 2 ∂μ ≤ W ^ 2 := fun j hj => by
        have heq : ∀ a : ℝ × ℝ, dxyAux 0 j (dxyAux 0 1 w) a = dxyAux 0 (j + 1) w a := fun a => by
          clear * - hw hdw_test
          induction j generalizing a with
          | zero => simp [dxyAux_zero_zero]
          | succ m ihm =>
            rw [dxyAux_succ_right (j := m) (hdw_test.1.of_le (by simp)),
              dxyAux_succ_right (j := m + 1) (hw.1.of_le (by simp))]
            congr 1; ext y; exact ihm (a.1, y)
        simp_rw [heq]; exact hw_L2 (j + 1) (by omega)
      have hIH_s : ∀ s : Fin t, ∃ G : ℝ × ℝ → ℝ,
          AEStronglyMeasurable G μ ∧ Integrable (fun a => G a ^ 2) μ ∧
          ∫ a, G a ^ 2 ∂μ ≤
            (((t : ℝ) + 1) ^ β * (C_ibp * ((t : ℝ) + 1) * (4 * (bandRad lo)⁻¹) ^ t * (∏ r : Fin t, B r) * W)) ^ 2 ∧
          ∀ ψ : ℝ × ℝ → ℝ, IsTestCyl P lo hi ψ →
            ∫ q, deriv (fun x => multilinKern ϱ d lo hi (Function.update g s (dxyAux 0 1 (g s))) w (x, q.2)) q.1 *
                dxyAux 0 β ψ q ∂μ =
              (-1 : ℝ) ^ β * ∫ q, G q * ψ q ∂μ := fun s =>
        ihb t (Function.update g s (dxyAux 0 1 (g s))) B w W hW hB (hg_upd s) hw (fun j hj => hw_L2 j (by omega))
      choose Gs hGs_m hGs_int hGs_L2 hGs_wk using hIH_s
      obtain ⟨Gw, hGw_m, hGw_int, hGw_L2, hGw_wk⟩ := ihb t g B (dxyAux 0 1 w) W hW hB hg_drop hdw_test hdw_L2
      let G : ℝ × ℝ → ℝ := fun a => (∑ s : Fin t, Gs s a) + Gw a
      let M0_bd : ℝ := ((t : ℝ) + 1) ^ β * (C_ibp * ((t : ℝ) + 1) * (4 * (bandRad lo)⁻¹) ^ t * (∏ r : Fin t, B r) * W)
      have hB_prod_nn : 0 ≤ ∏ r : Fin t, B r := Finset.prod_nonneg fun r _ => hB r
      have hr₀_pos : 0 < bandRad lo := bandRad_pos hlo
      have hM0_nn : 0 ≤ M0_bd := by dsimp only [M0_bd]; positivity
      have hsum_s := integral_sq_finset_sum_le (Finset.univ : Finset (Fin t)) (F := Gs) (B := fun _ => M0_bd)
        (fun _ _ => hM0_nn) (fun s _ => hGs_int s) (fun s _ => hGs_m s) (fun s _ => hGs_L2 s)
      have hsum_s_bd : ∫ a, (∑ s : Fin t, Gs s a) ^ 2 ∂μ ≤ ((t : ℝ) * M0_bd) ^ 2 := by
        simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using hsum_s.2
      have hG_add := integral_sq_add_le (mul_nonneg (Nat.cast_nonneg t) hM0_nn) hM0_nn
        (aestronglyMeasurable_finset_sum_aux Finset.univ fun s _ => hGs_m s) hGw_m hsum_s.1 hGw_int hsum_s_bd hGw_L2
      have hG_m : AEStronglyMeasurable G μ :=
        (aestronglyMeasurable_finset_sum_aux Finset.univ fun s _ => hGs_m s).add hGw_m
      refine ⟨G, hG_m, hG_add.1, hG_add.2.trans_eq (by dsimp only [M0_bd]; rw [pow_succ']; ring), fun ψ hψ => ?_⟩
      have hg_2 : ∀ r, HasCReg P 2 (B r) (g r) := fun r =>
        ⟨(hg r).1.of_le (by exact_mod_cast (show 2 ≤ β + 1 + 2 by omega)),
          fun l hl => (hg r).2.1 l (by omega), (hg r).2.2⟩
      have hψb_test : IsTestCyl P lo hi (dxyAux 0 β ψ) := (isTestCyl_zeroExt_props hP_pos hlo hlt hψ).2.2.1 0 β
      have hψb1_test : IsTestCyl P lo hi (dxyAux 0 (β + 1) ψ) := (isTestCyl_zeroExt_props hP_pos hlo hlt hψ).2.2.1 0 (β + 1)
      -- Step 1: 1D `x`-IBP moving `deriv_x` from `M(g; w)` onto `dxyAux 0 (β + 1) ψ`!
      have hstep1 := hibp_mk_x t g B w (dxyAux 0 (β + 1) ψ) hB hg_2 hw hψb1_test.1 hψb1_test.2.1
      -- Step 2: `deriv_x (dxyAux 0 (β + 1) ψ) = deriv_y (deriv_x (dxyAux 0 β ψ))` by `isSymmSndFDerivAt`!
      let φ : ℝ × ℝ → ℝ := fun q => deriv (fun x => dxyAux 0 β ψ (x, q.2)) q.1
      have hφ_eq_dxy : φ = dxyAux 1 0 (dxyAux 0 β ψ) :=
        funext fun q => (hasDerivAt_fst_of_contDiff (hψb_test.1.of_le (by simp)) q).deriv
      have hφ_test : IsTestCyl P lo hi φ := by
        rw [hφ_eq_dxy]; exact (isTestCyl_zeroExt_props hP_pos hlo hlt hψb_test).2.2.1 1 0
      have hcomm : ∀ q : ℝ × ℝ, deriv (fun x => dxyAux 0 (β + 1) ψ (x, q.2)) q.1 =
          deriv (fun y => φ (q.1, y)) q.2 := fun q => by
        have h1 : (fun x => dxyAux 0 (β + 1) ψ (x, q.2)) = fun x => deriv (fun y => dxyAux 0 β ψ (x, y)) q.2 :=
          funext fun x => dxyAux_succ_right (j := β) (hψ.1.of_le (by simp)) (x, q.2)
        rw [h1]; exact deriv_x_deriv_y_eq hψb_test.1 q
      -- Step 3: 1D `y`-IBP moving `deriv_y` from `φ` onto `M(g; w)`!
      let My : ℝ × ℝ → ℝ := fun a =>
        (∑ s : Fin t, multilinKern ϱ d lo hi (Function.update g s (dxyAux 0 1 (g s))) w a) +
        multilinKern ϱ d lo hi g (dxyAux 0 1 w) a
      have hMy_int_s : ∀ s : Fin t,
          Integrable (fun q => multilinKern ϱ d lo hi (Function.update g s (dxyAux 0 1 (g s))) w q * φ q) μ ∧
          ∫ q, multilinKern ϱ d lo hi (Function.update g s (dxyAux 0 1 (g s))) w q * φ q ∂μ =
            -((-1 : ℝ) ^ β * ∫ q, Gs s q * ψ q ∂μ) := fun s => by
        have h1 := hibp_mk_x t (Function.update g s (dxyAux 0 1 (g s))) B w (dxyAux 0 β ψ) hB
          (fun r => ⟨(hg_upd s r).1.of_le (by exact_mod_cast (show 2 ≤ β + 2 by omega)),
            fun l hl => (hg_upd s r).2.1 l (by omega), (hg_upd s r).2.2⟩) hw hψb_test.1 hψb_test.2.1
        exact ⟨h1.1, by rw [h1.2.2, hGs_wk s ψ hψ]⟩
      have hMy_int_w := hibp_mk_x t g B (dxyAux 0 1 w) (dxyAux 0 β ψ) hB
        (fun r => ⟨(hg_drop r).1.of_le (by exact_mod_cast (show 2 ≤ β + 2 by omega)),
          fun l hl => (hg_drop r).2.1 l (by omega), (hg_drop r).2.2⟩) hdw_test hψb_test.1 hψb_test.2.1
      have hMy_φ_int : Integrable (fun q => My q * φ q) μ := by
        have heq : (fun q => My q * φ q) =
            fun q => (∑ s : Fin t, multilinKern ϱ d lo hi (Function.update g s (dxyAux 0 1 (g s))) w q * φ q) +
              multilinKern ϱ d lo hi g (dxyAux 0 1 w) q * φ q := by
          ext q; dsimp only [My]; rw [add_mul, Finset.sum_mul]
        rw [heq]; exact (integrable_finset_sum_aux Finset.univ fun s _ => (hMy_int_s s).1).add hMy_int_w.1
      have hφ_dy_eq : (fun q : ℝ × ℝ => deriv (fun y => φ (q.1, y)) q.2) = dxyAux 0 1 φ :=
        funext fun q => (hasDerivAt_snd_of_contDiff (hφ_test.1.of_le (by simp)) q).deriv
      have hφ_dy_cd : ContDiff ℝ ∞ (fun q : ℝ × ℝ => deriv (fun y => φ (q.1, y)) q.2) := by
        rw [hφ_dy_eq]; exact ((isTestCyl_zeroExt_props hP_pos hlo hlt hφ_test).2.2.1 0 1).1
      have hstep3 : ∫ q, multilinKern ϱ d lo hi g w q * deriv (fun y => φ (q.1, y)) q.2 ∂μ =
          -∫ q, My q * φ q ∂μ := by
        refine ibp_y_cyl_1d hP_pos hlo hlt
          (fun x y => hasDerivAt_multilinKern_y_direct ϱ hP_pos hlo hlt hd hB (fun r => (hg_2 r).1) (fun r => (hg_2 r).2.1) hw (x, y))
          (fun x => multilinKern_dy_continuous_y ϱ hP_pos hlo hlt hd hB (fun r => (hg_2 r).1) (fun r => (hg_2 r).2.1) hw x)
          (fun x y => by have h := hasDerivAt_snd_of_contDiff (hφ_test.1.of_le (by simp)) (x, y); exact h.congr_deriv h.deriv.symm)
          (fun x => hφ_dy_cd.continuous.comp (continuous_const.prodMk continuous_id))
          (fun x => by
            obtain ⟨_, _, δφ, hδφ, hφz⟩ := hφ_test
            exact ⟨hφz (x, -hi) (Or.inr (by rw [abs_neg, abs_of_pos hhi_pos]; linarith)),
              hφz (x, -lo) (Or.inl (by rw [abs_neg, abs_of_pos hlo]; linarith)),
              hφz (x, lo) (Or.inl (by rw [abs_of_pos hlo]; linarith)),
              hφz (x, hi) (Or.inr (by rw [abs_of_pos hhi_pos]; linarith))⟩)
          (by simpa only [← hcomm] using hstep1.1) hMy_φ_int
      -- Combine Steps 1, 2, 3 and IH!
      have hGs_ψ_int : ∀ s : Fin t, Integrable (fun q => Gs s q * ψ q) μ := fun s => by
        obtain ⟨Mψ, hMψ⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
          (s := Icc 0 P ×ˢ Icc (-hi) hi) hψ.1.continuous.continuousOn
        have h1 : Integrable (fun q => |Gs s q| * max Mψ 0) μ :=
          (((memLp_two_iff_integrable_sq (hGs_m s)).2 (hGs_int s)).integrable one_le_two).norm.mul_const _
        refine h1.mono' ((hGs_m s).mul hψ.1.continuous.aestronglyMeasurable) ?_
        filter_upwards [hae_cyl] with q hq
        have hq' : q ∈ Icc 0 P ×ˢ Icc (-hi) hi := ⟨⟨hq.1.1.le, hq.1.2⟩, by
          rcases hq.2 with h | h <;> exact ⟨by linarith [h.1], by linarith [h.2]⟩⟩
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_left ((by simpa [Real.norm_eq_abs] using hMψ q hq' : |ψ q| ≤ Mψ).trans (le_max_left _ _)) (abs_nonneg _)
      have hGw_ψ_int : Integrable (fun q => Gw q * ψ q) μ := by
        obtain ⟨Mψ, hMψ⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
          (s := Icc 0 P ×ˢ Icc (-hi) hi) hψ.1.continuous.continuousOn
        have h1 : Integrable (fun q => |Gw q| * max Mψ 0) μ :=
          (((memLp_two_iff_integrable_sq hGw_m).2 hGw_int).integrable one_le_two).norm.mul_const _
        refine h1.mono' (hGw_m.mul hψ.1.continuous.aestronglyMeasurable) ?_
        filter_upwards [hae_cyl] with q hq
        have hq' : q ∈ Icc 0 P ×ˢ Icc (-hi) hi := ⟨⟨hq.1.1.le, hq.1.2⟩, by
          rcases hq.2 with h | h <;> exact ⟨by linarith [h.1], by linarith [h.2]⟩⟩
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_left ((by simpa [Real.norm_eq_abs] using hMψ q hq' : |ψ q| ≤ Mψ).trans (le_max_left _ _)) (abs_nonneg _)
      have hMy_eval : ∫ q, My q * φ q ∂μ =
          (∑ s : Fin t, -((-1 : ℝ) ^ β * ∫ q, Gs s q * ψ q ∂μ)) + -((-1 : ℝ) ^ β * ∫ q, Gw q * ψ q ∂μ) := by
        have heq : (fun q => My q * φ q) =
            fun q => (∑ s : Fin t, multilinKern ϱ d lo hi (Function.update g s (dxyAux 0 1 (g s))) w q * φ q) +
              multilinKern ϱ d lo hi g (dxyAux 0 1 w) q * φ q := by
          ext q; dsimp only [My]; rw [add_mul, Finset.sum_mul]
        rw [heq, MeasureTheory.integral_add (integrable_finset_sum_aux Finset.univ fun s _ => (hMy_int_s s).1) hMy_int_w.1,
          MeasureTheory.integral_finsetSum Finset.univ fun s _ => (hMy_int_s s).1]
        simp_rw [fun s => (hMy_int_s s).2, hMy_int_w.2.2, hGw_wk ψ hψ]
      have hG_eval : ∫ q, G q * ψ q ∂μ = (∑ s : Fin t, ∫ q, Gs s q * ψ q ∂μ) + ∫ q, Gw q * ψ q ∂μ := by
        have heq : (fun q => G q * ψ q) = fun q => (∑ s : Fin t, Gs s q * ψ q) + Gw q * ψ q := by
          ext q; dsimp only [G]; rw [add_mul, Finset.sum_mul]
        rw [heq, MeasureTheory.integral_add (integrable_finset_sum_aux Finset.univ fun s _ => hGs_ψ_int s) hGw_ψ_int,
          MeasureTheory.integral_finsetSum Finset.univ fun s _ => hGs_ψ_int s]
      have hchain : ∫ q, deriv (fun x => multilinKern ϱ d lo hi g w (x, q.2)) q.1 * dxyAux 0 (β + 1) ψ q ∂μ =
          ∫ q, My q * φ q ∂μ := by
        have h1 := hstep1.2.2
        have h2 : ∫ q, multilinKern ϱ d lo hi g w q * deriv (fun x => dxyAux 0 (β + 1) ψ (x, q.2)) q.1 ∂μ =
            ∫ q, multilinKern ϱ d lo hi g w q * deriv (fun y => φ (q.1, y)) q.2 ∂μ := by
          refine integral_congr_ae (Eventually.of_forall fun q => by dsimp only; rw [hcomm q])
        linarith [h1, h2, hstep3]
      rw [hchain, hMy_eval, hG_eval]
      simp only [Finset.sum_neg_distrib, ← Finset.mul_sum, pow_succ]
      ring
  -- Now prove for ALL `(α, β)` by induction on `α`!
  intro α
  induction α with
  | zero =>
    intro β t g B w W hW hB hg hw hw_L2
    simpa only [Nat.zero_add] using hbase_beta β t g B w W hW hB (by simpa only [Nat.zero_add] using hg) hw (fun j hj => hw_L2 0 le_rfl j hj)
  | succ α iha =>
    intro β t g B w W hW hB hg hw hw_L2
    have hg_upd : ∀ s : Fin t, ∀ r : Fin t, HasCReg P (α + β + 2) (B r) (Function.update g s (dxyAux 1 0 (g s)) r) := by
      intro s r
      by_cases hrs : r = s
      · subst hrs; simp only [Function.update_self]
        exact HasCReg_dxy10 (by simpa only [show α + 1 + β + 2 = α + β + 2 + 1 by omega] using hg r)
      · simp only [Function.update_of_ne hrs]
        exact ⟨(hg r).1.of_le (by exact_mod_cast (show α + β + 2 ≤ α + 1 + β + 2 by omega)),
          fun l hl => (hg r).2.1 l (by omega), (hg r).2.2⟩
    have hg_drop : ∀ r : Fin t, HasCReg P (α + β + 2) (B r) (g r) := fun r =>
      ⟨(hg r).1.of_le (by exact_mod_cast (show α + β + 2 ≤ α + 1 + β + 2 by omega)),
        fun l hl => (hg r).2.1 l (by omega), (hg r).2.2⟩
    have hdw_test : IsTestCyl P lo hi (dxyAux 1 0 w) := (isTestCyl_zeroExt_props hP_pos hlo hlt hw).2.2.1 1 0
    have hdw_L2 : ∀ i ≤ α, ∀ j ≤ β, ∫ a, dxyAux i j (dxyAux 1 0 w) a ^ 2 ∂μ ≤ W ^ 2 := fun i hi j hj => by
      have heq : ∀ a : ℝ × ℝ, dxyAux i j (dxyAux 1 0 w) a = dxyAux (i + 1) j w a := fun a => by
        clear * - hw hdw_test hP_pos hlo hlt
        induction i generalizing a with
        | zero =>
          induction j generalizing a with
          | zero => simp [dxyAux_zero_zero]
          | succ m ihm =>
            rw [dxyAux_succ_right (j := m) (hdw_test.1.of_le (by simp)),
              dxyAux_succ_left (i := 0) (j := m + 1) (hw.1.of_le (by simp))]
            have h1 : (fun y => dxyAux 0 m (dxyAux 1 0 w) (a.1, y)) = fun y => deriv (fun x => dxyAux 0 m w (x, y)) a.1 :=
              funext fun y => by
                rw [ihm (a.1, y), dxyAux_succ_left (i := 0) (j := m) (hw.1.of_le (by simp))]
            have h2 : (fun x => dxyAux 0 (m + 1) w (x, a.2)) = fun x => deriv (fun y => dxyAux 0 m w (x, y)) a.2 :=
              funext fun x => dxyAux_succ_right (j := m) (hw.1.of_le (by simp)) (x, a.2)
            rw [h1, h2]
            exact (deriv_x_deriv_y_eq ((isTestCyl_zeroExt_props hP_pos hlo hlt hw).2.2.1 0 m).1 a).symm
        | succ k ihk =>
          rw [dxyAux_succ_left (i := k) (j := j) (hdw_test.1.of_le (by simp)),
            dxyAux_succ_left (i := k + 1) (j := j) (hw.1.of_le (by simp))]
          congr 1; ext x; exact ihk (x, a.2)
      simp_rw [heq]; exact hw_L2 (i + 1) (by omega) j hj
    have hIH_s : ∀ s : Fin t, ∃ G : ℝ × ℝ → ℝ,
        AEStronglyMeasurable G μ ∧ Integrable (fun a => G a ^ 2) μ ∧
        ∫ a, G a ^ 2 ∂μ ≤
          (((t : ℝ) + 1) ^ (α + β) * (C_ibp * ((t : ℝ) + 1) * (4 * (bandRad lo)⁻¹) ^ t * (∏ r : Fin t, B r) * W)) ^ 2 ∧
        ∀ ψ : ℝ × ℝ → ℝ, IsTestCyl P lo hi ψ →
          ∫ q, deriv (fun x => multilinKern ϱ d lo hi (Function.update g s (dxyAux 1 0 (g s))) w (x, q.2)) q.1 *
              dxyAux α β ψ q ∂μ =
            (-1 : ℝ) ^ (α + β) * ∫ q, G q * ψ q ∂μ := fun s =>
      iha β t (Function.update g s (dxyAux 1 0 (g s))) B w W hW hB (hg_upd s) hw (fun i hi j hj => hw_L2 i (by omega) j hj)
    choose Gs hGs_m hGs_int hGs_L2 hGs_wk using hIH_s
    obtain ⟨Gw, hGw_m, hGw_int, hGw_L2, hGw_wk⟩ := iha β t g B (dxyAux 1 0 w) W hW hB hg_drop hdw_test hdw_L2
    let G : ℝ × ℝ → ℝ := fun a => (∑ s : Fin t, Gs s a) + Gw a
    let M0_bd : ℝ := ((t : ℝ) + 1) ^ (α + β) * (C_ibp * ((t : ℝ) + 1) * (4 * (bandRad lo)⁻¹) ^ t * (∏ r : Fin t, B r) * W)
    have hB_prod_nn : 0 ≤ ∏ r : Fin t, B r := Finset.prod_nonneg fun r _ => hB r
    have hr₀_pos : 0 < bandRad lo := bandRad_pos hlo
    have hM0_nn : 0 ≤ M0_bd := by dsimp only [M0_bd]; positivity
    have hsum_s := integral_sq_finset_sum_le (Finset.univ : Finset (Fin t)) (F := Gs) (B := fun _ => M0_bd)
      (fun _ _ => hM0_nn) (fun s _ => hGs_int s) (fun s _ => hGs_m s) (fun s _ => hGs_L2 s)
    have hsum_s_bd : ∫ a, (∑ s : Fin t, Gs s a) ^ 2 ∂μ ≤ ((t : ℝ) * M0_bd) ^ 2 := by
      simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using hsum_s.2
    have hG_add := integral_sq_add_le (mul_nonneg (Nat.cast_nonneg t) hM0_nn) hM0_nn
      (aestronglyMeasurable_finset_sum_aux Finset.univ fun s _ => hGs_m s) hGw_m hsum_s.1 hGw_int hsum_s_bd hGw_L2
    have hG_m : AEStronglyMeasurable G μ :=
      (aestronglyMeasurable_finset_sum_aux Finset.univ fun s _ => hGs_m s).add hGw_m
    refine ⟨G, hG_m, hG_add.1, hG_add.2.trans_eq (by dsimp only [M0_bd]; rw [show α + 1 + β = (α + β) + 1 by omega, pow_succ']; ring), fun ψ hψ => ?_⟩
    -- Expand `deriv_x M(g; w)` via `hasDerivAt_multilinKern_sum` (on `w₀`) + 1D `x`-IBP (`hibp_mk_x`)!
    let w₀ := Set.indicator ((univ : Set ℝ) ×ˢ cylE lo hi) w
    obtain ⟨hw₀_cd, _, _, hw₀_dxy, hw₀_bdd⟩ := isTestCyl_zeroExt_props hP_pos hlo hlt hw
    obtain ⟨M0, hM0_nn', hM0⟩ := hw₀_bdd 0
    obtain ⟨M1, hM1_nn', hM1⟩ := hw₀_bdd 1
    let Mw : ℝ := max M0 M1
    have hMw : 0 ≤ Mw := le_trans hM0_nn' (le_max_left _ _)
    have hw₀_bd : ∀ q : ℝ × ℝ, |w₀ q| ≤ Mw ∧ |dxyAux 1 0 w₀ q| ≤ Mw := fun q =>
      ⟨by have := hM0 q; rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at this; exact this.trans (le_max_left _ _),
       by have h1 : dxyAux 1 0 w₀ q = fderiv ℝ w₀ q (1, 0) := by dsimp only [dxyAux]; rw [iteratedFDeriv_one_apply]; congr 1
          rw [h1, ← Real.norm_eq_abs]
          calc ‖fderiv ℝ w₀ q (1, 0)‖ ≤ ‖fderiv ℝ w₀ q‖ * ‖((1 : ℝ), (0 : ℝ))‖ := (fderiv ℝ w₀ q).le_opNorm _
            _ ≤ M1 * 1 := by rw [show ‖((1 : ℝ), (0 : ℝ))‖ = 1 by simp [Prod.norm_def]]; have := hM1 q; rw [norm_iteratedFDeriv_one] at this; exact mul_le_mul_of_nonneg_right this zero_le_one
            _ ≤ Mw := by linarith [le_max_right M0 M1]⟩
    have hdx_eq : ∀ q : ℝ × ℝ, deriv (fun x => multilinKern ϱ d lo hi g w (x, q.2)) q.1 =
        (∑ s : Fin t, multilinKern ϱ d lo hi (Function.update g s (dxyAux 1 0 (g s))) w q) +
        multilinKern ϱ d lo hi g (dxyAux 1 0 w) q := fun q => by
      have hmk_eq : multilinKern ϱ d lo hi g w₀ = multilinKern ϱ d lo hi g w := by
        ext a; unfold multilinKern
        refine setIntegral_congr_fun (MeasurableSet.univ.prod measurableSet_Icc) fun z _ => ?_
        congr 1; dsimp only [w₀]; rw [Set.indicator_indicator, Set.inter_self]
      have hmk_s_eq : ∀ s : Fin t, multilinKern ϱ d lo hi (Function.update g s (dxyAux 1 0 (g s))) w₀ q =
          multilinKern ϱ d lo hi (Function.update g s (dxyAux 1 0 (g s))) w q := fun s => by
        unfold multilinKern
        refine setIntegral_congr_fun (MeasurableSet.univ.prod measurableSet_Icc) fun z _ => ?_
        congr 1; dsimp only [w₀]; rw [Set.indicator_indicator, Set.inter_self]
      have hmk_dw_eq : multilinKern ϱ d lo hi g (dxyAux 1 0 w₀) q =
          multilinKern ϱ d lo hi g (dxyAux 1 0 w) q := by
        unfold multilinKern
        refine setIntegral_congr_fun (MeasurableSet.univ.prod measurableSet_Icc) fun z _ => ?_
        congr 1; rw [show Set.indicator ((univ : Set ℝ) ×ˢ cylE lo hi) (dxyAux 1 0 w₀) (q - z) =
          Set.indicator ((univ : Set ℝ) ×ˢ cylE lo hi) (dxyAux 1 0 w) (q - z) by
          by_cases hm : q - z ∈ (univ : Set ℝ) ×ˢ cylE lo hi
          · rw [indicator_of_mem hm, indicator_of_mem hm, hw₀_dxy 1 0 (q - z), indicator_of_mem hm]
          · rw [indicator_of_notMem hm, indicator_of_notMem hm]]
      rw [← hmk_eq, (hasDerivAt_multilinKern_sum ϱ hlo hlt hd hB
        (fun r => (hg r).1.of_le (by exact_mod_cast (show 2 ≤ α + 1 + β + 2 by omega)))
        (fun r l hl => (hg r).2.1 l (by omega)) hMw (hw₀_cd.of_le (by simp)) hw₀_bd q).deriv, hmk_dw_eq]
      congr 1; exact Finset.sum_congr rfl fun s _ => hmk_s_eq s
    have hψab_test : IsTestCyl P lo hi (dxyAux α β ψ) := (isTestCyl_zeroExt_props hP_pos hlo hlt hψ).2.2.1 α β
    have hψ_succ : ∀ q : ℝ × ℝ, dxyAux (α + 1) β ψ q = deriv (fun x => dxyAux α β ψ (x, q.2)) q.1 := fun q =>
      dxyAux_succ_left (i := α) (j := β) (hψ.1.of_le (by simp)) q
    have hts_ibp : ∀ s : Fin t,
        Integrable (fun q => multilinKern ϱ d lo hi (Function.update g s (dxyAux 1 0 (g s))) w q * dxyAux (α + 1) β ψ q) μ ∧
        ∫ q, multilinKern ϱ d lo hi (Function.update g s (dxyAux 1 0 (g s))) w q * dxyAux (α + 1) β ψ q ∂μ =
          -((-1 : ℝ) ^ (α + β) * ∫ q, Gs s q * ψ q ∂μ) := fun s => by
      have h1 := hibp_mk_x t (Function.update g s (dxyAux 1 0 (g s))) B w (dxyAux α β ψ) hB
        (fun r => ⟨(hg_upd s r).1.of_le (by exact_mod_cast (show 2 ≤ α + β + 2 by omega)),
          fun l hl => (hg_upd s r).2.1 l (by omega), (hg_upd s r).2.2⟩) hw hψab_test.1 hψab_test.2.1
      simp_rw [hψ_succ]
      exact ⟨h1.1, by rw [h1.2.2, hGs_wk s ψ hψ]⟩
    have htw_ibp := hibp_mk_x t g B (dxyAux 1 0 w) (dxyAux α β ψ) hB
      (fun r => ⟨(hg_drop r).1.of_le (by exact_mod_cast (show 2 ≤ α + β + 2 by omega)),
        fun l hl => (hg_drop r).2.1 l (by omega), (hg_drop r).2.2⟩) hdw_test hψab_test.1 hψab_test.2.1
    have hGs_ψ_int : ∀ s : Fin t, Integrable (fun q => Gs s q * ψ q) μ := fun s => by
      obtain ⟨Mψ, hMψ⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
        (s := Icc 0 P ×ˢ Icc (-hi) hi) hψ.1.continuous.continuousOn
      have h1 : Integrable (fun q => |Gs s q| * max Mψ 0) μ :=
        (((memLp_two_iff_integrable_sq (hGs_m s)).2 (hGs_int s)).integrable one_le_two).norm.mul_const _
      refine h1.mono' ((hGs_m s).mul hψ.1.continuous.aestronglyMeasurable) ?_
      filter_upwards [hae_cyl] with q hq
      have hq' : q ∈ Icc 0 P ×ˢ Icc (-hi) hi := ⟨⟨hq.1.1.le, hq.1.2⟩, by
        rcases hq.2 with h | h <;> exact ⟨by linarith [h.1], by linarith [h.2]⟩⟩
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left ((by simpa [Real.norm_eq_abs] using hMψ q hq' : |ψ q| ≤ Mψ).trans (le_max_left _ _)) (abs_nonneg _)
    have hGw_ψ_int : Integrable (fun q => Gw q * ψ q) μ := by
      obtain ⟨Mψ, hMψ⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
        (s := Icc 0 P ×ˢ Icc (-hi) hi) hψ.1.continuous.continuousOn
      have h1 : Integrable (fun q => |Gw q| * max Mψ 0) μ :=
        (((memLp_two_iff_integrable_sq hGw_m).2 hGw_int).integrable one_le_two).norm.mul_const _
      refine h1.mono' (hGw_m.mul hψ.1.continuous.aestronglyMeasurable) ?_
      filter_upwards [hae_cyl] with q hq
      have hq' : q ∈ Icc 0 P ×ˢ Icc (-hi) hi := ⟨⟨hq.1.1.le, hq.1.2⟩, by
        rcases hq.2 with h | h <;> exact ⟨by linarith [h.1], by linarith [h.2]⟩⟩
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left ((by simpa [Real.norm_eq_abs] using hMψ q hq' : |ψ q| ≤ Mψ).trans (le_max_left _ _)) (abs_nonneg _)
    have hlhs_rew : (fun q => deriv (fun x => multilinKern ϱ d lo hi g w (x, q.2)) q.1 * dxyAux (α + 1) β ψ q) =
        fun q => (∑ s : Fin t, multilinKern ϱ d lo hi (Function.update g s (dxyAux 1 0 (g s))) w q * dxyAux (α + 1) β ψ q) +
          multilinKern ϱ d lo hi g (dxyAux 1 0 w) q * dxyAux (α + 1) β ψ q := by
      ext q; rw [hdx_eq q, add_mul, Finset.sum_mul]
    rw [hlhs_rew,
      MeasureTheory.integral_add (integrable_finset_sum_aux Finset.univ fun s _ => (hts_ibp s).1)
        (by simpa only [← hψ_succ] using htw_ibp.1),
      MeasureTheory.integral_finsetSum Finset.univ fun s _ => (hts_ibp s).1]
    simp_rw [fun s => (hts_ibp s).2]
    have htw_val : ∫ q, multilinKern ϱ d lo hi g (dxyAux 1 0 w) q * dxyAux (α + 1) β ψ q ∂μ =
        -((-1 : ℝ) ^ (α + β) * ∫ q, Gw q * ψ q ∂μ) := by
      simp_rw [hψ_succ]; rw [htw_ibp.2.2, hGw_wk ψ hψ]
    rw [htw_val]
    have hrhs_rew : (fun q => G q * ψ q) = fun q => (∑ s : Fin t, Gs s q * ψ q) + Gw q * ψ q := by
      ext q; dsimp only [G]; rw [add_mul, Finset.sum_mul]
    rw [hrhs_rew, MeasureTheory.integral_add (integrable_finset_sum_aux Finset.univ fun s _ => hGs_ψ_int s) hGw_ψ_int,
      MeasureTheory.integral_finsetSum Finset.univ fun s _ => hGs_ψ_int s]
    rw [show α + 1 + β = (α + β) + 1 by omega, pow_succ]
    simp only [Finset.sum_neg_distrib, ← Finset.mul_sum]
    ring

/-- Polynomial-times-exponential domination helper: `((n + 2) : ℝ) ^ (m + 1) ≤ 2^(m+1) * (m + 1)! * 2 ^ (n + 2)`. -/
private lemma nat_pow_le_two_pow_mul (m n : ℕ) :
    ((n + 2 : ℕ) : ℝ) ^ (m + 1) ≤ (2 : ℝ) ^ (m + 1) * ((m + 1).factorial : ℝ) * (2 : ℝ) ^ (n + 2) := by
  have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h1 := Real.log_two_gt_d9; linarith
  have hx_nn : 0 ≤ ((n + 2 : ℕ) : ℝ) * Real.log 2 := by positivity
  have h2 := Real.pow_div_factorial_le_exp (((n + 2 : ℕ) : ℝ) * Real.log 2) hx_nn (m + 1)
  have hexp : Real.exp (((n + 2 : ℕ) : ℝ) * Real.log 2) = (2 : ℝ) ^ (n + 2) := by
    rw [mul_comm, Real.exp_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast]
  rw [hexp, mul_pow, div_le_iff₀ (by positivity)] at h2
  have hpow_ge : (1 / 2 : ℝ) ^ (m + 1) ≤ Real.log 2 ^ (m + 1) :=
    pow_le_pow_left₀ (by norm_num) hlog2_ge _
  have hmul : ((n + 2 : ℕ) : ℝ) ^ (m + 1) * (1 / 2 : ℝ) ^ (m + 1) ≤
      (2 : ℝ) ^ (n + 2) * ((m + 1).factorial : ℝ) :=
    (mul_le_mul_of_nonneg_left hpow_ge (by positivity)).trans h2
  have hcancel : ((1 / 2 : ℝ) ^ (m + 1)) * (2 : ℝ) ^ (m + 1) = 1 := by
    rw [← mul_pow]; norm_num
  calc ((n + 2 : ℕ) : ℝ) ^ (m + 1)
      = ((n + 2 : ℕ) : ℝ) ^ (m + 1) * (1 / 2 : ℝ) ^ (m + 1) * (2 : ℝ) ^ (m + 1) := by
          rw [mul_assoc, hcancel, mul_one]
    _ ≤ (2 : ℝ) ^ (n + 2) * ((m + 1).factorial : ℝ) * (2 : ℝ) ^ (m + 1) :=
          mul_le_mul_of_nonneg_right hmul (by positivity)
    _ = (2 : ℝ) ^ (m + 1) * ((m + 1).factorial : ℝ) * (2 : ℝ) ^ (n + 2) := by ring

/-- `L¹` bound from `L²` bound on `cylμ P lo hi` via Cauchy–Schwarz (`|f| ≤ (1 + f^2)` / `√(μ univ) * B`). -/
private lemma integral_abs_le_of_integral_sq_le {P lo hi : ℝ} (hP : 0 < P) (hlo : 0 < lo) (hlt : lo < hi)
    {f : ℝ × ℝ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hf_m : AEStronglyMeasurable f (cylμ P lo hi))
    (hf_sq : Integrable (fun a => f a ^ 2) (cylμ P lo hi))
    (hL2 : ∫ a, f a ^ 2 ∂(cylμ P lo hi) ≤ B ^ 2) :
    Integrable f (cylμ P lo hi) ∧
    ∫ a, |f a| ∂(cylμ P lo hi) ≤ √(2 * P * (hi - lo)) * B := by
  let μ := cylμ P lo hi
  have : IsFiniteMeasure μ := isFiniteMeasure_cylμ hP hlo hlt
  have hmem : MemLp f 2 μ := (memLp_two_iff_integrable_sq hf_m).2 hf_sq
  have hf_int : Integrable f μ := hmem.integrable one_le_two
  refine ⟨hf_int, ?_⟩
  have hvol : (μ univ).toReal = 2 * P * (hi - lo) := by
    dsimp only [μ, cylμ]
    rw [← univ_prod_univ, Measure.prod_prod, Measure.restrict_apply_univ, Measure.restrict_apply_univ]
    have hIoc : volume (Ioc (0 : ℝ) P) = ENNReal.ofReal P := by rw [Real.volume_Ioc, sub_zero]
    have hdisj : Disjoint (Icc (-hi) (-lo)) (Icc lo hi) :=
      Set.disjoint_iff.2 fun y ⟨h1, h2⟩ => by linarith [h1.2, h2.1]
    have hE : volume (cylE lo hi) = ENNReal.ofReal (2 * (hi - lo)) := by
      unfold cylE
      rw [measure_union hdisj measurableSet_Icc, Real.volume_Icc, Real.volume_Icc,
        ← ENNReal.ofReal_add (by linarith) (by linarith)]
      congr 1; ring
    rw [hIoc, hE, ENNReal.toReal_mul, ENNReal.toReal_ofReal hP.le, ENNReal.toReal_ofReal (by linarith)]
    ring
  have hV_pos : 0 < 2 * P * (hi - lo) := by
    have hhl : 0 < hi - lo := sub_pos.2 hlt
    positivity
  by_cases hB0 : B = 0
  · subst hB0
    have hsq0 : ∫ a, f a ^ 2 ∂μ = 0 := le_antisymm (by simpa using hL2) (integral_nonneg fun _ => sq_nonneg _)
    have hae0 : ∀ᵐ a ∂μ, f a ^ 2 = 0 := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hf_sq).1 hsq0
    have haef : ∀ᵐ a ∂μ, |f a| = 0 := by
      filter_upwards [hae0] with a ha; rw [sq_eq_zero_iff.1 ha, abs_zero]
    rw [integral_congr_ae haef, integral_zero, mul_zero]
  · have hB_pos : 0 < B := lt_of_le_of_ne hB (Ne.symm hB0)
    let t : ℝ := B / √(2 * P * (hi - lo))
    have ht_pos : 0 < t := div_pos hB_pos (Real.sqrt_pos.2 hV_pos)
    have hpt : ∀ a : ℝ × ℝ, |f a| ≤ (t / 2) + (2 * t)⁻¹ * f a ^ 2 := fun a => by
      have hsq : 0 ≤ (t - |f a|) ^ 2 := sq_nonneg _
      have : |f a| ^ 2 = f a ^ 2 := sq_abs _
      have h1 : 2 * t * |f a| ≤ t ^ 2 + f a ^ 2 := by nlinarith
      have h2 := (le_div_iff₀ (show 0 < 2 * t by positivity)).2 (by linarith : |f a| * (2 * t) ≤ t ^ 2 + f a ^ 2)
      calc |f a| ≤ (t ^ 2 + f a ^ 2) / (2 * t) := h2
        _ = t / 2 + (2 * t)⁻¹ * f a ^ 2 := by field_simp [ht_pos.ne']
    have hle : ∫ a, |f a| ∂μ ≤ ∫ a, ((t / 2) + (2 * t)⁻¹ * f a ^ 2) ∂μ :=
      integral_mono hf_int.abs ((integrable_const _).add (hf_sq.const_mul _)) hpt
    rw [integral_add (integrable_const _) (hf_sq.const_mul _), integral_const, smul_eq_mul,
      Measure.real_def, hvol, integral_const_mul] at hle
    have hsq_V : √(2 * P * (hi - lo)) ^ 2 = 2 * P * (hi - lo) := Real.sq_sqrt hV_pos.le
    calc ∫ a, |f a| ∂μ
        ≤ 2 * P * (hi - lo) * (t / 2) + (2 * t)⁻¹ * ∫ a, f a ^ 2 ∂μ := hle
      _ ≤ 2 * P * (hi - lo) * (t / 2) + (2 * t)⁻¹ * B ^ 2 :=
          add_le_add_right (mul_le_mul_of_nonneg_left hL2 (by positivity)) _
      _ = √(2 * P * (hi - lo)) * B := by
          dsimp only [t]
          have hsr : √(2 * P * (hi - lo)) ≠ 0 := (Real.sqrt_pos.2 hV_pos).ne'
          field_simp [hsr, hB_pos.ne']
          nlinarith [hsq_V]

/-- `L²(cylμ)` bound for `deriv_x (TcutRaw ϱ d lo hi 0 q)` and `deriv_x (TcutRaw ϱ d lo hi Z q)` for
globally `C^∞` `(2πN)`-periodic `q`, uniform in `N ≥ N₀` and `d ≥ 4*(hi + 1)`! -/
private theorem dx_TcutRaw_L2_smooth (ϱ : GevreyBump) {lo hi N₀ : ℝ}
    (hlo : 0 < lo) (hlt : lo < hi) (hN₀ : 0 < N₀) :
    ∃ C₀ ε₀ : ℝ, 0 < C₀ ∧ 0 < ε₀ ∧ ε₀ ≤ 1 / 8 ∧
      ∀ {N d : ℝ}, N₀ ≤ N → 4 * (hi + 1) ≤ d →
      ∀ {Z : ℝ × ℝ → ℝ} {δ : ℝ}, 0 ≤ δ → δ ≤ ε₀ →
        HasCReg (2 * π * N) 2 δ Z →
      ∀ {q : ℝ × ℝ → ℝ} {W : ℝ}, 0 ≤ W →
        ContDiff ℝ ∞ q → (∀ x y, q (x + 2 * π * N, y) = q (x, y)) →
        ∫ a, q a ^ 2 ∂(cylμ (2 * π * N) lo hi) ≤ W ^ 2 →
        (AEStronglyMeasurable (fun a => deriv (fun x => TcutRaw ϱ d lo hi (fun _ => 0) q (x, a.2)) a.1) (cylμ (2 * π * N) lo hi) ∧
         Integrable (fun a => (deriv (fun x => TcutRaw ϱ d lo hi (fun _ => 0) q (x, a.2)) a.1) ^ 2) (cylμ (2 * π * N) lo hi) ∧
         ∫ a, (deriv (fun x => TcutRaw ϱ d lo hi (fun _ => 0) q (x, a.2)) a.1) ^ 2 ∂(cylμ (2 * π * N) lo hi) ≤ (C₀ * W) ^ 2) ∧
        (AEStronglyMeasurable (fun a => deriv (fun x => TcutRaw ϱ d lo hi Z q (x, a.2)) a.1) (cylμ (2 * π * N) lo hi) ∧
         Integrable (fun a => (deriv (fun x => TcutRaw ϱ d lo hi Z q (x, a.2)) a.1) ^ 2) (cylμ (2 * π * N) lo hi) ∧
         ∫ a, (deriv (fun x => TcutRaw ϱ d lo hi Z q (x, a.2)) a.1) ^ 2 ∂(cylμ (2 * π * N) lo hi) ≤ (C₀ * W) ^ 2) := by
  obtain ⟨C_ibp, hC_pos, hIBP⟩ := dx_multilinKern_ibp_L2 ϱ hlo hlt hN₀
  have hr₀_pos : 0 < bandRad lo := bandRad_pos hlo
  let ε₀ : ℝ := min (1 / 8) (1 / (16 * (bandRad lo)⁻¹))
  have hε₀_pos : 0 < ε₀ := lt_min (by norm_num) (by positivity)
  have hε₀_le : ε₀ ≤ 1 / 8 := min_le_left _ _
  let C_ser : ℝ := (2 * π)⁻¹ * C_ibp * 16
  let C₀ : ℝ := (2 * π)⁻¹ * C_ibp + C_ser
  refine ⟨C₀, ε₀, by dsimp only [C₀, C_ser]; positivity, hε₀_pos, hε₀_le, ?_⟩
  intro N d hN_ge hd Z δ hδ0 hδ hZ q W hW hq_cd hq_per hq_L2
  have hN_pos : 0 < N := lt_of_lt_of_le hN₀ hN_ge
  have hP_pos : 0 < 2 * π * N := by positivity
  let P : ℝ := 2 * π * N
  let μ : Measure (ℝ × ℝ) := cylμ P lo hi
  have : IsFiniteMeasure μ := isFiniteMeasure_cylμ hP_pos hlo hlt
  have hhi_pos : 0 < hi := hlo.trans hlt
  have hae_cyl : ∀ᵐ a ∂μ, a ∈ Ioc 0 P ×ˢ cylE lo hi := by
    dsimp only [μ]; rw [cylμ_eq_restrict]
    exact ae_restrict_mem (measurableSet_Ioc.prod (cylE_measurableSet lo hi))
  -- Replace `q` by `qCut := cutoffY ϱ hi q` (agrees with `q` on `univ ×ˢ cylE lo hi`, so `TcutRaw` is identical)!
  let qCut := cutoffY ϱ hi q
  obtain ⟨hqCut_cd, hqCut_per, hqCut_dxy, _, hqCut_bdd⟩ := cutoffY_props ϱ hP_pos hlo hlt hq_cd hq_per
  obtain ⟨M0, hM0_nn, hM0⟩ := hqCut_bdd 0
  obtain ⟨M1, hM1_nn, hM1⟩ := hqCut_bdd 1
  let Mq : ℝ := max M0 M1
  have hMq : 0 ≤ Mq := le_trans hM0_nn (le_max_left _ _)
  have hqCut_bd : ∀ p : ℝ × ℝ, |qCut p| ≤ Mq ∧ ‖fderiv ℝ qCut p‖ ≤ Mq := fun p =>
    ⟨by have := hM0 p; rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at this; exact this.trans (le_max_left _ _),
     by have := hM1 p; rw [norm_iteratedFDeriv_one] at this; exact this.trans (le_max_right _ _)⟩
  have hqCut_dxy_bd : ∀ p : ℝ × ℝ, |qCut p| ≤ Mq ∧ |dxyAux 1 0 qCut p| ≤ Mq := fun p =>
    ⟨(hqCut_bd p).1, by
      have h1 : dxyAux 1 0 qCut p = fderiv ℝ qCut p (1, 0) := by dsimp only [dxyAux]; rw [iteratedFDeriv_one_apply]; congr 1
      rw [h1, ← Real.norm_eq_abs]
      calc ‖fderiv ℝ qCut p (1, 0)‖ ≤ ‖fderiv ℝ qCut p‖ * ‖((1 : ℝ), (0 : ℝ))‖ := (fderiv ℝ qCut p).le_opNorm _
        _ ≤ Mq * 1 := by rw [show ‖((1 : ℝ), (0 : ℝ))‖ = 1 by simp [Prod.norm_def]]; exact mul_le_mul_of_nonneg_right (hqCut_bd p).2 zero_le_one
        _ = Mq := mul_one Mq⟩
  have hqCut_L2 : ∫ a, qCut a ^ 2 ∂μ ≤ W ^ 2 := by
    have heq : ∀ᵐ a ∂μ, qCut a ^ 2 = q a ^ 2 := by
      filter_upwards [hae_cyl] with a ha
      have hy : |a.2| < 2 * hi := by
        rcases ha.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact abs_lt.2 ⟨by linarith, by linarith⟩
      simpa only [dxyAux_zero_zero] using congrArg (· ^ 2) (hqCut_dxy 0 0 a hy)
    rw [integral_congr_ae heq]; exact hq_L2
  have hTcut_eq : ∀ Z' a, TcutRaw ϱ d lo hi Z' qCut a = TcutRaw ϱ d lo hi Z' q a := fun Z' a => by
    unfold TcutRaw
    refine integral_congr_ae (Eventually.of_forall fun x' => ?_)
    refine setIntegral_congr_fun (cylE_measurableSet lo hi) fun y' hy' => ?_
    have hy : |y'| < 2 * hi := by
      rcases hy' with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact abs_lt.2 ⟨by linarith, by linarith⟩
    congr 1; simpa only [dxyAux_zero_zero] using hqCut_dxy 0 0 (x', y') hy
  -- Term `0`:
  have h0_raw := hIBP N d hN_ge hd 0 Fin.elim0 Fin.elim0 (fun r => Fin.elim0 r) (fun r => Fin.elim0 r) (fun r => Fin.elim0 r)
    qCut W Mq hW hMq (fun a => hqCut_per a.1 a.2) (hqCut_cd.of_le (by simp)) hqCut_bd hqCut_L2
  let f0 : ℝ × ℝ → ℝ := fun a => (2 * π)⁻¹ * deriv (fun x => multilinKern ϱ d lo hi (t := 0) Fin.elim0 qCut (x, a.2)) a.1
  have hf0_m : AEStronglyMeasurable f0 μ := h0_raw.1.const_mul _
  have hf0_sq : Integrable (fun a => f0 a ^ 2) μ := by
    have heq : (fun a => f0 a ^ 2) = fun a => ((2 * π)⁻¹ ^ 2) * (deriv (fun x => multilinKern ϱ d lo hi (t := 0) Fin.elim0 qCut (x, a.2)) a.1) ^ 2 := by
      ext a; dsimp only [f0]; rw [mul_pow]
    rw [heq]; exact h0_raw.2.1.const_mul _
  have hf0_L2 : ∫ a, f0 a ^ 2 ∂μ ≤ ((2 * π)⁻¹ * C_ibp * W) ^ 2 := by
    have heq : (fun a => f0 a ^ 2) = fun a => ((2 * π)⁻¹ ^ 2) * (deriv (fun x => multilinKern ϱ d lo hi (t := 0) Fin.elim0 qCut (x, a.2)) a.1) ^ 2 := by
      ext a; dsimp only [f0]; rw [mul_pow]
    rw [heq, integral_const_mul]
    calc (2 * π)⁻¹ ^ 2 * ∫ a, (deriv (fun x => multilinKern ϱ d lo hi (t := 0) Fin.elim0 qCut (x, a.2)) a.1) ^ 2 ∂μ
        ≤ (2 * π)⁻¹ ^ 2 * (C_ibp * ((0 : ℕ) + 1) * (4 * (bandRad lo)⁻¹) ^ 0 * (∏ r : Fin 0, Fin.elim0 r) * W) ^ 2 :=
          mul_le_mul_of_nonneg_left h0_raw.2.2 (sq_nonneg _)
      _ = ((2 * π)⁻¹ * C_ibp * W) ^ 2 := by simp; ring
  have hdx0_ae : (fun a => deriv (fun x => TcutRaw ϱ d lo hi (fun _ => 0) q (x, a.2)) a.1) =ᵐ[μ] f0 := by
    filter_upwards [hae_cyl] with a ha
    have heq : (fun x => TcutRaw ϱ d lo hi (fun _ => 0) q (x, a.2)) =
        fun x => TcutRaw ϱ d lo hi (fun _ => 0) qCut (x, a.2) := funext fun x => (hTcut_eq _ _).symm
    rw [heq]
    exact (hasDerivAt_TcutRaw_sub_zero_eq_tsum ϱ hlo hlt hd hδ0 (hδ.trans hε₀_le) hZ.1 hZ.2.1
      hMq (hqCut_cd.of_le (by simp)) hqCut_dxy_bd ha.2).2.1.deriv
  have hdx0_res : AEStronglyMeasurable (fun a => deriv (fun x => TcutRaw ϱ d lo hi (fun _ => 0) q (x, a.2)) a.1) μ ∧
      Integrable (fun a => (deriv (fun x => TcutRaw ϱ d lo hi (fun _ => 0) q (x, a.2)) a.1) ^ 2) μ ∧
      ∫ a, (deriv (fun x => TcutRaw ϱ d lo hi (fun _ => 0) q (x, a.2)) a.1) ^ 2 ∂μ ≤ (C₀ * W) ^ 2 := by
    refine ⟨hf0_m.congr hdx0_ae.symm, hf0_sq.congr (hdx0_ae.symm.mono fun _ ha => congrArg (· ^ 2) ha), ?_⟩
    rw [integral_congr_ae (hdx0_ae.mono fun _ ha => congrArg (· ^ 2) ha)]
    exact hf0_L2.trans (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_right (by dsimp only [C₀, C_ser]; linarith [show 0 ≤ (2 * π)⁻¹ * C_ibp * 16 by positivity]) hW) 2)
  -- Series terms `fn n`:
  let fn : ℕ → ℝ × ℝ → ℝ := fun n a =>
    (2 * π)⁻¹ * deriv (fun x => multilinKern ϱ d lo hi (t := n + 1) (fun _ => Z) qCut (x, a.2)) a.1
  let Bn : ℕ → ℝ := fun n => (2 * π)⁻¹ * C_ibp * 8 * (1 / 2 : ℝ) ^ n * W
  have hfn_each : ∀ n : ℕ, AEStronglyMeasurable (fn n) μ ∧ Integrable (fun a => fn n a ^ 2) μ ∧
      ∫ a, fn n a ^ 2 ∂μ ≤ Bn n ^ 2 := fun n => by
    have hraw := hIBP N d hN_ge hd (n + 1) (fun _ => Z) (fun _ => δ) (fun _ => hδ0) (fun _ => hZ.1) (fun _ => hZ.2.1)
      qCut W Mq hW hMq (fun a => hqCut_per a.1 a.2) (hqCut_cd.of_le (by simp)) hqCut_bd hqCut_L2
    have hfm : AEStronglyMeasurable (fn n) μ := hraw.1.const_mul _
    have hfsq : Integrable (fun a => fn n a ^ 2) μ := by
      have heq : (fun a => fn n a ^ 2) = fun a => ((2 * π)⁻¹ ^ 2) *
          (deriv (fun x => multilinKern ϱ d lo hi (t := n + 1) (fun _ => Z) qCut (x, a.2)) a.1) ^ 2 := by
        ext a; dsimp only [fn]; rw [mul_pow]
      rw [heq]; exact hraw.2.1.const_mul _
    refine ⟨hfm, hfsq, ?_⟩
    have heq : (fun a => fn n a ^ 2) = fun a => ((2 * π)⁻¹ ^ 2) *
        (deriv (fun x => multilinKern ϱ d lo hi (t := n + 1) (fun _ => Z) qCut (x, a.2)) a.1) ^ 2 := by
      ext a; dsimp only [fn]; rw [mul_pow]
    rw [heq, integral_const_mul]
    have hprod_d : (∏ _r : Fin (n + 1), δ) = δ ^ (n + 1) := by simp [Finset.prod_const]
    have hfac : ((n + 1 : ℕ) + 1 : ℝ) * (4 * (bandRad lo)⁻¹) ^ (n + 1) * δ ^ (n + 1) ≤ 8 * (1 / 2 : ℝ) ^ n := by
      have h4d : 4 * (bandRad lo)⁻¹ * δ ≤ 1 / 4 := by
        have h1 : δ ≤ 1 / (16 * (bandRad lo)⁻¹) := hδ.trans (min_le_right _ _)
        calc 4 * (bandRad lo)⁻¹ * δ ≤ 4 * (bandRad lo)⁻¹ * (1 / (16 * (bandRad lo)⁻¹)) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = 1 / 4 := by field_simp [(inv_pos.2 hr₀_pos).ne']; ring
      have hpow_le : (4 * (bandRad lo)⁻¹ * δ) ^ (n + 1) ≤ (1 / 4 : ℝ) ^ (n + 1) :=
        pow_le_pow_left₀ (by positivity) h4d _
      have hlin : ((n + 1 : ℕ) + 1 : ℝ) * (1 / 2 : ℝ) ^ (n + 1) ≤ 2 := by
        have hnat : (n + 2 : ℝ) ≤ 2 ^ (n + 1) := by
          clear * -; induction n with
          | zero => norm_num
          | succ k ih => push_cast at ih ⊢; rw [pow_succ]; linarith [show (1 : ℝ) ≤ 2 ^ (k + 1) by exact one_le_pow₀ (by norm_num)]
        calc ((n + 1 : ℕ) + 1 : ℝ) * (1 / 2 : ℝ) ^ (n + 1)
            = (n + 2 : ℝ) / 2 ^ (n + 1) := by push_cast; rw [one_div, inv_pow, div_eq_mul_inv]; ring
          _ ≤ 1 := (div_le_one (by positivity)).2 hnat
          _ ≤ 2 := by norm_num
      calc ((n + 1 : ℕ) + 1 : ℝ) * (4 * (bandRad lo)⁻¹) ^ (n + 1) * δ ^ (n + 1)
          = ((n + 1 : ℕ) + 1 : ℝ) * (4 * (bandRad lo)⁻¹ * δ) ^ (n + 1) := by rw [mul_pow]; ring
        _ ≤ ((n + 1 : ℕ) + 1 : ℝ) * (1 / 4 : ℝ) ^ (n + 1) := mul_le_mul_of_nonneg_left hpow_le (by positivity)
        _ = (((n + 1 : ℕ) + 1 : ℝ) * (1 / 2 : ℝ) ^ (n + 1)) * (1 / 2 : ℝ) ^ (n + 1) := by
            rw [mul_assoc, ← mul_pow]; norm_num
        _ ≤ 2 * (1 / 2 : ℝ) ^ (n + 1) := mul_le_mul_of_nonneg_right hlin (by positivity)
        _ ≤ 8 * (1 / 2 : ℝ) ^ n := by rw [pow_succ]; linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n by positivity]
    have hinner : (2 * π)⁻¹ * (C_ibp * ((n + 1 : ℕ) + 1) * (4 * (bandRad lo)⁻¹) ^ (n + 1) * (∏ _r : Fin (n + 1), δ) * W) ≤ Bn n := by
      rw [hprod_d]; dsimp only [Bn]
      calc (2 * π)⁻¹ * (C_ibp * ((n + 1 : ℕ) + 1) * (4 * (bandRad lo)⁻¹) ^ (n + 1) * δ ^ (n + 1) * W)
          = (2 * π)⁻¹ * C_ibp * (((n + 1 : ℕ) + 1) * (4 * (bandRad lo)⁻¹) ^ (n + 1) * δ ^ (n + 1)) * W := by ring
        _ ≤ (2 * π)⁻¹ * C_ibp * (8 * (1 / 2 : ℝ) ^ n) * W := by
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfac (by positivity)) hW
        _ = _ := by ring
    calc (2 * π)⁻¹ ^ 2 * ∫ a, (deriv (fun x => multilinKern ϱ d lo hi (t := n + 1) (fun _ => Z) qCut (x, a.2)) a.1) ^ 2 ∂μ
        ≤ (2 * π)⁻¹ ^ 2 * (C_ibp * ((n + 1 : ℕ) + 1) * (4 * (bandRad lo)⁻¹) ^ (n + 1) * (∏ _r : Fin (n + 1), δ) * W) ^ 2 :=
          mul_le_mul_of_nonneg_left hraw.2.2 (sq_nonneg _)
      _ = ((2 * π)⁻¹ * (C_ibp * ((n + 1 : ℕ) + 1) * (4 * (bandRad lo)⁻¹) ^ (n + 1) * (∏ _r : Fin (n + 1), δ) * W)) ^ 2 := by ring
      _ ≤ Bn n ^ 2 := pow_le_pow_left₀ (by rw [hprod_d]; positivity) hinner 2
  -- Sum partial sums `S_N = ∑_{n < N} fn n` in `L²` and pass to `N → ∞` via Fatou (`integral_sq_le_of_tendsto_ae`)!
  let SN : ℕ → ℝ × ℝ → ℝ := fun K a => ∑ n ∈ Finset.range K, fn n a
  have hSN_L2 : ∀ K : ℕ, AEStronglyMeasurable (SN K) μ ∧ Integrable (fun a => SN K a ^ 2) μ ∧
      ∫ a, SN K a ^ 2 ∂μ ≤ (C_ser * W) ^ 2 := fun K => by
    have hsum := integral_sq_finset_sum_le (Finset.range K) (F := fn) (B := Bn)
      (fun n _ => by dsimp only [Bn]; positivity)
      (fun n _ => (hfn_each n).2.1) (fun n _ => (hfn_each n).1) (fun n _ => (hfn_each n).2.2)
    refine ⟨aestronglyMeasurable_finset_sum_aux _ fun n _ => (hfn_each n).1, hsum.1, hsum.2.trans ?_⟩
    have hsum_le : ∑ n ∈ Finset.range K, Bn n ≤ C_ser * W := by
      have hgeom : Summable (fun n : ℕ => (1 / 2 : ℝ) ^ n) := summable_geometric_of_lt_one (by norm_num) (by norm_num)
      have htsum : ∑' n : ℕ, (1 / 2 : ℝ) ^ n = 2 := by rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
      have h1 : ∑ n ∈ Finset.range K, (1 / 2 : ℝ) ^ n ≤ 2 :=
        (hgeom.sum_le_tsum (Finset.range K) (fun _ _ => by positivity)).trans_eq htsum
      calc ∑ n ∈ Finset.range K, Bn n
          = (2 * π)⁻¹ * C_ibp * 8 * W * ∑ n ∈ Finset.range K, (1 / 2 : ℝ) ^ n := by
            dsimp only [Bn]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ => by ring
        _ ≤ (2 * π)⁻¹ * C_ibp * 8 * W * 2 := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = C_ser * W := by dsimp only [C_ser]; ring
    exact pow_le_pow_left₀ (Finset.sum_nonneg fun n _ => by dsimp only [Bn]; positivity) hsum_le 2
  have hSN_tend : ∀ᵐ a ∂μ, Tendsto (fun K => SN K a) atTop (𝓝 (∑' n : ℕ, fn n a)) := by
    have hL1_sum : Summable (fun n : ℕ => ∫ a, |fn n a| ∂μ) := by
      have hgeom : Summable (fun n : ℕ => √(2 * P * (hi - lo)) * Bn n) := by
        have h1 := (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).mul_left
          (√(2 * P * (hi - lo)) * ((2 * π)⁻¹ * C_ibp * 8 * W))
        exact h1.congr fun n => by dsimp only [Bn]; ring
      refine Summable.of_nonneg_of_le (fun n => integral_nonneg fun _ => abs_nonneg _) (fun n => ?_) hgeom
      exact (integral_abs_le_of_integral_sq_le hP_pos hlo hlt (by dsimp only [Bn]; positivity)
        (hfn_each n).1 (hfn_each n).2.1 (hfn_each n).2.2).2
    have hfn_int : ∀ n, Integrable (fn n) μ := fun n =>
      (integral_abs_le_of_integral_sq_le hP_pos hlo hlt (by dsimp only [Bn]; positivity)
        (hfn_each n).1 (hfn_each n).2.1 (hfn_each n).2.2).1
    have hfin : ∑' n, ∫⁻ a, ‖fn n a‖ₑ ∂μ < ⊤ := by
      have heq : (∑' n, ∫⁻ a, ‖fn n a‖ₑ ∂μ) = ∑' n, ENNReal.ofReal (∫ a, |fn n a| ∂μ) :=
        tsum_congr fun n => by simpa [Real.norm_eq_abs] using (ofReal_integral_norm_eq_lintegral_eNorm (hfn_int n)).symm
      rw [heq, ← ENNReal.ofReal_tsum_of_nonneg (fun n => integral_nonneg fun _ => abs_nonneg _) hL1_sum]
      exact ENNReal.ofReal_lt_top
    have hae_fin : ∀ᵐ a ∂μ, ∑' n, ‖fn n a‖ₑ < ⊤ := by
      have hmeas : AEMeasurable (fun a => ∑' n, ‖fn n a‖ₑ) μ := by
        have heq : (fun a => ∑' n, ‖fn n a‖ₑ) = fun a => ⨆ K : ℕ, ∑ n ∈ Finset.range K, ‖fn n a‖ₑ :=
          funext fun a => ENNReal.tsum_eq_iSup_nat
        rw [heq]; exact AEMeasurable.iSup fun K => Finset.aemeasurable_fun_sum _ fun n _ => (hfn_each n).1.eNorm
      refine ae_lt_top' hmeas ?_
      rw [lintegral_tsum fun n => (hfn_each n).1.eNorm]; exact hfin.ne
    filter_upwards [hae_fin] with a ha
    have hsum_abs : Summable (fun n => |fn n a|) := by
      refine summable_of_sum_le (c := (∑' n, ‖fn n a‖ₑ).toReal) (fun _ => abs_nonneg _) fun s => ?_
      have h1 : ENNReal.ofReal (∑ n ∈ s, |fn n a|) ≤ ∑' n, ‖fn n a‖ₑ := by
        rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => abs_nonneg _)]
        calc ∑ n ∈ s, ENNReal.ofReal |fn n a| = ∑ n ∈ s, ‖fn n a‖ₑ :=
              Finset.sum_congr rfl fun n _ => (Real.eNorm_eq_ofReal_abs _).symm
          _ ≤ ∑' n, ‖fn n a‖ₑ := sum_le_tsum s
      have h2 := ENNReal.toReal_mono ha.ne h1
      rwa [ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ => abs_nonneg _)] at h2
    exact (Summable.of_abs hsum_abs).hasSum.tendsto_sum_nat
  have hser_m : AEStronglyMeasurable (fun a => ∑' n : ℕ, fn n a) μ :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun K => (hSN_L2 K).1) hSN_tend
  have hser_L2 := integral_sq_le_of_tendsto_ae (by dsimp only [C_ser]; positivity)
    (fun K => (hSN_L2 K).2.1) (fun K => (hSN_L2 K).2.2) hser_m hSN_tend
  have hsum_Z := integral_sq_add_le (by positivity) (by dsimp only [C_ser]; positivity)
    hf0_m hser_m hf0_sq hser_L2.1 hf0_L2 hser_L2.2
  have hdxZ_ae : (fun a => deriv (fun x => TcutRaw ϱ d lo hi Z q (x, a.2)) a.1) =ᵐ[μ]
      fun a => f0 a + ∑' n : ℕ, fn n a := by
    filter_upwards [hae_cyl] with a ha
    have heq : (fun x => TcutRaw ϱ d lo hi Z q (x, a.2)) =
        fun x => TcutRaw ϱ d lo hi Z qCut (x, a.2) := funext fun x => (hTcut_eq _ _).symm
    rw [heq]
    exact (hasDerivAt_TcutRaw_sub_zero_eq_tsum ϱ hlo hlt hd hδ0 (hδ.trans hε₀_le) hZ.1 hZ.2.1
      hMq (hqCut_cd.of_le (by simp)) hqCut_dxy_bd ha.2).2.2.deriv
  refine ⟨hdx0_res, (hf0_m.add hser_m).congr hdxZ_ae.symm,
    hsum_Z.1.congr (hdxZ_ae.symm.mono fun _ ha => congrArg (· ^ 2) ha), ?_⟩
  rw [integral_congr_ae (hdxZ_ae.mono fun _ ha => congrArg (· ^ 2) ha)]
  exact hsum_Z.2.trans_eq (by dsimp only [C₀]; ring)

/-- **Stage 2C Export 1 (Horizontal smooth `H^{i, 0}` bound):** for `0 ≤ i ≤ m`, `Z ∈ C^{m+2}` small,
and ANY `C^∞` `(2πN)`-periodic `q` (NO boundary condition!),
`HmCylJ (2πN) lo hi i 0 (∂_x T_Z q - ∂_x T_0 q) (C * δ * A)`. -/
theorem dx_TcutRaw_sub_zero_smooth_Hm0 (ϱ : GevreyBump) {lo hi N₀ : ℝ}
    (hlo : 0 < lo) (hlt : lo < hi) (hN₀ : 0 < N₀) (m : ℕ) :
    ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧ ε ≤ 1 / 8 ∧
      ∀ {N d : ℝ}, N₀ ≤ N → 4 * (hi + 1) ≤ d →
      ∀ {Z : ℝ × ℝ → ℝ} {δ : ℝ}, 0 ≤ δ → δ ≤ ε →
        HasCReg (2 * π * N) (m + 2) δ Z →
      ∀ {q : ℝ × ℝ → ℝ} {A : ℝ} {i : ℕ}, 0 ≤ A → i ≤ m →
        ContDiff ℝ ∞ q → (∀ x y, q (x + 2 * π * N, y) = q (x, y)) →
        (∀ k ≤ i, ∫ a, dxyAux k 0 q a ^ 2 ∂(cylμ (2 * π * N) lo hi) ≤ A ^ 2) →
        HmCylJ (2 * π * N) lo hi i 0
          (fun a => deriv (fun x => TcutRaw ϱ d lo hi Z q (x, a.2)) a.1 -
                    deriv (fun x => TcutRaw ϱ d lo hi (fun _ => 0) q (x, a.2)) a.1)
          (C * δ * A) := by
  obtain ⟨C_ibp, hC_pos, hWK⟩ := multilinKern_dx_weakDeriv_x ϱ hlo hlt hN₀
  have hr₀_pos : 0 < bandRad lo := bandRad_pos hlo
  let ε : ℝ := min (1 / 8) (1 / (16 * (bandRad lo)⁻¹))
  have hε_pos : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε_le : ε ≤ 1 / 8 := min_le_left _ _
  let K_m : ℝ := (2 : ℝ) ^ (m + 1) * ((m + 1).factorial : ℝ)
  let C_unit : ℝ := √((m : ℝ) + 1) * (2 * π)⁻¹ * C_ibp * K_m * 16 * (bandRad lo)⁻¹
  let C : ℝ := 2 * C_unit
  refine ⟨C, ε, by dsimp only [C, C_unit, K_m]; positivity, hε_pos, hε_le, ?_⟩
  intro N d hN_ge hd Z δ hδ0 hδ hZ q A i hA hi_le hq_cd hq_per hq_L2
  have hN_pos : 0 < N := lt_of_lt_of_le hN₀ hN_ge
  have hP_pos : 0 < 2 * π * N := by positivity
  let P : ℝ := 2 * π * N
  let μ : Measure (ℝ × ℝ) := cylμ P lo hi
  have : IsFiniteMeasure μ := isFiniteMeasure_cylμ hP_pos hlo hlt
  have hhi_pos : 0 < hi := hlo.trans hlt
  have hae_cyl : ∀ᵐ a ∂μ, a ∈ Ioc 0 P ×ˢ cylE lo hi := by
    dsimp only [μ]; rw [cylμ_eq_restrict]
    exact ae_restrict_mem (measurableSet_Ioc.prod (cylE_measurableSet lo hi))
  let qCut := cutoffY ϱ hi q
  obtain ⟨hqCut_cd, hqCut_per, hqCut_dxy, _, hqCut_bdd⟩ := cutoffY_props ϱ hP_pos hlo hlt hq_cd hq_per
  obtain ⟨M0, hM0_nn, hM0⟩ := hqCut_bdd 0
  obtain ⟨M1, hM1_nn, hM1⟩ := hqCut_bdd 1
  let Mq : ℝ := max M0 M1
  have hMq : 0 ≤ Mq := le_trans hM0_nn (le_max_left _ _)
  have hqCut_dxy_bd : ∀ p : ℝ × ℝ, |qCut p| ≤ Mq ∧ |dxyAux 1 0 qCut p| ≤ Mq := fun p =>
    ⟨by have := hM0 p; rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at this; exact this.trans (le_max_left _ _),
     by have h1 : dxyAux 1 0 qCut p = fderiv ℝ qCut p (1, 0) := by dsimp only [dxyAux]; rw [iteratedFDeriv_one_apply]; congr 1
        rw [h1, ← Real.norm_eq_abs]
        calc ‖fderiv ℝ qCut p (1, 0)‖ ≤ ‖fderiv ℝ qCut p‖ * ‖((1 : ℝ), (0 : ℝ))‖ := (fderiv ℝ qCut p).le_opNorm _
          _ ≤ M1 * 1 := by rw [show ‖((1 : ℝ), (0 : ℝ))‖ = 1 by simp [Prod.norm_def]]; have := hM1 p; rw [norm_iteratedFDeriv_one] at this; exact mul_le_mul_of_nonneg_right this zero_le_one
          _ ≤ Mq := by linarith [le_max_right M0 M1]⟩
  have hqCut_L2 : ∀ k ≤ i, ∫ a, dxyAux k 0 qCut a ^ 2 ∂μ ≤ A ^ 2 := fun k hk => by
    have heq : ∀ᵐ a ∂μ, dxyAux k 0 qCut a ^ 2 = dxyAux k 0 q a ^ 2 := by
      filter_upwards [hae_cyl] with a ha
      have hy : |a.2| < 2 * hi := by
        rcases ha.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact abs_lt.2 ⟨by linarith, by linarith⟩
      rw [hqCut_dxy k 0 a hy]
    rw [integral_congr_ae heq]; exact hq_L2 k hk
  let fn : ℕ → ℝ × ℝ → ℝ := fun n a =>
    (2 * π)⁻¹ * deriv (fun x => multilinKern ϱ d lo hi (t := n + 1) (fun _ => Z) qCut (x, a.2)) a.1
  let Bn : ℕ → ℝ := fun n => C_unit * δ * (1 / 2 : ℝ) ^ n * A
  have hfn_hm : ∀ n : ℕ, HmCylJ P lo hi i 0 (fn n) (Bn n) ∧ ∫ a, |fn n a| ∂μ ≤ √(2 * P * (hi - lo)) * Bn n := fun n => by
    have hZ_α : ∀ α ≤ i, ∀ _r : Fin (n + 1), HasCReg P (α + 2) δ Z := fun α hα _ =>
      ⟨hZ.1.of_le (by exact_mod_cast (show α + 2 ≤ m + 2 by omega)),
        fun l hl => hZ.2.1 l (by omega), hZ.2.2⟩
    have hα_ex : ∀ α : ℕ, ∃ G : ℝ × ℝ → ℝ,
        α ≤ i →
          AEStronglyMeasurable G μ ∧ Integrable (fun a => G a ^ 2) μ ∧
          ∫ a, G a ^ 2 ∂μ ≤
            (((n + 1 : ℕ) + 1 : ℝ) ^ α * (C_ibp * ((n + 1 : ℕ) + 1) * (4 * (bandRad lo)⁻¹) ^ (n + 1) * δ ^ (n + 1) * A)) ^ 2 ∧
          ∀ ψ : ℝ × ℝ → ℝ, IsTestCyl P lo hi ψ →
            ∫ q', deriv (fun x => multilinKern ϱ d lo hi (t := n + 1) (fun _ => Z) qCut (x, q'.2)) q'.1 *
                dxyAux α 0 ψ q' ∂μ =
              (-1 : ℝ) ^ α * ∫ q', G q' * ψ q' ∂μ := fun α => by
      by_cases hα : α ≤ i
      · obtain ⟨G, hGm, hGsq, hGL2, hGwk⟩ := hWK hN_ge hd α (n + 1) (fun _ => Z) (fun _ => δ) qCut A hA
          (fun _ => hδ0) (hZ_α α hα) hqCut_cd hqCut_per (fun k hk => hqCut_L2 k (hk.trans hα))
        refine ⟨G, fun _ => ⟨hGm, hGsq, ?_, hGwk⟩⟩
        simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using hGL2
      · exact ⟨fun _ => 0, fun h => absurd h hα⟩
    choose G_raw hG_raw using hα_ex
    -- Factor estimate: `((n + 2) ^ (m + 1)) * (4 * r₀⁻¹ * δ) ^ (n + 1) ≤ K_m * 16 * r₀⁻¹ * δ * (1 / 2) ^ n`!
    have hfac_n : ∀ α ≤ i,
        (2 * π)⁻¹ * (((n + 1 : ℕ) + 1 : ℝ) ^ α * (C_ibp * ((n + 1 : ℕ) + 1) * (4 * (bandRad lo)⁻¹) ^ (n + 1) * δ ^ (n + 1) * A)) ≤
        Bn n / √((m : ℝ) + 1) := fun α hα => by
      have hα_le : α ≤ m := hα.trans hi_le
      have hpow_α : ((n + 1 : ℕ) + 1 : ℝ) ^ α * ((n + 1 : ℕ) + 1 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) ^ (m + 1) := by
        have hge1 : (1 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by norm_cast; omega
        have heq1 : ((n + 1 : ℕ) + 1 : ℝ) = ((n + 2 : ℕ) : ℝ) := by push_cast; ring
        rw [heq1, ← pow_succ]
        exact pow_le_pow_right₀ hge1 (by omega)
      have hnat := nat_pow_le_two_pow_mul m n
      have h4d : 4 * (bandRad lo)⁻¹ * δ ≤ 1 / 4 := by
        have h1 : δ ≤ 1 / (16 * (bandRad lo)⁻¹) := hδ.trans (min_le_right _ _)
        calc 4 * (bandRad lo)⁻¹ * δ ≤ 4 * (bandRad lo)⁻¹ * (1 / (16 * (bandRad lo)⁻¹)) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = 1 / 4 := by field_simp [(inv_pos.2 hr₀_pos).ne']; ring
      have htail_pow : (2 : ℝ) ^ (n + 2) * (4 * (bandRad lo)⁻¹ * δ) ^ (n + 1) ≤ 16 * (bandRad lo)⁻¹ * δ * (1 / 2 : ℝ) ^ n := by
        have h1 : (4 * (bandRad lo)⁻¹ * δ) ^ n ≤ (1 / 4 : ℝ) ^ n := pow_le_pow_left₀ (by positivity) h4d n
        calc (2 : ℝ) ^ (n + 2) * (4 * (bandRad lo)⁻¹ * δ) ^ (n + 1)
            = (4 * (2 : ℝ) ^ n) * ((4 * (bandRad lo)⁻¹ * δ) * (4 * (bandRad lo)⁻¹ * δ) ^ n) := by
                rw [pow_succ, pow_succ, pow_succ']; ring
          _ ≤ (4 * (2 : ℝ) ^ n) * ((4 * (bandRad lo)⁻¹ * δ) * (1 / 4 : ℝ) ^ n) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (by positivity)) (by positivity)
          _ = 16 * (bandRad lo)⁻¹ * δ * ((2 : ℝ) * (1 / 4 : ℝ)) ^ n := by rw [mul_pow]; ring
          _ = 16 * (bandRad lo)⁻¹ * δ * (1 / 2 : ℝ) ^ n := by norm_num
      have hstep : (((n + 1 : ℕ) + 1 : ℝ) ^ α * ((n + 1 : ℕ) + 1 : ℝ)) * (4 * (bandRad lo)⁻¹) ^ (n + 1) * δ ^ (n + 1) ≤
          K_m * 16 * (bandRad lo)⁻¹ * δ * (1 / 2 : ℝ) ^ n := by
        calc _ = (((n + 1 : ℕ) + 1 : ℝ) ^ α * ((n + 1 : ℕ) + 1 : ℝ)) * (4 * (bandRad lo)⁻¹ * δ) ^ (n + 1) := by
                rw [mul_pow]; ring
          _ ≤ ((n + 2 : ℕ) : ℝ) ^ (m + 1) * (4 * (bandRad lo)⁻¹ * δ) ^ (n + 1) :=
                mul_le_mul_of_nonneg_right hpow_α (by positivity)
          _ ≤ (K_m * (2 : ℝ) ^ (n + 2)) * (4 * (bandRad lo)⁻¹ * δ) ^ (n + 1) :=
                mul_le_mul_of_nonneg_right hnat (by positivity)
          _ = K_m * ((2 : ℝ) ^ (n + 2) * (4 * (bandRad lo)⁻¹ * δ) ^ (n + 1)) := by ring
          _ ≤ K_m * (16 * (bandRad lo)⁻¹ * δ * (1 / 2 : ℝ) ^ n) :=
                mul_le_mul_of_nonneg_left htail_pow (by dsimp only [K_m]; positivity)
          _ = _ := by ring
      have hsr_ne : √((m : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
      calc (2 * π)⁻¹ * (((n + 1 : ℕ) + 1 : ℝ) ^ α * (C_ibp * ((n + 1 : ℕ) + 1) * (4 * (bandRad lo)⁻¹) ^ (n + 1) * δ ^ (n + 1) * A))
          = (2 * π)⁻¹ * C_ibp * ((((n + 1 : ℕ) + 1 : ℝ) ^ α * ((n + 1 : ℕ) + 1 : ℝ)) * (4 * (bandRad lo)⁻¹) ^ (n + 1) * δ ^ (n + 1)) * A := by ring
        _ ≤ (2 * π)⁻¹ * C_ibp * (K_m * 16 * (bandRad lo)⁻¹ * δ * (1 / 2 : ℝ) ^ n) * A :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hstep (by positivity)) hA
        _ = Bn n / √((m : ℝ) + 1) := by dsimp only [Bn, C_unit]; field_simp [hsr_ne]
    -- `fn n` is in `L²` (hence `L¹`) directly from `α = 0`!
    have h0_G := hG_raw 0 (Nat.zero_le i)
    have hfn_eq_G0 : fn n =ᵐ[μ] fun a => (2 * π)⁻¹ * G_raw 0 a := by
      -- At `α = 0`, `h0_G.2.2.2` says `∫ (deriv_x M) * ψ = ∫ G_raw 0 * ψ` for all `IsTestCyl ψ`!
      -- Even simpler: `fn n` has `MemLp 2` directly from `dx_multilinKern_ibp_L2`, and weak-uniqueness gives equality!
      have hfn_mem2 : MemLp (fn n) 2 μ := by
        have h0_raw := hWK hN_ge hd 0 (n + 1) (fun _ => Z) (fun _ => δ) qCut A hA (fun _ => hδ0)
          (hZ_α 0 (Nat.zero_le i)) hqCut_cd hqCut_per (fun k hk => hqCut_L2 k (hk.trans (Nat.zero_le i)))
        -- Actually just use `CylWeak.weakDeriv_unique` once we know `fn n ∈ L²`!
        obtain ⟨C_ibp', _, hIBP'⟩ := dx_multilinKern_ibp_L2 ϱ hlo hlt hN₀
        have hqCut_bd' : ∀ p : ℝ × ℝ, |qCut p| ≤ Mq ∧ ‖fderiv ℝ qCut p‖ ≤ Mq := fun p =>
          ⟨(hqCut_dxy_bd p).1, by have := hM1 p; rw [norm_iteratedFDeriv_one] at this; exact this.trans (le_max_right _ _)⟩
        have hr := hIBP' N d hN_ge hd (n + 1) (fun _ => Z) (fun _ => δ) (fun _ => hδ0)
          (fun _ => (hZ_α 0 (Nat.zero_le i) ⟨0, Nat.succ_pos n⟩).1)
          (fun _ => (hZ_α 0 (Nat.zero_le i) ⟨0, Nat.succ_pos n⟩).2.1)
          qCut A Mq hA hMq (fun a => hqCut_per a.1 a.2) (hqCut_cd.of_le (by simp)) hqCut_bd' (by simpa [dxyAux_zero_zero] using hqCut_L2 0 (Nat.zero_le i))
        refine (memLp_two_iff_integrable_sq (hr.1.const_mul _)).2 ?_
        have heq : (fun a => fn n a ^ 2) = fun a => ((2 * π)⁻¹ ^ 2) *
            (deriv (fun x => multilinKern ϱ d lo hi (t := n + 1) (fun _ => Z) qCut (x, a.2)) a.1) ^ 2 := by
          ext a; dsimp only [fn]; rw [mul_pow]
        rw [heq]; exact hr.2.1.const_mul _
      have hG0_mem2 : MemLp (fun a => (2 * π)⁻¹ * G_raw 0 a) 2 μ :=
        ((memLp_two_iff_integrable_sq h0_G.1).2 h0_G.2.1).const_mul _
      refine weakDeriv_unique hP_pos hlo hlt hfn_mem2 hG0_mem2 fun ψ hψ => ?_
      have h1 := h0_G.2.2.2 ψ hψ
      simp only [dxyAux_zero_zero, pow_zero, one_mul] at h1
      have heq1 : (fun a => fn n a * ψ a) = fun a => (2 * π)⁻¹ * (deriv (fun x => multilinKern ϱ d lo hi (t := n + 1) (fun _ => Z) qCut (x, a.2)) a.1 * ψ a) := by
        ext a; dsimp only [fn]; ring
      have heq2 : (fun a => (2 * π)⁻¹ * G_raw 0 a * ψ a) = fun a => (2 * π)⁻¹ * (G_raw 0 a * ψ a) := by
        ext a; ring
      rw [heq1, heq2, integral_const_mul, integral_const_mul, h1]
    have hfn_L2 : Integrable (fun a => fn n a ^ 2) μ ∧ ∫ a, fn n a ^ 2 ∂μ ≤ Bn n ^ 2 := by
      have hG0_sq : Integrable (fun a => ((2 * π)⁻¹ * G_raw 0 a) ^ 2) μ := by
        have heq : (fun a => ((2 * π)⁻¹ * G_raw 0 a) ^ 2) = fun a => (2 * π)⁻¹ ^ 2 * G_raw 0 a ^ 2 := by ext a; ring
        rw [heq]; exact h0_G.2.1.const_mul _
      refine ⟨hG0_sq.congr (hfn_eq_G0.symm.mono fun _ ha => congrArg (· ^ 2) ha), ?_⟩
      rw [integral_congr_ae (hfn_eq_G0.mono fun _ ha => congrArg (· ^ 2) ha)]
      have heq : (fun a => ((2 * π)⁻¹ * G_raw 0 a) ^ 2) = fun a => (2 * π)⁻¹ ^ 2 * G_raw 0 a ^ 2 := by ext a; ring
      rw [heq, integral_const_mul]
      have hbound0 := hfac_n 0 (Nat.zero_le i)
      calc (2 * π)⁻¹ ^ 2 * ∫ a, G_raw 0 a ^ 2 ∂μ
          ≤ (2 * π)⁻¹ ^ 2 * (((n + 1 : ℕ) + 1 : ℝ) ^ 0 * (C_ibp * ((n + 1 : ℕ) + 1) * (4 * (bandRad lo)⁻¹) ^ (n + 1) * δ ^ (n + 1) * A)) ^ 2 :=
            mul_le_mul_of_nonneg_left h0_G.2.2.1 (sq_nonneg _)
        _ = ((2 * π)⁻¹ * (((n + 1 : ℕ) + 1 : ℝ) ^ 0 * (C_ibp * ((n + 1 : ℕ) + 1) * (4 * (bandRad lo)⁻¹) ^ (n + 1) * δ ^ (n + 1) * A))) ^ 2 := by ring
        _ ≤ (Bn n / √((m : ℝ) + 1)) ^ 2 := pow_le_pow_left₀ (by positivity) hbound0 2
        _ ≤ Bn n ^ 2 := by
            rw [div_pow, Real.sq_sqrt (by positivity)]
            exact div_le_self (sq_nonneg _) (by linarith [Nat.cast_nonneg (α := ℝ) m])
    have hL1 := integral_abs_le_of_integral_sq_le hP_pos hlo hlt (by dsimp only [Bn]; positivity)
      ((h0_G.1.const_mul _).congr hfn_eq_G0.symm) hfn_L2.1 hfn_L2.2
    refine ⟨?_, hL1.2⟩
    rw [HmCylJ_iff_exists_weakDeriv hP_pos hlo hlt i 0 (by dsimp only [Bn]; positivity)]
    refine ⟨hL1.1, fun α _ a => (2 * π)⁻¹ * G_raw α a, ?_, ?_, ?_⟩
    · intro α hα j hj
      have hG := hG_raw α hα
      exact ((memLp_two_iff_integrable_sq hG.1).2 hG.2.1).const_mul _
    · intro α hα j hj ψ hψ
      have hj0 : j = 0 := Nat.eq_zero_of_le_zero (hj.trans (min_le_left _ _))
      subst hj0; simp only [Nat.add_zero]
      have hG := hG_raw α hα
      have heq1 : (fun q' => fn n q' * dxyAux α 0 ψ q') =
          fun q' => (2 * π)⁻¹ * (deriv (fun x => multilinKern ϱ d lo hi (t := n + 1) (fun _ => Z) qCut (x, q'.2)) q'.1 * dxyAux α 0 ψ q') := by
        ext q'; dsimp only [fn]; ring
      have heq2 : (fun q' => (2 * π)⁻¹ * G_raw α q' * ψ q') = fun q' => (2 * π)⁻¹ * (G_raw α q' * ψ q') := by
        ext q'; ring
      rw [heq1, heq2, integral_const_mul, integral_const_mul, hG.2.2.2 ψ hψ]; ring
    · simp only [Nat.zero_min, Nat.zero_add, Finset.range_one, Finset.sum_singleton]
      have hterm_le : ∀ α ∈ Finset.range (i + 1),
          ∫ a, ((2 * π)⁻¹ * G_raw α a) ^ 2 ∂μ ≤ (Bn n / √((m : ℝ) + 1)) ^ 2 := fun α hα => by
        have hα' : α ≤ i := Nat.lt_succ_iff.1 (Finset.mem_range.1 hα)
        have hG := hG_raw α hα'
        have heq : (fun a => ((2 * π)⁻¹ * G_raw α a) ^ 2) = fun a => (2 * π)⁻¹ ^ 2 * G_raw α a ^ 2 := by ext a; ring
        rw [heq, integral_const_mul]
        calc (2 * π)⁻¹ ^ 2 * ∫ a, G_raw α a ^ 2 ∂μ
            ≤ (2 * π)⁻¹ ^ 2 * (((n + 1 : ℕ) + 1 : ℝ) ^ α * (C_ibp * ((n + 1 : ℕ) + 1) * (4 * (bandRad lo)⁻¹) ^ (n + 1) * δ ^ (n + 1) * A)) ^ 2 :=
              mul_le_mul_of_nonneg_left hG.2.2.1 (sq_nonneg _)
          _ = ((2 * π)⁻¹ * (((n + 1 : ℕ) + 1 : ℝ) ^ α * (C_ibp * ((n + 1 : ℕ) + 1) * (4 * (bandRad lo)⁻¹) ^ (n + 1) * δ ^ (n + 1) * A))) ^ 2 := by ring
          _ ≤ (Bn n / √((m : ℝ) + 1)) ^ 2 := pow_le_pow_left₀ (by positivity) (hfac_n α hα') 2
      calc ∑ α ∈ Finset.range (i + 1), ∫ a, ((2 * π)⁻¹ * G_raw α a) ^ 2 ∂μ
          ≤ ∑ _α ∈ Finset.range (i + 1), (Bn n / √((m : ℝ) + 1)) ^ 2 := Finset.sum_le_sum hterm_le
        _ = ((i + 1 : ℕ) : ℝ) * (Bn n ^ 2 / ((m : ℝ) + 1)) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, div_pow, Real.sq_sqrt (by positivity)]
        _ ≤ ((m : ℝ) + 1) * (Bn n ^ 2 / ((m : ℝ) + 1)) := by
            refine mul_le_mul_of_nonneg_right (by exact_mod_cast (show i + 1 ≤ m + 1 by omega)) (by positivity)
        _ = Bn n ^ 2 := mul_div_cancel₀ _ (by positivity)
  -- Sum over `n : ℕ` via `CylAlgebra.HmCylJ_tsum`!
  have hBn_sum : Summable Bn :=
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).mul_left (C_unit * δ * A)).congr
      fun n => by dsimp only [Bn]; ring
  have hBn_le : ∑' n, Bn n ≤ C * δ * A := by
    have heq : (∑' n, Bn n) = (C_unit * δ * A) * ∑' n : ℕ, (1 / 2 : ℝ) ^ n := by
      rw [← tsum_mul_left]; exact tsum_congr fun n => by dsimp only [Bn]; ring
    rw [heq, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    dsimp only [C]; ring_nf; rfl
  have hL1_sum : Summable (fun n => ∫ a, |fn n a| ∂μ) :=
    Summable.of_nonneg_of_le (fun n => integral_nonneg fun _ => abs_nonneg _)
      (fun n => (hfn_hm n).2) (hBn_sum.mul_left _)
  have htsum_hm := HmCylJ_tsum hP_pos hlo hlt i 0 (fun n => by dsimp only [Bn]; positivity)
    hBn_sum hBn_le (fun n => (hfn_hm n).1) hL1_sum
  -- Transfer via a.e. equality `deriv_x (TcutRaw d Z q) - deriv_x (TcutRaw d 0 q) = ∑' n, fn n`!
  have hae_eq : (fun a => ∑' n : ℕ, fn n a) =ᵐ[μ]
      fun a => deriv (fun x => TcutRaw ϱ d lo hi Z q (x, a.2)) a.1 -
               deriv (fun x => TcutRaw ϱ d lo hi (fun _ => 0) q (x, a.2)) a.1 := by
    have hTcut_eq : ∀ Z' a, TcutRaw ϱ d lo hi Z' qCut a = TcutRaw ϱ d lo hi Z' q a := fun Z' a => by
      unfold TcutRaw
      refine integral_congr_ae (Eventually.of_forall fun x' => ?_)
      refine setIntegral_congr_fun (cylE_measurableSet lo hi) fun y' hy' => ?_
      have hy : |y'| < 2 * hi := by
        rcases hy' with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact abs_lt.2 ⟨by linarith, by linarith⟩
      congr 1; simpa only [dxyAux_zero_zero] using hqCut_dxy 0 0 (x', y') hy
    filter_upwards [hae_cyl] with a ha
    have hhd := hasDerivAt_TcutRaw_sub_zero_eq_tsum ϱ hlo hlt hd hδ0 (hδ.trans hε_le)
      (hZ.1.of_le (by exact_mod_cast (show 2 ≤ m + 2 by omega)))
      (fun l hl => hZ.2.1 l (by omega)) hMq (hqCut_cd.of_le (by simp)) hqCut_dxy_bd ha.2
    have h1 : (fun x => TcutRaw ϱ d lo hi Z q (x, a.2)) = fun x => TcutRaw ϱ d lo hi Z qCut (x, a.2) :=
      funext fun x => (hTcut_eq _ _).symm
    have h2 : (fun x => TcutRaw ϱ d lo hi (fun _ => 0) q (x, a.2)) = fun x => TcutRaw ϱ d lo hi (fun _ => 0) qCut (x, a.2) :=
      funext fun x => (hTcut_eq _ _).symm
    rw [h1, h2, hhd.2.2.deriv, hhd.2.1.deriv]
    dsimp only [fn]; ring
  exact HmCylJ_congr_ae hae_eq htsum_hm

/-- **Stage 2C Export 2 (Full `H^{m, J}` bound for `IsTestCyl q`):** for `J ≤ m`, `Z ∈ C^{m+2}` small,
and `IsTestCyl (2πN) lo hi q`, `HmCylJ (2πN) lo hi m J (∂_x T_Z q - ∂_x T_0 q) (C * δ * A)`. -/
theorem dx_TcutRaw_sub_zero_isTest_HmJ (ϱ : GevreyBump) {lo hi N₀ : ℝ}
    (hlo : 0 < lo) (hlt : lo < hi) (hN₀ : 0 < N₀) (m : ℕ) :
    ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧ ε ≤ 1 / 8 ∧
      ∀ {N d : ℝ}, N₀ ≤ N → 4 * (hi + 1) ≤ d →
      ∀ {Z : ℝ × ℝ → ℝ} {δ : ℝ}, 0 ≤ δ → δ ≤ ε →
        HasCReg (2 * π * N) (m + 2) δ Z →
      ∀ {q : ℝ × ℝ → ℝ} {A : ℝ} {J : ℕ}, 0 ≤ A → J ≤ m →
        IsTestCyl (2 * π * N) lo hi q →
        (∀ i ≤ m, ∀ j ≤ min J (m - i), ∫ a, dxyAux i j q a ^ 2 ∂(cylμ (2 * π * N) lo hi) ≤ A ^ 2) →
        HmCylJ (2 * π * N) lo hi m J
          (fun a => deriv (fun x => TcutRaw ϱ d lo hi Z q (x, a.2)) a.1 -
                    deriv (fun x => TcutRaw ϱ d lo hi (fun _ => 0) q (x, a.2)) a.1)
          (C * δ * A) := by
  obtain ⟨C_ibp, hC_pos, hWK⟩ := multilinKern_dx_weakDeriv_xy ϱ hlo hlt hN₀
  have hr₀_pos : 0 < bandRad lo := bandRad_pos hlo
  let ε : ℝ := min (1 / 8) (1 / (16 * (bandRad lo)⁻¹))
  have hε_pos : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε_le : ε ≤ 1 / 8 := min_le_left _ _
  let K_m : ℝ := (2 : ℝ) ^ (m + 1) * ((m + 1).factorial : ℝ)
  let C_unit : ℝ := ((m : ℝ) + 1) * (2 * π)⁻¹ * C_ibp * K_m * 16 * (bandRad lo)⁻¹
  let C : ℝ := 2 * C_unit
  refine ⟨C, ε, by dsimp only [C, C_unit, K_m]; positivity, hε_pos, hε_le, ?_⟩
  intro N d hN_ge hd Z δ hδ0 hδ hZ q A J hA hJ_le hq_test hq_L2
  have hN_pos : 0 < N := lt_of_lt_of_le hN₀ hN_ge
  have hP_pos : 0 < 2 * π * N := by positivity
  let P : ℝ := 2 * π * N
  let μ : Measure (ℝ × ℝ) := cylμ P lo hi
  have : IsFiniteMeasure μ := isFiniteMeasure_cylμ hP_pos hlo hlt
  have hhi_pos : 0 < hi := hlo.trans hlt
  have hae_cyl : ∀ᵐ a ∂μ, a ∈ Ioc 0 P ×ˢ cylE lo hi := by
    dsimp only [μ]; rw [cylμ_eq_restrict]
    exact ae_restrict_mem (measurableSet_Ioc.prod (cylE_measurableSet lo hi))
  let q₀ := Set.indicator ((univ : Set ℝ) ×ˢ cylE lo hi) q
  obtain ⟨hq₀_cd, hq₀_per, _, hq₀_dxy, hq₀_bdd⟩ := isTestCyl_zeroExt_props hP_pos hlo hlt hq_test
  obtain ⟨M0, hM0_nn, hM0⟩ := hq₀_bdd 0
  obtain ⟨M1, hM1_nn, hM1⟩ := hq₀_bdd 1
  let Mq : ℝ := max M0 M1
  have hMq : 0 ≤ Mq := le_trans hM0_nn (le_max_left _ _)
  have hq₀_dxy_bd : ∀ p : ℝ × ℝ, |q₀ p| ≤ Mq ∧ |dxyAux 1 0 q₀ p| ≤ Mq := fun p =>
    ⟨by have := hM0 p; rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at this; exact this.trans (le_max_left _ _),
     by have h1 : dxyAux 1 0 q₀ p = fderiv ℝ q₀ p (1, 0) := by dsimp only [dxyAux]; rw [iteratedFDeriv_one_apply]; congr 1
        rw [h1, ← Real.norm_eq_abs]
        calc ‖fderiv ℝ q₀ p (1, 0)‖ ≤ ‖fderiv ℝ q₀ p‖ * ‖((1 : ℝ), (0 : ℝ))‖ := (fderiv ℝ q₀ p).le_opNorm _
          _ ≤ M1 * 1 := by rw [show ‖((1 : ℝ), (0 : ℝ))‖ = 1 by simp [Prod.norm_def]]; have := hM1 p; rw [norm_iteratedFDeriv_one] at this; exact mul_le_mul_of_nonneg_right this zero_le_one
          _ ≤ Mq := by linarith [le_max_right M0 M1]⟩
  let fn : ℕ → ℝ × ℝ → ℝ := fun n a =>
    (2 * π)⁻¹ * deriv (fun x => multilinKern ϱ d lo hi (t := n + 1) (fun _ => Z) q (x, a.2)) a.1
  let Bn : ℕ → ℝ := fun n => C_unit * δ * (1 / 2 : ℝ) ^ n * A
  have hfn_hm : ∀ n : ℕ, HmCylJ P lo hi m J (fn n) (Bn n) ∧ ∫ a, |fn n a| ∂μ ≤ √(2 * P * (hi - lo)) * Bn n := fun n => by
    have hαβ_ex : ∀ α β : ℕ, ∃ G : ℝ × ℝ → ℝ,
        (α ≤ m ∧ β ≤ min J (m - α)) →
          AEStronglyMeasurable G μ ∧ Integrable (fun a => G a ^ 2) μ ∧
          ∫ a, G a ^ 2 ∂μ ≤
            (((n + 1 : ℕ) + 1 : ℝ) ^ (α + β) * (C_ibp * ((n + 1 : ℕ) + 1) * (4 * (bandRad lo)⁻¹) ^ (n + 1) * δ ^ (n + 1) * A)) ^ 2 ∧
          ∀ ψ : ℝ × ℝ → ℝ, IsTestCyl P lo hi ψ →
            ∫ q', deriv (fun x => multilinKern ϱ d lo hi (t := n + 1) (fun _ => Z) q (x, q'.2)) q'.1 *
                dxyAux α β ψ q' ∂μ =
              (-1 : ℝ) ^ (α + β) * ∫ q', G q' * ψ q' ∂μ := fun α β => by
      by_cases h : α ≤ m ∧ β ≤ min J (m - α)
      · have hαβ : α + β ≤ m := by have := h.2.trans (min_le_right _ _); omega
        obtain ⟨G, hGm, hGsq, hGL2, hGwk⟩ := hWK hN_ge hd α β (n + 1) (fun _ => Z) (fun _ => δ) q A hA
          (fun _ => hδ0)
          (fun _ => ⟨hZ.1.of_le (by exact_mod_cast (show α + β + 2 ≤ m + 2 by omega)),
            fun l hl => hZ.2.1 l (by omega), hZ.2.2⟩)
          hq_test (fun i' hi' j' hj' => hq_L2 i' (hi'.trans h.1) j' (le_min (hj'.trans (h.2.trans (min_le_left _ _))) (by omega)))
        refine ⟨G, fun _ => ⟨hGm, hGsq, ?_, hGwk⟩⟩
        simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using hGL2
      · exact ⟨fun _ => 0, fun h' => absurd h' h⟩
    choose G_raw hG_raw using hαβ_ex
    have hfac_n : ∀ α β : ℕ, α + β ≤ m →
        (2 * π)⁻¹ * (((n + 1 : ℕ) + 1 : ℝ) ^ (α + β) * (C_ibp * ((n + 1 : ℕ) + 1) * (4 * (bandRad lo)⁻¹) ^ (n + 1) * δ ^ (n + 1) * A)) ≤
        Bn n / ((m : ℝ) + 1) := fun α β hαβ => by
      have hpow_α : ((n + 1 : ℕ) + 1 : ℝ) ^ (α + β) * ((n + 1 : ℕ) + 1 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) ^ (m + 1) := by
        have hge1 : (1 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by norm_cast; omega
        have heq1 : ((n + 1 : ℕ) + 1 : ℝ) = ((n + 2 : ℕ) : ℝ) := by push_cast; ring
        rw [heq1, ← pow_succ]
        exact pow_le_pow_right₀ hge1 (by omega)
      have hnat := nat_pow_le_two_pow_mul m n
      have h4d : 4 * (bandRad lo)⁻¹ * δ ≤ 1 / 4 := by
        have h1 : δ ≤ 1 / (16 * (bandRad lo)⁻¹) := hδ.trans (min_le_right _ _)
        calc 4 * (bandRad lo)⁻¹ * δ ≤ 4 * (bandRad lo)⁻¹ * (1 / (16 * (bandRad lo)⁻¹)) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = 1 / 4 := by field_simp [(inv_pos.2 hr₀_pos).ne']; ring
      have htail_pow : (2 : ℝ) ^ (n + 2) * (4 * (bandRad lo)⁻¹ * δ) ^ (n + 1) ≤ 16 * (bandRad lo)⁻¹ * δ * (1 / 2 : ℝ) ^ n := by
        have h1 : (4 * (bandRad lo)⁻¹ * δ) ^ n ≤ (1 / 4 : ℝ) ^ n := pow_le_pow_left₀ (by positivity) h4d n
        calc (2 : ℝ) ^ (n + 2) * (4 * (bandRad lo)⁻¹ * δ) ^ (n + 1)
            = (4 * (2 : ℝ) ^ n) * ((4 * (bandRad lo)⁻¹ * δ) * (4 * (bandRad lo)⁻¹ * δ) ^ n) := by
                rw [pow_succ, pow_succ, pow_succ']; ring
          _ ≤ (4 * (2 : ℝ) ^ n) * ((4 * (bandRad lo)⁻¹ * δ) * (1 / 4 : ℝ) ^ n) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (by positivity)) (by positivity)
          _ = 16 * (bandRad lo)⁻¹ * δ * ((2 : ℝ) * (1 / 4 : ℝ)) ^ n := by rw [mul_pow]; ring
          _ = 16 * (bandRad lo)⁻¹ * δ * (1 / 2 : ℝ) ^ n := by norm_num
      have hstep : (((n + 1 : ℕ) + 1 : ℝ) ^ (α + β) * ((n + 1 : ℕ) + 1 : ℝ)) * (4 * (bandRad lo)⁻¹) ^ (n + 1) * δ ^ (n + 1) ≤
          K_m * 16 * (bandRad lo)⁻¹ * δ * (1 / 2 : ℝ) ^ n := by
        calc _ = (((n + 1 : ℕ) + 1 : ℝ) ^ (α + β) * ((n + 1 : ℕ) + 1 : ℝ)) * (4 * (bandRad lo)⁻¹ * δ) ^ (n + 1) := by
                rw [mul_pow]; ring
          _ ≤ ((n + 2 : ℕ) : ℝ) ^ (m + 1) * (4 * (bandRad lo)⁻¹ * δ) ^ (n + 1) :=
                mul_le_mul_of_nonneg_right hpow_α (by positivity)
          _ ≤ (K_m * (2 : ℝ) ^ (n + 2)) * (4 * (bandRad lo)⁻¹ * δ) ^ (n + 1) :=
                mul_le_mul_of_nonneg_right hnat (by positivity)
          _ = K_m * ((2 : ℝ) ^ (n + 2) * (4 * (bandRad lo)⁻¹ * δ) ^ (n + 1)) := by ring
          _ ≤ K_m * (16 * (bandRad lo)⁻¹ * δ * (1 / 2 : ℝ) ^ n) :=
                mul_le_mul_of_nonneg_left htail_pow (by dsimp only [K_m]; positivity)
          _ = _ := by ring
      have hm_ne : ((m : ℝ) + 1) ≠ 0 := by positivity
      calc (2 * π)⁻¹ * (((n + 1 : ℕ) + 1 : ℝ) ^ (α + β) * (C_ibp * ((n + 1 : ℕ) + 1) * (4 * (bandRad lo)⁻¹) ^ (n + 1) * δ ^ (n + 1) * A))
          = (2 * π)⁻¹ * C_ibp * ((((n + 1 : ℕ) + 1 : ℝ) ^ (α + β) * ((n + 1 : ℕ) + 1 : ℝ)) * (4 * (bandRad lo)⁻¹) ^ (n + 1) * δ ^ (n + 1)) * A := by ring
        _ ≤ (2 * π)⁻¹ * C_ibp * (K_m * 16 * (bandRad lo)⁻¹ * δ * (1 / 2 : ℝ) ^ n) * A :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hstep (by positivity)) hA
        _ = Bn n / ((m : ℝ) + 1) := by dsimp only [Bn, C_unit]; field_simp [hm_ne]
    have h0_G := hG_raw 0 0 ⟨Nat.zero_le m, Nat.zero_le _⟩
    have hfn_eq_G0 : fn n =ᵐ[μ] fun a => (2 * π)⁻¹ * G_raw 0 0 a := by
      have hfn_mem2 : MemLp (fn n) 2 μ := by
        obtain ⟨_, _, hIBP'⟩ := dx_multilinKern_ibp_L2 ϱ hlo hlt hN₀
        have hq₀_bd' : ∀ p : ℝ × ℝ, |q₀ p| ≤ Mq ∧ ‖fderiv ℝ q₀ p‖ ≤ Mq := fun p =>
          ⟨(hq₀_dxy_bd p).1, by have := hM1 p; rw [norm_iteratedFDeriv_one] at this; exact this.trans (le_max_right _ _)⟩
        have hq₀_L2 : ∫ a, q₀ a ^ 2 ∂μ ≤ A ^ 2 := by
          have heq : ∀ᵐ a ∂μ, q₀ a ^ 2 = dxyAux 0 0 q a ^ 2 := by
            filter_upwards [hae_cyl] with a ha
            dsimp only [q₀]; rw [indicator_of_mem (show a ∈ (univ : Set ℝ) ×ˢ cylE lo hi from ⟨trivial, ha.2⟩), dxyAux_zero_zero]
          rw [integral_congr_ae heq]; exact hq_L2 0 (Nat.zero_le m) 0 (Nat.zero_le _)
        have hr := hIBP' N d hN_ge hd (n + 1) (fun _ => Z) (fun _ => δ) (fun _ => hδ0)
          (fun _ => hZ.1.of_le (by exact_mod_cast (show (2 : ℕ) ≤ m + 2 by omega)))
          (fun _ l hl => hZ.2.1 l (by omega))
          q₀ A Mq hA hMq (fun a => hq₀_per a.1 a.2) (hq₀_cd.of_le (by simp)) hq₀_bd' hq₀_L2
        have hmk_eq : multilinKern ϱ d lo hi (t := n + 1) (fun _ => Z) q₀ =
            multilinKern ϱ d lo hi (t := n + 1) (fun _ => Z) q := by
          ext a; unfold multilinKern
          refine setIntegral_congr_fun (MeasurableSet.univ.prod measurableSet_Icc) fun z _ => ?_
          congr 1; dsimp only [q₀]; rw [Set.indicator_indicator, Set.inter_self]
        rw [hmk_eq] at hr
        refine (memLp_two_iff_integrable_sq (hr.1.const_mul _)).2 ?_
        have heq : (fun a => fn n a ^ 2) = fun a => ((2 * π)⁻¹ ^ 2) *
            (deriv (fun x => multilinKern ϱ d lo hi (t := n + 1) (fun _ => Z) q (x, a.2)) a.1) ^ 2 := by
          ext a; dsimp only [fn]; rw [mul_pow]
        rw [heq]; exact hr.2.1.const_mul _
      have hG0_mem2 : MemLp (fun a => (2 * π)⁻¹ * G_raw 0 0 a) 2 μ :=
        ((memLp_two_iff_integrable_sq h0_G.1).2 h0_G.2.1).const_mul _
      refine weakDeriv_unique hP_pos hlo hlt hfn_mem2 hG0_mem2 fun ψ hψ => ?_
      have h1 := h0_G.2.2.2 ψ hψ
      simp only [dxyAux_zero_zero, Nat.add_zero, pow_zero, one_mul] at h1
      have heq1 : (fun a => fn n a * ψ a) = fun a => (2 * π)⁻¹ * (deriv (fun x => multilinKern ϱ d lo hi (t := n + 1) (fun _ => Z) q (x, a.2)) a.1 * ψ a) := by
        ext a; dsimp only [fn]; ring
      have heq2 : (fun a => (2 * π)⁻¹ * G_raw 0 0 a * ψ a) = fun a => (2 * π)⁻¹ * (G_raw 0 0 a * ψ a) := by
        ext a; ring
      rw [heq1, heq2, integral_const_mul, integral_const_mul, h1]
    have hfn_L2 : Integrable (fun a => fn n a ^ 2) μ ∧ ∫ a, fn n a ^ 2 ∂μ ≤ Bn n ^ 2 := by
      have hG0_sq : Integrable (fun a => ((2 * π)⁻¹ * G_raw 0 0 a) ^ 2) μ := by
        have heq : (fun a => ((2 * π)⁻¹ * G_raw 0 0 a) ^ 2) = fun a => (2 * π)⁻¹ ^ 2 * G_raw 0 0 a ^ 2 := by ext a; ring
        rw [heq]; exact h0_G.2.1.const_mul _
      refine ⟨hG0_sq.congr (hfn_eq_G0.symm.mono fun _ ha => congrArg (· ^ 2) ha), ?_⟩
      rw [integral_congr_ae (hfn_eq_G0.mono fun _ ha => congrArg (· ^ 2) ha)]
      have heq : (fun a => ((2 * π)⁻¹ * G_raw 0 0 a) ^ 2) = fun a => (2 * π)⁻¹ ^ 2 * G_raw 0 0 a ^ 2 := by ext a; ring
      rw [heq, integral_const_mul]
      calc (2 * π)⁻¹ ^ 2 * ∫ a, G_raw 0 0 a ^ 2 ∂μ
          ≤ (2 * π)⁻¹ ^ 2 * (((n + 1 : ℕ) + 1 : ℝ) ^ (0 + 0) * (C_ibp * ((n + 1 : ℕ) + 1) * (4 * (bandRad lo)⁻¹) ^ (n + 1) * δ ^ (n + 1) * A)) ^ 2 :=
            mul_le_mul_of_nonneg_left h0_G.2.2.1 (sq_nonneg _)
        _ = ((2 * π)⁻¹ * (((n + 1 : ℕ) + 1 : ℝ) ^ (0 + 0) * (C_ibp * ((n + 1 : ℕ) + 1) * (4 * (bandRad lo)⁻¹) ^ (n + 1) * δ ^ (n + 1) * A))) ^ 2 := by ring
        _ ≤ (Bn n / ((m : ℝ) + 1)) ^ 2 := pow_le_pow_left₀ (by positivity) (hfac_n 0 0 (Nat.zero_le m)) 2
        _ ≤ Bn n ^ 2 := by
            rw [div_pow]
            exact div_le_self (sq_nonneg _) (one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) m]))
    have hL1 := integral_abs_le_of_integral_sq_le hP_pos hlo hlt (by dsimp only [Bn]; positivity)
      ((h0_G.1.const_mul _).congr hfn_eq_G0.symm) hfn_L2.1 hfn_L2.2
    refine ⟨?_, hL1.2⟩
    rw [HmCylJ_iff_exists_weakDeriv hP_pos hlo hlt m J (by dsimp only [Bn]; positivity)]
    refine ⟨hL1.1, fun α β a => (2 * π)⁻¹ * G_raw α β a, ?_, ?_, ?_⟩
    · intro α hα β hβ
      have hG := hG_raw α β ⟨hα, hβ⟩
      exact ((memLp_two_iff_integrable_sq hG.1).2 hG.2.1).const_mul _
    · intro α hα β hβ ψ hψ
      have hG := hG_raw α β ⟨hα, hβ⟩
      have heq1 : (fun q' => fn n q' * dxyAux α β ψ q') =
          fun q' => (2 * π)⁻¹ * (deriv (fun x => multilinKern ϱ d lo hi (t := n + 1) (fun _ => Z) q (x, q'.2)) q'.1 * dxyAux α β ψ q') := by
        ext q'; dsimp only [fn]; ring
      have heq2 : (fun q' => (2 * π)⁻¹ * G_raw α β q' * ψ q') = fun q' => (2 * π)⁻¹ * (G_raw α β q' * ψ q') := by
        ext q'; ring
      rw [heq1, heq2, integral_const_mul, integral_const_mul, hG.2.2.2 ψ hψ]; ring
    · have hterm_le : ∀ α ∈ Finset.range (m + 1), ∀ β ∈ Finset.range (min J (m - α) + 1),
          ∫ a, ((2 * π)⁻¹ * G_raw α β a) ^ 2 ∂μ ≤ (Bn n / ((m : ℝ) + 1)) ^ 2 := fun α hα β hβ => by
        have hα' : α ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hα)
        have hβ' : β ≤ min J (m - α) := Nat.lt_succ_iff.1 (Finset.mem_range.1 hβ)
        have hαβ : α + β ≤ m := by have := hβ'.trans (min_le_right _ _); omega
        have hG := hG_raw α β ⟨hα', hβ'⟩
        have heq : (fun a => ((2 * π)⁻¹ * G_raw α β a) ^ 2) = fun a => (2 * π)⁻¹ ^ 2 * G_raw α β a ^ 2 := by ext a; ring
        rw [heq, integral_const_mul]
        calc (2 * π)⁻¹ ^ 2 * ∫ a, G_raw α β a ^ 2 ∂μ
            ≤ (2 * π)⁻¹ ^ 2 * (((n + 1 : ℕ) + 1 : ℝ) ^ (α + β) * (C_ibp * ((n + 1 : ℕ) + 1) * (4 * (bandRad lo)⁻¹) ^ (n + 1) * δ ^ (n + 1) * A)) ^ 2 :=
              mul_le_mul_of_nonneg_left hG.2.2.1 (sq_nonneg _)
          _ = ((2 * π)⁻¹ * (((n + 1 : ℕ) + 1 : ℝ) ^ (α + β) * (C_ibp * ((n + 1 : ℕ) + 1) * (4 * (bandRad lo)⁻¹) ^ (n + 1) * δ ^ (n + 1) * A))) ^ 2 := by ring
          _ ≤ (Bn n / ((m : ℝ) + 1)) ^ 2 := pow_le_pow_left₀ (by positivity) (hfac_n α β hαβ) 2
      calc ∑ α ∈ Finset.range (m + 1), ∑ β ∈ Finset.range (min J (m - α) + 1), ∫ a, ((2 * π)⁻¹ * G_raw α β a) ^ 2 ∂μ
          ≤ ∑ α ∈ Finset.range (m + 1), ∑ _β ∈ Finset.range (min J (m - α) + 1), (Bn n / ((m : ℝ) + 1)) ^ 2 :=
            Finset.sum_le_sum fun α hα => Finset.sum_le_sum fun β hβ => hterm_le α hα β hβ
        _ ≤ ∑ _α ∈ Finset.range (m + 1), ((m : ℝ) + 1) * (Bn n / ((m : ℝ) + 1)) ^ 2 := by
            refine Finset.sum_le_sum fun α _ => ?_
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
            have : min J (m - α) + 1 ≤ m + 1 := by have := min_le_right J (m - α); omega
            exact_mod_cast this
        _ = ((m : ℝ) + 1) * (((m : ℝ) + 1) * (Bn n / ((m : ℝ) + 1)) ^ 2) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
        _ = Bn n ^ 2 := by
            have hm_ne : ((m : ℝ) + 1) ≠ 0 := by positivity
            rw [div_pow]; field_simp [hm_ne]
  have hBn_sum : Summable Bn :=
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).mul_left (C_unit * δ * A)).congr
      fun n => by dsimp only [Bn]; ring
  have hBn_le : ∑' n, Bn n ≤ C * δ * A := by
    have heq : (∑' n, Bn n) = (C_unit * δ * A) * ∑' n : ℕ, (1 / 2 : ℝ) ^ n := by
      rw [← tsum_mul_left]; exact tsum_congr fun n => by dsimp only [Bn]; ring
    rw [heq, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    dsimp only [C]; ring_nf; rfl
  have hL1_sum : Summable (fun n => ∫ a, |fn n a| ∂μ) :=
    Summable.of_nonneg_of_le (fun n => integral_nonneg fun _ => abs_nonneg _)
      (fun n => (hfn_hm n).2) (hBn_sum.mul_left _)
  have htsum_hm := HmCylJ_tsum hP_pos hlo hlt m J (fun n => by dsimp only [Bn]; positivity)
    hBn_sum hBn_le (fun n => (hfn_hm n).1) hL1_sum
  have hae_eq : (fun a => ∑' n : ℕ, fn n a) =ᵐ[μ]
      fun a => deriv (fun x => TcutRaw ϱ d lo hi Z q (x, a.2)) a.1 -
               deriv (fun x => TcutRaw ϱ d lo hi (fun _ => 0) q (x, a.2)) a.1 := by
    have hTcut_eq : ∀ Z' a, TcutRaw ϱ d lo hi Z' q₀ a = TcutRaw ϱ d lo hi Z' q a := fun Z' a => by
      unfold TcutRaw
      refine integral_congr_ae (Eventually.of_forall fun x' => ?_)
      refine setIntegral_congr_fun (cylE_measurableSet lo hi) fun y' hy' => ?_
      congr 1; dsimp only [q₀]; exact indicator_of_mem (show (x', y') ∈ (univ : Set ℝ) ×ˢ cylE lo hi from ⟨trivial, hy'⟩) q
    have hmk_eq : ∀ n, multilinKern ϱ d lo hi (t := n + 1) (fun _ => Z) q₀ =
        multilinKern ϱ d lo hi (t := n + 1) (fun _ => Z) q := fun n => by
      ext a; unfold multilinKern
      refine setIntegral_congr_fun (MeasurableSet.univ.prod measurableSet_Icc) fun z _ => ?_
      congr 1; dsimp only [q₀]; rw [Set.indicator_indicator, Set.inter_self]
    filter_upwards [hae_cyl] with a ha
    have hhd := hasDerivAt_TcutRaw_sub_zero_eq_tsum ϱ hlo hlt hd hδ0 (hδ.trans hε_le)
      (hZ.1.of_le (by exact_mod_cast (show 2 ≤ m + 2 by omega)))
      (fun l hl => hZ.2.1 l (by omega)) hMq (hq₀_cd.of_le (by simp)) hq₀_dxy_bd ha.2
    have h1 : (fun x => TcutRaw ϱ d lo hi Z q (x, a.2)) = fun x => TcutRaw ϱ d lo hi Z q₀ (x, a.2) :=
      funext fun x => (hTcut_eq _ _).symm
    have h2 : (fun x => TcutRaw ϱ d lo hi (fun _ => 0) q (x, a.2)) = fun x => TcutRaw ϱ d lo hi (fun _ => 0) q₀ (x, a.2) :=
      funext fun x => (hTcut_eq _ _).symm
    have hmk_eq' : ∀ n, deriv (fun x => multilinKern ϱ d lo hi (t := n + 1) (fun _ => Z) q₀ (x, a.2)) a.1 =
        deriv (fun x => multilinKern ϱ d lo hi (t := n + 1) (fun _ => Z) q (x, a.2)) a.1 := fun n => by rw [hmk_eq n]
    rw [h1, h2, hhd.2.2.deriv, hhd.2.1.deriv]
    dsimp only [fn]
    have hsum_eq : (∑' n : ℕ, (2 * π)⁻¹ * deriv (fun x => multilinKern ϱ d lo hi (t := n + 1) (fun _ => Z) q₀ (x, a.2)) a.1) =
        ∑' n : ℕ, (2 * π)⁻¹ * deriv (fun x => multilinKern ϱ d lo hi (t := n + 1) (fun _ => Z) q (x, a.2)) a.1 :=
      tsum_congr fun n => congrArg ((2 * π)⁻¹ * ·) (hmk_eq' n)
    rw [hsum_eq]; ring
  exact HmCylJ_congr_ae hae_eq htsum_hm

/-! ### Section 3: Bare-`L²` Pointwise Identification of `∂_x T_Z q` and Density Transfer (`some d`) -/

/-- Elementary 1D `(-2/3)`-power integral over any symmetric interval `Icc (-R) R`. -/
private lemma integral_abs_rpow_neg_two_thirds_Icc {R : ℝ} (hR : 0 < R) :
    IntegrableOn (fun t : ℝ => |t| ^ (-(2 / 3 : ℝ))) (Icc (-R) R) volume ∧
    ∫ t in Icc (-R) R, |t| ^ (-(2 / 3 : ℝ)) ≤ 6 * R ^ (1 / 3 : ℝ) := by
  have hr_gt : (-1 : ℝ) < -(2 / 3 : ℝ) := by norm_num
  have hint_pos : IntervalIntegrable (fun t : ℝ => t ^ (-(2 / 3 : ℝ))) volume 0 R :=
    intervalIntegral.intervalIntegrable_rpow' hr_gt
  have hval_pos : ∫ t in (0 : ℝ)..R, t ^ (-(2 / 3 : ℝ)) = 3 * R ^ (1 / 3 : ℝ) := by
    rw [integral_rpow (Or.inl hr_gt)]
    have h1 : (-(2 / 3 : ℝ) + 1) = (1 / 3 : ℝ) := by norm_num
    rw [h1, Real.zero_rpow (by norm_num)]
    ring
  have hpos_int : IntegrableOn (fun t : ℝ => |t| ^ (-(2 / 3 : ℝ))) (Ioc 0 R) volume := by
    have h1 : IntegrableOn (fun t : ℝ => t ^ (-(2 / 3 : ℝ))) (Ioc 0 R) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le).1 hint_pos
    exact h1.congr_fun (fun t ht => by rw [abs_of_pos ht.1]) measurableSet_Ioc
  have hneg_int : IntegrableOn (fun t : ℝ => |t| ^ (-(2 / 3 : ℝ))) (Ioc (-R) 0) volume := by
    have hcomp := (Measure.measurePreserving_neg volume).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).isClosedEmbedding.measurableEmbedding (s := Ico 0 R) (f := fun t : ℝ => |t| ^ (-(2 / 3 : ℝ)))
    have hpre : Neg.neg ⁻¹' Ico (0 : ℝ) R = Ioc (-R) 0 := by
      ext t; simp only [mem_preimage, mem_Ico, mem_Ioc]; constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
    rw [hpre] at hcomp
    have h1 : IntegrableOn (fun t : ℝ => |(-t)| ^ (-(2 / 3 : ℝ))) (Ioc (-R) 0) volume :=
      hcomp.2 (hpos_int.congr_set_ae Ico_ae_eq_Ioc)
    exact h1.congr_fun (fun t _ => by dsimp only; rw [abs_neg]) measurableSet_Ioc
  have hIoc_int : IntegrableOn (fun t : ℝ => |t| ^ (-(2 / 3 : ℝ))) (Ioc (-R) R) volume := by
    have hunion : Ioc (-R) R = Ioc (-R) 0 ∪ Ioc 0 R := (Ioc_union_Ioc_eq_Ioc (by linarith) hR.le).symm
    rw [hunion]; exact hneg_int.union hpos_int
  refine ⟨hIoc_int.congr_set_ae Ioc_ae_eq_Icc.symm, ?_⟩
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc]
  have hunion : Ioc (-R) R = Ioc (-R) 0 ∪ Ioc 0 R := (Ioc_union_Ioc_eq_Ioc (by linarith) hR.le).symm
  have hdisj : Disjoint (Ioc (-R) 0) (Ioc 0 R) := Set.disjoint_iff.2 fun t ⟨h1, h2⟩ => by linarith [h1.2, h2.1]
  rw [hunion, MeasureTheory.setIntegral_union hdisj measurableSet_Ioc hneg_int hpos_int]
  have hpos_val : ∫ t in Ioc 0 R, |t| ^ (-(2 / 3 : ℝ)) = 3 * R ^ (1 / 3 : ℝ) := by
    rw [setIntegral_congr_fun measurableSet_Ioc (fun t ht => by rw [abs_of_pos ht.1]),
      ← intervalIntegral.integral_of_le hR.le, hval_pos]
  have hneg_val : ∫ t in Ioc (-R) 0, |t| ^ (-(2 / 3 : ℝ)) = 3 * R ^ (1 / 3 : ℝ) := by
    have h1 := (Measure.measurePreserving_neg volume).setIntegral_preimage_emb
      (Homeomorph.neg ℝ).isClosedEmbedding.measurableEmbedding (fun t : ℝ => |t| ^ (-(2 / 3 : ℝ))) (Ico 0 R)
    have hpre : Neg.neg ⁻¹' Ico (0 : ℝ) R = Ioc (-R) 0 := by
      ext t; simp only [mem_preimage, mem_Ico, mem_Ioc]; constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
    rw [hpre] at h1
    have h2 : ∫ t in Ioc (-R) 0, |(-t)| ^ (-(2 / 3 : ℝ)) = ∫ t in Ioc (-R) 0, |t| ^ (-(2 / 3 : ℝ)) :=
      setIntegral_congr_fun measurableSet_Ioc fun t _ => by rw [abs_neg]
    rw [← h2, h1, setIntegral_congr_set Ico_ae_eq_Ioc, hpos_val]
  linarith

/-- Shifted `(-2/3)`-power integral over `cylE lo hi` or any interval `Icc (x - d) (x + d)`. -/
private lemma integral_sub_rpow_neg_two_thirds_le {a c R : ℝ} (hR : 0 < R) (S : Set ℝ)
    (_hS : MeasurableSet S) (hsub : S ⊆ Icc (c - R) (c + R)) :
    IntegrableOn (fun t : ℝ => |c - t| ^ (-(2 / 3 : ℝ))) S volume ∧
    ∫ t in S, |c - t| ^ (-(2 / 3 : ℝ)) ≤ 6 * R ^ (1 / 3 : ℝ) := by
  have _ := a
  obtain ⟨hI_int, hI_le⟩ := integral_abs_rpow_neg_two_thirds_Icc hR
  have hmp : MeasurePreserving (fun t : ℝ => c - t) volume volume := Measure.measurePreserving_sub_left volume c
  have hpre : (fun t : ℝ => c - t) ⁻¹' Icc (-R) R = Icc (c - R) (c + R) := by
    ext t; simp only [mem_preimage, mem_Icc]; constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  have hcomp_int : IntegrableOn (fun t : ℝ => |c - t| ^ (-(2 / 3 : ℝ))) (Icc (c - R) (c + R)) volume := by
    rw [← hpre]
    exact (hmp.integrableOn_comp_preimage (Homeomorph.subLeft c).isClosedEmbedding.measurableEmbedding).2 hI_int
  have hcomp_val : ∫ t in Icc (c - R) (c + R), |c - t| ^ (-(2 / 3 : ℝ)) = ∫ s in Icc (-R) R, |s| ^ (-(2 / 3 : ℝ)) := by
    rw [← hpre]
    exact hmp.setIntegral_preimage_emb (Homeomorph.subLeft c).isClosedEmbedding.measurableEmbedding
      (fun s : ℝ => |s| ^ (-(2 / 3 : ℝ))) (Icc (-R) R)
  refine ⟨hcomp_int.mono_set hsub, ?_⟩
  calc ∫ t in S, |c - t| ^ (-(2 / 3 : ℝ))
      ≤ ∫ t in Icc (c - R) (c + R), |c - t| ^ (-(2 / 3 : ℝ)) :=
        setIntegral_mono_set hcomp_int (Eventually.of_forall fun _ => Real.rpow_nonneg (abs_nonneg _) _)
          (Eventually.of_forall fun t ht => hsub ht)
    _ = ∫ s in Icc (-R) R, |s| ^ (-(2 / 3 : ℝ)) := hcomp_val
    _ ≤ 6 * R ^ (1 / 3 : ℝ) := hI_le

/-- Pure 6th-power algebraic splitting: `1 / √(u² + v²) ≤ |u|^{-1/3} * |v|^{-2/3}` for `u ≠ 0, v ≠ 0`. -/
private lemma inv_rad_le_rpow_split {u v : ℝ} (hu : u ≠ 0) (hv : v ≠ 0) :
    (rad (u, v))⁻¹ ≤ |u| ^ (-(1 / 3 : ℝ)) * |v| ^ (-(2 / 3 : ℝ)) := by
  have hu_pos : 0 < |u| := abs_pos.2 hu
  have hv_pos : 0 < |v| := abs_pos.2 hv
  have hrad_pos : 0 < rad (u, v) := rad_pos (fun h => hu (congrArg Prod.fst h))
  have hpow6 : (|u| ^ (1 / 3 : ℝ) * |v| ^ (2 / 3 : ℝ)) ^ 6 ≤ rad (u, v) ^ 6 := by
    have hp1 : (|u| ^ (1 / 3 : ℝ)) ^ 6 = u ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hu_pos.le]; norm_num
    have hp2 : (|v| ^ (2 / 3 : ℝ)) ^ 6 = v ^ 4 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hv_pos.le]; norm_num
      rw [show |v| ^ 4 = (|v| ^ 2) ^ 2 by ring, sq_abs]; ring
    have h3 : rad (u, v) ^ 6 = (u ^ 2 + v ^ 2) ^ 3 := by
      have hsq : rad (u, v) ^ 2 = u ^ 2 + v ^ 2 := Real.sq_sqrt (by positivity)
      calc rad (u, v) ^ 6 = (rad (u, v) ^ 2) ^ 3 := by ring
        _ = (u ^ 2 + v ^ 2) ^ 3 := by rw [hsq]
    rw [mul_pow, hp1, hp2, h3]
    nlinarith [sq_nonneg u, sq_nonneg v, sq_nonneg (u ^ 2), sq_nonneg (v ^ 2)]
  have hle : |u| ^ (1 / 3 : ℝ) * |v| ^ (2 / 3 : ℝ) ≤ rad (u, v) := by
    exact le_of_pow_le_pow_left₀ (by norm_num : 6 ≠ 0) (rad_nonneg (u, v)) hpow6
  rw [Real.rpow_neg hu_pos.le, Real.rpow_neg hv_pos.le, ← mul_inv]
  exact inv_anti₀ (mul_pos (Real.rpow_pos_of_pos hu_pos _) (Real.rpow_pos_of_pos hv_pos _)) hle

private lemma integrableOn_finset_biUnion_aux {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    [DecidableEq ι] (s : Finset ι) {A : ι → Set α} {f : α → ℝ}
    (hf : ∀ i ∈ s, IntegrableOn f (A i) μ) :
    IntegrableOn f (⋃ i ∈ s, A i) μ := by
  induction s using Finset.induction_on with
  | empty => simp [integrableOn_empty]
  | insert a s ha ih =>
    have hun : (⋃ i ∈ insert a s, A i) = A a ∪ ⋃ i ∈ s, A i := by
      ext x; simp [Finset.mem_insert]
    rw [hun]
    exact (hf a (Finset.mem_insert_self a s)).union (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma setIntegral_finset_biUnion_le_aux {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    [DecidableEq ι] (s : Finset ι) {A : ι → Set α} {f : α → ℝ}
    (hAm : ∀ i ∈ s, MeasurableSet (A i))
    (hf : ∀ i ∈ s, IntegrableOn f (A i) μ)
    (hnn : ∀ x, 0 ≤ f x) :
    ∫ x in ⋃ i ∈ s, A i, f x ∂μ ≤ ∑ i ∈ s, ∫ x in A i, f x ∂μ := by
  have hint_u := integrableOn_finset_biUnion_aux s hf
  have hAm_u : MeasurableSet (⋃ i ∈ s, A i) := Finset.measurableSet_biUnion s hAm
  rw [← MeasureTheory.integral_indicator hAm_u]
  have hsum_int : ∀ i ∈ s, Integrable (Set.indicator (A i) f) μ := fun i hi =>
    (integrable_indicator_iff (hAm i hi)).2 (hf i hi)
  have hsum_eq : ∑ i ∈ s, ∫ x in A i, f x ∂μ = ∫ x, ∑ i ∈ s, Set.indicator (A i) f x ∂μ := by
    rw [MeasureTheory.integral_finsetSum s hsum_int]
    exact Finset.sum_congr rfl fun i hi => (MeasureTheory.integral_indicator (hAm i hi)).symm
  rw [hsum_eq]
  refine integral_mono ((integrable_indicator_iff hAm_u).2 hint_u)
    (integrable_finset_sum_aux s hsum_int) fun x => ?_
  by_cases hx : x ∈ ⋃ i ∈ s, A i
  · rw [indicator_of_mem hx]
    rcases mem_iUnion₂.1 hx with ⟨i, hi, hxi⟩
    calc f x = Set.indicator (A i) f x := (indicator_of_mem hxi f).symm
      _ ≤ ∑ j ∈ s, Set.indicator (A j) f x :=
          Finset.single_le_sum (f := fun j => Set.indicator (A j) f x)
            (fun j _ => Set.indicator_nonneg (fun _ _ => hnn x) x) hi
  · rw [indicator_of_notMem hx]
    exact Finset.sum_nonneg fun j _ => Set.indicator_nonneg (fun _ _ => hnn x) x

/-- Helper for `ae_TcutRaw_L2_unif_x`: builds a `P`-periodic measurable representative `u_rep`
agreeing with `u` a.e. on `ℝ × cylE lo hi`, and proves the Tonelli `L¹` bound for
`W_u(y) := ∫_{Ioc 0 P ×ˢ E} u(p)² |y - p.2|^{-2/3} dp`. -/
private lemma W_u_tonelli_bound {P lo hi : ℝ} (hP : 0 < P) (hlo : 0 < lo) (hlt : lo < hi)
    {u : ℝ × ℝ → ℝ} (hu_per : ∀ x y, u (x + P, y) = u (x, y))
    (hu_mem : MemLp u 2 (cylμ P lo hi)) :
    let E : Set ℝ := cylE lo hi
    let W_u : ℝ → ℝ := fun y => ∫ p in Ioc 0 P ×ˢ E, u p ^ 2 * |y - p.2| ^ (-(2 / 3 : ℝ))
    ∃ u_rep : ℝ × ℝ → ℝ,
      Measurable u_rep ∧
      (∀ (m : ℤ) (p : ℝ × ℝ), u_rep (p.1 + m * P, p.2) = u_rep p) ∧
      (∀ᵐ p ∂(volume.restrict (Ioc 0 P ×ˢ E)), u p = u_rep p) ∧
      (∀ᵐ p ∂(volume.restrict ((univ : Set ℝ) ×ˢ E)), u p = u_rep p) ∧
      IntegrableOn W_u E volume ∧
      (∀ y, 0 ≤ W_u y) ∧
      (∫ y in E, W_u y ≤ 6 * (2 * hi) ^ (1 / 3 : ℝ) * ∫ p, u p ^ 2 ∂(cylμ P lo hi)) ∧
      ∀ᵐ y ∂(volume.restrict E),
        IntegrableOn (fun p => u_rep p ^ 2 * |y - p.2| ^ (-(2 / 3 : ℝ))) (Ioc 0 P ×ˢ E) volume ∧
        ∫ p in Ioc 0 P ×ˢ E, u_rep p ^ 2 * |y - p.2| ^ (-(2 / 3 : ℝ)) = W_u y := by
  have hhi_pos : 0 < hi := hlo.trans hlt
  let E : Set ℝ := cylE lo hi
  have hE_meas : MeasurableSet E := cylE_measurableSet lo hi
  let μ := cylμ P lo hi
  have hu_sq : Integrable (fun p => u p ^ 2) μ := (memLp_two_iff_integrable_sq hu_mem.aestronglyMeasurable).1 hu_mem
  let u_raw : ℝ × ℝ → ℝ := hu_mem.aestronglyMeasurable.mk u
  have hu_raw_m : Measurable u_raw := hu_mem.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hu_ae_cyl : u =ᵐ[μ] u_raw := hu_mem.aestronglyMeasurable.ae_eq_mk
  let u_rep : ℝ × ℝ → ℝ := fun p => u_raw (toIocMod hP 0 p.1, p.2)
  have hu_rep_m : Measurable u_rep :=
    hu_raw_m.comp ((measurable_toIocMod_zero_aux hP).comp measurable_fst |>.prodMk measurable_snd)
  have hu_rep_per : ∀ x y : ℝ, u_rep (x + P, y) = u_rep (x, y) := fun x y => by
    dsimp only [u_rep]; rw [toIocMod_add_right]
  have hu_per_int : ∀ (m : ℤ) (p : ℝ × ℝ), u (p.1 + m * P, p.2) = u p := by
    intro m
    induction m using Int.induction_on with
    | zero => intro p; simp
    | succ k ih =>
      intro p
      have h1 : p.1 + ((k : ℤ) + 1 : ℤ) * P = (p.1 + (k : ℤ) * P) + P := by push_cast; ring
      rw [h1, hu_per, ih]
    | pred k ih =>
      intro p
      have h1 : p.1 + ((-(k : ℤ) - 1 : ℤ) : ℝ) * P + P = p.1 + ((-(k : ℤ) : ℤ) : ℝ) * P := by push_cast; ring
      rw [← hu_per _ p.2, h1, ih]
  have hu_rep_per_int : ∀ (m : ℤ) (p : ℝ × ℝ), u_rep (p.1 + m * P, p.2) = u_rep p := by
    intro m
    induction m using Int.induction_on with
    | zero => intro p; simp
    | succ k ih =>
      intro p
      have h1 : p.1 + ((k : ℤ) + 1 : ℤ) * P = (p.1 + (k : ℤ) * P) + P := by push_cast; ring
      rw [h1, hu_rep_per, ih]
    | pred k ih =>
      intro p
      have h1 : p.1 + ((-(k : ℤ) - 1 : ℤ) : ℝ) * P + P = p.1 + ((-(k : ℤ) : ℤ) : ℝ) * P := by push_cast; ring
      rw [← hu_rep_per _ p.2, h1, ih]
  have hu_eq_rep_cyl : ∀ᵐ p ∂(volume.restrict (Ioc 0 P ×ˢ E)), u p = u_rep p := by
    have hcyl : μ = volume.restrict (Ioc 0 P ×ˢ E) := cylμ_eq_restrict P lo hi
    rw [← hcyl]
    filter_upwards [hu_ae_cyl, (by rw [hcyl]; exact ae_restrict_mem (measurableSet_Ioc.prod hE_meas) : ∀ᵐ p ∂μ, p ∈ Ioc 0 P ×ˢ E)] with p hp hmem
    dsimp only [u_rep]
    rw [toIocMod_eq_self hP |>.2 (by simpa only [zero_add] using hmem.1), hp]
  have hu_eq_rep_strip : ∀ᵐ p ∂(volume.restrict ((univ : Set ℝ) ×ˢ E)), u p = u_rep p := by
    have hcov : ((univ : Set ℝ) ×ˢ E) = ⋃ k : ℤ, Ioc (k * P) ((k + 1) * P) ×ˢ E := by
      ext ⟨x, y⟩; simp only [mem_prod, mem_univ, true_and, mem_iUnion, mem_Ioc]
      constructor
      · intro hy
        let k : ℤ := ⌈x / P⌉ - 1
        refine ⟨k, ⟨?_, ?_⟩, hy⟩
        · have h1 := Int.ceil_lt_add_one (x / P)
          have h2 : (k : ℝ) < x / P := by dsimp only [k]; push_cast; linarith
          exact (lt_div_iff₀ hP).1 h2
        · have h1 := Int.le_ceil (x / P)
          have h2 : x / P ≤ ((k : ℝ) + 1) := by dsimp only [k]; push_cast; linarith
          exact (div_le_iff₀ hP).1 h2
      · rintro ⟨_, _, hy⟩; exact hy
    rw [hcov, ae_restrict_iUnion_iff]
    intro k
    have hmp : MeasurePreserving (Homeomorph.addRight (k * P, (0 : ℝ))) volume volume :=
      measurePreserving_add_right volume (k * P, (0 : ℝ))
    have hnull : volume {p ∈ Ioc (k * P) ((k + 1) * P) ×ˢ E | u p ≠ u_rep p} = 0 := by
      have h1 : (Homeomorph.addRight (k * P, (0 : ℝ))) ⁻¹' {p ∈ Ioc (k * P) ((k + 1) * P) ×ˢ E | u p ≠ u_rep p} =
          {p ∈ Ioc 0 P ×ˢ E | u p ≠ u_rep p} := by
        ext p; simp only [mem_preimage, mem_ofPred_eq, mem_prod, mem_Ioc]
        have heq_p : (Homeomorph.addRight (k * P, (0 : ℝ))) p = (p.1 + k * P, p.2) := by
          change p + (k * P, (0 : ℝ)) = (p.1 + k * P, p.2); ext <;> simp
        rw [heq_p, hu_per_int k p, hu_rep_per_int k p]
        constructor <;> rintro ⟨⟨⟨h1, h2⟩, hy⟩, hne⟩ <;> exact ⟨⟨⟨by linarith, by linarith⟩, hy⟩, hne⟩
      have h0 : volume {p ∈ Ioc 0 P ×ˢ E | u p ≠ u_rep p} = 0 := by
        have hthis := ae_restrict_iff' (measurableSet_Ioc.prod hE_meas) |>.1 hu_eq_rep_cyl
        rw [ae_iff] at hthis
        have hset : {p : ℝ × ℝ | ¬(p ∈ Ioc 0 P ×ˢ E → u p = u_rep p)} = {p ∈ Ioc 0 P ×ˢ E | u p ≠ u_rep p} := by
          ext p; simp only [mem_ofPred_eq, Classical.not_imp]
        rwa [← hset]
      have hpres := hmp.measure_preimage_emb (Homeomorph.addRight (k * P, (0 : ℝ))).isClosedEmbedding.measurableEmbedding
        {p ∈ Ioc (k * P) ((k + 1) * P) ×ˢ E | u p ≠ u_rep p}
      rw [h1, h0] at hpres
      exact hpres.symm
    rw [ae_restrict_iff' (measurableSet_Ioc.prod hE_meas), ae_iff]
    have hset : {p : ℝ × ℝ | ¬(p ∈ Ioc (k * P) ((k + 1) * P) ×ˢ E → u p = u_rep p)} =
        {p ∈ Ioc (k * P) ((k + 1) * P) ×ˢ E | u p ≠ u_rep p} := by
      ext p; simp only [mem_ofPred_eq, Classical.not_imp]
    rwa [hset]
  let Φ : ℝ × (ℝ × ℝ) → ℝ≥0∞ := fun qp => ENNReal.ofReal (u_rep qp.2 ^ 2 * |qp.1 - qp.2.2| ^ (-(2 / 3 : ℝ)))
  have hΦ_m : Measurable Φ := by
    dsimp only [Φ]
    refine ENNReal.measurable_ofReal.comp ((hu_rep_m.comp measurable_snd |>.pow_const 2).mul ?_)
    exact (measurable_fst.sub (measurable_snd.comp measurable_snd)).abs.pow_const _
  have htonelli : ∫⁻ y in E, (∫⁻ p in Ioc 0 P ×ˢ E, Φ (y, p)) ≤
      ENNReal.ofReal (6 * (2 * hi) ^ (1 / 3 : ℝ) * ∫ p, u p ^ 2 ∂μ) := by
    rw [lintegral_lintegral_swap hΦ_m.aemeasurable]
    have hinner : ∀ p ∈ Ioc 0 P ×ˢ E, (∫⁻ y in E, Φ (y, p)) ≤
        ENNReal.ofReal (u_rep p ^ 2) * ENNReal.ofReal (6 * (2 * hi) ^ (1 / 3 : ℝ)) := fun p hp => by
      have hmul : (fun y : ℝ => Φ (y, p)) = fun y => ENNReal.ofReal (u_rep p ^ 2) * ENNReal.ofReal (|y - p.2| ^ (-(2 / 3 : ℝ))) :=
        funext fun y => by dsimp only [Φ]; rw [ENNReal.ofReal_mul (sq_nonneg _)]
      have hm_y : Measurable (fun y : ℝ => ENNReal.ofReal (|y - p.2| ^ (-(2 / 3 : ℝ)))) :=
        ENNReal.measurable_ofReal.comp ((measurable_id.sub measurable_const).abs.pow_const _)
      rw [hmul, lintegral_const_mul _ hm_y]
      gcongr
      have hp_abs : |p.2| ≤ hi := by
        rcases hp.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact abs_le.2 ⟨by linarith, by linarith⟩
      have hsub : E ⊆ Icc (p.2 - 2 * hi) (p.2 + 2 * hi) := fun y hy => by
        have hy_abs : |y| ≤ hi := by rcases hy with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact abs_le.2 ⟨by linarith, by linarith⟩
        exact ⟨by linarith [abs_le.1 hp_abs, abs_le.1 hy_abs], by linarith [abs_le.1 hp_abs, abs_le.1 hy_abs]⟩
      obtain ⟨hint_y, hle_y⟩ := integral_sub_rpow_neg_two_thirds_le (a := 0) (c := p.2) (by positivity : 0 < 2 * hi) E hE_meas hsub
      simp_rw [abs_sub_comm _ p.2]
      rw [← ofReal_integral_eq_lintegral_ofReal hint_y (Eventually.of_forall fun _ => Real.rpow_nonneg (abs_nonneg _) _)]
      exact ENNReal.ofReal_le_ofReal hle_y
    calc ∫⁻ p in Ioc 0 P ×ˢ E, ∫⁻ y in E, Φ (y, p)
        ≤ ∫⁻ p in Ioc 0 P ×ˢ E, ENNReal.ofReal (u_rep p ^ 2) * ENNReal.ofReal (6 * (2 * hi) ^ (1 / 3 : ℝ)) :=
          setLIntegral_mono' (measurableSet_Ioc.prod hE_meas) hinner
      _ = (∫⁻ p in Ioc 0 P ×ˢ E, ENNReal.ofReal (u_rep p ^ 2)) * ENNReal.ofReal (6 * (2 * hi) ^ (1 / 3 : ℝ)) :=
          lintegral_mul_const _ (ENNReal.measurable_ofReal.comp (hu_rep_m.pow_const 2))
      _ = ENNReal.ofReal (∫ p, u p ^ 2 ∂μ) * ENNReal.ofReal (6 * (2 * hi) ^ (1 / 3 : ℝ)) := by
          congr 1
          rw [← cylμ_eq_restrict]
          have heq : (fun p => ENNReal.ofReal (u_rep p ^ 2)) =ᵐ[μ] fun p => ENNReal.ofReal (u p ^ 2) := by
            dsimp only [μ]; rw [cylμ_eq_restrict]
            exact hu_eq_rep_cyl.mono fun p hp => by dsimp only; rw [hp]
          rw [lintegral_congr_ae heq, ← ofReal_integral_eq_lintegral_ofReal hu_sq (Eventually.of_forall fun _ => sq_nonneg _)]
      _ = ENNReal.ofReal (6 * (2 * hi) ^ (1 / 3 : ℝ) * ∫ p, u p ^ 2 ∂μ) := by
          rw [← ENNReal.ofReal_mul (integral_nonneg fun _ => sq_nonneg _), mul_comm]
  let W_u : ℝ → ℝ := fun y => ∫ p in Ioc 0 P ×ˢ E, u p ^ 2 * |y - p.2| ^ (-(2 / 3 : ℝ))
  let W_rep : ℝ → ℝ := fun y => ∫ p in Ioc 0 P ×ˢ E, u_rep p ^ 2 * |y - p.2| ^ (-(2 / 3 : ℝ))
  have hW_eq : ∀ y : ℝ, W_u y = W_rep y := fun y =>
    integral_congr_ae (hu_eq_rep_cyl.mono fun p hp => by dsimp only; rw [hp])
  have hW_nn : ∀ y : ℝ, 0 ≤ W_u y := fun y =>
    integral_nonneg fun p => mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (abs_nonneg _) _)
  have hae_fin_y : ∀ᵐ y ∂(volume.restrict E), (∫⁻ p in Ioc 0 P ×ˢ E, Φ (y, p)) < ⊤ :=
    ae_lt_top (Measurable.lintegral_prod_right' hΦ_m) (lt_of_le_of_lt htonelli ENNReal.ofReal_lt_top).ne
  have hW_rep_m : Measurable W_rep :=
    ((hu_rep_m.comp measurable_snd |>.pow_const 2).mul
      ((measurable_fst.sub (measurable_snd.comp measurable_snd)).abs.pow_const _)).stronglyMeasurable.integral_prod_right.measurable
  have hW_int : IntegrableOn W_u E volume := by
    refine ⟨(hW_rep_m.aestronglyMeasurable.congr (Eventually.of_forall fun y => (hW_eq y).symm)).restrict, ?_⟩
    rw [HasFiniteIntegral]
    calc ∫⁻ y in E, ‖W_u y‖ₑ
        = ∫⁻ y in E, ENNReal.ofReal (W_rep y) := lintegral_congr fun y => by
            rw [hW_eq y, Real.eNorm_eq_ofReal_abs, abs_of_nonneg (by rw [← hW_eq y]; exact hW_nn y)]
      _ ≤ ∫⁻ y in E, ∫⁻ p in Ioc 0 P ×ˢ E, Φ (y, p) := by
            refine lintegral_mono_ae ?_
            filter_upwards [hae_fin_y] with y hy
            have hint_y : IntegrableOn (fun p => u_rep p ^ 2 * |y - p.2| ^ (-(2 / 3 : ℝ))) (Ioc 0 P ×ˢ E) volume := by
              refine ⟨((hu_rep_m.pow_const 2).mul ((measurable_const.sub measurable_snd).abs.pow_const _)).aestronglyMeasurable.restrict, ?_⟩
              rw [HasFiniteIntegral]
              have hrew : ∀ p, ‖u_rep p ^ 2 * |y - p.2| ^ (-(2 / 3 : ℝ))‖ₑ = Φ (y, p) := fun p => by
                dsimp only [Φ]; rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (abs_nonneg _) _))]
              simp_rw [hrew]; exact hy
            rw [ofReal_integral_eq_lintegral_ofReal hint_y (Eventually.of_forall fun _ => mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (abs_nonneg _) _))]
      _ ≤ ENNReal.ofReal (6 * (2 * hi) ^ (1 / 3 : ℝ) * ∫ p, u p ^ 2 ∂μ) := htonelli
      _ < ⊤ := ENNReal.ofReal_lt_top
  have hW_le : ∫ y in E, W_u y ≤ 6 * (2 * hi) ^ (1 / 3 : ℝ) * ∫ p, u p ^ 2 ∂μ := by
    rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity) (integral_nonneg fun _ => sq_nonneg _)),
      ofReal_integral_eq_lintegral_ofReal hW_int (Eventually.of_forall hW_nn)]
    refine (lintegral_mono_ae ?_).trans htonelli
    filter_upwards [hae_fin_y] with y hy
    rw [hW_eq y]
    have hint_y : IntegrableOn (fun p => u_rep p ^ 2 * |y - p.2| ^ (-(2 / 3 : ℝ))) (Ioc 0 P ×ˢ E) volume := by
      refine ⟨((hu_rep_m.pow_const 2).mul ((measurable_const.sub measurable_snd).abs.pow_const _)).aestronglyMeasurable.restrict, ?_⟩
      rw [HasFiniteIntegral]
      have hrew : ∀ p, ‖u_rep p ^ 2 * |y - p.2| ^ (-(2 / 3 : ℝ))‖ₑ = Φ (y, p) := fun p => by
        dsimp only [Φ]; rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (abs_nonneg _) _))]
      simp_rw [hrew]; exact hy
    rw [ofReal_integral_eq_lintegral_ofReal hint_y (Eventually.of_forall fun _ => mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (abs_nonneg _) _))]
  refine ⟨u_rep, hu_rep_m, hu_rep_per_int, hu_eq_rep_cyl, hu_eq_rep_strip, hW_int, hW_nn, hW_le, ?_⟩
  filter_upwards [hae_fin_y] with y hy_fin
  refine ⟨?_, (hW_eq y).symm⟩
  refine ⟨((hu_rep_m.pow_const 2).mul ((measurable_const.sub measurable_snd).abs.pow_const _)).aestronglyMeasurable.restrict, ?_⟩
  rw [HasFiniteIntegral]
  have hrew : ∀ p, ‖u_rep p ^ 2 * |y - p.2| ^ (-(2 / 3 : ℝ))‖ₑ = Φ (y, p) := fun p => by
    dsimp only [Φ]; rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (abs_nonneg _) _))]
  simp_rw [hrew]; exact hy_fin

set_option maxHeartbeats 400000 in
/-- **Tonelli + Cauchy–Schwarz uniform-in-`x` bound for `TcutRaw` on bare `L²(cylμ)`:**
for any `P`-periodic `u ∈ L²(cylμ P lo hi)`, for a.e. `y ∈ cylE lo hi`, `TcutRaw d Z u (x, y)` is
defined as an honest `L¹` integral for ALL `x ∈ ℝ` and bounded uniformly in `x` by `C(P, hi, d) * √(W_u y)`
where `∫_E W_u(y) dy ≤ 6 * (2 * hi)^{1/3} * ∫ u² ∂μ`! -/
private lemma ae_TcutRaw_L2_unif_x (ϱ : GevreyBump) {P lo hi d : ℝ}
    (hP : 0 < P) (hlo : 0 < lo) (hlt : lo < hi) (hd : 4 * (hi + 1) ≤ d)
    {Z : ℝ × ℝ → ℝ} (hZ_cont : Continuous Z)
    (hZ_val : ∀ p, |Z p| ≤ 1 / 4)
    (hZ_lip : ∀ p z, |Z p - Z (p - z)| ≤ (1 / 2) * rad z) :
    ∃ C_u : ℝ, 0 < C_u ∧
      ∀ {u : ℝ × ℝ → ℝ}, (∀ x y, u (x + P, y) = u (x, y)) → MemLp u 2 (cylμ P lo hi) →
        let W_u : ℝ → ℝ := fun y => ∫ p in Ioc 0 P ×ˢ cylE lo hi, u p ^ 2 * |y - p.2| ^ (-(2 / 3 : ℝ))
        IntegrableOn W_u (cylE lo hi) volume ∧
        (∀ y, 0 ≤ W_u y) ∧
        (∫ y in cylE lo hi, W_u y ≤ 6 * (2 * hi) ^ (1 / 3 : ℝ) * ∫ p, u p ^ 2 ∂(cylμ P lo hi)) ∧
        ∀ᵐ y ∂(volume.restrict (cylE lo hi)),
          ∀ x : ℝ,
            Integrable (fun p : ℝ × ℝ =>
              Gcut ϱ d (x - p.1, y - p.2 + Z (x, y) - Z p) * Set.indicator ((univ : Set ℝ) ×ˢ cylE lo hi) u p) volume ∧
            TcutRaw ϱ d lo hi Z u (x, y) =
              ∫ p : ℝ × ℝ, Gcut ϱ d (x - p.1, y - p.2 + Z (x, y) - Z p) *
                Set.indicator ((univ : Set ℝ) ×ˢ cylE lo hi) u p ∧
            |TcutRaw ϱ d lo hi Z u (x, y)| ≤ C_u * √(W_u y) := by
  have hhi_pos : 0 < hi := hlo.trans hlt
  have hd_pos : 0 < d := by linarith
  let E : Set ℝ := cylE lo hi
  have hE_meas : MeasurableSet E := cylE_measurableSet lo hi
  let K_cov : ℕ := Nat.ceil (2 * d / P) + 3
  let C_u : ℝ := (2 * π)⁻¹ * 2 * √(6 * d ^ (1 / 3 : ℝ) * (6 * (2 * hi) ^ (1 / 3 : ℝ))) * √(K_cov : ℝ)
  have hKcov_pos : (0 : ℝ) < (K_cov : ℝ) := by positivity
  refine ⟨C_u, by dsimp only [C_u]; positivity, ?_⟩
  intro u hu_per hu_mem
  obtain ⟨u_rep, hu_rep_m, hu_rep_per_int, _, hu_eq_rep_strip, hW_int, hW_nn, hW_le, hae_rep_y⟩ :=
    W_u_tonelli_bound hP hlo hlt hu_per hu_mem
  let W_u : ℝ → ℝ := fun y => ∫ p in Ioc 0 P ×ˢ E, u p ^ 2 * |y - p.2| ^ (-(2 / 3 : ℝ))
  let W_rep : ℝ → ℝ := fun y => ∫ p in Ioc 0 P ×ˢ E, u_rep p ^ 2 * |y - p.2| ^ (-(2 / 3 : ℝ))
  refine ⟨hW_int, hW_nn, hW_le, ?_⟩
  filter_upwards [hae_rep_y, ae_restrict_mem hE_meas] with y ⟨hrep_int_y, hW_eq_y⟩ hyE
  have hW_eq : W_u y = W_rep y := hW_eq_y.symm
  have hy_abs : |y| ≤ hi := by
    rcases hyE with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact abs_le.2 ⟨by linarith, by linarith⟩
  intro x
  let Gx : ℝ × ℝ → ℝ := fun p => Gcut ϱ d (x - p.1, y - p.2 + Z (x, y) - Z p)
  let Bstrip : Set (ℝ × ℝ) := Icc (x - d) (x + d) ×ˢ E
  have hBstrip_m : MeasurableSet Bstrip := measurableSet_Icc.prod hE_meas
  -- Factor 1: `A(p) := |x - p.1|^{-1/3} * |y - p.2|^{-1/3}` on `Bstrip` has `∫_{Bstrip} A^2 ≤ 36 * d^{1/3} * (2*hi)^{1/3}`!
  have hA1 := integral_sub_rpow_neg_two_thirds_le (a := 0) (c := x) hd_pos (Icc (x - d) (x + d)) measurableSet_Icc subset_rfl
  have hE_sub : E ⊆ Icc (y - 2 * hi) (y + 2 * hi) := fun y' hy' => by
    have hy'_abs : |y'| ≤ hi := by rcases hy' with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact abs_le.2 ⟨by linarith, by linarith⟩
    exact ⟨by linarith [abs_le.1 hy_abs, abs_le.1 hy'_abs], by linarith [abs_le.1 hy_abs, abs_le.1 hy'_abs]⟩
  have hA2 := integral_sub_rpow_neg_two_thirds_le (a := 0) (c := y) (by positivity : 0 < 2 * hi) E hE_meas hE_sub
  have hA_sq_int : IntegrableOn (fun p : ℝ × ℝ => |x - p.1| ^ (-(2 / 3 : ℝ)) * |y - p.2| ^ (-(2 / 3 : ℝ))) Bstrip volume := by
    have hprod := hA1.1.mul_prod hA2.1
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod] at hprod
    exact hprod
  have hA_sq_le : ∫ p in Bstrip, |x - p.1| ^ (-(2 / 3 : ℝ)) * |y - p.2| ^ (-(2 / 3 : ℝ)) ≤
      6 * d ^ (1 / 3 : ℝ) * (6 * (2 * hi) ^ (1 / 3 : ℝ)) := by
    have hprod_eq : ∫ p in Bstrip, |x - p.1| ^ (-(2 / 3 : ℝ)) * |y - p.2| ^ (-(2 / 3 : ℝ)) =
        (∫ s in Icc (x - d) (x + d), |x - s| ^ (-(2 / 3 : ℝ))) * (∫ t in E, |y - t| ^ (-(2 / 3 : ℝ))) := by
      dsimp only [Bstrip]
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
        MeasureTheory.integral_prod_mul (fun s => |x - s| ^ (-(2 / 3 : ℝ))) (fun t => |y - t| ^ (-(2 / 3 : ℝ)))]
    rw [hprod_eq]
    exact mul_le_mul hA1.2 hA2.2 (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _) (by positivity)
  -- Factor 2: `B(p) := |u_rep p| * |y - p.2|^{-1/3}` on `Bstrip` has `∫_{Bstrip} B^2 ≤ K_cov * W_rep y`!
  let k₀ : ℤ := ⌊(x - d) / P⌋ - 1
  have hBstrip_cov : Bstrip ⊆ ⋃ j ∈ Finset.range K_cov, Ioc ((k₀ + j : ℤ) * P) ((k₀ + j + 1 : ℤ) * P) ×ˢ E := by
    intro ⟨s, t⟩ ⟨⟨hs1, hs2⟩, ht⟩
    simp only [mem_iUnion, mem_prod, mem_Ioc, Finset.mem_range]
    let m : ℤ := ⌈s / P⌉ - 1
    have hm1 : (m : ℝ) * P < s := by
      have h1 := Int.ceil_lt_add_one (s / P)
      have h2 : (m : ℝ) < s / P := by dsimp only [m]; push_cast; linarith
      exact (lt_div_iff₀ hP).1 h2
    have hm2 : s ≤ ((m : ℝ) + 1) * P := by
      have h1 := Int.le_ceil (s / P)
      have h2 : s / P ≤ (m : ℝ) + 1 := by dsimp only [m]; push_cast; linarith
      exact (div_le_iff₀ hP).1 h2
    have hk₀_le : k₀ ≤ m := by
      have h1 : (⌊(x - d) / P⌋ : ℝ) ≤ (x - d) / P := Int.floor_le _
      have h2 : (x - d) / P ≤ s / P := div_le_div_of_nonneg_right hs1 hP.le
      have hcl : s / P ≤ (⌈s / P⌉ : ℝ) := Int.le_ceil (s / P)
      have h3 : (k₀ : ℝ) ≤ (m : ℝ) := by dsimp only [k₀, m]; push_cast; linarith
      exact_mod_cast h3
    have hm_lt : m - k₀ < (K_cov : ℤ) := by
      have hfl := Int.lt_floor_add_one ((x - d) / P)
      have hcl := Int.ceil_lt_add_one (s / P)
      have hce := Nat.le_ceil (2 * d / P)
      have h1 : ((m - k₀ : ℤ) : ℝ) < 2 * d / P + 2 := by
        dsimp only [m, k₀]; push_cast
        have hsd : (s - (x - d)) / P ≤ 2 * d / P := div_le_div_of_nonneg_right (by linarith) hP.le
        have : s / P - (x - d) / P = (s - (x - d)) / P := by ring
        linarith
      have h2 : ((m - k₀ : ℤ) : ℝ) < (K_cov : ℝ) := by
        dsimp only [K_cov]; push_cast at h1 ⊢; linarith
      exact_mod_cast h2
    refine ⟨(m - k₀).toNat, ?_, ⟨?_, ?_⟩, ht⟩
    · omega
    · have hkm : k₀ + ((m - k₀).toNat : ℤ) = m := by omega
      push_cast [hkm]; exact hm1
    · have hkm : k₀ + ((m - k₀).toNat : ℤ) = m := by omega
      push_cast [hkm]; exact hm2
  have hshift_int : ∀ j : ℕ,
      IntegrableOn (fun p => u_rep p ^ 2 * |y - p.2| ^ (-(2 / 3 : ℝ)))
        (Ioc ((k₀ + j : ℤ) * P) ((k₀ + j + 1 : ℤ) * P) ×ˢ E) volume ∧
      ∫ p in Ioc ((k₀ + j : ℤ) * P) ((k₀ + j + 1 : ℤ) * P) ×ˢ E, u_rep p ^ 2 * |y - p.2| ^ (-(2 / 3 : ℝ)) = W_rep y := fun j => by
    let k : ℤ := k₀ + j
    have hmp : MeasurePreserving (fun p : ℝ × ℝ => (p.1 + k * P, p.2)) volume volume := by
      have heq : (fun p : ℝ × ℝ => (p.1 + k * P, p.2)) = fun p => p + (k * P, (0 : ℝ)) := by ext p <;> simp
      rw [heq]; exact measurePreserving_add_right volume (k * P, (0 : ℝ))
    have hpre : (fun p : ℝ × ℝ => (p.1 + k * P, p.2)) ⁻¹' (Ioc (k * P) ((k + 1) * P) ×ˢ E) = Ioc 0 P ×ˢ E := by
      ext ⟨s, t⟩; simp only [mem_preimage, mem_prod, mem_Ioc]
      constructor <;> rintro ⟨⟨h1, h2⟩, hy'⟩ <;> exact ⟨⟨by linarith, by linarith⟩, hy'⟩
    have heq_f : (fun p : ℝ × ℝ => (p.1 + k * P, p.2)) = (Homeomorph.addRight (k * P, (0 : ℝ))) := by ext p <;> simp
    have hint1 := (hmp.integrableOn_comp_preimage (by rw [heq_f]; exact (Homeomorph.addRight (k * P, (0 : ℝ))).isClosedEmbedding.measurableEmbedding)
      (s := Ioc (k * P) ((k + 1) * P) ×ˢ E) (f := fun p => u_rep p ^ 2 * |y - p.2| ^ (-(2 / 3 : ℝ)))).1
    have hint2 : IntegrableOn (fun p => u_rep p ^ 2 * |y - p.2| ^ (-(2 / 3 : ℝ))) (Ioc (k * P) ((k + 1) * P) ×ˢ E) volume := by
      apply hint1; rw [hpre]; exact hrep_int_y.congr_fun (fun p _ => by dsimp only [Function.comp_apply]; rw [hu_rep_per_int k p]) (measurableSet_Ioc.prod hE_meas)
    have hval := hmp.setIntegral_preimage_emb (by rw [heq_f]; exact (Homeomorph.addRight (k * P, (0 : ℝ))).isClosedEmbedding.measurableEmbedding)
      (fun p => u_rep p ^ 2 * |y - p.2| ^ (-(2 / 3 : ℝ))) (Ioc (k * P) ((k + 1) * P) ×ˢ E)
    rw [hpre] at hval
    have hval2 : ∫ p in Ioc 0 P ×ˢ E, u_rep (p.1 + k * P, p.2) ^ 2 * |y - p.2| ^ (-(2 / 3 : ℝ)) = W_rep y :=
      setIntegral_congr_fun (measurableSet_Ioc.prod hE_meas) fun p _ => by rw [hu_rep_per_int k p]
    have hcast : ((k₀ + (j : ℤ) + 1 : ℤ) : ℝ) * P = ((k : ℝ) + 1) * P := by dsimp only [k]; push_cast; ring
    rw [hcast]
    exact ⟨hint2, by rw [← hval, hval2]⟩
  have hB_sq_int : IntegrableOn (fun p => u_rep p ^ 2 * |y - p.2| ^ (-(2 / 3 : ℝ))) Bstrip volume := by
    have hunion_int : IntegrableOn (fun p => u_rep p ^ 2 * |y - p.2| ^ (-(2 / 3 : ℝ)))
        (⋃ j ∈ Finset.range K_cov, Ioc ((k₀ + j : ℤ) * P) ((k₀ + j + 1 : ℤ) * P) ×ˢ E) volume :=
      integrableOn_finset_biUnion_aux (Finset.range K_cov) fun j _ => (hshift_int j).1
    exact hunion_int.mono_set hBstrip_cov
  have hB_sq_le : ∫ p in Bstrip, u_rep p ^ 2 * |y - p.2| ^ (-(2 / 3 : ℝ)) ≤ (K_cov : ℝ) * W_u y := by
    rw [hW_eq]
    have hunion_int : IntegrableOn (fun p => u_rep p ^ 2 * |y - p.2| ^ (-(2 / 3 : ℝ)))
        (⋃ j ∈ Finset.range K_cov, Ioc ((k₀ + j : ℤ) * P) ((k₀ + j + 1 : ℤ) * P) ×ˢ E) volume :=
      integrableOn_finset_biUnion_aux (Finset.range K_cov) fun j _ => (hshift_int j).1
    calc ∫ p in Bstrip, u_rep p ^ 2 * |y - p.2| ^ (-(2 / 3 : ℝ))
        ≤ ∫ p in ⋃ j ∈ Finset.range K_cov, Ioc ((k₀ + j : ℤ) * P) ((k₀ + j + 1 : ℤ) * P) ×ˢ E,
            u_rep p ^ 2 * |y - p.2| ^ (-(2 / 3 : ℝ)) :=
          setIntegral_mono_set hunion_int (Eventually.of_forall fun _ => mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (abs_nonneg _) _))
            (Eventually.of_forall fun p hp => hBstrip_cov hp)
      _ ≤ ∑ j ∈ Finset.range K_cov, ∫ p in Ioc ((k₀ + j : ℤ) * P) ((k₀ + j + 1 : ℤ) * P) ×ˢ E,
            u_rep p ^ 2 * |y - p.2| ^ (-(2 / 3 : ℝ)) :=
          setIntegral_finset_biUnion_le_aux (Finset.range K_cov) (fun j _ => measurableSet_Ioc.prod hE_meas)
            (fun j _ => (hshift_int j).1) (fun _ => mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (abs_nonneg _) _))
      _ = ∑ _j ∈ Finset.range K_cov, W_rep y := Finset.sum_congr rfl fun j _ => (hshift_int j).2
      _ = (K_cov : ℝ) * W_rep y := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  -- Pointwise domination of `|Gx p * indicator (univ ×ˢ E) u_rep p|` on `ℝ²` by `(2π)⁻¹ * 2 * (A(p) * B(p))` on `Bstrip`!
  let A_f : ℝ × ℝ → ℝ := fun p => |x - p.1| ^ (-(1 / 3 : ℝ)) * |y - p.2| ^ (-(1 / 3 : ℝ))
  let B_f : ℝ × ℝ → ℝ := fun p => |u_rep p| * |y - p.2| ^ (-(1 / 3 : ℝ))
  have hAB_int : IntegrableOn (fun p => A_f p * B_f p) Bstrip volume := by
    have hdom : IntegrableOn (fun p => (|x - p.1| ^ (-(2 / 3 : ℝ)) * |y - p.2| ^ (-(2 / 3 : ℝ))) +
        (u_rep p ^ 2 * |y - p.2| ^ (-(2 / 3 : ℝ)))) Bstrip volume := hA_sq_int.add hB_sq_int
    have hm : Measurable (fun p => A_f p * B_f p) :=
      (((measurable_const.sub measurable_fst).abs.pow_const _).mul ((measurable_const.sub measurable_snd).abs.pow_const _)).mul
        (hu_rep_m.abs.mul ((measurable_const.sub measurable_snd).abs.pow_const _))
    refine hdom.mono' hm.aestronglyMeasurable.restrict (Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _))
      (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (abs_nonneg _) _)))]
    have hAsq : A_f p ^ 2 = |x - p.1| ^ (-(2 / 3 : ℝ)) * |y - p.2| ^ (-(2 / 3 : ℝ)) := by
      dsimp only [A_f]; rw [mul_pow, ← Real.rpow_natCast (|x - p.1| ^ _), ← Real.rpow_mul (abs_nonneg _),
        ← Real.rpow_natCast (|y - p.2| ^ _), ← Real.rpow_mul (abs_nonneg _)]; norm_num
    have hBsq : B_f p ^ 2 = u_rep p ^ 2 * |y - p.2| ^ (-(2 / 3 : ℝ)) := by
      dsimp only [B_f]; rw [mul_pow, sq_abs, ← Real.rpow_natCast (|y - p.2| ^ _), ← Real.rpow_mul (abs_nonneg _)]; norm_num
    nlinarith [sq_nonneg (A_f p - B_f p), hAsq, hBsq]
  -- Cauchy–Schwarz on `Bstrip`: `∫_{Bstrip} A_f * B_f ≤ √(∫ A_f²) * √(∫ B_f²)`!
  have hAB_cs : ∫ p in Bstrip, A_f p * B_f p ≤
      √(6 * d ^ (1 / 3 : ℝ) * (6 * (2 * hi) ^ (1 / 3 : ℝ))) * √((K_cov : ℝ) * W_u y) := by
    let IA : ℝ := 6 * d ^ (1 / 3 : ℝ) * (6 * (2 * hi) ^ (1 / 3 : ℝ))
    let IB : ℝ := (K_cov : ℝ) * W_u y
    have hIA_pos : 0 < IA := by dsimp only [IA]; positivity
    have hIB_nn : 0 ≤ IB := mul_nonneg hKcov_pos.le (hW_nn y)
    by_cases hIB0 : IB = 0
    · have hB0 : ∫ p in Bstrip, u_rep p ^ 2 * |y - p.2| ^ (-(2 / 3 : ℝ)) = 0 :=
        le_antisymm (hB_sq_le.trans_eq hIB0) (integral_nonneg fun _ => mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (abs_nonneg _) _))
      have hae0 : ∀ᵐ p ∂(volume.restrict Bstrip), u_rep p ^ 2 * |y - p.2| ^ (-(2 / 3 : ℝ)) = 0 :=
        (integral_eq_zero_iff_of_nonneg (fun _ => mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (abs_nonneg _) _)) hB_sq_int).1 hB0
      have haeAB : ∀ᵐ p ∂(volume.restrict Bstrip), A_f p * B_f p = 0 := by
        filter_upwards [hae0] with p hp
        have hBsq : B_f p ^ 2 = u_rep p ^ 2 * |y - p.2| ^ (-(2 / 3 : ℝ)) := by
          dsimp only [B_f]; rw [mul_pow, sq_abs, ← Real.rpow_natCast (|y - p.2| ^ _), ← Real.rpow_mul (abs_nonneg _)]; norm_num
        rw [sq_eq_zero_iff.1 (hBsq.trans hp), mul_zero]
      dsimp only [IB] at hIB0
      rw [integral_congr_ae haeAB, integral_zero, hIB0, Real.sqrt_zero, mul_zero]
    · have hIB_pos : 0 < IB := lt_of_le_of_ne hIB_nn (Ne.symm hIB0)
      let t : ℝ := √(IB / IA)
      have ht_pos : 0 < t := Real.sqrt_pos.2 (div_pos hIB_pos hIA_pos)
      have hpt : ∀ p, A_f p * B_f p ≤ (t / 2) * (|x - p.1| ^ (-(2 / 3 : ℝ)) * |y - p.2| ^ (-(2 / 3 : ℝ))) +
          (2 * t)⁻¹ * (u_rep p ^ 2 * |y - p.2| ^ (-(2 / 3 : ℝ))) := fun p => by
        have hAsq : A_f p ^ 2 = |x - p.1| ^ (-(2 / 3 : ℝ)) * |y - p.2| ^ (-(2 / 3 : ℝ)) := by
          dsimp only [A_f]; rw [mul_pow, ← Real.rpow_natCast (|x - p.1| ^ _), ← Real.rpow_mul (abs_nonneg _),
            ← Real.rpow_natCast (|y - p.2| ^ _), ← Real.rpow_mul (abs_nonneg _)]; norm_num
        have hBsq : B_f p ^ 2 = u_rep p ^ 2 * |y - p.2| ^ (-(2 / 3 : ℝ)) := by
          dsimp only [B_f]; rw [mul_pow, sq_abs, ← Real.rpow_natCast (|y - p.2| ^ _), ← Real.rpow_mul (abs_nonneg _)]; norm_num
        rw [← hAsq, ← hBsq]
        have hsq : 0 ≤ (t * A_f p - B_f p) ^ 2 := sq_nonneg _
        have h1 : 2 * t * (A_f p * B_f p) ≤ t ^ 2 * A_f p ^ 2 + B_f p ^ 2 := by nlinarith
        have h2 := (le_div_iff₀ (show 0 < 2 * t by positivity)).2 (by linarith : (A_f p * B_f p) * (2 * t) ≤ t ^ 2 * A_f p ^ 2 + B_f p ^ 2)
        calc A_f p * B_f p ≤ (t ^ 2 * A_f p ^ 2 + B_f p ^ 2) / (2 * t) := h2
          _ = (t / 2) * A_f p ^ 2 + (2 * t)⁻¹ * B_f p ^ 2 := by field_simp [ht_pos.ne']
      have hle := integral_mono hAB_int ((hA_sq_int.const_mul (t / 2)).add (hB_sq_int.const_mul (2 * t)⁻¹)) hpt
      have hadd_int : ∫ p in Bstrip, ((fun q : ℝ × ℝ => (t / 2) * (|x - q.1| ^ (-(2 / 3 : ℝ)) * |y - q.2| ^ (-(2 / 3 : ℝ)))) +
          fun q : ℝ × ℝ => (2 * t)⁻¹ * (u_rep q ^ 2 * |y - q.2| ^ (-(2 / 3 : ℝ)))) p =
          (t / 2) * (∫ p in Bstrip, |x - p.1| ^ (-(2 / 3 : ℝ)) * |y - p.2| ^ (-(2 / 3 : ℝ))) +
          (2 * t)⁻¹ * (∫ p in Bstrip, u_rep p ^ 2 * |y - p.2| ^ (-(2 / 3 : ℝ))) := by
        simp only [Pi.add_apply]
        rw [MeasureTheory.integral_add (hA_sq_int.const_mul (t / 2)) (hB_sq_int.const_mul (2 * t)⁻¹),
          MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
      rw [hadd_int] at hle
      have ht_sq : t ^ 2 = IB / IA := Real.sq_sqrt (div_nonneg hIB_pos.le hIA_pos.le)
      calc ∫ p in Bstrip, A_f p * B_f p
          ≤ (t / 2) * IA + (2 * t)⁻¹ * IB :=
            hle.trans (add_le_add (mul_le_mul_of_nonneg_left hA_sq_le (by positivity))
              (mul_le_mul_of_nonneg_left hB_sq_le (by positivity)))
        _ = √IA * √IB := by
            have hsrA : √IA ≠ 0 := (Real.sqrt_pos.2 hIA_pos).ne'
            have hsrB : √IB ≠ 0 := (Real.sqrt_pos.2 hIB_pos).ne'
            have h1 : t = √IB / √IA := Real.sqrt_div hIB_pos.le IA
            rw [h1]
            have hsqA : √IA ^ 2 = IA := Real.sq_sqrt hIA_pos.le
            have hsqB : √IB ^ 2 = IB := Real.sq_sqrt hIB_pos.le
            field_simp [hsrA, hsrB]
            nlinarith [hsqA, hsqB]
  -- Now prove integrability of `Gx * indicator (univ ×ˢ E) u` on `ℝ²` and bound its integral!
  have hae_axes : ∀ᵐ p : ℝ × ℝ ∂volume, x - p.1 ≠ 0 ∧ y - p.2 ≠ 0 := by
    have h1 : volume {p : ℝ × ℝ | p.1 = x} = 0 := by
      rw [Measure.volume_eq_prod]
      have hms : MeasurableSet {p : ℝ × ℝ | p.1 = x} := measurableSet_eq_fun measurable_fst measurable_const
      rw [Measure.prod_apply_symm hms]
      have hsec : ∀ t : ℝ, volume ((fun s : ℝ => (s, t)) ⁻¹' {p : ℝ × ℝ | p.1 = x}) = 0 := fun t => by
        have hpre : (fun s : ℝ => (s, t)) ⁻¹' {p : ℝ × ℝ | p.1 = x} = {x} := by ext s; simp
        rw [hpre, measure_singleton]
      simp_rw [hsec]; simp
    have h2 : volume {p : ℝ × ℝ | p.2 = y} = 0 := by
      rw [Measure.volume_eq_prod]
      have hms : MeasurableSet {p : ℝ × ℝ | p.2 = y} := measurableSet_eq_fun measurable_snd measurable_const
      rw [Measure.prod_apply hms]
      have hsec : ∀ s : ℝ, volume (Prod.mk s ⁻¹' {p : ℝ × ℝ | p.2 = y}) = 0 := fun s => by
        have : Prod.mk s ⁻¹' {p : ℝ × ℝ | p.2 = y} = {y} := by ext t; simp
        rw [this, measure_singleton]
      simp_rw [hsec]; simp
    have h0 : volume ({p : ℝ × ℝ | p.1 = x} ∪ {p : ℝ × ℝ | p.2 = y}) = 0 := measure_union_null h1 h2
    refine mem_ae_iff.2 (measure_mono_null (fun p hp => ?_) h0)
    simp only [mem_compl_iff, Set.mem_ofPred_eq, not_and_or, not_not, sub_eq_zero] at hp
    exact hp.imp Eq.symm Eq.symm
  have hGx_m : Measurable Gx := by
    dsimp only [Gx, Gcut]
    refine ((ϱ.smooth.continuous.measurable.comp ((measurable_const.sub measurable_fst).div_const d)).mul
      (ϱ.smooth.continuous.measurable.comp (((measurable_const.sub measurable_snd).add measurable_const |>.sub hZ_cont.measurable).div_const d))).div
      (measurable_const.mul (Real.continuous_sqrt.measurable.comp
        (((measurable_const.sub measurable_fst).pow_const 2).add
          (((measurable_const.sub measurable_snd).add measurable_const |>.sub hZ_cont.measurable).pow_const 2))))
  have hdom_all : Integrable (Set.indicator Bstrip (fun p => (2 * π)⁻¹ * 2 * (A_f p * B_f p))) volume :=
    (integrable_indicator_iff hBstrip_m).2 (hAB_int.const_mul _)
  have hind_ae : (fun p : ℝ × ℝ => Set.indicator ((univ : Set ℝ) ×ˢ E) u p) =ᵐ[volume]
      fun p => Set.indicator ((univ : Set ℝ) ×ˢ E) u_rep p := by
    have h1 := ae_restrict_iff' (MeasurableSet.univ.prod hE_meas) |>.1 hu_eq_rep_strip
    filter_upwards [h1] with p hp
    by_cases hm : p ∈ (univ : Set ℝ) ×ˢ E
    · rw [indicator_of_mem hm, indicator_of_mem hm, hp hm]
    · rw [indicator_of_notMem hm, indicator_of_notMem hm]
  have hpt_dom : ∀ᵐ p : ℝ × ℝ ∂volume,
      ‖Gx p * Set.indicator ((univ : Set ℝ) ×ˢ E) u_rep p‖ ≤
        Set.indicator Bstrip (fun p => (2 * π)⁻¹ * 2 * (A_f p * B_f p)) p := by
    filter_upwards [hae_axes] with p ⟨hxne, hyne⟩
    rw [Real.norm_eq_abs, abs_mul]
    by_cases hpB : p ∈ Bstrip
    · rw [indicator_of_mem hpB, indicator_of_mem (show p ∈ (univ : Set ℝ) ×ˢ E from ⟨trivial, hpB.2⟩)]
      have hp2_abs : |p.2| ≤ hi := by
        rcases hpB.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact abs_le.2 ⟨by linarith only [h1, h2, hlo, hlt], by linarith only [h1, h2, hlo, hlt]⟩
      have hv : |y - p.2| ≤ 2 * hi := (abs_sub _ _).trans (by linarith only [hy_abs, hp2_abs])
      have hΔ : |Z (x, y) - Z p| ≤ 1 / 2 := (abs_sub _ _).trans (by linarith only [hZ_val (x, y), hZ_val p])
      have hGx_eq : Gx p = (2 * π)⁻¹ * ϱ.toFun ((x - p.1) / d) * (1 / √((x - p.1) ^ 2 + (y - p.2 + (Z (x, y) - Z p)) ^ 2)) := by
        dsimp only [Gx]
        have hrew : y - p.2 + Z (x, y) - Z p = (y - p.2) + (Z (x, y) - Z p) := by ring
        rw [hrew, Gcut_eq_no_y_bump ϱ hlo hlt hd hv hΔ]
      have hlip : |Z (x, y) - Z p| ≤ (1 / 2) * rad (x - p.1, y - p.2) := by
        have hsub : (x, y) - (x - p.1, y - p.2) = p := by ext <;> simp
        simpa only [hsub] using hZ_lip (x, y) (x - p.1, y - p.2)
      have hhalf := rad_perturb_ge_half hlip
      have hne0 : (x - p.1, y - p.2) ≠ (0, 0) := fun h => hxne (congrArg Prod.fst h)
      have hrp : 0 < rad (x - p.1, y - p.2) := rad_pos hne0
      have hsq_pos : 0 < √((x - p.1) ^ 2 + (y - p.2 + (Z (x, y) - Z p)) ^ 2) := lt_of_lt_of_le (by positivity) hhalf
      have hinv : 1 / √((x - p.1) ^ 2 + (y - p.2 + (Z (x, y) - Z p)) ^ 2) ≤ 2 * (rad (x - p.1, y - p.2))⁻¹ := by
        rw [one_div, inv_le_iff_one_le_mul₀ hsq_pos]
        calc (1 : ℝ) = 2 * (rad (x - p.1, y - p.2))⁻¹ * ((1 / 2) * rad (x - p.1, y - p.2)) := by field_simp [hrp.ne']
          _ ≤ 2 * (rad (x - p.1, y - p.2))⁻¹ * √((x - p.1) ^ 2 + (y - p.2 + (Z (x, y) - Z p)) ^ 2) :=
              mul_le_mul_of_nonneg_left hhalf (by positivity)
      have hsplit := inv_rad_le_rpow_split hxne hyne
      have hAB_eq : A_f p * B_f p = |x - p.1| ^ (-(1 / 3 : ℝ)) * |y - p.2| ^ (-(2 / 3 : ℝ)) * |u_rep p| := by
        dsimp only [A_f, B_f]
        have hradd : |y - p.2| ^ (-(1 / 3 : ℝ)) * |y - p.2| ^ (-(1 / 3 : ℝ)) = |y - p.2| ^ (-(2 / 3 : ℝ)) := by
          rw [← Real.rpow_add (abs_pos.2 hyne)]; norm_num
        calc |x - p.1| ^ (-(1 / 3 : ℝ)) * |y - p.2| ^ (-(1 / 3 : ℝ)) * (|u_rep p| * |y - p.2| ^ (-(1 / 3 : ℝ)))
            = |x - p.1| ^ (-(1 / 3 : ℝ)) * (|y - p.2| ^ (-(1 / 3 : ℝ)) * |y - p.2| ^ (-(1 / 3 : ℝ))) * |u_rep p| := by ring
          _ = _ := by rw [hradd]
      rw [hGx_eq, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 * π)⁻¹),
        abs_of_nonneg (ϱ.range _).1, abs_of_nonneg (by positivity), hAB_eq]
      have h1 : (2 * π)⁻¹ * ϱ.toFun ((x - p.1) / d) * (1 / √((x - p.1) ^ 2 + (y - p.2 + (Z (x, y) - Z p)) ^ 2)) ≤
          (2 * π)⁻¹ * 2 * (|x - p.1| ^ (-(1 / 3 : ℝ)) * |y - p.2| ^ (-(2 / 3 : ℝ))) := by
        have hpi_nn : (0 : ℝ) ≤ (2 * π)⁻¹ := inv_nonneg.2 (by positivity)
        have hsq_nn : 0 ≤ 1 / √((x - p.1) ^ 2 + (y - p.2 + (Z (x, y) - Z p)) ^ 2) := div_nonneg zero_le_one (Real.sqrt_nonneg _)
        have hrad_nn : 0 ≤ 2 * (rad (x - p.1, y - p.2))⁻¹ := mul_nonneg zero_le_two (inv_nonneg.2 (rad_nonneg _))
        calc _ ≤ (2 * π)⁻¹ * 1 * (2 * (rad (x - p.1, y - p.2))⁻¹) :=
              mul_le_mul (mul_le_mul_of_nonneg_left (ϱ.range _).2 hpi_nn) hinv hsq_nn (mul_nonneg hpi_nn zero_le_one)
          _ = (2 * π)⁻¹ * 2 * (rad (x - p.1, y - p.2))⁻¹ := by ring
          _ ≤ (2 * π)⁻¹ * 2 * (|x - p.1| ^ (-(1 / 3 : ℝ)) * |y - p.2| ^ (-(2 / 3 : ℝ))) :=
              mul_le_mul_of_nonneg_left hsplit (mul_nonneg hpi_nn zero_le_two)
      calc _ ≤ ((2 * π)⁻¹ * 2 * (|x - p.1| ^ (-(1 / 3 : ℝ)) * |y - p.2| ^ (-(2 / 3 : ℝ)))) * |u_rep p| :=
            mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
        _ = (2 * π)⁻¹ * 2 * (|x - p.1| ^ (-(1 / 3 : ℝ)) * |y - p.2| ^ (-(2 / 3 : ℝ)) * |u_rep p|) := by ring
    · rw [indicator_of_notMem hpB]
      by_cases hpE : p.2 ∈ E
      · have hp1 : p.1 ∉ Icc (x - d) (x + d) := fun h => hpB ⟨h, hpE⟩
        have hge1 : 1 ≤ |(x - p.1) / d| := by
          rw [abs_div, abs_of_pos hd_pos, one_le_div hd_pos]
          by_contra hlt'; push Not at hlt'; have hab := abs_le.1 hlt'.le
          exact hp1 ⟨by linarith only [hab.1, hab.2], by linarith only [hab.1, hab.2]⟩
        dsimp only [Gx, Gcut]
        rw [gevreyBump_zero_of_ge_one ϱ hge1]; simp
      · rw [indicator_of_notMem (show p ∉ (univ : Set ℝ) ×ˢ E from fun h => hpE h.2), abs_zero, mul_zero]
  have hint_rep : Integrable (fun p : ℝ × ℝ => Gx p * Set.indicator ((univ : Set ℝ) ×ˢ E) u_rep p) volume :=
    hdom_all.mono' (hGx_m.mul (hu_rep_m.indicator (MeasurableSet.univ.prod hE_meas))).aestronglyMeasurable hpt_dom
  have hint_u : Integrable (fun p : ℝ × ℝ => Gx p * Set.indicator ((univ : Set ℝ) ×ˢ E) u p) volume :=
    hint_rep.congr (hind_ae.symm.mono fun p hp => congrArg (Gx p * ·) hp)
  have hTcut_eq : TcutRaw ϱ d lo hi Z u (x, y) =
      ∫ p : ℝ × ℝ, Gx p * Set.indicator ((univ : Set ℝ) ×ˢ E) u p := by
    rw [Measure.volume_eq_prod, MeasureTheory.integral_prod _ (by rwa [← Measure.volume_eq_prod])]
    unfold TcutRaw
    refine integral_congr_ae (Eventually.of_forall fun x' => ?_)
    dsimp only [Gx]
    rw [← MeasureTheory.integral_indicator hE_meas]
    refine integral_congr_ae (Eventually.of_forall fun y' => ?_)
    dsimp only
    by_cases hy' : y' ∈ E
    · rw [indicator_of_mem hy', indicator_of_mem (show (x', y') ∈ (univ : Set ℝ) ×ˢ E from ⟨trivial, hy'⟩)]
    · rw [indicator_of_notMem hy', indicator_of_notMem (show (x', y') ∉ (univ : Set ℝ) ×ˢ E from fun h => hy' h.2), mul_zero]
  refine ⟨hint_u, hTcut_eq, ?_⟩
  rw [hTcut_eq, integral_congr_ae (hind_ae.mono fun p hp => congrArg (Gx p * ·) hp)]
  have hle_dom := MeasureTheory.norm_integral_le_of_norm_le hdom_all hpt_dom
  rw [Real.norm_eq_abs, MeasureTheory.integral_indicator hBstrip_m, integral_const_mul] at hle_dom
  calc |∫ p : ℝ × ℝ, Gx p * Set.indicator ((univ : Set ℝ) ×ˢ E) u_rep p|
      ≤ (2 * π)⁻¹ * 2 * ∫ p in Bstrip, A_f p * B_f p := hle_dom
    _ ≤ (2 * π)⁻¹ * 2 * (√(6 * d ^ (1 / 3 : ℝ) * (6 * (2 * hi) ^ (1 / 3 : ℝ))) * √((K_cov : ℝ) * W_u y)) :=
        mul_le_mul_of_nonneg_left hAB_cs (by positivity)
    _ = C_u * √(W_u y) := by rw [Real.sqrt_mul hKcov_pos.le]; dsimp only [C_u]; ring

/-- Continuity of `x ↦ deriv_x (TcutRaw ϱ d lo hi Z q) (x, y)` for `C²` small `Z` and `C^∞` `P`-periodic `q`. -/
private lemma continuous_x_deriv_TcutRaw_smooth (ϱ : GevreyBump) {P lo hi d : ℝ}
    (hP : 0 < P) (hlo : 0 < lo) (hlt : lo < hi) (hd : 4 * (hi + 1) ≤ d)
    {Z : ℝ × ℝ → ℝ} {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 8)
    (hZ : HasCReg P 2 δ Z)
    {q : ℝ × ℝ → ℝ} (hq_cd : ContDiff ℝ ∞ q) (hq_per : ∀ x y, q (x + P, y) = q (x, y))
    {y : ℝ} (hy : y ∈ cylE lo hi) :
    Continuous (fun x : ℝ => deriv (fun s => TcutRaw ϱ d lo hi Z q (s, y)) x) ∧
    (∀ x : ℝ, HasDerivAt (fun s => TcutRaw ϱ d lo hi Z q (s, y))
      (deriv (fun s => TcutRaw ϱ d lo hi Z q (s, y)) x) x) := by
  have hhi_pos : 0 < hi := hlo.trans hlt
  have hd_pos : 0 < d := by linarith
  let qCut := cutoffY ϱ hi q
  obtain ⟨hqCut_cd, hqCut_per, hqCut_dxy, _, hqCut_bdd⟩ := cutoffY_props ϱ hP hlo hlt hq_cd hq_per
  obtain ⟨M0, hM0_nn, hM0⟩ := hqCut_bdd 0
  obtain ⟨M1, hM1_nn, hM1⟩ := hqCut_bdd 1
  let Mq : ℝ := max M0 M1
  have hMq : 0 ≤ Mq := le_trans hM0_nn (le_max_left _ _)
  have hqCut_dxy_bd : ∀ p : ℝ × ℝ, |qCut p| ≤ Mq ∧ |dxyAux 1 0 qCut p| ≤ Mq := fun p =>
    ⟨by have := hM0 p; rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at this; exact this.trans (le_max_left _ _),
     by have h1 : dxyAux 1 0 qCut p = fderiv ℝ qCut p (1, 0) := by dsimp only [dxyAux]; rw [iteratedFDeriv_one_apply]; congr 1
        rw [h1, ← Real.norm_eq_abs]
        calc ‖fderiv ℝ qCut p (1, 0)‖ ≤ ‖fderiv ℝ qCut p‖ * ‖((1 : ℝ), (0 : ℝ))‖ := (fderiv ℝ qCut p).le_opNorm _
          _ ≤ M1 * 1 := by rw [show ‖((1 : ℝ), (0 : ℝ))‖ = 1 by simp [Prod.norm_def]]; have := hM1 p; rw [norm_iteratedFDeriv_one] at this; exact mul_le_mul_of_nonneg_right this zero_le_one
          _ ≤ Mq := by linarith [le_max_right M0 M1]⟩
  have hTcut_eq : ∀ x : ℝ, TcutRaw ϱ d lo hi Z q (x, y) = TcutRaw ϱ d lo hi Z qCut (x, y) := fun x => by
    unfold TcutRaw
    refine integral_congr_ae (Eventually.of_forall fun x' => ?_)
    refine setIntegral_congr_fun (cylE_measurableSet lo hi) fun y' hy' => ?_
    have hy'a : |y'| < 2 * hi := by
      rcases hy' with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact abs_lt.2 ⟨by linarith, by linarith⟩
    congr 1; simpa only [dxyAux_zero_zero] using (hqCut_dxy 0 0 (x', y') hy'a).symm
  have hhd : ∀ x : ℝ, HasDerivAt (fun s => TcutRaw ϱ d lo hi Z q (s, y))
      ((2 * π)⁻¹ * deriv (fun s => multilinKern ϱ d lo hi (t := 0) Fin.elim0 qCut (s, y)) x +
        ∑' n : ℕ, (2 * π)⁻¹ * deriv (fun s => multilinKern ϱ d lo hi (t := n + 1) (fun _ => Z) qCut (s, y)) x) x := fun x => by
    have heq : (fun s => TcutRaw ϱ d lo hi Z q (s, y)) = fun s => TcutRaw ϱ d lo hi Z qCut (s, y) := funext hTcut_eq
    rw [heq]
    exact (hasDerivAt_TcutRaw_sub_zero_eq_tsum ϱ hlo hlt hd hδ0 hδ hZ.1 hZ.2.1 hMq
      (hqCut_cd.of_le (by simp)) hqCut_dxy_bd (a := (x, y)) hy).2.2
  refine ⟨?_, fun x => (hhd x).congr_deriv (hhd x).deriv.symm⟩
  have heq_d : (fun x : ℝ => deriv (fun s => TcutRaw ϱ d lo hi Z q (s, y)) x) =
      fun x => (2 * π)⁻¹ * deriv (fun s => multilinKern ϱ d lo hi (t := 0) Fin.elim0 qCut (s, y)) x +
        ∑' n : ℕ, (2 * π)⁻¹ * deriv (fun s => multilinKern ϱ d lo hi (t := n + 1) (fun _ => Z) qCut (s, y)) x :=
    funext fun x => (hhd x).deriv
  rw [heq_d]
  have hcont0 : Continuous (fun x : ℝ => (2 * π)⁻¹ * deriv (fun s => multilinKern ϱ d lo hi (t := 0) Fin.elim0 qCut (s, y)) x) :=
    continuous_const.mul ((multilinKern_dx_continuous_x_and_bdd ϱ hlo hlt hd (t := 0) (g := Fin.elim0) (B := Fin.elim0)
      (fun r => Fin.elim0 r) (fun r => Fin.elim0 r) (fun r => Fin.elim0 r) hMq (hqCut_cd.of_le (by simp)) hqCut_dxy_bd).1 y)
  have hcont_n : ∀ n : ℕ, Continuous (fun x : ℝ => (2 * π)⁻¹ * deriv (fun s => multilinKern ϱ d lo hi (t := n + 1) (fun _ => Z) qCut (s, y)) x) := fun n =>
    continuous_const.mul ((multilinKern_dx_continuous_x_and_bdd ϱ hlo hlt hd (t := n + 1) (g := fun _ => Z) (B := fun _ => δ)
      (fun _ => hδ0) (fun _ => hZ.1) (fun _ => hZ.2.1) hMq (hqCut_cd.of_le (by simp)) hqCut_dxy_bd).1 y)
  let Bbox : Set (ℝ × ℝ) := Icc (-d) d ×ˢ Icc (-(2 * hi)) (2 * hi)
  let S : Set (ℝ × ℝ) := (univ : Set ℝ) ×ˢ Icc (-(2 * hi)) (2 * hi)
  have hS_meas : MeasurableSet S := MeasurableSet.univ.prod measurableSet_Icc
  have hinv_int : IntegrableOn (Set.indicator Bbox (fun z => (rad z)⁻¹)) S volume :=
    ((integrable_indicator_iff (measurableSet_Icc.prod measurableSet_Icc)).2
      (integrable_inv_rad_compact_strip hd_pos hhi_pos)).integrableOn
  let I0 : ℝ := ∫ z in S, Set.indicator Bbox (fun z => (rad z)⁻¹) z
  have hI0_nn : 0 ≤ I0 := integral_nonneg fun z => by
    by_cases h : z ∈ Bbox
    · rw [indicator_of_mem h]; exact inv_nonneg.2 (rad_nonneg z)
    · rw [indicator_of_notMem h]; exact le_rfl
  let un : ℕ → ℝ := fun n => (2 * π)⁻¹ * (((n + 1 : ℕ) : ℝ) + 1) * (2 * δ) ^ (n + 1) * Mq * I0
  have hun_sum : Summable un := by
    have hgeom : Summable (fun n : ℕ => (2 * π)⁻¹ * 2 * Mq * I0 * (1 / 2 : ℝ) ^ n) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    refine Summable.of_nonneg_of_le (fun n => by dsimp only [un]; positivity) (fun n => ?_) hgeom
    dsimp only [un]
    have hpow : (((n + 1 : ℕ) : ℝ) + 1) * (2 * δ) ^ (n + 1) ≤ 2 * (1 / 2 : ℝ) ^ n := by
      have h2d : 2 * δ ≤ 1 / 4 := by linarith
      have h1 : (2 * δ) ^ (n + 1) ≤ (1 / 4 : ℝ) ^ (n + 1) := pow_le_pow_left₀ (by positivity) h2d _
      have h2 : (((n + 1 : ℕ) : ℝ) + 1) * (1 / 2 : ℝ) ^ (n + 1) ≤ 2 := by
        have hnat : (n + 2 : ℝ) ≤ 2 ^ (n + 1) := by
          clear * -; induction n with
          | zero => norm_num
          | succ k ih => push_cast at ih ⊢; rw [pow_succ]; linarith [show (1 : ℝ) ≤ 2 ^ (k + 1) by exact one_le_pow₀ (by norm_num)]
        calc (((n + 1 : ℕ) : ℝ) + 1) * (1 / 2 : ℝ) ^ (n + 1)
            = (n + 2 : ℝ) / 2 ^ (n + 1) := by push_cast; rw [one_div, inv_pow, div_eq_mul_inv]; ring
          _ ≤ 1 := (div_le_one (by positivity)).2 hnat
          _ ≤ 2 := by norm_num
      calc (((n + 1 : ℕ) : ℝ) + 1) * (2 * δ) ^ (n + 1)
          ≤ (((n + 1 : ℕ) : ℝ) + 1) * (1 / 4 : ℝ) ^ (n + 1) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = ((((n + 1 : ℕ) : ℝ) + 1) * (1 / 2 : ℝ) ^ (n + 1)) * (1 / 2 : ℝ) ^ (n + 1) := by rw [mul_assoc, ← mul_pow]; norm_num
        _ ≤ 2 * (1 / 2 : ℝ) ^ (n + 1) := mul_le_mul_of_nonneg_right h2 (by positivity)
        _ ≤ 2 * (1 / 2 : ℝ) ^ n := by rw [pow_succ]; linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n by positivity]
    calc (2 * π)⁻¹ * (((n + 1 : ℕ) : ℝ) + 1) * (2 * δ) ^ (n + 1) * Mq * I0
        = (2 * π)⁻¹ * Mq * I0 * ((((n + 1 : ℕ) : ℝ) + 1) * (2 * δ) ^ (n + 1)) := by ring
      _ ≤ (2 * π)⁻¹ * Mq * I0 * (2 * (1 / 2 : ℝ) ^ n) := mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = (2 * π)⁻¹ * 2 * Mq * I0 * (1 / 2 : ℝ) ^ n := by ring
  have hbd_n : ∀ n x, ‖(2 * π)⁻¹ * deriv (fun s => multilinKern ϱ d lo hi (t := n + 1) (fun _ => Z) qCut (s, y)) x‖ ≤ un n := fun n x => by
    have hdn := hasDerivAt_multilinKern_direct ϱ hlo hlt hd (t := n + 1)
      (g := fun _ => Z) (B := fun _ => δ) (fun _ => hδ0) (fun _ => hZ.1) (fun _ => hZ.2.1)
      hMq (hqCut_cd.of_le (by simp)) hqCut_dxy_bd (a := (x, y))
    rw [hdn.deriv, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 * π)⁻¹)]
    let p : ℝ × ℝ := (x, y)
    let C_b : ℝ := (((n + 1 : ℕ) : ℝ) + 1) * (2 * δ) ^ (n + 1) * Mq
    have hae0 : ∀ᵐ z : ℝ × ℝ ∂(volume.restrict S), z ≠ (0, 0) :=
      ae_restrict_of_ae (mem_ae_iff.2 (by simp [Set.compl_ofPred, measure_singleton]))
    have hpt : ∀ᵐ z : ℝ × ℝ ∂(volume.restrict S),
        ‖(ϱ.toFun (z.1 / d) * K1 (n + 1) z) *
          ((∑ s : Fin (n + 1), (dxyAux 1 0 Z p - dxyAux 1 0 Z (p - z)) *
              ∏ _r ∈ Finset.univ.erase s, (Z p - Z (p - z))) * Set.indicator ((univ : Set ℝ) ×ˢ cylE lo hi) qCut (p - z) +
           (∏ _r : Fin (n + 1), (Z p - Z (p - z))) * Set.indicator ((univ : Set ℝ) ×ˢ cylE lo hi) (dxyAux 1 0 qCut) (p - z))‖ ≤
        C_b * Set.indicator Bbox (fun z => (rad z)⁻¹) z := by
      filter_upwards [ae_restrict_mem hS_meas, hae0] with z hzS hne
      rw [Real.norm_eq_abs, abs_mul]
      by_cases hz1 : z.1 ∈ Icc (-d) d
      · rw [indicator_of_mem (show z ∈ Bbox from ⟨hz1, hzS.2⟩)]
        have hrnn : 0 ≤ rad z := rad_nonneg z
        have hK1_le : |ϱ.toFun (z.1 / d) * K1 (n + 1) z| * min 1 (rad z) ^ (n + 1) ≤ (rad z)⁻¹ := by
          rw [abs_mul, abs_of_nonneg (ϱ.range _).1]
          have h1 : ϱ.toFun (z.1 / d) * |K1 (n + 1) z| ≤ (rad z)⁻¹ ^ (n + 2) :=
            (mul_le_mul (ϱ.range _).2 (abs_K1_le (n + 1) hne) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
          calc _ ≤ (rad z)⁻¹ ^ (n + 2) * rad z ^ (n + 1) :=
                mul_le_mul h1 (pow_le_pow_left₀ (le_min zero_le_one hrnn) (min_le_right _ _) _)
                  (pow_nonneg (le_min zero_le_one hrnn) _) (by positivity)
            _ = (rad z)⁻¹ := by rw [pow_succ', mul_assoc, ← mul_pow, inv_mul_cancel₀ (rad_pos hne).ne', one_pow, mul_one]
        have hprod : |∏ _r : Fin (n + 1), (Z p - Z (p - z))| ≤ (2 * δ) ^ (n + 1) * min 1 (rad z) ^ (n + 1) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, abs_pow, ← mul_pow]
          exact pow_le_pow_left₀ (abs_nonneg _) (abs_sub_le_global hδ0 hZ.1 hZ.2.1 p z) _
        have hsum : |∑ s : Fin (n + 1), (dxyAux 1 0 Z p - dxyAux 1 0 Z (p - z)) *
              ∏ _r ∈ Finset.univ.erase s, (Z p - Z (p - z))| ≤
            ((n + 1 : ℕ) : ℝ) * (2 * δ) ^ (n + 1) * min 1 (rad z) ^ (n + 1) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          calc ∑ s : Fin (n + 1), |(dxyAux 1 0 Z p - dxyAux 1 0 Z (p - z)) * ∏ _r ∈ Finset.univ.erase s, (Z p - Z (p - z))|
              ≤ ∑ _s : Fin (n + 1), ((2 * δ) ^ (n + 1) * min 1 (rad z) ^ (n + 1)) := by
                refine Finset.sum_le_sum fun s _ => ?_
                rw [abs_mul, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ s),
                  Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel, abs_pow]
                calc _ ≤ (2 * δ * min 1 (rad z)) * (2 * δ * min 1 (rad z)) ^ n :=
                      mul_le_mul (abs_dxy10_sub_le_global hδ0 hZ.1 hZ.2.1 p z)
                        (pow_le_pow_left₀ (abs_nonneg _) (abs_sub_le_global hδ0 hZ.1 hZ.2.1 p z) n)
                        (pow_nonneg (abs_nonneg _) _) (by have := le_min zero_le_one hrnn; positivity)
                  _ = (2 * δ) ^ (n + 1) * min 1 (rad z) ^ (n + 1) := by rw [← pow_succ', mul_pow]
            _ = _ := by simp [Finset.sum_const, Fintype.card_fin]; ring
        have hw1 : |Set.indicator ((univ : Set ℝ) ×ˢ cylE lo hi) qCut (p - z)| ≤ Mq := by
          by_cases hm : p - z ∈ (univ : Set ℝ) ×ˢ cylE lo hi
          · rw [indicator_of_mem hm]; exact (hqCut_dxy_bd _).1
          · rw [indicator_of_notMem hm, abs_zero]; exact hMq
        have hw2 : |Set.indicator ((univ : Set ℝ) ×ˢ cylE lo hi) (dxyAux 1 0 qCut) (p - z)| ≤ Mq := by
          by_cases hm : p - z ∈ (univ : Set ℝ) ×ˢ cylE lo hi
          · rw [indicator_of_mem hm]; exact (hqCut_dxy_bd _).2
          · rw [indicator_of_notMem hm, abs_zero]; exact hMq
        have hmn : 0 ≤ min 1 (rad z) ^ (n + 1) := pow_nonneg (le_min zero_le_one hrnn) _
        have hmul1 : |(∑ s : Fin (n + 1), (dxyAux 1 0 Z p - dxyAux 1 0 Z (p - z)) *
              ∏ _r ∈ Finset.univ.erase s, (Z p - Z (p - z))) * Set.indicator ((univ : Set ℝ) ×ˢ cylE lo hi) qCut (p - z)| ≤
            ((n + 1 : ℕ) : ℝ) * (2 * δ) ^ (n + 1) * min 1 (rad z) ^ (n + 1) * Mq := by
          rw [abs_mul]; exact mul_le_mul hsum hw1 (abs_nonneg _) (by positivity)
        have hmul2 : |(∏ _r : Fin (n + 1), (Z p - Z (p - z))) *
              Set.indicator ((univ : Set ℝ) ×ˢ cylE lo hi) (dxyAux 1 0 qCut) (p - z)| ≤
            (2 * δ) ^ (n + 1) * min 1 (rad z) ^ (n + 1) * Mq := by
          rw [abs_mul]; exact mul_le_mul hprod hw2 (abs_nonneg _) (by positivity)
        have hinner := (abs_add_le _ _).trans (add_le_add hmul1 hmul2)
        calc |ϱ.toFun (z.1 / d) * K1 (n + 1) z| * _ ≤ |ϱ.toFun (z.1 / d) * K1 (n + 1) z| * (C_b * min 1 (rad z) ^ (n + 1)) :=
              mul_le_mul_of_nonneg_left (hinner.trans_eq (by dsimp only [C_b]; ring)) (abs_nonneg _)
          _ = C_b * (|ϱ.toFun (z.1 / d) * K1 (n + 1) z| * min 1 (rad z) ^ (n + 1)) := by ring
          _ ≤ C_b * (rad z)⁻¹ := mul_le_mul_of_nonneg_left hK1_le (by dsimp only [C_b]; positivity)
      · rw [indicator_of_notMem (show z ∉ Bbox from fun h => hz1 h.1), mul_zero]
        have hge1 : 1 ≤ |z.1 / d| := by
          rw [abs_div, abs_of_pos hd_pos, one_le_div hd_pos]
          by_contra hlt'; push Not at hlt'; exact hz1 (abs_le.1 hlt'.le)
        rw [gevreyBump_zero_of_ge_one ϱ hge1]; simp
    have hle := MeasureTheory.norm_integral_le_of_norm_le (hinv_int.const_mul C_b) hpt
    rw [Real.norm_eq_abs, integral_const_mul] at hle
    calc (2 * π)⁻¹ * _ ≤ (2 * π)⁻¹ * (C_b * I0) := mul_le_mul_of_nonneg_left hle (by positivity)
      _ = un n := by dsimp only [un, C_b]; ring
  exact hcont0.add (continuous_tsum hcont_n hun_sum hbd_n)

/-- Helper 1 for Stage 3: telescoping `L¹(cylμ)` convergence with rate `C_L1 * (1/4)^k` yields a
jointly measurable limit `g_m ∈ L¹(cylμ)` with `∫ |Dk k - g_m| ∂μ → 0` AND for a.e. `y ∈ cylE lo hi`,
`x ↦ g_m (x, y)` is integrable on `Ioc 0 P` and `∫_{Ioc 0 P} |Dk k (x, y) - g_m (x, y)| dx → 0`. -/
private lemma telescoping_L1_limit_ae_y {P lo hi C_L1 : ℝ}
    (hP : 0 < P) (hlo : 0 < lo) (hlt : lo < hi) (hC_L1 : 0 ≤ C_L1)
    {Dk : ℕ → ℝ × ℝ → ℝ}
    (hDk_int : ∀ k, Integrable (Dk k) (cylμ P lo hi))
    (hDk_diff_L1 : ∀ k, ∫ a, |Dk (k + 1) a - Dk k a| ∂(cylμ P lo hi) ≤ C_L1 * (1 / 4 : ℝ) ^ k) :
    ∃ g_m : ℝ × ℝ → ℝ,
      Measurable g_m ∧
      Integrable g_m (cylμ P lo hi) ∧
      Tendsto (fun k => ∫ a, |Dk k a - g_m a| ∂(cylμ P lo hi)) atTop (𝓝 0) ∧
      ∀ᵐ y ∂(volume.restrict (cylE lo hi)),
        IntegrableOn (fun x => g_m (x, y)) (Ioc 0 P) volume ∧
        Tendsto (fun k => ∫ x in Ioc 0 P, |Dk k (x, y) - g_m (x, y)|) atTop (𝓝 0) := by
  let E : Set ℝ := cylE lo hi
  let μ : Measure (ℝ × ℝ) := cylμ P lo hi
  have : IsFiniteMeasure μ := isFiniteMeasure_cylμ hP hlo hlt
  have hL1_sum : Summable (fun k => ∫ a, |Dk (k + 1) a - Dk k a| ∂μ) := by
    have hgeom : Summable (fun k : ℕ => C_L1 * (1 / 4 : ℝ) ^ k) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left C_L1
    exact Summable.of_nonneg_of_le (fun k => integral_nonneg fun _ => abs_nonneg _) hDk_diff_L1 hgeom
  let g_raw : ℝ × ℝ → ℝ := fun a => Dk 0 a + ∑' k : ℕ, (Dk (k + 1) a - Dk k a)
  have hfin_tsum : ∑' k, ∫⁻ a, ‖Dk (k + 1) a - Dk k a‖ₑ ∂μ < ⊤ := by
    have heq : (∑' k, ∫⁻ a, ‖Dk (k + 1) a - Dk k a‖ₑ ∂μ) = ∑' k, ENNReal.ofReal (∫ a, |Dk (k + 1) a - Dk k a| ∂μ) :=
      tsum_congr fun k => by
        simpa [Real.norm_eq_abs] using (ofReal_integral_norm_eq_lintegral_eNorm ((hDk_int (k + 1)).sub (hDk_int k))).symm
    rw [heq, ← ENNReal.ofReal_tsum_of_nonneg (fun k => integral_nonneg fun _ => abs_nonneg _) hL1_sum]
    exact ENNReal.ofReal_lt_top
  have hdiff_aem : ∀ k, AEMeasurable (fun a => ‖Dk (k + 1) a - Dk k a‖ₑ) μ := fun k =>
    ((hDk_int (k + 1)).sub (hDk_int k)).aestronglyMeasurable.eNorm
  have hae_sum_Dk : ∀ᵐ a ∂μ, Summable (fun k => |Dk (k + 1) a - Dk k a|) := by
    have hmeas : AEMeasurable (fun a => ∑' k, ‖Dk (k + 1) a - Dk k a‖ₑ) μ := by
      have heq : (fun a => ∑' k, ‖Dk (k + 1) a - Dk k a‖ₑ) = fun a => ⨆ K : ℕ, ∑ k ∈ Finset.range K, ‖Dk (k + 1) a - Dk k a‖ₑ :=
        funext fun a => ENNReal.tsum_eq_iSup_nat
      rw [heq]; exact AEMeasurable.iSup fun K => Finset.aemeasurable_fun_sum _ fun k _ => hdiff_aem k
    have hfin_ae : ∀ᵐ a ∂μ, ∑' k, ‖Dk (k + 1) a - Dk k a‖ₑ < ⊤ := by
      refine ae_lt_top' hmeas ?_
      rw [lintegral_tsum hdiff_aem]; exact hfin_tsum.ne
    filter_upwards [hfin_ae] with a ha
    refine summable_of_sum_le (c := (∑' k, ‖Dk (k + 1) a - Dk k a‖ₑ).toReal) (fun _ => abs_nonneg _) fun s => ?_
    have h1 : ENNReal.ofReal (∑ k ∈ s, |Dk (k + 1) a - Dk k a|) ≤ ∑' k, ‖Dk (k + 1) a - Dk k a‖ₑ := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => abs_nonneg _)]
      calc ∑ k ∈ s, ENNReal.ofReal |Dk (k + 1) a - Dk k a| = ∑ k ∈ s, ‖Dk (k + 1) a - Dk k a‖ₑ :=
            Finset.sum_congr rfl fun k _ => (Real.eNorm_eq_ofReal_abs _).symm
        _ ≤ ∑' k, ‖Dk (k + 1) a - Dk k a‖ₑ := sum_le_tsum s
    have h2 := ENNReal.toReal_mono ha.ne h1
    rwa [ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ => abs_nonneg _)] at h2
  have hg_int : Integrable g_raw μ := by
    have hdom : Integrable (fun a => ∑' k, |Dk (k + 1) a - Dk k a|) μ := by
      refine ⟨aestronglyMeasurable_of_tendsto_ae atTop
        (fun K => (MeasureTheory.integrable_finsetSum _ fun k _ => ((hDk_int (k + 1)).sub (hDk_int k)).abs).aestronglyMeasurable)
        (by filter_upwards [hae_sum_Dk] with a ha; exact ha.hasSum.tendsto_sum_nat), ?_⟩
      rw [HasFiniteIntegral]
      calc ∫⁻ a, ‖∑' k, |Dk (k + 1) a - Dk k a|‖ₑ ∂μ
          ≤ ∫⁻ a, ∑' k, ‖Dk (k + 1) a - Dk k a‖ₑ ∂μ := lintegral_mono_ae (by
            filter_upwards [hae_sum_Dk] with a ha
            rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (tsum_nonneg fun _ => abs_nonneg _),
              ENNReal.ofReal_tsum_of_nonneg (fun _ => abs_nonneg _) ha]
            exact le_of_eq (tsum_congr fun k => (Real.eNorm_eq_ofReal_abs _).symm))
        _ = ∑' k, ∫⁻ a, ‖Dk (k + 1) a - Dk k a‖ₑ ∂μ := lintegral_tsum hdiff_aem
        _ < ⊤ := hfin_tsum
    have hser_int : Integrable (fun a => ∑' k, (Dk (k + 1) a - Dk k a)) μ := by
      refine hdom.mono' (aestronglyMeasurable_of_tendsto_ae atTop
        (fun K => (MeasureTheory.integrable_finsetSum _ fun k _ => (hDk_int (k + 1)).sub (hDk_int k)).aestronglyMeasurable)
        (by filter_upwards [hae_sum_Dk] with a ha; exact (Summable.of_abs ha).hasSum.tendsto_sum_nat)) ?_
      filter_upwards [hae_sum_Dk] with a ha
      have hnorm : Summable (fun k => ‖Dk (k + 1) a - Dk k a‖) := by simpa only [Real.norm_eq_abs] using ha
      have hle := norm_tsum_le_tsum_norm hnorm
      simpa only [Real.norm_eq_abs] using hle
    exact (hDk_int 0).add hser_int
  have htail_bd : ∀ k, ∫ a, |Dk k a - g_raw a| ∂μ ≤ 2 * C_L1 * (1 / 4 : ℝ) ^ k := fun k => by
    have hL1_k : Summable (fun j => ∫ a, |Dk (k + j + 1) a - Dk (k + j) a| ∂μ) :=
      hL1_sum.comp_injective (add_right_injective k)
    have hae_le : ∀ᵐ a ∂μ, |Dk k a - g_raw a| ≤ ∑' j : ℕ, |Dk (k + j + 1) a - Dk (k + j) a| := by
      filter_upwards [hae_sum_Dk] with a ha
      have hsum_abs_k : Summable (fun j : ℕ => |Dk (k + j + 1) a - Dk (k + j) a|) :=
        ha.comp_injective (add_right_injective k)
      have htelesc : g_raw a - Dk k a = ∑' j : ℕ, (Dk (k + j + 1) a - Dk (k + j) a) := by
        dsimp only [g_raw]
        have hsplit := (Summable.of_abs ha).sum_add_tsum_nat_add k
        have hfin_tel : ∑ j ∈ Finset.range k, (Dk (j + 1) a - Dk j a) = Dk k a - Dk 0 a :=
          Finset.sum_range_sub (fun j => Dk j a) k
        have hshift : (∑' j : ℕ, (Dk (j + k + 1) a - Dk (j + k) a)) = ∑' j : ℕ, (Dk (k + j + 1) a - Dk (k + j) a) :=
          tsum_congr fun j => by rw [add_comm j k]
        linarith [hsplit, hfin_tel, hshift]
      rw [abs_sub_comm, htelesc]
      have hnorm : Summable (fun j : ℕ => ‖Dk (k + j + 1) a - Dk (k + j) a‖) := by
        simpa only [Real.norm_eq_abs] using hsum_abs_k
      have hle := norm_tsum_le_tsum_norm hnorm
      simpa only [Real.norm_eq_abs] using hle
    have hdom_k : Integrable (fun a => ∑' j : ℕ, |Dk (k + j + 1) a - Dk (k + j) a|) μ := by
      have hfin_k : ∑' j, ∫⁻ a, ‖Dk (k + j + 1) a - Dk (k + j) a‖ₑ ∂μ < ⊤ := by
        have heq : (∑' j, ∫⁻ a, ‖Dk (k + j + 1) a - Dk (k + j) a‖ₑ ∂μ) =
            ∑' j, ENNReal.ofReal (∫ a, |Dk (k + j + 1) a - Dk (k + j) a| ∂μ) :=
          tsum_congr fun j => by
            simpa [Real.norm_eq_abs] using (ofReal_integral_norm_eq_lintegral_eNorm ((hDk_int (k + j + 1)).sub (hDk_int (k + j)))).symm
        rw [heq, ← ENNReal.ofReal_tsum_of_nonneg (fun j => integral_nonneg fun _ => abs_nonneg _) hL1_k]
        exact ENNReal.ofReal_lt_top
      refine ⟨aestronglyMeasurable_of_tendsto_ae atTop
        (fun K => (MeasureTheory.integrable_finsetSum _ fun j _ => ((hDk_int (k + j + 1)).sub (hDk_int (k + j))).abs).aestronglyMeasurable)
        (by filter_upwards [hae_sum_Dk] with a ha; exact (ha.comp_injective (add_right_injective k)).hasSum.tendsto_sum_nat), ?_⟩
      rw [HasFiniteIntegral]
      calc ∫⁻ a, ‖∑' j, |Dk (k + j + 1) a - Dk (k + j) a|‖ₑ ∂μ
          ≤ ∫⁻ a, ∑' j, ‖Dk (k + j + 1) a - Dk (k + j) a‖ₑ ∂μ := lintegral_mono_ae (by
            filter_upwards [hae_sum_Dk] with a ha
            have hak := ha.comp_injective (add_right_injective k)
            rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (tsum_nonneg fun _ => abs_nonneg _),
              ENNReal.ofReal_tsum_of_nonneg (fun _ => abs_nonneg _) hak]
            exact le_of_eq (tsum_congr fun j => (Real.eNorm_eq_ofReal_abs _).symm))
        _ = ∑' j, ∫⁻ a, ‖Dk (k + j + 1) a - Dk (k + j) a‖ₑ ∂μ := lintegral_tsum fun j => hdiff_aem (k + j)
        _ < ⊤ := hfin_k
    have hgeom_j : Summable (fun j : ℕ => (C_L1 * (1 / 4 : ℝ) ^ k) * (1 / 4 : ℝ) ^ j) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    calc ∫ a, |Dk k a - g_raw a| ∂μ
        ≤ ∫ a, ∑' j : ℕ, |Dk (k + j + 1) a - Dk (k + j) a| ∂μ :=
          integral_mono_ae ((hDk_int k).sub hg_int).abs hdom_k hae_le
      _ = ∑' j : ℕ, ∫ a, |Dk (k + j + 1) a - Dk (k + j) a| ∂μ :=
          (MeasureTheory.integral_tsum_of_summable_integral_norm
            (fun j => ((hDk_int (k + j + 1)).sub (hDk_int (k + j))).abs)
            (by simpa [Real.norm_eq_abs, abs_abs] using hL1_k)).symm
      _ ≤ ∑' j : ℕ, (C_L1 * (1 / 4 : ℝ) ^ k) * (1 / 4 : ℝ) ^ j :=
          Summable.tsum_le_tsum (fun j => (hDk_diff_L1 (k + j)).trans_eq (by rw [pow_add]; ring)) hL1_k hgeom_j
      _ = (C_L1 * (1 / 4 : ℝ) ^ k) * (4 / 3 : ℝ) := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
      _ ≤ 2 * C_L1 * (1 / 4 : ℝ) ^ k := by
          have : (0 : ℝ) ≤ C_L1 * (1 / 4 : ℝ) ^ k := by positivity
          linarith
  -- Jointly measurable representative `g_m`:
  let g_m : ℝ × ℝ → ℝ := hg_int.aestronglyMeasurable.mk g_raw
  have hg_m_meas : Measurable g_m := hg_int.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hg_ae_eq : g_raw =ᵐ[μ] g_m := hg_int.aestronglyMeasurable.ae_eq_mk
  have hg_m_int : Integrable g_m μ := hg_int.congr hg_ae_eq
  have hgm_bd : ∀ k, ∫ a, |Dk k a - g_m a| ∂μ ≤ 2 * C_L1 * (1 / 4 : ℝ) ^ k := fun k => by
    have heq : ∫ a, |Dk k a - g_m a| ∂μ = ∫ a, |Dk k a - g_raw a| ∂μ :=
      integral_congr_ae (hg_ae_eq.mono fun a ha => by dsimp only; rw [ha])
    rw [heq]; exact htail_bd k
  have hgm_tend : Tendsto (fun k => ∫ a, |Dk k a - g_m a| ∂μ) atTop (𝓝 0) := by
    have h0 : Tendsto (fun k : ℕ => 2 * C_L1 * (1 / 4 : ℝ) ^ k) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1 / 4 : ℝ) < 1)).const_mul (2 * C_L1)
    exact squeeze_zero (fun _ => integral_nonneg fun _ => abs_nonneg _) hgm_bd h0
  have hL1_gm_sum : Summable (fun k => ∫ a, |Dk k a - g_m a| ∂μ) :=
    Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => abs_nonneg _) hgm_bd
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (2 * C_L1))
  have hgm_y : ∀ k, IntegrableOn (fun y => ∫ x in Ioc 0 P, |Dk k (x, y) - g_m (x, y)|) E volume ∧
      ∫ y in E, (∫ x in Ioc 0 P, |Dk k (x, y) - g_m (x, y)|) = ∫ a, |Dk k a - g_m a| ∂μ := fun k => by
    have hi := ((hDk_int k).sub hg_m_int).abs
    exact ⟨hi.integral_prod_right, (MeasureTheory.integral_prod_symm _ hi).symm⟩
  have hfin_gm : ∑' k, ∫⁻ y in E, ENNReal.ofReal (∫ x in Ioc 0 P, |Dk k (x, y) - g_m (x, y)|) < ⊤ := by
    have heq : (∑' k, ∫⁻ y in E, ENNReal.ofReal (∫ x in Ioc 0 P, |Dk k (x, y) - g_m (x, y)|)) =
        ∑' k, ENNReal.ofReal (∫ a, |Dk k a - g_m a| ∂μ) := tsum_congr fun k => by
      rw [← ofReal_integral_eq_lintegral_ofReal (hgm_y k).1 (Eventually.of_forall fun _ => integral_nonneg fun _ => abs_nonneg _),
        (hgm_y k).2]
    rw [heq, ← ENNReal.ofReal_tsum_of_nonneg (fun k => integral_nonneg fun _ => abs_nonneg _) hL1_gm_sum]
    exact ENNReal.ofReal_lt_top
  have hae_fin_gm : ∀ᵐ y ∂(volume.restrict E), ∑' k, ENNReal.ofReal (∫ x in Ioc 0 P, |Dk k (x, y) - g_m (x, y)|) < ⊤ := by
    have hgm_aem : ∀ k, AEMeasurable (fun y => ENNReal.ofReal (∫ x in Ioc 0 P, |Dk k (x, y) - g_m (x, y)|)) (volume.restrict E) := fun k =>
      ENNReal.measurable_ofReal.comp_aemeasurable (hgm_y k).1.aestronglyMeasurable.aemeasurable
    have hmeas : AEMeasurable (fun y => ∑' k, ENNReal.ofReal (∫ x in Ioc 0 P, |Dk k (x, y) - g_m (x, y)|)) (volume.restrict E) := by
      have heq : (fun y => ∑' k, ENNReal.ofReal (∫ x in Ioc 0 P, |Dk k (x, y) - g_m (x, y)|)) =
          fun y => ⨆ K : ℕ, ∑ k ∈ Finset.range K, ENNReal.ofReal (∫ x in Ioc 0 P, |Dk k (x, y) - g_m (x, y)|) :=
        funext fun y => ENNReal.tsum_eq_iSup_nat
      rw [heq]; exact AEMeasurable.iSup fun K => Finset.aemeasurable_fun_sum _ fun k _ => hgm_aem k
    refine ae_lt_top' hmeas ?_
    rw [lintegral_tsum hgm_aem]
    exact hfin_gm.ne
  refine ⟨g_m, hg_m_meas, hg_m_int, hgm_tend, ?_⟩
  filter_upwards [hg_m_int.prod_left_ae, hae_fin_gm] with y hgint hy
  refine ⟨hgint, ?_⟩
  have hsum_y : Summable (fun k => ∫ x in Ioc 0 P, |Dk k (x, y) - g_m (x, y)|) := by
    refine summable_of_sum_le (c := (∑' k, ENNReal.ofReal (∫ x in Ioc 0 P, |Dk k (x, y) - g_m (x, y)|)).toReal)
      (fun _ => integral_nonneg fun _ => abs_nonneg _) fun s => ?_
    have h1 : ENNReal.ofReal (∑ k ∈ s, ∫ x in Ioc 0 P, |Dk k (x, y) - g_m (x, y)|) ≤
        ∑' k, ENNReal.ofReal (∫ x in Ioc 0 P, |Dk k (x, y) - g_m (x, y)|) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => integral_nonneg fun _ => abs_nonneg _)]
      exact sum_le_tsum s
    have h2 := ENNReal.toReal_mono hy.ne h1
    rwa [ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => abs_nonneg _)] at h2
  exact hsum_y.tendsto_atTop_zero

/-- Helper 2 for Stage 3: if `g_m : ℝ × ℝ → ℝ` is jointly measurable and for a.e. `y ∈ cylE lo hi`,
`x ↦ F (x, y)` satisfies FTC `F (x, y) - F (0, y) = ∫ t in 0..x, g_m (t, y)` on `Icc 0 P`, then for
a.e. `a ∂(cylμ P lo hi)`, `HasDerivAt (fun x => F (x, a.2)) (g_m a) a.1` (via the measurable rational
Lebesgue-differentiation set `S_leb` + Fubini + density of `ℚ`). -/
private lemma ae_hasDerivAt_of_ae_y_ftc {P lo hi : ℝ}
    (hP_pos : 0 < P) (_hlo : 0 < lo) (_hlt : lo < hi)
    {F g_m : ℝ × ℝ → ℝ} (hg_m_meas : Measurable g_m)
    (hae_y_ftc : ∀ᵐ y ∂(volume.restrict (cylE lo hi)),
      y ∈ cylE lo hi ∧ IntegrableOn (fun x => g_m (x, y)) (Ioc 0 P) volume ∧
      ∀ x ∈ Icc 0 P, F (x, y) - F (0, y) = ∫ t in (0 : ℝ)..x, g_m (t, y)) :
    ∀ᵐ a ∂(cylμ P lo hi), HasDerivAt (fun x => F (x, a.2)) (g_m a) a.1 := by
  let E : Set ℝ := cylE lo hi
  have hE_meas : MeasurableSet E := cylE_measurableSet lo hi
  let μ : Measure (ℝ × ℝ) := cylμ P lo hi
  let N_bad : Set ℝ := toMeasurable (volume.restrict E)
    {y : ℝ | ¬ (y ∈ E ∧ IntegrableOn (fun x => g_m (x, y)) (Ioc 0 P) volume ∧
      ∀ x ∈ Icc 0 P, F (x, y) - F (0, y) = ∫ t in (0 : ℝ)..x, g_m (t, y))}
  have hN_bad_m : MeasurableSet N_bad := measurableSet_toMeasurable _ _
  have hN_bad_null : (volume.restrict E) N_bad = 0 := by
    rw [measure_toMeasurable]; exact ae_iff.1 hae_y_ftc
  let E_good : Set ℝ := E \ N_bad
  have hE_good_m : MeasurableSet E_good := hE_meas.diff hN_bad_m
  have hae_E_good : ∀ᵐ y ∂(volume.restrict E), y ∈ E_good := by
    rw [ae_iff]
    have hsub : {y | y ∉ E_good} ⊆ Eᶜ ∪ N_bad := fun y hy => by
      dsimp only [E_good] at hy; by_cases h : y ∈ E
      · exact Or.inr (by by_contra h'; exact hy ⟨h, h'⟩)
      · exact Or.inl h
    exact measure_mono_null hsub (measure_union_null (by rw [Measure.restrict_apply hE_meas.compl, compl_inter_self, measure_empty]) hN_bad_null)
  have hE_good_prop : ∀ y ∈ E_good,
      y ∈ E ∧ IntegrableOn (fun x => g_m (x, y)) (Ioc 0 P) volume ∧
      ∀ x ∈ Icc 0 P, F (x, y) - F (0, y) = ∫ t in (0 : ℝ)..x, g_m (t, y) := by
    intro y ⟨hyE, hyNot⟩
    by_contra h
    exact hyNot (subset_toMeasurable _ _ h)
  let G_prim : ℝ × ℝ → ℝ := fun a => ∫ t in (0 : ℝ)..a.1, g_m (t, a.2)
  have hG_prim_m : Measurable G_prim := by
    have h1 : Measurable (fun a : ℝ × ℝ => ∫ t : ℝ, Set.indicator {p : (ℝ × ℝ) × ℝ | 0 < p.2 ∧ p.2 ≤ p.1.1} (fun p => g_m (p.2, p.1.2)) (a, t)) := by
      have hms : MeasurableSet {p : (ℝ × ℝ) × ℝ | 0 < p.2 ∧ p.2 ≤ p.1.1} := by
        change MeasurableSet ({p : (ℝ × ℝ) × ℝ | 0 < p.2} ∩ {p : (ℝ × ℝ) × ℝ | p.2 ≤ p.1.1})
        exact (measurableSet_lt measurable_const measurable_snd).inter (measurableSet_le measurable_snd (measurable_fst.comp measurable_fst))
      have hsm : StronglyMeasurable (Function.uncurry fun (a : ℝ × ℝ) (t : ℝ) =>
          Set.indicator {p : (ℝ × ℝ) × ℝ | 0 < p.2 ∧ p.2 ≤ p.1.1} (fun p => g_m (p.2, p.1.2)) (a, t)) :=
        ((hg_m_meas.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))).indicator hms).stronglyMeasurable
      exact hsm.integral_prod_right.measurable
    have h2 : Measurable (fun a : ℝ × ℝ => ∫ t : ℝ, Set.indicator {p : (ℝ × ℝ) × ℝ | p.1.1 < p.2 ∧ p.2 ≤ 0} (fun p => g_m (p.2, p.1.2)) (a, t)) := by
      have hms : MeasurableSet {p : (ℝ × ℝ) × ℝ | p.1.1 < p.2 ∧ p.2 ≤ 0} := by
        change MeasurableSet ({p : (ℝ × ℝ) × ℝ | p.1.1 < p.2} ∩ {p : (ℝ × ℝ) × ℝ | p.2 ≤ 0})
        exact (measurableSet_lt (measurable_fst.comp measurable_fst) measurable_snd).inter (measurableSet_le measurable_snd measurable_const)
      have hsm : StronglyMeasurable (Function.uncurry fun (a : ℝ × ℝ) (t : ℝ) =>
          Set.indicator {p : (ℝ × ℝ) × ℝ | p.1.1 < p.2 ∧ p.2 ≤ 0} (fun p => g_m (p.2, p.1.2)) (a, t)) :=
        ((hg_m_meas.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))).indicator hms).stronglyMeasurable
      exact hsm.integral_prod_right.measurable
    have heq : G_prim = fun a =>
        (∫ t : ℝ, Set.indicator {p : (ℝ × ℝ) × ℝ | 0 < p.2 ∧ p.2 ≤ p.1.1} (fun p => g_m (p.2, p.1.2)) (a, t)) -
        (∫ t : ℝ, Set.indicator {p : (ℝ × ℝ) × ℝ | p.1.1 < p.2 ∧ p.2 ≤ 0} (fun p => g_m (p.2, p.1.2)) (a, t)) := by
      ext a
      dsimp only [G_prim, intervalIntegral]
      congr 1
      · rw [← MeasureTheory.integral_indicator measurableSet_Ioc]
        refine integral_congr_ae (Eventually.of_forall fun t => ?_)
        dsimp only
        by_cases h : t ∈ Ioc 0 a.1
        · rw [indicator_of_mem h, indicator_of_mem (show (a, t) ∈ {p : (ℝ × ℝ) × ℝ | 0 < p.2 ∧ p.2 ≤ p.1.1} from h)]
        · rw [indicator_of_notMem h, indicator_of_notMem (show (a, t) ∉ {p : (ℝ × ℝ) × ℝ | 0 < p.2 ∧ p.2 ≤ p.1.1} from h)]
      · rw [← MeasureTheory.integral_indicator measurableSet_Ioc]
        refine integral_congr_ae (Eventually.of_forall fun t => ?_)
        dsimp only
        by_cases h : t ∈ Ioc a.1 0
        · rw [indicator_of_mem h, indicator_of_mem (show (a, t) ∈ {p : (ℝ × ℝ) × ℝ | p.1.1 < p.2 ∧ p.2 ≤ 0} from h)]
        · rw [indicator_of_notMem h, indicator_of_notMem (show (a, t) ∉ {p : (ℝ × ℝ) × ℝ | p.1.1 < p.2 ∧ p.2 ≤ 0} from h)]
    rw [heq]; exact h1.sub h2
  let S_leb : Set (ℝ × ℝ) :=
    (Ioo 0 P ×ˢ E_good) ∩
    ⋂ m : ℕ, ⋃ k : ℕ, ⋂ r : ℚ,
      {a : ℝ × ℝ | (r : ℝ) ≠ 0 → |(r : ℝ)| < ((k : ℝ) + 1)⁻¹ → a.1 + (r : ℝ) ∈ Ioo 0 P →
        |G_prim (a.1 + (r : ℝ), a.2) - G_prim a - g_m a * (r : ℝ)| ≤ ((m : ℝ) + 1)⁻¹ * |(r : ℝ)|}
  have hS_leb_m : MeasurableSet S_leb := by
    refine (measurableSet_Ioo.prod hE_good_m).inter (MeasurableSet.iInter fun m => MeasurableSet.iUnion fun k => MeasurableSet.iInter fun r => ?_)
    by_cases hr0 : (r : ℝ) ≠ 0 ∧ |(r : ℝ)| < ((k : ℝ) + 1)⁻¹
    · have heq : {a : ℝ × ℝ | (r : ℝ) ≠ 0 → |(r : ℝ)| < ((k : ℝ) + 1)⁻¹ → a.1 + (r : ℝ) ∈ Ioo 0 P →
          |G_prim (a.1 + (r : ℝ), a.2) - G_prim a - g_m a * (r : ℝ)| ≤ ((m : ℝ) + 1)⁻¹ * |(r : ℝ)|} =
          {a : ℝ × ℝ | a.1 + (r : ℝ) ∈ Ioo 0 P}ᶜ ∪
          {a : ℝ × ℝ | |G_prim (a.1 + (r : ℝ), a.2) - G_prim a - g_m a * (r : ℝ)| ≤ ((m : ℝ) + 1)⁻¹ * |(r : ℝ)|} := by
        ext a; simp only [mem_ofPred_eq, mem_union, mem_compl_iff]
        exact ⟨fun h => by by_cases ha : a.1 + (r : ℝ) ∈ Ioo 0 P; exact Or.inr (h hr0.1 hr0.2 ha); exact Or.inl ha,
          fun h _ _ ha => h.elim (fun hn => absurd ha hn) id⟩
      rw [heq]
      refine ((measurableSet_Ioo.preimage (measurable_fst.add measurable_const)).compl).union ?_
      exact measurableSet_le
        (((hG_prim_m.comp ((measurable_fst.add measurable_const).prodMk measurable_snd)).sub hG_prim_m).sub
          (hg_m_meas.mul measurable_const)).abs measurable_const
    · have heq : {a : ℝ × ℝ | (r : ℝ) ≠ 0 → |(r : ℝ)| < ((k : ℝ) + 1)⁻¹ → a.1 + (r : ℝ) ∈ Ioo 0 P →
          |G_prim (a.1 + (r : ℝ), a.2) - G_prim a - g_m a * (r : ℝ)| ≤ ((m : ℝ) + 1)⁻¹ * |(r : ℝ)|} = univ := by
        ext a; simp only [mem_ofPred_eq, mem_univ, iff_true]
        intro h1 h2; exact absurd ⟨h1, h2⟩ hr0
      rw [heq]; exact MeasurableSet.univ
  have hae_S_leb : ∀ᵐ a ∂μ, a ∈ S_leb := by
    have hsw : ∀ᵐ p ∂((volume.restrict E).prod (volume.restrict (Ioc 0 P))), (p.2, p.1) ∈ S_leb := by
      have hms_sw : MeasurableSet {p : ℝ × ℝ | (p.2, p.1) ∈ S_leb} :=
        hS_leb_m.preimage (measurable_snd.prodMk measurable_fst)
      rw [Measure.ae_prod_iff_ae_ae hms_sw]
      filter_upwards [hae_E_good] with y hyG
      have hprop := hE_good_prop y hyG
      have hint_iv : IntervalIntegrable (fun t => g_m (t, y)) volume 0 P :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hP_pos.le).2 hprop.2.1
      have hldt := hint_iv.ae_hasDerivAt_integral
      have hIoo_ae : ∀ᵐ x ∂(volume.restrict (Ioc 0 P)), x ∈ Ioo 0 P := by
        rw [ae_restrict_iff' measurableSet_Ioc, ae_iff]
        have hsub : {x | ¬ (x ∈ Ioc 0 P → x ∈ Ioo 0 P)} ⊆ {P} := fun x hx => by
          simp only [mem_ofPred_eq, not_imp, mem_Ioc, mem_Ioo, not_and_or, not_lt] at hx
          exact le_antisymm hx.1.2 (hx.2.elim (fun h => absurd hx.1.1 (not_lt.2 h)) id)
        exact measure_mono_null hsub (measure_singleton P)
      filter_upwards [ae_restrict_of_ae hldt, hIoo_ae] with x hx_ldt hx_oo
      refine ⟨⟨hx_oo, hyG⟩, ?_⟩
      simp only [mem_iInter, mem_iUnion, mem_ofPred_eq]
      intro m
      have hhd_x : HasDerivAt (fun s => ∫ t in (0 : ℝ)..s, g_m (t, y)) (g_m (x, y)) x :=
        hx_ldt (by rw [uIcc_of_le hP_pos.le]; exact ⟨hx_oo.1.le, hx_oo.2.le⟩) 0
          (by rw [uIcc_of_le hP_pos.le]; exact ⟨le_rfl, hP_pos.le⟩)
      have hlim := hasDerivAt_iff_isLittleO.1 hhd_x
      have hbound := Asymptotics.isLittleO_iff.1 hlim (show (0 : ℝ) < ((m : ℝ) + 1)⁻¹ by positivity)
      rw [Metric.eventually_nhds_iff] at hbound
      obtain ⟨δm, hδm_pos, hδm⟩ := hbound
      obtain ⟨k, hk⟩ := exists_nat_gt (δm⁻¹)
      refine ⟨k, fun r hr0 hrlt _ => ?_⟩
      have hdist : dist (x + (r : ℝ)) x < δm := by
        rw [Real.dist_eq, add_sub_cancel_left]
        calc |(r : ℝ)| < ((k : ℝ) + 1)⁻¹ := hrlt
          _ < δm := by
              rw [inv_lt_comm₀ (by positivity) hδm_pos]; linarith
      have h1 := hδm hdist
      simp only [Real.norm_eq_abs, add_sub_cancel_left, smul_eq_mul] at h1
      dsimp only [G_prim]
      rwa [mul_comm (r : ℝ) (g_m (x, y))] at h1
    have hmp_swap : MeasurePreserving Prod.swap (volume.restrict (Ioc 0 P) |>.prod (volume.restrict E))
        ((volume.restrict E).prod (volume.restrict (Ioc 0 P))) := Measure.measurePreserving_swap
    exact hmp_swap.quasiMeasurePreserving.ae hsw
  have hS_leb_hd : ∀ a ∈ S_leb, HasDerivAt (fun x => F (x, a.2)) (g_m a) a.1 := by
    intro a ⟨⟨ha_oo, ha_Eg⟩, ha_q⟩
    have hprop := hE_good_prop a.2 ha_Eg
    have hint_iv : IntervalIntegrable (fun t => g_m (t, a.2)) volume 0 P :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hP_pos.le).2 hprop.2.1
    have hG_cont : ContinuousOn (fun s => G_prim (s, a.2)) (Icc 0 P) := fun s hs => by
      have h1 := intervalIntegral.continuousOn_primitive_interval' hint_iv (a := 0)
        (by rw [uIcc_of_le hP_pos.le]; exact ⟨le_rfl, hP_pos.le⟩)
      rw [uIcc_of_le hP_pos.le] at h1
      exact h1 s hs
    have hG_hd : HasDerivAt (fun s => G_prim (s, a.2)) (g_m a) a.1 := by
      rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
      intro c hc
      obtain ⟨m, hm⟩ := exists_nat_gt (c⁻¹)
      have hm_le : ((m : ℝ) + 1)⁻¹ ≤ c := by
        rw [inv_le_comm₀ (by positivity) hc]; linarith
      simp only [mem_iInter, mem_iUnion, mem_ofPred_eq] at ha_q
      obtain ⟨k, hk⟩ := ha_q m
      let δ₀ : ℝ := min ((k : ℝ) + 1)⁻¹ (min a.1 (P - a.1))
      have hδ₀_pos : 0 < δ₀ := lt_min (by positivity) (lt_min ha_oo.1 (sub_pos.2 ha_oo.2))
      rw [Metric.eventually_nhds_iff]
      refine ⟨δ₀, hδ₀_pos, fun s hs => ?_⟩
      rw [Real.dist_eq] at hs
      simp only [Real.norm_eq_abs, smul_eq_mul]
      by_cases hsa : s = a.1
      · subst hsa; simp
      · have hs_oo : s ∈ Ioo 0 P := ⟨by have := (abs_lt.1 (lt_of_lt_of_le hs (min_le_right _ _ |>.trans (min_le_left _ _)))).1; linarith,
          by have := (abs_lt.1 (lt_of_lt_of_le hs (min_le_right _ _ |>.trans (min_le_right _ _)))).2; linarith⟩
        have hle_m : |G_prim (s, a.2) - G_prim a - g_m a * (s - a.1)| ≤ ((m : ℝ) + 1)⁻¹ * |s - a.1| := by
          let Φs : ℝ → ℝ := fun t => |G_prim (a.1 + t, a.2) - G_prim a - g_m a * t| - ((m : ℝ) + 1)⁻¹ * |t|
          have hΦ_cont : ContinuousAt Φs (s - a.1) := by
            have hGc : ContinuousAt (fun u => G_prim (u, a.2)) s :=
              (hG_cont s ⟨hs_oo.1.le, hs_oo.2.le⟩).continuousAt (Icc_mem_nhds hs_oo.1 hs_oo.2)
            have hcomp : ContinuousAt (fun t => G_prim (a.1 + t, a.2)) (s - a.1) := by
              have hadd : ContinuousAt (fun t => a.1 + t) (s - a.1) := continuousAt_const.add continuousAt_id
              have heq : a.1 + (s - a.1) = s := by ring
              rw [← heq] at hGc
              exact hGc.comp hadd
            exact (((hcomp.sub continuousAt_const).sub (continuousAt_const.mul continuousAt_id)).abs).sub
              (continuousAt_const.mul continuousAt_id.abs)
          have hex_q : ∀ n : ℕ, ∃ r : ℚ, dist (r : ℝ) (s - a.1) < ((n : ℝ) + 1)⁻¹ := fun n => by
            obtain ⟨r, hr⟩ := Rat.denseRange_cast.exists_dist_lt (s - a.1) (show (0 : ℝ) < ((n : ℝ) + 1)⁻¹ by positivity)
            exact ⟨r, by rwa [dist_comm]⟩
          choose rn hrn_dist using hex_q
          have hrn_tend : Tendsto (fun n => (rn n : ℝ)) atTop (𝓝 (s - a.1)) := by
            rw [tendsto_iff_dist_tendsto_zero]
            exact squeeze_zero (fun _ => dist_nonneg) (fun n => (hrn_dist n).le)
              (tendsto_one_div_add_atTop_nhds_zero_nat.congr fun n => by rw [one_div])
          have hev_le : ∀ᶠ n in atTop, Φs (rn n : ℝ) ≤ 0 := by
            have hopen : IsOpen {t : ℝ | t ≠ 0 ∧ |t| < δ₀} :=
              isOpen_ne.inter (isOpen_lt continuous_abs continuous_const)
            have hmem : s - a.1 ∈ {t : ℝ | t ≠ 0 ∧ |t| < δ₀} := ⟨sub_ne_zero.2 hsa, hs⟩
            filter_upwards [hrn_tend.eventually (hopen.mem_nhds hmem)] with n ⟨hne, hlt_d⟩
            have hr_lt_k : |(rn n : ℝ)| < ((k : ℝ) + 1)⁻¹ := lt_of_lt_of_le hlt_d (min_le_left _ _)
            have hr_oo : a.1 + (rn n : ℝ) ∈ Ioo 0 P :=
              ⟨by have := (abs_lt.1 (lt_of_lt_of_le hlt_d (min_le_right _ _ |>.trans (min_le_left _ _)))).1; linarith,
               by have := (abs_lt.1 (lt_of_lt_of_le hlt_d (min_le_right _ _ |>.trans (min_le_right _ _)))).2; linarith⟩
            dsimp only [Φs]; linarith [hk (rn n) hne hr_lt_k hr_oo]
          have hlim_le : Φs (s - a.1) ≤ 0 :=
            le_of_tendsto (hΦ_cont.tendsto.comp hrn_tend) hev_le
          dsimp only [Φs] at hlim_le; rw [add_sub_cancel] at hlim_le; linarith
        rw [mul_comm (s - a.1) (g_m a)]
        exact hle_m.trans (mul_le_mul_of_nonneg_right hm_le (abs_nonneg _))
    have hev_eq : (fun x => F (x, a.2)) =ᶠ[𝓝 a.1] fun x => F (0, a.2) + G_prim (x, a.2) := by
      filter_upwards [Icc_mem_nhds ha_oo.1 ha_oo.2] with x hx
      have := hprop.2.2 x hx
      dsimp only [G_prim]; linarith
    exact ((hasDerivAt_const a.1 (F (0, a.2))).add hG_hd).congr_of_eventuallyEq hev_eq |>.congr_deriv (by ring)
  exact hae_S_leb.mono hS_leb_hd

/-- **Master Stage 3 theorem (Bare-`L²` pointwise identification of `∂_x T_Z q`):**
Given `Z` (`HasCReg (2πN) 2 δ Z`, `0 ≤ δ ≤ ε₀`), ANY `(2πN)`-periodic `q ∈ L²(cylμ)`, and any
sequence `qn` of `C^∞` `(2πN)`-periodic approximants with `‖qn k - q‖_{L²} ≤ 4^{-k}`:
1. For a.e. `a ∈ cylμ`, `x ↦ TcutRaw ϱ d lo hi Z q (x, a.2)` is differentiable at `a.1`;
2. `deriv_x (TcutRaw ϱ d lo hi Z q)` is integrable on `cylμ`;
3. `∫ |deriv_x (TcutRaw ϱ d lo hi Z (qn k)) a - deriv_x (TcutRaw ϱ d lo hi Z q) a| ∂μ → 0` as `k → ∞`! -/
private theorem ae_hasDerivAt_TcutRaw_of_smooth_approx (ϱ : GevreyBump) {lo hi N₀ : ℝ}
    (hlo : 0 < lo) (hlt : lo < hi) (hN₀ : 0 < N₀) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 8 ∧
      ∀ {N d : ℝ}, N₀ ≤ N → 4 * (hi + 1) ≤ d →
      ∀ {Z : ℝ × ℝ → ℝ} {δ : ℝ}, 0 ≤ δ → δ ≤ ε₀ → HasCReg (2 * π * N) 2 δ Z →
      ∀ {q : ℝ × ℝ → ℝ}, (∀ x y, q (x + 2 * π * N, y) = q (x, y)) →
        MemLp q 2 (cylμ (2 * π * N) lo hi) →
      ∀ {qn : ℕ → ℝ × ℝ → ℝ},
        (∀ k, ContDiff ℝ ∞ (qn k)) →
        (∀ k x y, qn k (x + 2 * π * N, y) = qn k (x, y)) →
        (∀ k, ∫ a, (qn k a - q a) ^ 2 ∂(cylμ (2 * π * N) lo hi) ≤ ((1 / 4 : ℝ) ^ k) ^ 2) →
        (∀ᵐ a ∂(cylμ (2 * π * N) lo hi),
          DifferentiableAt ℝ (fun x => TcutRaw ϱ d lo hi Z q (x, a.2)) a.1) ∧
        (∀ k, Integrable (fun a => deriv (fun x => TcutRaw ϱ d lo hi Z (qn k) (x, a.2)) a.1) (cylμ (2 * π * N) lo hi)) ∧
        Integrable (fun a => deriv (fun x => TcutRaw ϱ d lo hi Z q (x, a.2)) a.1) (cylμ (2 * π * N) lo hi) ∧
        Tendsto (fun k => ∫ a, |deriv (fun x => TcutRaw ϱ d lo hi Z (qn k) (x, a.2)) a.1 -
            deriv (fun x => TcutRaw ϱ d lo hi Z q (x, a.2)) a.1| ∂(cylμ (2 * π * N) lo hi)) atTop (𝓝 0) := by
  obtain ⟨C₀, ε₀, hC₀_pos, hε₀_pos, hε₀_le, hL2_sm⟩ := dx_TcutRaw_L2_smooth ϱ hlo hlt hN₀
  refine ⟨ε₀, hε₀_pos, hε₀_le, ?_⟩
  intro N d hN_ge hd Z δ hδ0 hδ hZ q hq_per hq_mem qn hqn_cd hqn_per hqn_err
  have hN_pos : 0 < N := lt_of_lt_of_le hN₀ hN_ge
  have hP_pos : 0 < 2 * π * N := by positivity
  let P : ℝ := 2 * π * N
  let E : Set ℝ := cylE lo hi
  have hE_meas : MeasurableSet E := cylE_measurableSet lo hi
  let μ : Measure (ℝ × ℝ) := cylμ P lo hi
  have : IsFiniteMeasure μ := isFiniteMeasure_cylμ hP_pos hlo hlt
  have hhi_pos : 0 < hi := hlo.trans hlt
  have hZ_val : ∀ p, |Z p| ≤ 1 / 4 := fun p => by
    have h0 := hZ.2.1 0 (by norm_num) p
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h0; linarith
  have hZ_lip : ∀ p z, |Z p - Z (p - z)| ≤ (1 / 2) * rad z := fun p z => by
    have h1 := abs_sub_le_global hδ0 hZ.1 hZ.2.1 p z
    calc |Z p - Z (p - z)| ≤ 2 * δ * min 1 (rad z) := h1
      _ ≤ 2 * (1 / 8) * rad z := mul_le_mul (by linarith) (min_le_right _ _) (le_min zero_le_one (rad_nonneg z)) (by positivity)
      _ ≤ (1 / 2) * rad z := by nlinarith [rad_nonneg z]
  obtain ⟨C_u, hCu_pos, hUnif⟩ := ae_TcutRaw_L2_unif_x ϱ hP_pos hlo hlt hd hZ.1.continuous hZ_val hZ_lip
  let Dk : ℕ → ℝ × ℝ → ℝ := fun k a => deriv (fun x => TcutRaw ϱ d lo hi Z (qn k) (x, a.2)) a.1
  have hqn_mem : ∀ k, MemLp (qn k) 2 μ := fun k => by
    obtain ⟨M₀, hM₀⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
      (s := Icc 0 P ×ˢ Icc (-hi) hi) (hqn_cd k).continuous.continuousOn
    refine (memLp_two_iff_integrable_sq (hqn_cd k).continuous.aestronglyMeasurable).2 ?_
    refine Integrable.of_bound ((hqn_cd k).continuous.aestronglyMeasurable.pow 2) (max M₀ 0 ^ 2) ?_
    have hcyl : ∀ᵐ a ∂μ, a ∈ Ioc 0 P ×ˢ E := by
      dsimp only [μ]; rw [cylμ_eq_restrict]
      exact ae_restrict_mem (measurableSet_Ioc.prod hE_meas)
    filter_upwards [hcyl] with a ha
    have ha' : a ∈ Icc 0 P ×ˢ Icc (-hi) hi := ⟨⟨ha.1.1.le, ha.1.2⟩, by
      rcases ha.2 with h | h <;> exact ⟨by linarith [h.1], by linarith [h.2]⟩⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ((by simpa [Real.norm_eq_abs] using hM₀ a ha' : |qn k a| ≤ M₀).trans (le_max_left _ _)) 2
  have hDk_L2 : ∀ k, AEStronglyMeasurable (Dk k) μ ∧ Integrable (fun a => Dk k a ^ 2) μ := fun k => by
    let Wk : ℝ := √(∫ a, qn k a ^ 2 ∂μ)
    have hWk : ∫ a, qn k a ^ 2 ∂μ ≤ Wk ^ 2 := by rw [Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
    have hr := (hL2_sm hN_ge hd hδ0 hδ hZ (Real.sqrt_nonneg _) (hqn_cd k) (hqn_per k) hWk).2
    exact ⟨hr.1, hr.2.1⟩
  have hDk_int : ∀ k, Integrable (Dk k) μ := fun k =>
    ((memLp_two_iff_integrable_sq (hDk_L2 k).1).2 (hDk_L2 k).2).integrable one_le_two
  -- Linearity of `TcutRaw` on smooth `qn (k+1) - qn k`:
  have hTcut_sub_sm : ∀ k, ∀ x, ∀ y ∈ E,
      TcutRaw ϱ d lo hi Z (fun p => qn (k + 1) p - qn k p) (x, y) =
        TcutRaw ϱ d lo hi Z (qn (k + 1)) (x, y) - TcutRaw ϱ d lo hi Z (qn k) (x, y) := fun k x y hy => by
    let q1 := cutoffY ϱ hi (qn (k + 1))
    let q0 := cutoffY ϱ hi (qn k)
    obtain ⟨hq1_cd, _, hq1_dxy, _, hq1_bdd⟩ := cutoffY_props ϱ hP_pos hlo hlt (hqn_cd (k + 1)) (hqn_per (k + 1))
    obtain ⟨hq0_cd, _, hq0_dxy, _, hq0_bdd⟩ := cutoffY_props ϱ hP_pos hlo hlt (hqn_cd k) (hqn_per k)
    obtain ⟨M1, hM1_nn, hM1⟩ := hq1_bdd 0
    obtain ⟨M0, hM0_nn, hM0⟩ := hq0_bdd 0
    have hq1_val : ∀ p, |q1 p| ≤ M1 := fun p => by have := hM1 p; rwa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at this
    have hq0_val : ∀ p, |q0 p| ≤ M0 := fun p => by have := hM0 p; rwa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at this
    have hq10_val : ∀ p, |q1 p - q0 p| ≤ M1 + M0 := fun p => (abs_sub _ _).trans (add_le_add (hq1_val p) (hq0_val p))
    have hEq_cut : ∀ f fCut : ℝ × ℝ → ℝ, (∀ p : ℝ × ℝ, |p.2| < 2 * hi → fCut p = f p) →
        TcutRaw ϱ d lo hi Z fCut (x, y) = TcutRaw ϱ d lo hi Z f (x, y) := fun f fCut hf => by
      unfold TcutRaw
      refine integral_congr_ae (Eventually.of_forall fun x' => ?_)
      refine setIntegral_congr_fun hE_meas fun y' hy' => ?_
      have hy'a : |y'| < 2 * hi := by rcases hy' with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact abs_lt.2 ⟨by linarith, by linarith⟩
      congr 1; exact hf (x', y') hy'a
    rw [← hEq_cut (fun p => qn (k + 1) p - qn k p) (fun p => q1 p - q0 p) (fun p hp => by
      simpa only [dxyAux_zero_zero] using congrArg₂ (· - ·) (hq1_dxy 0 0 p hp) (hq0_dxy 0 0 p hp)),
      ← hEq_cut (qn (k + 1)) q1 (fun p hp => by simpa only [dxyAux_zero_zero] using hq1_dxy 0 0 p hp),
      ← hEq_cut (qn k) q0 (fun p hp => by simpa only [dxyAux_zero_zero] using hq0_dxy 0 0 p hp)]
    rw [TcutRaw_eq_integral_shift ϱ hlo hlt hd (add_nonneg hM1_nn hM0_nn) hZ.1.continuous hZ_val hZ_lip
        (show Continuous (fun p => q1 p - q0 p) from hq1_cd.continuous.sub hq0_cd.continuous) hq10_val hy,
      TcutRaw_eq_integral_shift ϱ hlo hlt hd hM1_nn hZ.1.continuous hZ_val hZ_lip hq1_cd.continuous hq1_val hy,
      TcutRaw_eq_integral_shift ϱ hlo hlt hd hM0_nn hZ.1.continuous hZ_val hZ_lip hq0_cd.continuous hq0_val hy]
    let S : Set (ℝ × ℝ) := (univ : Set ℝ) ×ˢ Icc (-(2 * hi)) (2 * hi)
    have hS_meas : MeasurableSet S := MeasurableSet.univ.prod measurableSet_Icc
    let K_Z : ℝ × ℝ → ℝ := fun z => (2 * π)⁻¹ * ϱ.toFun (z.1 / d) * (1 / √(z.1 ^ 2 + (z.2 + (Z (x, y) - Z ((x, y) - z))) ^ 2))
    have hsh_int : ∀ (f : ℝ × ℝ → ℝ) (Mf : ℝ), 0 ≤ Mf → Continuous f → (∀ p, |f p| ≤ Mf) →
        IntegrableOn (fun z => K_Z z * Set.indicator ((univ : Set ℝ) ×ˢ E) f ((x, y) - z)) S volume := fun f Mf hMf hfc hfbd => by
      have hd_pos : 0 < d := by linarith
      let Bbox : Set (ℝ × ℝ) := Icc (-d) d ×ˢ Icc (-(2 * hi)) (2 * hi)
      have hdom : IntegrableOn (Set.indicator Bbox (fun z => (2 * π)⁻¹ * 2 * Mf * (rad z)⁻¹)) S volume :=
        ((integrable_indicator_iff (measurableSet_Icc.prod measurableSet_Icc)).2
          ((integrable_inv_rad_compact_strip hd_pos hhi_pos).const_mul _)).integrableOn
      have hm : Measurable (fun z : ℝ × ℝ => K_Z z * Set.indicator ((univ : Set ℝ) ×ˢ E) f ((x, y) - z)) :=
        (((measurable_const.mul (ϱ.smooth.continuous.measurable.comp (measurable_fst.div_const d))).mul
          (measurable_const.div (Real.continuous_sqrt.measurable.comp
            ((measurable_fst.pow_const 2).add
              ((measurable_snd.add (measurable_const.sub (hZ.1.continuous.measurable.comp (measurable_const.sub measurable_id)))).pow_const 2))))).mul
          ((hfc.measurable.indicator (MeasurableSet.univ.prod hE_meas)).comp (measurable_const.sub measurable_id)))
      have hae0 : ∀ᵐ z : ℝ × ℝ ∂(volume.restrict S), z ≠ (0, 0) :=
        ae_restrict_of_ae (mem_ae_iff.2 (by simp [Set.compl_ofPred, measure_singleton]))
      refine hdom.mono' hm.aestronglyMeasurable.restrict ?_
      filter_upwards [ae_restrict_mem hS_meas, hae0] with z hzS hne
      rw [Real.norm_eq_abs]
      by_cases hz1 : z.1 ∈ Icc (-d) d
      · rw [indicator_of_mem (show z ∈ Bbox from ⟨hz1, hzS.2⟩)]
        have hhalf := rad_perturb_ge_half (hZ_lip (x, y) z)
        have hrp := rad_pos hne
        have hsq_pos : 0 < √(z.1 ^ 2 + (z.2 + (Z (x, y) - Z ((x, y) - z))) ^ 2) := lt_of_lt_of_le (by positivity) hhalf
        have hinv : 1 / √(z.1 ^ 2 + (z.2 + (Z (x, y) - Z ((x, y) - z))) ^ 2) ≤ 2 * (rad z)⁻¹ := by
          rw [one_div, inv_le_iff_one_le_mul₀ hsq_pos]
          calc (1 : ℝ) = 2 * (rad z)⁻¹ * ((1 / 2) * rad z) := by field_simp [hrp.ne']
            _ ≤ 2 * (rad z)⁻¹ * √(z.1 ^ 2 + (z.2 + (Z (x, y) - Z ((x, y) - z))) ^ 2) :=
                mul_le_mul_of_nonneg_left hhalf (by positivity)
        have hfi : |Set.indicator ((univ : Set ℝ) ×ˢ E) f ((x, y) - z)| ≤ Mf := by
          by_cases hm' : (x, y) - z ∈ (univ : Set ℝ) ×ˢ E
          · rw [indicator_of_mem hm']; exact hfbd _
          · rw [indicator_of_notMem hm', abs_zero]; exact hMf
        dsimp only [K_Z]
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 * π)⁻¹),
          abs_of_nonneg (ϱ.range _).1, abs_of_nonneg (by positivity)]
        calc _ ≤ (2 * π)⁻¹ * 1 * (2 * (rad z)⁻¹) * Mf :=
              mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (ϱ.range _).2 (by positivity)) hinv (by positivity) (by positivity)) hfi (abs_nonneg _) (by positivity)
          _ = (2 * π)⁻¹ * 2 * Mf * (rad z)⁻¹ := by ring
      · rw [indicator_of_notMem (show z ∉ Bbox from fun h => hz1 h.1)]
        have hge1 : 1 ≤ |z.1 / d| := by
          rw [abs_div, abs_of_pos hd_pos, one_le_div hd_pos]
          by_contra hlt'; push Not at hlt'; exact hz1 (abs_le.1 hlt'.le)
        dsimp only [K_Z]; rw [gevreyBump_zero_of_ge_one ϱ hge1]; simp
    rw [← MeasureTheory.integral_sub (hsh_int q1 M1 hM1_nn hq1_cd.continuous hq1_val) (hsh_int q0 M0 hM0_nn hq0_cd.continuous hq0_val)]
    refine setIntegral_congr_fun hS_meas fun z _ => ?_
    dsimp only [K_Z]
    by_cases hm : (x, y) - z ∈ (univ : Set ℝ) ×ˢ E
    · rw [indicator_of_mem hm, indicator_of_mem hm, indicator_of_mem hm]; ring
    · rw [indicator_of_notMem hm, indicator_of_notMem hm, indicator_of_notMem hm]; ring
  have hDk_diff_L2 : ∀ k, ∫ a, (Dk (k + 1) a - Dk k a) ^ 2 ∂μ ≤ (2 * C₀ * (1 / 4 : ℝ) ^ k) ^ 2 := fun k => by
    have hdiff_L2 : ∫ a, (qn (k + 1) a - qn k a) ^ 2 ∂μ ≤ (2 * (1 / 4 : ℝ) ^ k) ^ 2 := by
      have hsub : (fun a => (qn (k + 1) a - qn k a) ^ 2) = fun a => ((qn (k + 1) a - q a) + (q a - qn k a)) ^ 2 := funext fun a => by ring
      have h1_m : AEStronglyMeasurable (fun a => qn (k + 1) a - q a) μ := (hqn_mem (k + 1)).aestronglyMeasurable.sub hq_mem.aestronglyMeasurable
      have h2_m : AEStronglyMeasurable (fun a => q a - qn k a) μ := hq_mem.aestronglyMeasurable.sub (hqn_mem k).aestronglyMeasurable
      have h1_sq : Integrable (fun a => (qn (k + 1) a - q a) ^ 2) μ :=
        (memLp_two_iff_integrable_sq h1_m).1 ((hqn_mem (k + 1)).sub hq_mem)
      have h2_sq : Integrable (fun a => (q a - qn k a) ^ 2) μ :=
        (memLp_two_iff_integrable_sq h2_m).1 (hq_mem.sub (hqn_mem k))
      have h1_le : ∫ a, (qn (k + 1) a - q a) ^ 2 ∂μ ≤ ((1 / 4 : ℝ) ^ k) ^ 2 :=
        (hqn_err (k + 1)).trans (pow_le_pow_left₀ (by positivity)
          (by rw [pow_succ]; linarith [show (0 : ℝ) ≤ (1 / 4 : ℝ) ^ k by positivity]) 2)
      have h2_le : ∫ a, (q a - qn k a) ^ 2 ∂μ ≤ ((1 / 4 : ℝ) ^ k) ^ 2 := by
        have heq : (fun a => (q a - qn k a) ^ 2) = fun a => (qn k a - q a) ^ 2 := funext fun a => by ring
        rw [heq]; exact hqn_err k
      have hadd := integral_sq_add_le (by positivity) (by positivity) h1_m h2_m h1_sq h2_sq h1_le h2_le
      rw [hsub]; exact hadd.2.trans_eq (by ring)
    have hsm := (hL2_sm hN_ge hd hδ0 hδ hZ (by positivity) ((hqn_cd (k + 1)).sub (hqn_cd k))
      (fun x y => by simp only [hqn_per (k + 1) x y, hqn_per k x y]) hdiff_L2).2
    have hae_cyl : ∀ᵐ a ∂μ, a ∈ Ioc 0 P ×ˢ E := by
      dsimp only [μ]; rw [cylμ_eq_restrict]
      exact ae_restrict_mem (measurableSet_Ioc.prod hE_meas)
    have hae_eq : (fun a => (Dk (k + 1) a - Dk k a) ^ 2) =ᵐ[μ]
        fun a => (deriv (fun x => TcutRaw ϱ d lo hi Z (fun p => qn (k + 1) p - qn k p) (x, a.2)) a.1) ^ 2 := by
      filter_upwards [hae_cyl] with a ha
      have heq_f : (fun x => TcutRaw ϱ d lo hi Z (fun p => qn (k + 1) p - qn k p) (x, a.2)) =
          fun x => TcutRaw ϱ d lo hi Z (qn (k + 1)) (x, a.2) - TcutRaw ϱ d lo hi Z (qn k) (x, a.2) :=
        funext fun x => hTcut_sub_sm k x a.2 ha.2
      rw [heq_f]
      have hd1 := (continuous_x_deriv_TcutRaw_smooth ϱ hP_pos hlo hlt hd hδ0 (hδ.trans hε₀_le) hZ (hqn_cd (k + 1)) (hqn_per (k + 1)) ha.2).2 a.1
      have hd0 := (continuous_x_deriv_TcutRaw_smooth ϱ hP_pos hlo hlt hd hδ0 (hδ.trans hε₀_le) hZ (hqn_cd k) (hqn_per k) ha.2).2 a.1
      have hdsub : HasDerivAt (fun x => TcutRaw ϱ d lo hi Z (qn (k + 1)) (x, a.2) - TcutRaw ϱ d lo hi Z (qn k) (x, a.2))
          (Dk (k + 1) a - Dk k a) a.1 := hd1.sub hd0
      rw [hdsub.deriv]
    rw [integral_congr_ae hae_eq]
    exact hsm.2.2.trans_eq (by ring)
  have hDk_diff_L1 : ∀ k, ∫ a, |Dk (k + 1) a - Dk k a| ∂μ ≤ (√(2 * P * (hi - lo)) * (2 * C₀)) * (1 / 4 : ℝ) ^ k := fun k => by
    have hsq : Integrable (fun a => (Dk (k + 1) a - Dk k a) ^ 2) μ :=
      (memLp_two_iff_integrable_sq ((hDk_L2 (k + 1)).1.sub (hDk_L2 k).1)).1
        (((memLp_two_iff_integrable_sq (hDk_L2 (k + 1)).1).2 (hDk_L2 (k + 1)).2).sub
          ((memLp_two_iff_integrable_sq (hDk_L2 k).1).2 (hDk_L2 k).2))
    exact ((integral_abs_le_of_integral_sq_le hP_pos hlo hlt (by positivity)
      ((hDk_L2 (k + 1)).1.sub (hDk_L2 k).1) hsq (hDk_diff_L2 k)).2).trans_eq (by ring)
  -- Apply Helper 1 (`telescoping_L1_limit_ae_y`)!
  obtain ⟨g_m, hg_m_meas, hg_m_int, hgm_tend, hae_y_gm⟩ :=
    telescoping_L1_limit_ae_y hP_pos hlo hlt (by positivity) hDk_int hDk_diff_L1
  -- Uniform-in-`x` convergence `TcutRaw d Z (qn k) (x, y) → TcutRaw d Z q (x, y)` for a.e. `y ∈ E`:
  have hUnif_q := hUnif hq_per hq_mem
  have hUnif_diff : ∀ k,
      let uk := fun p => qn k p - q p
      let Wk := fun y => ∫ p in Ioc 0 P ×ˢ E, uk p ^ 2 * |y - p.2| ^ (-(2 / 3 : ℝ))
      IntegrableOn Wk E volume ∧ (∀ y, 0 ≤ Wk y) ∧
      (∫ y in E, Wk y ≤ 6 * (2 * hi) ^ (1 / 3 : ℝ) * ((1 / 4 : ℝ) ^ k) ^ 2) ∧
      ∀ᵐ y ∂(volume.restrict E), ∀ x : ℝ,
        Integrable (fun p : ℝ × ℝ =>
          Gcut ϱ d (x - p.1, y - p.2 + Z (x, y) - Z p) * Set.indicator ((univ : Set ℝ) ×ˢ E) uk p) volume ∧
        TcutRaw ϱ d lo hi Z uk (x, y) =
          ∫ p : ℝ × ℝ, Gcut ϱ d (x - p.1, y - p.2 + Z (x, y) - Z p) * Set.indicator ((univ : Set ℝ) ×ˢ E) uk p ∧
        |TcutRaw ϱ d lo hi Z uk (x, y)| ≤ C_u * √(Wk y) := fun k => by
    have h1 := hUnif (u := fun p => qn k p - q p)
      (fun x y => by simp only [hqn_per k x y, hq_per x y]) ((hqn_mem k).sub hq_mem)
    exact ⟨h1.1, h1.2.1, h1.2.2.1.trans (mul_le_mul_of_nonneg_left (hqn_err k) (by positivity)), h1.2.2.2⟩
  have hUnif_qn : ∀ k, ∀ᵐ y ∂(volume.restrict E), ∀ x : ℝ,
      Integrable (fun p : ℝ × ℝ =>
        Gcut ϱ d (x - p.1, y - p.2 + Z (x, y) - Z p) * Set.indicator ((univ : Set ℝ) ×ˢ E) (qn k) p) volume ∧
      TcutRaw ϱ d lo hi Z (qn k) (x, y) =
        ∫ p : ℝ × ℝ, Gcut ϱ d (x - p.1, y - p.2 + Z (x, y) - Z p) * Set.indicator ((univ : Set ℝ) ×ˢ E) (qn k) p := fun k => by
    have h1 := (hUnif (hqn_per k) (hqn_mem k)).2.2.2
    filter_upwards [h1] with y hy x; exact ⟨(hy x).1, (hy x).2.1⟩
  let Wk_fn : ℕ → ℝ → ℝ := fun k y => ∫ p in Ioc 0 P ×ˢ E, (qn k p - q p) ^ 2 * |y - p.2| ^ (-(2 / 3 : ℝ))
  have hae_y_Wk0 : ∀ᵐ y ∂(volume.restrict E), Tendsto (fun k => Wk_fn k y) atTop (𝓝 0) := by
    have hW_sum : Summable (fun k => ∫ y in E, Wk_fn k y) := by
      have hgeom : Summable (fun k : ℕ => (6 * (2 * hi) ^ (1 / 3 : ℝ)) * (1 / 16 : ℝ) ^ k) :=
        (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
      refine Summable.of_nonneg_of_le (fun k => integral_nonneg fun y => (hUnif_diff k).2.1 y) (fun k => ?_) hgeom
      exact (hUnif_diff k).2.2.1.trans_eq (by rw [← pow_mul, mul_comm k 2, pow_mul]; norm_num)
    have hfin_W : ∑' k, ∫⁻ y in E, ENNReal.ofReal (Wk_fn k y) < ⊤ := by
      have heq : (∑' k, ∫⁻ y in E, ENNReal.ofReal (Wk_fn k y)) = ∑' k, ENNReal.ofReal (∫ y in E, Wk_fn k y) :=
        tsum_congr fun k => (ofReal_integral_eq_lintegral_ofReal (hUnif_diff k).1 (Eventually.of_forall (hUnif_diff k).2.1)).symm
      rw [heq, ← ENNReal.ofReal_tsum_of_nonneg (fun k => integral_nonneg fun y => (hUnif_diff k).2.1 y) hW_sum]
      exact ENNReal.ofReal_lt_top
    have hae_fin_W : ∀ᵐ y ∂(volume.restrict E), ∑' k, ENNReal.ofReal (Wk_fn k y) < ⊤ := by
      have hWk_aem : ∀ k, AEMeasurable (fun y => ENNReal.ofReal (Wk_fn k y)) (volume.restrict E) := fun k =>
        ENNReal.measurable_ofReal.comp_aemeasurable (hUnif_diff k).1.aestronglyMeasurable.aemeasurable
      have hmeas : AEMeasurable (fun y => ∑' k, ENNReal.ofReal (Wk_fn k y)) (volume.restrict E) := by
        have heq : (fun y => ∑' k, ENNReal.ofReal (Wk_fn k y)) = fun y => ⨆ K : ℕ, ∑ k ∈ Finset.range K, ENNReal.ofReal (Wk_fn k y) :=
          funext fun y => ENNReal.tsum_eq_iSup_nat
        rw [heq]; exact AEMeasurable.iSup fun K => Finset.aemeasurable_fun_sum _ fun k _ => hWk_aem k
      refine ae_lt_top' hmeas ?_
      rw [lintegral_tsum hWk_aem]
      exact hfin_W.ne
    filter_upwards [hae_fin_W] with y hy
    have hsum_y : Summable (fun k => Wk_fn k y) := by
      refine summable_of_sum_le (c := (∑' k, ENNReal.ofReal (Wk_fn k y)).toReal)
        (fun k => (hUnif_diff k).2.1 y) fun s => ?_
      have h1 : ENNReal.ofReal (∑ k ∈ s, Wk_fn k y) ≤ ∑' k, ENNReal.ofReal (Wk_fn k y) := by
        rw [ENNReal.ofReal_sum_of_nonneg (fun k _ => (hUnif_diff k).2.1 y)]
        exact sum_le_tsum s
      have h2 := ENNReal.toReal_mono hy.ne h1
      rwa [ENNReal.toReal_ofReal (Finset.sum_nonneg fun k _ => (hUnif_diff k).2.1 y)] at h2
    exact hsum_y.tendsto_atTop_zero
  have hae_y_ftc : ∀ᵐ y ∂(volume.restrict E),
      y ∈ E ∧ IntegrableOn (fun x => g_m (x, y)) (Ioc 0 P) volume ∧
      ∀ x ∈ Icc 0 P, TcutRaw ϱ d lo hi Z q (x, y) - TcutRaw ϱ d lo hi Z q (0, y) = ∫ t in (0 : ℝ)..x, g_m (t, y) := by
    have hall_diff : ∀ᵐ y ∂(volume.restrict E), ∀ k x,
        TcutRaw ϱ d lo hi Z (qn k) (x, y) - TcutRaw ϱ d lo hi Z q (x, y) =
          TcutRaw ϱ d lo hi Z (fun p => qn k p - q p) (x, y) ∧
        |TcutRaw ϱ d lo hi Z (fun p => qn k p - q p) (x, y)| ≤ C_u * √(Wk_fn k y) := by
      rw [ae_all_iff]
      intro k
      filter_upwards [hUnif_q.2.2.2, hUnif_qn k, (hUnif_diff k).2.2.2] with y hyq hyqn hydiff x
      refine ⟨?_, (hydiff x).2.2⟩
      rw [(hyqn x).2, (hyq x).2.1, (hydiff x).2.1, ← MeasureTheory.integral_sub (hyqn x).1 (hyq x).1]
      refine integral_congr_ae (Eventually.of_forall fun p => ?_)
      dsimp only [E]
      by_cases hm : p ∈ (univ : Set ℝ) ×ˢ cylE lo hi
      · rw [indicator_of_mem hm, indicator_of_mem hm, indicator_of_mem hm]; ring
      · rw [indicator_of_notMem hm, indicator_of_notMem hm, indicator_of_notMem hm]; ring
    filter_upwards [ae_restrict_mem hE_meas, hae_y_gm, hae_y_Wk0, hall_diff] with y hyE ⟨hgint, hL1⟩ hWk0 hdiff
    refine ⟨hyE, hgint, fun x hx => ?_⟩
    have hftc_k : ∀ k, TcutRaw ϱ d lo hi Z (qn k) (x, y) - TcutRaw ϱ d lo hi Z (qn k) (0, y) =
        ∫ t in (0 : ℝ)..x, Dk k (t, y) := fun k => by
      have hsm := continuous_x_deriv_TcutRaw_smooth ϱ hP_pos hlo hlt hd hδ0 (hδ.trans hε₀_le) hZ (hqn_cd k) (hqn_per k) hyE
      exact (intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ => hsm.2 t) (hsm.1.intervalIntegrable 0 x)).symm
    have hT_tend : ∀ s : ℝ, Tendsto (fun k => TcutRaw ϱ d lo hi Z (qn k) (s, y)) atTop (𝓝 (TcutRaw ϱ d lo hi Z q (s, y))) := fun s => by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hsr : Tendsto (fun k => C_u * √(Wk_fn k y)) atTop (𝓝 0) := by
        simpa [Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0 |>.comp hWk0).const_mul C_u
      refine squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_) hsr
      rw [Real.norm_eq_abs, (hdiff k s).1]; exact (hdiff k s).2
    have hI_tend : Tendsto (fun k => ∫ t in (0 : ℝ)..x, Dk k (t, y)) atTop (𝓝 (∫ t in (0 : ℝ)..x, g_m (t, y))) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_) hL1
      rw [intervalIntegral.integral_of_le hx.1, intervalIntegral.integral_of_le hx.1]
      have hDk_int_x : IntegrableOn (fun t => Dk k (t, y)) (Ioc 0 x) volume :=
        ((continuous_x_deriv_TcutRaw_smooth ϱ hP_pos hlo hlt hd hδ0 (hδ.trans hε₀_le) hZ (hqn_cd k) (hqn_per k) hyE).1.intervalIntegrable 0 x).1
      have hgm_int_x : IntegrableOn (fun t => g_m (t, y)) (Ioc 0 x) volume :=
        hgint.mono_set (Ioc_subset_Ioc_right hx.2)
      rw [← MeasureTheory.integral_sub hDk_int_x hgm_int_x, Real.norm_eq_abs]
      calc |∫ t in Ioc 0 x, (Dk k (t, y) - g_m (t, y))|
          ≤ ∫ t in Ioc 0 x, |Dk k (t, y) - g_m (t, y)| := MeasureTheory.abs_integral_le_integral_abs
        _ ≤ ∫ t in Ioc 0 P, |Dk k (t, y) - g_m (t, y)| := by
            have hDk_int_P : IntegrableOn (fun t => Dk k (t, y)) (Ioc 0 P) volume :=
              ((continuous_x_deriv_TcutRaw_smooth ϱ hP_pos hlo hlt hd hδ0 (hδ.trans hε₀_le) hZ (hqn_cd k) (hqn_per k) hyE).1.intervalIntegrable 0 P).1
            exact setIntegral_mono_set (hDk_int_P.sub hgint).abs (Eventually.of_forall fun _ => abs_nonneg _)
              (Eventually.of_forall fun t ht => Ioc_subset_Ioc_right hx.2 ht)
    have hL_tend := (hT_tend x).sub (hT_tend 0)
    have hL_eq : (fun k => TcutRaw ϱ d lo hi Z (qn k) (x, y) - TcutRaw ϱ d lo hi Z (qn k) (0, y)) =
        fun k => ∫ t in (0 : ℝ)..x, Dk k (t, y) := funext hftc_k
    rw [hL_eq] at hL_tend
    exact tendsto_nhds_unique hL_tend hI_tend
  -- Apply Helper 2 (`ae_hasDerivAt_of_ae_y_ftc`)!
  have hae_hd := ae_hasDerivAt_of_ae_y_ftc hP_pos hlo hlt hg_m_meas hae_y_ftc
  have hae_deriv_eq : (fun a => deriv (fun x => TcutRaw ϱ d lo hi Z q (x, a.2)) a.1) =ᵐ[μ] g_m :=
    hae_hd.mono fun a ha => ha.deriv
  refine ⟨hae_hd.mono fun a ha => ha.differentiableAt, hDk_int, hg_m_int.congr hae_deriv_eq.symm, ?_⟩
  refine hgm_tend.congr fun k => ?_
  refine integral_congr_ae (hae_deriv_eq.mono fun a ha => by dsimp only [Dk] at ha ⊢; rw [ha])

private lemma HmCylJ_of_forall_add_pos {P lo hi : ℝ} (m J : ℕ) {f : ℝ × ℝ → ℝ} {A : ℝ}
    (hA : 0 ≤ A) (h : ∀ ε > 0, HmCylJ P lo hi m J f (A + ε)) :
    HmCylJ P lo hi m J f A := by
  refine ⟨(h 1 zero_lt_one).1, ?_⟩
  have hne_top : hmSqCyl P lo hi m J f ≠ ⊤ :=
    (lt_of_le_of_lt (h 1 zero_lt_one).2 ENNReal.ofReal_lt_top).ne
  have hle_real : (hmSqCyl P lo hi m J f).toReal ≤ A ^ 2 := by
    refine le_of_forall_pos_le_add fun η hη => ?_
    let ε : ℝ := min 1 (η / (2 * A + 1))
    have hε_pos : 0 < ε := lt_min zero_lt_one (div_pos hη (by linarith))
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top (h ε hε_pos).2
    rw [ENNReal.toReal_ofReal (sq_nonneg _)] at h1
    have hε1 : ε ≤ 1 := min_le_left _ _
    have hε2 : ε * (2 * A + 1) ≤ η := by
      have hle := min_le_right 1 (η / (2 * A + 1))
      have hpos : 0 < 2 * A + 1 := by linarith
      exact (le_div_iff₀ hpos).1 hle
    have hsq : (A + ε) ^ 2 ≤ A ^ 2 + η := by nlinarith
    exact h1.trans hsq
  calc hmSqCyl P lo hi m J f
      = ENNReal.ofReal (hmSqCyl P lo hi m J f).toReal := (ENNReal.ofReal_toReal hne_top).symm
    _ ≤ ENNReal.ofReal (A ^ 2) := ENNReal.ofReal_le_ofReal hle_real

private lemma hasCReg_zero (P : ℝ) (k : ℕ) : HasCReg P k 0 (fun _ : ℝ × ℝ => (0 : ℝ)) := by
  refine ⟨contDiff_const, fun j _ p => ?_, fun _ => rfl⟩
  rw [iteratedFDeriv_zero_apply_zero, norm_zero]

/-- **Stage 3 Export 1 (`some d`, full `H^{m, J}` bound for `ZeroExtCyl q`):**
for `1 ≤ m`, `J ≤ m`, `Z ∈ C^{m+2}` small, and ANY `(2πN)`-periodic `ZeroExtCyl` `q ∈ H^{m, J}`:
`HmCylJ (2πN) lo hi m J (deriv_x (TcutRaw d Z q) - deriv_x (TcutRaw d 0 q)) (C * δ * A)`. -/
theorem dx_TcutRaw_sub_zero_zeroExt_HmJ (ϱ : GevreyBump) {lo hi N₀ : ℝ}
    (hlo : 0 < lo) (hlt : lo < hi) (hN₀ : 0 < N₀) {m : ℕ} (hm : 1 ≤ m) :
    ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧ ε ≤ 1 / 8 ∧
      ∀ {N d : ℝ}, N₀ ≤ N → 4 * (hi + 1) ≤ d →
      ∀ {Z : ℝ × ℝ → ℝ} {δ : ℝ}, 0 ≤ δ → δ ≤ ε →
        HasCReg (2 * π * N) (m + 2) δ Z →
      ∀ {q : ℝ × ℝ → ℝ} {A : ℝ} {J : ℕ}, 0 ≤ A → J ≤ m →
        (∀ a : ℝ × ℝ, q (a.1 + 2 * π * N, a.2) = q a) →
        ZeroExtCyl lo hi m q →
        HmCylJ (2 * π * N) lo hi m J q A →
        HmCylJ (2 * π * N) lo hi m J
          (fun a => deriv (fun x => TcutRaw ϱ d lo hi Z q (x, a.2)) a.1 -
                    deriv (fun x => TcutRaw ϱ d lo hi (fun _ => 0) q (x, a.2)) a.1)
          (C * δ * A) := by
  obtain ⟨C, ε₁, hC_pos, hε₁_pos, hε₁_le, hTest⟩ := dx_TcutRaw_sub_zero_isTest_HmJ ϱ hlo hlt hN₀ m
  obtain ⟨ε₂, hε₂_pos, hε₂_le, hApprox⟩ := ae_hasDerivAt_TcutRaw_of_smooth_approx ϱ hlo hlt hN₀
  refine ⟨C, min ε₁ ε₂, hC_pos, lt_min hε₁_pos hε₂_pos, (min_le_left _ _).trans hε₁_le, ?_⟩
  intro N d hN_ge hd Z δ hδ0 hδ hZ q A J hA hJ_le hq_per hq_ze hq_hm
  have hN_pos : 0 < N := lt_of_lt_of_le hN₀ hN_ge
  have hP_pos : 0 < 2 * π * N := by positivity
  let P : ℝ := 2 * π * N
  let μ : Measure (ℝ × ℝ) := cylμ P lo hi
  have : IsFiniteMeasure μ := isFiniteMeasure_cylμ hP_pos hlo hlt
  have hZ2 : HasCReg P 2 δ Z :=
    ⟨hZ.1.of_le (by exact_mod_cast (show (2 : ℕ) ≤ m + 2 by omega)),
     fun l hl => hZ.2.1 l (by omega), hZ.2.2⟩
  have hq_mem : MemLp q 2 μ := (hq_hm.memLp_two hP_pos hlo hlt hA).1
  obtain ⟨hq_int, g, hg_mem, hg_weak, hg_sum⟩ := (HmCylJ_iff_exists_weakDeriv hP_pos hlo hlt m J hA).1 hq_hm
  have hq_ae_g00 : q =ᵐ[μ] g 0 0 := by
    refine weakDeriv_unique hP_pos hlo hlt hq_mem (hg_mem 0 (Nat.zero_le m) 0 (Nat.zero_le _)) fun ψ hψ => ?_
    have h1 := hg_weak 0 (Nat.zero_le m) 0 (Nat.zero_le _) ψ hψ
    simpa only [dxyAux_zero_zero, Nat.add_zero, pow_zero, one_mul] using h1
  have hg_L2_each : ∀ i ≤ m, ∀ j ≤ min J (m - i), ∫ a, g i j a ^ 2 ∂μ ≤ A ^ 2 := fun i hi_le j hj_le => by
    have h1 : ∫ a, g i j a ^ 2 ∂μ ≤ ∑ j' ∈ Finset.range (min J (m - i) + 1), ∫ a, g i j' a ^ 2 ∂μ :=
      Finset.single_le_sum (f := fun j' => ∫ a, g i j' a ^ 2 ∂μ)
        (fun _ _ => integral_nonneg fun _ => sq_nonneg _) (Finset.mem_range.2 (Nat.lt_succ_of_le hj_le))
    have h2 : ∑ j' ∈ Finset.range (min J (m - i) + 1), ∫ a, g i j' a ^ 2 ∂μ ≤
        ∑ i' ∈ Finset.range (m + 1), ∑ j' ∈ Finset.range (min J (m - i') + 1), ∫ a, g i' j' a ^ 2 ∂μ :=
      Finset.single_le_sum (f := fun i' => ∑ j' ∈ Finset.range (min J (m - i') + 1), ∫ a, g i' j' a ^ 2 ∂μ)
        (fun _ _ => Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _)
        (Finset.mem_range.2 (Nat.lt_succ_of_le hi_le))
    exact (h1.trans h2).trans hg_sum
  refine HmCylJ_of_forall_add_pos m J (by positivity) fun η hη => ?_
  let τ : ℝ := η / (C * δ + 1)
  have hτ_pos : 0 < τ := div_pos hη (by positivity)
  have hex_qn : ∀ k : ℕ, ∃ u : ℝ × ℝ → ℝ, IsTestCyl P lo hi u ∧
      ∀ i ≤ m, ∀ j ≤ min J (m - i), ∫ a, (dxyAux i j u a - g i j a) ^ 2 ∂μ ≤ (min ((1 / 4 : ℝ) ^ k) τ) ^ 2 := fun k =>
    exists_test_HmJ_approx_of_zeroExt hP_pos hlo hlt hm J hq_int hq_per hq_ze hg_mem hg_weak
      (lt_min (by positivity) hτ_pos)
  choose qn hqn_test hqn_approx using hex_qn
  have hqn_err0 : ∀ k, ∫ a, (qn k a - q a) ^ 2 ∂μ ≤ ((1 / 4 : ℝ) ^ k) ^ 2 := fun k => by
    have h1 := hqn_approx k 0 (Nat.zero_le m) 0 (Nat.zero_le _)
    have heq : (fun a => (qn k a - q a) ^ 2) =ᵐ[μ] fun a => (dxyAux 0 0 (qn k) a - g 0 0 a) ^ 2 := by
      filter_upwards [hq_ae_g00] with a ha; rw [dxyAux_zero_zero, ha]
    rw [integral_congr_ae heq]
    exact h1.trans (pow_le_pow_left₀ (le_min (by positivity) hτ_pos.le) (min_le_left _ _) 2)
  have hZ_ap := hApprox hN_ge hd hδ0 (hδ.trans (min_le_right _ _)) hZ2 (fun x y => hq_per (x, y)) hq_mem
    (fun k => (hqn_test k).1) (fun k x y => (hqn_test k).2.1 x y) hqn_err0
  have h0_ap := hApprox hN_ge hd le_rfl hε₂_pos.le (hasCReg_zero P 2) (fun x y => hq_per (x, y)) hq_mem
    (fun k => (hqn_test k).1) (fun k x y => (hqn_test k).2.1 x y) hqn_err0
  have htend_sub : Tendsto (fun k => ∫ a, |(deriv (fun x => TcutRaw ϱ d lo hi Z (qn k) (x, a.2)) a.1 -
        deriv (fun x => TcutRaw ϱ d lo hi (fun _ => 0) (qn k) (x, a.2)) a.1) -
      (deriv (fun x => TcutRaw ϱ d lo hi Z q (x, a.2)) a.1 -
        deriv (fun x => TcutRaw ϱ d lo hi (fun _ => 0) q (x, a.2)) a.1)| ∂μ) atTop (𝓝 0) := by
    have hsum0 : Tendsto (fun k =>
        (∫ a, |deriv (fun x => TcutRaw ϱ d lo hi Z (qn k) (x, a.2)) a.1 -
            deriv (fun x => TcutRaw ϱ d lo hi Z q (x, a.2)) a.1| ∂μ) +
        (∫ a, |deriv (fun x => TcutRaw ϱ d lo hi (fun _ => 0) (qn k) (x, a.2)) a.1 -
            deriv (fun x => TcutRaw ϱ d lo hi (fun _ => 0) q (x, a.2)) a.1| ∂μ)) atTop (𝓝 0) := by
      simpa only [add_zero] using hZ_ap.2.2.2.add h0_ap.2.2.2
    refine squeeze_zero (fun _ => integral_nonneg fun _ => abs_nonneg _) (fun k => ?_) hsum0
    have h1 := ((hZ_ap.2.1 k).sub hZ_ap.2.2.1).abs
    have h2 := ((h0_ap.2.1 k).sub h0_ap.2.2.1).abs
    have h3 := (((hZ_ap.2.1 k).sub (h0_ap.2.1 k)).sub (hZ_ap.2.2.1.sub h0_ap.2.2.1)).abs
    simp only [Pi.sub_apply] at h1 h2 h3
    rw [← MeasureTheory.integral_add h1 h2]
    refine integral_mono h3 (h1.add h2) fun a => ?_
    dsimp only [Pi.add_apply]
    have htri : (deriv (fun x => TcutRaw ϱ d lo hi Z (qn k) (x, a.2)) a.1 -
          deriv (fun x => TcutRaw ϱ d lo hi (fun _ => 0) (qn k) (x, a.2)) a.1) -
        (deriv (fun x => TcutRaw ϱ d lo hi Z q (x, a.2)) a.1 -
          deriv (fun x => TcutRaw ϱ d lo hi (fun _ => 0) q (x, a.2)) a.1) =
        (deriv (fun x => TcutRaw ϱ d lo hi Z (qn k) (x, a.2)) a.1 -
          deriv (fun x => TcutRaw ϱ d lo hi Z q (x, a.2)) a.1) -
        (deriv (fun x => TcutRaw ϱ d lo hi (fun _ => 0) (qn k) (x, a.2)) a.1 -
          deriv (fun x => TcutRaw ϱ d lo hi (fun _ => 0) q (x, a.2)) a.1) := by ring
    rw [htri]; exact abs_sub _ _
  have hqn_hm_k : ∀ k, HmCylJ P lo hi m J
      (fun a => deriv (fun x => TcutRaw ϱ d lo hi Z (qn k) (x, a.2)) a.1 -
                deriv (fun x => TcutRaw ϱ d lo hi (fun _ => 0) (qn k) (x, a.2)) a.1)
      (C * δ * A + η) := fun k => by
    have hqn_L2 : ∀ i ≤ m, ∀ j ≤ min J (m - i), ∫ a, dxyAux i j (qn k) a ^ 2 ∂μ ≤ (A + τ) ^ 2 := by
      intro i hi_le j hj_le
      have hsub : (fun a => dxyAux i j (qn k) a ^ 2) = fun a => ((dxyAux i j (qn k) a - g i j a) + g i j a) ^ 2 :=
        funext fun a => by ring
      have hd_cont : Continuous (dxyAux i j (qn k)) := by
        let e : Fin (i + j) → ℝ × ℝ := fun s => if (s : ℕ) < i then (1, 0) else (0, 1)
        exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin (i + j) => ℝ × ℝ) ℝ e).continuous.comp
          ((hqn_test k).1.continuous_iteratedFDeriv (by simp))
      have hd_mem : MemLp (dxyAux i j (qn k)) 2 μ := by
        obtain ⟨M₀, hM₀⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
          (s := Icc 0 P ×ˢ Icc (-hi) hi) hd_cont.continuousOn
        refine MemLp.of_bound hd_cont.aestronglyMeasurable (max M₀ 0) ?_
        dsimp only [μ]; rw [cylμ_eq_restrict]
        filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (cylE_measurableSet lo hi))] with a ha
        have ha' : a ∈ Icc 0 P ×ˢ Icc (-hi) hi := ⟨⟨ha.1.1.le, ha.1.2⟩, by
          rcases ha.2 with h | h <;> exact ⟨by linarith [h.1], by linarith [h.2]⟩⟩
        exact (hM₀ a ha').trans (le_max_left _ _)
      have h1_m := (hd_mem.sub (hg_mem i hi_le j hj_le)).aestronglyMeasurable
      have h2_m := (hg_mem i hi_le j hj_le).aestronglyMeasurable
      have h1_sq := (memLp_two_iff_integrable_sq h1_m).1 (hd_mem.sub (hg_mem i hi_le j hj_le))
      have h2_sq := (memLp_two_iff_integrable_sq h2_m).1 (hg_mem i hi_le j hj_le)
      have h1_le : ∫ a, (dxyAux i j (qn k) a - g i j a) ^ 2 ∂μ ≤ τ ^ 2 :=
        (hqn_approx k i hi_le j hj_le).trans (pow_le_pow_left₀ (le_min (by positivity) hτ_pos.le) (min_le_right _ _) 2)
      have hadd := integral_sq_add_le hτ_pos.le hA h1_m h2_m h1_sq h2_sq h1_le (hg_L2_each i hi_le j hj_le)
      rw [hsub]; exact hadd.2.trans_eq (by ring)
    have hres := hTest hN_ge hd hδ0 (hδ.trans (min_le_left _ _)) hZ (add_nonneg hA hτ_pos.le) hJ_le (hqn_test k) hqn_L2
    refine HmCylJ_mono_A (by positivity) ?_ hres
    have hmul_le : C * δ * τ ≤ η := by
      dsimp only [τ]
      calc C * δ * (η / (C * δ + 1)) = η * ((C * δ) / (C * δ + 1)) := by ring
        _ ≤ η * 1 := mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).2 (by linarith)) hη.le
        _ = η := mul_one η
    linarith
  exact HmCylJ_of_tendsto_L1 hP_pos hlo hlt m J (hZ_ap.2.2.1.sub h0_ap.2.2.1) htend_sub hqn_hm_k

/-- **Stage 3 Export 2 (`some d`, horizontal `H^{i, 0}` bound with NO boundary condition):**
for `i ≤ m`, `Z ∈ C^{m+2}` small, and ANY `(2πN)`-periodic `q ∈ H^{i, 0}`:
`HmCylJ (2πN) lo hi i 0 (deriv_x (TcutRaw d Z q) - deriv_x (TcutRaw d 0 q)) (C * δ * A)`. -/
theorem dx_TcutRaw_sub_zero_horizontal_Hm0 (ϱ : GevreyBump) {lo hi N₀ : ℝ}
    (hlo : 0 < lo) (hlt : lo < hi) (hN₀ : 0 < N₀) (m : ℕ) :
    ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧ ε ≤ 1 / 8 ∧
      ∀ {N d : ℝ}, N₀ ≤ N → 4 * (hi + 1) ≤ d →
      ∀ {Z : ℝ × ℝ → ℝ} {δ : ℝ}, 0 ≤ δ → δ ≤ ε →
        HasCReg (2 * π * N) (m + 2) δ Z →
      ∀ {q : ℝ × ℝ → ℝ} {A : ℝ} {i : ℕ}, 0 ≤ A → i ≤ m →
        (∀ a : ℝ × ℝ, q (a.1 + 2 * π * N, a.2) = q a) →
        HmCylJ (2 * π * N) lo hi i 0 q A →
        HmCylJ (2 * π * N) lo hi i 0
          (fun a => deriv (fun x => TcutRaw ϱ d lo hi Z q (x, a.2)) a.1 -
                    deriv (fun x => TcutRaw ϱ d lo hi (fun _ => 0) q (x, a.2)) a.1)
          (C * δ * A) := by
  obtain ⟨C, ε₁, hC_pos, hε₁_pos, hε₁_le, hSm⟩ := dx_TcutRaw_sub_zero_smooth_Hm0 ϱ hlo hlt hN₀ m
  obtain ⟨ε₂, hε₂_pos, hε₂_le, hApprox⟩ := ae_hasDerivAt_TcutRaw_of_smooth_approx ϱ hlo hlt hN₀
  refine ⟨C, min ε₁ ε₂, hC_pos, lt_min hε₁_pos hε₂_pos, (min_le_left _ _).trans hε₁_le, ?_⟩
  intro N d hN_ge hd Z δ hδ0 hδ hZ q A i hA hi_le hq_per hq_hm
  have hN_pos : 0 < N := lt_of_lt_of_le hN₀ hN_ge
  have hP_pos : 0 < 2 * π * N := by positivity
  let P : ℝ := 2 * π * N
  let μ : Measure (ℝ × ℝ) := cylμ P lo hi
  have : IsFiniteMeasure μ := isFiniteMeasure_cylμ hP_pos hlo hlt
  have hZ2 : HasCReg P 2 δ Z :=
    ⟨hZ.1.of_le (by exact_mod_cast (show (2 : ℕ) ≤ m + 2 by omega)),
     fun l hl => hZ.2.1 l (by omega), hZ.2.2⟩
  have hq_mem : MemLp q 2 μ := (hq_hm.memLp_two hP_pos hlo hlt hA).1
  obtain ⟨hq_int, g, hg_mem, hg_weak, hg_sum⟩ := (HmCylJ_iff_exists_weakDeriv hP_pos hlo hlt i 0 hA).1 hq_hm
  have hq_ae_g00 : q =ᵐ[μ] g 0 0 := by
    refine weakDeriv_unique hP_pos hlo hlt hq_mem (hg_mem 0 (Nat.zero_le i) 0 (Nat.zero_le _)) fun ψ hψ => ?_
    have h1 := hg_weak 0 (Nat.zero_le i) 0 (Nat.zero_le _) ψ hψ
    simpa only [dxyAux_zero_zero, Nat.add_zero, pow_zero, one_mul] using h1
  have hg_L2_each : ∀ l ≤ i, ∫ a, g l 0 a ^ 2 ∂μ ≤ A ^ 2 := fun l hl => by
    have h1 : ∫ a, g l 0 a ^ 2 ∂μ ≤ ∑ j' ∈ Finset.range (min 0 (i - l) + 1), ∫ a, g l j' a ^ 2 ∂μ :=
      Finset.single_le_sum (f := fun j' => ∫ a, g l j' a ^ 2 ∂μ)
        (fun _ _ => integral_nonneg fun _ => sq_nonneg _) (Finset.mem_range.2 (Nat.zero_lt_succ _))
    have h2 : ∑ j' ∈ Finset.range (min 0 (i - l) + 1), ∫ a, g l j' a ^ 2 ∂μ ≤
        ∑ l' ∈ Finset.range (i + 1), ∑ j' ∈ Finset.range (min 0 (i - l') + 1), ∫ a, g l' j' a ^ 2 ∂μ :=
      Finset.single_le_sum (f := fun l' => ∑ j' ∈ Finset.range (min 0 (i - l') + 1), ∫ a, g l' j' a ^ 2 ∂μ)
        (fun _ _ => Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _)
        (Finset.mem_range.2 (Nat.lt_succ_of_le hl))
    exact (h1.trans h2).trans hg_sum
  refine HmCylJ_of_forall_add_pos i 0 (by positivity) fun η hη => ?_
  let τ : ℝ := η / (C * δ + 1)
  have hτ_pos : 0 < τ := div_pos hη (by positivity)
  have hex_qn : ∀ k : ℕ, ∃ u : ℝ × ℝ → ℝ, ContDiff ℝ ∞ u ∧ (∀ x y, u (x + P, y) = u (x, y)) ∧
      ∀ l ≤ i, ∀ j ≤ min 0 (i - l), ∫ a, (dxyAux l j u a - g l j a) ^ 2 ∂μ ≤ (min ((1 / 4 : ℝ) ^ k) τ) ^ 2 := fun k =>
    exists_smooth_HmJ_approx hP_pos hlo hlt i 0 hq_int hg_mem hg_weak (lt_min (by positivity) hτ_pos)
  choose qn hqn_cd hqn_per hqn_approx using hex_qn
  have hqn_err0 : ∀ k, ∫ a, (qn k a - q a) ^ 2 ∂μ ≤ ((1 / 4 : ℝ) ^ k) ^ 2 := fun k => by
    have h1 := hqn_approx k 0 (Nat.zero_le i) 0 (Nat.zero_le _)
    have heq : (fun a => (qn k a - q a) ^ 2) =ᵐ[μ] fun a => (dxyAux 0 0 (qn k) a - g 0 0 a) ^ 2 := by
      filter_upwards [hq_ae_g00] with a ha; rw [dxyAux_zero_zero, ha]
    rw [integral_congr_ae heq]
    exact h1.trans (pow_le_pow_left₀ (le_min (by positivity) hτ_pos.le) (min_le_left _ _) 2)
  have hZ_ap := hApprox hN_ge hd hδ0 (hδ.trans (min_le_right _ _)) hZ2 (fun x y => hq_per (x, y)) hq_mem
    hqn_cd hqn_per hqn_err0
  have h0_ap := hApprox hN_ge hd le_rfl hε₂_pos.le (hasCReg_zero P 2) (fun x y => hq_per (x, y)) hq_mem
    hqn_cd hqn_per hqn_err0
  have htend_sub : Tendsto (fun k => ∫ a, |(deriv (fun x => TcutRaw ϱ d lo hi Z (qn k) (x, a.2)) a.1 -
        deriv (fun x => TcutRaw ϱ d lo hi (fun _ => 0) (qn k) (x, a.2)) a.1) -
      (deriv (fun x => TcutRaw ϱ d lo hi Z q (x, a.2)) a.1 -
        deriv (fun x => TcutRaw ϱ d lo hi (fun _ => 0) q (x, a.2)) a.1)| ∂μ) atTop (𝓝 0) := by
    have hsum0 : Tendsto (fun k =>
        (∫ a, |deriv (fun x => TcutRaw ϱ d lo hi Z (qn k) (x, a.2)) a.1 -
            deriv (fun x => TcutRaw ϱ d lo hi Z q (x, a.2)) a.1| ∂μ) +
        (∫ a, |deriv (fun x => TcutRaw ϱ d lo hi (fun _ => 0) (qn k) (x, a.2)) a.1 -
            deriv (fun x => TcutRaw ϱ d lo hi (fun _ => 0) q (x, a.2)) a.1| ∂μ)) atTop (𝓝 0) := by
      simpa only [add_zero] using hZ_ap.2.2.2.add h0_ap.2.2.2
    refine squeeze_zero (fun _ => integral_nonneg fun _ => abs_nonneg _) (fun k => ?_) hsum0
    have h1 := ((hZ_ap.2.1 k).sub hZ_ap.2.2.1).abs
    have h2 := ((h0_ap.2.1 k).sub h0_ap.2.2.1).abs
    have h3 := (((hZ_ap.2.1 k).sub (h0_ap.2.1 k)).sub (hZ_ap.2.2.1.sub h0_ap.2.2.1)).abs
    simp only [Pi.sub_apply] at h1 h2 h3
    rw [← MeasureTheory.integral_add h1 h2]
    refine integral_mono h3 (h1.add h2) fun a => ?_
    dsimp only [Pi.add_apply]
    have htri : (deriv (fun x => TcutRaw ϱ d lo hi Z (qn k) (x, a.2)) a.1 -
          deriv (fun x => TcutRaw ϱ d lo hi (fun _ => 0) (qn k) (x, a.2)) a.1) -
        (deriv (fun x => TcutRaw ϱ d lo hi Z q (x, a.2)) a.1 -
          deriv (fun x => TcutRaw ϱ d lo hi (fun _ => 0) q (x, a.2)) a.1) =
        (deriv (fun x => TcutRaw ϱ d lo hi Z (qn k) (x, a.2)) a.1 -
          deriv (fun x => TcutRaw ϱ d lo hi Z q (x, a.2)) a.1) -
        (deriv (fun x => TcutRaw ϱ d lo hi (fun _ => 0) (qn k) (x, a.2)) a.1 -
          deriv (fun x => TcutRaw ϱ d lo hi (fun _ => 0) q (x, a.2)) a.1) := by ring
    rw [htri]; exact abs_sub _ _
  have hqn_hm_k : ∀ k, HmCylJ P lo hi i 0
      (fun a => deriv (fun x => TcutRaw ϱ d lo hi Z (qn k) (x, a.2)) a.1 -
                deriv (fun x => TcutRaw ϱ d lo hi (fun _ => 0) (qn k) (x, a.2)) a.1)
      (C * δ * A + η) := fun k => by
    have hqn_L2 : ∀ l ≤ i, ∫ a, dxyAux l 0 (qn k) a ^ 2 ∂μ ≤ (A + τ) ^ 2 := by
      intro l hl
      have hsub : (fun a => dxyAux l 0 (qn k) a ^ 2) = fun a => ((dxyAux l 0 (qn k) a - g l 0 a) + g l 0 a) ^ 2 :=
        funext fun a => by ring
      have hd_cont : Continuous (dxyAux l 0 (qn k)) := by
        let e : Fin (l + 0) → ℝ × ℝ := fun s => if (s : ℕ) < l then (1, 0) else (0, 1)
        exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin (l + 0) => ℝ × ℝ) ℝ e).continuous.comp
          ((hqn_cd k).continuous_iteratedFDeriv (by simp))
      have hd_mem : MemLp (dxyAux l 0 (qn k)) 2 μ := by
        obtain ⟨M₀, hM₀⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
          (s := Icc 0 P ×ˢ Icc (-hi) hi) hd_cont.continuousOn
        refine MemLp.of_bound hd_cont.aestronglyMeasurable (max M₀ 0) ?_
        dsimp only [μ]; rw [cylμ_eq_restrict]
        filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (cylE_measurableSet lo hi))] with a ha
        have ha' : a ∈ Icc 0 P ×ˢ Icc (-hi) hi := ⟨⟨ha.1.1.le, ha.1.2⟩, by
          rcases ha.2 with h | h <;> exact ⟨by linarith [h.1], by linarith [h.2]⟩⟩
        exact (hM₀ a ha').trans (le_max_left _ _)
      have h1_m := (hd_mem.sub (hg_mem l hl 0 (Nat.zero_le _))).aestronglyMeasurable
      have h2_m := (hg_mem l hl 0 (Nat.zero_le _)).aestronglyMeasurable
      have h1_sq := (memLp_two_iff_integrable_sq h1_m).1 (hd_mem.sub (hg_mem l hl 0 (Nat.zero_le _)))
      have h2_sq := (memLp_two_iff_integrable_sq h2_m).1 (hg_mem l hl 0 (Nat.zero_le _))
      have h1_le : ∫ a, (dxyAux l 0 (qn k) a - g l 0 a) ^ 2 ∂μ ≤ τ ^ 2 :=
        (hqn_approx k l hl 0 (Nat.zero_le _)).trans (pow_le_pow_left₀ (le_min (by positivity) hτ_pos.le) (min_le_right _ _) 2)
      have hadd := integral_sq_add_le hτ_pos.le hA h1_m h2_m h1_sq h2_sq h1_le (hg_L2_each l hl)
      rw [hsub]; exact hadd.2.trans_eq (by ring)
    have hres := hSm hN_ge hd hδ0 (hδ.trans (min_le_left _ _)) hZ (add_nonneg hA hτ_pos.le) hi_le
      (hqn_cd k) (hqn_per k) hqn_L2
    refine HmCylJ_mono_A (by positivity) ?_ hres
    have hmul_le : C * δ * τ ≤ η := by
      dsimp only [τ]
      calc C * δ * (η / (C * δ + 1)) = η * ((C * δ) / (C * δ + 1)) := by ring
        _ ≤ η * 1 := mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).2 (by linarith)) hη.le
        _ = η := mul_one η
    linarith
  exact HmCylJ_of_tendsto_L1 hP_pos hlo hlt i 0 (hZ_ap.2.2.1.sub h0_ap.2.2.1) htend_sub hqn_hm_k

/-! ### Section 4: `some d → none` Tail Limit & Final Exports for `Graphs.lean` -/

/-- Raw `∂_x T_Z q` operator on `ℝ × cylE lo hi` (matching `SQG.dxT ϱ k 1 P Z q a`). -/
def dxT_raw (ϱ : GevreyBump) (k : Option ℝ) (lo hi : ℝ) (Z q : ℝ × ℝ → ℝ) (a : ℝ × ℝ) : ℝ :=
  match k with
  | some d => deriv (fun x => TcutRaw ϱ d lo hi Z q (x, a.2)) a.1
  | none => limUnder atTop (fun d : ℝ => deriv (fun x => TcutRaw ϱ d lo hi Z q (x, a.2)) a.1)

/-- Elementary `L¹` tail integration over `ℝ × cylE lo hi` for a `P`-periodic `L¹(cyl)` function
`u_rep`: gives integrability for compact-in-`x` cutoffs AND the `O(J₁ / R)` inverse-square tail bound
for `|a₀ - p.1| > R` (uniformly in `a₀ ∈ ℝ`, for `R ≥ 4`). -/
private lemma periodic_tail_L1_bound {P lo hi : ℝ} (hP : 0 < P) (_hlo : 0 < lo) (_hlt : lo < hi)
    {u_rep : ℝ × ℝ → ℝ} (hu_m : Measurable u_rep)
    (hu_per : ∀ (m : ℤ) (p : ℝ × ℝ), u_rep (p.1 + m * P, p.2) = u_rep p)
    (hu_int : IntegrableOn u_rep (Ioc 0 P ×ˢ cylE lo hi) volume) (a₀ : ℝ) :
    let E : Set ℝ := cylE lo hi
    let J₁ : ℝ := ∫ p in Ioc 0 P ×ˢ E, |u_rep p|
    (∀ R : ℝ, 0 < R →
      IntegrableOn (fun p : ℝ × ℝ => (if |a₀ - p.1| ≤ R then (2 * π)⁻¹ * 2 else 0) * |u_rep p|)
        ((univ : Set ℝ) ×ˢ E) volume) ∧
    (∀ R : ℝ, 4 ≤ R →
      IntegrableOn (fun p : ℝ × ℝ => (if |a₀ - p.1| ≤ R then 0 else (|a₀ - p.1| ^ 2)⁻¹) * |u_rep p|)
        ((univ : Set ℝ) ×ˢ E) volume ∧
      ∫ p in (univ : Set ℝ) ×ˢ E, (if |a₀ - p.1| ≤ R then 0 else (|a₀ - p.1| ^ 2)⁻¹) * |u_rep p| ≤
        (12 / P + 1) * J₁ / R) := by
  let E : Set ℝ := cylE lo hi
  have hE_meas : MeasurableSet E := cylE_measurableSet lo hi
  let J₁ : ℝ := ∫ p in Ioc 0 P ×ˢ E, |u_rep p|
  have hJ₁_nn : 0 ≤ J₁ := integral_nonneg fun _ => abs_nonneg _
  have hcell_int : ∀ m : ℤ,
      IntegrableOn (fun p => |u_rep p|) (Ioc (m * P) ((m + 1) * P) ×ˢ E) volume ∧
      ∫ p in Ioc (m * P) ((m + 1) * P) ×ˢ E, |u_rep p| = J₁ := fun m => by
    have hmp : MeasurePreserving (fun p : ℝ × ℝ => (p.1 + m * P, p.2)) volume volume := by
      have heq : (fun p : ℝ × ℝ => (p.1 + m * P, p.2)) = fun p => p + (m * P, (0 : ℝ)) := by ext p <;> simp
      rw [heq]; exact measurePreserving_add_right volume (m * P, (0 : ℝ))
    have hpre : (fun p : ℝ × ℝ => (p.1 + m * P, p.2)) ⁻¹' (Ioc (m * P) ((m + 1) * P) ×ˢ E) = Ioc 0 P ×ˢ E := by
      ext ⟨s, t⟩; simp only [mem_preimage, mem_prod, mem_Ioc]
      constructor <;> rintro ⟨⟨h1, h2⟩, hy⟩ <;> exact ⟨⟨by linarith, by linarith⟩, hy⟩
    have heq_f : (fun p : ℝ × ℝ => (p.1 + m * P, p.2)) = (Homeomorph.addRight (m * P, (0 : ℝ))) := by ext p <;> simp
    have hemb : MeasurableEmbedding (fun p : ℝ × ℝ => (p.1 + m * P, p.2)) := by
      rw [heq_f]; exact (Homeomorph.addRight (m * P, (0 : ℝ))).isClosedEmbedding.measurableEmbedding
    have hint : IntegrableOn (fun p => |u_rep p|) (Ioc (m * P) ((m + 1) * P) ×ˢ E) volume := by
      refine (hmp.integrableOn_comp_preimage hemb).1 ?_
      rw [hpre]
      have hu_abs : IntegrableOn (fun p => |u_rep p|) (Ioc 0 P ×ˢ E) volume := hu_int.abs
      exact hu_abs.congr_fun (fun p _ => by dsimp only [Function.comp_apply]; rw [hu_per m p]) (measurableSet_Ioc.prod hE_meas)
    have hval := hmp.setIntegral_preimage_emb hemb (fun p => |u_rep p|) (Ioc (m * P) ((m + 1) * P) ×ˢ E)
    rw [hpre] at hval
    have hval2 : ∫ p in Ioc 0 P ×ˢ E, |u_rep (p.1 + m * P, p.2)| = J₁ :=
      setIntegral_congr_fun (measurableSet_Ioc.prod hE_meas) fun p _ => by rw [hu_per m p]
    exact ⟨hint, by rw [← hval, hval2]⟩
  have hshift_le : ∀ x₀ : ℝ,
      IntegrableOn (fun p => |u_rep p|) (Ioc x₀ (x₀ + P) ×ˢ E) volume ∧
      ∫ p in Ioc x₀ (x₀ + P) ×ˢ E, |u_rep p| ≤ 2 * J₁ := fun x₀ => by
    let m₀ : ℤ := ⌊x₀ / P⌋
    have hsub : Ioc x₀ (x₀ + P) ×ˢ E ⊆
        (Ioc (m₀ * P) ((m₀ + 1) * P) ×ˢ E) ∪ (Ioc ((m₀ + 1) * P) ((m₀ + 2) * P) ×ˢ E) := by
      intro ⟨s, t⟩ ⟨⟨hs1, hs2⟩, ht⟩
      have hfl1 : (m₀ : ℝ) * P ≤ x₀ := (le_div_iff₀ hP).1 (Int.floor_le (x₀ / P))
      have hfl2 : x₀ < ((m₀ : ℝ) + 1) * P := (div_lt_iff₀ hP).1 (Int.lt_floor_add_one (x₀ / P))
      by_cases hmid : s ≤ ((m₀ : ℝ) + 1) * P
      · exact Or.inl ⟨⟨by linarith, hmid⟩, ht⟩
      · push Not at hmid
        exact Or.inr ⟨⟨hmid, by linarith⟩, ht⟩
    have hc0 := hcell_int m₀
    have hc1 := hcell_int (m₀ + 1)
    have hc1' : IntegrableOn (fun p => |u_rep p|) (Ioc ((m₀ + 1 : ℝ) * P) ((m₀ + 2 : ℝ) * P) ×ˢ E) volume ∧
        ∫ p in Ioc ((m₀ + 1 : ℝ) * P) ((m₀ + 2 : ℝ) * P) ×ˢ E, |u_rep p| = J₁ := by
      convert hc1 using 2 <;> push_cast <;> ring_nf
    have hunion_int := hc0.1.union hc1'.1
    refine ⟨hunion_int.mono_set hsub, ?_⟩
    have h1 : ∫ p in Ioc x₀ (x₀ + P) ×ˢ E, |u_rep p| ≤
        ∫ p in (Ioc (m₀ * P) ((m₀ + 1) * P) ×ˢ E) ∪ (Ioc ((m₀ + 1) * P) ((m₀ + 2) * P) ×ˢ E), |u_rep p| :=
      setIntegral_mono_set hunion_int (Eventually.of_forall fun _ => abs_nonneg _)
        (Eventually.of_forall fun p hp => hsub hp)
    have hdisj : Disjoint (Ioc ((m₀ : ℝ) * P) ((m₀ + 1) * P) ×ˢ E) (Ioc ((m₀ + 1) * P) ((m₀ + 2) * P) ×ˢ E) :=
      Set.disjoint_iff.2 fun p ⟨⟨h1, _⟩, ⟨h2, _⟩⟩ => by linarith [h1.2, h2.1]
    rw [MeasureTheory.setIntegral_union hdisj (measurableSet_Ioc.prod hE_meas) hc0.1 hc1'.1, hc0.2, hc1'.2] at h1
    linarith
  refine ⟨?_, ?_⟩
  · -- Part A: compact-in-`x` cutoff integrability!
    intro R hR
    let K : ℕ := Nat.ceil (2 * R / P) + 3
    let k₀ : ℤ := ⌊(a₀ - R) / P⌋ - 1
    have hcov : Icc (a₀ - R) (a₀ + R) ×ˢ E ⊆ ⋃ j ∈ Finset.range K, Ioc ((k₀ + j : ℤ) * P) ((k₀ + j + 1 : ℤ) * P) ×ˢ E := by
      intro ⟨s, t⟩ ⟨⟨hs1, hs2⟩, ht⟩
      simp only [mem_iUnion, mem_prod, mem_Ioc, Finset.mem_range]
      let m : ℤ := ⌈s / P⌉ - 1
      have hm1 : (m : ℝ) * P < s := (lt_div_iff₀ hP).1 (by dsimp only [m]; push_cast; linarith [Int.ceil_lt_add_one (s / P)])
      have hm2 : s ≤ ((m : ℝ) + 1) * P := (div_le_iff₀ hP).1 (by dsimp only [m]; push_cast; linarith [Int.le_ceil (s / P)])
      have hk₀_le : k₀ ≤ m := by
        have h1 : (⌊(a₀ - R) / P⌋ : ℝ) ≤ (a₀ - R) / P := Int.floor_le _
        have h2 : (a₀ - R) / P ≤ s / P := div_le_div_of_nonneg_right hs1 hP.le
        have h3 : (k₀ : ℝ) ≤ (m : ℝ) := by dsimp only [k₀, m]; push_cast; linarith [Int.le_ceil (s / P)]
        exact_mod_cast h3
      have hm_lt : m - k₀ < (K : ℤ) := by
        have h1 : ((m - k₀ : ℤ) : ℝ) < 2 * R / P + 2 := by
          dsimp only [m, k₀]; push_cast
          have hsd : (s - (a₀ - R)) / P ≤ 2 * R / P := div_le_div_of_nonneg_right (by linarith) hP.le
          have : s / P - (a₀ - R) / P = (s - (a₀ - R)) / P := by ring
          linarith [Int.lt_floor_add_one ((a₀ - R) / P), Int.ceil_lt_add_one (s / P)]
        have h2 : ((m - k₀ : ℤ) : ℝ) < (K : ℝ) := by
          dsimp only [K]; push_cast at h1 ⊢; linarith [Nat.le_ceil (2 * R / P)]
        exact_mod_cast h2
      refine ⟨(m - k₀).toNat, by omega, ⟨?_, ?_⟩, ht⟩
      · have hkm : k₀ + ((m - k₀).toNat : ℤ) = m := by omega
        push_cast [hkm]; exact hm1
      · have hkm : k₀ + ((m - k₀).toNat : ℤ) = m := by omega
        push_cast [hkm]; exact hm2
    have hbox_int : IntegrableOn (fun p => |u_rep p|) (Icc (a₀ - R) (a₀ + R) ×ˢ E) volume :=
      (integrableOn_finset_biUnion_aux (Finset.range K) fun j _ => by
        have hc := (hcell_int (k₀ + j)).1
        convert hc using 2; push_cast; ring_nf).mono_set hcov
    have hdom : IntegrableOn (Set.indicator (Icc (a₀ - R) (a₀ + R) ×ˢ E) (fun p => ((2 * π)⁻¹ * 2) * |u_rep p|))
        ((univ : Set ℝ) ×ˢ E) volume :=
      ((integrable_indicator_iff (measurableSet_Icc.prod hE_meas)).2 (hbox_int.const_mul _)).integrableOn
    have hm_f : Measurable (fun p : ℝ × ℝ => (if |a₀ - p.1| ≤ R then (2 * π)⁻¹ * 2 else 0) * |u_rep p|) :=
      (Measurable.ite (measurableSet_le (measurable_const.sub measurable_fst).abs measurable_const)
        measurable_const measurable_const).mul hu_m.abs
    refine hdom.mono' hm_f.aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem (MeasurableSet.univ.prod hE_meas)] with p hp
    rw [Real.norm_eq_abs, abs_mul, abs_abs]
    by_cases hle : |a₀ - p.1| ≤ R
    · have hp_box : p ∈ Icc (a₀ - R) (a₀ + R) ×ˢ E :=
        ⟨⟨by linarith [(abs_le.1 hle).2], by linarith [(abs_le.1 hle).1]⟩, hp.2⟩
      simp only [hle, ↓reduceIte]
      rw [indicator_of_mem hp_box, abs_of_nonneg (by positivity)]
    · simp only [hle, ↓reduceIte, abs_zero, zero_mul]
      exact Set.indicator_nonneg (fun _ _ => by positivity) p
  · -- Part B: inverse-square tail integrability + `(12 / P + 1) * J₁ / R` bound!
    intro R hR4
    have hR_pos : 0 < R := by linarith
    let w : ℝ × ℝ → ℝ := fun p => (if |a₀ - p.1| ≤ R then 0 else (|a₀ - p.1| ^ 2)⁻¹) * |u_rep p|
    have hw_m : Measurable w :=
      (Measurable.ite (measurableSet_le (measurable_const.sub measurable_fst).abs measurable_const)
        measurable_const (((measurable_const.sub measurable_fst).abs.pow_const 2).inv)).mul hu_m.abs
    have hw_nn : ∀ p, 0 ≤ w p := fun p => by
      dsimp only [w]
      split_ifs <;> positivity
    let n₀ : ℕ := Nat.floor (R / P)
    let M : ℕ → ℝ := fun n => if n ≤ n₀ then R⁻¹ ^ 2 else ((n : ℝ) * P)⁻¹ ^ 2
    have hM_nn : ∀ n, 0 ≤ M n := fun n => by dsimp only [M]; split_ifs <;> positivity
    -- Summability & bound for `∑' n, M n ≤ 3 / (P * R) + 1 / R²`:
    have hM_tail_le : ∀ k : ℕ, M (n₀ + 1 + k) ≤ (2 / P ^ 2) * (((n₀ + 1 + k : ℝ))⁻¹ - ((n₀ + 2 + k : ℝ))⁻¹) := fun k => by
      have hgt : ¬ (n₀ + 1 + k ≤ n₀) := by omega
      dsimp only [M]; simp only [hgt, ↓reduceIte]
      set t : ℝ := (n₀ : ℝ) + 1 + k
      have ht_pos : 0 < t := by positivity
      have ht1_pos : 0 < t + 1 := by positivity
      have heq_t : ((n₀ + 1 + k : ℕ) : ℝ) = t := by dsimp only [t]; push_cast; ring
      have heq_t1 : ((n₀ : ℝ) + 2 + k) = t + 1 := by dsimp only [t]; ring
      rw [heq_t, heq_t1]
      have hdiff : t⁻¹ - (t + 1)⁻¹ = 1 / (t * (t + 1)) := by field_simp [ht_pos.ne', ht1_pos.ne']; ring
      rw [hdiff]
      have h2t : t + 1 ≤ 2 * t := by dsimp only [t]; linarith
      have hmul : t * (t + 1) ≤ 2 * t ^ 2 := by nlinarith
      have h1 : (t * P)⁻¹ ^ 2 = (1 / P ^ 2) * (1 / t ^ 2) := by field_simp [ht_pos.ne', hP.ne']
      have h2 : (2 / P ^ 2) * (1 / (t * (t + 1))) = (1 / P ^ 2) * (2 / (t * (t + 1))) := by ring
      rw [h1, h2]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    have htel_sum : HasSum (fun k : ℕ => (((n₀ : ℝ) + 1 + k)⁻¹ - ((n₀ : ℝ) + 2 + k)⁻¹)) (((n₀ : ℝ) + 1)⁻¹) := by
      rw [hasSum_iff_tendsto_nat_of_nonneg (fun k => by
        have h1 : (0 : ℝ) < (n₀ : ℝ) + 1 + k := by positivity
        have h2 : (n₀ : ℝ) + 1 + k ≤ (n₀ : ℝ) + 2 + k := by linarith
        exact sub_nonneg.2 (inv_anti₀ h1 h2))]
      have hpart : ∀ K : ℕ, ∑ k ∈ Finset.range K, (((n₀ : ℝ) + 1 + k)⁻¹ - ((n₀ : ℝ) + 2 + k)⁻¹) =
          ((n₀ : ℝ) + 1)⁻¹ - ((n₀ : ℝ) + 1 + K)⁻¹ := fun K => by
        induction K with
        | zero => simp
        | succ K ih =>
          rw [Finset.sum_range_succ, ih]; push_cast; ring
      simp_rw [hpart]
      have h0 : Tendsto (fun K : ℕ => ((n₀ : ℝ) + 1 + K)⁻¹) atTop (𝓝 0) := by
        have h1 : Tendsto (fun K : ℕ => ((K : ℝ) + ((n₀ : ℝ) + 1))⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        exact h1.congr fun K => by ring_nf
      simpa only [sub_zero] using tendsto_const_nhds.sub h0
    have hM_tail_sum : Summable (fun k : ℕ => M (n₀ + 1 + k)) :=
      Summable.of_nonneg_of_le (fun _ => hM_nn _) hM_tail_le (htel_sum.summable.mul_left _)
    have hM_sum : Summable M :=
      (summable_nat_add_iff (n₀ + 1)).1 (hM_tail_sum.congr fun k => by congr 1; omega)
    have hM_tsum_le : ∑' n : ℕ, M n ≤ 3 / (P * R) + 1 / R ^ 2 := by
      have hsplit := hM_sum.sum_add_tsum_nat_add (n₀ + 1)
      have hhead : ∑ n ∈ Finset.range (n₀ + 1), M n ≤ 1 / (P * R) + 1 / R ^ 2 := by
        have heq : ∑ n ∈ Finset.range (n₀ + 1), M n = ((n₀ : ℝ) + 1) * R⁻¹ ^ 2 := by
          have hcon : ∀ n ∈ Finset.range (n₀ + 1), M n = R⁻¹ ^ 2 := fun n hn => by
            dsimp only [M]; simp only [Nat.lt_succ_iff.1 (Finset.mem_range.1 hn), ↓reduceIte]
          rw [Finset.sum_congr rfl hcon, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
        rw [heq]
        have hfl : (n₀ : ℝ) ≤ R / P := Nat.floor_le (by positivity)
        calc ((n₀ : ℝ) + 1) * R⁻¹ ^ 2 ≤ (R / P + 1) * R⁻¹ ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
          _ = 1 / (P * R) + 1 / R ^ 2 := by field_simp [hP.ne', hR_pos.ne']
      have htail : ∑' k : ℕ, M (k + (n₀ + 1)) ≤ 2 / (P * R) := by
        have hsh : (∑' k : ℕ, M (k + (n₀ + 1))) = ∑' k : ℕ, M (n₀ + 1 + k) :=
          tsum_congr fun k => by congr 1; omega
        rw [hsh]
        calc ∑' k : ℕ, M (n₀ + 1 + k)
            ≤ ∑' k : ℕ, (2 / P ^ 2) * (((n₀ : ℝ) + 1 + k)⁻¹ - ((n₀ : ℝ) + 2 + k)⁻¹) :=
              Summable.tsum_le_tsum hM_tail_le hM_tail_sum (htel_sum.summable.mul_left _)
          _ = (2 / P ^ 2) * ((n₀ : ℝ) + 1)⁻¹ := by rw [tsum_mul_left, htel_sum.tsum_eq]
          _ ≤ (2 / P ^ 2) * (R / P)⁻¹ := by
              refine mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) (Nat.lt_floor_add_one (R / P)).le) (by positivity)
          _ = 2 / (P * R) := by field_simp [hP.ne', hR_pos.ne']
      have hsum_r : 1 / (P * R) + 2 / (P * R) = 3 / (P * R) := by ring
      linarith only [hsplit, hhead, htail, hsum_r]
    -- Cover `ℝ × E` by disjoint strips `S_pos n := Ioc (a₀ + n*P) (a₀ + (n+1)*P) ×ˢ E` and `S_neg n := Ioc (a₀ - (n+1)*P) (a₀ - n*P) ×ˢ E`!
    let S_pos : ℕ → Set (ℝ × ℝ) := fun n => Ioc (a₀ + n * P) (a₀ + (n + 1) * P) ×ˢ E
    let S_neg : ℕ → Set (ℝ × ℝ) := fun n => Ioc (a₀ - (n + 1) * P) (a₀ - n * P) ×ˢ E
    have hcov_strip : (univ : Set ℝ) ×ˢ E = (⋃ n : ℕ, S_pos n) ∪ (⋃ n : ℕ, S_neg n) := by
      ext ⟨x, y⟩; simp only [mem_prod, mem_univ, true_and, mem_union, mem_iUnion, S_pos, S_neg, mem_Ioc]
      constructor
      · intro hy
        by_cases hx : a₀ < x
        · left
          let n : ℕ := Nat.ceil ((x - a₀) / P) - 1
          have hpos : 0 < (x - a₀) / P := div_pos (sub_pos.2 hx) hP
          have hge1 : 1 ≤ Nat.ceil ((x - a₀) / P) := Nat.ceil_pos.2 hpos
          refine ⟨n, ⟨?_, ?_⟩, hy⟩
          · have h1 := Nat.ceil_lt_add_one hpos.le
            have h2 : (n : ℝ) < (x - a₀) / P := by
              dsimp only [n]; rw [Nat.cast_sub hge1]; push_cast; linarith
            linarith [(lt_div_iff₀ hP).1 h2]
          · have h1 := Nat.le_ceil ((x - a₀) / P)
            have h2 : (x - a₀) / P ≤ (n : ℝ) + 1 := by
              dsimp only [n]; rw [Nat.cast_sub hge1]; push_cast; linarith
            linarith [(div_le_iff₀ hP).1 h2]
        · right
          push Not at hx
          let n : ℕ := Nat.floor ((a₀ - x) / P)
          refine ⟨n, ⟨?_, ?_⟩, hy⟩
          · have h1 := Nat.lt_floor_add_one ((a₀ - x) / P)
            linarith [(div_lt_iff₀ hP).1 h1]
          · have h1 := Nat.floor_le (div_nonneg (sub_nonneg.2 hx) hP.le)
            linarith [(le_div_iff₀ hP).1 h1]
      · rintro (⟨_, _, hy⟩ | ⟨_, _, hy⟩) <;> exact hy
    have hpt_pos : ∀ n p, p ∈ S_pos n → w p ≤ M n * |u_rep p| := fun n p hp => by
      dsimp only [w, M]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      by_cases hle : |a₀ - p.1| ≤ R
      · simp only [hle, ↓reduceIte]; split_ifs <;> positivity
      · simp only [hle, ↓reduceIte]; push Not at hle
        by_cases hn : n ≤ n₀
        · simp only [hn, ↓reduceIte]; rw [inv_pow]; exact inv_anti₀ (sq_pos_of_pos hR_pos) (pow_le_pow_left₀ hR_pos.le hle.le 2)
        · simp only [hn, ↓reduceIte]; rw [inv_pow]
          have hn_pos : (0 : ℝ) < (n : ℝ) * P := by
            have : 0 < n := by omega
            positivity
          have hdist : (n : ℝ) * P ≤ |a₀ - p.1| := by
            have := hp.1.1; rw [abs_sub_comm, abs_of_pos (by linarith)]; linarith
          exact inv_anti₀ (sq_pos_of_pos hn_pos) (pow_le_pow_left₀ hn_pos.le hdist 2)
    have hpt_neg : ∀ n p, p ∈ S_neg n → w p ≤ M n * |u_rep p| := fun n p hp => by
      dsimp only [w, M]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      by_cases hle : |a₀ - p.1| ≤ R
      · simp only [hle, ↓reduceIte]; split_ifs <;> positivity
      · simp only [hle, ↓reduceIte]; push Not at hle
        by_cases hn : n ≤ n₀
        · simp only [hn, ↓reduceIte]; rw [inv_pow]; exact inv_anti₀ (sq_pos_of_pos hR_pos) (pow_le_pow_left₀ hR_pos.le hle.le 2)
        · simp only [hn, ↓reduceIte]; rw [inv_pow]
          have hn_pos : (0 : ℝ) < (n : ℝ) * P := by
            have : 0 < n := by omega
            positivity
          have hdist : (n : ℝ) * P ≤ |a₀ - p.1| := by
            have := hp.1.2; rw [abs_of_nonneg (by linarith)]; linarith
          exact inv_anti₀ (sq_pos_of_pos hn_pos) (pow_le_pow_left₀ hn_pos.le hdist 2)
    have hlint_pos : ∀ n, ∫⁻ p in S_pos n, ENNReal.ofReal (w p) ≤ ENNReal.ofReal (2 * M n * J₁) := fun n => by
      have hs := hshift_le (a₀ + n * P)
      have heq_S : S_pos n = Ioc (a₀ + n * P) ((a₀ + n * P) + P) ×ˢ E := by dsimp only [S_pos]; congr 2; ring
      rw [heq_S]
      calc ∫⁻ p in Ioc (a₀ + n * P) ((a₀ + n * P) + P) ×ˢ E, ENNReal.ofReal (w p)
          ≤ ∫⁻ p in Ioc (a₀ + n * P) ((a₀ + n * P) + P) ×ˢ E, ENNReal.ofReal (M n * |u_rep p|) :=
            setLIntegral_mono' (measurableSet_Ioc.prod hE_meas) fun p hp =>
              ENNReal.ofReal_le_ofReal (hpt_pos n p (by rwa [heq_S]))
        _ = ENNReal.ofReal (∫ p in Ioc (a₀ + n * P) ((a₀ + n * P) + P) ×ˢ E, M n * |u_rep p|) :=
            (ofReal_integral_eq_lintegral_ofReal (hs.1.const_mul _)
              (Eventually.of_forall fun _ => mul_nonneg (hM_nn n) (abs_nonneg _))).symm
        _ ≤ ENNReal.ofReal (2 * M n * J₁) := by
            rw [integral_const_mul]
            exact ENNReal.ofReal_le_ofReal (by nlinarith [hs.2, hM_nn n])
    have hlint_neg : ∀ n, ∫⁻ p in S_neg n, ENNReal.ofReal (w p) ≤ ENNReal.ofReal (2 * M n * J₁) := fun n => by
      have hs := hshift_le (a₀ - (n + 1) * P)
      have heq_S : S_neg n = Ioc (a₀ - (n + 1) * P) ((a₀ - (n + 1) * P) + P) ×ˢ E := by dsimp only [S_neg]; congr 2; ring
      rw [heq_S]
      calc ∫⁻ p in Ioc (a₀ - (n + 1) * P) ((a₀ - (n + 1) * P) + P) ×ˢ E, ENNReal.ofReal (w p)
          ≤ ∫⁻ p in Ioc (a₀ - (n + 1) * P) ((a₀ - (n + 1) * P) + P) ×ˢ E, ENNReal.ofReal (M n * |u_rep p|) :=
            setLIntegral_mono' (measurableSet_Ioc.prod hE_meas) fun p hp =>
              ENNReal.ofReal_le_ofReal (hpt_neg n p (by rwa [heq_S]))
        _ = ENNReal.ofReal (∫ p in Ioc (a₀ - (n + 1) * P) ((a₀ - (n + 1) * P) + P) ×ˢ E, M n * |u_rep p|) :=
            (ofReal_integral_eq_lintegral_ofReal (hs.1.const_mul _)
              (Eventually.of_forall fun _ => mul_nonneg (hM_nn n) (abs_nonneg _))).symm
        _ ≤ ENNReal.ofReal (2 * M n * J₁) := by
            rw [integral_const_mul]
            exact ENNReal.ofReal_le_ofReal (by nlinarith [hs.2, hM_nn n])
    have hlint_tot : ∫⁻ p in (univ : Set ℝ) ×ˢ E, ENNReal.ofReal (w p) ≤ ENNReal.ofReal ((12 / P + 1) * J₁ / R) := by
      rw [hcov_strip]
      have h1 := lintegral_union_le (μ := volume) (f := fun p => ENNReal.ofReal (w p)) (⋃ n : ℕ, S_pos n) (⋃ n : ℕ, S_neg n)
      have h2 := lintegral_iUnion_le (μ := volume) (s := S_pos) (fun p => ENNReal.ofReal (w p))
      have h3 := lintegral_iUnion_le (μ := volume) (s := S_neg) (fun p => ENNReal.ofReal (w p))
      have hsum_bd : ∑' n : ℕ, ENNReal.ofReal (2 * M n * J₁) ≤ ENNReal.ofReal (2 * J₁ * (3 / (P * R) + 1 / R ^ 2)) := by
        have hsm : Summable (fun n : ℕ => 2 * M n * J₁) := (hM_sum.mul_left 2).mul_right J₁
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hsm]
        refine ENNReal.ofReal_le_ofReal ?_
        have heq : (∑' n : ℕ, 2 * M n * J₁) = 2 * J₁ * ∑' n : ℕ, M n := by
          rw [← tsum_mul_left]; exact tsum_congr fun n => by ring
        rw [heq]; exact mul_le_mul_of_nonneg_left hM_tsum_le (by positivity)
      calc ∫⁻ p in (⋃ n, S_pos n) ∪ (⋃ n, S_neg n), ENNReal.ofReal (w p)
          ≤ (∫⁻ p in ⋃ n, S_pos n, ENNReal.ofReal (w p)) + (∫⁻ p in ⋃ n, S_neg n, ENNReal.ofReal (w p)) := h1
        _ ≤ (∑' n, ∫⁻ p in S_pos n, ENNReal.ofReal (w p)) + (∑' n, ∫⁻ p in S_neg n, ENNReal.ofReal (w p)) :=
            add_le_add h2 h3
        _ ≤ (∑' n, ENNReal.ofReal (2 * M n * J₁)) + (∑' n, ENNReal.ofReal (2 * M n * J₁)) :=
            add_le_add (tsum_le_tsum hlint_pos) (tsum_le_tsum hlint_neg)
        _ ≤ ENNReal.ofReal (2 * J₁ * (3 / (P * R) + 1 / R ^ 2)) + ENNReal.ofReal (2 * J₁ * (3 / (P * R) + 1 / R ^ 2)) :=
            add_le_add hsum_bd hsum_bd
        _ = ENNReal.ofReal (4 * J₁ * (3 / (P * R) + 1 / R ^ 2)) := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
        _ ≤ ENNReal.ofReal ((12 / P + 1) * J₁ / R) := by
            refine ENNReal.ofReal_le_ofReal ?_
            have hR_inv : 4 / R ^ 2 ≤ 1 / R := by
              rw [div_le_div_iff₀ (sq_pos_of_pos hR_pos) hR_pos]; nlinarith
            have hrew : 4 * J₁ * (3 / (P * R) + 1 / R ^ 2) = (12 / P) * J₁ / R + (4 / R ^ 2) * J₁ := by
              field_simp [hP.ne', hR_pos.ne']; ring
            have hrew2 : (12 / P + 1) * J₁ / R = (12 / P) * J₁ / R + (1 / R) * J₁ := by ring
            rw [hrew, hrew2]; linarith [mul_le_mul_of_nonneg_right hR_inv hJ₁_nn]
    have hw_int : IntegrableOn w ((univ : Set ℝ) ×ˢ E) volume := by
      refine ⟨hw_m.aestronglyMeasurable.restrict, ?_⟩
      rw [HasFiniteIntegral]
      have hrew : ∀ p, ‖w p‖ₑ = ENNReal.ofReal (w p) := fun p => by
        rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hw_nn p)]
      simp_rw [hrew]
      exact lt_of_le_of_lt hlint_tot ENNReal.ofReal_lt_top
    refine ⟨hw_int, ?_⟩
    rw [← ENNReal.ofReal_le_ofReal_iff (by positivity),
      ofReal_integral_eq_lintegral_ofReal hw_int (Eventually.of_forall hw_nn)]
    exact hlint_tot

/-- **Stage 4 core lemma (`some d → none` in `L¹(cylμ)` for bare `L²` periodic `q`):**
for `d₀ := max (4 * (hi + 1)) 12`, `Z` (`HasCReg (2πN) 2 δ Z`, `0 ≤ δ ≤ ε₂`), and ANY `(2πN)`-periodic
`q ∈ L²(cylμ)`:
`dxT_raw none Z q` is integrable on `cylμ`, and `deriv_x (TcutRaw (d₀ + n) Z q) → dxT_raw none Z q`
in `L¹(cylμ)` as `n → ∞`! -/
private lemma ae_tendsto_deriv_TcutRaw_L2 (ϱ : GevreyBump) {lo hi N₀ : ℝ}
    (hlo : 0 < lo) (hlt : lo < hi) (hN₀ : 0 < N₀) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 8 ∧
      ∀ {N : ℝ}, N₀ ≤ N →
      ∀ {Z : ℝ × ℝ → ℝ} {δ : ℝ}, 0 ≤ δ → δ ≤ ε₀ → HasCReg (2 * π * N) 2 δ Z →
      ∀ {q : ℝ × ℝ → ℝ}, (∀ x y, q (x + 2 * π * N, y) = q (x, y)) →
        MemLp q 2 (cylμ (2 * π * N) lo hi) →
        let d₀ : ℝ := max (4 * (hi + 1)) 12
        (∀ n : ℕ, Integrable (fun a => deriv (fun x => TcutRaw ϱ (d₀ + n) lo hi Z q (x, a.2)) a.1) (cylμ (2 * π * N) lo hi)) ∧
        Integrable (dxT_raw ϱ none lo hi Z q) (cylμ (2 * π * N) lo hi) ∧
        Tendsto (fun n : ℕ => ∫ a, |deriv (fun x => TcutRaw ϱ (d₀ + n) lo hi Z q (x, a.2)) a.1 -
            dxT_raw ϱ none lo hi Z q a| ∂(cylμ (2 * π * N) lo hi)) atTop (𝓝 0) := by
  have hhi_pos : 0 < hi := hlo.trans hlt
  obtain ⟨ε₀, hε₀_pos, hε₀_le, hApprox⟩ := ae_hasDerivAt_TcutRaw_of_smooth_approx ϱ hlo hlt hN₀
  obtain ⟨C_ker, hCker_pos, hTailKer⟩ := tailKernel_contDiff_and_bound ϱ hhi_pos 0
  refine ⟨ε₀, hε₀_pos, hε₀_le, ?_⟩
  intro N hN_ge Z δ hδ0 hδ hZ q hq_per hq_mem
  have hN_pos : 0 < N := lt_of_lt_of_le hN₀ hN_ge
  have hP_pos : 0 < 2 * π * N := by positivity
  let P : ℝ := 2 * π * N
  let E : Set ℝ := cylE lo hi
  have hE_meas : MeasurableSet E := cylE_measurableSet lo hi
  let μ : Measure (ℝ × ℝ) := cylμ P lo hi
  have : IsFiniteMeasure μ := isFiniteMeasure_cylμ hP_pos hlo hlt
  let d₀ : ℝ := max (4 * (hi + 1)) 12
  have hd₀_4 : 4 * (hi + 1) ≤ d₀ := le_max_left _ _
  have hd₀_12 : 12 ≤ d₀ := le_max_right _ _
  have hZ_val : ∀ p, |Z p| ≤ 1 / 4 := fun p => by
    have h0 := hZ.2.1 0 (by norm_num) p; rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h0; linarith
  have hZ_lip : ∀ p z, |Z p - Z (p - z)| ≤ (1 / 2) * rad z := fun p z => by
    have h1 := abs_sub_le_global hδ0 hZ.1 hZ.2.1 p z
    calc |Z p - Z (p - z)| ≤ 2 * δ * min 1 (rad z) := h1
      _ ≤ 2 * (1 / 8) * rad z := mul_le_mul (by linarith) (min_le_right _ _) (le_min zero_le_one (rad_nonneg z)) (by positivity)
      _ ≤ (1 / 2) * rad z := by nlinarith [rad_nonneg z]
  -- Step 1: Smooth `L²` approximation of `q` gives differentiability + integrability at `d₀`!
  have hex_qn : ∀ k : ℕ, ∃ u : ℝ × ℝ → ℝ, ContDiff ℝ ∞ u ∧ (∀ x y, u (x + P, y) = u (x, y)) ∧
      ∫ a, (u a - q a) ^ 2 ∂μ ≤ ((1 / 4 : ℝ) ^ k) ^ 2 := fun k => by
    obtain ⟨u, hu_cd, hu_per, hu_ap⟩ := exists_smooth_HmJ_approx hP_pos hlo hlt 0 0
      (hq_mem.integrable one_le_two) (g := fun _ _ => q) (fun _ _ _ _ => hq_mem)
      (fun i hi_l j hj_l ψ _ => by
        have hi0 : i = 0 := Nat.eq_zero_of_le_zero hi_l
        have hj0 : j = 0 := Nat.eq_zero_of_le_zero (hj_l.trans (min_le_left _ _))
        subst hi0; subst hj0; simp [dxyAux_zero_zero])
      (show (0 : ℝ) < (1 / 4 : ℝ) ^ k by positivity)
    exact ⟨u, hu_cd, hu_per, by simpa [dxyAux_zero_zero] using hu_ap 0 le_rfl 0 le_rfl⟩
  choose qn hqn_cd hqn_per hqn_err using hex_qn
  have hd₀_ap := hApprox hN_ge hd₀_4 hδ0 hδ hZ hq_per hq_mem hqn_cd hqn_per hqn_err
  -- Step 2: Periodic representative `q_rep` and `d₀`-good `y ∈ E` set (for ALL `x ∈ ℝ`)!
  obtain ⟨q_rep, hq_rep_m, hq_rep_per_int, hq_eq_cyl, hq_eq_strip, _, _, _, _⟩ :=
    W_u_tonelli_bound hP_pos hlo hlt hq_per hq_mem
  have hq_rep_int_cyl : IntegrableOn q_rep (Ioc 0 P ×ˢ E) volume := by
    have h1 : Integrable q (volume.restrict (Ioc 0 P ×ˢ E)) := by rw [← cylμ_eq_restrict]; exact hq_mem.integrable one_le_two
    exact h1.congr hq_eq_cyl
  obtain ⟨C_u, _, hUnif⟩ := ae_TcutRaw_L2_unif_x ϱ hP_pos hlo hlt hd₀_4 hZ.1.continuous hZ_val hZ_lip
  have hUnif_d₀ := (hUnif hq_per hq_mem).2.2.2
  let J₁ : ℝ := ∫ p in Ioc 0 P ×ˢ E, |q_rep p|
  have hJ₁_nn : 0 ≤ J₁ := integral_nonneg fun _ => abs_nonneg _
  let C_tail : ℝ := 3 * C_ker * (12 / P + 1) * J₁
  have hCtail_nn : 0 ≤ C_tail := by dsimp only [C_tail]; positivity
  -- Step 3: For ANY `d₀ ≤ d₁ ≤ d₂`, define the smooth tail difference `G d₁ d₂ a` and show:
  -- (a) `G d₁ d₂` is `C¹` globally on `ℝ²` with `‖fderiv ℝ (G d₁ d₂) a‖ ≤ C_tail / d₁`!
  -- (b) For every `d₀`-good `y ∈ E` and ALL `x ∈ ℝ`, `TcutRaw d₁ Z q (x, y) - TcutRaw d₂ Z q (x, y) = G d₁ d₂ (x, y)`!
  let Ktail : ℝ → ℝ → ℝ × ℝ → ℝ × ℝ → ℝ := fun d₁ d₂ a p =>
    (2 * π)⁻¹ * (ϱ.toFun ((a.1 - p.1) / d₁) - ϱ.toFun ((a.1 - p.1) / d₂)) *
      invRad (a.1 - p.1, clampY hi hhi_pos a.2 - p.2 + Z (a.1, clampY hi hhi_pos a.2) - Z p)
  let Gtail : ℝ → ℝ → ℝ × ℝ → ℝ := fun d₁ d₂ a =>
    ∫ p in (univ : Set ℝ) ×ˢ E, (if |p.2| ≤ hi then Ktail d₁ d₂ a p * q_rep p else 0)
  have hGtail_C1 : ∀ {d₁ d₂ : ℝ}, d₀ ≤ d₁ → d₁ ≤ d₂ → ∀ a₀ : ℝ × ℝ,
      HasDerivAt (fun x => Gtail d₁ d₂ (x, a₀.2)) (fderiv ℝ (Gtail d₁ d₂) a₀ (1, 0)) a₀.1 ∧
      |fderiv ℝ (Gtail d₁ d₂) a₀ (1, 0)| ≤ C_tail / d₁ ∧
      IntegrableOn (fun p => Ktail d₁ d₂ a₀ p * q_rep p) ((univ : Set ℝ) ×ˢ E) volume := by
    intro d₁ d₂ hd₁ hd₁₂ a₀
    have hd₁_pos : 0 < d₁ := by linarith
    have hd₂_pos : 0 < d₂ := by linarith
    have hZ_bd_q : ∀ i ≤ 0 + 2, ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ i Z p‖ ≤ 1 / 4 := fun i hi_l p =>
      (hZ.2.1 i hi_l p).trans (by linarith)
    have htail_bd := periodic_tail_L1_bound hP_pos hlo hlt hq_rep_m hq_rep_per_int hq_rep_int_cyl a₀.1
    let B₀ : ℝ × ℝ → ℝ := fun p => (if |a₀.1 - p.1| ≤ d₂ + 2 then (2 * π)⁻¹ * 2 else 0) * |q_rep p|
    let B₁ : ℝ × ℝ → ℝ := fun p => C_ker * ((if |a₀.1 - p.1| ≤ d₁ / 3 then 0 else (|a₀.1 - p.1| ^ 2)⁻¹) * |q_rep p|)
    have hB₀_int : IntegrableOn B₀ ((univ : Set ℝ) ×ˢ E) volume := htail_bd.1 (d₂ + 2) (by linarith)
    have hB₁_res := htail_bd.2 (d₁ / 3) (by linarith)
    have hB₁_int : IntegrableOn B₁ ((univ : Set ℝ) ×ˢ E) volume := hB₁_res.1.const_mul C_ker
    let F : (ℝ × ℝ) → (ℝ × ℝ) → ℝ := fun a p => if |p.2| ≤ hi then Ktail d₁ d₂ a p * q_rep p else 0
    have hF_cd : ∀ p : ℝ × ℝ, ContDiffOn ℝ (1 : ℕ) (fun a => F a p) (Metric.ball a₀ 1) := fun p => by
      dsimp only [F]
      by_cases hp : |p.2| ≤ hi
      · simp only [hp, ↓reduceIte]
        exact ((hTailKer hd₁ hd₁₂ hZ.1 hZ_bd_q p hp).1.mul contDiff_const).contDiffOn
      · simp only [hp, ↓reduceIte]; exact contDiffOn_const
    have hK_meas_0 : ∀ a : ℝ × ℝ, Measurable (fun p : ℝ × ℝ => Ktail d₁ d₂ a p) := fun a => by
      dsimp only [Ktail, invRad]
      refine ((measurable_const.mul ((ϱ.smooth.continuous.measurable.comp ((measurable_const.sub measurable_fst).div_const d₁)).sub
        (ϱ.smooth.continuous.measurable.comp ((measurable_const.sub measurable_fst).div_const d₂)))).mul ?_)
      exact (((measurable_const.sub measurable_fst).pow_const 2).add
        (((measurable_const.sub measurable_snd).add measurable_const |>.sub hZ.1.continuous.measurable).pow_const 2)).pow_const _
    have hF_meas0 : ∀ a : ℝ × ℝ, Measurable (fun p : ℝ × ℝ => F a p) := fun a =>
      Measurable.ite (measurableSet_le measurable_snd.abs measurable_const) ((hK_meas_0 a).mul hq_rep_m) measurable_const
    have hF_meas : ∀ j ≤ 1, ∀ a ∈ Metric.ball a₀ 1,
        AEStronglyMeasurable (fun p => iteratedFDeriv ℝ j (fun x => F x p) a) (volume.restrict ((univ : Set ℝ) ×ˢ E)) := by
      intro j hj a ha
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hj with rfl | rfl
      · have heq : (fun p => iteratedFDeriv ℝ 0 (fun x => F x p) a) =
            fun p => ContinuousMultilinearMap.constOfIsEmpty ℝ (fun _ : Fin 0 => ℝ × ℝ) (F a p) := by
          ext p m; simp [iteratedFDeriv_zero_apply]
        rw [heq]
        exact (ContinuousMultilinearMap.constOfIsEmpty ℝ (fun _ : Fin 0 => ℝ × ℝ) (1 : ℝ) |> fun c =>
          (continuous_id.smul continuous_const : Continuous (fun r : ℝ => r • c)).comp_aestronglyMeasurable
            (hF_meas0 a).aestronglyMeasurable.restrict).congr (Eventually.of_forall fun p => by ext m; simp)
      · -- `j = 1`: `iteratedFDeriv ℝ 1 (F · p) a` is the pointwise limit of difference quotients `(F (a + (1/(n+1))•e_k) p - F a p) * (n+1)`!
        let d1 : ℕ → (ℝ × ℝ) → ℝ := fun n p => ((n : ℝ) + 1) * (F (a + (((n : ℝ) + 1)⁻¹, 0)) p - F a p)
        let d2 : ℕ → (ℝ × ℝ) → ℝ := fun n p => ((n : ℝ) + 1) * (F (a + (0, ((n : ℝ) + 1)⁻¹)) p - F a p)
        have hd1_m : ∀ n, Measurable (d1 n) := fun n => measurable_const.mul ((hF_meas0 _).sub (hF_meas0 _))
        have hd2_m : ∀ n, Measurable (d2 n) := fun n => measurable_const.mul ((hF_meas0 _).sub (hF_meas0 _))
        let L : (ℝ × ℝ) → ContinuousMultilinearMap ℝ (fun _ : Fin 1 => ℝ × ℝ) ℝ :=
          fun p => iteratedFDeriv ℝ 1 (fun x => F x p) a
        let φ : ℝ × ℝ → ContinuousMultilinearMap ℝ (fun _ : Fin 1 => ℝ × ℝ) ℝ := fun v =>
          (continuousMultilinearCurryFin1 ℝ (ℝ × ℝ) ℝ).symm
            (v.1 • ContinuousLinearMap.fst ℝ ℝ ℝ + v.2 • ContinuousLinearMap.snd ℝ ℝ ℝ)
        have hφ_cont : Continuous φ := by
          dsimp only [φ]
          refine (continuousMultilinearCurryFin1 ℝ (ℝ × ℝ) ℝ).symm.continuous.comp ?_
          exact (continuous_fst.smul continuous_const).add (continuous_snd.smul continuous_const)
        have htend_p : ∀ p : ℝ × ℝ, Tendsto (fun n => φ (d1 n p, d2 n p)) atTop (𝓝 (L p)) := fun p => by
          have hhd : HasFDerivAt (fun x => F x p) (fderiv ℝ (fun x => F x p) a) a :=
            ((hF_cd p).differentiableOn (by simp) a ha).differentiableAt (Metric.isOpen_ball.mem_nhds ha) |>.hasFDerivAt
          have ht1 : Tendsto (fun n => d1 n p) atTop (𝓝 (fderiv ℝ (fun x => F x p) a (1, 0))) := by
            have h1 := hasDerivAt_iff_tendsto_slope_zero.1 (hhd.comp_hasDerivAt a.1 (hasDerivAt_id a.1 |>.prodMk (hasDerivAt_const a.1 a.2)))
            have hinv : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝[≠] 0) :=
              tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
                (tendsto_one_div_add_atTop_nhds_zero_nat.congr fun n => by rw [one_div])
                (Eventually.of_forall fun n => inv_ne_zero (by positivity))
            have hcomp := h1.comp hinv
            refine hcomp.congr fun n => ?_
            dsimp only [Function.comp_apply, d1]
            rw [smul_eq_mul, inv_inv]
            congr 1; congr 1; congr 1; ext <;> simp
          have ht2 : Tendsto (fun n => d2 n p) atTop (𝓝 (fderiv ℝ (fun x => F x p) a (0, 1))) := by
            have h1 := hasDerivAt_iff_tendsto_slope_zero.1 (hhd.comp_hasDerivAt a.2 ((hasDerivAt_const a.2 a.1).prodMk (hasDerivAt_id a.2)))
            have hinv : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝[≠] 0) :=
              tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
                (tendsto_one_div_add_atTop_nhds_zero_nat.congr fun n => by rw [one_div])
                (Eventually.of_forall fun n => inv_ne_zero (by positivity))
            have hcomp := h1.comp hinv
            refine hcomp.congr fun n => ?_
            dsimp only [Function.comp_apply, d2]
            rw [smul_eq_mul, inv_inv]
            congr 1; congr 1; congr 1; ext <;> simp
          have htarget : φ (fderiv ℝ (fun x => F x p) a (1, 0), fderiv ℝ (fun x => F x p) a (0, 1)) = L p := by
            ext m
            dsimp only [φ, L]
            rw [continuousMultilinearCurryFin1_symm_apply, iteratedFDeriv_one_apply]
            change (fderiv ℝ (fun x => F x p) a (1, 0)) * (m 0).1 + (fderiv ℝ (fun x => F x p) a (0, 1)) * (m 0).2 = _
            have hdec : m 0 = (m 0).1 • ((1 : ℝ), (0 : ℝ)) + (m 0).2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
            conv_rhs => rw [hdec]
            rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring
          rw [← htarget]
          exact hφ_cont.continuousAt.tendsto.comp (ht1.prodMk_nhds ht2)
        exact aestronglyMeasurable_of_tendsto_ae atTop
          (fun n => hφ_cont.comp_aestronglyMeasurable (((hd1_m n).prodMk (hd2_m n)).aestronglyMeasurable.restrict))
          (Eventually.of_forall htend_p)
    have hF_bd0 : ∀ᵐ p ∂(volume.restrict ((univ : Set ℝ) ×ˢ E)), ∀ a ∈ Metric.ball a₀ 1, ‖F a p‖ ≤ B₀ p := by
      filter_upwards [ae_restrict_mem (MeasurableSet.univ.prod hE_meas)] with p hp a ha
      have hp_abs : |p.2| ≤ hi := by rcases hp.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact abs_le.2 ⟨by linarith only [h1, h2, hlo, hlt], by linarith only [h1, h2, hlo, hlt]⟩
      dsimp only [F, B₀]
      simp only [hp_abs, ↓reduceIte]
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right ((hTailKer hd₁ hd₁₂ hZ.1 hZ_bd_q p hp_abs).2.1 a₀ a ha) (abs_nonneg _)
    have hF_bd1 : ∀ j, 1 ≤ j → j ≤ 1 → ∀ᵐ p ∂(volume.restrict ((univ : Set ℝ) ×ˢ E)), ∀ a ∈ Metric.ball a₀ 1,
        ‖iteratedFDeriv ℝ j (fun x => F x p) a‖ ≤ B₁ p := by
      intro j hj1 hj2
      have rfl_j : j = 1 := by omega
      subst rfl_j
      filter_upwards [ae_restrict_mem (MeasurableSet.univ.prod hE_meas)] with p hp a ha
      have hp_abs : |p.2| ≤ hi := by rcases hp.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact abs_le.2 ⟨by linarith only [h1, h2, hlo, hlt], by linarith only [h1, h2, hlo, hlt]⟩
      have hFeq : (fun x => F x p) = (fun x => q_rep p • Ktail d₁ d₂ x p) := funext fun x => by
        dsimp only [F]; simp only [hp_abs, ↓reduceIte, smul_eq_mul, mul_comm]
      have hcd_K : ContDiffAt ℝ (1 : ℕ) (fun x => Ktail d₁ d₂ x p) a :=
        (hTailKer hd₁ hd₁₂ hZ.1 hZ_bd_q p hp_abs).1.contDiffAt
      have hfd_smul : fderiv ℝ (fun x => q_rep p • Ktail d₁ d₂ x p) a =
          q_rep p • fderiv ℝ (fun x => Ktail d₁ d₂ x p) a :=
        fderiv_const_smul (hcd_K.differentiableAt (by simp)) (q_rep p)
      rw [hFeq, norm_iteratedFDeriv_one, hfd_smul, norm_smul, Real.norm_eq_abs, ← norm_iteratedFDeriv_one]
      have hkb := (hTailKer hd₁ hd₁₂ hZ.1 hZ_bd_q p hp_abs).2.2 a₀ a ha 1 le_rfl le_rfl
      dsimp only [B₁]
      calc |q_rep p| * ‖iteratedFDeriv ℝ 1 (Ktail d₁ d₂ · p) a‖
          ≤ |q_rep p| * (C_ker * (if |a₀.1 - p.1| ≤ d₁ / 3 then 0 else (|a₀.1 - p.1| ^ 2)⁻¹)) :=
            mul_le_mul_of_nonneg_left hkb (abs_nonneg _)
        _ = C_ker * ((if |a₀.1 - p.1| ≤ d₁ / 3 then 0 else (|a₀.1 - p.1| ^ 2)⁻¹) * |q_rep p|) := by ring
    have hdom_res := contDiffOn_ball_integral_of_dominated hB₀_int hB₁_int (a₀ := a₀) (r := 1) zero_lt_one 1 F
      hF_cd hF_meas hF_bd0 hF_bd1
    have hhd_full : HasFDerivAt (Gtail d₁ d₂) (fderiv ℝ (Gtail d₁ d₂) a₀) a₀ :=
      (hdom_res.1.differentiableOn (by simp) a₀ (Metric.mem_ball_self zero_lt_one)).differentiableAt
        (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one)) |>.hasFDerivAt
    have hhd_x : HasDerivAt (fun x => Gtail d₁ d₂ (x, a₀.2)) (fderiv ℝ (Gtail d₁ d₂) a₀ (1, 0)) a₀.1 := by
      exact hhd_full.comp_hasDerivAt a₀.1 ((hasDerivAt_id a₀.1).prodMk (hasDerivAt_const a₀.1 a₀.2))
    have hbd_dx : |fderiv ℝ (Gtail d₁ d₂) a₀ (1, 0)| ≤ C_tail / d₁ := by
      have h1 := hdom_res.2.2 1 le_rfl le_rfl a₀ (Metric.mem_ball_self zero_lt_one)
      rw [norm_iteratedFDeriv_one] at h1
      have h2 : |fderiv ℝ (Gtail d₁ d₂) a₀ (1, 0)| ≤ ‖fderiv ℝ (Gtail d₁ d₂) a₀‖ := by
        calc |fderiv ℝ (Gtail d₁ d₂) a₀ (1, 0)| = ‖fderiv ℝ (Gtail d₁ d₂) a₀ (1, 0)‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖fderiv ℝ (Gtail d₁ d₂) a₀‖ * ‖((1 : ℝ), (0 : ℝ))‖ := ContinuousLinearMap.le_opNorm _ _
          _ = ‖fderiv ℝ (Gtail d₁ d₂) a₀‖ := by simp [Prod.norm_def]
      calc |fderiv ℝ (Gtail d₁ d₂) a₀ (1, 0)| ≤ ∫ p in (univ : Set ℝ) ×ˢ E, B₁ p := h2.trans h1
        _ = C_ker * ∫ p in (univ : Set ℝ) ×ˢ E, (if |a₀.1 - p.1| ≤ d₁ / 3 then 0 else (|a₀.1 - p.1| ^ 2)⁻¹) * |q_rep p| :=
            MeasureTheory.integral_const_mul _ _
        _ ≤ C_ker * ((12 / P + 1) * J₁ / (d₁ / 3)) := mul_le_mul_of_nonneg_left hB₁_res.2 hCker_pos.le
        _ = C_tail / d₁ := by dsimp only [C_tail]; field_simp [hd₁_pos.ne']
    have hint_K : IntegrableOn (fun p => Ktail d₁ d₂ a₀ p * q_rep p) ((univ : Set ℝ) ×ˢ E) volume := by
      have hint_F : IntegrableOn (F a₀) ((univ : Set ℝ) ×ˢ E) volume :=
        hB₀_int.mono' (hF_meas0 a₀).aestronglyMeasurable.restrict (hF_bd0.mono fun p hp => hp a₀ (Metric.mem_ball_self zero_lt_one))
      refine hint_F.congr_fun (fun p hp => ?_) (MeasurableSet.univ.prod hE_meas)
      have hp_abs : |p.2| ≤ hi := by rcases hp.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact abs_le.2 ⟨by linarith only [h1, h2, hlo, hlt], by linarith only [h1, h2, hlo, hlt]⟩
      dsimp only [F]; simp only [hp_abs, ↓reduceIte]
    exact ⟨hhd_x, hbd_dx, hint_K⟩
  -- Step 4: Identity `TcutRaw d₁ Z q (x, y) - TcutRaw d₂ Z q (x, y) = Gtail d₁ d₂ (x, y)` for `d₀`-good `y ∈ E`, ALL `x`, ALL `d₀ ≤ d₁ ≤ d₂`!
  have hTcut_eq_Gtail : ∀ᵐ y ∂(volume.restrict E), y ∈ E ∧
      ∀ {d₁ d₂ : ℝ}, d₀ ≤ d₁ → d₁ ≤ d₂ → ∀ x : ℝ,
        TcutRaw ϱ d₁ lo hi Z q (x, y) - TcutRaw ϱ d₂ lo hi Z q (x, y) = Gtail d₁ d₂ (x, y) := by
    filter_upwards [ae_restrict_mem hE_meas, hUnif_d₀] with y hyE hy_d₀
    refine ⟨hyE, ?_⟩
    have hy_abs : |y| ≤ hi := by rcases hyE with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact abs_le.2 ⟨by linarith only [h1, h2, hlo, hlt], by linarith only [h1, h2, hlo, hlt]⟩
    have hclamp_y : clampY hi hhi_pos y = y := (clampY_props hhi_pos).2.1 y (by linarith only [hy_abs])
    -- First show `TcutRaw d Z q (x, y) = TcutRaw d₀ Z q (x, y) - Gtail d₀ d (x, y)` for ALL `d ≥ d₀`, ALL `x`!
    have hsingle : ∀ d : ℝ, d₀ ≤ d → ∀ x : ℝ,
        TcutRaw ϱ d lo hi Z q (x, y) = TcutRaw ϱ d₀ lo hi Z q (x, y) - Gtail d₀ d (x, y) := fun d hd x => by
      have hd_4 : 4 * (hi + 1) ≤ d := hd₀_4.trans hd
      have hint_d₀ : Integrable (fun p : ℝ × ℝ =>
          Gcut ϱ d₀ (x - p.1, y - p.2 + Z (x, y) - Z p) * Set.indicator ((univ : Set ℝ) ×ˢ E) q p) volume := (hy_d₀ x).1
      have hK_int : Integrable (Set.indicator ((univ : Set ℝ) ×ˢ E) (fun p => Ktail d₀ d (x, y) p * q_rep p)) volume :=
        (integrable_indicator_iff (MeasurableSet.univ.prod hE_meas)).2 (hGtail_C1 le_rfl hd (x, y)).2.2
      have hdiff_ae : (fun p : ℝ × ℝ =>
            Gcut ϱ d (x - p.1, y - p.2 + Z (x, y) - Z p) * Set.indicator ((univ : Set ℝ) ×ˢ E) q p) =ᵐ[volume]
          fun p => Gcut ϱ d₀ (x - p.1, y - p.2 + Z (x, y) - Z p) * Set.indicator ((univ : Set ℝ) ×ˢ E) q p -
            Set.indicator ((univ : Set ℝ) ×ˢ E) (fun p => Ktail d₀ d (x, y) p * q_rep p) p := by
        have hstrip := ae_restrict_iff' (MeasurableSet.univ.prod hE_meas) |>.1 hq_eq_strip
        filter_upwards [hstrip] with p hp
        by_cases hm : p ∈ (univ : Set ℝ) ×ˢ E
        · rw [indicator_of_mem hm, indicator_of_mem hm, hp hm]
          have hp_abs : |p.2| ≤ hi := by rcases hm.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact abs_le.2 ⟨by linarith only [h1, h2, hlo, hlt], by linarith only [h1, h2, hlo, hlt]⟩
          have hv : |y - p.2| ≤ 2 * hi := (abs_sub _ _).trans (by linarith only [hy_abs, hp_abs])
          have hΔ : |Z (x, y) - Z p| ≤ 1 / 2 := (abs_sub _ _).trans (by linarith only [hZ_val (x, y), hZ_val p])
          have hrew : y - p.2 + Z (x, y) - Z p = (y - p.2) + (Z (x, y) - Z p) := by ring
          have hG0 := Gcut_eq_no_y_bump ϱ hlo hlt hd₀_4 (u := x - p.1) hv hΔ
          have hGd := Gcut_eq_no_y_bump ϱ hlo hlt hd_4 (u := x - p.1) hv hΔ
          dsimp only [Ktail]
          rw [hclamp_y, invRad_eq_inv_sqrt, hrew, hG0, hGd, one_div]
          ring
        · rw [indicator_of_notMem hm, indicator_of_notMem hm]; ring
      have hint_d : Integrable (fun p : ℝ × ℝ =>
          Gcut ϱ d (x - p.1, y - p.2 + Z (x, y) - Z p) * Set.indicator ((univ : Set ℝ) ×ˢ E) q p) volume :=
        (hint_d₀.sub hK_int).congr hdiff_ae.symm
      have hTd_eq : TcutRaw ϱ d lo hi Z q (x, y) =
          ∫ p : ℝ × ℝ, Gcut ϱ d (x - p.1, y - p.2 + Z (x, y) - Z p) * Set.indicator ((univ : Set ℝ) ×ˢ E) q p := by
        unfold TcutRaw
        rw [Measure.volume_eq_prod, MeasureTheory.integral_prod _ (by rwa [← Measure.volume_eq_prod])]
        refine integral_congr_ae (Eventually.of_forall fun x' => ?_)
        dsimp only
        change ∫ y' in E, Gcut ϱ d (x - x', y - y' + Z (x, y) - Z (x', y')) * q (x', y') = _
        rw [← MeasureTheory.integral_indicator hE_meas]
        refine integral_congr_ae (Eventually.of_forall fun y' => ?_)
        dsimp only
        by_cases hy' : y' ∈ E
        · rw [indicator_of_mem hy', indicator_of_mem (show (x', y') ∈ (univ : Set ℝ) ×ˢ E from ⟨trivial, hy'⟩)]
        · rw [indicator_of_notMem hy', indicator_of_notMem (show (x', y') ∉ (univ : Set ℝ) ×ˢ E from fun h => hy' h.2), mul_zero]
      rw [hTd_eq, integral_congr_ae hdiff_ae, MeasureTheory.integral_sub hint_d₀ hK_int, ← (hy_d₀ x).2.1,
        MeasureTheory.integral_indicator (MeasurableSet.univ.prod hE_meas)]
      congr 1
      refine setIntegral_congr_fun (MeasurableSet.univ.prod hE_meas) fun p hp => ?_
      have hp_abs : |p.2| ≤ hi := by rcases hp.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact abs_le.2 ⟨by linarith only [h1, h2, hlo, hlt], by linarith only [h1, h2, hlo, hlt]⟩
      simp only [hp_abs, ↓reduceIte]
    intro d₁ d₂ hd₁ hd₁₂ x
    rw [hsingle d₁ hd₁ x, hsingle d₂ (hd₁.trans hd₁₂) x]
    have hint1 : IntegrableOn (fun p => if |p.2| ≤ hi then Ktail d₀ d₁ (x, y) p * q_rep p else 0) ((univ : Set ℝ) ×ˢ E) volume :=
      (hGtail_C1 le_rfl hd₁ (x, y)).2.2.congr_fun (fun p hp => by
        have hp_abs : |p.2| ≤ hi := by rcases hp.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact abs_le.2 ⟨by linarith only [h1, h2, hlo, hlt], by linarith only [h1, h2, hlo, hlt]⟩
        simp only [hp_abs, ↓reduceIte]) (MeasurableSet.univ.prod hE_meas)
    have hint2 : IntegrableOn (fun p => if |p.2| ≤ hi then Ktail d₀ d₂ (x, y) p * q_rep p else 0) ((univ : Set ℝ) ×ˢ E) volume :=
      (hGtail_C1 le_rfl (hd₁.trans hd₁₂) (x, y)).2.2.congr_fun (fun p hp => by
        have hp_abs : |p.2| ≤ hi := by rcases hp.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact abs_le.2 ⟨by linarith only [h1, h2, hlo, hlt], by linarith only [h1, h2, hlo, hlt]⟩
        simp only [hp_abs, ↓reduceIte]) (MeasurableSet.univ.prod hE_meas)
    have hsub_G : Gtail d₀ d₂ (x, y) - Gtail d₀ d₁ (x, y) = Gtail d₁ d₂ (x, y) := by
      dsimp only [Gtail]
      rw [← MeasureTheory.integral_sub hint2 hint1]
      refine setIntegral_congr_fun (MeasurableSet.univ.prod hE_meas) fun p hp => ?_
      have hp_abs : |p.2| ≤ hi := by rcases hp.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact abs_le.2 ⟨by linarith only [h1, h2, hlo, hlt], by linarith only [h1, h2, hlo, hlt]⟩
      simp only [hp_abs, ↓reduceIte, Ktail]; ring
    linarith
  -- Step 5: Uniform Cauchy convergence of `d ↦ deriv_x (TcutRaw d Z q) a` on a full-measure set of `a ∂μ`!
  have hae_cauchy : ∀ᵐ a ∂μ,
      ∀ d : ℝ, d₀ ≤ d → |deriv (fun x => TcutRaw ϱ d lo hi Z q (x, a.2)) a.1 - dxT_raw ϱ none lo hi Z q a| ≤ C_tail / d := by
    have hlift : ∀ᵐ a ∂μ, a.2 ∈ E ∧ ∀ {d₁ d₂ : ℝ}, d₀ ≤ d₁ → d₁ ≤ d₂ → ∀ x : ℝ,
        TcutRaw ϱ d₁ lo hi Z q (x, a.2) - TcutRaw ϱ d₂ lo hi Z q (x, a.2) = Gtail d₁ d₂ (x, a.2) :=
      Measure.quasiMeasurePreserving_snd.ae hTcut_eq_Gtail
    filter_upwards [hd₀_ap.1, hlift] with a ha_diff ⟨_, ha_eq⟩
    let D : ℝ → ℝ := fun d => deriv (fun x => TcutRaw ϱ d lo hi Z q (x, a.2)) a.1
    have hD_diff : ∀ d : ℝ, d₀ ≤ d → DifferentiableAt ℝ (fun x => TcutRaw ϱ d lo hi Z q (x, a.2)) a.1 := fun d hd => by
      have heq_f : (fun x => TcutRaw ϱ d lo hi Z q (x, a.2)) =
          fun x => TcutRaw ϱ d₀ lo hi Z q (x, a.2) - Gtail d₀ d (x, a.2) := funext fun x => by linarith [ha_eq le_rfl hd x]
      rw [heq_f]
      exact ha_diff.sub (hGtail_C1 le_rfl hd a).1.differentiableAt
    have hD_cauchy : ∀ d₁ d₂ : ℝ, d₀ ≤ d₁ → d₁ ≤ d₂ → |D d₁ - D d₂| ≤ C_tail / d₁ := fun d₁ d₂ hd₁ hd₁₂ => by
      have heq_f : (fun x => TcutRaw ϱ d₁ lo hi Z q (x, a.2) - TcutRaw ϱ d₂ lo hi Z q (x, a.2)) =
          fun x => Gtail d₁ d₂ (x, a.2) := funext fun x => ha_eq hd₁ hd₁₂ x
      have hhd1 : HasDerivAt (fun x => TcutRaw ϱ d₁ lo hi Z q (x, a.2)) (D d₁) a.1 := (hD_diff d₁ hd₁).hasDerivAt
      have hhd2 : HasDerivAt (fun x => TcutRaw ϱ d₂ lo hi Z q (x, a.2)) (D d₂) a.1 := (hD_diff d₂ (hd₁.trans hd₁₂)).hasDerivAt
      have hhd_sub : HasDerivAt (fun x => Gtail d₁ d₂ (x, a.2)) (D d₁ - D d₂) a.1 := by
        rw [← heq_f]; exact hhd1.sub hhd2
      rw [hhd_sub.unique (hGtail_C1 hd₁ hd₁₂ a).1]
      exact (hGtail_C1 hd₁ hd₁₂ a).2.1
    have hCauchySeq : CauchySeq (fun n : ℕ => D (d₀ + n)) := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨N_c, hNc⟩ := exists_nat_gt (C_tail / ε)
      refine ⟨N_c, fun m hm n hn => ?_⟩
      rw [Real.dist_eq]
      have hlt_eps : ∀ k : ℕ, N_c ≤ k → C_tail / (d₀ + k) < ε := fun k hk => by
        have hk_pos : 0 < d₀ + (k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
        have hk_gt : C_tail / ε < d₀ + (k : ℝ) := by
          have : (N_c : ℝ) ≤ (k : ℝ) := Nat.cast_le.2 hk
          linarith
        rw [div_lt_iff₀ hk_pos]
        have := (div_lt_iff₀ hε).1 hk_gt
        linarith
      rcases le_total m n with hmn | hnm
      · exact (hD_cauchy (d₀ + m) (d₀ + n) (by linarith [Nat.cast_nonneg (α := ℝ) m])
          (by linarith [Nat.cast_le (α := ℝ).2 hmn])).trans_lt (hlt_eps m hm)
      · rw [abs_sub_comm]
        exact (hD_cauchy (d₀ + n) (d₀ + m) (by linarith [Nat.cast_nonneg (α := ℝ) n])
          (by linarith [Nat.cast_le (α := ℝ).2 hnm])).trans_lt (hlt_eps n hn)
    obtain ⟨L, hL_seq⟩ := cauchySeq_tendsto_of_complete hCauchySeq
    have hD_L_le : ∀ d : ℝ, d₀ ≤ d → |D d - L| ≤ C_tail / d := fun d hd => by
      have h1 : Tendsto (fun n : ℕ => |D d - D (d₀ + n)|) atTop (𝓝 |D d - L|) :=
        continuous_abs.continuousAt.tendsto.comp (tendsto_const_nhds.sub hL_seq)
      refine le_of_tendsto h1 ?_
      obtain ⟨N_d, hNd⟩ := exists_nat_gt (d - d₀)
      filter_upwards [eventually_ge_atTop N_d] with n hn
      have hdn : d ≤ d₀ + (n : ℝ) := by
        have : (N_d : ℝ) ≤ (n : ℝ) := Nat.cast_le.2 hn
        linarith
      exact hD_cauchy d (d₀ + n) hd hdn
    have hL_tend : Tendsto D atTop (𝓝 L) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have h0 : Tendsto (fun d : ℝ => C_tail / d) atTop (𝓝 0) := by
        simpa only [mul_zero] using (tendsto_inv_atTop_zero.const_mul C_tail).congr fun d => (div_eq_mul_inv C_tail d).symm
      refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h0
      filter_upwards [eventually_ge_atTop d₀] with d hd
      rw [Real.norm_eq_abs]; exact hD_L_le d hd
    have hL_eq : dxT_raw ϱ none lo hi Z q a = L := hL_tend.limUnder_eq
    rw [hL_eq]; exact hD_L_le
  -- Step 6: Conclude `Integrable (dxT_raw none Z q) μ` and `L¹(μ)` convergence `d₀ + n → none`!
  have hDn_int : ∀ n : ℕ, Integrable (fun a => deriv (fun x => TcutRaw ϱ (d₀ + n) lo hi Z q (x, a.2)) a.1) μ := fun n =>
    (hApprox hN_ge (by linarith [Nat.cast_nonneg (α := ℝ) n] : 4 * (hi + 1) ≤ d₀ + n)
      hδ0 hδ hZ hq_per hq_mem hqn_cd hqn_per hqn_err).2.2.1
  have hdx_ae_tend : ∀ᵐ a ∂μ, Tendsto (fun n : ℕ => deriv (fun x => TcutRaw ϱ (d₀ + n) lo hi Z q (x, a.2)) a.1)
      atTop (𝓝 (dxT_raw ϱ none lo hi Z q a)) := by
    filter_upwards [hae_cauchy] with a ha
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h0 : Tendsto (fun n : ℕ => C_tail / (d₀ + n)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => ((n : ℝ) + d₀)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa only [mul_zero] using (h1.const_mul C_tail).congr fun n => by rw [div_eq_mul_inv, add_comm]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) h0
    rw [Real.norm_eq_abs]; exact ha (d₀ + n) (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hdx_aem : AEStronglyMeasurable (dxT_raw ϱ none lo hi Z q) μ :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hDn_int n).aestronglyMeasurable) hdx_ae_tend
  have hdx_int : Integrable (dxT_raw ϱ none lo hi Z q) μ := by
    have hdom : Integrable (fun a => |deriv (fun x => TcutRaw ϱ d₀ lo hi Z q (x, a.2)) a.1| + C_tail / d₀) μ :=
      hd₀_ap.2.2.1.abs.add (integrable_const _)
    refine hdom.mono' hdx_aem ?_
    filter_upwards [hae_cauchy] with a ha
    rw [Real.norm_eq_abs]
    have h1 := ha d₀ le_rfl
    have h2 := abs_sub_abs_le_abs_sub (dxT_raw ϱ none lo hi Z q a) (deriv (fun x => TcutRaw ϱ d₀ lo hi Z q (x, a.2)) a.1)
    rw [abs_sub_comm] at h1
    linarith
  refine ⟨hDn_int, hdx_int, ?_⟩
  have h0 : Tendsto (fun n : ℕ => (μ univ).toReal * (C_tail / (d₀ + n))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => ((n : ℝ) + d₀)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa only [mul_zero] using ((h1.const_mul C_tail).congr fun n => by rw [div_eq_mul_inv, add_comm]).const_mul (μ univ).toReal
  refine squeeze_zero (fun _ => integral_nonneg fun _ => abs_nonneg _) (fun n => ?_) h0
  calc ∫ a, |deriv (fun x => TcutRaw ϱ (d₀ + n) lo hi Z q (x, a.2)) a.1 - dxT_raw ϱ none lo hi Z q a| ∂μ
      ≤ ∫ _a, C_tail / (d₀ + n) ∂μ :=
        integral_mono_ae ((hDn_int n).sub hdx_int).abs (integrable_const _)
          (hae_cauchy.mono fun a ha => ha (d₀ + n) (by linarith [Nat.cast_nonneg (α := ℝ) n]))
    _ = (μ univ).toReal * (C_tail / (d₀ + n)) := by rw [integral_const, smul_eq_mul, Measure.real]

/-- **FINAL EXPORT 1 (`SQG.kernel_tbound`, BOTH `k = some d` and `k = none`):**
For `1 ≤ m`, `lo < hi`, `N₀ > 0`, there exist `C, ε > 0` (`ε ≤ 1/8`) such that for `d₀ := max (4 * (hi + 1)) 12`,
all `N ≥ N₀`, `k : Option ℝ` (`k = none` or `k = some d` with `d₀ ≤ d`), `0 ≤ δ ≤ ε`, `HasCReg (2πN) (m + 2) δ Z`,
`0 ≤ A`, `J ≤ m`, `(2πN)`-periodic `ZeroExtCyl lo hi m q` with `HmCylJ (2πN) lo hi m J q A`:
`HmCylJ (2πN) lo hi m J (dxT_raw ϱ k lo hi Z q - dxT_raw ϱ k lo hi 0 q) (C * δ * A)`. -/
theorem dxT_sub_zero_HmJ_zeroExt (ϱ : GevreyBump) {lo hi N₀ : ℝ}
    (hlo : 0 < lo) (hlt : lo < hi) (hN₀ : 0 < N₀) {m : ℕ} (hm : 1 ≤ m) :
    ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧ ε ≤ 1 / 8 ∧
      ∀ {N : ℝ} {k : Option ℝ}, N₀ ≤ N → (∀ d, k = some d → max (4 * (hi + 1)) 12 ≤ d) →
      ∀ {Z : ℝ × ℝ → ℝ} {δ : ℝ}, 0 ≤ δ → δ ≤ ε →
        HasCReg (2 * π * N) (m + 2) δ Z →
      ∀ {q : ℝ × ℝ → ℝ} {A : ℝ} {J : ℕ}, 0 ≤ A → J ≤ m →
        (∀ a : ℝ × ℝ, q (a.1 + 2 * π * N, a.2) = q a) →
        ZeroExtCyl lo hi m q →
        HmCylJ (2 * π * N) lo hi m J q A →
        HmCylJ (2 * π * N) lo hi m J
          (fun a => dxT_raw ϱ k lo hi Z q a - dxT_raw ϱ k lo hi (fun _ => 0) q a)
          (C * δ * A) := by
  obtain ⟨C, ε₁, hC_pos, hε₁_pos, hε₁_le, hCut⟩ := dx_TcutRaw_sub_zero_zeroExt_HmJ ϱ hlo hlt hN₀ hm
  obtain ⟨ε₂, hε₂_pos, _, hLim⟩ := ae_tendsto_deriv_TcutRaw_L2 ϱ hlo hlt hN₀
  refine ⟨C, min ε₁ ε₂, hC_pos, lt_min hε₁_pos hε₂_pos, (min_le_left _ _).trans hε₁_le, ?_⟩
  intro N k hN_ge hk Z δ hδ0 hδ hZ q A J hA hJ_le hq_per hq_ze hq_hm
  cases k with
  | some d =>
    have hd : 4 * (hi + 1) ≤ d := (le_max_left _ _).trans (hk d rfl)
    exact hCut hN_ge hd hδ0 (hδ.trans (min_le_left _ _)) hZ hA hJ_le hq_per hq_ze hq_hm
  | none =>
    have hN_pos : 0 < N := lt_of_lt_of_le hN₀ hN_ge
    have hP_pos : 0 < 2 * π * N := by positivity
    let P : ℝ := 2 * π * N
    let μ : Measure (ℝ × ℝ) := cylμ P lo hi
    let d₀ : ℝ := max (4 * (hi + 1)) 12
    have hZ2 : HasCReg P 2 δ Z :=
      ⟨hZ.1.of_le (by exact_mod_cast (show (2 : ℕ) ≤ m + 2 by omega)),
       fun l hl => hZ.2.1 l (by omega), hZ.2.2⟩
    have hq_mem : MemLp q 2 μ := (hq_hm.memLp_two hP_pos hlo hlt hA).1
    have hZ_lim := hLim hN_ge hδ0 (hδ.trans (min_le_right _ _)) hZ2 (fun x y => hq_per (x, y)) hq_mem
    have h0_lim := hLim hN_ge le_rfl hε₂_pos.le (hasCReg_zero P 2) (fun x y => hq_per (x, y)) hq_mem
    have hfn_hm : ∀ n : ℕ, HmCylJ P lo hi m J
        (fun a => deriv (fun x => TcutRaw ϱ (d₀ + n) lo hi Z q (x, a.2)) a.1 -
                  deriv (fun x => TcutRaw ϱ (d₀ + n) lo hi (fun _ => 0) q (x, a.2)) a.1)
        (C * δ * A) := fun n =>
      hCut hN_ge (by linarith [le_max_left (4 * (hi + 1)) 12, Nat.cast_nonneg (α := ℝ) n])
        hδ0 (hδ.trans (min_le_left _ _)) hZ hA hJ_le hq_per hq_ze hq_hm
    have htend : Tendsto (fun n : ℕ => ∫ a, |(deriv (fun x => TcutRaw ϱ (d₀ + n) lo hi Z q (x, a.2)) a.1 -
          deriv (fun x => TcutRaw ϱ (d₀ + n) lo hi (fun _ => 0) q (x, a.2)) a.1) -
        (dxT_raw ϱ none lo hi Z q a - dxT_raw ϱ none lo hi (fun _ => 0) q a)| ∂μ) atTop (𝓝 0) := by
      have hsum0 : Tendsto (fun n : ℕ =>
          (∫ a, |deriv (fun x => TcutRaw ϱ (d₀ + n) lo hi Z q (x, a.2)) a.1 - dxT_raw ϱ none lo hi Z q a| ∂μ) +
          (∫ a, |deriv (fun x => TcutRaw ϱ (d₀ + n) lo hi (fun _ => 0) q (x, a.2)) a.1 - dxT_raw ϱ none lo hi (fun _ => 0) q a| ∂μ))
          atTop (𝓝 0) := by
        simpa only [add_zero] using hZ_lim.2.2.add h0_lim.2.2
      refine squeeze_zero (fun _ => integral_nonneg fun _ => abs_nonneg _) (fun n => ?_) hsum0
      have h1 := ((hZ_lim.1 n).sub hZ_lim.2.1).abs
      have h2 := ((h0_lim.1 n).sub h0_lim.2.1).abs
      have h3 := (((hZ_lim.1 n).sub (h0_lim.1 n)).sub (hZ_lim.2.1.sub h0_lim.2.1)).abs
      simp only [Pi.sub_apply] at h1 h2 h3
      rw [← MeasureTheory.integral_add h1 h2]
      refine integral_mono h3 (h1.add h2) fun a => ?_
      dsimp only [Pi.add_apply]
      have htri : (deriv (fun x => TcutRaw ϱ (d₀ + n) lo hi Z q (x, a.2)) a.1 -
            deriv (fun x => TcutRaw ϱ (d₀ + n) lo hi (fun _ => 0) q (x, a.2)) a.1) -
          (dxT_raw ϱ none lo hi Z q a - dxT_raw ϱ none lo hi (fun _ => 0) q a) =
          (deriv (fun x => TcutRaw ϱ (d₀ + n) lo hi Z q (x, a.2)) a.1 - dxT_raw ϱ none lo hi Z q a) -
          (deriv (fun x => TcutRaw ϱ (d₀ + n) lo hi (fun _ => 0) q (x, a.2)) a.1 - dxT_raw ϱ none lo hi (fun _ => 0) q a) := by ring
      rw [htri]; exact abs_sub _ _
    exact HmCylJ_of_tendsto_L1 hP_pos hlo hlt m J (hZ_lim.2.1.sub h0_lim.2.1) htend hfn_hm

/-- **FINAL EXPORT 2 (`SQG.kernel_tbound_horizontal`, BOTH `k = some d` and `k = none`):**
For `lo < hi`, `N₀ > 0`, `m : ℕ`, there exist `C, ε > 0` (`ε ≤ 1/8`) such that for `d₀ := max (4 * (hi + 1)) 12`,
all `N ≥ N₀`, `k : Option ℝ` (`k = none` or `k = some d` with `d₀ ≤ d`), `0 ≤ δ ≤ ε`, `HasCReg (2πN) (m + 2) δ Z`,
`0 ≤ A`, `i ≤ m`, `(2πN)`-periodic `q` (NO boundary condition!) with `HmCylJ (2πN) lo hi i 0 q A`:
`HmCylJ (2πN) lo hi i 0 (dxT_raw ϱ k lo hi Z q - dxT_raw ϱ k lo hi 0 q) (C * δ * A)`. -/
theorem dxT_sub_zero_Hm0_horizontal (ϱ : GevreyBump) {lo hi N₀ : ℝ}
    (hlo : 0 < lo) (hlt : lo < hi) (hN₀ : 0 < N₀) (m : ℕ) :
    ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧ ε ≤ 1 / 8 ∧
      ∀ {N : ℝ} {k : Option ℝ}, N₀ ≤ N → (∀ d, k = some d → max (4 * (hi + 1)) 12 ≤ d) →
      ∀ {Z : ℝ × ℝ → ℝ} {δ : ℝ}, 0 ≤ δ → δ ≤ ε →
        HasCReg (2 * π * N) (m + 2) δ Z →
      ∀ {q : ℝ × ℝ → ℝ} {A : ℝ} {i : ℕ}, 0 ≤ A → i ≤ m →
        (∀ a : ℝ × ℝ, q (a.1 + 2 * π * N, a.2) = q a) →
        HmCylJ (2 * π * N) lo hi i 0 q A →
        HmCylJ (2 * π * N) lo hi i 0
          (fun a => dxT_raw ϱ k lo hi Z q a - dxT_raw ϱ k lo hi (fun _ => 0) q a)
          (C * δ * A) := by
  obtain ⟨C, ε₁, hC_pos, hε₁_pos, hε₁_le, hCut⟩ := dx_TcutRaw_sub_zero_horizontal_Hm0 ϱ hlo hlt hN₀ m
  obtain ⟨ε₂, hε₂_pos, _, hLim⟩ := ae_tendsto_deriv_TcutRaw_L2 ϱ hlo hlt hN₀
  refine ⟨C, min ε₁ ε₂, hC_pos, lt_min hε₁_pos hε₂_pos, (min_le_left _ _).trans hε₁_le, ?_⟩
  intro N k hN_ge hk Z δ hδ0 hδ hZ q A i hA hi_le hq_per hq_hm
  cases k with
  | some d =>
    have hd : 4 * (hi + 1) ≤ d := (le_max_left _ _).trans (hk d rfl)
    exact hCut hN_ge hd hδ0 (hδ.trans (min_le_left _ _)) hZ hA hi_le hq_per hq_hm
  | none =>
    have hN_pos : 0 < N := lt_of_lt_of_le hN₀ hN_ge
    have hP_pos : 0 < 2 * π * N := by positivity
    let P : ℝ := 2 * π * N
    let μ : Measure (ℝ × ℝ) := cylμ P lo hi
    let d₀ : ℝ := max (4 * (hi + 1)) 12
    have hZ2 : HasCReg P 2 δ Z :=
      ⟨hZ.1.of_le (by exact_mod_cast (show (2 : ℕ) ≤ m + 2 by omega)),
       fun l hl => hZ.2.1 l (by omega), hZ.2.2⟩
    have hq_mem : MemLp q 2 μ := (hq_hm.memLp_two hP_pos hlo hlt hA).1
    have hZ_lim := hLim hN_ge hδ0 (hδ.trans (min_le_right _ _)) hZ2 (fun x y => hq_per (x, y)) hq_mem
    have h0_lim := hLim hN_ge le_rfl hε₂_pos.le (hasCReg_zero P 2) (fun x y => hq_per (x, y)) hq_mem
    have hfn_hm : ∀ n : ℕ, HmCylJ P lo hi i 0
        (fun a => deriv (fun x => TcutRaw ϱ (d₀ + n) lo hi Z q (x, a.2)) a.1 -
                  deriv (fun x => TcutRaw ϱ (d₀ + n) lo hi (fun _ => 0) q (x, a.2)) a.1)
        (C * δ * A) := fun n =>
      hCut hN_ge (by linarith [le_max_left (4 * (hi + 1)) 12, Nat.cast_nonneg (α := ℝ) n])
        hδ0 (hδ.trans (min_le_left _ _)) hZ hA hi_le hq_per hq_hm
    have htend : Tendsto (fun n : ℕ => ∫ a, |(deriv (fun x => TcutRaw ϱ (d₀ + n) lo hi Z q (x, a.2)) a.1 -
          deriv (fun x => TcutRaw ϱ (d₀ + n) lo hi (fun _ => 0) q (x, a.2)) a.1) -
        (dxT_raw ϱ none lo hi Z q a - dxT_raw ϱ none lo hi (fun _ => 0) q a)| ∂μ) atTop (𝓝 0) := by
      have hsum0 : Tendsto (fun n : ℕ =>
          (∫ a, |deriv (fun x => TcutRaw ϱ (d₀ + n) lo hi Z q (x, a.2)) a.1 - dxT_raw ϱ none lo hi Z q a| ∂μ) +
          (∫ a, |deriv (fun x => TcutRaw ϱ (d₀ + n) lo hi (fun _ => 0) q (x, a.2)) a.1 - dxT_raw ϱ none lo hi (fun _ => 0) q a| ∂μ))
          atTop (𝓝 0) := by
        simpa only [add_zero] using hZ_lim.2.2.add h0_lim.2.2
      refine squeeze_zero (fun _ => integral_nonneg fun _ => abs_nonneg _) (fun n => ?_) hsum0
      have h1 := ((hZ_lim.1 n).sub hZ_lim.2.1).abs
      have h2 := ((h0_lim.1 n).sub h0_lim.2.1).abs
      have h3 := (((hZ_lim.1 n).sub (h0_lim.1 n)).sub (hZ_lim.2.1.sub h0_lim.2.1)).abs
      simp only [Pi.sub_apply] at h1 h2 h3
      rw [← MeasureTheory.integral_add h1 h2]
      refine integral_mono h3 (h1.add h2) fun a => ?_
      dsimp only [Pi.add_apply]
      have htri : (deriv (fun x => TcutRaw ϱ (d₀ + n) lo hi Z q (x, a.2)) a.1 -
            deriv (fun x => TcutRaw ϱ (d₀ + n) lo hi (fun _ => 0) q (x, a.2)) a.1) -
          (dxT_raw ϱ none lo hi Z q a - dxT_raw ϱ none lo hi (fun _ => 0) q a) =
          (deriv (fun x => TcutRaw ϱ (d₀ + n) lo hi Z q (x, a.2)) a.1 - dxT_raw ϱ none lo hi Z q a) -
          (deriv (fun x => TcutRaw ϱ (d₀ + n) lo hi (fun _ => 0) q (x, a.2)) a.1 - dxT_raw ϱ none lo hi (fun _ => 0) q a) := by ring
      rw [htri]; exact abs_sub _ _
    exact HmCylJ_of_tendsto_L1 hP_pos hlo hlt i 0 (hZ_lim.2.1.sub h0_lim.2.1) htend hfn_hm

end SQG.KernelDxT

