/-
Kernel integral representation and derivatives of `𝒰 f` away from the support of `f`,
for any continuous periodic `f` vanishing near the origin (proved via smooth periodic
mollification and `velKernel_repr`).

Used for:
- `measured_cont` and `measured_tendsto` in `Sqg/Choice/Fields.lean`
- `first_est`, `three_hyp`, `v0_gevrey`, `matrix_step`, `lemma_lip` in `Sqg/Choice/Main.lean`
-/
import Sqg.Choice.Periodize
import Sqg.Choice.ParamsFrame
import Sqg.Torus.KernelJac

open Real Set Filter Topology MeasureTheory Metric
open scoped ContDiff

noncomputable section

namespace SQG

namespace ChoiceAux

/-! ### Elementary algebra for `IsSQGVelocity` -/

lemma isSQGVelocity_const (c : ℝ) : IsSQGVelocity (fun _ => c) 0 := by
  refine ⟨continuous_const, fun _ _ => ⟨rfl, rfl⟩, ?_, ?_, ?_⟩
  · simp [fourierCoeff]
  · simp [fourierCoeff]
  · intro k hk
    have hconst : fourierCoeff (fun _ => (c : ℂ)) k = 0 := by
      have h1 : (fun _ : ℝ × ℝ => (c : ℂ)) = fun z => (c : ℂ) * ek 0 z := by
        funext z; simp [ek]
      rw [h1, fourierCoeff_const_mul, fourierCoeff_ek,
        ite_eq_right (Ne.symm hk), mul_zero]
    rw [hconst]
    simp [fourierCoeff]

lemma isSQGVelocity_smul {f : ℝ × ℝ → ℝ} {u : ℝ × ℝ → ℝ × ℝ} (a : ℝ) (h : IsSQGVelocity f u) :
    IsSQGVelocity (fun z => a * f z) (fun z => a • u z) := by
  obtain ⟨hc, hp, h10, h20, h3⟩ := h
  refine ⟨hc.const_smul a, fun x y => ⟨by simp [(hp x y).1], by simp [(hp x y).2]⟩,
    ?_, ?_, ?_⟩
  · have : (fun x => (((a • u x).1 : ℝ) : ℂ)) = fun x => (a : ℂ) * ((u x).1 : ℂ) := by
      funext x; simp
    rw [this, fourierCoeff_const_mul, h10, mul_zero]
  · have : (fun x => (((a • u x).2 : ℝ) : ℂ)) = fun x => (a : ℂ) * ((u x).2 : ℂ) := by
      funext x; simp
    rw [this, fourierCoeff_const_mul, h20, mul_zero]
  · intro k hk
    have e1 : (fun x => (((a • u x).1 : ℝ) : ℂ)) = fun x => (a : ℂ) * ((u x).1 : ℂ) := by
      funext x; simp
    have e2 : (fun x => (((a • u x).2 : ℝ) : ℂ)) = fun x => (a : ℂ) * ((u x).2 : ℂ) := by
      funext x; simp
    have ef : (fun x => ((a * f x : ℝ) : ℂ)) = fun x => (a : ℂ) * (f x : ℂ) := by
      funext x; simp
    rw [e1, e2, ef, fourierCoeff_const_mul, fourierCoeff_const_mul,
      fourierCoeff_const_mul, (h3 k hk).1, (h3 k hk).2]
    exact ⟨by ring, by ring⟩

lemma isSQGVelocity_sub {f g : ℝ × ℝ → ℝ} {u v : ℝ × ℝ → ℝ × ℝ}
    (hf : Continuous f) (hg : Continuous g) (hu : IsSQGVelocity f u) (hv : IsSQGVelocity g v) :
    IsSQGVelocity (fun z => f z - g z) (fun z => u z - v z) := by
  obtain ⟨huc, hup, hu1, hu2, hu3⟩ := hu
  obtain ⟨hvc, hvp, hv1, hv2, hv3⟩ := hv
  have hfc : Continuous (fun z => (f z : ℂ)) := Complex.continuous_ofReal.comp hf
  have hgc : Continuous (fun z => (g z : ℂ)) := Complex.continuous_ofReal.comp hg
  have hu1c : Continuous (fun z => ((u z).1 : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_fst.comp huc)
  have hv1c : Continuous (fun z => ((v z).1 : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_fst.comp hvc)
  have hu2c : Continuous (fun z => ((u z).2 : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_snd.comp huc)
  have hv2c : Continuous (fun z => ((v z).2 : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_snd.comp hvc)
  refine ⟨huc.sub hvc, fun x y => ⟨by simp [(hup x y).1, (hvp x y).1],
      by simp [(hup x y).2, (hvp x y).2]⟩, ?_, ?_, ?_⟩
  · have e : (fun x => (((u x - v x).1 : ℝ) : ℂ)) = fun x => ((u x).1 : ℂ) - ((v x).1 : ℂ) := by
      funext x; simp
    rw [e, fourierCoeff_sub hu1c hv1c, hu1, hv1, sub_zero]
  · have e : (fun x => (((u x - v x).2 : ℝ) : ℂ)) = fun x => ((u x).2 : ℂ) - ((v x).2 : ℂ) := by
      funext x; simp
    rw [e, fourierCoeff_sub hu2c hv2c, hu2, hv2, sub_zero]
  · intro k hk
    have e1 : (fun x => (((u x - v x).1 : ℝ) : ℂ)) = fun x => ((u x).1 : ℂ) - ((v x).1 : ℂ) := by
      funext x; simp
    have e2 : (fun x => (((u x - v x).2 : ℝ) : ℂ)) = fun x => ((u x).2 : ℂ) - ((v x).2 : ℂ) := by
      funext x; simp
    have ef : (fun x => ((f x - g x : ℝ) : ℂ)) = fun x => (f x : ℂ) - (g x : ℂ) := by
      funext x; simp
    rw [e1, e2, ef, fourierCoeff_sub hu1c hv1c, fourierCoeff_sub hu2c hv2c,
      fourierCoeff_sub hfc hgc, (hu3 k hk).1, (hu3 k hk).2, (hv3 k hk).1, (hv3 k hk).2]
    exact ⟨by ring, by ring⟩

lemma isSQGVelocity_sub_const {f : ℝ × ℝ → ℝ} {u : ℝ × ℝ → ℝ × ℝ} (c : ℝ)
    (hf : Continuous f) (hu : IsSQGVelocity f u) :
    IsSQGVelocity (fun z => f z - c) u := by
  simpa using isSQGVelocity_sub hf continuous_const hu (isSQGVelocity_const c)

/-! ### Smooth periodic mollifier on the torus -/

/-- Unnormalized periodic mollifier of radius `ε` built from a fixed Gevrey bump. -/
def rawMoll (ϱ : GevreyBump) (ε : ℝ) (z : ℝ × ℝ) : ℝ :=
  rescaledCutoff ϱ ε z

lemma rawMoll_contDiff (ϱ : GevreyBump) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ContDiff ℝ ∞ (rawMoll ϱ ε) := by
  have hεpi : ε < π := lt_of_le_of_lt hε1 (by linarith [pi_gt_three])
  obtain ⟨r, hr1, hr0⟩ := ϱ.support
  have hsupp : ∀ z : ℝ × ℝ, ε < |z.1| ∨ ε < |z.2| → baseCutoff ϱ (ε⁻¹ • z) = 0 := by
    intro z hz
    simp only [baseCutoff, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    rcases hz with h1 | h2
    · have : r ≤ |ε⁻¹ * z.1| := by
        rw [abs_mul, abs_inv, abs_of_pos hε, inv_mul_eq_div, le_div_iff₀ hε]; nlinarith
      simp [hr0 _ this]
    · have : r ≤ |ε⁻¹ * z.2| := by
        rw [abs_mul, abs_inv, abs_of_pos hε, inv_mul_eq_div, le_div_iff₀ hε]; nlinarith
      simp [hr0 _ this]
  exact periodize_contDiff hεpi hsupp ((baseCutoff_contDiff ϱ).comp (contDiff_id.const_smul ε⁻¹))

lemma rawMoll_periodic (ϱ : GevreyBump) (ε : ℝ) : Periodic2 (rawMoll ϱ ε) := by
  unfold rawMoll rescaledCutoff
  exact periodize_periodic _

lemma rawMoll_nonneg (ϱ : GevreyBump) (ε : ℝ) (z : ℝ × ℝ) : 0 ≤ rawMoll ϱ ε z :=
  mul_nonneg (ϱ.range _).1 (ϱ.range _).1

lemma rawMoll_zero_of_norm_ge (ϱ : GevreyBump) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    {z : ℝ × ℝ} (hz : z ∈ cell) (hn : ε ≤ ‖z‖) : rawMoll ϱ ε z = 0 := by
  have hεpi : ε < π := lt_of_le_of_lt hε1 (by linarith [pi_gt_three])
  obtain ⟨r, hr1, hr0⟩ := ϱ.support
  have hsupp : ∀ w : ℝ × ℝ, ε < |w.1| ∨ ε < |w.2| → baseCutoff ϱ (ε⁻¹ • w) = 0 := by
    intro w hw
    simp only [baseCutoff, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    rcases hw with h1 | h2
    · have : r ≤ |ε⁻¹ * w.1| := by
        rw [abs_mul, abs_inv, abs_of_pos hε, inv_mul_eq_div, le_div_iff₀ hε]; nlinarith
      simp [hr0 _ this]
    · have : r ≤ |ε⁻¹ * w.2| := by
        rw [abs_mul, abs_inv, abs_of_pos hε, inv_mul_eq_div, le_div_iff₀ hε]; nlinarith
      simp [hr0 _ this]
  rw [rawMoll, rescaledCutoff,
    periodize_eq_self_of_abs_le_pi hεpi hsupp (abs_le.2 hz.1) (abs_le.2 hz.2)]
  rw [Prod.norm_def, le_max_iff] at hn
  simp only [baseCutoff, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  rcases hn with h1 | h2
  · have : r ≤ |ε⁻¹ * z.1| := by
      rw [abs_mul, abs_inv, abs_of_pos hε, inv_mul_eq_div, le_div_iff₀ hε]
      have h1' : ε ≤ |z.1| := h1
      nlinarith
    simp [hr0 _ this]
  · have : r ≤ |ε⁻¹ * z.2| := by
      rw [abs_mul, abs_inv, abs_of_pos hε, inv_mul_eq_div, le_div_iff₀ hε]
      have h2' : ε ≤ |z.2| := h2
      nlinarith
    simp [hr0 _ this]

lemma rawMoll_integral_pos (ϱ : GevreyBump) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    0 < ∫ y in cell, rawMoll ϱ ε y := by
  have hεpi : ε < π := lt_of_le_of_lt hε1 (by linarith [pi_gt_three])
  set s := Icc (-(ε / 2)) (ε / 2) ×ˢ Icc (-(ε / 2)) (ε / 2)
  have hs_sub : s ⊆ cell := by
    intro y hy
    exact ⟨⟨by linarith [hy.1.1], by linarith [hy.1.2]⟩,
      ⟨by linarith [hy.2.1], by linarith [hy.2.2]⟩⟩
  have h1_on : ∀ y ∈ s, rawMoll ϱ ε y = 1 := by
    intro y hy
    have h1 : |y.1| ≤ ε / 2 := abs_le.2 hy.1
    have h2 : |y.2| ≤ ε / 2 := abs_le.2 hy.2
    have h1' : -π ≤ y.1 ∧ y.1 < π := ⟨by linarith [hy.1.1], by linarith [hy.1.2]⟩
    have h2' : -π ≤ y.2 ∧ y.2 < π := ⟨by linarith [hy.2.1], by linarith [hy.2.2]⟩
    simp only [rawMoll, rescaledCutoff, periodize,
      PeriodizeAux.wrap_eq_self h1'.1 h1'.2, PeriodizeAux.wrap_eq_self h2'.1 h2'.2,
      baseCutoff, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    have ha1 : |ε⁻¹ * y.1| ≤ 1 / 2 := by
      rw [abs_mul, abs_inv, abs_of_pos hε, inv_mul_eq_div, div_le_iff₀ hε]; linarith
    have ha2 : |ε⁻¹ * y.2| ≤ 1 / 2 := by
      rw [abs_mul, abs_inv, abs_of_pos hε, inv_mul_eq_div, div_le_iff₀ hε]; linarith
    rw [ϱ.one _ ha1, ϱ.one _ ha2, mul_one]
  have hint : IntegrableOn (rawMoll ϱ ε) cell :=
    (rawMoll_contDiff ϱ hε hε1).continuous.continuousOn.integrableOn_compact isCompact_cell
  have hmono : ∫ y in s, rawMoll ϱ ε y ≤ ∫ y in cell, rawMoll ϱ ε y :=
    setIntegral_mono_set hint (Filter.Eventually.of_forall fun y => rawMoll_nonneg ϱ ε y)
      (Filter.Eventually.of_forall fun _ hy => hs_sub hy)
  have hs_val : ∫ y in s, rawMoll ϱ ε y = ε ^ 2 := by
    rw [setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc) h1_on,
      setIntegral_const, smul_eq_mul, mul_one, Measure.real_def, Measure.volume_eq_prod,
      Measure.prod_prod, Real.volume_Icc, ← ENNReal.ofReal_mul (by linarith),
      ENNReal.toReal_ofReal (by nlinarith)]
    ring
  rw [hs_val] at hmono
  linarith [sq_pos_of_pos hε]

/-- Normalized smooth periodic mollifier `η_ε` with `∫_{cell} η_ε = 1`. -/
def moll (ϱ : GevreyBump) (ε : ℝ) (z : ℝ × ℝ) : ℝ :=
  (∫ y in cell, rawMoll ϱ ε y)⁻¹ * rawMoll ϱ ε z

lemma moll_contDiff (ϱ : GevreyBump) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ContDiff ℝ ∞ (moll ϱ ε) :=
  contDiff_const.mul (rawMoll_contDiff ϱ hε hε1)

lemma moll_periodic (ϱ : GevreyBump) (ε : ℝ) : Periodic2 (moll ϱ ε) :=
  fun x y => ⟨by simp [moll, (rawMoll_periodic ϱ ε x y).1],
    by simp [moll, (rawMoll_periodic ϱ ε x y).2]⟩

lemma moll_nonneg (ϱ : GevreyBump) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (z : ℝ × ℝ) :
    0 ≤ moll ϱ ε z :=
  mul_nonneg (inv_nonneg.2 (rawMoll_integral_pos ϱ hε hε1).le) (rawMoll_nonneg ϱ ε z)

lemma moll_integral_eq_one (ϱ : GevreyBump) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∫ y in cell, moll ϱ ε y = 1 := by
  unfold moll
  rw [integral_const_mul, inv_mul_cancel₀ (rawMoll_integral_pos ϱ hε hε1).ne']

lemma moll_zero_of_norm_ge (ϱ : GevreyBump) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    {z : ℝ × ℝ} (hz : z ∈ cell) (hn : ε ≤ ‖z‖) : moll ϱ ε z = 0 := by
  simp [moll, rawMoll_zero_of_norm_ge ϱ hε hε1 hz hn]

/-! ### Periodic convolution on `cell` and its Fourier coefficients -/

/-- Periodic convolution `(g * η)(x) = ∫_{cell} g(x - y) • η(y) dy`. -/
def cellConv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ × ℝ → E) (η : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : E :=
  ∫ y in cell, η y • g (x - y)

lemma cellConv_periodic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ × ℝ → E} (hg : Periodic2 g) (η : ℝ × ℝ → ℝ) :
    Periodic2 (cellConv g η) := by
  intro a b
  constructor
  · refine setIntegral_congr_fun measurableSet_cell fun y _ => ?_
    have e : (a + 2 * π, b) - y = ((a - y.1) + 2 * π, b - y.2) := Prod.ext (by simp; ring) (by simp)
    rw [e, (hg (a - y.1) (b - y.2)).1]; rfl
  · refine setIntegral_congr_fun measurableSet_cell fun y _ => ?_
    have e : (a, b + 2 * π) - y = (a - y.1, (b - y.2) + 2 * π) := Prod.ext (by simp) (by simp; ring)
    rw [e, (hg (a - y.1) (b - y.2)).2]; rfl

lemma cellConv_continuous {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ × ℝ → E} {η : ℝ × ℝ → ℝ} (hg : Continuous g) (hη : Continuous η) :
    Continuous (cellConv g η) := by
  rw [← continuousOn_univ]
  refine continuousOn_setIntegral isCompact_cell (Φ := fun x y => η y • g (x - y)) ?_
  exact ((hη.comp continuous_snd).smul (hg.comp (continuous_fst.sub continuous_snd))).continuousOn

lemma cellConv_comm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ × ℝ → E} {η : ℝ × ℝ → ℝ} (hg : Continuous g) (hgp : Periodic2 g)
    (hη : Continuous η) (hηp : Periodic2 η) (x : ℝ × ℝ) :
    cellConv g η x = ∫ u in cell, η (x - u) • g u := by
  unfold cellConv
  have hcell_neg : Neg.neg ⁻¹' cell = cell := by
    ext ⟨a, b⟩
    simp only [mem_preimage, cell, mem_prod, mem_Icc, Prod.fst_neg, Prod.snd_neg]
    constructor <;> rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ <;>
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hmp := Measure.measurePreserving_neg (volume : Measure (ℝ × ℝ))
  have h1 : ∫ y in cell, η y • g (x - y) = ∫ y in cell, η (-y) • g (x + y) := by
    have h := hmp.setIntegral_preimage_emb (MeasurableEquiv.neg (ℝ × ℝ)).measurableEmbedding
      (fun y => η (-y) • g (x + y)) cell
    rw [hcell_neg] at h
    simpa [sub_eq_add_neg] using h
  rw [h1]
  have hF : Periodic2 (fun u => η (x - u) • g u) := by
    intro a b
    have hη1 : η (x - (a + 2 * π, b)) = η (x - (a, b)) := by
      have e1 : x - (a + 2 * π, b) = (x.1 - a - 2 * π, x.2 - b) := Prod.ext (by simp; ring) (by simp)
      have e2 : x - (a, b) = ((x.1 - a - 2 * π) + 2 * π, x.2 - b) := Prod.ext (by simp) (by simp)
      rw [e1, e2, (hηp _ _).1]
    have hη2 : η (x - (a, b + 2 * π)) = η (x - (a, b)) := by
      have e1 : x - (a, b + 2 * π) = (x.1 - a, x.2 - b - 2 * π) := Prod.ext (by simp) (by simp; ring)
      have e2 : x - (a, b) = (x.1 - a, (x.2 - b - 2 * π) + 2 * π) := Prod.ext (by simp) (by simp)
      rw [e1, e2, (hηp _ _).2]
    exact ⟨by simp only [hη1, (hgp a b).1], by simp only [hη2, (hgp a b).2]⟩
  have hint : IntegrableOn (fun y => η (x - (x + y)) • g (x + y)) cell := by
    have hc : Continuous (fun y => η (x - (x + y)) • g (x + y)) :=
      (hη.comp (continuous_const.sub (continuous_const.add continuous_id))).smul
        (hg.comp (continuous_const.add continuous_id))
    exact hc.continuousOn.integrableOn_compact isCompact_cell
  have hsh := (Repr.integral_cell_shift hF x hint).2
  rw [hsh]
  refine setIntegral_congr_fun measurableSet_cell fun y _ => ?_
  rw [sub_add_cancel_left]

lemma cellConv_contDiff {g : ℝ × ℝ → ℝ} {η : ℝ × ℝ → ℝ}
    (hg : Continuous g) (hgp : Periodic2 g) (hη : ContDiff ℝ ∞ η) (hηp : Periodic2 η) :
    ContDiff ℝ ∞ (cellConv g η) := by
  have heq : cellConv g η = fun x => ∫ u in cell, η (x - u) * g u := by
    funext x
    simpa [smul_eq_mul] using cellConv_comm hg hgp hη.continuous hηp x
  rw [heq, ← contDiffOn_univ]
  refine contDiffOn_setIntegral convex_univ uniqueDiffOn_univ isCompact_cell ?_ ?_
  · intro u _
    exact ((hη.comp (contDiff_id.sub contDiff_const)).mul contDiff_const).contDiffOn
  · intro m
    have hder : ∀ q : (ℝ × ℝ) × (ℝ × ℝ),
        iteratedFDerivWithin ℝ m (fun x => η (x - q.2) * g q.2) univ q.1 =
          g q.2 • iteratedFDeriv ℝ m η (q.1 - q.2) := by
      intro q
      rw [iteratedFDerivWithin_univ]
      have h1 : (fun x => η (x - q.2) * g q.2) = fun x => g q.2 • η (x - q.2) := by
        funext x; simp [mul_comm]
      rw [h1]
      have hcd : ContDiffAt ℝ m (fun x => η (x - q.2)) q.1 :=
        ((hη.comp (contDiff_id.sub contDiff_const)).contDiffAt).of_le (mod_cast le_top)
      rw [iteratedFDeriv_const_smul_apply' (a := g q.2) hcd,
        iteratedFDeriv_comp_sub (𝕜 := ℝ) (f := η) (n := m) (a := q.2) (x := q.1)]
    have hcont : Continuous (fun q : (ℝ × ℝ) × (ℝ × ℝ) => g q.2 • iteratedFDeriv ℝ m η (q.1 - q.2)) :=
      (hg.comp continuous_snd).smul
        ((hη.continuous_iteratedFDeriv (mod_cast le_top)).comp (continuous_fst.sub continuous_snd))
    exact hcont.continuousOn.congr fun q _ => hder q

lemma fourierCoeff_cellConv_complex {g : ℝ × ℝ → ℂ} {η : ℝ × ℝ → ℝ}
    (hg : Continuous g) (hgp : Periodic2 g) (hη : Continuous η) (k : ℤ × ℤ) :
    fourierCoeff (fun x => ∫ y in cell, (η y : ℂ) * g (x - y)) k =
      (∫ y in cell, (η y : ℂ) * ek (-k) y) * fourierCoeff g k := by
  have hconv_c : Continuous (fun x => ∫ y in cell, (η y : ℂ) * g (x - y)) := by
    rw [← continuousOn_univ]
    refine continuousOn_setIntegral isCompact_cell (Φ := fun x y => (η y : ℂ) * g (x - y)) ?_
    exact ((Complex.continuous_ofReal.comp (hη.comp continuous_snd)).mul
      (hg.comp (continuous_fst.sub continuous_snd))).continuousOn
  rw [fourierCoeff_eq hconv_c k, fourierCoeff_eq hg k]
  have hΦc : Continuous (fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
      ek (-k) p.1 * ((η p.2 : ℂ) * g (p.1 - p.2))) :=
    ((continuous_ek (-k)).comp continuous_fst).mul
      ((Complex.continuous_ofReal.comp (hη.comp continuous_snd)).mul
        (hg.comp (continuous_fst.sub continuous_snd)))
  have hΦint : Integrable (fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
      ek (-k) p.1 * ((η p.2 : ℂ) * g (p.1 - p.2)))
      ((volume.restrict Q).prod (volume.restrict cell)) := by
    rw [Measure.prod_restrict]
    exact hΦc.continuousOn.integrableOn_compact (isCompact_Q.prod isCompact_cell)
  have hpull : ∀ x : ℝ × ℝ,
      ek (-k) x * (∫ y in cell, (η y : ℂ) * g (x - y)) =
        ∫ y in cell, ek (-k) x * ((η y : ℂ) * g (x - y)) := fun x =>
    (integral_const_mul _ _).symm
  simp_rw [hpull]
  rw [integral_integral_swap hΦint]
  have hinner : ∀ y : ℝ × ℝ,
      ∫ x in Q, ek (-k) x * ((η y : ℂ) * g (x - y)) =
        ((η y : ℂ) * ek (-k) y) * ∫ x in Q, ek (-k) x * g x := by
    intro y
    have hshift : ∫ x in Q, ek (-k) x * ((η y : ℂ) * g (x - y)) =
        ∫ x in Q, ek (-k) (x + y) * ((η y : ℂ) * g (x + y - y)) := by
      have hc : Continuous (fun x => ek (-k) x * ((η y : ℂ) * g (x - y))) :=
        (continuous_ek (-k)).mul (continuous_const.mul (hg.comp (continuous_id.sub continuous_const)))
      have hp : Periodic2 (fun x => ek (-k) x * ((η y : ℂ) * g (x - y))) := by
        refine (periodic2_ek (-k)).mul (fun a b => ?_)
        have e1 : (a + 2 * π, b) - y = ((a - y.1) + 2 * π, b - y.2) := Prod.ext (by simp; ring) (by simp)
        have e2 : (a, b + 2 * π) - y = (a - y.1, (b - y.2) + 2 * π) := Prod.ext (by simp) (by simp; ring)
        exact ⟨by simp only [e1, (hgp _ _).1]; rfl, by simp only [e2, (hgp _ _).2]; rfl⟩
      exact (setIntegral_shift hc hp y).symm
    rw [hshift]
    have hrew : (fun x : ℝ × ℝ => ek (-k) (x + y) * ((η y : ℂ) * g (x + y - y))) =
        fun x => ((η y : ℂ) * ek (-k) y) * (ek (-k) x * g x) := by
      funext x
      rw [ek_add, add_sub_cancel_right]
      ring
    rw [hrew, integral_const_mul]
  simp_rw [hinner]
  rw [integral_mul_const]
  ring

lemma cellConv_isSQGVelocity {f : ℝ × ℝ → ℝ} {v : ℝ × ℝ → ℝ × ℝ} {η : ℝ × ℝ → ℝ}
    (hf : Continuous f) (hfp : Periodic2 f) (hv : IsSQGVelocity f v) (hη : Continuous η) :
    IsSQGVelocity (cellConv f η) (cellConv v η) := by
  obtain ⟨hvc, hvp, hv10, hv20, hv3⟩ := hv
  have h1c : Continuous (fun z => ((v z).1 : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_fst.comp hvc)
  have h2c : Continuous (fun z => ((v z).2 : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_snd.comp hvc)
  have hfc : Continuous (fun z => (f z : ℂ)) := Complex.continuous_ofReal.comp hf
  have hconv1 : (fun x => (((cellConv v η x).1 : ℝ) : ℂ)) =
      fun x => ∫ y in cell, (η y : ℂ) * ((v (x - y)).1 : ℂ) := by
    funext x
    have hint : IntegrableOn (fun y => η y • v (x - y)) cell :=
      (hη.smul (hvc.comp (continuous_const.sub continuous_id))).continuousOn.integrableOn_compact
        isCompact_cell
    have hfst : (cellConv v η x).1 = ∫ y in cell, η y * (v (x - y)).1 := by
      unfold cellConv
      exact ((ContinuousLinearMap.fst ℝ ℝ ℝ).integral_comp_comm hint).symm
    rw [hfst, ← integral_complex_ofReal]
    congr 1; funext y; simp
  have hconv2 : (fun x => (((cellConv v η x).2 : ℝ) : ℂ)) =
      fun x => ∫ y in cell, (η y : ℂ) * ((v (x - y)).2 : ℂ) := by
    funext x
    have hint : IntegrableOn (fun y => η y • v (x - y)) cell :=
      (hη.smul (hvc.comp (continuous_const.sub continuous_id))).continuousOn.integrableOn_compact
        isCompact_cell
    have hsnd : (cellConv v η x).2 = ∫ y in cell, η y * (v (x - y)).2 := by
      unfold cellConv
      exact ((ContinuousLinearMap.snd ℝ ℝ ℝ).integral_comp_comm hint).symm
    rw [hsnd, ← integral_complex_ofReal]
    congr 1; funext y; simp
  have hconvf : (fun x => ((cellConv f η x : ℝ) : ℂ)) =
      fun x => ∫ y in cell, (η y : ℂ) * (f (x - y) : ℂ) := by
    funext x
    unfold cellConv
    rw [← integral_complex_ofReal]
    congr 1; funext y; simp [smul_eq_mul]
  refine ⟨cellConv_continuous hvc hη, cellConv_periodic hvp η, ?_, ?_, ?_⟩
  · rw [hconv1, fourierCoeff_cellConv_complex h1c (hvp.comp fun p => ((p.1 : ℝ) : ℂ)) hη 0, hv10, mul_zero]
  · rw [hconv2, fourierCoeff_cellConv_complex h2c (hvp.comp fun p => ((p.2 : ℝ) : ℂ)) hη 0, hv20, mul_zero]
  · intro k hk
    rw [hconv1, hconv2, hconvf,
      fourierCoeff_cellConv_complex h1c (hvp.comp fun p => ((p.1 : ℝ) : ℂ)) hη k,
      fourierCoeff_cellConv_complex h2c (hvp.comp fun p => ((p.2 : ℝ) : ℂ)) hη k,
      fourierCoeff_cellConv_complex hfc hfp.ofReal hη k,
      (hv3 k hk).1, (hv3 k hk).2]
    exact ⟨by ring, by ring⟩

/-! ### Kernel representation for continuous `Periodic2` `f` vanishing on `ball 0 r` -/

theorem vel_eq_kernel_integral_of_zero_near {f : ℝ × ℝ → ℝ} {v : ℝ × ℝ → ℝ × ℝ}
    (hf : Continuous f) (hfp : Periodic2 f) (hv : IsSQGVelocity f v)
    {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    (hvan : ∀ z ∈ cell, z ∈ ball (0 : ℝ × ℝ) r → f z = 0)
    {x : ℝ × ℝ} (hx : x ∈ ball (0 : ℝ × ℝ) (r / 2)) :
    v x = ∫ y in cell \ ball (0 : ℝ × ℝ) r, f y • velKernel (x - y) := by
  obtain ⟨ϱ⟩ := exists_gevreyBump
  have hxnorm : ‖x‖ < r / 2 := by simpa using hx
  -- Work with a sequence `ε_n = min (r / 8) (r / 4 - ‖x‖ / 2) / (n + 2)` → 0
  set ε0 : ℝ := min (r / 8) ((r / 2 - ‖x‖) / 2)
  have hε0 : 0 < ε0 := lt_min (by positivity) (by linarith)
  have hε0_le : ε0 ≤ r / 8 := min_le_left _ _
  have hε0_1 : ε0 ≤ 1 := hε0_le.trans (by linarith)
  let ε : ℕ → ℝ := fun n => ε0 / ((n : ℝ) + 1)
  have hεpos : ∀ n, 0 < ε n := fun n => div_pos hε0 (by positivity)
  have hεle : ∀ n, ε n ≤ ε0 := fun n => div_le_self hε0.le (by linarith)
  have hε_tend : Tendsto ε atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => ε0 / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
      (tendsto_const_div_atTop_nhds_zero_nat ε0).comp (tendsto_add_atTop_nat 1)
    exact h1.congr fun n => by simp [ε]
  -- For each `n`, let `η_n = moll ϱ (ε n)`, `f_n = cellConv f η_n`, `v_n = cellConv v η_n`
  let fn : ℕ → ℝ × ℝ → ℝ := fun n => cellConv f (moll ϱ (ε n))
  let vn : ℕ → ℝ × ℝ → ℝ × ℝ := fun n => cellConv v (moll ϱ (ε n))
  -- 1. `vn n x → v x` as `n → ∞`
  have hvn_lim : Tendsto (fun n => vn n x) atTop (𝓝 (v x)) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨ρ, hρ, hvc⟩ := Metric.continuousAt_iff.1 (hv.1.continuousAt (x := x)) (δ / 2) (by positivity)
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hε_tend ρ hρ
    refine ⟨N, fun n hn => ?_⟩
    have hεn : ε n < ρ := by
      have := hN n hn
      rwa [Real.dist_eq, sub_zero, abs_of_pos (hεpos n)] at this
    have hεn1 : ε n ≤ 1 := (hεle n).trans hε0_1
    have hmoll_int : IntegrableOn (moll ϱ (ε n)) cell :=
      (moll_contDiff ϱ (hεpos n) hεn1).continuous.continuousOn.integrableOn_compact isCompact_cell
    have hsub : vn n x - v x = ∫ y in cell, moll ϱ (ε n) y • (v (x - y) - v x) := by
      unfold vn cellConv
      have h1 : IntegrableOn (fun y => moll ϱ (ε n) y • v (x - y)) cell :=
        ((moll_contDiff ϱ (hεpos n) hεn1).continuous.smul
          (hv.1.comp (continuous_const.sub continuous_id))).continuousOn.integrableOn_compact
          isCompact_cell
      have h2 : IntegrableOn (fun y => moll ϱ (ε n) y • v x) cell :=
        ((moll_contDiff ϱ (hεpos n) hεn1).continuous.smul
          continuous_const).continuousOn.integrableOn_compact isCompact_cell
      have hvx : ∫ y in cell, moll ϱ (ε n) y • v x = v x := by
        rw [integral_smul_const, moll_integral_eq_one ϱ (hεpos n) hεn1, one_smul]
      conv_lhs => rw [← hvx]
      rw [← integral_sub h1 h2]
      refine setIntegral_congr_fun measurableSet_cell fun y _ => (smul_sub _ _ _).symm
    rw [dist_eq_norm, hsub]
    have hpt : ∀ y ∈ cell, ‖moll ϱ (ε n) y • (v (x - y) - v x)‖ ≤ (δ / 2) * moll ϱ (ε n) y := by
      intro y hy
      by_cases hyn : ‖y‖ < ε n
      · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (moll_nonneg ϱ (hεpos n) hεn1 y)]
        have hdist : dist (x - y) x < ρ := by
          rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]; exact hyn.trans hεn
        have hv' : ‖v (x - y) - v x‖ ≤ δ / 2 := by
          rw [← dist_eq_norm]; exact (hvc hdist).le
        calc moll ϱ (ε n) y * ‖v (x - y) - v x‖
            ≤ moll ϱ (ε n) y * (δ / 2) :=
              mul_le_mul_of_nonneg_left hv' (moll_nonneg ϱ (hεpos n) hεn1 y)
          _ = (δ / 2) * moll ϱ (ε n) y := mul_comm _ _
      · rw [not_lt] at hyn
        rw [moll_zero_of_norm_ge ϱ (hεpos n) hεn1 hy hyn]
        simp
    have h1 : IntegrableOn (fun y => ‖moll ϱ (ε n) y • (v (x - y) - v x)‖) cell :=
      (((moll_contDiff ϱ (hεpos n) hεn1).continuous.smul
        ((hv.1.comp (continuous_const.sub continuous_id)).sub continuous_const)).norm).continuousOn.integrableOn_compact
        isCompact_cell
    have hle : ‖∫ y in cell, moll ϱ (ε n) y • (v (x - y) - v x)‖ ≤ δ / 2 := by
      refine (norm_integral_le_integral_norm _).trans ?_
      have hmono := setIntegral_mono_on h1 (hmoll_int.const_mul (δ / 2)) measurableSet_cell hpt
      rw [integral_const_mul, moll_integral_eq_one ϱ (hεpos n) hεn1, mul_one] at hmono
      exact hmono
    linarith
  -- 2. For every `n`, `fn n` vanishes on `ball 0 (3 * r / 4)` and `vn n x = ∫_{cell \ ball 0 (3*r/4)} fn n y • velKernel (x - y)`
  have hfn_van : ∀ n, ∀ z ∈ cell, z ∈ ball (0 : ℝ × ℝ) (3 * r / 4) → fn n z = 0 := by
    intro n z _ hz
    have hz' : ‖z‖ < 3 * r / 4 := by simpa using hz
    have hεn1 : ε n ≤ 1 := (hεle n).trans hε0_1
    unfold fn cellConv
    refine setIntegral_eq_zero_of_forall_eq_zero fun y hy => ?_
    by_cases hyn : ‖y‖ < ε n
    · have hzy_norm : ‖z - y‖ < r := by
        have h1 : ‖z - y‖ ≤ ‖z‖ + ‖y‖ := norm_sub_le z y
        have h2 : ε n ≤ r / 8 := (hεle n).trans hε0_le
        linarith
      have hzy_cell : z - y ∈ cell := by
        have h1 : |z.1 - y.1| < π := by
          have : |z.1 - y.1| ≤ ‖z - y‖ := norm_fst_le (z - y)
          linarith [pi_gt_three]
        have h2 : |z.2 - y.2| < π := by
          have : |z.2 - y.2| ≤ ‖z - y‖ := norm_snd_le (z - y)
          linarith [pi_gt_three]
        exact ⟨abs_le.1 h1.le, abs_le.1 h2.le⟩
      have hzy_ball : z - y ∈ ball (0 : ℝ × ℝ) r := by simpa using hzy_norm
      rw [hvan (z - y) hzy_cell hzy_ball, smul_zero]
    · rw [not_lt] at hyn
      rw [moll_zero_of_norm_ge ϱ (hεpos n) hεn1 hy hyn, zero_smul]
  have hvn_repr : ∀ n, vn n x =
      ∫ y in cell \ ball (0 : ℝ × ℝ) (3 * r / 4), fn n y • velKernel (x - y) := by
    intro n
    have hεn1 : ε n ≤ 1 := (hεle n).trans hε0_1
    have hfn_sm : ContDiff ℝ ∞ (fn n) :=
      cellConv_contDiff hf hfp (moll_contDiff ϱ (hεpos n) hεn1) (moll_periodic ϱ (ε n))
    have hfn_per : Periodic2 (fn n) := cellConv_periodic hfp _
    have hvn_vel : IsSQGVelocity (fn n) (vn n) :=
      cellConv_isSQGVelocity hf hfp hv (moll_contDiff ϱ (hεpos n) hεn1).continuous
    have hrepr := velKernel_repr hfn_sm hfn_per hvn_vel x
    have hx_cell : x ∈ cell := by
      have h1 : |x.1| ≤ π := ((norm_fst_le x).trans hxnorm.le).trans (by linarith [pi_gt_three])
      have h2 : |x.2| ≤ π := ((norm_snd_le x).trans hxnorm.le).trans (by linarith [pi_gt_three])
      exact ⟨abs_le.1 h1, abs_le.1 h2⟩
    have hx_ball34 : x ∈ ball (0 : ℝ × ℝ) (3 * r / 4) := by
      rw [mem_ball_zero_iff]; linarith
    have hfnx : fn n x = 0 := hfn_van n x hx_cell hx_ball34
    rw [hrepr.2]
    have hzero_on : ∀ y ∈ cell, y ∈ ball (0 : ℝ × ℝ) (3 * r / 4) →
        (fn n y - fn n x) • velKernel (x - y) = 0 := by
      intro y hy hyb; rw [hfn_van n y hy hyb, hfnx, sub_zero, zero_smul]
    have hdiff_eq : ∫ y in cell, (fn n y - fn n x) • velKernel (x - y) =
        ∫ y in cell \ ball (0 : ℝ × ℝ) (3 * r / 4), (fn n y - fn n x) • velKernel (x - y) := by
      have hdisj : Disjoint (cell \ ball (0 : ℝ × ℝ) (3 * r / 4))
          (cell ∩ ball (0 : ℝ × ℝ) (3 * r / 4)) :=
        Set.disjoint_left.2 fun _ h1 h2 => h1.2 h2.2
      have hsplit := setIntegral_union hdisj
        (measurableSet_cell.inter isOpen_ball.measurableSet)
        (hrepr.1.mono_set sdiff_subset) (hrepr.1.mono_set inter_subset_left)
      have hunion : (cell \ ball (0 : ℝ × ℝ) (3 * r / 4)) ∪ (cell ∩ ball (0 : ℝ × ℝ) (3 * r / 4)) = cell :=
        sdiff_union_inter _ _
      rw [hunion] at hsplit
      rw [hsplit]
      have hzero_int : ∫ y in cell ∩ ball (0 : ℝ × ℝ) (3 * r / 4),
          (fn n y - fn n x) • velKernel (x - y) = 0 :=
        setIntegral_eq_zero_of_forall_eq_zero fun y hy => hzero_on y hy.1 hy.2
      rw [hzero_int, add_zero]
    rw [hdiff_eq]
    refine setIntegral_congr_fun (measurableSet_cell.diff isOpen_ball.measurableSet) fun y _ => ?_
    rw [hfnx, sub_zero]
  -- 3. `fn n → f` uniformly on `cell`
  have hfn_unif : ∀ δ > 0, ∃ N, ∀ n ≥ N, ∀ y ∈ cell, |fn n y - f y| ≤ δ := by
    intro δ hδ
    have hcomp2 : IsCompact (Icc (-2 * π) (2 * π) ×ˢ Icc (-2 * π) (2 * π)) :=
      isCompact_Icc.prod isCompact_Icc
    have hunif := hcomp2.uniformContinuousOn_of_continuous hf.continuousOn
    rw [Metric.uniformContinuousOn_iff] at hunif
    obtain ⟨ρ, hρ, huc⟩ := hunif δ hδ
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hε_tend ρ hρ
    refine ⟨N, fun n hn y hy => ?_⟩
    have hεn : ε n < ρ := by
      have := hN n hn
      rwa [Real.dist_eq, sub_zero, abs_of_pos (hεpos n)] at this
    have hεn1 : ε n ≤ 1 := (hεle n).trans hε0_1
    have hmoll_int : IntegrableOn (moll ϱ (ε n)) cell :=
      (moll_contDiff ϱ (hεpos n) hεn1).continuous.continuousOn.integrableOn_compact isCompact_cell
    have hsub : fn n y - f y = ∫ u in cell, moll ϱ (ε n) u * (f (y - u) - f y) := by
      unfold fn cellConv
      have h1 : IntegrableOn (fun u => moll ϱ (ε n) u * f (y - u)) cell :=
        ((moll_contDiff ϱ (hεpos n) hεn1).continuous.mul
          (hf.comp (continuous_const.sub continuous_id))).continuousOn.integrableOn_compact
          isCompact_cell
      have h2 : IntegrableOn (fun u => moll ϱ (ε n) u * f y) cell :=
        ((moll_contDiff ϱ (hεpos n) hεn1).continuous.mul continuous_const).continuousOn.integrableOn_compact
          isCompact_cell
      have hfy : ∫ u in cell, moll ϱ (ε n) u * f y = f y := by
        rw [integral_mul_const, moll_integral_eq_one ϱ (hεpos n) hεn1, one_mul]
      conv_lhs => rw [← hfy]
      simp only [smul_eq_mul]
      rw [← integral_sub h1 h2]
      refine setIntegral_congr_fun measurableSet_cell fun u _ => by ring
    rw [hsub]
    have hpt : ∀ u ∈ cell, ‖moll ϱ (ε n) u * (f (y - u) - f y)‖ ≤ δ * moll ϱ (ε n) u := by
      intro u hu
      by_cases hun : ‖u‖ < ε n
      · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (moll_nonneg ϱ (hεpos n) hεn1 u)]
        have hy2 : y ∈ Icc (-2 * π) (2 * π) ×ˢ Icc (-2 * π) (2 * π) :=
          ⟨⟨by linarith [hy.1.1, pi_pos], by linarith [hy.1.2, pi_pos]⟩,
            ⟨by linarith [hy.2.1, pi_pos], by linarith [hy.2.2, pi_pos]⟩⟩
        have hyu2 : y - u ∈ Icc (-2 * π) (2 * π) ×ˢ Icc (-2 * π) (2 * π) := by
          have hu1 : |u.1| ≤ π := (norm_fst_le u).trans ((hun.le.trans hεn1).trans (by linarith [pi_gt_three]))
          have hu2 : |u.2| ≤ π := (norm_snd_le u).trans ((hun.le.trans hεn1).trans (by linarith [pi_gt_three]))
          have ha1 := abs_le.1 hu1
          have ha2 := abs_le.1 hu2
          exact ⟨⟨by show -2 * π ≤ y.1 - u.1; linarith [hy.1.1, ha1.2],
            by show y.1 - u.1 ≤ 2 * π; linarith [hy.1.2, ha1.1]⟩,
            ⟨by show -2 * π ≤ y.2 - u.2; linarith [hy.2.1, ha2.2],
            by show y.2 - u.2 ≤ 2 * π; linarith [hy.2.2, ha2.1]⟩⟩
        have hdist : dist (y - u) y < ρ := by
          rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]; exact hun.trans hεn
        have hf' : |f (y - u) - f y| ≤ δ := by
          rw [← Real.dist_eq]; exact (huc (y - u) hyu2 y hy2 hdist).le
        calc moll ϱ (ε n) u * |f (y - u) - f y|
            ≤ moll ϱ (ε n) u * δ := mul_le_mul_of_nonneg_left hf' (moll_nonneg ϱ (hεpos n) hεn1 u)
          _ = δ * moll ϱ (ε n) u := mul_comm _ _
      · rw [not_lt] at hun
        rw [moll_zero_of_norm_ge ϱ (hεpos n) hεn1 hu hun]
        simp
    have h1 : IntegrableOn (fun u => ‖moll ϱ (ε n) u * (f (y - u) - f y)‖) cell :=
      (((moll_contDiff ϱ (hεpos n) hεn1).continuous.mul
        ((hf.comp (continuous_const.sub continuous_id)).sub continuous_const)).norm).continuousOn.integrableOn_compact
        isCompact_cell
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hmono := setIntegral_mono_on h1 (hmoll_int.const_mul δ) measurableSet_cell hpt
    rwa [integral_const_mul, moll_integral_eq_one ϱ (hεpos n) hεn1, mul_one] at hmono
  -- 4. Pass to the limit in the kernel integral on `K := cell \ ball 0 (3 * r / 4)`
  set K : Set (ℝ × ℝ) := cell \ ball (0 : ℝ × ℝ) (3 * r / 4)
  have hK_comp : IsCompact K := isCompact_cell.diff isOpen_ball
  have hK_meas : MeasurableSet K := measurableSet_cell.diff isOpen_ball.measurableSet
  have hker_cont : ContinuousOn (fun y => velKernel (x - y)) K := by
    have hsub : MapsTo (fun y => x - y) K (annulus (r / 4)) := by
      intro y hy
      have hy1 : ‖y‖ ≤ π := norm_le_pi_of_mem_cell hy.1
      have hy2 : 3 * r / 4 ≤ ‖y‖ := by simpa using hy.2
      have h1 : ‖y‖ - ‖x‖ ≤ ‖x - y‖ := by
        rw [← norm_neg (x - y), neg_sub]; exact norm_sub_norm_le y x
      have h2 : ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
      exact ⟨by linarith, by linarith [pi_gt_three]⟩
    exact (velKernel_contDiffOn.mono (annulus_subset_offLattice (by positivity))).continuousOn.comp
      (continuous_const.sub continuous_id).continuousOn hsub
  obtain ⟨Bk, hBk⟩ := hK_comp.exists_bound_of_continuousOn hker_cont
  have hBk0 : 0 ≤ max Bk 0 := le_max_right _ _
  have hlim_rhs : Tendsto (fun n => ∫ y in K, fn n y • velKernel (x - y)) atTop
      (𝓝 (∫ y in K, f y • velKernel (x - y))) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    set M := volume.real K
    have hM0 : 0 ≤ M := measureReal_nonneg
    have hδ' : 0 < δ / (2 * (max Bk 0 + 1) * (M + 1)) := by positivity
    obtain ⟨N, hN⟩ := hfn_unif _ hδ'
    refine ⟨N, fun n hn => ?_⟩
    have hεn1 : ε n ≤ 1 := (hεle n).trans hε0_1
    have hfn_c : Continuous (fn n) :=
      (cellConv_contDiff hf hfp (moll_contDiff ϱ (hεpos n) hεn1) (moll_periodic ϱ (ε n))).continuous
    have h1 : IntegrableOn (fun y => fn n y • velKernel (x - y)) K :=
      (hfn_c.continuousOn.smul hker_cont).integrableOn_compact hK_comp
    have h2 : IntegrableOn (fun y => f y • velKernel (x - y)) K :=
      (hf.continuousOn.smul hker_cont).integrableOn_compact hK_comp
    rw [dist_eq_norm, ← integral_sub h1 h2]
    have hsub_eq : (fun y => fn n y • velKernel (x - y) - f y • velKernel (x - y)) =
        fun y => (fn n y - f y) • velKernel (x - y) := by funext y; rw [sub_smul]
    rw [hsub_eq]
    have hbd : ∀ y ∈ K, ‖(fn n y - f y) • velKernel (x - y)‖ ≤ δ / (2 * (M + 1)) := by
      intro y hy
      rw [norm_smul, Real.norm_eq_abs]
      have ha := hN n hn y hy.1
      have hb : ‖velKernel (x - y)‖ ≤ max Bk 0 + 1 :=
        (hBk y hy).trans ((le_max_left _ _).trans (by linarith))
      calc |fn n y - f y| * ‖velKernel (x - y)‖
          ≤ (δ / (2 * (max Bk 0 + 1) * (M + 1))) * (max Bk 0 + 1) :=
            mul_le_mul ha hb (norm_nonneg _) (by positivity)
        _ = δ / (2 * (M + 1)) := by field_simp
    have hle := norm_setIntegral_le_of_norm_le_const
      (IsCompact.measure_lt_top (μ := (volume : Measure (ℝ × ℝ))) hK_comp) hbd
    have hlt : δ / (2 * (M + 1)) * M < δ := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith
    exact hle.trans_lt hlt
  have hvn_eq : v x = ∫ y in K, f y • velKernel (x - y) := by
    have h1 : Tendsto (fun n => vn n x) atTop (𝓝 (∫ y in K, f y • velKernel (x - y))) := by
      simpa only [← hvn_repr] using hlim_rhs
    exact tendsto_nhds_unique hvn_lim h1
  rw [hvn_eq]
  -- Finally shrink `K = cell \ ball 0 (3*r/4)` to `cell \ ball 0 r` since `f = 0` on `ball 0 r`
  have hsubK : cell \ ball (0 : ℝ × ℝ) r ⊆ K := by
    intro y hy
    refine ⟨hy.1, ?_⟩
    have hy2 : r ≤ ‖y‖ := by simpa [mem_ball_zero_iff] using hy.2
    simp only [mem_ball_zero_iff, not_lt]
    linarith
  have hK_eq : K = (cell \ ball (0 : ℝ × ℝ) r) ∪ (K ∩ ball (0 : ℝ × ℝ) r) := by
    ext y
    constructor
    · intro hy
      by_cases hb : y ∈ ball (0 : ℝ × ℝ) r
      · exact Or.inr ⟨hy, hb⟩
      · exact Or.inl ⟨hy.1, hb⟩
    · rintro (h | h)
      · exact hsubK h
      · exact h.1
  have hintK : IntegrableOn (fun y => f y • velKernel (x - y)) K :=
    (hf.continuousOn.smul hker_cont).integrableOn_compact hK_comp
  have hdisjK : Disjoint (cell \ ball (0 : ℝ × ℝ) r) (K ∩ ball (0 : ℝ × ℝ) r) :=
    Set.disjoint_left.2 fun _ h1 h2 => h1.2 h2.2
  have hunion := setIntegral_union hdisjK
    (hK_meas.inter isOpen_ball.measurableSet)
    (hintK.mono_set hsubK) (hintK.mono_set inter_subset_left)
  rw [← hK_eq] at hunion
  rw [hunion]
  have hzero_ann : ∫ y in K ∩ ball (0 : ℝ × ℝ) r, f y • velKernel (x - y) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun y hy => by rw [hvan y hy.1.1 hy.2, zero_smul]
  rw [hzero_ann, add_zero]

/-! ### Exact formula for `fderiv ℝ v 0` and higher derivatives away from support -/

theorem fderiv_vel_zero_of_zero_near {f : ℝ × ℝ → ℝ} {v : ℝ × ℝ → ℝ × ℝ}
    (hf : Continuous f) (hfp : Periodic2 f) (hv : IsSQGVelocity f v)
    {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    (hvan : ∀ z ∈ cell, z ∈ ball (0 : ℝ × ℝ) r → f z = 0) :
    fderiv ℝ v 0 = ∫ y in cell \ ball (0 : ℝ × ℝ) r, f y • fderiv ℝ velKernel (-y) := by
  have hfd := hasFDerivAt_kernel_integral hf hr hr1
  have hev : v =ᶠ[𝓝 (0 : ℝ × ℝ)]
      fun x => ∫ y in cell \ ball (0 : ℝ × ℝ) r, f y • velKernel (x - y) := by
    filter_upwards [ball_mem_nhds (0 : ℝ × ℝ) (by positivity : 0 < r / 2)] with x hx
    exact vel_eq_kernel_integral_of_zero_near hf hfp hv hr hr1 hvan hx
  have hfd' : HasFDerivAt v (∫ y in cell \ ball (0 : ℝ × ℝ) r, f y • fderiv ℝ velKernel (0 - y)) 0 :=
    hfd.congr_of_eventuallyEq hev
  simpa only [zero_sub] using hfd'.fderiv

/-- Smoothness and iterated derivative formula for `v = 𝒰 f` on `ball 0 (r / 2)` when `f` vanishes
on `ball 0 r`. -/
theorem iteratedFDeriv_vel_of_zero_near {f : ℝ × ℝ → ℝ} {v : ℝ × ℝ → ℝ × ℝ}
    (hf : Continuous f) (hfp : Periodic2 f) (hv : IsSQGVelocity f v)
    {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    (hvan : ∀ z ∈ cell, z ∈ ball (0 : ℝ × ℝ) r → f z = 0) :
    ContDiffOn ℝ ∞ v (ball (0 : ℝ × ℝ) (r / 2)) ∧
    ∀ (n : ℕ) (x : ℝ × ℝ), x ∈ ball (0 : ℝ × ℝ) (r / 2) →
      iteratedFDeriv ℝ n v x =
        ∫ y in cell \ ball (0 : ℝ × ℝ) r, f y • iteratedFDeriv ℝ n velKernel (x - y) := by
  set K : Set (ℝ × ℝ) := cell \ ball (0 : ℝ × ℝ) r
  have hK : IsCompact K := isCompact_cell.diff isOpen_ball
  set s : Set (ℝ × ℝ) := ball (0 : ℝ × ℝ) (r / 2)
  have hs_open : IsOpen s := isOpen_ball
  have hsub : ∀ p ∈ s, ∀ y ∈ K, p - y ∈ annulus (r / 4) := by
    intro p hp y hy
    have hp' : ‖p‖ < r / 2 := by simpa [s] using hp
    have hy1 : ‖y‖ ≤ π := norm_le_pi_of_mem_cell hy.1
    have hy2 : r ≤ ‖y‖ := by simpa [K] using hy.2
    have h1 : ‖y‖ - ‖p‖ ≤ ‖p - y‖ := by
      rw [← norm_neg (p - y), neg_sub]; exact norm_sub_norm_le y p
    have h2 : ‖p - y‖ ≤ ‖p‖ + ‖y‖ := norm_sub_le p y
    exact ⟨by linarith, by linarith [pi_gt_three]⟩
  have hopen := isOpen_annulus (r / 4)
  have hk : ContDiffOn ℝ ∞ velKernel (annulus (r / 4)) :=
    velKernel_contDiffOn.mono (annulus_subset_offLattice (r := r / 4) (by positivity))
  have hF : ∀ y ∈ K, ContDiffOn ℝ ∞ (fun p => f y • velKernel (p - y)) s := fun y hy =>
    (hk.comp (contDiffOn_id.sub contDiffOn_const) (fun p hp => hsub p hp y hy)).const_smul (f y)
  have hder_eq : ∀ (m : ℕ) (p : ℝ × ℝ), p ∈ s → ∀ y ∈ K,
      iteratedFDerivWithin ℝ m (fun q => f y • velKernel (q - y)) s p =
        f y • iteratedFDeriv ℝ m velKernel (p - y) := by
    intro m p hp y hy
    rw [iteratedFDerivWithin_of_isOpen m hs_open hp]
    have hcd : ContDiffAt ℝ m (fun q => velKernel (q - y)) p :=
      ((hk.contDiffAt (hopen.mem_nhds (hsub p hp y hy))).comp p
        (contDiffAt_id.sub contDiffAt_const)).of_le (mod_cast le_top)
    rw [iteratedFDeriv_const_smul_apply' (a := f y) hcd, iteratedFDeriv_comp_sub]
  have hc : ∀ m : ℕ, ContinuousOn
      (fun q : (ℝ × ℝ) × (ℝ × ℝ) =>
        iteratedFDerivWithin ℝ m (fun p => f q.2 • velKernel (p - q.2)) s q.1) (s ×ˢ K) := by
    intro m
    have hkm : ContinuousOn (iteratedFDeriv ℝ m velKernel) (annulus (r / 4)) :=
      (hk.continuousOn_iteratedFDerivWithin (mod_cast le_top) hopen.uniqueDiffOn).congr fun z hz =>
        (iteratedFDerivWithin_of_isOpen m hopen hz).symm
    have hbase : ContinuousOn
        (fun q : (ℝ × ℝ) × (ℝ × ℝ) => f q.2 • iteratedFDeriv ℝ m velKernel (q.1 - q.2)) (s ×ˢ K) :=
      (hf.comp continuous_snd).continuousOn.smul
        (hkm.comp (continuous_fst.sub continuous_snd).continuousOn fun q hq => hsub q.1 hq.1 q.2 hq.2)
    exact hbase.congr fun q hq => hder_eq m q.1 hq.1 q.2 hq.2
  have hsm_int := contDiffOn_setIntegral (μ := volume) (convex_ball (0 : ℝ × ℝ) (r / 2))
    hs_open.uniqueDiffOn hK hF hc
  have hcongr : ∀ x ∈ s, v x = ∫ y in K, f y • velKernel (x - y) :=
    fun x hx => vel_eq_kernel_integral_of_zero_near hf hfp hv hr hr1 hvan hx
  refine ⟨hsm_int.congr hcongr, fun n x hx => ?_⟩
  have hev : v =ᶠ[𝓝 x] fun p => ∫ y in K, f y • velKernel (p - y) := by
    filter_upwards [hs_open.mem_nhds hx] with p hp using hcongr p hp
  rw [(hev.iteratedFDeriv ℝ n).eq_of_nhds, ← iteratedFDerivWithin_of_isOpen n hs_open hx,
    iteratedFDerivWithin_setIntegral (μ := volume) (convex_ball (0 : ℝ × ℝ) (r / 2))
      hs_open.uniqueDiffOn hK hF hc n hx]
  exact setIntegral_congr_fun (measurableSet_cell.diff isOpen_ball.measurableSet) fun y hy =>
    hder_eq n x hx y hy

/-! ### `cutoffAt` vanishing on `ball 0 (r / 4)` and joint continuity -/

lemma cutoffAt_zero_on_ball (ϱ : GevreyBump) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    {z : ℝ × ℝ} (hz : z ∈ ball (0 : ℝ × ℝ) (r / 4)) : cutoffAt ϱ r z = 0 := by
  have hzn : ‖z‖ < r / 4 := by simpa using hz
  have h1 : |z.1| < r / 4 := (norm_fst_le z).trans_lt hzn
  have h2 : |z.2| < r / 4 := (norm_snd_le z).trans_lt hzn
  have hw1 : wrap z.1 = z.1 :=
    PeriodizeAux.wrap_eq_self (by linarith [(abs_lt.1 h1).1, pi_gt_three])
      (by linarith [(abs_lt.1 h1).2, pi_gt_three])
  have hw2 : wrap z.2 = z.2 :=
    PeriodizeAux.wrap_eq_self (by linarith [(abs_lt.1 h2).1, pi_gt_three])
      (by linarith [(abs_lt.1 h2).2, pi_gt_three])
  unfold cutoffAt tdist2
  rw [hw1, hw2]
  have hsq : |(z.1 ^ 2 + z.2 ^ 2) / r ^ 2| ≤ 1 / 2 := by
    rw [abs_of_nonneg (by positivity), div_le_iff₀ (sq_pos_of_pos hr)]
    have e1 : z.1 ^ 2 ≤ (r / 4) ^ 2 := by
      rw [← sq_abs z.1]; exact pow_le_pow_left₀ (abs_nonneg _) h1.le 2
    have e2 : z.2 ^ 2 ≤ (r / 4) ^ 2 := by
      rw [← sq_abs z.2]; exact pow_le_pow_left₀ (abs_nonneg _) h2.le 2
    nlinarith
  rw [ϱ.one _ hsq, sub_self]

lemma cutoffAt_continuousOn_prod (ϱ : GevreyBump) {r0 : ℝ} (hr0 : 0 < r0) :
    ContinuousOn (fun q : ℝ × (ℝ × ℝ) => cutoffAt ϱ q.1 q.2) (Icc r0 1 ×ˢ cell) := by
  -- On `cell`, `tdist2 y = y.1² + y.2²` (since `|wrap s| = |s|` for `|s| ≤ π`!)
  have htdist : ∀ y ∈ cell, tdist2 y = y.1 ^ 2 + y.2 ^ 2 := by
    intro y hy
    unfold tdist2
    have h1 := PeriodizeAux.abs_wrap_eq_of_abs_le_pi (abs_le.2 hy.1)
    have h2 := PeriodizeAux.abs_wrap_eq_of_abs_le_pi (abs_le.2 hy.2)
    rw [← sq_abs (wrap y.1), h1, sq_abs, ← sq_abs (wrap y.2), h2, sq_abs]
  have hbase : ContinuousOn (fun q : ℝ × (ℝ × ℝ) => 1 - ϱ.toFun ((q.2.1 ^ 2 + q.2.2 ^ 2) / q.1 ^ 2))
      (Icc r0 1 ×ˢ cell) := by
    refine continuousOn_const.sub (ϱ.smooth.continuous.comp_continuousOn ?_)
    refine ContinuousOn.div ?_ ?_ (fun q hq => pow_ne_zero 2 (lt_of_lt_of_le hr0 hq.1.1).ne')
    · exact ((continuous_fst.comp continuous_snd).pow 2).add
        ((continuous_snd.comp continuous_snd).pow 2) |>.continuousOn
    · exact (continuous_fst.pow 2).continuousOn
  exact hbase.congr fun q hq => by simp [cutoffAt, htdist q.2 hq.2]

/-! ### `measured_cont` and `measured_tendsto` proofs -/

lemma measuredMatrix_trace_zero (ϱ : GevreyBump) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hper : Periodic2 f) :
    (measuredMatrix ϱ r f).trace = 0 := by
  have hψ := cutoffAt_isCutoff ϱ hr hr1
  have hsm : ContDiff ℝ ∞ (fun z => cutoffAt ϱ r z * f z) := hψ.smooth.mul hf
  have hfp : Periodic2 (fun z => cutoffAt ϱ r z * f z) := fun a b =>
    ⟨by simp only [(hψ.periodic a b).1, (hper a b).1],
      by simp only [(hψ.periodic a b).2, (hper a b).2]⟩
  obtain ⟨u, husm, huvel⟩ := exists_velocity hsm hfp
  have hveq : velOf (fun z => cutoffAt ϱ r z * f z) = u := velOf_eq huvel
  unfold measuredMatrix
  rw [hveq, jac, Matrix.trace_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  exact huvel.div_free (husm.of_le (by simp)) 0

lemma measuredMatrix_fderiv_eq (ϱ : GevreyBump) {r0 r : ℝ} (hr0 : 0 < r0) (hr0le : r0 ≤ r)
    (hr1 : r ≤ 1) {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hper : Periodic2 f) :
    fderiv ℝ (velOf (fun z => cutoffAt ϱ r z * f z)) 0 =
      ∫ y in cell \ ball (0 : ℝ × ℝ) (r0 / 4),
        (cutoffAt ϱ r y * f y) • fderiv ℝ velKernel (-y) := by
  have hψ := cutoffAt_isCutoff ϱ (lt_of_lt_of_le hr0 hr0le) hr1
  have hsm : ContDiff ℝ ∞ (fun z => cutoffAt ϱ r z * f z) := hψ.smooth.mul hf
  have hfp : Periodic2 (fun z => cutoffAt ϱ r z * f z) := fun a b =>
    ⟨by simp only [(hψ.periodic a b).1, (hper a b).1],
      by simp only [(hψ.periodic a b).2, (hper a b).2]⟩
  have hv := velOf_spec hsm hfp
  refine fderiv_vel_zero_of_zero_near hsm.continuous hfp hv (r := r0 / 4) (by positivity)
    (by linarith) fun z _ hz => ?_
  have hz' : z ∈ ball (0 : ℝ × ℝ) (r / 4) := by
    rw [mem_ball_zero_iff] at hz ⊢; linarith
  rw [cutoffAt_zero_on_ball ϱ (lt_of_lt_of_le hr0 hr0le) hr1 hz', zero_mul]

lemma frob_jac_sub_le (v w : ℝ × ℝ → ℝ × ℝ) (z : ℝ × ℝ) :
    frob (jac v z - jac w z) ≤ 2 * ‖fderiv ℝ v z - fderiv ℝ w z‖ := by
  have h10 : ‖(fderiv ℝ v z - fderiv ℝ w z) (1, 0)‖ ≤ ‖fderiv ℝ v z - fderiv ℝ w z‖ := by
    have h := (fderiv ℝ v z - fderiv ℝ w z).le_opNorm (1, 0)
    have h1 : ‖((1 : ℝ), (0 : ℝ))‖ = 1 := by simp [Prod.norm_def]
    rwa [h1, mul_one] at h
  have h01 : ‖(fderiv ℝ v z - fderiv ℝ w z) (0, 1)‖ ≤ ‖fderiv ℝ v z - fderiv ℝ w z‖ := by
    have h := (fderiv ℝ v z - fderiv ℝ w z).le_opNorm (0, 1)
    have h1 : ‖((0 : ℝ), (1 : ℝ))‖ = 1 := by simp [Prod.norm_def]
    rwa [h1, mul_one] at h
  refine frob_le_of_entries fun i j => ?_
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.sub_apply, jac, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one]
  · exact (norm_fst_le ((fderiv ℝ v z - fderiv ℝ w z) (1, 0))).trans h10
  · exact (norm_fst_le ((fderiv ℝ v z - fderiv ℝ w z) (0, 1))).trans h01
  · exact (norm_snd_le ((fderiv ℝ v z - fderiv ℝ w z) (1, 0))).trans h10
  · exact (norm_snd_le ((fderiv ℝ v z - fderiv ℝ w z) (0, 1))).trans h01

theorem measured_cont_aux (ϱ : GevreyBump) {T : ℝ} {f : ℝ → ℝ × ℝ → ℝ}
    (hf_sm : ContDiffOn ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => f p.1 p.2) (Icc 0 T ×ˢ univ))
    (hf_per : ∀ t ∈ Icc 0 T, Periodic2 (f t))
    {r : ℝ → ℝ} (hr : ContinuousOn r (Icc 0 T)) (hr0 : ∀ t ∈ Icc 0 T, 0 < r t ∧ r t ≤ 1) :
    ContinuousOn (fun t => measuredMatrix ϱ (r t) (f t)) (Icc 0 T) ∧
      ∀ t ∈ Icc 0 T, (measuredMatrix ϱ (r t) (f t)).trace = 0 := by
  by_cases hT : 0 ≤ T
  · have hslice : ∀ t ∈ Icc 0 T, ContDiff ℝ ∞ (f t) := fun t ht =>
      hf_sm.comp_contDiff (contDiff_const.prodMk contDiff_id) fun z => ⟨ht, mem_univ z⟩
    have htr : ∀ t ∈ Icc 0 T, (measuredMatrix ϱ (r t) (f t)).trace = 0 := fun t ht =>
      measuredMatrix_trace_zero ϱ (hr0 t ht).1 (hr0 t ht).2 (hslice t ht) (hf_per t ht)
    refine ⟨?_, htr⟩
    obtain ⟨r0, hr0pos, hr0le⟩ := continuousOn_pos_lower hT hr (fun t ht => (hr0 t ht).1)
    set K : Set (ℝ × ℝ) := cell \ ball (0 : ℝ × ℝ) (r0 / 4)
    have hK : IsCompact K := isCompact_cell.diff isOpen_ball
    have hker' : ContinuousOn (fun y => fderiv ℝ velKernel (-y)) K := by
      have hopen := isOpen_annulus (r0 / 8)
      have hk : ContDiffOn ℝ ∞ velKernel (annulus (r0 / 8)) :=
        velKernel_contDiffOn.mono (annulus_subset_offLattice (r := r0 / 8) (by positivity))
      have hsub : MapsTo (fun y : ℝ × ℝ => -y) K (annulus (r0 / 8)) := by
        intro y hy
        have hy1 : ‖y‖ ≤ π := norm_le_pi_of_mem_cell hy.1
        have hy2 : r0 / 4 ≤ ‖y‖ := by simpa [K] using hy.2
        rw [annulus, mem_ofPred_eq, norm_neg]
        exact ⟨by linarith, by linarith [pi_gt_three]⟩
      exact (hk.continuousOn_fderiv_of_isOpen hopen (by simp)).comp continuous_neg.continuousOn hsub
    have hΦ : ContinuousOn (Function.uncurry fun (t : ℝ) (y : ℝ × ℝ) =>
        (cutoffAt ϱ (r t) y * f t y) • fderiv ℝ velKernel (-y)) (Icc 0 T ×ˢ K) := by
      have hr1 : ContinuousOn (fun q : ℝ × (ℝ × ℝ) => r q.1) (Icc 0 T ×ˢ K) := by
        simpa [Function.comp_def] using
          hr.comp (continuous_fst.continuousOn (s := Icc 0 T ×ˢ K)) fun _ hq => hq.1
      have hpair : ContinuousOn (fun q : ℝ × (ℝ × ℝ) => (r q.1, q.2)) (Icc 0 T ×ˢ K) :=
        hr1.prodMk (continuous_snd.continuousOn (s := Icc 0 T ×ˢ K))
      have hcut : ContinuousOn (fun q : ℝ × (ℝ × ℝ) => cutoffAt ϱ (r q.1) q.2) (Icc 0 T ×ˢ K) := by
        simpa [Function.comp_def] using
          (cutoffAt_continuousOn_prod ϱ hr0pos).comp hpair
            (fun q hq => ⟨⟨hr0le q.1 hq.1, (hr0 q.1 hq.1).2⟩, hq.2.1⟩)
      have hf' : ContinuousOn (fun q : ℝ × (ℝ × ℝ) => f q.1 q.2) (Icc 0 T ×ˢ K) :=
        hf_sm.continuousOn.mono (prod_mono Subset.rfl (subset_univ _))
      have hk' : ContinuousOn (fun q : ℝ × (ℝ × ℝ) => fderiv ℝ velKernel (-q.2)) (Icc 0 T ×ˢ K) := by
        simpa [Function.comp_def] using
          hker'.comp (continuous_snd.continuousOn (s := Icc 0 T ×ˢ K)) fun _ hq => hq.2
      exact (hcut.mul hf').smul hk'
    have hL_cont : ContinuousOn (fun t => ∫ y in K, (cutoffAt ϱ (r t) y * f t y) • fderiv ℝ velKernel (-y))
        (Icc 0 T) := continuousOn_setIntegral hK hΦ
    have heq : ∀ t ∈ Icc 0 T,
        fderiv ℝ (velOf (fun z => cutoffAt ϱ (r t) z * f t z)) 0 =
          ∫ y in K, (cutoffAt ϱ (r t) y * f t y) • fderiv ℝ velKernel (-y) := fun t ht =>
      measuredMatrix_fderiv_eq ϱ hr0pos (hr0le t ht) (hr0 t ht).2 (hslice t ht) (hf_per t ht)
    have h10 : ContinuousOn (fun t => (∫ y in K, (cutoffAt ϱ (r t) y * f t y) • fderiv ℝ velKernel (-y)) (1, 0))
        (Icc 0 T) :=
      (ContinuousLinearMap.apply ℝ (ℝ × ℝ) (1, 0)).continuous.comp_continuousOn hL_cont
    have h01 : ContinuousOn (fun t => (∫ y in K, (cutoffAt ϱ (r t) y * f t y) • fderiv ℝ velKernel (-y)) (0, 1))
        (Icc 0 T) :=
      (ContinuousLinearMap.apply ℝ (ℝ × ℝ) (0, 1)).continuous.comp_continuousOn hL_cont
    refine continuousOn_of_entries fun i j => ?_
    fin_cases i <;> fin_cases j
    · exact (continuous_fst.comp_continuousOn h10).congr fun t ht => by
        simp [measuredMatrix, jac, heq t ht]
    · exact (continuous_fst.comp_continuousOn h01).congr fun t ht => by
        simp [measuredMatrix, jac, heq t ht]
    · exact (continuous_snd.comp_continuousOn h10).congr fun t ht => by
        simp [measuredMatrix, jac, heq t ht]
    · exact (continuous_snd.comp_continuousOn h01).congr fun t ht => by
        simp [measuredMatrix, jac, heq t ht]
  · exact ⟨fun t ht => absurd (ht.1.trans ht.2) hT, fun t ht => absurd (ht.1.trans ht.2) hT⟩

theorem measured_tendsto_aux (ϱ : GevreyBump) {T : ℝ}
    {fn : ℕ → ℝ → ℝ × ℝ → ℝ} {f : ℝ → ℝ × ℝ → ℝ}
    (hfn_sm : ∀ n, ContDiffOn ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => fn n p.1 p.2) (Icc 0 T ×ˢ univ))
    (hf_sm : ContDiffOn ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => f p.1 p.2) (Icc 0 T ×ˢ univ))
    (hfn_per : ∀ n, ∀ t ∈ Icc 0 T, Periodic2 (fn n t))
    (hf_per : ∀ t ∈ Icc 0 T, Periodic2 (f t))
    (hfn_conv : ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t ∈ Icc 0 T, ∀ z, |fn n t z - f t z| ≤ ε)
    {rn : ℕ → ℝ → ℝ} {r : ℝ → ℝ}
    (_hrn : ∀ n, ContinuousOn (rn n) (Icc 0 T)) (hr : ContinuousOn r (Icc 0 T))
    (hrn0 : ∀ n, ∀ t ∈ Icc 0 T, 0 < rn n t ∧ rn n t ≤ 1)
    (hr0 : ∀ t ∈ Icc 0 T, 0 < r t ∧ r t ≤ 1)
    (hr_conv : ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t ∈ Icc 0 T, |rn n t - r t| ≤ ε) :
    MatTendstoUniformly T (fun n t => measuredMatrix ϱ (rn n t) (fn n t))
      (fun t => measuredMatrix ϱ (r t) (f t)) := by
  by_cases hT : 0 ≤ T
  · obtain ⟨rmin, hrmin_pos, hrmin_le⟩ := continuousOn_pos_lower hT hr (fun t ht => (hr0 t ht).1)
    set r0 := rmin / 2 with hr0_def
    have hr0pos : 0 < r0 := by positivity
    obtain ⟨N0, hN0⟩ := hr_conv (rmin / 2) (by positivity)
    set K : Set (ℝ × ℝ) := cell \ ball (0 : ℝ × ℝ) (r0 / 4)
    have hK : IsCompact K := isCompact_cell.diff isOpen_ball
    have hker' : ContinuousOn (fun y => fderiv ℝ velKernel (-y)) K := by
      have hopen := isOpen_annulus (r0 / 8)
      have hk : ContDiffOn ℝ ∞ velKernel (annulus (r0 / 8)) :=
        velKernel_contDiffOn.mono (annulus_subset_offLattice (r := r0 / 8) (by positivity))
      have hsub : MapsTo (fun y : ℝ × ℝ => -y) K (annulus (r0 / 8)) := by
        intro y hy
        have hy1 : ‖y‖ ≤ π := norm_le_pi_of_mem_cell hy.1
        have hy2 : r0 / 4 ≤ ‖y‖ := by simpa [K] using hy.2
        rw [annulus, mem_ofPred_eq, norm_neg]
        exact ⟨by linarith, by linarith [pi_gt_three]⟩
      exact (hk.continuousOn_fderiv_of_isOpen hopen (by simp)).comp continuous_neg.continuousOn hsub
    obtain ⟨Bk, hBk⟩ := hK.exists_bound_of_continuousOn hker'
    have hBk0 : 0 ≤ max Bk 0 := le_max_right _ _
    obtain ⟨Bf, hBf⟩ := (isCompact_Icc.prod isCompact_cell).exists_bound_of_continuousOn
      (hf_sm.continuousOn.mono (prod_mono Subset.rfl (subset_univ _)))
    have hBf0 : 0 ≤ max Bf 0 := le_max_right _ _
    have hcut_unif := (isCompact_Icc.prod isCompact_cell).uniformContinuousOn_of_continuous
      (cutoffAt_continuousOn_prod ϱ hr0pos)
    intro ε hε
    set M := volume.real K
    have hM0 : 0 ≤ M := measureReal_nonneg
    set δ := ε / (4 * (max Bk 0 + 1) * (M + 1))
    have hδpos : 0 < δ := by positivity
    obtain ⟨N1, hN1⟩ := hfn_conv (δ / 2) (by positivity)
    rw [Metric.uniformContinuousOn_iff] at hcut_unif
    obtain ⟨η, hη, huc⟩ := hcut_unif (δ / (2 * (max Bf 0 + 1))) (by positivity)
    obtain ⟨N2, hN2⟩ := hr_conv (η / 2) (by positivity)
    refine ⟨max N0 (max N1 N2), fun n hn t ht => ?_⟩
    have hn0 : N0 ≤ n := le_trans (le_max_left _ _) hn
    have hn1 : N1 ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn)
    have hn2 : N2 ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn)
    have hrn_ge : r0 ≤ rn n t := by
      have h := (abs_le.1 (hN0 n hn0 t ht)).1
      linarith [hrmin_le t ht]
    have hr_ge : r0 ≤ r t := by linarith [hrmin_le t ht]
    have hslice_n : ContDiff ℝ ∞ (fn n t) :=
      (hfn_sm n).comp_contDiff (contDiff_const.prodMk contDiff_id) fun z => ⟨ht, mem_univ z⟩
    have hslice : ContDiff ℝ ∞ (f t) :=
      hf_sm.comp_contDiff (contDiff_const.prodMk contDiff_id) fun z => ⟨ht, mem_univ z⟩
    have heq_n := measuredMatrix_fderiv_eq ϱ hr0pos hrn_ge (hrn0 n t ht).2 hslice_n (hfn_per n t ht)
    have heq := measuredMatrix_fderiv_eq ϱ hr0pos hr_ge (hr0 t ht).2 hslice (hf_per t ht)
    refine (frob_jac_sub_le _ _ 0).trans ?_
    rw [heq_n, heq]
    have hint_n : IntegrableOn (fun y => (cutoffAt ϱ (rn n t) y * fn n t y) • fderiv ℝ velKernel (-y)) K :=
      (((cutoffAt_isCutoff ϱ (hrn0 n t ht).1 (hrn0 n t ht).2).smooth.continuous.mul
        hslice_n.continuous).continuousOn.smul hker').integrableOn_compact hK
    have hint : IntegrableOn (fun y => (cutoffAt ϱ (r t) y * f t y) • fderiv ℝ velKernel (-y)) K :=
      (((cutoffAt_isCutoff ϱ (hr0 t ht).1 (hr0 t ht).2).smooth.continuous.mul
        hslice.continuous).continuousOn.smul hker').integrableOn_compact hK
    rw [← integral_sub hint_n hint]
    have hsub : (fun y => (cutoffAt ϱ (rn n t) y * fn n t y) • fderiv ℝ velKernel (-y) -
        (cutoffAt ϱ (r t) y * f t y) • fderiv ℝ velKernel (-y)) =
        fun y => (cutoffAt ϱ (rn n t) y * fn n t y - cutoffAt ϱ (r t) y * f t y) •
          fderiv ℝ velKernel (-y) := funext fun y =>
      (sub_smul (cutoffAt ϱ (rn n t) y * fn n t y) (cutoffAt ϱ (r t) y * f t y)
        (fderiv ℝ velKernel (-y))).symm
    rw [hsub]
    have hpt : ∀ y ∈ K, ‖(cutoffAt ϱ (rn n t) y * fn n t y - cutoffAt ϱ (r t) y * f t y) •
        fderiv ℝ velKernel (-y)‖ ≤ ε / (2 * (M + 1)) := by
      intro y hy
      rw [norm_smul, Real.norm_eq_abs]
      have hψn_bd : |cutoffAt ϱ (rn n t) y| ≤ 1 := by
        have h := (cutoffAt_isCutoff ϱ (hrn0 n t ht).1 (hrn0 n t ht).2).range y
        rw [abs_of_nonneg h.1]; exact h.2
      have hcut_diff : |cutoffAt ϱ (rn n t) y - cutoffAt ϱ (r t) y| ≤ δ / (2 * (max Bf 0 + 1)) := by
        have hdist : dist (rn n t, y) (r t, y) < η := by
          rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq]
          linarith [hN2 n hn2 t ht]
        have h := huc (rn n t, y) ⟨⟨hrn_ge, (hrn0 n t ht).2⟩, hy.1⟩
          (r t, y) ⟨⟨hr_ge, (hr0 t ht).2⟩, hy.1⟩ hdist
        rw [Real.dist_eq] at h
        exact h.le
      have hf_bd : |f t y| ≤ max Bf 0 + 1 := by
        have h1 : |f t y| ≤ Bf := by simpa [Real.norm_eq_abs] using hBf (t, y) ⟨ht, hy.1⟩
        exact h1.trans ((le_max_left _ _).trans (by linarith))
      have hprod_diff : |cutoffAt ϱ (rn n t) y * fn n t y - cutoffAt ϱ (r t) y * f t y| ≤ δ := by
        have e : cutoffAt ϱ (rn n t) y * fn n t y - cutoffAt ϱ (r t) y * f t y =
            cutoffAt ϱ (rn n t) y * (fn n t y - f t y) +
            (cutoffAt ϱ (rn n t) y - cutoffAt ϱ (r t) y) * f t y := by ring
        rw [e]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul]
        have t1 : |cutoffAt ϱ (rn n t) y| * |fn n t y - f t y| ≤ δ / 2 :=
          (mul_le_mul hψn_bd (hN1 n hn1 t ht y) (abs_nonneg _) zero_le_one).trans (by linarith)
        have t2 : |cutoffAt ϱ (rn n t) y - cutoffAt ϱ (r t) y| * |f t y| ≤ δ / 2 := by
          calc |cutoffAt ϱ (rn n t) y - cutoffAt ϱ (r t) y| * |f t y|
              ≤ (δ / (2 * (max Bf 0 + 1))) * (max Bf 0 + 1) :=
                mul_le_mul hcut_diff hf_bd (abs_nonneg _) (by positivity)
            _ = δ / 2 := by field_simp
        linarith
      have hker_bd : ‖fderiv ℝ velKernel (-y)‖ ≤ max Bk 0 + 1 :=
        (hBk y hy).trans ((le_max_left _ _).trans (by linarith))
      calc |cutoffAt ϱ (rn n t) y * fn n t y - cutoffAt ϱ (r t) y * f t y| *
            ‖fderiv ℝ velKernel (-y)‖
          ≤ δ * (max Bk 0 + 1) := mul_le_mul hprod_diff hker_bd (norm_nonneg _) hδpos.le
        _ = ε / (4 * (M + 1)) := by unfold δ; field_simp
        _ ≤ ε / (2 * (M + 1)) := by
            apply div_le_div_of_nonneg_left hε.le (by positivity)
            linarith
    have hle := norm_setIntegral_le_of_norm_le_const
      (IsCompact.measure_lt_top (μ := (volume : Measure (ℝ × ℝ))) hK) hpt
    have hmul : 2 * (ε / (2 * (M + 1)) * M) ≤ ε := by
      have : 2 * (ε / (2 * (M + 1)) * M) = ε * (M / (M + 1)) := by field_simp
      rw [this]
      exact mul_le_of_le_one_right hε.le ((div_le_one (by positivity)).2 (by linarith))
    linarith
  · intro ε _
    exact ⟨0, fun _ _ t ht => absurd (ht.1.trans ht.2) hT⟩

end ChoiceAux

end SQG

