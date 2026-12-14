/-
The heat kernel formula for `(-Δ)^{-1/2}`: time integrals of Gaussians.

* `integral_cw_exp`: `∫_0^∞ (π t)^{-1/2} e^{-a t} dt = 1/√a`;
* `integral_cw_gprof`: `∫_0^∞ (π t)^{-1/2} e^{-s/(4t)}/(8π t²) dt = 1/(2π s^{3/2})`;
* `integral_cw_heatGrad`: `∫_0^∞ (π t)^{-1/2} J∇g_t(w) dt` is the Euclidean kernel of the
  velocity;
* `heatPer_time_integral`: the same for the periodizations, on the period square.
-/
import Sqg.Torus.Repr.Defs

open Real Set MeasureTheory

noncomputable section

namespace SQG.Repr

/-! ### Scalar integrals -/

lemma cw_pos {t : ℝ} (ht : 0 < t) : 0 < cw t := by
  unfold cw; positivity

lemma cw_nonneg (t : ℝ) : 0 ≤ cw t := by
  unfold cw; positivity

lemma gprof_nonneg (t s : ℝ) : 0 ≤ gprof t s := by
  unfold gprof; positivity

lemma gprof_anti {t s s' : ℝ} (ht : 0 < t) (h : s ≤ s') : gprof t s' ≤ gprof t s := by
  unfold gprof
  have : -s' / (4 * t) ≤ -s / (4 * t) := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    linarith
  gcongr

lemma cw_eq {t : ℝ} (ht : 0 < t) : cw t = (√π)⁻¹ * t ^ ((1 / 2 : ℝ) - 1) := by
  unfold cw
  rw [Real.sqrt_mul pi_pos.le, mul_inv]
  congr 1
  rw [show ((1 / 2 : ℝ) - 1) = -(1 / 2) by norm_num, Real.rpow_neg ht.le, Real.sqrt_eq_rpow]

/-- The subordination formula `∫_0^∞ (π t)^{-1/2} e^{-a t} dt = 1/√a`. -/
theorem integral_cw_exp {a : ℝ} (ha : 0 < a) :
    ∫ t in Ioi (0 : ℝ), cw t * Real.exp (-(a * t)) = 1 / √a := by
  have h1 : ∫ t in Ioi (0 : ℝ), cw t * Real.exp (-(a * t)) =
      ∫ t in Ioi (0 : ℝ), (√π)⁻¹ * (t ^ ((1 / 2 : ℝ) - 1) * Real.exp (-(a * t))) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    simp only [cw_eq (mem_Ioi.mp ht)]
    ring
  rw [h1, integral_const_mul, Real.integral_rpow_mul_exp_neg_mul_Ioi (by norm_num) ha,
    Real.Gamma_one_half_eq, ← Real.sqrt_eq_rpow, Real.sqrt_div zero_le_one, Real.sqrt_one]
  have : √π ≠ 0 := (Real.sqrt_pos.mpr pi_pos).ne'
  field_simp

theorem integrableOn_cw_exp {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun t => cw t * Real.exp (-(a * t))) (Ioi (0 : ℝ)) := by
  by_contra h
  have h1 := integral_undef h
  rw [integral_cw_exp ha] at h1
  have : 0 < 1 / √a := by positivity
  linarith

lemma cw_mul_gprof {s x : ℝ} (hx : 0 < x) :
    cw x * gprof x s = (|(-1 : ℝ)| * x ^ ((-1 : ℝ) - 1)) •
      ((√π)⁻¹ / (8 * π) * ((x ^ (-1 : ℝ)) ^ ((3 / 2 : ℝ) - 1) *
        Real.exp (-(s / 4 * x ^ (-1 : ℝ))))) := by
  have h1 : x ^ ((-1 : ℝ) - 1) = (x ^ 2)⁻¹ := by
    rw [show ((-1 : ℝ) - 1) = -(2 : ℝ) by norm_num, Real.rpow_neg hx.le]
    norm_cast
  have h2 : x ^ (-1 : ℝ) = x⁻¹ := Real.rpow_neg_one x
  have h3 : (x⁻¹) ^ ((3 / 2 : ℝ) - 1) = (√x)⁻¹ := by
    rw [show ((3 / 2 : ℝ) - 1) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow, Real.sqrt_inv]
  rw [h1, h2, h3]
  unfold cw gprof
  rw [Real.sqrt_mul pi_pos.le, mul_inv]
  have e : -s / (4 * x) = -(s / 4 * x⁻¹) := by
    field_simp
  rw [e]
  simp only [abs_neg, abs_one, one_mul, smul_eq_mul]
  have : √π ≠ 0 := (Real.sqrt_pos.mpr pi_pos).ne'
  have : √x ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
  field_simp

/-- `∫_0^∞ (π t)^{-1/2} e^{-s/(4t)}/(8π t²) dt = 1/(2π s^{3/2})`. -/
theorem integral_cw_gprof {s : ℝ} (hs : 0 < s) :
    ∫ t in Ioi (0 : ℝ), cw t * gprof t s = 1 / (2 * π * √s ^ 3) := by
  have h1 : ∫ t in Ioi (0 : ℝ), cw t * gprof t s =
      ∫ x in Ioi (0 : ℝ), (|(-1 : ℝ)| * x ^ ((-1 : ℝ) - 1)) •
      ((√π)⁻¹ / (8 * π) * ((x ^ (-1 : ℝ)) ^ ((3 / 2 : ℝ) - 1) *
        Real.exp (-(s / 4 * x ^ (-1 : ℝ))))) :=
    setIntegral_congr_fun measurableSet_Ioi fun t ht => cw_mul_gprof (mem_Ioi.mp ht)
  rw [h1, integral_comp_rpow_Ioi (fun y => (√π)⁻¹ / (8 * π) * (y ^ ((3 / 2 : ℝ) - 1) *
        Real.exp (-(s / 4 * y)))) (by norm_num : (-1 : ℝ) ≠ 0), integral_const_mul,
    Real.integral_rpow_mul_exp_neg_mul_Ioi (by norm_num) (by positivity)]
  have hG : Real.Gamma (3 / 2) = √π / 2 := by
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]
    ring
  have hp : (1 / (s / 4)) ^ (3 / 2 : ℝ) = 8 / √s ^ 3 := by
    have h4 : (1 / (s / 4) : ℝ) = 4 / s := by field_simp
    have hpos : (0 : ℝ) < 4 / s := by positivity
    rw [h4, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hpos, Real.rpow_one,
      ← Real.sqrt_eq_rpow, Real.sqrt_div (by norm_num),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hs' : √s ≠ 0 := (Real.sqrt_pos.mpr hs).ne'
    have hsq : √s ^ 2 = s := Real.sq_sqrt hs.le
    field_simp
    nlinarith [hsq]
  rw [hG, hp]
  have : √π ≠ 0 := (Real.sqrt_pos.mpr pi_pos).ne'
  have hs' : √s ≠ 0 := (Real.sqrt_pos.mpr hs).ne'
  field_simp

theorem integrableOn_cw_gprof {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun t => cw t * gprof t s) (Ioi (0 : ℝ)) := by
  by_contra h
  have h1 := integral_undef h
  rw [integral_cw_gprof hs] at h1
  have : 0 < 1 / (2 * π * √s ^ 3) := by
    have := Real.sqrt_pos.mpr hs
    positivity
  linarith

/-! ### The Euclidean kernel -/

/-- The rotated vector `-Jw = (w₂, -w₁)`. -/
def rot (w : ℝ × ℝ) : ℝ × ℝ := (w.2, -w.1)

lemma norm_rot (w : ℝ × ℝ) : ‖rot w‖ = ‖w‖ := by
  simp only [rot, Prod.norm_def, norm_neg]
  exact max_comm _ _

lemma rot_add (w v : ℝ × ℝ) : rot (w + v) = rot w + rot v := by
  ext <;> simp [rot]; ring

lemma rot_sub (w v : ℝ × ℝ) : rot (w - v) = rot w - rot v := by
  ext <;> simp [rot]; ring

lemma heatGrad_eq (t : ℝ) (w : ℝ × ℝ) :
    heatGrad t w = gprof t (w.1 ^ 2 + w.2 ^ 2) • rot w := by
  ext <;> simp [heatGrad, rot] <;> ring

lemma euclidKernel_eq (w : ℝ × ℝ) :
    euclidKernel w = (1 / (2 * π * √(w.1 ^ 2 + w.2 ^ 2) ^ 3)) • rot w := by
  ext <;> simp [euclidKernel, rot, elen] <;> ring

lemma integrableOn_cw_heatGrad {w : ℝ × ℝ} (hw : 0 < w.1 ^ 2 + w.2 ^ 2) :
    IntegrableOn (fun t => cw t • heatGrad t w) (Ioi (0 : ℝ)) := by
  have h : IntegrableOn (fun t => (cw t * gprof t (w.1 ^ 2 + w.2 ^ 2)) • rot w) (Ioi (0 : ℝ)) :=
    (integrableOn_cw_gprof hw).smul_const (rot w)
  refine h.congr_fun (fun t _ => ?_) measurableSet_Ioi
  simp only [heatGrad_eq, smul_smul]

/-- `∫_0^∞ (π t)^{-1/2} J∇g_t(w) dt` is the Euclidean kernel `J∇(1/(2π|w|))`. -/
theorem integral_cw_heatGrad {w : ℝ × ℝ} (hw : 0 < w.1 ^ 2 + w.2 ^ 2) :
    ∫ t in Ioi (0 : ℝ), cw t • heatGrad t w = euclidKernel w := by
  have h1 : ∫ t in Ioi (0 : ℝ), cw t • heatGrad t w =
      ∫ t in Ioi (0 : ℝ), (cw t * gprof t (w.1 ^ 2 + w.2 ^ 2)) • rot w :=
    setIntegral_congr_fun measurableSet_Ioi fun t _ => by
      simp only [heatGrad_eq, smul_smul]
  rw [h1, integral_smul_const, integral_cw_gprof hw, euclidKernel_eq]

/-- The time integral of `|φ_t(a) - φ_t(b)|` is computed exactly, by monotonicity. -/
lemma integral_cw_abs_gprof_sub {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (fun t => cw t * |gprof t a - gprof t b|) (Ioi (0 : ℝ)) ∧
    ∫ t in Ioi (0 : ℝ), cw t * |gprof t a - gprof t b| =
      |1 / (2 * π * √a ^ 3) - 1 / (2 * π * √b ^ 3)| := by
  wlog hab : a ≤ b generalizing a b
  · have := this hb ha (le_of_not_ge hab)
    simp_rw [abs_sub_comm (gprof _ a)]
    rw [abs_sub_comm]
    exact this
  have hI : IntegrableOn (fun t => cw t * gprof t a - cw t * gprof t b) (Ioi (0 : ℝ)) :=
    (integrableOn_cw_gprof ha).sub (integrableOn_cw_gprof hb)
  have hc : ∀ t ∈ Ioi (0 : ℝ), cw t * gprof t a - cw t * gprof t b =
      cw t * |gprof t a - gprof t b| := by
    intro t ht
    rw [abs_of_nonneg (sub_nonneg.mpr (gprof_anti (mem_Ioi.mp ht) hab))]
    ring
  refine ⟨hI.congr_fun hc measurableSet_Ioi, ?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioi hc]
  have hval : ∫ t in Ioi (0 : ℝ), (cw t * gprof t a - cw t * gprof t b) =
      1 / (2 * π * √a ^ 3) - 1 / (2 * π * √b ^ 3) := by
    rw [integral_sub (integrableOn_cw_gprof ha) (integrableOn_cw_gprof hb),
      integral_cw_gprof ha, integral_cw_gprof hb]
  have hnn : 0 ≤ ∫ t in Ioi (0 : ℝ), (cw t * gprof t a - cw t * gprof t b) :=
    setIntegral_nonneg measurableSet_Ioi fun t ht => by
      rw [hc t ht]
      exact mul_nonneg (cw_nonneg t) (abs_nonneg _)
  rw [hval] at hnn ⊢
  rw [abs_of_nonneg hnn]

/-! ### The grouped terms -/

/-- The squared Euclidean length. -/
def esq (w : ℝ × ℝ) : ℝ := w.1 ^ 2 + w.2 ^ 2

/-- `1/(2π s^{3/2})`, the time integral of the profile. -/
def Iprof (s : ℝ) : ℝ := 1 / (2 * π * √s ^ 3)

lemma cw_smul_heatTerm {t : ℝ} {z : ℝ × ℝ} {n : ℤ × ℤ} (hn : n ≠ 0) :
    cw t • heatTerm t z n = (1 / 2 : ℝ) •
      (cw t • heatGrad t (z + latticePt n) + cw t • heatGrad t (z - latticePt n)) := by
  simp only [heatTerm, hn, ite_false, smul_add]
  rw [smul_comm (cw t) (1 / 2 : ℝ), smul_comm (cw t) (1 / 2 : ℝ)]

lemma integrableOn_cw_heatTerm {z : ℝ × ℝ} {n : ℤ × ℤ} (hn : n ≠ 0)
    (ha : 0 < esq (z + latticePt n)) (hb : 0 < esq (z - latticePt n)) :
    IntegrableOn (fun t => cw t • heatTerm t z n) (Ioi (0 : ℝ)) := by
  simp_rw [cw_smul_heatTerm hn]
  exact ((integrableOn_cw_heatGrad ha).add (integrableOn_cw_heatGrad hb)).smul (1 / 2 : ℝ)

lemma integral_cw_heatTerm {z : ℝ × ℝ} {n : ℤ × ℤ} (hn : n ≠ 0)
    (ha : 0 < esq (z + latticePt n)) (hb : 0 < esq (z - latticePt n)) :
    ∫ t in Ioi (0 : ℝ), cw t • heatTerm t z n = kernelTerm z n := by
  simp_rw [cw_smul_heatTerm hn]
  rw [integral_smul, integral_add (integrableOn_cw_heatGrad ha) (integrableOn_cw_heatGrad hb),
    integral_cw_heatGrad ha, integral_cw_heatGrad hb]
  simp only [kernelTerm, hn, ite_false]

lemma norm_cw_heatTerm_le (t : ℝ) (z : ℝ × ℝ) {n : ℤ × ℤ} (hn : n ≠ 0) :
    ‖cw t • heatTerm t z n‖ ≤
      ‖z‖ * (cw t * gprof t (esq (z + latticePt n)) + cw t * gprof t (esq (z - latticePt n))) +
      ‖latticePt n‖ *
        (cw t * |gprof t (esq (z + latticePt n)) - gprof t (esq (z - latticePt n))|) := by
  set ga := gprof t (esq (z + latticePt n)) with hga
  set gb := gprof t (esq (z - latticePt n)) with hgb
  have e : heatTerm t z n = (1 / 2 : ℝ) •
      ((ga + gb) • rot z + (ga - gb) • rot (latticePt n)) := by
    have e1 : ∀ w, heatGrad t w = gprof t (esq w) • rot w := heatGrad_eq t
    simp only [heatTerm, hn, ite_false, e1, rot_add, rot_sub]
    congr 1
    simp only [← hga, ← hgb]
    module
  have hga0 : 0 ≤ ga := gprof_nonneg _ _
  have hgb0 : 0 ≤ gb := gprof_nonneg _ _
  have h1 : ‖(ga + gb) • rot z + (ga - gb) • rot (latticePt n)‖ ≤
      (ga + gb) * ‖z‖ + |ga - gb| * ‖latticePt n‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, norm_rot, norm_rot, Real.norm_of_nonneg (add_nonneg hga0 hgb0),
      Real.norm_eq_abs]
  rw [e, norm_smul, norm_smul, Real.norm_of_nonneg (cw_nonneg t),
    Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have hc := cw_nonneg t
  have h2 : 0 ≤ (ga + gb) * ‖z‖ + |ga - gb| * ‖latticePt n‖ := by positivity
  calc cw t * (1 / 2 * ‖(ga + gb) • rot z + (ga - gb) • rot (latticePt n)‖)
      ≤ cw t * (1 * ((ga + gb) * ‖z‖ + |ga - gb| * ‖latticePt n‖)) := by
        gcongr
        norm_num
    _ = ‖z‖ * (cw t * ga + cw t * gb) + ‖latticePt n‖ * (cw t * |ga - gb|) := by ring

lemma integral_norm_cw_heatTerm_le {z : ℝ × ℝ} {n : ℤ × ℤ} (hn : n ≠ 0)
    (ha : 0 < esq (z + latticePt n)) (hb : 0 < esq (z - latticePt n)) :
    ∫ t in Ioi (0 : ℝ), ‖cw t • heatTerm t z n‖ ≤
      ‖z‖ * (Iprof (esq (z + latticePt n)) + Iprof (esq (z - latticePt n))) +
      ‖latticePt n‖ * |Iprof (esq (z + latticePt n)) - Iprof (esq (z - latticePt n))| := by
  have hA := integrableOn_cw_gprof ha
  have hB := integrableOn_cw_gprof hb
  obtain ⟨hD, hDv⟩ := integral_cw_abs_gprof_sub ha hb
  have hR : IntegrableOn (fun t =>
      ‖z‖ * (cw t * gprof t (esq (z + latticePt n)) + cw t * gprof t (esq (z - latticePt n))) +
      ‖latticePt n‖ *
        (cw t * |gprof t (esq (z + latticePt n)) - gprof t (esq (z - latticePt n))|))
      (Ioi (0 : ℝ)) := ((hA.add hB).const_mul _).add (hD.const_mul _)
  refine (integral_mono (integrableOn_cw_heatTerm hn ha hb).norm hR
    (fun t => norm_cw_heatTerm_le t z hn)).trans (le_of_eq ?_)
  have h1 : IntegrableOn (fun t => ‖z‖ * (cw t * gprof t (esq (z + latticePt n)) +
      cw t * gprof t (esq (z - latticePt n)))) (Ioi (0 : ℝ)) := (hA.add hB).const_mul _
  have h2 : IntegrableOn (fun t => ‖latticePt n‖ * (cw t *
      |gprof t (esq (z + latticePt n)) - gprof t (esq (z - latticePt n))|)) (Ioi (0 : ℝ)) :=
    hD.const_mul _
  rw [integral_add h1 h2, integral_const_mul, integral_const_mul, integral_add hA hB,
    integral_cw_gprof ha, integral_cw_gprof hb, hDv]
  rfl

end SQG.Repr
